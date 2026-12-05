module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, Péter Maga, "Generic power
   series on subsets of the unit disk", arXiv:2101.08654, https://arxiv.org/abs/2101.08654.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2101_08654.Defs

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2101_08654.Preliminary

/-!
# Generic Power Series Outside Real Accumulation Points and Natural Boundaries

Formalizes Section 3 (`thm:not_-1_1_arguments` and its universal boundary `corollary`) together
with Proposition `prop:BS` (citing Breuer--Simon) of `arXiv:2101.08654` (*Generic power series
on subsets of the unit disk*).

## Main declarations

* `Papers.arxiv_2101_08654.thm_not_neg1_1_arguments`: if `Λ ⊆ ℂ` is bounded and nontrivial with
  `BaireSpace (ℕ → Λ)`, and `U ⊆ unitDisk` is open with an accumulation point `ζ ∈ unitCircle`
  having `ζ.im ≠ 0`, then for a residual set of `a : ℕ → Λ`, `powerSeriesEval a '' U` is dense
  and open in `ℂ`.
* `Papers.arxiv_2101_08654.corollary_universal_boundary`: for a generic `a : ℕ → Λ`, every
  `ζ ∈ unitCircle` and every `w ∈ ℂ` admit a sequence `z : ℕ → ℂ` in `unitDisk` with `z k → ζ`
  and `powerSeriesEval a (z k) → w`.
* `Papers.arxiv_2101_08654.prop_BS`: for a generic `a : ℕ → Λ`, the formal power series
  `coeffSeries Λ a` has convergence radius `1` and has the unit circle as a natural boundary
  (`PowerSeries.HasNaturalBoundary`), proved directly from `corollary_universal_boundary`.

## Source correspondence

* `main.tex`:
  * `` (Section 1, line 85): `Papers.arxiv_2101_08654.prop_BS`.
  * `` (lines 95--97) and Section 3 (lines 286--363):
    `Papers.arxiv_2101_08654.thm_not_neg1_1_arguments`.
  * `corollary` (Section 3, lines 366--368):
    `Papers.arxiv_2101_08654.corollary_universal_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Approximation sets, half-integer nets, and the `{0, 1} ⊆ Λ` case -/

private lemma continuous_finset_sum_ℂ {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun z ↦ ∑ i ∈ s, f i z := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hadd : (fun z ↦ ∑ i ∈ Finset.cons a s ha, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z
      exact Finset.sum_cons (f := fun i ↦ f i z) ha
    rw [hadd]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private def approxSet (Λ U : Set ℂ) (w : ℂ) (ε : ℝ) : Set (ℕ → Λ) :=
  {a : ℕ → Λ | ∃ τ ∈ U, ‖powerSeriesEval a τ - w‖ < ε}

private lemma isOpen_approxSet {Λ U : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hU_sub : U ⊆ unitDisk) (w : ℂ) (ε : ℝ) : IsOpen (approxSet Λ U w ε) := by
  rw [isOpen_iff_forall_mem_open]
  rintro a ⟨τ, hτU, hτ_lt⟩
  have hτD : τ ∈ unitDisk := hU_sub hτU
  let η : ℝ := ε - ‖powerSeriesEval a τ - w‖
  have hη : 0 < η := sub_pos.mpr hτ_lt
  obtain ⟨N, hN⟩ := exists_nat_tail_norm_lt hΛ_bd hτD (div_pos hη (by norm_num : (0 : ℝ) < 3))
  let δ : ℝ := (η / 3) / ((N : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let V : Set (ℕ → Λ) :=
    Set.pi (Finset.range (N + 1) : Set ℕ) fun n ↦ {x : Λ | dist x (a n) < δ}
  refine ⟨V, fun b hb ↦ ⟨τ, hτU, ?_⟩,
    isOpen_set_pi (Finset.finite_toSet _) fun n hn ↦ isOpen_ball,
    fun n hn ↦ by simpa using hδ⟩
  have hτ_le : ‖τ‖ ≤ 1 := (mem_unitDisk_iff.mp hτD).le
  have hpref : ‖∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n‖ < η / 3 := by
    have hterm : ∀ n ∈ Finset.range (N + 1), ‖((b n : ℂ) - (a n : ℂ)) * τ ^ n‖ < δ := by
      intro n hn
      have hbn : dist (b n) (a n) < δ := hb n hn
      have hdist : ‖(b n : ℂ) - (a n : ℂ)‖ < δ := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hbn
      have hpow : ‖τ ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg τ) hτ_le
      calc
        ‖((b n : ℂ) - (a n : ℂ)) * τ ^ n‖ = ‖(b n : ℂ) - (a n : ℂ)‖ * ‖τ ^ n‖ := norm_mul _ _
        _ ≤ ‖(b n : ℂ) - (a n : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ < δ := by simpa using hdist
    have hsum_lt : ∑ n ∈ Finset.range (N + 1), ‖((b n : ℂ) - (a n : ℂ)) * τ ^ n‖ <
        ∑ n ∈ Finset.range (N + 1), δ :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ hterm
    have hsum_eq : ∑ n ∈ Finset.range (N + 1), δ = η / 3 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hN1]
    exact (norm_sum_le _ _).trans_lt (hsum_lt.trans_eq hsum_eq)
  have hdiff : powerSeriesEval b τ - powerSeriesEval a τ =
      (∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n) +
        (∑' n : ℕ, (b (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))) -
        (∑' n : ℕ, (a (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))) := by
    rw [powerSeriesEval_split hΛ_bd b hτD N, powerSeriesEval_split hΛ_bd a hτD N]
    have hsub : ∑ n ∈ Finset.range (N + 1), (b n : ℂ) * τ ^ n -
        ∑ n ∈ Finset.range (N + 1), (a n : ℂ) * τ ^ n =
        ∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      ring
    linear_combination hsub
  have hnorm_ba : ‖powerSeriesEval b τ - powerSeriesEval a τ‖ < η := by
    have h1 := norm_sub_le
      ((∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n) +
        (∑' n : ℕ, (b (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))))
      (∑' n : ℕ, (a (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1)))
    have h2 := norm_add_le
      (∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n)
      (∑' n : ℕ, (b (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1)))
    rw [hdiff]
    have hN_b := hN b
    have hN_a := hN a
    linarith
  have htri : ‖powerSeriesEval b τ - w‖ ≤
      ‖powerSeriesEval b τ - powerSeriesEval a τ‖ + ‖powerSeriesEval a τ - w‖ := by
    have heq : powerSeriesEval b τ - w =
        (powerSeriesEval b τ - powerSeriesEval a τ) + (powerSeriesEval a τ - w) := by ring
    rw [heq]
    exact norm_add_le _ _
  linarith

private lemma exists_cylinder_of_isOpen_pi {Λ : Set ℂ} {G : Set (ℕ → Λ)} (hG : IsOpen G)
    {a₀ : ℕ → Λ} (ha₀ : a₀ ∈ G) :
    ∃ N : ℕ, ∀ b : ℕ → Λ, (∀ n ≤ N, b n = a₀ n) → b ∈ G := by
  have hmem : G ∈ 𝓝 a₀ := hG.mem_nhds ha₀
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, s, hs, hsub⟩ := hmem
  refine ⟨I.sup id, fun b hb ↦ hsub fun n hn ↦ ?_⟩
  have hle : n ≤ I.sup id := Finset.le_sup (f := id) hn
  rw [hb n hle]
  exact mem_of_mem_nhds (hs n)

private lemma exists_halfInt_net_closedBall (R : ℝ) :
    ∃ W : Finset ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∃ w' ∈ W, ‖w' - z‖ < 1 / 2 := by
  let K : ℕ := Nat.ceil (2 * R) + 2
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let W : Finset ℂ :=
    (I ×ˢ I).image fun p ↦ ((p.1 : ℝ) / 2 : ℂ) + ((p.2 : ℝ) / 2 : ℂ) * Complex.I
  refine ⟨W, fun z hz ↦ ?_⟩
  have hz_le : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  let k₁ : ℤ := round (2 * z.re)
  let k₂ : ℤ := round (2 * z.im)
  have hk_bound : ∀ x : ℝ, |x| ≤ R → round (2 * x) ∈ I := by
    intro x hx
    have hdiff : |2 * x - (round (2 * x) : ℝ)| ≤ 1 / 2 := abs_sub_round (2 * x)
    have hround_abs : |(round (2 * x) : ℝ)| ≤ |2 * x| + 1 / 2 := by
      have htri := abs_sub_le (round (2 * x) : ℝ) (2 * x) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      linarith
    have h2x : |2 * x| ≤ 2 * R := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have hK_real : |(round (2 * x) : ℝ)| ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith
    rw [abs_le] at hK_real
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast hK_real.1
    · exact_mod_cast hK_real.2
  have hk₁ : k₁ ∈ I := hk_bound z.re ((Complex.abs_re_le_norm z).trans hz_le)
  have hk₂ : k₂ ∈ I := hk_bound z.im ((Complex.abs_im_le_norm z).trans hz_le)
  let w' : ℂ := ((k₁ : ℝ) / 2 : ℂ) + ((k₂ : ℝ) / 2 : ℂ) * Complex.I
  refine ⟨w', Finset.mem_image.mpr ⟨(k₁, k₂), Finset.mem_product.mpr ⟨hk₁, hk₂⟩, rfl⟩, ?_⟩
  have hre : |(w' - z).re| ≤ 1 / 4 := by
    have hsub : (w' - z).re = -((2 * z.re - (k₁ : ℝ)) / 2) := by
      simp [w']
      ring
    rw [hsub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub_round (2 * z.re)]
  have him : |(w' - z).im| ≤ 1 / 4 := by
    have hsub : (w' - z).im = -((2 * z.im - (k₂ : ℝ)) / 2) := by
      simp [w']
      ring
    rw [hsub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub_round (2 * z.im)]
  have hsq : ‖w' - z‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (w' - z).re ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hre]
    have h2 : (w' - z).im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp him]
    linarith
  nlinarith [norm_nonneg (w' - z)]

private lemma dense_approxSet_zero_one {Λ U : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (h0 : (0 : ℂ) ∈ Λ) (h1 : (1 : ℂ) ∈ Λ) (hU_sub : U ⊆ unitDisk) {ζ : ℂ}
    (hζ_cl : ζ ∈ closure U) (hζ_sph : ζ ∈ unitCircle) (hζ1 : ζ ≠ 1) (hζneg1 : ζ ≠ -1)
    (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Dense (approxSet Λ U w ε) := by
  classical
  rw [dense_iff_inter_open]
  rintro G hG ⟨a₀, ha₀⟩
  obtain ⟨N, hN_cyl⟩ := exists_cylinder_of_isOpen_pi hG ha₀
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_leε : ε' ≤ ε := min_le_left ε 1
  let w_rem : ℂ := w - ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n
  let R : ℝ := ‖w_rem‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hw_rem_lt : ‖w_rem‖ < R := by dsimp [R]; linarith
  obtain ⟨W, hW⟩ := exists_halfInt_net_closedBall (5 * R / ε')
  have hs_ex : ∀ w' : W, ∃ s : Finset ℕ, (∀ j ∈ s, N + 1 ≤ j) ∧
      ‖(∑ j ∈ s, ζ ^ j) - w'.1‖ < 1 := by
    intro w'
    have hnet := circle_group_Z_approx_density_comp hζ_sph hζ1 hζneg1 (N + 1)
    obtain ⟨z, hz_mem, hz_dist⟩ := isEpsNet_iff.mp hnet w'.1 (mem_univ w'.1)
    obtain ⟨s, hs_ge, rfl⟩ := mem_zeroOneFinSums_iff.mp hz_mem
    exact ⟨s, hs_ge, hz_dist⟩
  choose s hs_ge hs_dist using hs_ex
  have hp_ball : ∀ᶠ τ : ℂ in 𝓝 ζ, ‖τ - ζ‖ < 2 / 5 := by
    have hcont : Continuous fun τ : ℂ ↦ ‖τ - ζ‖ := (continuous_id.sub continuous_const).norm
    have ht : Tendsto (fun τ : ℂ ↦ ‖τ - ζ‖) (𝓝 ζ) (𝓝 0) := by
      simpa using hcont.tendsto ζ
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 5))
  have hp_pref : ∀ᶠ τ : ℂ in 𝓝 ζ,
      ‖(∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
        (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)‖ < ε' / 4 := by
    have hcont : Continuous fun τ : ℂ ↦
        ‖(∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
          (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)‖ := by
      refine Continuous.norm ((continuous_finset_sum_ℂ _ _ fun n hn ↦ ?_).sub continuous_const)
      exact continuous_const.mul (continuous_pow n)
    have ht : Tendsto (fun τ : ℂ ↦
        ‖(∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
          (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)‖) (𝓝 ζ) (𝓝 0) := by
      simpa using hcont.tendsto ζ
    exact ht.eventually (gt_mem_nhds (by positivity : 0 < ε' / 4))
  have hp_net : ∀ᶠ τ : ℂ in 𝓝 ζ, ∀ w' ∈ W.attach,
      ‖(∑ j ∈ s w', τ ^ j) - (∑ j ∈ s w', ζ ^ j)‖ < 1 / 2 := by
    rw [Filter.eventually_all_finset]
    intro w' hw'
    have hcont : Continuous fun τ : ℂ ↦ ‖(∑ j ∈ s w', τ ^ j) - (∑ j ∈ s w', ζ ^ j)‖ := by
      refine Continuous.norm ((continuous_finset_sum_ℂ _ _ fun j hj ↦ ?_).sub continuous_const)
      exact continuous_pow j
    have ht : Tendsto (fun τ : ℂ ↦ ‖(∑ j ∈ s w', τ ^ j) - (∑ j ∈ s w', ζ ^ j)‖)
        (𝓝 ζ) (𝓝 0) := by
      simpa using hcont.tendsto ζ
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hτ_ex : ∃ τ ∈ U, ‖τ - ζ‖ < 2 / 5 ∧
      ‖(∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
        (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)‖ < ε' / 4 ∧
      ∀ w' ∈ W.attach, ‖(∑ j ∈ s w', τ ^ j) - (∑ j ∈ s w', ζ ^ j)‖ < 1 / 2 := by
    have hcl := mem_closure_iff_frequently.mp hζ_cl
    exact (hcl.and_eventually (hp_ball.and (hp_pref.and hp_net))).exists.imp
      fun τ ⟨hU, h1', h2', h3'⟩ ↦ ⟨hU, h1', h2', h3'⟩
  obtain ⟨τ, hτU, hτ_ball, hτ_pref, hτ_net⟩ := hτ_ex
  have hτD : τ ∈ unitDisk := hU_sub hτU
  have hτ_lt : ‖τ‖ < 1 := mem_unitDisk_iff.mp hτD
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ_sph
  have hτ_gt : 3 / 5 < ‖τ‖ := by
    have htri : ‖ζ‖ - ‖τ‖ ≤ ‖ζ - τ‖ := norm_sub_norm_le ζ τ
    rw [norm_sub_rev] at htri
    linarith
  have hτ_ne : τ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM_ex : ∃ m : ℕ, ‖τ‖ ^ m < ε' / 3 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg τ) hτ_lt).eventually
      (gt_mem_nhds (by positivity : 0 < ε' / 3))).exists
  let M : ℕ := Nat.find hM_ex
  have hM_lt : ‖τ‖ ^ M < ε' / 3 := Nat.find_spec hM_ex
  have hM_pos : 0 < M := by
    by_contra hM0
    have h0' : M = 0 := Nat.eq_zero_of_not_pos hM0
    rw [h0', pow_zero] at hM_lt
    linarith
  have hM_gt : ε' / 5 < ‖τ‖ ^ M := by
    obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    have hprev : ε' / 3 ≤ ‖τ‖ ^ M' := not_lt.mp (Nat.find_min hM_ex (by omega))
    rw [hM', pow_succ']
    calc
      ε' / 5 = (3 / 5) * (ε' / 3) := by ring
      _ < ‖τ‖ * (ε' / 3) := by gcongr
      _ ≤ ‖τ‖ * ‖τ‖ ^ M' := by gcongr
  have hτM_ne : τ ^ M ≠ 0 := pow_ne_zero M hτ_ne
  let z_target : ℂ := w_rem / τ ^ M
  have hz_target_mem : z_target ∈ Metric.closedBall (0 : ℂ) (5 * R / ε') := by
    rw [mem_closedBall_zero_iff, show z_target = w_rem / τ ^ M from rfl, norm_div, norm_pow]
    have hpow_pos : 0 < ‖τ‖ ^ M := by positivity
    have hdiv_lt : ‖w_rem‖ / ‖τ‖ ^ M < R / (ε' / 5) := by
      calc
        ‖w_rem‖ / ‖τ‖ ^ M < R / ‖τ‖ ^ M := by gcongr
        _ < R / (ε' / 5) := by gcongr
    have heq : R / (ε' / 5) = 5 * R / ε' := by ring
    linarith
  obtain ⟨w', hw'_W, hw'_dist⟩ := hW z_target hz_target_mem
  let w_pt : W := ⟨w', hw'_W⟩
  let s' : Finset ℕ := (s w_pt).image (· + M)
  have hs'_ge : ∀ n ∈ s', N + 1 ≤ n := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact (hs_ge w_pt j hj).trans (Nat.le_add_right j M)
  let K : ℕ := max (N + 1) (s'.sup id + 1)
  let b : ℕ → Λ := fun n ↦
    if n ≤ N then a₀ n else if n ∈ s' then ⟨1, h1⟩ else ⟨0, h0⟩
  have hb_cyl : b ∈ G := by
    refine hN_cyl b fun n hn ↦ ?_
    dsimp [b]
    exact ite_eq_left hn
  refine ⟨b, hb_cyl, τ, hτU, ?_⟩
  have hb_eval : powerSeriesEval b τ =
      (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) +
        τ ^ M * ∑ j ∈ s w_pt, τ ^ j := by
    have hs_b : Summable fun n : ℕ ↦ (b n : ℂ) * τ ^ n :=
      summable_powerSeriesEval hΛ_bd b hτD
    rw [powerSeriesEval_def, ← hs_b.sum_add_tsum_nat_add K]
    have htail : (∑' n : ℕ, (b (n + K) : ℂ) * τ ^ (n + K)) = 0 := by
      have hterm0 : ∀ n : ℕ, (b (n + K) : ℂ) * τ ^ (n + K) = 0 := by
        intro n
        have hnK : K ≤ n + K := Nat.le_add_left K n
        have hnot_N : ¬ (n + K ≤ N) := by omega
        have hnot_s' : n + K ∉ s' := by
          intro hmem
          have hle : n + K ≤ s'.sup id := Finset.le_sup (f := id) hmem
          omega
        have hb0 : (b (n + K) : ℂ) = 0 := by
          dsimp [b]
          rw [ite_eq_right hnot_N, ite_eq_right hnot_s']
        rw [hb0, zero_mul]
      simp [hterm0]
    have hNK : N + 1 ≤ K := le_max_left _ _
    have hsplit_sum : ∑ n ∈ Finset.range K, (b n : ℂ) * τ ^ n =
        (∑ n ∈ Finset.Ico 0 (N + 1), (b n : ℂ) * τ ^ n) +
          ∑ n ∈ Finset.Ico (N + 1) K, (b n : ℂ) * τ ^ n := by
      rw [Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive (fun n ↦ (b n : ℂ) * τ ^ n) (Nat.zero_le (N + 1)) hNK).symm
    have hpref_sum : ∑ n ∈ Finset.Ico 0 (N + 1), (b n : ℂ) * τ ^ n =
        ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n := by
      rw [← Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp [b]
      rw [ite_eq_left hn']
    have hs'_sub : s' ⊆ Finset.Ico (N + 1) K := by
      intro n hn
      rw [Finset.mem_Ico]
      have hsup : n ≤ s'.sup id := Finset.le_sup (f := id) hn
      exact ⟨hs'_ge n hn,
        lt_of_le_of_lt hsup (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
    have hmid_sum : ∑ n ∈ Finset.Ico (N + 1) K, (b n : ℂ) * τ ^ n =
        τ ^ M * ∑ j ∈ s w_pt, τ ^ j := by
      have hcongr : ∑ n ∈ Finset.Ico (N + 1) K, (b n : ℂ) * τ ^ n =
          ∑ n ∈ Finset.Ico (N + 1) K, if n ∈ s' then τ ^ n else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnot_N : ¬ (n ≤ N) := by
          have := (Finset.mem_Ico.mp hn).1
          omega
        dsimp [b]
        rw [ite_eq_right hnot_N]
        by_cases hns : n ∈ s'
        · rw [ite_eq_left hns, ite_eq_left hns, one_mul]
        · rw [ite_eq_right hns, ite_eq_right hns, zero_mul]
      rw [hcongr, ← Finset.sum_filter]
      have hfilt : (Finset.Ico (N + 1) K).filter (· ∈ s') = s' := by
        ext n
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hn ↦ hs'_sub hn
      rw [hfilt]
      dsimp [s']
      rw [Finset.sum_image (fun x hx y hy hxy ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pow_add, mul_comm (τ ^ j) (τ ^ M)]
    rw [htail, add_zero, hsplit_sum, hpref_sum, hmid_sum]
  have happrox_s : ‖(∑ j ∈ s w_pt, τ ^ j) - z_target‖ < 2 := by
    have htri : ‖(∑ j ∈ s w_pt, τ ^ j) - z_target‖ ≤
        ‖(∑ j ∈ s w_pt, τ ^ j) - (∑ j ∈ s w_pt, ζ ^ j)‖ +
          ‖(∑ j ∈ s w_pt, ζ ^ j) - w'‖ + ‖w' - z_target‖ := by
      have h1 := norm_add_le
        (((∑ j ∈ s w_pt, τ ^ j) - (∑ j ∈ s w_pt, ζ ^ j)) + ((∑ j ∈ s w_pt, ζ ^ j) - w'))
        (w' - z_target)
      have h2 := norm_add_le
        ((∑ j ∈ s w_pt, τ ^ j) - (∑ j ∈ s w_pt, ζ ^ j))
        ((∑ j ∈ s w_pt, ζ ^ j) - w')
      have heq : (∑ j ∈ s w_pt, τ ^ j) - z_target =
          (((∑ j ∈ s w_pt, τ ^ j) - (∑ j ∈ s w_pt, ζ ^ j)) + ((∑ j ∈ s w_pt, ζ ^ j) - w')) +
            (w' - z_target) := by ring
      rw [heq]
      linarith
    have h1 := hτ_net w_pt (Finset.mem_attach W w_pt)
    have h2 : ‖(∑ j ∈ s w_pt, ζ ^ j) - w'‖ < 1 := hs_dist w_pt
    linarith
  have htail_err : ‖τ ^ M * (∑ j ∈ s w_pt, τ ^ j) - w_rem‖ < 2 * ε' / 3 := by
    have hfac : τ ^ M * (∑ j ∈ s w_pt, τ ^ j) - w_rem =
        τ ^ M * ((∑ j ∈ s w_pt, τ ^ j) - z_target) := by
      dsimp [z_target]
      rw [mul_sub, mul_div_cancel₀ _ hτM_ne]
    rw [hfac, norm_mul, norm_pow]
    have hpow_pos : 0 < ‖τ‖ ^ M := by positivity
    calc
      ‖τ‖ ^ M * ‖(∑ j ∈ s w_pt, τ ^ j) - z_target‖
          < ‖τ‖ ^ M * 2 := mul_lt_mul_of_pos_left happrox_s hpow_pos
      _ < (ε' / 3) * 2 := mul_lt_mul_of_pos_right hM_lt (by norm_num)
      _ = 2 * ε' / 3 := by ring
  have herr_split : powerSeriesEval b τ - w =
      ((∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
        (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)) +
      (τ ^ M * (∑ j ∈ s w_pt, τ ^ j) - w_rem) := by
    rw [hb_eval]
    dsimp [w_rem]
    ring
  rw [herr_split]
  calc
    ‖((∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
        (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)) +
      (τ ^ M * (∑ j ∈ s w_pt, τ ^ j) - w_rem)‖
        ≤ ‖(∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n) -
            (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * ζ ^ n)‖ +
          ‖τ ^ M * (∑ j ∈ s w_pt, τ ^ j) - w_rem‖ := norm_add_le _ _
    _ < ε' / 4 + 2 * ε' / 3 := add_lt_add hτ_pref htail_err
    _ < ε' := by linarith
    _ ≤ ε := hε'_leε

@[nolint unusedArguments]
private lemma dense_residual_zero_one {Λ U : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    [BaireSpace (ℕ → Λ)] (h0 : (0 : ℂ) ∈ Λ) (h1 : (1 : ℂ) ∈ Λ)
    (hU_sub : U ⊆ unitDisk) {ζ : ℂ} (hζ_cl : ζ ∈ closure U) (hζ_sph : ζ ∈ unitCircle)
    (hζ1 : ζ ≠ 1) (hζneg1 : ζ ≠ -1) :
    ∀ᶠ a in residual (ℕ → Λ), Dense (powerSeriesEval a '' U) := by
  let A : (ℚ × ℚ) × ℕ → Set (ℕ → Λ) := fun p ↦
    approxSet Λ U ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) (1 / ((p.2 : ℝ) + 1))
  have hres : (⋂ p : (ℚ × ℚ) × ℕ, A p) ∈ residual (ℕ → Λ) := by
    refine countable_iInter_mem.mpr fun p ↦ residual_of_dense_open ?_ ?_
    · exact isOpen_approxSet hΛ_bd hU_sub _ _
    · exact dense_approxSet_zero_one hΛ_bd h0 h1 hU_sub hζ_cl hζ_sph hζ1 hζneg1 _ (by positivity)
  refine Filter.mem_of_superset hres fun a ha ↦ ?_
  change Dense (powerSeriesEval a '' U)
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball
    ⟨z.re, Metric.mem_ball_self (by positivity : (0 : ℝ) < ε / 4)⟩
  obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball
    ⟨z.im, Metric.mem_ball_self (by positivity : (0 : ℝ) < ε / 4)⟩
  obtain ⟨τ, hτU, hτ_lt⟩ := Set.mem_iInter.mp ha ((q₁, q₂), k)
  let w : ℂ := (q₁ : ℂ) + (q₂ : ℂ) * Complex.I
  have hwz : ‖w - z‖ < ε / 2 := by
    have hre : |(q₁ : ℝ) - z.re| < ε / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hq₁
    have him : |(q₂ : ℝ) - z.im| < ε / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hq₂
    have heq : w - z = (((q₁ : ℝ) - z.re : ℝ) : ℂ) +
        (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
      dsimp [w]
      apply Complex.ext <;> simp
    rw [heq]
    calc
      ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
          ≤ ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ +
              ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ < ε / 4 + ε / 4 := add_lt_add hre him
      _ = ε / 2 := by ring
  have hdist : ‖powerSeriesEval a τ - z‖ < ε := by
    calc
      ‖powerSeriesEval a τ - z‖ = ‖(powerSeriesEval a τ - w) + (w - z)‖ := by ring_nf
      _ ≤ ‖powerSeriesEval a τ - w‖ + ‖w - z‖ := norm_add_le _ _
      _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add hτ_lt hwz
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hk le_rfl
      _ = ε := add_halves ε
  exact ⟨powerSeriesEval a τ, by simpa [Metric.mem_ball, dist_eq_norm] using hdist,
    ⟨τ, hτU, rfl⟩⟩

/-! ### Main results: Theorem `thm:not_-1_1_arguments`, Corollary, and Proposition `prop:BS` -/

/-- **Generic density and openness outside `±1`**: if `Λ ⊆ ℂ` is bounded and nontrivial,
`ℕ → Λ` is a Baire space, and `U ⊆ unitDisk` is open with an accumulation point `ζ ∈ unitCircle`
satisfying `ζ.im ≠ 0`, then for a residual set of `a : ℕ → Λ`, the image
`powerSeriesEval a '' U` is dense and open in `ℂ`. -/
theorem thm_not_neg1_1_arguments {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_nt : Λ.Nontrivial) [BaireSpace (ℕ → Λ)] {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ unitDisk) {ζ : ℂ} (hζ_cl : ζ ∈ closure U) (hζ_sph : ζ ∈ unitCircle)
    (hζ_im : ζ.im ≠ 0) :
    ∀ᶠ a in residual (ℕ → Λ),
      Dense (powerSeriesEval a '' U) ∧ IsOpen (powerSeriesEval a '' U) := by
  have hζ1 : ζ ≠ 1 := by
    intro h
    apply hζ_im
    rw [h]
    simp
  have hζneg1 : ζ ≠ -1 := by
    intro h
    apply hζ_im
    rw [h]
    simp
  obtain ⟨μ₀, hμ₀, μ₁, hμ₁, hne⟩ := hΛ_nt
  let Λ₁ : Set ℂ := (· + (-μ₀)) '' Λ
  let c : ℂ := (μ₁ - μ₀)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne.symm)
  let Λ₂ : Set ℂ := (c * ·) '' Λ₁
  have hΛ₁_bd : Bornology.IsBounded Λ₁ := isBounded_image_add hΛ_bd (-μ₀)
  have hΛ₂_bd : Bornology.IsBounded Λ₂ := isBounded_image_mul hΛ₁_bd c
  have hB₁ : BaireSpace (ℕ → Λ₁) := baireSpace_pi_image_add (-μ₀)
  have hB₂ : BaireSpace (ℕ → Λ₂) := baireSpace_pi_image_mul hc
  have h0₂ : (0 : ℂ) ∈ Λ₂ := ⟨0, ⟨μ₀, hμ₀, by simp⟩, by simp⟩
  have h1₂ : (1 : ℂ) ∈ Λ₂ := by
    refine ⟨μ₁ - μ₀, ⟨μ₁, hμ₁, by ring⟩, ?_⟩
    dsimp [c]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)
  let r : ℕ → ℝ := fun k ↦ min (‖1 - ζ‖ / 2) (1 / ((k : ℝ) + 1))
  have hnorm_1ζ : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ1.symm)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_min (half_pos hnorm_1ζ) (by positivity)
  let U_seq : ℕ → Set ℂ := fun k ↦ U ∩ Metric.ball ζ (r k)
  have hU_seq_sub : ∀ k : ℕ, U_seq k ⊆ unitDisk := fun k ↦ inter_subset_left.trans hU_sub
  have hU_seq_cl : ∀ k : ℕ, ζ ∈ closure (U_seq k) := by
    intro k
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hm : 0 < min δ (r k) := lt_min hδ (hr_pos k)
    obtain ⟨z, hzU, hzd⟩ := Metric.mem_closure_iff.mp hζ_cl (min δ (r k)) hm
    refine ⟨z, ⟨hzU, ?_⟩, lt_of_lt_of_le hzd (min_le_left δ (r k))⟩
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hzd (min_le_right δ (r k))
  have hU_seq_dec : ∀ k : ℕ, U_seq (k + 1) ⊆ U_seq k := by
    intro k z ⟨hzU, hzb⟩
    refine ⟨hzU, Metric.ball_subset_ball ?_ hzb⟩
    have hdiv : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
      linarith
    exact min_le_min le_rfl hdiv
  have hU_seq_diam : Tendsto (fun k : ℕ ↦ Metric.diam (U_seq k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun k ↦ Metric.diam_nonneg) (fun k ↦ ?_) h0
    have hbd_ball : Metric.diam (Metric.ball ζ (r k)) ≤ 2 * r k := Metric.diam_ball (hr_pos k).le
    have hbd_U : Metric.diam (U_seq k) ≤ Metric.diam (Metric.ball ζ (r k)) :=
      Metric.diam_mono inter_subset_right Metric.isBounded_ball
    have hr_le : r k ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    linarith
  have hU_seq_n1 : ∀ k : ℕ, (1 : ℂ) ∉ closure (U_seq k) := by
    intro k h1_cl
    have hsub_cb : closure (U_seq k) ⊆ Metric.closedBall ζ (‖1 - ζ‖ / 2) := by
      refine closure_minimal (inter_subset_right.trans ?_) Metric.isClosed_closedBall
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (min_le_left _ _))
    have hle : dist (1 : ℂ) ζ ≤ ‖1 - ζ‖ / 2 := Metric.mem_closedBall.mp (hsub_cb h1_cl)
    rw [dist_eq_norm] at hle
    linarith
  have hres₂ : ∀ᶠ b in residual (ℕ → Λ₂), ∀ k : ℕ, Dense (powerSeriesEval b '' U_seq k) := by
    have h_each : ∀ k : ℕ, ∀ᶠ b in residual (ℕ → Λ₂), Dense (powerSeriesEval b '' U_seq k) :=
      fun k ↦ dense_residual_zero_one hΛ₂_bd h0₂ h1₂ (hU_seq_sub k) (hU_seq_cl k)
        hζ_sph hζ1 hζneg1
    exact Filter.mem_of_superset (countable_iInter_mem.mpr h_each) fun b hb k ↦
      Set.mem_iInter.mp hb k
  have hres₁ : ∀ᶠ a₁ in residual (ℕ → Λ₁), ∀ k : ℕ, Dense (powerSeriesEval a₁ '' U_seq k) := by
    have h_mul := (eventually_residual_coeffMul_iff hc).mp hres₂
    refine h_mul.mono fun a₁ ha₁ k ↦ ?_
    have hd_inv : Dense (powerSeriesEval (coeffMul c⁻¹ (coeffMul c a₁)) '' U_seq k) :=
      translate_mult (ha₁ k) (inv_ne_zero hc)
    have himg : powerSeriesEval (coeffMul c⁻¹ (coeffMul c a₁)) '' U_seq k =
        powerSeriesEval a₁ '' U_seq k := by
      congr 1
      ext z
      rw [powerSeriesEval_coeffMul, powerSeriesEval_coeffMul, ← mul_assoc, inv_mul_cancel₀ hc,
        one_mul]
    rwa [himg] at hd_inv
  have hres : ∀ᶠ a in residual (ℕ → Λ), ∀ k : ℕ, Dense (powerSeriesEval a '' U_seq k) := by
    have h_add := (eventually_residual_coeffAdd_iff (-μ₀)).mp hres₁
    refine h_add.mono fun a ha ↦ ?_
    have h_sh := translate_add_shrink hΛ₁_bd hU_seq_sub hU_seq_dec hU_seq_diam hU_seq_n1 ha μ₀
    intro k
    have himg : powerSeriesEval (coeffAdd μ₀ (coeffAdd (-μ₀) a)) '' U_seq k =
        powerSeriesEval a '' U_seq k := by
      congr 1
      ext z
      simp only [powerSeriesEval_def, coeffAdd_apply]
      refine tsum_congr fun n ↦ ?_
      ring
    rw [← himg]
    exact h_sh k
  refine hres.mono fun a ha ↦ ?_
  have hdense : Dense (powerSeriesEval a '' U) :=
    (ha 0).mono (Set.image_mono inter_subset_left)
  exact ⟨hdense, isOpen_image_of_dense hΛ_bd a hU_open hU_sub hdense⟩

/-- **Universal boundary behaviour**: for a bounded nontrivial coefficient set `Λ ⊆ ℂ` with
`BaireSpace (ℕ → Λ)`, generically in `a : ℕ → Λ`, for every point `ζ ∈ unitCircle` and every
`w ∈ ℂ`, there is a sequence `z : ℕ → ℂ` in `unitDisk` converging to `ζ` such that
`powerSeriesEval a (z k) → w`. -/
theorem corollary_universal_boundary {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_nt : Λ.Nontrivial) [BaireSpace (ℕ → Λ)] :
    ∀ᶠ a in residual (ℕ → Λ),
      ∀ ζ ∈ unitCircle, ∀ w : ℂ,
        ∃ z : ℕ → ℂ, (∀ k : ℕ, z k ∈ unitDisk) ∧
          Tendsto z atTop (𝓝 ζ) ∧
          Tendsto (fun k ↦ powerSeriesEval a (z k)) atTop (𝓝 w) := by
  let B : (ℚ × ℚ) × ℕ → Set ℂ := fun p ↦
    Metric.ball ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) (1 / ((p.2 : ℝ) + 1))
  let U : (ℚ × ℚ) × ℕ → Set ℂ := fun p ↦ B p ∩ unitDisk
  have hU_open : ∀ p, IsOpen (U p) := fun p ↦
    Metric.isOpen_ball.inter (by rw [unitDisk_def]; exact Metric.isOpen_ball)
  have h_each : ∀ p : (ℚ × ℚ) × ℕ, ∀ᶠ a in residual (ℕ → Λ),
      (∃ ζ ∈ B p, ζ ∈ unitCircle ∧ ζ.im ≠ 0) → Dense (powerSeriesEval a '' U p) := by
    intro p
    by_cases hp : ∃ ζ ∈ B p, ζ ∈ unitCircle ∧ ζ.im ≠ 0
    · obtain ⟨ζ, hζB, hζ_sph, hζ_im⟩ := hp
      have hζ_cl : ζ ∈ closure (U p) := by
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨rB, hrB_pos, hrB_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ζ hζB
        let d : ℝ := min (min δ rB) 1
        have hd_pos : 0 < d := lt_min (lt_min hδ hrB_pos) zero_lt_one
        let t : ℝ := 1 - d / 2
        have ht0 : 0 ≤ t := by dsimp [t]; linarith [min_le_right (min δ rB) 1]
        have ht1 : t < 1 := by dsimp [t]; linarith
        have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ_sph
        let z : ℂ := (t : ℂ) * ζ
        have hz_dist : dist z ζ = d / 2 := by
          rw [dist_eq_norm, show z - ζ = ((-(d / 2) : ℝ) : ℂ) * ζ by dsimp [z, t]; push_cast; ring,
            norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_pos (half_pos hd_pos)]
        have hzB : z ∈ B p :=
          hrB_sub (Metric.mem_ball.mpr (by
            rw [hz_dist]
            exact (half_lt_self hd_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
        have hzD : z ∈ unitDisk := by
          rw [mem_unitDisk_iff, norm_mul, hζ_norm, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ht0]
          exact ht1
        exact ⟨z, ⟨hzB, hzD⟩, by
          rw [dist_comm, hz_dist]
          exact (half_lt_self hd_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hthm := thm_not_neg1_1_arguments hΛ_bd hΛ_nt (hU_open p)
        inter_subset_right hζ_cl hζ_sph hζ_im
      exact hthm.mono fun a ha h_ex ↦ ha.1
    · exact Filter.Eventually.of_forall fun a h_ex ↦ absurd h_ex hp
  have hres : ∀ᶠ a in residual (ℕ → Λ), ∀ p : (ℚ × ℚ) × ℕ,
      (∃ ζ ∈ B p, ζ ∈ unitCircle ∧ ζ.im ≠ 0) → Dense (powerSeriesEval a '' U p) :=
    Filter.mem_of_superset (countable_iInter_mem.mpr h_each) fun a ha p ↦ Set.mem_iInter.mp ha p
  refine hres.mono fun a ha ζ hζ w ↦ ?_
  have h_step : ∀ k : ℕ, ∃ z_k ∈ unitDisk,
      dist z_k ζ < 1 / ((k : ℝ) + 1) ∧ dist (powerSeriesEval a z_k) w < 1 / ((k : ℝ) + 1) := by
    intro k
    let m : ℕ := 2 * k + 2
    let r : ℝ := 1 / ((m : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball
      ⟨ζ.re, Metric.mem_ball_self (by positivity : 0 < r / 4)⟩
    obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball
      ⟨ζ.im, Metric.mem_ball_self (by positivity : 0 < r / 4)⟩
    let p : (ℚ × ℚ) × ℕ := ((q₁, q₂), m)
    let c : ℂ := (q₁ : ℂ) + (q₂ : ℂ) * Complex.I
    have hcζ : dist ζ c < r / 2 := by
      have hre : |(q₁ : ℝ) - ζ.re| < r / 4 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hq₁
      have him : |(q₂ : ℝ) - ζ.im| < r / 4 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hq₂
      have heq : c - ζ = (((q₁ : ℝ) - ζ.re : ℝ) : ℂ) +
          (((q₂ : ℝ) - ζ.im : ℝ) : ℂ) * Complex.I := by
        dsimp [c]
        apply Complex.ext <;> simp
      rw [dist_comm, dist_eq_norm, heq]
      calc
        ‖(((q₁ : ℝ) - ζ.re : ℝ) : ℂ) + (((q₂ : ℝ) - ζ.im : ℝ) : ℂ) * Complex.I‖
            ≤ ‖(((q₁ : ℝ) - ζ.re : ℝ) : ℂ)‖ +
                ‖(((q₂ : ℝ) - ζ.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(q₁ : ℝ) - ζ.re| + |(q₂ : ℝ) - ζ.im| := by
          simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ < r / 4 + r / 4 := add_lt_add hre him
        _ = r / 2 := by ring
    have hζB : ζ ∈ B p := Metric.mem_ball.mpr (hcζ.trans (half_lt_self hr_pos))
    have h_nonempty : ∃ ζ' ∈ B p, ζ' ∈ unitCircle ∧ ζ'.im ≠ 0 := by
      by_cases him0 : ζ.im = 0
      · have hcont : Continuous fun t : ℝ ↦ ζ * Complex.exp ((t : ℂ) * Complex.I) :=
          continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
            continuous_const))
        have ht0 : ζ * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) ∈ B p := by simpa using hζB
        have hopen_pre : IsOpen ((fun t : ℝ ↦ ζ * Complex.exp ((t : ℂ) * Complex.I)) ⁻¹' B p) :=
          Metric.isOpen_ball.preimage hcont
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 ht0
        let t : ℝ := min (δ / 2) (Real.pi / 2)
        have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
        have ht_lt_pi : t < Real.pi :=
          (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
        have ht_mem : t ∈ (fun s : ℝ ↦ ζ * Complex.exp ((s : ℂ) * Complex.I)) ⁻¹' B p := by
          refine hδ_sub (Metric.mem_ball.mpr ?_)
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        let ζ' : ℂ := ζ * Complex.exp ((t : ℂ) * Complex.I)
        have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ
        have hζ'_sph : ζ' ∈ unitCircle := by
          rw [mem_unitCircle_iff, norm_mul, hζ_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
        have hζ_re_ne : ζ.re ≠ 0 := by
          intro hre0
          have h0 : ζ = 0 := Complex.ext hre0 him0
          rw [h0, norm_zero] at hζ_norm
          norm_num at hζ_norm
        have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi
        have hζ'_im : ζ'.im ≠ 0 := by
          have him_eq : ζ'.im = ζ.re * Real.sin t := by
            dsimp [ζ']
            rw [Complex.mul_im, him0, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
          rw [him_eq]
          exact mul_ne_zero hζ_re_ne hsin_pos.ne'
        exact ⟨ζ', ht_mem, hζ'_sph, hζ'_im⟩
      · exact ⟨ζ, hζB, hζ, him0⟩
    have hdense := Metric.dense_iff.mp (ha p h_nonempty) w (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨_, hw_dist, z_k, ⟨hzB, hzD⟩, rfl⟩ := hdense
    refine ⟨z_k, hzD, ?_, hw_dist⟩
    have hzc : dist z_k c < r := Metric.mem_ball.mp hzB
    have htri : dist z_k ζ < 3 * r / 2 :=
      (dist_triangle z_k c ζ).trans_lt (by rw [dist_comm c ζ]; linarith)
    have hbound : 3 * r / 2 ≤ 1 / ((k : ℝ) + 1) := by
      dsimp [r, m]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [show ((2 * k + 2 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 by push_cast; ring]
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) hk1]
      linarith
    exact htri.trans_le hbound
  choose z hzD hz_dist hf_dist using h_step
  refine ⟨z, hzD, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hz_dist k).trans_le (le_trans ?_ hN.le)⟩
    gcongr
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hf_dist k).trans_le (le_trans ?_ hN.le)⟩
    gcongr

/-- **Breuer--Simon natural boundary proposition**: for a bounded nontrivial coefficient set
`Λ ⊆ ℂ` with `BaireSpace (ℕ → Λ)`, generically in `a : ℕ → Λ`, the power series `coeffSeries Λ a`
has convergence radius `1` and has the unit circle as a natural boundary. -/
theorem prop_BS {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ) (hΛ_nt : Λ.Nontrivial)
    [BaireSpace (ℕ → Λ)] :
    ∀ᶠ a in residual (ℕ → Λ),
      (coeffSeries Λ a).HasConvergenceRadius 1 ∧ (coeffSeries Λ a).HasNaturalBoundary := by
  have ⟨x, hx, y, hy, hxy⟩ := hΛ_nt
  have hc_ex : ∃ c ∈ Λ, c ≠ 0 := by
    by_cases hx0 : x = 0
    · refine ⟨y, hy, fun hy0 ↦ hxy (hx0.trans hy0.symm)⟩
    · exact ⟨x, hx, hx0⟩
  obtain ⟨c, hcΛ, hc0⟩ := hc_ex
  let r : ℝ := ‖c‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hc0)
  let E : ℕ → Set (ℕ → Λ) := fun N ↦ {a : ℕ → Λ | ∃ n ≥ N, r < ‖(a n : ℂ)‖}
  have hE_open : ∀ N : ℕ, IsOpen (E N) := by
    intro N
    have h_eq : E N = ⋃ n ∈ Set.Ici N,
        (fun a : ℕ → Λ ↦ (a n : ℂ)) ⁻¹' {z : ℂ | r < ‖z‖} := by
      ext a
      simp [E]
    rw [h_eq]
    refine isOpen_biUnion fun n hn ↦ ?_
    exact (isOpen_lt continuous_const continuous_norm).preimage
      (continuous_subtype_val.comp (continuous_apply n))
  have hE_dense : ∀ N : ℕ, Dense (E N) := by
    intro N
    rw [dense_iff_inter_open]
    rintro G hG ⟨a₀, ha₀⟩
    obtain ⟨K, hK_cyl⟩ := exists_cylinder_of_isOpen_pi hG ha₀
    let m : ℕ := max N (K + 1)
    let b : ℕ → Λ := fun n ↦ if n = m then ⟨c, hcΛ⟩ else a₀ n
    refine ⟨b, ?_, m, le_max_left N (K + 1), ?_⟩
    · refine hK_cyl b fun n hn ↦ ?_
      have hne : n ≠ m := by omega
      dsimp [b]
      exact ite_eq_right hne
    · have hbm : (b m : ℂ) = c := by simp [b]
      rw [hbm]
      dsimp [r]
      linarith [norm_pos_iff.mpr hc0]
  have hres_rad : ∀ᶠ a in residual (ℕ → Λ), (coeffSeries Λ a).HasConvergenceRadius 1 := by
    have h_inf : ∀ᶠ a in residual (ℕ → Λ), ∀ N : ℕ, ∃ n ≥ N, r < ‖(a n : ℂ)‖ :=
      Filter.mem_of_superset (countable_iInter_mem.mpr fun N ↦
        residual_of_dense_open (hE_open N) (hE_dense N)) fun a ha N ↦ Set.mem_iInter.mp ha N
    refine h_inf.mono fun a ha ↦ ?_
    rw [PowerSeries.hasConvergenceRadius_def]
    refine ⟨zero_lt_one, ?_, ?_⟩
    · intro z hz
      have hsum := summable_powerSeriesEval hΛ_bd a (mem_unitDisk_iff.mpr hz)
      simpa [coeff_coeffSeries] using hsum
    · intro z hz hsum
      have htend : Tendsto (fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖) atTop (𝓝 0) := by
        have hsum' : Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n := by
          simpa [coeff_coeffSeries] using hsum
        simpa using hsum'.tendsto_atTop_zero.norm
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hr_pos))
      obtain ⟨n, hnN, hnr⟩ := ha N
      have hzn : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz.le
      have hge : r < ‖(a n : ℂ) * z ^ n‖ := by
        rw [norm_mul, norm_pow]
        calc
          r < ‖(a n : ℂ)‖ := hnr
          _ = ‖(a n : ℂ)‖ * 1 := (mul_one _).symm
          _ ≤ ‖(a n : ℂ)‖ * ‖z‖ ^ n := mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
      exact (hge.trans (hN n hnN)).false
  have hcomb := hres_rad.and (corollary_universal_boundary hΛ_bd hΛ_nt)
  refine hcomb.mono fun a ⟨hrad, huniv⟩ ↦ ⟨hrad, ?_⟩
  rw [PowerSeries.hasNaturalBoundary_def]
  refine ⟨1, hrad, fun z₀ hz₀ hcont ↦ ?_⟩
  obtain ⟨W, g, hW_open, hz₀W, hg_an, hg_eq⟩ := PowerSeries.hasAnalyticContinuationAt_def.mp hcont
  obtain ⟨z, hzD, hz_tend, hf_tend⟩ := huniv z₀ (mem_unitCircle_iff.mpr hz₀) (g z₀ + 1)
  have hg_cont : ContinuousAt g z₀ := (hg_an z₀ hz₀W).continuousAt
  have hg_tend : Tendsto (fun k : ℕ ↦ g (z k)) atTop (𝓝 (g z₀)) := hg_cont.tendsto.comp hz_tend
  have hev_W : ∀ᶠ k : ℕ in atTop, z k ∈ W := hz_tend.eventually (hW_open.mem_nhds hz₀W)
  have hev_eq : ∀ᶠ k : ℕ in atTop, powerSeriesEval a (z k) = g (z k) := by
    refine hev_W.mono fun k hkW ↦ ?_
    have hkB : z k ∈ Metric.ball (0 : ℂ) 1 := by simpa [unitDisk_def] using hzD k
    rw [powerSeriesEval_eq_evalSeries]
    exact (hg_eq (z k) ⟨hkW, hkB⟩).symm
  have hf_tend' : Tendsto (fun k : ℕ ↦ powerSeriesEval a (z k)) atTop (𝓝 (g z₀)) :=
    hg_tend.congr' (hev_eq.mono fun k hk ↦ hk.symm)
  have heq : g z₀ + 1 = g z₀ := tendsto_nhds_unique hf_tend hf_tend'
  have h10 : (1 : ℂ) = 0 := by linear_combination heq
  exact one_ne_zero h10

end Papers.arxiv_2101_08654
