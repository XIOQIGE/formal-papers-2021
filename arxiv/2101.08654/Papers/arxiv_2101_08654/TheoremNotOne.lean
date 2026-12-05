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

public import Papers.arxiv_2101_08654.Defs

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2101_08654.HalfPlaneGeometry
import Papers.arxiv_2101_08654.Preliminary

/-!
# Generic Power Series Behavior at Argument `-1`

Formalizes the complete dichotomy at the boundary point `-1` for bounded coefficient sets
`Λ ⊆ ℂ`: if `Λ` is not contained in any real line, then for any open `U ⊆ unitDisk` with
`-1 ∈ closure U`, `powerSeriesEval a '' U` is generically dense and open in `ℂ`; conversely, if
`Λ` (nontrivial) is contained in a real line, then there exists an open `U ⊆ unitDisk` with
`-1 ∈ closure U` whose images under all `powerSeriesEval a` evade a fixed closed real half-plane.

## Main declarations

* `Papers.arxiv_2101_08654.thm_not_1_arguments_evade`: evasion of a closed real half-plane for
  some open `U ⊆ unitDisk` accumulating at `-1` when `Λ` lies in a real line.
* `Papers.arxiv_2101_08654.thm_not_1_arguments_dense_open`: generic density and openness of
  `powerSeriesEval a '' U` when `Λ` lies in no real line and `-1 ∈ closure U`.
* `Papers.arxiv_2101_08654.thm_not_1_arguments`: combined dichotomy statement matching the paper.
* `Papers.arxiv_2101_08654.thm_not_1_arguments_iff`: full logical equivalence characterization
  under the standing assumptions on `Λ`.

## Source correspondence

* `main.tex` (Section 1, lines 101--103; Section 4, lines
  372--434, ``):
  * `thm_not_1_arguments_evade`: real-line evasion half (`main.tex` lines 376--398).
  * `thm_not_1_arguments_dense_open`: non-real-line generic density and openness half (`main.tex`
    lines 400--434).
  * `thm_not_1_arguments`: full two-part theorem (`main.tex` lines 101--103).

## Formalization Notes

In `main.tex` Section 4 (line 429), the proof claims $\tau \in U$ can be chosen arbitrarily close to
$-1$ with $|\tau|^M = \varepsilon_0$ for an integer shift $M$, which fails in general
(`errata_exact_modulus_counterexample` in `Papers/arxiv_2101_08654/Errata.lean`); the Lean proof
replaces exact equality by the dyadic bound $\varepsilon_0 / 2 < \|\tau\|^M \le \varepsilon_0$
(see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology

/-! ### Real-line transformations and evasion half -/

section RealLineEvade

private lemma isRealLine_translate {L : Set ℂ} (hL : IsRealLine L) (c : ℂ) :
    IsRealLine ((· + c) '' L) := by
  obtain ⟨w, b, hw, rfl⟩ := isRealLine_iff.mp hL
  refine isRealLine_iff.mpr ⟨w, b + (w * c).re, hw, ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mul_add, Complex.add_re]
    linarith
  · intro hz
    refine ⟨z - c, ?_, sub_add_cancel z c⟩
    rw [mul_sub, Complex.sub_re]
    linarith

private lemma isRealLine_smul {L : Set ℂ} (hL : IsRealLine L) {c : ℂ} (hc : c ≠ 0) :
    IsRealLine ((c * ·) '' L) := by
  obtain ⟨w, b, hw, rfl⟩ := isRealLine_iff.mp hL
  refine isRealLine_iff.mpr ⟨w * c⁻¹, b, mul_ne_zero hw (inv_ne_zero hc), ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [mul_assoc, ← mul_assoc c⁻¹ c y, inv_mul_cancel₀ hc, one_mul]
  · intro hz
    refine ⟨c⁻¹ * z, ?_, ?_⟩
    · rwa [← mul_assoc]
    · rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Complex.add_im, ih]

private lemma abs_pow_im_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |(z ^ n).im| ≤ (n : ℝ) * |z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Complex.mul_im]
    have h1 : |(z ^ n).re| ≤ 1 := (Complex.abs_re_le_norm (z ^ n)).trans (by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz)
    have h2 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    have htri : |(z ^ n).re * z.im + (z ^ n).im * z.re| ≤
        |(z ^ n).re| * |z.im| + |(z ^ n).im| * |z.re| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    have hmul1 : |(z ^ n).re| * |z.im| ≤ 1 * |z.im| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg z.im)
    have hmul2 : |(z ^ n).im| * |z.re| ≤ ((n : ℝ) * |z.im|) * 1 :=
      mul_le_mul ih h2 (abs_nonneg z.re) (by positivity)
    calc
      |(z ^ n).re * z.im + (z ^ n).im * z.re|
          ≤ 1 * |z.im| + ((n : ℝ) * |z.im|) * 1 := htri.trans (add_le_add hmul1 hmul2)
      _ = ((n + 1 : ℕ) : ℝ) * |z.im| := by push_cast; ring

private lemma real_coeffSet_evade {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_im : ∀ x ∈ Λ, x.im = 0) :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (-1 : ℂ) ∈ closure U ∧ (1 : ℂ) ∉ closure U ∧
      ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
        Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isBounded hΛ_bd
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let r : ℕ → ℝ := fun k ↦ 1 - δ k / 2
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 2 := fun k ↦ by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; linarith [hδ_le k]
  have hr_lt : ∀ k, r k < 1 := fun k ↦ by dsimp [r]; linarith [hδ_pos k]
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, M * r k ^ (N + 1) / (1 - r k) < 1 := fun k ↦ by
    have htend0 : Tendsto (fun N : ℕ ↦ r k ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hr_pos k).le (hr_lt k)).comp
        (tendsto_add_atTop_nat 1)
    have htend : Tendsto (fun N : ℕ ↦ M * r k ^ (N + 1) / (1 - r k)) atTop (𝓝 0) := by
      simpa [zero_mul, zero_div] using (htend0.const_mul M).div_const (1 - r k)
    exact (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  let N_of : ℕ → ℕ := fun k ↦ Classical.choose (hN_ex k)
  have hN_spec : ∀ k : ℕ, M * r k ^ (N_of k + 1) / (1 - r k) < 1 :=
    fun k ↦ Classical.choose_spec (hN_ex k)
  let ε_of : ℕ → ℝ := fun k ↦
    min (δ k / 2) (1 / (M * ((N_of k : ℝ) + 1) * (N_of k : ℝ) + 1))
  have hε_pos : ∀ k, 0 < ε_of k := fun k ↦ by
    dsimp [ε_of]
    exact lt_min (half_pos (hδ_pos k)) (by positivity)
  let U_of : ℕ → Set ℂ := fun k ↦ {z : ℂ | -1 + δ k < z.re ∧ z.re < 0 ∧ |z.im| < ε_of k}
  let U : Set ℂ := ⋃ k : ℕ, U_of k
  have hU_open : IsOpen U := by
    refine isOpen_iUnion fun k ↦ ?_
    have h1 : IsOpen {z : ℂ | -1 + δ k < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | |z.im| < ε_of k} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter h3)
  have hnorm_lt : ∀ k : ℕ, ∀ z ∈ U_of k, ‖z‖ < r k := by
    intro k z hz
    rcases hz with ⟨hre1, hre2, him⟩
    have hre_sq : z.re ^ 2 < (1 - δ k) ^ 2 := by
      have h1 : -(1 - δ k) < z.re := by linarith
      nlinarith
    have him_le : |z.im| < δ k / 2 := him.trans_le (min_le_left _ _)
    have him_sq : z.im ^ 2 < (δ k / 2) ^ 2 := by
      have hsq : z.im ^ 2 = |z.im| ^ 2 := (sq_abs z.im).symm
      rw [hsq]
      nlinarith [abs_nonneg z.im]
    have hdiff : 0 < δ k * (1 - δ k) := mul_pos (hδ_pos k) (by linarith [hδ_le k])
    have hsq_lt : ‖z‖ ^ 2 < r k ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [r]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (hr_pos k).le hsq_lt
  have hU_sub : U ⊆ unitDisk := by
    intro z hz
    rw [mem_iUnion] at hz
    obtain ⟨k, hzk⟩ := hz
    exact mem_unitDisk_iff.mpr ((hnorm_lt k z hzk).trans (hr_lt k))
  have hU_acc : (-1 : ℂ) ∈ closure U := by
    let seq : ℕ → ℂ := fun k ↦ ((-1 + 3 / (2 * ((k : ℝ) + 2)) : ℝ) : ℂ)
    have htend0 : Tendsto (fun k : ℕ ↦ 3 / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using h0.const_mul (3 / 2 : ℝ)
      exact hmul.congr fun k ↦ by field_simp
    have htend : Tendsto seq atTop (𝓝 (-1 : ℂ)) := by
      have hr_tend : Tendsto (fun k : ℕ ↦ (-1 : ℝ) + 3 / (2 * ((k : ℝ) + 2))) atTop (𝓝 (-1)) := by
        simpa using tendsto_const_nhds.add htend0
      have hc_tend :
          Tendsto (fun k : ℕ ↦ ((-1 + 3 / (2 * ((k : ℝ) + 2)) : ℝ) : ℂ)) atTop
            (𝓝 ((-1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (-1)).comp hr_tend
      simpa [seq] using hc_tend
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ mem_iUnion.mpr ⟨k, ?_⟩)
    refine ⟨?_, ?_, ?_⟩
    · have hlt : δ k < 3 / (2 * ((k : ℝ) + 2)) := by
        dsimp [δ]
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ hpos (by positivity)]
        linarith
      simp only [seq, Complex.ofReal_re]
      linarith
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : 3 / (2 * ((k : ℝ) + 2)) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      simp only [seq, Complex.ofReal_re]
      linarith
    · simp only [seq, Complex.ofReal_im, abs_zero]
      exact hε_pos k
  have h1_notin : (1 : ℂ) ∉ closure U := by
    have hsub_le : U ⊆ {z : ℂ | z.re ≤ 0} := by
      intro z hz
      rw [mem_iUnion] at hz
      obtain ⟨k, _, hre2, _⟩ := hz
      exact hre2.le
    have hclosed : IsClosed {z : ℂ | z.re ≤ 0} := isClosed_le Complex.continuous_re continuous_const
    intro hmem
    have hle : ((1 : ℂ).re) ≤ 0 := closure_minimal hsub_le hclosed hmem
    norm_num at hle
  let H : Set ℂ := {w : ℂ | (Complex.I * w).re ≤ -2}
  have hH : IsClosedRealHalfPlane H :=
    isClosedRealHalfPlane_iff.mpr ⟨Complex.I, -2, Complex.I_ne_zero, rfl⟩
  refine ⟨U, hU_open, hU_sub, hU_acc, h1_notin, H, hH, ?_⟩
  rw [Set.disjoint_left]
  rintro w hw_img hw_H
  rw [Set.mem_iUnion] at hw_img
  obtain ⟨a, z, hzU, rfl⟩ := hw_img
  rw [mem_iUnion] at hzU
  obtain ⟨k, hzk⟩ := hzU
  have hz_disk : z ∈ unitDisk := hU_sub (mem_iUnion.mpr ⟨k, hzk⟩)
  have hz_rk : ‖z‖ < r k := hnorm_lt k z hzk
  have hz_le1 : ‖z‖ ≤ 1 := hz_rk.le.trans (hr_lt k).le
  let N : ℕ := N_of k
  rw [powerSeriesEval_split hΛ_bd a hz_disk N] at hw_H
  let pref : ℂ := ∑ n ∈ Finset.range (N + 1), (a n : ℂ) * z ^ n
  let tail : ℂ := ∑' n : ℕ, (a (n + (N + 1)) : ℂ) * z ^ (n + (N + 1))
  have hpref_im : |pref.im| < 1 := by
    dsimp [pref]
    rw [im_finset_sum]
    have hterm : ∀ n ∈ Finset.range (N + 1), |((a n : ℂ) * z ^ n).im| ≤ M * ((N : ℝ) * |z.im|) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have him0 : (a n : ℂ).im = 0 := hΛ_im (a n) (a n).2
      rw [Complex.mul_im, him0, zero_mul, add_zero, abs_mul]
      have hare : |(a n : ℂ).re| ≤ M := (Complex.abs_re_le_norm (a n : ℂ)).trans (hM _ (a n).2)
      have hpow : |(z ^ n).im| ≤ (N : ℝ) * |z.im| := by
        refine (abs_pow_im_le hz_le1 n).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hn) (abs_nonneg z.im)
      exact mul_le_mul hare hpow (abs_nonneg _) hM0
    have hsum1 : |∑ n ∈ Finset.range (N + 1), ((a n : ℂ) * z ^ n).im| ≤
        (M * ((N : ℝ) + 1) * (N : ℝ)) * |z.im| := by
      calc
        |∑ n ∈ Finset.range (N + 1), ((a n : ℂ) * z ^ n).im|
            ≤ ∑ n ∈ Finset.range (N + 1), |((a n : ℂ) * z ^ n).im| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.range (N + 1), M * ((N : ℝ) * |z.im|) := Finset.sum_le_sum hterm
        _ = ((N + 1 : ℕ) : ℝ) * (M * ((N : ℝ) * |z.im|)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = (M * ((N : ℝ) + 1) * (N : ℝ)) * |z.im| := by push_cast; ring
    have hzim : |z.im| < ε_of k := hzk.2.2
    have hzim_le : |z.im| ≤ 1 / (M * ((N : ℝ) + 1) * (N : ℝ) + 1) :=
      hzim.le.trans (min_le_right _ _)
    have hprod_le : (M * ((N : ℝ) + 1) * (N : ℝ)) * |z.im| ≤
        (M * ((N : ℝ) + 1) * (N : ℝ)) / (M * ((N : ℝ) + 1) * (N : ℝ) + 1) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hzim_le (by positivity)
    have hlt1 : (M * ((N : ℝ) + 1) * (N : ℝ)) / (M * ((N : ℝ) + 1) * (N : ℝ) + 1) < 1 :=
      div_lt_one (by positivity) |>.mpr (by linarith)
    exact hsum1.trans_lt (hprod_le.trans_lt hlt1)
  have htail_im : |tail.im| < 1 := by
    have hnorm := norm_tsum_tail_powerSeriesEval_le hM a hz_disk N
    have hcomp : M * ‖z‖ ^ (N + 1) / (1 - ‖z‖) ≤ M * r k ^ (N + 1) / (1 - r k) := by
      refine div_le_div₀ (mul_nonneg hM0 (pow_nonneg (hr_pos k).le _)) ?_
        (sub_pos.mpr (hr_lt k)) (by linarith [hz_rk.le])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_rk.le (N + 1)) hM0
    have htail_lt : ‖tail‖ < 1 := hnorm.trans_lt (hcomp.trans_lt (hN_spec k))
    exact (Complex.abs_im_le_norm tail).trans_lt htail_lt
  rw [Set.mem_ofPred_eq, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    at hw_H
  have him_lt : (pref + tail).im < 2 := by
    rw [Complex.add_im]
    linarith [(abs_lt.mp hpref_im).2, (abs_lt.mp htail_im).2]
  linarith

/-- If a bounded nontrivial coefficient set `Λ ⊆ ℂ` is contained in a real line, then there
exists an open subset `U ⊆ unitDisk` with `-1 ∈ closure U` and a closed real half-plane `H`
such that `powerSeriesEval a '' U` is disjoint from `H` for every `a : ℕ → Λ`. -/
theorem thm_not_1_arguments_evade {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_nt : Λ.Nontrivial) (hL : ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (-1 : ℂ) ∈ closure U ∧
      ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
        Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H := by
  obtain ⟨L, hL_line, hΛL⟩ := hL
  obtain ⟨l₀, hl₀, l₁, hl₁, hne⟩ := hΛ_nt
  let c₁ : ℂ := -l₀
  let Λ₁ : Set ℂ := (· + c₁) '' Λ
  let c₂ : ℂ := (l₁ - l₀)⁻¹
  have hc₂ : c₂ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne.symm)
  let Λ₂ : Set ℂ := (c₂ * ·) '' Λ₁
  have hΛ₁_bd : Bornology.IsBounded Λ₁ := isBounded_image_add hΛ_bd c₁
  have hΛ₂_bd : Bornology.IsBounded Λ₂ := isBounded_image_mul hΛ₁_bd c₂
  have h0_Λ₂ : (0 : ℂ) ∈ Λ₂ := by
    refine ⟨l₀ + c₁, ⟨l₀, hl₀, rfl⟩, ?_⟩
    simp [c₁]
  have h1_Λ₂ : (1 : ℂ) ∈ Λ₂ := by
    refine ⟨l₁ + c₁, ⟨l₁, hl₁, rfl⟩, ?_⟩
    have hdiff : l₁ + c₁ = l₁ - l₀ := by simp [c₁, sub_eq_add_neg]
    rw [hdiff]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)
  have hL₂ : ∃ L₂ : Set ℂ, IsRealLine L₂ ∧ Λ₂ ⊆ L₂ := by
    refine ⟨(c₂ * ·) '' ((· + c₁) '' L), isRealLine_smul (isRealLine_translate hL_line c₁) hc₂, ?_⟩
    intro z hz
    rcases hz with ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + c₁, ⟨x, hΛL hx, rfl⟩, rfl⟩
  have hΛ₂_im : ∀ x ∈ Λ₂, x.im = 0 := by
    by_contra hnot
    push Not at hnot
    exact (not_contained_in_realLine_iff h0_Λ₂ h1_Λ₂).mpr hnot hL₂
  obtain ⟨U, hU_open, hU_sub, hU_acc, h1_notin, H₂, hH₂, hdisj₂⟩ :=
    real_coeffSet_evade hΛ₂_bd hΛ₂_im
  have hev₁ : ∃ H₁ : Set ℂ, IsClosedRealHalfPlane H₁ ∧
      Disjoint (⋃ a : ℕ → Λ₁, powerSeriesEval a '' U) H₁ := by
    obtain ⟨H₁, hH₁, hdisj₁⟩ :=
      translate_mul_evade hΛ₂_bd hU_sub ⟨H₂, hH₂, hdisj₂⟩ (inv_ne_zero hc₂)
    have hset_eq : (c₂⁻¹ * ·) '' Λ₂ = Λ₁ := by
      ext z
      simp only [Λ₂, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        simpa [hc₂] using hx
      · intro hz
        exact ⟨c₂ * z, ⟨z, hz, rfl⟩, by simp [hc₂]⟩
    refine ⟨H₁, hH₁, ?_⟩
    rw [Set.disjoint_left]
    rintro w hw hwH₁
    rw [Set.mem_iUnion] at hw
    obtain ⟨a₁, z, hzU, rfl⟩ := hw
    let a₂ : ℕ → ((c₂⁻¹ * ·) '' Λ₂) := fun n ↦ ⟨(a₁ n : ℂ), hset_eq.symm ▸ (a₁ n).2⟩
    have heval : powerSeriesEval a₂ z = powerSeriesEval a₁ z := by
      simp only [powerSeriesEval_def]
      rfl
    exact Set.disjoint_left.mp hdisj₁ (Set.mem_iUnion.mpr ⟨a₂, z, hzU, heval⟩) hwH₁
  obtain ⟨H, hH, hdisj⟩ := translate_add_evade hΛ₁_bd hU_sub h1_notin hev₁ (-c₁)
  have hset_eq : (· + -c₁) '' Λ₁ = Λ := by
    ext z
    simp only [Λ₁, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hz
      exact ⟨z + c₁, ⟨z, hz, rfl⟩, by simp⟩
  refine ⟨U, hU_open, hU_sub, hU_acc, H, hH, ?_⟩
  rw [Set.disjoint_left]
  rintro w hw hwH
  rw [Set.mem_iUnion] at hw
  obtain ⟨a₀, z, hzU, rfl⟩ := hw
  let a₁ : ℕ → ((· + -c₁) '' Λ₁) := fun n ↦ ⟨(a₀ n : ℂ), hset_eq.symm ▸ (a₀ n).2⟩
  have heval : powerSeriesEval a₁ z = powerSeriesEval a₀ z := by
    simp only [powerSeriesEval_def]
    rfl
  exact Set.disjoint_left.mp hdisj (Set.mem_iUnion.mpr ⟨a₁, z, hzU, heval⟩) hwH

end RealLineEvade

/-! ### Non-real-line density and openness half -/

section NonRealLineDenseOpen

private lemma signIndexSet_mem_ge {base : ℕ} {a : ℤ} {j : ℕ}
    (hj : j ∈ (Finset.range a.natAbs).image (fun i ↦ 2 * (base + i) + if 0 ≤ a then 0 else 1)) :
    2 * base ≤ j := by
  rw [Finset.mem_image] at hj
  obtain ⟨i, _, rfl⟩ := hj
  omega

private lemma signIndexSet_mem_lt {base : ℕ} {a : ℤ} {j : ℕ}
    (hj : j ∈ (Finset.range a.natAbs).image (fun i ↦ 2 * (base + i) + if 0 ≤ a then 0 else 1)) :
    j < 2 * (base + a.natAbs) := by
  rw [Finset.mem_image] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  rw [Finset.mem_range] at hi
  split_ifs <;> omega

private lemma signIndexSet_eval_neg_one (base : ℕ) (a : ℤ) :
    ∑ j ∈ (Finset.range a.natAbs).image (fun i ↦ 2 * (base + i) + if 0 ≤ a then 0 else 1),
      (-1 : ℂ) ^ j = (a : ℂ) := by
  have hinj : Function.Injective (fun i ↦ 2 * (base + i) + if 0 ≤ a then 0 else 1) := by
    intro i₁ i₂ h
    dsimp at h
    split_ifs at h <;> omega
  rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  by_cases ha : 0 ≤ a
  · have hterm : ∀ i ∈ Finset.range a.natAbs,
        (-1 : ℂ) ^ (2 * (base + i) + if 0 ≤ a then 0 else 1) = 1 := by
      intro i _
      rw [ite_eq_left ha, add_zero, pow_mul, neg_one_sq, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast a.natAbs, Int.natAbs_of_nonneg ha]
  · have hterm : ∀ i ∈ Finset.range a.natAbs,
        (-1 : ℂ) ^ (2 * (base + i) + if 0 ≤ a then 0 else 1) = -1 := by
      intro i _
      rw [ite_eq_right ha, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg_one]
    have ha_eq : -(a.natAbs : ℤ) = a := by omega
    exact_mod_cast ha_eq

private lemma exists_lattice_round_bound {μ : ℂ} (hμ_im : μ.im ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∃ a b : ℤ,
      ‖((a : ℂ) + (b : ℂ) * μ) - z‖ ≤ (1 + ‖μ‖) / 2 ∧
      |(a : ℝ)| ≤ R + (R / |μ.im| + 1 / 2) * ‖μ‖ + 1 / 2 ∧
      |(b : ℝ)| ≤ R / |μ.im| + 1 / 2 := by
  let b : ℤ := round (z.im / μ.im)
  let a : ℤ := round (z.re - (b : ℝ) * μ.re)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · let d : ℂ := ((a : ℂ) + (b : ℂ) * μ) - z
    change ‖d‖ ≤ (1 + ‖μ‖) / 2
    have hd_re : |d.re| ≤ 1 / 2 := by
      have heq : d.re = -((z.re - (b : ℝ) * μ.re) - (a : ℝ)) := by
        simp [d]
        ring
      rw [heq, abs_neg]
      exact abs_sub_round (z.re - (b : ℝ) * μ.re)
    have hd_im : |d.im| ≤ ‖μ‖ / 2 := by
      have heq : d.im = -(μ.im * (z.im / μ.im - (b : ℝ))) := by
        simp [d, mul_sub, mul_div_cancel₀ _ hμ_im]
        ring
      rw [heq, abs_neg, abs_mul]
      have h1 : |μ.im| ≤ ‖μ‖ := Complex.abs_im_le_norm μ
      have h2 : |z.im / μ.im - (b : ℝ)| ≤ 1 / 2 := abs_sub_round (z.im / μ.im)
      calc
        |μ.im| * |z.im / μ.im - (b : ℝ)| ≤ ‖μ‖ * (1 / 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg μ)
        _ = ‖μ‖ / 2 := by ring
    exact (Complex.norm_le_abs_re_add_abs_im d).trans (by linarith)
  · have hb_le : |(b : ℝ)| ≤ R / |μ.im| + 1 / 2 := by
      have hsub : |(b : ℝ) - z.im / μ.im| ≤ 1 / 2 := by
        simpa [abs_sub_comm] using abs_sub_round (z.im / μ.im)
      have hzim : |z.im / μ.im| ≤ R / |μ.im| := by
        rw [abs_div]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz) (abs_nonneg μ.im)
      have htri : |(b : ℝ)| ≤ |(b : ℝ) - z.im / μ.im| + |z.im / μ.im| := by
        simpa using abs_add_le ((b : ℝ) - z.im / μ.im) (z.im / μ.im)
      linarith
    have ha_sub : |(a : ℝ) - (z.re - (b : ℝ) * μ.re)| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (z.re - (b : ℝ) * μ.re)
    have htri1 : |(a : ℝ)| ≤ |(a : ℝ) - (z.re - (b : ℝ) * μ.re)| + |z.re - (b : ℝ) * μ.re| := by
      simpa using abs_add_le ((a : ℝ) - (z.re - (b : ℝ) * μ.re)) (z.re - (b : ℝ) * μ.re)
    have htri2 : |z.re - (b : ℝ) * μ.re| ≤ |z.re| + |(b : ℝ)| * |μ.re| := by
      calc
        |z.re - (b : ℝ) * μ.re| ≤ |z.re| + |((b : ℝ) * μ.re)| := abs_sub _ _
        _ = |z.re| + |(b : ℝ)| * |μ.re| := by rw [abs_mul]
    have hzre : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
    have hprod : |(b : ℝ)| * |μ.re| ≤ (R / |μ.im| + 1 / 2) * ‖μ‖ :=
      mul_le_mul hb_le (Complex.abs_re_le_norm μ) (abs_nonneg μ.re) (by positivity)
    linarith
  · have hsub : |(b : ℝ) - z.im / μ.im| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (z.im / μ.im)
    have hzim : |z.im / μ.im| ≤ R / |μ.im| := by
      rw [abs_div]
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz) (abs_nonneg μ.im)
    have htri : |(b : ℝ)| ≤ |(b : ℝ) - z.im / μ.im| + |z.im / μ.im| := by
      simpa using abs_add_le ((b : ℝ) - z.im / μ.im) (z.im / μ.im)
    linarith

private lemma isOpen_targetSet {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ) (U : Set ℂ)
    (hU_sub : U ⊆ unitDisk) (w : ℂ) (ε : ℝ) :
    IsOpen {a : ℕ → Λ | ∃ τ ∈ U, ‖powerSeriesEval a τ - w‖ < ε} := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨τ, hτU, hτ_dist⟩
  have hτ_disk : τ ∈ unitDisk := hU_sub hτU
  have hτ_lt : ‖τ‖ < 1 := mem_unitDisk_iff.mp hτ_disk
  let η : ℝ := ε - ‖powerSeriesEval a τ - w‖
  have hη : 0 < η := sub_pos.mpr hτ_dist
  obtain ⟨N, hN⟩ := exists_nat_tail_norm_lt hΛ_bd hτ_disk (div_pos hη (by norm_num : (0 : ℝ) < 4))
  let δ : ℝ := η / (2 * ((N + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  let S : Set (ℕ → Λ) :=
    Set.pi (Finset.range (N + 1) : Set ℕ) fun n ↦ {x : Λ | ‖(x : ℂ) - (a n : ℂ)‖ < δ}
  have hS_open : IsOpen S := by
    refine isOpen_set_pi (Finset.finite_toSet _) fun n _ ↦ ?_
    have hcont : Continuous fun x : Λ ↦ ‖(x : ℂ) - (a n : ℂ)‖ :=
      (continuous_subtype_val.sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have haS : a ∈ S := by
    intro n _
    simp [hδ]
  refine Filter.mem_of_superset (hS_open.mem_nhds haS) fun a' ha' ↦ ⟨τ, hτU, ?_⟩
  rw [powerSeriesEval_split hΛ_bd a' hτ_disk N]
  let P_diff : ℂ :=
    (∑ n ∈ Finset.range (N + 1), (a' n : ℂ) * τ ^ n) -
      (∑ n ∈ Finset.range (N + 1), (a n : ℂ) * τ ^ n)
  let T' : ℂ := ∑' n : ℕ, (a' (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))
  let T : ℂ := ∑' n : ℕ, (a (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))
  have hP_lt : ‖P_diff‖ < η / 2 := by
    have hsum_eq : P_diff =
        ∑ n ∈ Finset.range (N + 1), ((a' n : ℂ) - (a n : ℂ)) * τ ^ n := by
      dsimp [P_diff]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum_eq]
    have hterm : ∀ n ∈ Finset.range (N + 1), ‖((a' n : ℂ) - (a n : ℂ)) * τ ^ n‖ < δ := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hn' : n ∈ (Finset.range (N + 1) : Set ℕ) := by simpa using hn
      have ha'n : ‖(a' n : ℂ) - (a n : ℂ)‖ < δ := ha' n hn'
      rw [norm_mul, norm_pow]
      have hpow : ‖τ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg τ) hτ_lt.le
      exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans_lt ha'n
    calc
      ‖∑ n ∈ Finset.range (N + 1), ((a' n : ℂ) - (a n : ℂ)) * τ ^ n‖
          ≤ ∑ n ∈ Finset.range (N + 1), ‖((a' n : ℂ) - (a n : ℂ)) * τ ^ n‖ :=
            norm_sum_le _ _
      _ < ∑ _n ∈ Finset.range (N + 1), δ :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ hterm
      _ = ((N + 1 : ℕ) : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = η / 2 := by
            dsimp [δ]
            have hNpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hNpos]
  have hT'_lt : ‖T'‖ < η / 4 := hN a'
  have hT_lt : ‖T‖ < η / 4 := hN a
  have hdiff_split :
      ((∑ n ∈ Finset.range (N + 1), (a' n : ℂ) * τ ^ n) + T') - w =
        (P_diff + (T' - T)) + (powerSeriesEval a τ - w) := by
    rw [powerSeriesEval_split hΛ_bd a hτ_disk N]
    dsimp [P_diff, T', T]
    ring
  rw [hdiff_split]
  have h1 : ‖P_diff + (T' - T)‖ ≤ ‖P_diff‖ + (‖T'‖ + ‖T‖) :=
    (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_sub_le _ _))
  have h2 : ‖(P_diff + (T' - T)) + (powerSeriesEval a τ - w)‖ ≤
      ‖P_diff + (T' - T)‖ + ‖powerSeriesEval a τ - w‖ := norm_add_le _ _
  linarith

private lemma dense_targetSet_of_zero_one_im {Λ : Set ℂ} (h0 : (0 : ℂ) ∈ Λ) (h1 : (1 : ℂ) ∈ Λ)
    {μ : ℂ} (hμ : μ ∈ Λ) (hμ_im : μ.im ≠ 0) {U : Set ℂ}
    (hU_sub : U ⊆ unitDisk) (hU_acc : (-1 : ℂ) ∈ closure U) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Dense {a : ℕ → Λ | ∃ τ ∈ U, ‖powerSeriesEval a τ - w‖ < ε} := by
  classical
  rw [dense_iff_inter_open]
  intro V hV_open hV_ne
  obtain ⟨a₀, ha₀V⟩ := hV_ne
  obtain ⟨I, u, hu, hIu⟩ := (isOpen_pi_iff.mp hV_open) a₀ ha₀V
  let N : ℕ := I.sup id
  let G : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * z ^ n
  let w' : ℂ := w - G (-1)
  let ε₀ : ℝ := min (1 / 2) (ε / (5 * (2 + ‖μ‖)))
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (by norm_num) (by positivity)
  have hε₀_lt : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε₀_bound : ε₀ * (2 + ‖μ‖) ≤ ε / 5 := by
    calc
      ε₀ * (2 + ‖μ‖) ≤ (ε / (5 * (2 + ‖μ‖))) * (2 + ‖μ‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 5 := by
          have hpos : (0 : ℝ) < 2 + ‖μ‖ := by positivity
          field_simp [hpos.ne']
  let R : ℝ := 2 * (‖w'‖ + 1) / ε₀
  have hR_nonneg : 0 ≤ R := by positivity
  obtain ⟨m_R, hm_R⟩ :=
    exists_nat_gt (R + (R / |μ.im| + 1 / 2) * ‖μ‖ + 1 / 2 + R / |μ.im| + 1)
  let S₁ : ℤ → Finset ℕ := fun a ↦
    (Finset.range a.natAbs).image (fun i ↦ 2 * (N + 1 + i) + if 0 ≤ a then 0 else 1)
  let Sμ : ℤ → Finset ℕ := fun b ↦
    (Finset.range b.natAbs).image (fun i ↦ 2 * (N + 1 + m_R + i) + if 0 ≤ b then 0 else 1)
  let pairs : Finset (ℤ × ℤ) :=
    Finset.Ioo (-(m_R : ℤ)) (m_R : ℤ) ×ˢ Finset.Ioo (-(m_R : ℤ)) (m_R : ℤ)
  let F : ℤ × ℤ → ℂ → ℂ := fun p z ↦ (∑ j ∈ S₁ p.1, z ^ j) + μ * (∑ j ∈ Sμ p.2, z ^ j)
  let W₁ : Set ℂ := {z : ℂ | 1 / 2 < ‖z‖}
  let W₂ : Set ℂ := {z : ℂ | ‖G z - G (-1)‖ < ε / 4}
  let W₃ : Set ℂ := ⋂ p ∈ pairs, {z : ℂ | ‖F p z - F p (-1)‖ < 1 / 2}
  let W : Set ℂ := W₁ ∩ (W₂ ∩ W₃)
  have hW_open : IsOpen W := by
    have hW₁ : IsOpen W₁ := isOpen_lt continuous_const continuous_norm
    have hG_cont : Continuous G := by dsimp [G]; fun_prop
    have hW₂ : IsOpen W₂ := isOpen_lt (hG_cont.sub continuous_const).norm continuous_const
    have hW₃ : IsOpen W₃ := by
      refine isOpen_biInter_finset fun p _ ↦ ?_
      have hF_cont : Continuous (F p) := by dsimp [F]; fun_prop
      exact isOpen_lt (hF_cont.sub continuous_const).norm continuous_const
    exact hW₁.inter (hW₂.inter hW₃)
  have hW_neg1 : (-1 : ℂ) ∈ W := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [W₁, Set.mem_ofPred_eq, norm_neg, norm_one]
      norm_num
    · simp only [W₂, Set.mem_ofPred_eq, sub_self, norm_zero]
      positivity
    · simp only [W₃, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, norm_zero]
      intro _ _
      norm_num
  have hUW_ne : (U ∩ W).Nonempty := by
    obtain ⟨τ, hτW, hτU⟩ := mem_closure_iff_nhds.mp hU_acc W (hW_open.mem_nhds hW_neg1)
    exact ⟨τ, hτU, hτW⟩
  obtain ⟨τ, hτU, hτW₁, hτW₂, hτW₃⟩ := hUW_ne
  have hτ_disk : τ ∈ unitDisk := hU_sub hτU
  have hτ_lt1 : ‖τ‖ < 1 := mem_unitDisk_iff.mp hτ_disk
  have hτ_gt_half : 1 / 2 < ‖τ‖ := hτW₁
  have hτ_pos : 0 < ‖τ‖ := by linarith
  have hτ_ne : τ ≠ 0 := norm_pos_iff.mp hτ_pos
  have hM_ex : ∃ m : ℕ, ‖τ‖ ^ m ≤ ε₀ := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hτ_pos.le hτ_lt1
    exact ((htend.eventually (gt_mem_nhds hε₀_pos)).mono fun _ h ↦ h.le).exists
  let M : ℕ := Nat.find hM_ex
  have hM_le : ‖τ‖ ^ M ≤ ε₀ := Nat.find_spec hM_ex
  have hM_ne0 : M ≠ 0 := by
    intro h0M
    have h1_le : 1 ≤ ε₀ := by simpa [h0M] using hM_le
    linarith
  have hM_gt : ε₀ / 2 < ‖τ‖ ^ M := by
    have hlt : M - 1 < M := Nat.sub_lt (Nat.pos_of_ne_zero hM_ne0) Nat.one_pos
    have hprev : ε₀ < ‖τ‖ ^ (M - 1) := lt_of_not_ge (Nat.find_min hM_ex hlt)
    have heq : ‖τ‖ ^ M = ‖τ‖ ^ (M - 1) * ‖τ‖ := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hM_ne0)]
    rw [heq]
    nlinarith
  let z : ℂ := w' / τ ^ M
  have hz_le_R : ‖z‖ ≤ R := by
    have hpow_ne : ‖τ‖ ^ M ≠ 0 := pow_ne_zero M hτ_pos.ne'
    have hdiv : ‖w'‖ / ‖τ‖ ^ M ≤ ‖w'‖ / (ε₀ / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg w') (half_pos hε₀_pos) hM_gt.le
    have heq : ‖w'‖ / (ε₀ / 2) = 2 * ‖w'‖ / ε₀ := by ring
    have hlt_R : 2 * ‖w'‖ / ε₀ ≤ R := by
      dsimp [R]
      gcongr
      linarith
    calc
      ‖z‖ = ‖w'‖ / ‖τ‖ ^ M := by rw [norm_div, norm_pow]
      _ ≤ ‖w'‖ / (ε₀ / 2) := hdiv
      _ = 2 * ‖w'‖ / ε₀ := heq
      _ ≤ R := hlt_R
  obtain ⟨a, b, hd_le, ha_le, hb_le⟩ := exists_lattice_round_bound hμ_im hR_nonneg hz_le_R
  have ha_lt : |(a : ℝ)| < (m_R : ℝ) := by
    have h1 : R + (R / |μ.im| + 1 / 2) * ‖μ‖ + 1 / 2 ≤
        R + (R / |μ.im| + 1 / 2) * ‖μ‖ + 1 / 2 + R / |μ.im| + 1 := by
      have : 0 ≤ R / |μ.im| := div_nonneg hR_nonneg (abs_nonneg μ.im)
      linarith
    linarith
  have hb_lt : |(b : ℝ)| < (m_R : ℝ) := by
    have h1 : 0 ≤ R := hR_nonneg
    have h2 : 0 ≤ (R / |μ.im| + 1 / 2) * ‖μ‖ := mul_nonneg (by positivity) (norm_nonneg μ)
    linarith
  have ha_Ioo : a ∈ Finset.Ioo (-(m_R : ℤ)) (m_R : ℤ) := by
    rw [Finset.mem_Ioo]
    rcases abs_lt.mp ha_lt with ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hb_Ioo : b ∈ Finset.Ioo (-(m_R : ℤ)) (m_R : ℤ) := by
    rw [Finset.mem_Ioo]
    rcases abs_lt.mp hb_lt with ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hp_mem : (a, b) ∈ pairs := Finset.mem_product.mpr ⟨ha_Ioo, hb_Ioo⟩
  have hF_dist : ‖F (a, b) τ - F (a, b) (-1)‖ < 1 / 2 := by
    have hmem := Set.mem_iInter.mp hτW₃ (a, b)
    exact (Set.mem_iInter.mp hmem) hp_mem
  have hF_neg1 : F (a, b) (-1) = (a : ℂ) + (b : ℂ) * μ := by
    dsimp [F, S₁, Sμ]
    rw [signIndexSet_eval_neg_one (N + 1) a, signIndexSet_eval_neg_one (N + 1 + m_R) b]
    ring
  have hF_z : ‖F (a, b) τ - z‖ < 2 + ‖μ‖ := by
    have htri : ‖F (a, b) τ - z‖ ≤
        ‖F (a, b) τ - F (a, b) (-1)‖ + ‖((a : ℂ) + (b : ℂ) * μ) - z‖ := by
      have hsplit : F (a, b) τ - z =
          (F (a, b) τ - F (a, b) (-1)) + (((a : ℂ) + (b : ℂ) * μ) - z) := by
        rw [hF_neg1]
        ring
      rw [hsplit]
      exact norm_add_le _ _
    linarith [norm_nonneg μ]
  have hpow_M_F : ‖τ ^ M * F (a, b) τ - w'‖ < ε / 4 := by
    have hsplit : τ ^ M * F (a, b) τ - w' = τ ^ M * (F (a, b) τ - z) := by
      dsimp [z]
      have hpow_ne : τ ^ M ≠ 0 := pow_ne_zero M hτ_ne
      field_simp [hpow_ne]
    rw [hsplit, norm_mul, norm_pow]
    have hpos : 0 < ‖τ‖ ^ M := pow_pos hτ_pos M
    have h1 : ‖τ‖ ^ M * ‖F (a, b) τ - z‖ < ‖τ‖ ^ M * (2 + ‖μ‖) :=
      mul_lt_mul_of_pos_left hF_z hpos
    have h2 : ‖τ‖ ^ M * (2 + ‖μ‖) ≤ ε₀ * (2 + ‖μ‖) :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    linarith
  have ha_nat_lt : a.natAbs < m_R := by
    rw [Finset.mem_Ioo] at ha_Ioo
    omega
  have hS_disj : Disjoint (S₁ a) (Sμ b) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hlt := signIndexSet_mem_lt hj1
    have hge := signIndexSet_mem_ge hj2
    omega
  let J₁ : Finset ℕ := (S₁ a).image (· + M)
  let Jμ : Finset ℕ := (Sμ b).image (· + M)
  have hJ_disj : Disjoint J₁ Jμ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_image] at hj1 hj2
    obtain ⟨t₁, ht₁, rfl⟩ := hj1
    obtain ⟨t₂, ht₂, h_eq⟩ := hj2
    have ht_eq : t₁ = t₂ := by omega
    subst ht_eq
    exact Finset.disjoint_left.mp hS_disj ht₁ ht₂
  have hJ₁_gt : ∀ j ∈ J₁, N < j := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hge := signIndexSet_mem_ge ht
    omega
  have hJμ_gt : ∀ j ∈ Jμ, N < j := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hge := signIndexSet_mem_ge ht
    omega
  let seq : ℕ → Λ := fun n ↦
    if n ≤ N then a₀ n
    else if n ∈ J₁ then ⟨1, h1⟩
    else if n ∈ Jμ then ⟨μ, hμ⟩
    else ⟨0, h0⟩
  have hseq_V : seq ∈ V := by
    refine hIu fun i hi ↦ ?_
    have hiN : i ≤ N := Finset.le_sup (f := id) hi
    have heq : seq i = a₀ i := by simp [seq, hiN]
    rw [heq]
    exact (hu i hi).2
  let K : ℕ := max N ((J₁ ∪ Jμ).sup id)
  have hseq_zero : ∀ n : ℕ, n ∉ Finset.range (K + 1) → (seq n : ℂ) * τ ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn_gt_N : ¬ n ≤ N := by
      have : N ≤ K := le_max_left _ _
      omega
    have hn_J₁ : n ∉ J₁ := by
      intro hmem
      have hle : n ≤ (J₁ ∪ Jμ).sup id := Finset.le_sup (f := id) (Finset.mem_union_left _ hmem)
      have hleK : (J₁ ∪ Jμ).sup id ≤ K := le_max_right _ _
      omega
    have hn_Jμ : n ∉ Jμ := by
      intro hmem
      have hle : n ≤ (J₁ ∪ Jμ).sup id := Finset.le_sup (f := id) (Finset.mem_union_right _ hmem)
      have hleK : (J₁ ∪ Jμ).sup id ≤ K := le_max_right _ _
      omega
    simp [seq, hn_gt_N, hn_J₁, hn_Jμ]
  have heval_seq : powerSeriesEval seq τ = G τ + τ ^ M * F (a, b) τ := by
    rw [powerSeriesEval_def, tsum_eq_sum hseq_zero]
    have hsplit_range : Finset.range (K + 1) =
        Finset.range (N + 1) ∪ Finset.Ico (N + 1) (K + 1) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have : N ≤ K := le_max_left _ _
      omega
    have hdisj_range : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) (K + 1)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_range] at hn1
      rw [Finset.mem_Ico] at hn2
      omega
    rw [hsplit_range, Finset.sum_union hdisj_range]
    have hpref_sum : (∑ n ∈ Finset.range (N + 1), (seq n : ℂ) * τ ^ n) = G τ := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      simp [seq, Nat.le_of_lt_succ hn]
    have hJ₁_sub : J₁ ⊆ Finset.Ico (N + 1) (K + 1) := by
      intro j hj
      rw [Finset.mem_Ico]
      have h1' := hJ₁_gt j hj
      have h2' : j ≤ (J₁ ∪ Jμ).sup id := Finset.le_sup (f := id) (Finset.mem_union_left _ hj)
      have h3' : (J₁ ∪ Jμ).sup id ≤ K := le_max_right _ _
      omega
    have hJμ_sub : Jμ ⊆ Finset.Ico (N + 1) (K + 1) := by
      intro j hj
      rw [Finset.mem_Ico]
      have h1' := hJμ_gt j hj
      have h2' : j ≤ (J₁ ∪ Jμ).sup id := Finset.le_sup (f := id) (Finset.mem_union_right _ hj)
      have h3' : (J₁ ∪ Jμ).sup id ≤ K := le_max_right _ _
      omega
    have htail_sum : (∑ n ∈ Finset.Ico (N + 1) (K + 1), (seq n : ℂ) * τ ^ n) =
        τ ^ M * F (a, b) τ := by
      have hsub : J₁ ∪ Jμ ⊆ Finset.Ico (N + 1) (K + 1) := Finset.union_subset hJ₁_sub hJμ_sub
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_union hJ_disj]
        have hs1 : (∑ n ∈ J₁, (seq n : ℂ) * τ ^ n) = τ ^ M * ∑ j ∈ S₁ a, τ ^ j := by
          dsimp [J₁]
          rw [Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hgt : N < j + M := by
            have hge := signIndexSet_mem_ge hj
            omega
          have hleN : ¬ j + M ≤ N := by omega
          have hmemJ₁ : j + M ∈ J₁ := Finset.mem_image_of_mem _ hj
          simp only [seq, ite_eq_right hleN, ite_eq_left hmemJ₁, one_mul]
          rw [pow_add, mul_comm]
        have hs2 : (∑ n ∈ Jμ, (seq n : ℂ) * τ ^ n) =
            μ * (τ ^ M * ∑ j ∈ Sμ b, τ ^ j) := by
          dsimp [Jμ]
          rw [Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hgt : N < j + M := by
            have hge := signIndexSet_mem_ge hj
            omega
          have hleN : ¬ j + M ≤ N := by omega
          have hnotJ₁ : j + M ∉ J₁ :=
            Finset.disjoint_right.mp hJ_disj (Finset.mem_image_of_mem _ hj)
          have hmemJμ : j + M ∈ Jμ := Finset.mem_image_of_mem _ hj
          simp only [seq, ite_eq_right hleN, ite_eq_right hnotJ₁, ite_eq_left hmemJμ]
          rw [pow_add]
          ring
        rw [hs1, hs2]
        dsimp [F]
        ring
      · intro n hn hnot
        rw [Finset.mem_Ico] at hn
        rw [Finset.mem_union, not_or] at hnot
        have hleN : ¬ n ≤ N := by omega
        simp [seq, hleN, hnot.1, hnot.2]
    rw [hpref_sum, htail_sum]
  refine ⟨seq, hseq_V, τ, hτU, ?_⟩
  rw [heval_seq]
  have hsplit : G τ + τ ^ M * F (a, b) τ - w = (G τ - G (-1)) + (τ ^ M * F (a, b) τ - w') := by
    dsimp [w']
    ring
  rw [hsplit]
  have hG_dist : ‖G τ - G (-1)‖ < ε / 4 := hτW₂
  have htri : ‖(G τ - G (-1)) + (τ ^ M * F (a, b) τ - w')‖ ≤
      ‖G τ - G (-1)‖ + ‖τ ^ M * F (a, b) τ - w'‖ := norm_add_le _ _
  linarith

@[nolint unusedArguments]
private lemma dense_of_zero_one_im {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    [BaireSpace (ℕ → Λ)] (h0 : (0 : ℂ) ∈ Λ) (h1 : (1 : ℂ) ∈ Λ)
    {μ : ℂ} (hμ : μ ∈ Λ) (hμ_im : μ.im ≠ 0) {U : Set ℂ}
    (hU_sub : U ⊆ unitDisk) (hU_acc : (-1 : ℂ) ∈ closure U) :
    ∀ᶠ a in residual (ℕ → Λ), Dense (powerSeriesEval a '' U) := by
  let S : ℚ × ℚ × ℕ → Set (ℕ → Λ) := fun q ↦
    {a : ℕ → Λ |
      ∃ τ ∈ U, ‖powerSeriesEval a τ - ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I)‖ <
        1 / ((q.2.2 : ℝ) + 1)}
  have hS_res : ∀ q : ℚ × ℚ × ℕ, S q ∈ residual (ℕ → Λ) := fun q ↦
    residual_of_dense_open
      (isOpen_targetSet hΛ_bd U hU_sub ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I)
        (1 / ((q.2.2 : ℝ) + 1)))
      (dense_targetSet_of_zero_one_im h0 h1 hμ hμ_im hU_sub hU_acc
        ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) (by positivity))
  have hall : ∀ᶠ a in residual (ℕ → Λ), ∀ q : ℚ × ℚ × ℕ, a ∈ S q :=
    eventually_countable_forall.mpr hS_res
  refine hall.mono fun a ha ↦ ?_
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨p, hp⟩ := Rat.denseRange_cast.exists_dist_lt w.re (div_pos hε (by norm_num : (0 : ℝ) < 4))
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt w.im (div_pos hε (by norm_num : (0 : ℝ) < 4))
  obtain ⟨τ, hτU, hτ_dist⟩ := ha (p, q, k)
  refine ⟨powerSeriesEval a τ, ?_, τ, hτU, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let z : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hzw : ‖z - w‖ < ε / 2 := by
    have hre : |(z - w).re| < ε / 4 := by
      simpa [z, Real.dist_eq, abs_sub_comm] using hp
    have him : |(z - w).im| < ε / 4 := by
      simpa [z, Real.dist_eq, abs_sub_comm] using hq
    exact (Complex.norm_le_abs_re_add_abs_im (z - w)).trans_lt (by linarith)
  have hsplit : powerSeriesEval a τ - w = (powerSeriesEval a τ - z) + (z - w) := by ring
  rw [hsplit]
  have h1' : ‖powerSeriesEval a τ - z‖ < ε / 2 := hτ_dist.trans hk
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma nontrivial_of_not_contained_in_realLine {Λ : Set ℂ}
    (hnot : ¬ ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) : Λ.Nontrivial := by
  by_contra hsub
  rw [Set.not_nontrivial_iff] at hsub
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact hnot ⟨{z : ℂ | ((1 : ℂ) * z).re = 0},
      isRealLine_iff.mpr ⟨1, 0, one_ne_zero, rfl⟩, Set.empty_subset _⟩
  · refine hnot ⟨{z : ℂ | ((1 : ℂ) * z).re = p.re},
      isRealLine_iff.mpr ⟨1, p.re, one_ne_zero, rfl⟩, fun z hz ↦ ?_⟩
    rw [hsub hz hp]
    simp

/-- If a bounded coefficient set `Λ ⊆ ℂ` with `BaireSpace (ℕ → Λ)` is not contained in any
real line and `U ⊆ unitDisk` is open with `-1 ∈ closure U`, then for a residual set of
`a : ℕ → Λ`, the image `powerSeriesEval a '' U` is dense and open in `ℂ`. -/
theorem thm_not_1_arguments_dense_open {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    [BaireSpace (ℕ → Λ)] (hnot : ¬ ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ unitDisk)
    (hU_acc : (-1 : ℂ) ∈ closure U) :
    ∀ᶠ a in residual (ℕ → Λ),
      Dense (powerSeriesEval a '' U) ∧ IsOpen (powerSeriesEval a '' U) := by
  have hΛ_nt : Λ.Nontrivial := nontrivial_of_not_contained_in_realLine hnot
  obtain ⟨l₀, hl₀, l₁, hl₁, hne⟩ := hΛ_nt
  let c₁ : ℂ := -l₀
  let Λ₁ : Set ℂ := (· + c₁) '' Λ
  let c₂ : ℂ := (l₁ - l₀)⁻¹
  have hc₂ : c₂ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne.symm)
  let Λ₂ : Set ℂ := (c₂ * ·) '' Λ₁
  have hΛ₁_bd : Bornology.IsBounded Λ₁ := isBounded_image_add hΛ_bd c₁
  have hΛ₂_bd : Bornology.IsBounded Λ₂ := isBounded_image_mul hΛ₁_bd c₂
  have _ : BaireSpace (ℕ → Λ₁) := baireSpace_pi_image_add c₁
  have _ : BaireSpace (ℕ → Λ₂) := baireSpace_pi_image_mul hc₂
  have h0_Λ₂ : (0 : ℂ) ∈ Λ₂ := by
    refine ⟨l₀ + c₁, ⟨l₀, hl₀, rfl⟩, ?_⟩
    simp [c₁]
  have h1_Λ₂ : (1 : ℂ) ∈ Λ₂ := by
    refine ⟨l₁ + c₁, ⟨l₁, hl₁, rfl⟩, ?_⟩
    have hdiff : l₁ + c₁ = l₁ - l₀ := by simp [c₁, sub_eq_add_neg]
    rw [hdiff]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)
  have hnot₂ : ¬ ∃ L₂ : Set ℂ, IsRealLine L₂ ∧ Λ₂ ⊆ L₂ := by
    rintro ⟨L₂, hL₂, hsub₂⟩
    refine hnot ⟨(· + (-c₁)) '' ((c₂⁻¹ * ·) '' L₂),
      isRealLine_translate (isRealLine_smul hL₂ (inv_ne_zero hc₂)) (-c₁), ?_⟩
    intro x hx
    have hx₂ : c₂ * (x + c₁) ∈ L₂ := hsub₂ ⟨x + c₁, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x + c₁, ⟨c₂ * (x + c₁), hx₂, ?_⟩, ?_⟩
    · simp [hc₂]
    · simp
  obtain ⟨μ, hμ, hμ_im⟩ := (not_contained_in_realLine_iff h0_Λ₂ h1_Λ₂).mp hnot₂
  let U_k : ℕ → Set ℂ := fun k ↦ U ∩ Metric.ball (-1 : ℂ) (1 / ((k : ℝ) + 2))
  have hUk_sub_U : ∀ k : ℕ, U_k k ⊆ U := fun _ ↦ Set.inter_subset_left
  have hUk_sub : ∀ k : ℕ, U_k k ⊆ unitDisk := fun k ↦ (hUk_sub_U k).trans hU_sub
  have hUk_dec : ∀ k : ℕ, U_k (k + 1) ⊆ U_k k := by
    intro k z ⟨hzU, hzb⟩
    refine ⟨hzU, Metric.ball_subset_ball ?_ hzb⟩
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hUk_diam : Tendsto (fun k : ℕ ↦ Metric.diam (U_k k)) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, Metric.diam (U_k k) ≤ 2 * (1 / ((k : ℝ) + 2)) := by
      intro k
      have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
      exact (Metric.diam_mono Set.inter_subset_right Metric.isBounded_ball).trans
        (Metric.diam_ball hpos)
    have htend0 : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun _ ↦ Metric.diam_nonneg) hle
  have hUk_n1 : ∀ k : ℕ, (1 : ℂ) ∉ closure (U_k k) := by
    intro k hmem
    have hsub_cl : U_k k ⊆ Metric.closedBall (-1 : ℂ) (1 / 2) := by
      intro z ⟨_, hzb⟩
      have h12 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (Metric.ball_subset_ball h12).trans Metric.ball_subset_closedBall hzb
    have hcl_mem := closure_minimal hsub_cl Metric.isClosed_closedBall hmem
    rw [Metric.mem_closedBall, dist_eq_norm,
      show (1 : ℂ) - (-1 : ℂ) = 2 by ring, Complex.norm_two] at hcl_mem
    linarith
  have hUk_acc : ∀ k : ℕ, (-1 : ℂ) ∈ closure (U_k k) := by
    intro k
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hpos : 0 < min δ (1 / ((k : ℝ) + 2)) := lt_min hδ (by positivity)
    obtain ⟨z, hzU, hzd⟩ := Metric.mem_closure_iff.mp hU_acc _ hpos
    refine ⟨z, ⟨hzU, ?_⟩, hzd.trans_le (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_comm]
    exact hzd.trans_le (min_le_right _ _)
  have hres₂ : ∀ᶠ d in residual (ℕ → Λ₂), ∀ k : ℕ, Dense (powerSeriesEval d '' U_k k) :=
    eventually_countable_forall.mpr fun k ↦
      dense_of_zero_one_im hΛ₂_bd h0_Λ₂ h1_Λ₂ hμ hμ_im (hUk_sub k) (hUk_acc k)
  have hres₁ : ∀ᶠ b in residual (ℕ → Λ₁), ∀ k : ℕ, Dense (powerSeriesEval b '' U_k k) := by
    have hres_mul := (eventually_residual_coeffMul_iff hc₂).mp hres₂
    refine hres_mul.mono fun b hb k ↦ ?_
    have htr := translate_mult (hb k) (inv_ne_zero hc₂)
    have heval_eq : powerSeriesEval (coeffMul c₂⁻¹ (coeffMul c₂ b)) = powerSeriesEval b := by
      ext z
      simp [powerSeriesEval_def, hc₂]
    rwa [heval_eq] at htr
  have hres₀ : ∀ᶠ a in residual (ℕ → Λ), Dense (powerSeriesEval a '' U) := by
    have hres_add := (eventually_residual_coeffAdd_iff c₁).mp hres₁
    refine hres_add.mono fun a ha ↦ ?_
    have htr := translate_add_shrink hΛ₁_bd hUk_sub hUk_dec hUk_diam hUk_n1 ha (-c₁) 0
    have heval_eq : powerSeriesEval (coeffAdd (-c₁) (coeffAdd c₁ a)) = powerSeriesEval a := by
      ext z
      simp [powerSeriesEval_def]
    rw [heval_eq] at htr
    exact htr.mono (Set.image_mono (hUk_sub_U 0))
  refine hres₀.mono fun a ha ↦ ⟨ha, isOpen_image_of_dense hΛ_bd a hU_open hU_sub ha⟩

end NonRealLineDenseOpen

/-! ### Main dichotomy theorems -/

/-- Dichotomy for generic power series on open subsets `U ⊆ unitDisk` accumulating at `-1`:
when `Λ` is bounded, nontrivial, and `BaireSpace (ℕ → Λ)` holds, `Λ` not lying in a real line
gives generic density and openness of `powerSeriesEval a '' U`, while `Λ` lying in a real line
produces an open `U ⊆ unitDisk` accumulating at `-1` whose images evade a closed real
half-plane. -/
theorem thm_not_1_arguments {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_nt : Λ.Nontrivial) [BaireSpace (ℕ → Λ)] :
    ((¬ ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) →
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ unitDisk → (-1 : ℂ) ∈ closure U →
        ∀ᶠ a in residual (ℕ → Λ),
          Dense (powerSeriesEval a '' U) ∧ IsOpen (powerSeriesEval a '' U)) ∧
    ((∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) →
      ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (-1 : ℂ) ∈ closure U ∧
        ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
          Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H) :=
  ⟨fun hnot _ hU_open hU_sub hU_acc ↦
      thm_not_1_arguments_dense_open hΛ_bd hnot hU_open hU_sub hU_acc,
   fun hL ↦ thm_not_1_arguments_evade hΛ_bd hΛ_nt hL⟩

/-- Under the standing assumptions `Bornology.IsBounded Λ`, `Λ.Nontrivial`, and
`BaireSpace (ℕ → Λ)`, `Λ` is not contained in any real line if and only if every open
`U ⊆ unitDisk` with `-1 ∈ closure U` has generically dense and open image under
`powerSeriesEval a`. -/
theorem thm_not_1_arguments_iff {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_nt : Λ.Nontrivial) [BaireSpace (ℕ → Λ)] :
    (¬ ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) ↔
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ unitDisk → (-1 : ℂ) ∈ closure U →
        ∀ᶠ a in residual (ℕ → Λ),
          Dense (powerSeriesEval a '' U) ∧ IsOpen (powerSeriesEval a '' U) := by
  constructor
  · intro hnot _ hU_open hU_sub hU_acc
    exact thm_not_1_arguments_dense_open hΛ_bd hnot hU_open hU_sub hU_acc
  · intro hall hL
    obtain ⟨U, hU_open, hU_sub, hU_acc, H, hH, hdisj⟩ :=
      thm_not_1_arguments_evade hΛ_bd hΛ_nt hL
    have hres := hall hU_open hU_sub hU_acc
    have hdense_res : Dense {a : ℕ → Λ | Dense (powerSeriesEval a '' U) ∧
        IsOpen (powerSeriesEval a '' U)} :=
      dense_of_mem_residual hres
    obtain ⟨l₀, hl₀, _⟩ := hΛ_nt
    have _ : Nonempty Λ := ⟨⟨l₀, hl₀⟩⟩
    obtain ⟨a, ha_dense, _⟩ := hdense_res.nonempty
    obtain ⟨w, b, hw, rfl⟩ := isClosedRealHalfPlane_iff.mp hH
    let V : Set ℂ := {z : ℂ | (w * z).re < b}
    have hV_open : IsOpen V :=
      isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const
    have hV_ne : V.Nonempty := by
      refine ⟨((b - 1 : ℝ) : ℂ) * w⁻¹, ?_⟩
      simp only [V, Set.mem_ofPred_eq]
      rw [← mul_assoc, mul_comm w ((b - 1 : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀ hw, mul_one,
        Complex.ofReal_re]
      linarith
    obtain ⟨z, hz_V, hz_img⟩ := ha_dense.inter_open_nonempty V hV_open hV_ne
    have hmem_union : z ∈ ⋃ a' : ℕ → Λ, powerSeriesEval a' '' U :=
      Set.mem_iUnion.mpr ⟨a, hz_img⟩
    have hmem_H : z ∈ {z : ℂ | (w * z).re ≤ b} :=
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz_V))
    exact Set.disjoint_left.mp hdisj hmem_union hmem_H

end Papers.arxiv_2101_08654
