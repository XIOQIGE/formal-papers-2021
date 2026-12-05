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
public import Papers.arxiv_2101_08654.HalfPlaneGeometry

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas

/-!
# Generic Power Series Near 1 and Half-Plane Containment

Characterization of the boundary behaviour near $1 \in S$ of generic power series with bounded
coefficients $\Lambda \subseteq \mathbb{C}$, formalizing Section 5 of `arXiv:2101.08654`
(*Generic power series on subsets of the unit disk*).

## Main declarations

* `Papers.arxiv_2101_08654.thm_all_arguments_evade`: when $\Lambda$ is contained in a closed
  half-plane `originHalfPlane α`, there exists an open $U \subseteq D$ accumulating at $1$ such
  that all power series $f_{\bm{\lambda}}(U)$ evade a common closed real half-plane.
* `Papers.arxiv_2101_08654.thm_all_arguments_dense_open`: when $\Lambda$ is not contained in any
  `originHalfPlane α` (and $\Lambda^{\mathbb{N}}$ is a Baire space), for every open $U \subseteq D$
  with $1 \in \overline{U}$, generically $f_{\bm{\lambda}}(U)$ is dense and open in $\mathbb{C}$.
* `Papers.arxiv_2101_08654.thm_all_arguments`: combined equivalence-style statement pairing both
  directions.

## Source correspondence

* `main.tex`:
  * `` (lines 105--107) and Section 5 (lines 437--472).

## Formalization Notes

Three proof-text discrepancies in `main.tex` Section 5 (line 454 $D_r \subseteq V$ vs $P$,
line 456 Minkowski sum $\sum_{i=1}^m P = V + \sum_{i=1}^{m-1} P$, and line 461 exact
$|\tau|^M = \varepsilon_0$) are documented with counterexamples in
`README.md#formalization-notes` and `Papers/arxiv_2101_08654/Errata.lean`, and bypassed via
valid proofs (`exists_finset_sum_approx_of_zero_mem_interior` and
$\varepsilon_0 / 2 < \|\tau\|^{N+M} \le \varepsilon_0$).
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology

/-! ### Part 1: Evasion when `Λ` lies in an origin-centered closed half-plane -/

private lemma norm_pow_sub_one_le {w : ℂ} (hw : ‖w - 1‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - 1‖ ≤ (n : ℝ) * ‖w - 1‖ * 2 ^ n := by
  have hw_norm : ‖w‖ ≤ 2 := by
    calc
      ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simpa using add_le_add_right hw 1
      _ = 2 := by norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : w ^ (n + 1) - 1 = w ^ n * (w - 1) + (w ^ n - 1) := by ring
    have hpow_le : ‖w ^ n‖ ≤ 2 ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg w) hw_norm n
    calc
      ‖w ^ (n + 1) - 1‖ ≤ ‖w ^ n * (w - 1)‖ + ‖w ^ n - 1‖ := hsplit ▸ norm_add_le _ _
      _ = ‖w ^ n‖ * ‖w - 1‖ + ‖w ^ n - 1‖ := by rw [norm_mul]
      _ ≤ 2 ^ n * ‖w - 1‖ + (n : ℝ) * ‖w - 1‖ * 2 ^ n :=
        add_le_add (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) ih
      _ = ((n : ℝ) + 1) * ‖w - 1‖ * 2 ^ n := by ring
      _ ≤ ((n : ℝ) + 1) * ‖w - 1‖ * 2 ^ (n + 1) := by
        have hnonneg : 0 ≤ ((n : ℝ) + 1) * ‖w - 1‖ := by positivity
        have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        exact mul_le_mul_of_nonneg_left h2 hnonneg
      _ = (((n + 1 : ℕ) : ℝ) * ‖w - 1‖ * 2 ^ (n + 1)) := by push_cast; ring

private lemma sector_pow_bounds {z : ℂ} {ε δ : ℝ} (hz_re : 0 < z.re) (hz_le : z.re ≤ 1)
    (hz_im : |z.im| ≤ ε * z.re) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {N : ℕ}
    (hε_bound : ((N : ℝ) + 1) * ε * 2 ^ (N + 1) ≤ min (1 / 2) δ) :
    ∀ n ≤ N, 0 ≤ (z ^ n).re ∧ |(z ^ n).im| ≤ δ := by
  let t : ℝ := z.im / z.re
  let w : ℂ := 1 + (t : ℂ) * Complex.I
  have ht_abs : |t| ≤ ε := by
    dsimp [t]
    rw [abs_div, abs_of_pos hz_re]
    exact (div_le_iff₀ hz_re).mpr hz_im
  have hw_sub : ‖w - 1‖ ≤ ε := by
    have hsub : w - 1 = (t : ℂ) * Complex.I := by dsimp [w]; ring
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact ht_abs
  have hw_sub_le1 : ‖w - 1‖ ≤ 1 := hw_sub.trans hε1
  have hz_eq : z = (z.re : ℂ) * w := by
    dsimp [w, t]
    apply Complex.ext
    · simp
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.one_im, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        add_zero, zero_add]
      exact (mul_div_cancel₀ z.im hz_re.ne').symm
  intro n hn
  have hn_cast : (n : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast hn.trans (Nat.le_succ N)
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ (N + 1) :=
    pow_le_pow_right₀ (by norm_num) (hn.trans (Nat.le_succ N))
  have hwn_sub : ‖w ^ n - 1‖ ≤ min (1 / 2) δ := by
    calc
      ‖w ^ n - 1‖ ≤ (n : ℝ) * ‖w - 1‖ * 2 ^ n := norm_pow_sub_one_le hw_sub_le1 n
      _ ≤ ((N : ℝ) + 1) * ε * 2 ^ (N + 1) := by
        have h1 : (n : ℝ) * ‖w - 1‖ ≤ ((N : ℝ) + 1) * ε :=
          mul_le_mul hn_cast hw_sub (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 h2n (by positivity) (by positivity)
      _ ≤ min (1 / 2) δ := hε_bound
  have hwn_re : 0 ≤ (w ^ n).re := by
    have hre_abs : |(w ^ n - 1).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans (hwn_sub.trans (min_le_left _ _))
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre_abs
    linarith
  have hwn_im : |(w ^ n).im| ≤ δ := by
    have him_abs : |(w ^ n - 1).im| ≤ δ :=
      (Complex.abs_im_le_norm _).trans (hwn_sub.trans (min_le_right _ _))
    simpa using him_abs
  have hzn_eq : z ^ n = ((z.re ^ n : ℝ) : ℂ) * w ^ n := by
    conv_lhs => rw [hz_eq]
    rw [mul_pow, ← Complex.ofReal_pow]
  have hxn_nonneg : 0 ≤ z.re ^ n := pow_nonneg hz_re.le n
  have hxn_le : z.re ^ n ≤ 1 := pow_le_one₀ hz_re.le hz_le
  constructor
  · rw [hzn_eq, Complex.re_ofReal_mul]
    exact mul_nonneg hxn_nonneg hwn_re
  · rw [hzn_eq, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hxn_nonneg]
    exact (mul_le_mul_of_nonneg_right hxn_le (abs_nonneg _)).trans (by simpa using hwn_im)

private lemma thm_all_arguments_evade_rightHalfPlane {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hΛ_re : Λ ⊆ {z : ℂ | 0 ≤ z.re}) :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (1 : ℂ) ∈ closure U ∧
      ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
        Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isBounded hΛ_bd
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  let R : ℕ → ℝ := fun k ↦ (r k + 1) / 2
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp [r]
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hr_lt_R : ∀ k : ℕ, r k < R k := fun k ↦ by
    dsimp [R, r]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hR_lt_one : ∀ k : ℕ, R k < 1 := fun k ↦ by
    dsimp [R, r]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦ (hr_pos k).trans (hr_lt_R k)
  have hN_exists : ∀ k : ℕ, ∃ N : ℕ, M * R k ^ (N + 1) / (1 - R k) ≤ 1 := by
    intro k
    have htend : Tendsto (fun N : ℕ ↦ M * R k ^ (N + 1) / (1 - R k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ R k ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hR_pos k).le (hR_lt_one k)).comp
          (tendsto_add_atTop_nat 1)
      simpa [zero_mul, zero_div] using (h0.const_mul M).div_const (1 - R k)
    exact (htend.eventually (Iic_mem_nhds zero_lt_one)).exists
  choose N hN using hN_exists
  let δ : ℕ → ℝ := fun k ↦ 1 / (((N k : ℝ) + 1) * (M + 1))
  let ε : ℕ → ℝ := fun k ↦
    min (min 1 ((R k - r k) / r k))
      ((min (1 / 2) (δ k)) / (((N k : ℝ) + 1) * 2 ^ (N k + 1)))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by
    dsimp [ε]
    have h1 : 0 < (R k - r k) / r k := div_pos (sub_pos.mpr (hr_lt_R k)) (hr_pos k)
    have h2 : 0 < min (1 / 2) (δ k) := lt_min (by norm_num) (hδ_pos k)
    have h3 : 0 < min (1 / 2) (δ k) / (((N k : ℝ) + 1) * 2 ^ (N k + 1)) := by positivity
    exact lt_min (lt_min one_pos h1) h3
  have hε_le_one : ∀ k : ℕ, ε k ≤ 1 := fun k ↦ (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_R : ∀ k : ℕ, ε k ≤ (R k - r k) / r k :=
    fun k ↦ (min_le_left _ _).trans (min_le_right _ _)
  have hε_bound : ∀ k : ℕ,
      ((N k : ℝ) + 1) * ε k * 2 ^ (N k + 1) ≤ min (1 / 2) (δ k) := by
    intro k
    have hle : ε k ≤ min (1 / 2) (δ k) / (((N k : ℝ) + 1) * 2 ^ (N k + 1)) :=
      min_le_right _ _
    have hpos : (0 : ℝ) < ((N k : ℝ) + 1) * 2 ^ (N k + 1) := by positivity
    calc
      ((N k : ℝ) + 1) * ε k * 2 ^ (N k + 1)
          = ε k * (((N k : ℝ) + 1) * 2 ^ (N k + 1)) := by ring
      _ ≤ min (1 / 2) (δ k) := (le_div_iff₀ hpos).mp hle
  let Uk : ℕ → Set ℂ := fun k ↦
    {z : ℂ | 0 < z.re ∧ z.re < r k ∧ |z.im| < ε k * z.re}
  let U : Set ℂ := ⋃ k : ℕ, Uk k
  have hUk_open : ∀ k : ℕ, IsOpen (Uk k) := by
    intro k
    have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < r k} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | |z.im| < ε k * z.re} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im)
        (continuous_const.mul Complex.continuous_re)
    simpa [Uk, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hU_open : IsOpen U := isOpen_iUnion hUk_open
  have hUk_sub_R : ∀ k : ℕ, ∀ z ∈ Uk k, ‖z‖ < R k := by
    intro k z ⟨hz_pos, hz_lt, hz_im⟩
    have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := by
      calc
        ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
    have hr_bound : r k * (1 + ε k) ≤ R k := by
      have h1 : 1 + ε k ≤ 1 + (R k - r k) / r k := by linarith [hε_le_R k]
      calc
        r k * (1 + ε k) ≤ r k * (1 + (R k - r k) / r k) :=
          mul_le_mul_of_nonneg_left h1 (hr_pos k).le
        _ = R k := by
          field_simp [(hr_pos k).ne']
          ring
    have hz_sum : z.re + |z.im| < r k * (1 + ε k) := by
      have h1 : z.re + |z.im| < z.re * (1 + ε k) := by linarith
      have h2 : z.re * (1 + ε k) < r k * (1 + ε k) :=
        mul_lt_mul_of_pos_right hz_lt (by linarith [hε_pos k])
      exact h1.trans h2
    calc
      ‖z‖ ≤ |z.re| + |z.im| := hnorm_le
      _ = z.re + |z.im| := by rw [abs_of_pos hz_pos]
      _ < r k * (1 + ε k) := hz_sum
      _ ≤ R k := hr_bound
  have hU_sub : U ⊆ unitDisk := by
    intro z hzU
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzU
    rw [mem_unitDisk_iff]
    exact (hUk_sub_R k z hzk).trans (hR_lt_one k)
  have hU_acc : (1 : ℂ) ∈ closure U := by
    let seq : ℕ → ℂ := fun k ↦ ((1 - 2 / ((k : ℝ) + 3) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
      have h0 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) := by
        have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 2)).congr fun k ↦ ?_
          dsimp
          push_cast
          ring
        have hmul : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / ((k : ℝ) + 3))) atTop (𝓝 (0 : ℝ)) := by
          simpa using hbase.const_mul (2 : ℝ)
        exact hmul.congr fun k ↦ by ring
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 / ((k : ℝ) + 3)) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub h0
      exact (Complex.continuous_ofReal.tendsto 1).comp h1
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ Set.mem_iUnion.mpr ⟨k, ?_⟩)
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hinv_lt : 1 / ((k : ℝ) + 2) < 2 / ((k : ℝ) + 3) :=
      (div_lt_div_iff₀ hk2 hk3).mpr (by linarith)
    have hinv_le : 2 / ((k : ℝ) + 3) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hre_pos : 0 < (seq k).re := by
      dsimp [seq]
      linarith
    have hre_lt : (seq k).re < r k := by
      dsimp [seq, r]
      exact sub_lt_sub_left hinv_lt 1
    have him_lt : |(seq k).im| < ε k * (seq k).re := by
      dsimp [seq]
      rw [abs_zero]
      exact mul_pos (hε_pos k) hre_pos
    exact ⟨hre_pos, hre_lt, him_lt⟩
  let H : Set ℂ := {z : ℂ | ((1 : ℂ) * z).re ≤ -3}
  refine ⟨U, hU_open, hU_sub, hU_acc, H,
    isClosedRealHalfPlane_iff.mpr ⟨1, -3, one_ne_zero, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ hy hyH
  rw [Set.mem_iUnion] at hy
  obtain ⟨a, z, hzU, rfl⟩ := hy
  obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzU
  have hzD : z ∈ unitDisk := hU_sub hzU
  have hzR : ‖z‖ < R k := hUk_sub_R k z hzk
  have hzk_re_le : z.re ≤ 1 := by
    have h := (hzk.2.1).trans ((hr_lt_R k).trans (hR_lt_one k))
    exact h.le
  have hpow_bds := sector_pow_bounds hzk.1 hzk_re_le hzk.2.2.le (hε_pos k).le (hε_le_one k)
    (hε_bound k)
  have hpref_ge : -1 ≤ (∑ n ∈ Finset.range (N k + 1), (a n : ℂ) * z ^ n).re := by
    have hterm_ge : ∀ n ∈ Finset.range (N k + 1),
        -(1 / ((N k : ℝ) + 1)) ≤ ((a n : ℂ) * z ^ n).re := by
      intro n hn
      obtain ⟨hzn_re, hzn_im⟩ := hpow_bds n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      have ha_re : 0 ≤ (a n : ℂ).re := hΛ_re (a n).2
      have ha_im : |(a n : ℂ).im| ≤ M :=
        (Complex.abs_im_le_norm _).trans (hM (a n : ℂ) (a n).2)
      have hprod1 : 0 ≤ (a n : ℂ).re * (z ^ n).re := mul_nonneg ha_re hzn_re
      have hprod2 : (a n : ℂ).im * (z ^ n).im ≤ M * δ k := by
        calc
          (a n : ℂ).im * (z ^ n).im ≤ |(a n : ℂ).im * (z ^ n).im| := le_abs_self _
          _ = |(a n : ℂ).im| * |(z ^ n).im| := abs_mul _ _
          _ ≤ M * δ k := mul_le_mul ha_im hzn_im (abs_nonneg _) hM0
      have hMδ : M * δ k ≤ 1 / ((N k : ℝ) + 1) := by
        dsimp [δ]
        have hM1 : 0 < M + 1 := by linarith
        have hN1 : (0 : ℝ) < (N k : ℝ) + 1 := by positivity
        calc
          M * (1 / (((N k : ℝ) + 1) * (M + 1))) = (M / (M + 1)) * (1 / ((N k : ℝ) + 1)) := by
            field_simp [hM1.ne', hN1.ne']
          _ ≤ 1 * (1 / ((N k : ℝ) + 1)) := by
            have hle1 : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = 1 / ((N k : ℝ) + 1) := one_mul _
      rw [Complex.mul_re]
      linarith
    have hsum_re : (∑ n ∈ Finset.range (N k + 1), (a n : ℂ) * z ^ n).re =
        ∑ n ∈ Finset.range (N k + 1), ((a n : ℂ) * z ^ n).re :=
      map_sum Complex.reAddGroupHom _ _
    rw [hsum_re]
    have hle := Finset.sum_le_sum hterm_ge
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have hN1 : (N k : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((N k + 1 : ℕ) : ℝ) * -(1 / ((N k : ℝ) + 1)) = -1 := by
      push_cast
      field_simp [hN1]
    linarith
  have htail_norm :
      ‖∑' n : ℕ, (a (n + (N k + 1)) : ℂ) * z ^ (n + (N k + 1))‖ ≤ 1 := by
    have hbase := norm_tsum_tail_powerSeriesEval_le hM a hzD (N k)
    have hpow : ‖z‖ ^ (N k + 1) ≤ R k ^ (N k + 1) :=
      pow_le_pow_left₀ (norm_nonneg z) hzR.le _
    have hden : 0 < 1 - R k := sub_pos.mpr (hR_lt_one k)
    have hden_le : 1 - R k ≤ 1 - ‖z‖ := by linarith
    have hnum_nonneg : 0 ≤ M * ‖z‖ ^ (N k + 1) := by positivity
    have hfrac1 : M * ‖z‖ ^ (N k + 1) / (1 - ‖z‖) ≤ M * ‖z‖ ^ (N k + 1) / (1 - R k) :=
      div_le_div_of_nonneg_left hnum_nonneg hden hden_le
    have hfrac2 : M * ‖z‖ ^ (N k + 1) / (1 - R k) ≤ M * R k ^ (N k + 1) / (1 - R k) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM0) hden.le
    exact hbase.trans (hfrac1.trans (hfrac2.trans (hN k)))
  have htail_ge : -1 ≤ (∑' n : ℕ, (a (n + (N k + 1)) : ℂ) * z ^ (n + (N k + 1))).re := by
    have h := (Complex.abs_re_le_norm _).trans htail_norm
    exact (abs_le.mp h).1
  rw [Set.mem_ofPred_eq, one_mul] at hyH
  rw [powerSeriesEval_split hΛ_bd a hzD (N k), Complex.add_re] at hyH
  linarith

private lemma isBounded_image_mul_left {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (c : ℂ) :
    Bornology.IsBounded ((c * ·) '' Λ) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_isBounded hΛ
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨‖c‖ * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg c)

/-- **Half-plane evasion near `1`**: if `Λ` is bounded and contained in some closed real
half-plane `originHalfPlane α`, then there exists an open set `U ⊆ unitDisk` with
`(1 : ℂ) ∈ closure U` such that all power series `powerSeriesEval a '' U` (`a : ℕ → Λ`) evade a
common closed real half-plane `H`. -/
theorem thm_all_arguments_evade {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hα : ∃ α : ℝ, Λ ⊆ originHalfPlane α) :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (1 : ℂ) ∈ closure U ∧
      ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
        Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H := by
  obtain ⟨α, hsub⟩ := hα
  let c : ℂ := Complex.exp (((-(α + Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  let Λ' : Set ℂ := (c * ·) '' Λ
  have hΛ'_bd : Bornology.IsBounded Λ' := isBounded_image_mul_left hΛ_bd c
  have hΛ'_re : Λ' ⊆ {z : ℂ | 0 ≤ z.re} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_im := hsub hx
    rw [originHalfPlane_eq_im_nonneg_rotate α, Set.mem_ofPred_eq] at hx_im
    rw [← originHalfPlane_neg_pi_div_two, originHalfPlane_eq_im_nonneg_rotate (-Real.pi / 2),
      Set.mem_ofPred_eq]
    have hmul : (c * x) * Complex.exp (-((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        x * Complex.exp (-(α : ℂ) * Complex.I) := by
      dsimp [c]
      rw [mul_comm _ x, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmul]
    exact hx_im
  obtain ⟨U, hU_open, hU_sub, hU_acc, H', hH', hdisj'⟩ :=
    thm_all_arguments_evade_rightHalfPlane hΛ'_bd hΛ'_re
  obtain ⟨H, hH, hdisj⟩ := translate_mul_evade hΛ'_bd hU_sub ⟨H', hH', hdisj'⟩ (inv_ne_zero hc)
  have hΛ_eq : (c⁻¹ * ·) '' Λ' = Λ := by
    ext z
    simp only [Λ', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa [hc] using hx
    · intro hz
      exact ⟨c * z, ⟨z, hz, rfl⟩, by simp [hc]⟩
  rw [hΛ_eq] at hdisj
  exact ⟨U, hU_open, hU_sub, hU_acc, H, hH, hdisj⟩

/-! ### Part 2: Generic density and openness when `Λ` lies in no `originHalfPlane α` -/

private lemma exists_finset_sum_approx_of_zero_mem_interior {T : Finset ℂ}
    (h0 : (0 : ℂ) ∈ interior (convexHull ℝ (T : Set ℂ))) {M r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : ℂ) r ⊆ convexHull ℝ (T : Set ℂ))
    (hM : ∀ t ∈ T, ‖t‖ ≤ M) (m : ℕ) (hm : 0 < m) (z : ℂ) (hz : ‖z‖ ≤ (m : ℝ) * (r / 2)) :
    ∃ g : Fin m → ℂ, (∀ i : Fin m, g i ∈ T) ∧
      ‖z - ∑ i : Fin m, g i‖ ≤ 2 * (T.card : ℝ) * M := by
  classical
  have hT_ne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at h0
  obtain ⟨t₀, ht₀⟩ := hT_ne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hzm : z / (m : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_natCast]
    calc
      ‖z‖ / (m : ℝ) ≤ (m : ℝ) * (r / 2) / (m : ℝ) := div_le_div_of_nonneg_right hz hm_pos.le
      _ = r / 2 := by field_simp [hm_pos.ne']
      _ < r := half_lt_self hr
  have hzm_hull : z / (m : ℂ) ∈ convexHull ℝ (T : Set ℂ) := hball hzm
  rw [Finset.mem_convexHull'] at hzm_hull
  obtain ⟨c, hc0, hc1, hcsum⟩ := hzm_hull
  have hmc_sum : ∑ t ∈ T, ((m : ℝ) * c t) • t = z := by
    have h1 : ∑ t ∈ T, ((m : ℝ) * c t) • t = (m : ℂ) * ∑ t ∈ T, c t • t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    rw [h1, hcsum, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  let k : ℂ → ℕ := fun t ↦ Nat.floor ((m : ℝ) * c t)
  have hk_le : ∀ t ∈ T, (k t : ℝ) ≤ (m : ℝ) * c t := fun t ht ↦
    Nat.floor_le (mul_nonneg hm_pos.le (hc0 t ht))
  have hk_lt : ∀ t ∈ T, (m : ℝ) * c t < (k t : ℝ) + 1 := fun t _ ↦ Nat.lt_floor_add_one _
  let Sk : ℕ := ∑ t ∈ T, k t
  have hSk_le : Sk ≤ m := by
    have hreal : (Sk : ℝ) ≤ (m : ℝ) := by
      calc
        (Sk : ℝ) = ∑ t ∈ T, (k t : ℝ) := by push_cast [Sk]; rfl
        _ ≤ ∑ t ∈ T, (m : ℝ) * c t := Finset.sum_le_sum hk_le
        _ = (m : ℝ) * ∑ t ∈ T, c t := (Finset.mul_sum _ _ _).symm
        _ = m := by rw [hc1, mul_one]
    exact_mod_cast hreal
  let d : ℕ := m - Sk
  have hd_le : d ≤ T.card := by
    have hreal : (d : ℝ) ≤ (T.card : ℝ) := by
      have hd_cast : (d : ℝ) = (m : ℝ) - (Sk : ℝ) := by
        dsimp [d]
        exact Nat.cast_sub hSk_le
      rw [hd_cast]
      calc
        (m : ℝ) - (Sk : ℝ) = (m : ℝ) * ∑ t ∈ T, c t - ∑ t ∈ T, (k t : ℝ) := by
          rw [hc1, mul_one]
          push_cast [Sk]
          rfl
        _ = ∑ t ∈ T, ((m : ℝ) * c t - (k t : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ ∑ _ ∈ T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          linarith [hk_lt t ht]
        _ = T.card := by simp
    exact_mod_cast hreal
  let k' : ℂ → ℕ := fun t ↦ if t = t₀ then k t + d else k t
  have hk'_sum : ∑ t ∈ T, k' t = m := by
    have hsplit : ∑ t ∈ T, k' t = (∑ t ∈ T, k t) + ∑ t ∈ T, (if t = t₀ then d else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [k']
      split_ifs <;> simp
    rw [hsplit, Finset.sum_ite_eq' T t₀ (fun _ ↦ d), ite_eq_left_iff.mpr fun h ↦ absurd ht₀ h]
    change Sk + d = m
    dsimp [d]
    omega
  let S : Finset (Σ _ : ℂ, ℕ) := T.sigma fun t ↦ Finset.range (k' t)
  have hS_card : S.card = m := by
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
    exact hk'_sum
  let e : S ≃ Fin m := S.equivFin.trans (finCongr hS_card)
  let g : Fin m → ℂ := fun i ↦ (e.symm i : Σ _ : ℂ, ℕ).1
  refine ⟨g, fun i ↦ (Finset.mem_sigma.mp (e.symm i).2).1, ?_⟩
  have hg_sum : ∑ i : Fin m, g i = ∑ t ∈ T, (k' t : ℂ) * t := by
    calc
      ∑ i : Fin m, g i = ∑ x : S, (x : Σ _ : ℂ, ℕ).1 :=
        Equiv.sum_comp e.symm (fun x : S ↦ (x : Σ _ : ℂ, ℕ).1)
      _ = ∑ x ∈ S, x.1 := Finset.sum_coe_sort S (fun x ↦ x.1)
      _ = ∑ t ∈ T, ∑ _ ∈ Finset.range (k' t), t := by
        dsimp [S]
        exact (Finset.sum_sigma' T (fun t ↦ Finset.range (k' t)) (fun t _ ↦ t)).symm
      _ = ∑ t ∈ T, (k' t : ℂ) * t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdiff : z - ∑ i : Fin m, g i =
      (∑ t ∈ T, (((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t) - (d : ℂ) * t₀ := by
    rw [hg_sum, ← hmc_sum]
    have hk'_eq : ∑ t ∈ T, (k' t : ℂ) * t = (∑ t ∈ T, (k t : ℂ) * t) + (d : ℂ) * t₀ := by
      have h1 : ∀ t, (k' t : ℂ) * t = (k t : ℂ) * t + (if t = t₀ then (d : ℂ) * t else 0) := by
        intro t
        dsimp [k']
        split_ifs with h
        · push_cast; ring
        · simp
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T t₀ (fun t ↦ (d : ℂ) * t),
        ite_eq_left_iff.mpr fun h ↦ absurd ht₀ h]
    rw [hk'_eq]
    have hsub : ∑ t ∈ T, ((m : ℝ) * c t) • t - ∑ t ∈ T, (k t : ℂ) * t =
        ∑ t ∈ T, (((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    rw [← hsub]
    ring
  rw [hdiff]
  have hnorm1 : ‖∑ t ∈ T, (((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t‖ ≤ (T.card : ℝ) * M := by
    calc
      ‖∑ t ∈ T, (((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t‖
          ≤ ∑ t ∈ T, ‖(((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ T, M := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnonneg : 0 ≤ (m : ℝ) * c t - (k t : ℝ) := sub_nonneg.mpr (hk_le t ht)
        have hle1 : (m : ℝ) * c t - (k t : ℝ) ≤ 1 := by linarith [hk_lt t ht]
        rw [abs_of_nonneg hnonneg]
        calc
          ((m : ℝ) * c t - (k t : ℝ)) * ‖t‖ ≤ 1 * M :=
            mul_le_mul hle1 (hM t ht) (norm_nonneg t) zero_le_one
          _ = M := one_mul M
      _ = (T.card : ℝ) * M := by simp
  have hnorm2 : ‖(d : ℂ) * t₀‖ ≤ (T.card : ℝ) * M := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr hd_le) (hM t₀ ht₀) (norm_nonneg t₀)
      (Nat.cast_nonneg T.card)
  calc
    ‖(∑ t ∈ T, (((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t) - (d : ℂ) * t₀‖
        ≤ ‖∑ t ∈ T, (((m : ℝ) * c t - (k t : ℝ) : ℝ) : ℂ) * t‖ + ‖(d : ℂ) * t₀‖ :=
      norm_sub_le _ _
    _ ≤ (T.card : ℝ) * M + (T.card : ℝ) * M := add_le_add hnorm1 hnorm2
    _ = 2 * (T.card : ℝ) * M := by ring

private def approxSet (Λ U : Set ℂ) (w : ℂ) (ε : ℝ) : Set (ℕ → Λ) :=
  {a : ℕ → Λ | ∃ τ ∈ U, ‖powerSeriesEval a τ - w‖ < ε}

private lemma isOpen_approxSet {Λ U : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ) (hU_sub : U ⊆ unitDisk)
    (w : ℂ) (ε : ℝ) : IsOpen (approxSet Λ U w ε) := by
  rw [isOpen_iff_forall_mem_open]
  rintro a ⟨τ, hτU, hτ_lt⟩
  have hτD : τ ∈ unitDisk := hU_sub hτU
  have hη : 0 < ε - ‖powerSeriesEval a τ - w‖ := sub_pos.mpr hτ_lt
  let η : ℝ := ε - ‖powerSeriesEval a τ - w‖
  obtain ⟨N, hN⟩ := exists_nat_tail_norm_lt hΛ_bd hτD (div_pos hη (by norm_num : (0 : ℝ) < 3))
  let δ : ℝ := (η / 3) / ((N : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let V : Set (ℕ → Λ) :=
    Set.pi (Finset.range (N + 1) : Set ℕ) fun n ↦ {x : Λ | dist x (a n) < δ}
  refine ⟨V, fun b hb ↦ ⟨τ, hτU, ?_⟩, isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_ball,
    fun n _ ↦ by simpa using hδ⟩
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
        ∑ _ ∈ Finset.range (N + 1), δ :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ hterm
    have hsum_eq : ∑ _ ∈ Finset.range (N + 1), δ = η / 3 := by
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
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    linear_combination hsub
  have hnorm_ba : ‖powerSeriesEval b τ - powerSeriesEval a τ‖ < η := by
    calc
      ‖powerSeriesEval b τ - powerSeriesEval a τ‖
          = ‖(∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n) +
              (∑' n : ℕ, (b (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))) -
              (∑' n : ℕ, (a (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1)))‖ := by rw [hdiff]
      _ ≤ ‖(∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n) +
              (∑' n : ℕ, (b (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1)))‖ +
              ‖∑' n : ℕ, (a (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))‖ := norm_sub_le _ _
      _ ≤ ‖∑ n ∈ Finset.range (N + 1), ((b n : ℂ) - (a n : ℂ)) * τ ^ n‖ +
              ‖∑' n : ℕ, (b (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))‖ +
              ‖∑' n : ℕ, (a (n + (N + 1)) : ℂ) * τ ^ (n + (N + 1))‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ < η / 3 + η / 3 + η / 3 := add_lt_add (add_lt_add hpref (hN b)) (hN a)
      _ = η := by ring
  calc
    ‖powerSeriesEval b τ - w‖
        = ‖(powerSeriesEval b τ - powerSeriesEval a τ) + (powerSeriesEval a τ - w)‖ := by
      ring_nf
    _ ≤ ‖powerSeriesEval b τ - powerSeriesEval a τ‖ + ‖powerSeriesEval a τ - w‖ :=
      norm_add_le _ _
    _ < η + ‖powerSeriesEval a τ - w‖ := by linarith [hnorm_ba]
    _ = ε := by dsimp [η]; ring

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

private lemma dense_approxSet {Λ U : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    (hnot : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) (hU_sub : U ⊆ unitDisk)
    (hU_acc : (1 : ℂ) ∈ closure U) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Dense (approxSet Λ U w ε) := by
  classical
  rw [dense_iff_inter_open]
  rintro G hG ⟨a₀, ha₀⟩
  obtain ⟨N, hN_cyl⟩ := exists_cylinder_of_isOpen_pi hG ha₀
  obtain ⟨M_Λ, hM_Λ0, hM_Λ⟩ := exists_norm_le_of_isBounded hΛ_bd
  obtain ⟨T, hT_sub, h0T⟩ := exists_get_around_convexHull hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0T)
  obtain ⟨R_star, hR_star_pos, hR_star⟩ := exists_small_absolute_value hΛ_bd hnot
  have hM_T : ∀ t ∈ T, ‖t‖ ≤ M_Λ := fun t ht ↦ hM_Λ t (hT_sub ht).1
  let w' : ℂ := w - ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ)
  let C : ℝ := 2 * (T.card : ℝ) * M_Λ + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let ε₀ : ℝ := min (1 / 4) (ε / (4 * C))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le14 : ε₀ ≤ 1 / 4 := min_le_left _ _
  have hε₀_C : ε₀ * C ≤ ε / 4 := by
    have h1 : ε₀ ≤ ε / (4 * C) := min_le_right _ _
    calc
      ε₀ * C ≤ (ε / (4 * C)) * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
      _ = ε / 4 := by field_simp [hC_pos.ne']
  have hrate : 0 < (ε₀ / 2) * (r / 2) := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((‖w'‖ + R_star) / ((ε₀ / 2) * (r / 2)))
  have hm_prod : ‖w'‖ + R_star < (ε₀ / 2) * ((m : ℝ) * (r / 2)) := by
    have h := (div_lt_iff₀ hrate).mp hm_gt
    linarith
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0] at hm_prod
    simp only [Nat.cast_zero, zero_mul, mul_zero] at hm_prod
    linarith [norm_nonneg w', hR_star_pos]
  have hp1 : ∀ᶠ z : ℂ in 𝓝 1, (1 / 2 : ℝ) < ‖z‖ ^ (N + 1) := by
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (N + 1)) (𝓝 1) (𝓝 1) := by
      convert (continuous_norm.pow (N + 1)).tendsto (1 : ℂ)
      simp
    exact ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hp2 : ∀ᶠ z : ℂ in 𝓝 1,
      ‖∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (z ^ n - 1)‖ < ε / 4 := by
    have hcont : Continuous fun z : ℂ ↦
        ‖∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (z ^ n - 1)‖ := by fun_prop
    have ht : Tendsto (fun z : ℂ ↦
        ‖∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (z ^ n - 1)‖) (𝓝 1) (𝓝 0) := by
      have h := hcont.tendsto (1 : ℂ)
      simpa using h
    exact ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
  have hp3 : ∀ᶠ z : ℂ in 𝓝 1, ∀ j ∈ Finset.Icc 1 m,
      ‖z ^ j - 1‖ < 1 / ((m : ℝ) * (M_Λ + 1)) := by
    rw [Filter.eventually_all_finset]
    intro j _
    have hcont : Continuous fun z : ℂ ↦ ‖z ^ j - 1‖ :=
      ((continuous_pow j).sub continuous_const).norm
    have ht : Tendsto (fun z : ℂ ↦ ‖z ^ j - 1‖) (𝓝 1) (𝓝 0) := by
      have h := hcont.tendsto (1 : ℂ)
      simpa using h
    exact ht.eventually (gt_mem_nhds (by positivity : 0 < 1 / ((m : ℝ) * (M_Λ + 1))))
  have hfreq : ∃ τ ∈ U, (1 / 2 : ℝ) < ‖τ‖ ^ (N + 1) ∧
      ‖∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (τ ^ n - 1)‖ < ε / 4 ∧
      ∀ j ∈ Finset.Icc 1 m, ‖τ ^ j - 1‖ < 1 / ((m : ℝ) * (M_Λ + 1)) := by
    have hmem : ∀ᶠ z : ℂ in 𝓝 1, (1 / 2 : ℝ) < ‖z‖ ^ (N + 1) ∧
        ‖∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (z ^ n - 1)‖ < ε / 4 ∧
        ∀ j ∈ Finset.Icc 1 m, ‖z ^ j - 1‖ < 1 / ((m : ℝ) * (M_Λ + 1)) :=
      hp1.and (hp2.and hp3)
    have hcl := mem_closure_iff_frequently.mp hU_acc
    exact (hcl.and_eventually hmem).exists.imp fun τ ⟨h1, h2⟩ ↦ ⟨h1, h2.1, h2.2.1, h2.2.2⟩
  obtain ⟨τ, hτU, hτ_pow_gt, hτ_pref, hτ_Icc⟩ := hfreq
  have hτD : τ ∈ unitDisk := hU_sub hτU
  have hτ_lt : ‖τ‖ < 1 := mem_unitDisk_iff.mp hτD
  have hτ_gt_half : (1 / 2 : ℝ) < ‖τ‖ := by
    have hpow_le : ‖τ‖ ^ (N + 1) ≤ ‖τ‖ ^ 1 :=
      pow_le_pow_of_le_one (norm_nonneg τ) hτ_lt.le (Nat.succ_pos N)
    simpa using hτ_pow_gt.trans_le hpow_le
  have hτ_ne : τ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM_exists : ∃ k : ℕ, ‖τ‖ ^ (N + k) ≤ ε₀ := by
    have htend : Tendsto (fun k : ℕ ↦ ‖τ‖ ^ (N + k)) atTop (𝓝 0) := by
      refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg τ) hτ_lt).comp
        (tendsto_add_atTop_nat N)).congr fun k ↦ ?_
      dsimp
      rw [add_comm]
    exact (htend.eventually (Iic_mem_nhds hε₀_pos)).exists
  let M : ℕ := Nat.find hM_exists
  have hM_spec : ‖τ‖ ^ (N + M) ≤ ε₀ := Nat.find_spec hM_exists
  have hM_pos : 0 < M := by
    by_contra hM0
    have h0 : M = 0 := Nat.eq_zero_of_not_pos hM0
    rw [h0, add_zero] at hM_spec
    have hpow_ge : (1 / 2 : ℝ) < ‖τ‖ ^ N :=
      hτ_pow_gt.trans_le (pow_le_pow_of_le_one (norm_nonneg τ) hτ_lt.le (Nat.le_succ N))
    linarith
  have hM_lower : ε₀ / 2 < ‖τ‖ ^ (N + M) := by
    obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    have hprev : ε₀ < ‖τ‖ ^ (N + M') := lt_of_not_ge (Nat.find_min hM_exists (by omega))
    rw [hM', show N + (M' + 1) = (N + M') + 1 by omega, pow_succ']
    calc
      ε₀ / 2 = (1 / 2) * ε₀ := by ring
      _ < ‖τ‖ * ‖τ‖ ^ (N + M') := mul_lt_mul' hτ_gt_half.le hprev hε₀_pos.le (by positivity)
  let seq : ℕ → ℕ := fun j ↦ if j < M then N + 1 + j else N + m + 1 + j
  have hseq_mono : StrictMono seq := by
    intro j₁ j₂ hj
    dsimp [seq]
    split_ifs with h1 h2 h2 <;> omega
  obtain ⟨b, hb_bound⟩ := hR_star τ hτD seq hseq_mono
  let w₁ : ℂ := ∑' j : ℕ, (b j : ℂ) * τ ^ seq j
  let z_target : ℂ := (w' - w₁) / τ ^ (N + M)
  have hτ_NM_ne : τ ^ (N + M) ≠ 0 := pow_ne_zero _ hτ_ne
  have hz_target_norm : ‖z_target‖ ≤ (m : ℝ) * (r / 2) := by
    have hnum : ‖w' - w₁‖ ≤ ‖w'‖ + R_star := by
      linarith [norm_sub_le w' w₁, hb_bound]
    rw [show z_target = (w' - w₁) / τ ^ (N + M) from rfl, norm_div, norm_pow]
    have hden_pos : 0 < ‖τ‖ ^ (N + M) := by positivity
    calc
      ‖w' - w₁‖ / ‖τ‖ ^ (N + M) ≤ (‖w'‖ + R_star) / (ε₀ / 2) :=
        div_le_div₀ (by positivity) hnum (half_pos hε₀_pos) hM_lower.le
      _ ≤ (m : ℝ) * (r / 2) := (div_le_iff₀ (half_pos hε₀_pos)).mpr (by linarith [hm_prod])
  obtain ⟨g, hg_mem, hg_approx⟩ := exists_finset_sum_approx_of_zero_mem_interior h0T hr hball
    hM_T m hm_pos z_target hz_target_norm
  let a : ℕ → Λ := fun k ↦
    if hk1 : k < N + 1 then a₀ k
    else if hk2 : k < N + M + 1 then b (k - (N + 1))
    else if hk3 : k < N + M + m + 1 then
      ⟨g ⟨k - (N + M + 1), by omega⟩, (hT_sub (hg_mem _)).1⟩
    else b (k - (N + m + 1))
  have ha_cyl : a ∈ G := by
    refine hN_cyl a fun n hn ↦ ?_
    have hn' : n < N + 1 := Nat.lt_succ_of_le hn
    dsimp [a]
    split_ifs
    rfl
  refine ⟨a, ha_cyl, τ, hτU, ?_⟩
  have ha_summable : Summable fun k : ℕ ↦ (a k : ℂ) * τ ^ k :=
    summable_powerSeriesEval hΛ_bd a hτD
  have hb_summable : Summable fun j : ℕ ↦ (b j : ℂ) * τ ^ seq j := by
    have hgeom : Summable fun j : ℕ ↦ M_Λ * ‖τ‖ ^ j :=
      (summable_geometric_of_lt_one (norm_nonneg τ) hτ_lt).mul_left M_Λ
    refine Summable.of_norm_bounded hgeom fun j ↦ ?_
    rw [norm_mul, norm_pow]
    have hpow : ‖τ‖ ^ seq j ≤ ‖τ‖ ^ j :=
      pow_le_pow_of_le_one (norm_nonneg τ) hτ_lt.le (hseq_mono.id_le j)
    exact mul_le_mul (hM_Λ _ (b j).2) hpow (pow_nonneg (norm_nonneg τ) _) hM_Λ0
  have heval_decomp : powerSeriesEval a τ =
      (∑ k ∈ Finset.range (N + 1), (a₀ k : ℂ) * τ ^ k) + w₁ +
        τ ^ (N + M) * ∑ i : Fin m, g i * τ ^ (i.1 + 1) := by
    rw [powerSeriesEval_def]
    rw [← ha_summable.sum_add_tsum_nat_add (N + M + m + 1)]
    have hsplit1 : ∑ k ∈ Finset.range (N + M + m + 1), (a k : ℂ) * τ ^ k =
        (∑ k ∈ Finset.range (N + 1 + M), (a k : ℂ) * τ ^ k) +
          ∑ i ∈ Finset.range m, (a (N + 1 + M + i) : ℂ) * τ ^ (N + 1 + M + i) := by
      rw [show N + M + m + 1 = (N + 1 + M) + m by omega]
      exact Finset.sum_range_add _ (N + 1 + M) m
    have hsplit2 : ∑ k ∈ Finset.range (N + 1 + M), (a k : ℂ) * τ ^ k =
        (∑ k ∈ Finset.range (N + 1), (a k : ℂ) * τ ^ k) +
          ∑ j ∈ Finset.range M, (a (N + 1 + j) : ℂ) * τ ^ (N + 1 + j) :=
      Finset.sum_range_add _ (N + 1) M
    have hp_a0 : ∑ k ∈ Finset.range (N + 1), (a k : ℂ) * τ ^ k =
        ∑ k ∈ Finset.range (N + 1), (a₀ k : ℂ) * τ ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < N + 1 := Finset.mem_range.mp hk
      dsimp [a]
      split_ifs
      rfl
    have hp_b1 : ∑ j ∈ Finset.range M, (a (N + 1 + j) : ℂ) * τ ^ (N + 1 + j) =
        ∑ j ∈ Finset.range M, (b j : ℂ) * τ ^ seq j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < M := Finset.mem_range.mp hj
      have hseq : seq j = N + 1 + j := by
        dsimp [seq]
        split_ifs
        rfl
      dsimp [a]
      split_ifs
      · omega
      · rw [hseq]
        simp
      · omega
      · omega
    have hp_g : ∑ i ∈ Finset.range m, (a (N + 1 + M + i) : ℂ) * τ ^ (N + 1 + M + i) =
        τ ^ (N + M) * ∑ i : Fin m, g i * τ ^ (i.1 + 1) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < m := i.2
      dsimp [a]
      split_ifs
      · omega
      · omega
      · have hsub : N + 1 + M + i.1 - (N + M + 1) = i.1 := by omega
        simp only [hsub, Fin.eta]
        rw [show N + 1 + M + i.1 = (N + M) + (i.1 + 1) by omega, pow_add]
        ring
      · omega
    have hp_tail : (∑' k : ℕ, (a (k + (N + M + m + 1)) : ℂ) * τ ^ (k + (N + M + m + 1))) =
        ∑' k : ℕ, (b (k + M) : ℂ) * τ ^ seq (k + M) := by
      refine tsum_congr fun k ↦ ?_
      have hseq : seq (k + M) = k + (N + M + m + 1) := by
        dsimp [seq]
        split_ifs <;> omega
      have hsub : k + (N + M + m + 1) - (N + m + 1) = k + M := by omega
      dsimp [a]
      split_ifs
      · omega
      · omega
      · omega
      · rw [hsub, hseq]
    have hw1_split : w₁ = (∑ j ∈ Finset.range M, (b j : ℂ) * τ ^ seq j) +
        ∑' k : ℕ, (b (k + M) : ℂ) * τ ^ seq (k + M) := by
      dsimp [w₁]
      exact (hb_summable.sum_add_tsum_nat_add M).symm
    rw [hsplit1, hsplit2, hp_a0, hp_b1, hp_g, hp_tail]
    linear_combination -hw1_split
  have htarget_eq : w' - w₁ = τ ^ (N + M) * z_target := by
    dsimp [z_target]
    rw [mul_div_cancel₀ _ hτ_NM_ne]
  have herr_eq : powerSeriesEval a τ - w =
      (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (τ ^ n - 1)) +
        τ ^ (N + M) * ((∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
          ((∑ i : Fin m, g i) - z_target)) := by
    have hw_eq : w = (∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ)) + w' := by
      dsimp [w']; ring
    have hsum_split1 : ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (τ ^ n - 1) =
        ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * τ ^ n -
          ∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hsum_split2 : ∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1) =
        ∑ i : Fin m, g i * τ ^ (i.1 + 1) - ∑ i : Fin m, g i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heval_decomp, hsum_split1, hsum_split2]
    linear_combination -htarget_eq + hw_eq
  have hmid_lt : ‖∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)‖ < 1 := by
    have hterm : ∀ i : Fin m, ‖g i * (τ ^ (i.1 + 1) - 1)‖ < 1 / (m : ℝ) := by
      intro i
      have hg_le : ‖g i‖ ≤ M_Λ := hM_T (g i) (hg_mem i)
      have hi_mem : i.1 + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, i.2⟩
      have hτ_diff := hτ_Icc (i.1 + 1) hi_mem
      have hM1 : 0 < M_Λ + 1 := by linarith
      calc
        ‖g i * (τ ^ (i.1 + 1) - 1)‖ = ‖g i‖ * ‖τ ^ (i.1 + 1) - 1‖ := norm_mul _ _
        _ ≤ M_Λ * ‖τ ^ (i.1 + 1) - 1‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
        _ ≤ (M_Λ + 1) * ‖τ ^ (i.1 + 1) - 1‖ :=
          mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one M_Λ)) (norm_nonneg _)
        _ < (M_Λ + 1) * (1 / ((m : ℝ) * (M_Λ + 1))) := mul_lt_mul_of_pos_left hτ_diff hM1
        _ = 1 / (m : ℝ) := by
          field_simp [hM1.ne']
    have hsum_lt : ∑ i : Fin m, ‖g i * (τ ^ (i.1 + 1) - 1)‖ < ∑ _ : Fin m, (1 / (m : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i _ ↦ hterm i)
    have hsum_eq : ∑ _ : Fin m, (1 / (m : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [(Nat.cast_pos.mpr hm_pos).ne']
    exact (norm_sum_le _ _).trans_lt (hsum_lt.trans_eq hsum_eq)
  have htail_err :
      ‖τ ^ (N + M) * ((∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
        ((∑ i : Fin m, g i) - z_target))‖ < ε / 4 := by
    have hsum_diff : ‖(∑ i : Fin m, g i) - z_target‖ ≤ 2 * (T.card : ℝ) * M_Λ := by
      simpa [norm_sub_rev] using hg_approx
    have hinner : ‖(∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
        ((∑ i : Fin m, g i) - z_target)‖ < C := by
      calc
        ‖(∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) + ((∑ i : Fin m, g i) - z_target)‖
            ≤ ‖∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)‖ + ‖(∑ i : Fin m, g i) - z_target‖ :=
          norm_add_le _ _
        _ < 1 + 2 * (T.card : ℝ) * M_Λ := add_lt_add_of_lt_of_le hmid_lt hsum_diff
        _ = C := by dsimp [C]; ring
    have hτ_norm_pos : 0 < ‖τ ^ (N + M)‖ := norm_pos_iff.mpr hτ_NM_ne
    calc
      ‖τ ^ (N + M) * ((∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
          ((∑ i : Fin m, g i) - z_target))‖
          = ‖τ ^ (N + M)‖ * ‖(∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
              ((∑ i : Fin m, g i) - z_target)‖ := norm_mul _ _
      _ < ‖τ ^ (N + M)‖ * C := mul_lt_mul_of_pos_left hinner hτ_norm_pos
      _ ≤ ε₀ * C := mul_le_mul_of_nonneg_right (by simpa [norm_pow] using hM_spec) hC_pos.le
      _ ≤ ε / 4 := hε₀_C
  rw [herr_eq]
  calc
    ‖(∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (τ ^ n - 1)) +
        τ ^ (N + M) * ((∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
          ((∑ i : Fin m, g i) - z_target))‖
        ≤ ‖∑ n ∈ Finset.range (N + 1), (a₀ n : ℂ) * (τ ^ n - 1)‖ +
            ‖τ ^ (N + M) * ((∑ i : Fin m, g i * (τ ^ (i.1 + 1) - 1)) +
              ((∑ i : Fin m, g i) - z_target))‖ := norm_add_le _ _
    _ < ε / 4 + ε / 4 := add_lt_add hτ_pref htail_err
    _ < ε := by linarith

/-- **Generic density and openness near `1`**: if `Λ` is bounded, `ℕ → Λ` is a Baire space,
`Λ` is not contained in any closed real half-plane `originHalfPlane α`, and `U ⊆ unitDisk` is
open with `(1 : ℂ) ∈ closure U`, then for a residual set of `a : ℕ → Λ`, the image
`powerSeriesEval a '' U` is dense and open in `ℂ`. -/
@[nolint unusedArguments]
theorem thm_all_arguments_dense_open {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ)
    [BaireSpace (ℕ → Λ)] (hnot : ¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ unitDisk) (hU_acc : (1 : ℂ) ∈ closure U) :
    ∀ᶠ a in residual (ℕ → Λ),
      Dense (powerSeriesEval a '' U) ∧ IsOpen (powerSeriesEval a '' U) := by
  let A : (ℚ × ℚ) × ℕ → Set (ℕ → Λ) := fun p ↦
    approxSet Λ U ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) (1 / ((p.2 : ℝ) + 1))
  have hres : (⋂ p : (ℚ × ℚ) × ℕ, A p) ∈ residual (ℕ → Λ) := by
    refine countable_iInter_mem.mpr fun p ↦ residual_of_dense_open ?_ ?_
    · exact isOpen_approxSet hΛ_bd hU_sub _ _
    · exact dense_approxSet hΛ_bd hnot hU_sub hU_acc _ (by positivity)
  refine Filter.mem_of_superset hres fun a ha ↦ ?_
  have hdense : Dense (powerSeriesEval a '' U) := by
    rw [Metric.dense_iff]
    intro z ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball
      ⟨z.re, Metric.mem_ball_self (by positivity : (0 : ℝ) < ε / 4)⟩
    obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball
      ⟨z.im, Metric.mem_ball_self (by positivity : (0 : ℝ) < ε / 4)⟩
    have ha_p := Set.mem_iInter.mp ha ((q₁, q₂), k)
    obtain ⟨τ, hτU, hτ_lt⟩ := ha_p
    let w : ℂ := (q₁ : ℂ) + (q₂ : ℂ) * Complex.I
    have hwz : ‖w - z‖ < ε / 2 := by
      have h1 : |(q₁ : ℝ) - z.re| < ε / 4 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hq₁
      have h2 : |(q₂ : ℝ) - z.im| < ε / 4 := by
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
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ < ε / 4 + ε / 4 := add_lt_add h1 h2
        _ = ε / 2 := by ring
    have hdist : ‖powerSeriesEval a τ - z‖ < ε := by
      calc
        ‖powerSeriesEval a τ - z‖ = ‖(powerSeriesEval a τ - w) + (w - z)‖ := by ring_nf
        _ ≤ ‖powerSeriesEval a τ - w‖ + ‖w - z‖ := norm_add_le _ _
        _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add hτ_lt hwz
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    exact ⟨powerSeriesEval a τ, by simpa [Metric.mem_ball, dist_eq_norm] using hdist,
      ⟨τ, hτU, rfl⟩⟩
  exact ⟨hdense, isOpen_image_of_dense hΛ_bd a hU_open hU_sub hdense⟩

/-- **Characterization of boundary behaviour near `1`**: for a bounded set `Λ ⊆ ℂ` such that
`ℕ → Λ` is a Baire space, (1) if `Λ` is not contained in any half-plane `originHalfPlane α`, then
for every open `U ⊆ unitDisk` with `1 ∈ closure U`, `powerSeriesEval a '' U` is generically dense
and open; (2) if `Λ` is contained in some `originHalfPlane α`, then there exists an open
`U ⊆ unitDisk` with `1 ∈ closure U` such that `powerSeriesEval a '' U` evades a fixed closed
real half-plane for every `a : ℕ → Λ`. -/
theorem thm_all_arguments {Λ : Set ℂ} (hΛ_bd : Bornology.IsBounded Λ) [BaireSpace (ℕ → Λ)] :
    ((¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) →
      ∀ {U : Set ℂ}, IsOpen U → U ⊆ unitDisk → (1 : ℂ) ∈ closure U →
        ∀ᶠ a in residual (ℕ → Λ),
          Dense (powerSeriesEval a '' U) ∧ IsOpen (powerSeriesEval a '' U)) ∧
    ((∃ α : ℝ, Λ ⊆ originHalfPlane α) →
      ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (1 : ℂ) ∈ closure U ∧
        ∃ H : Set ℂ, IsClosedRealHalfPlane H ∧
          Disjoint (⋃ a : ℕ → Λ, powerSeriesEval a '' U) H) :=
  ⟨fun hnot _ hU_open hU_sub hU_acc ↦
      thm_all_arguments_dense_open hΛ_bd hnot hU_open hU_sub hU_acc,
    fun hα ↦ thm_all_arguments_evade hΛ_bd hα⟩

end Papers.arxiv_2101_08654
