module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Values
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth

/-!
# Existence of Real and Cantor Real Base Realizations of `1`

Characterization of nonnegative real sequences `a : ℕ → ℝ` admitting a real base `β > 1` or a
Cantor real base `β` with `val_β(a) = 1`, corresponding to Section 2 of Émilie Charlier and Célia
Cisternino, *Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.exists_realBase_hasRealVal_one_iff`,
  `exists_realBase_hasRealVal_one_iff_ennreal`, `realBase_hasRealVal_one_unique`,
  `realBase_ge_apply_zero_of_hasRealVal_one`, `realBase_le_add_one_of_le_apply_zero`,
  `existsUnique_realBase_hasRealVal_one`: characterization, uniqueness, and bounds for constant real
  base realizations of `1`.
* `Papers.arxiv_2102_07722.CantorRealBase.exists_cantorRealBase_hasRealVal_one_of_tendsto_sum`:
  existence of a Cantor real base realizing `1` for any nonnegative sequence with divergent
  partial sums.
* `Papers.arxiv_2102_07722.CantorRealBase.exists_cantorRealBase_hasRealVal_one_iff`,
  `exists_cantorRealBase_hasRealVal_one_iff_ennreal`: full characterization of nonnegative real
  sequences admitting a Cantor real base with value `1`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`):
* Lemma ``: `exists_realBase_hasRealVal_one_iff`,
  `exists_realBase_hasRealVal_one_iff_ennreal`, `realBase_hasRealVal_one_unique`,
  `realBase_ge_apply_zero_of_hasRealVal_one`, `realBase_le_add_one_of_le_apply_zero`,
  `existsUnique_realBase_hasRealVal_one`.
* Lemma ``:
  `exists_cantorRealBase_hasRealVal_one_of_tendsto_sum`.
* Proposition ``:
  `exists_cantorRealBase_hasRealVal_one_iff`,
  `exists_cantorRealBase_hasRealVal_one_iff_ennreal`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

private lemma summable_of_isBigO_pow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {d : ℕ}
    (hO : a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n ↦ a n * x ^ (n + 1)) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let r : ℝ := (1 + x) / 2
  have hxr : x < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrpos : 0 < r := hxpos.trans hxr
  have hratio : 1 < r / x := (one_lt_div hxpos).2 hxr
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d / (r / x) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hratio
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  let K : ℕ := max N M
  have htail : Summable (fun n ↦ a (n + K) * x ^ (n + K + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha _) (pow_nonneg hx0 _))
      (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hrpos.le hr1).mul_left (max C 0 * r ^ (K + 1)))
    have h1 := hN (n + K) (le_trans (le_max_left N M) (Nat.le_add_left K n))
    rw [Real.norm_of_nonneg (ha _), Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at h1
    have h2 : ((n + K : ℕ) : ℝ) ^ d < (r / x) ^ (n + K) := by
      have hm := hM (n + K) (le_trans (le_max_right N M) (Nat.le_add_left K n))
      exact (div_lt_one (pow_pos (div_pos hrpos hxpos) _)).1 hm
    have hpow : (r / x) ^ (n + K) * x ^ (n + K + 1) = r ^ (n + K) * x := by
      have hne : x ^ (n + K) ≠ 0 := pow_ne_zero _ hxpos.ne'
      rw [div_pow, pow_succ x]
      field_simp [hne]
    calc a (n + K) * x ^ (n + K + 1)
        ≤ C * ((n + K : ℕ) : ℝ) ^ d * x ^ (n + K + 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0 _)
      _ ≤ max C 0 * ((n + K : ℕ) : ℝ) ^ d * x ^ (n + K + 1) := by
          gcongr; exact le_max_left C 0
      _ ≤ max C 0 * (r / x) ^ (n + K) * x ^ (n + K + 1) := by gcongr
      _ = max C 0 * (r ^ (n + K) * x) := by rw [mul_assoc, hpow]
      _ ≤ max C 0 * (r ^ (n + K) * r) := by gcongr
      _ = max C 0 * r ^ (K + 1) * r ^ n := by
          rw [← pow_succ, show n + K + 1 = K + 1 + n by omega, pow_add]; ring
  exact (summable_nat_add_iff K).1 htail

private lemma continuousOn_powerSeries_of_isBigO_pow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {d : ℕ}
    (hO : a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ContinuousOn (fun x : ℝ ↦ ∑' n, a n * x ^ (n + 1)) (Set.Icc 0 R) := by
  refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow (n + 1))).continuousOn)
    (summable_of_isBigO_pow ha hO hR0 hR1) fun n x hx ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (ha n) (pow_nonneg hx.1 _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (ha n)

private lemma exists_pos_of_hasRealVal_one {β : CantorRealBase} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : β.HasRealVal a 1) : ∃ k, 0 < a k := by
  by_contra h0
  push Not at h0
  have hz : HasSum (fun n ↦ a n / β.partialProd (n + 1)) 0 := by
    have hfun : (fun n ↦ a n / β.partialProd (n + 1)) = 0 := by
      ext n; simp [le_antisymm (h0 n) (ha n)]
    rw [hfun]; exact hasSum_zero
  have := (hasRealVal_iff _ _ _).1 h |>.unique hz
  norm_num at this

/-- Uniqueness part of the real-base existence lemma: for any nonnegative real sequence `a`,
there is at most one real base `b > 1` with `val_b(a) = 1`. -/
theorem realBase_hasRealVal_one_unique {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {b₁ b₂ : ℝ}
    (hb₁ : 1 < b₁) (hb₂ : 1 < b₂)
    (h₁ : (const b₁ hb₁).HasRealVal a 1) (h₂ : (const b₂ hb₂).HasRealVal a 1) :
    b₁ = b₂ := by
  obtain ⟨k, hk⟩ := exists_pos_of_hasRealVal_one ha h₁
  have hstrict : ∀ {u v : ℝ} (hu : 1 < u) (hv : 1 < v), u < v →
      (const u hu).HasRealVal a 1 → (const v hv).HasRealVal a 1 → False := by
    intro u v hu hv huv h1 h2
    have hlt : ∑' n, a n / (const v hv).partialProd (n + 1) <
        ∑' n, a n / (const u hu).partialProd (n + 1) := by
      refine Summable.tsum_lt_tsum_of_nonneg (i := k)
        (fun n ↦ div_nonneg (ha n) ((const v hv).partialProd_pos _).le)
        (fun n ↦ ?_) ?_ h1.summable
      · simp only [partialProd_const]
        exact div_le_div_of_nonneg_left (ha n) (pow_pos (by linarith) _)
          (pow_le_pow_left₀ (by linarith) huv.le _)
      · simp only [partialProd_const]
        exact div_lt_div_of_pos_left hk (pow_pos (by linarith) _)
          (pow_lt_pow_left₀ huv (by linarith) (Nat.succ_ne_zero k))
    rw [((hasRealVal_iff _ _ _).1 h1).tsum_eq, ((hasRealVal_iff _ _ _).1 h2).tsum_eq] at hlt
    exact lt_irrefl 1 hlt
  rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · exact (hstrict hb₁ hb₂ hlt h₁ h₂).elim
  · exact heq
  · exact (hstrict hb₂ hb₁ hgt h₂ h₁).elim

/-- Lower bound on the real base: if `val_b(a) = 1` for a nonnegative sequence `a`, then
`a 0 ≤ b`. -/
theorem realBase_ge_apply_zero_of_hasRealVal_one {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {b : ℝ}
    (hb : 1 < b) (h : (const b hb).HasRealVal a 1) : a 0 ≤ b := by
  have hle : a 0 / b ≤ 1 := by
    have := le_hasSum ((hasRealVal_iff _ _ _).1 h) 0 fun n _ ↦
      div_nonneg (ha n) ((const b hb).partialProd_pos _).le
    simpa [partialProd_const] using this
  exact (div_le_one (by linarith : (0 : ℝ) < b)).1 hle

/-- Upper bound on the real base: if `a_n ≤ a_0` for all `n` and `val_b(a) = 1`, then
`b ≤ a 0 + 1`. -/
theorem realBase_le_add_one_of_le_apply_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hmax : ∀ n, a n ≤ a 0) {b : ℝ} (hb : 1 < b) (h : (const b hb).HasRealVal a 1) :
    b ≤ a 0 + 1 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨k, hk⟩ := exists_pos_of_hasRealVal_one ha h
  have ha0 : 0 < a 0 := hk.trans_le (hmax k)
  have hgeom : HasSum (fun n : ℕ ↦ a 0 / (a 0 + 1) ^ (n + 1)) 1 := by
    have h1 : HasSum (fun n : ℕ ↦ ((a 0 + 1)⁻¹) ^ n) (1 - (a 0 + 1)⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ (by linarith))
    have h2 := h1.mul_left (a 0 * (a 0 + 1)⁻¹)
    have hval : a 0 * (a 0 + 1)⁻¹ * (1 - (a 0 + 1)⁻¹)⁻¹ = 1 := by
      have hne1 : a 0 + 1 ≠ 0 := by linarith
      have hne2 : a 0 ≠ 0 := ha0.ne'
      field_simp [hne1, hne2]; ring
    rw [hval] at h2
    refine h2.congr_fun fun n ↦ ?_
    rw [pow_succ', inv_pow, div_eq_mul_inv, mul_inv, mul_assoc]
  have hlt : ∑' n, a n / (const b hb).partialProd (n + 1) <
      ∑' n, a 0 / (a 0 + 1) ^ (n + 1) := by
    refine Summable.tsum_lt_tsum_of_nonneg (i := 0)
      (fun n ↦ div_nonneg (ha n) ((const b hb).partialProd_pos _).le)
      (fun n ↦ ?_) ?_ hgeom.summable
    · simp only [partialProd_const]
      calc a n / b ^ (n + 1) ≤ a 0 / b ^ (n + 1) :=
            div_le_div_of_nonneg_right (hmax n) (pow_nonneg (by linarith) _)
        _ ≤ a 0 / (a 0 + 1) ^ (n + 1) :=
            div_le_div_of_nonneg_left ha0.le (pow_pos (by linarith) _)
              (pow_le_pow_left₀ (by linarith) hgt.le _)
    · simp only [partialProd_const, zero_add, pow_one]
      exact div_lt_div_of_pos_left ha0 (by linarith) hgt
  rw [((hasRealVal_iff _ _ _).1 h).tsum_eq, hgeom.tsum_eq] at hlt
  exact lt_irrefl 1 hlt

private lemma exists_range_sum_gt_one_of_hasRealVal_one {β : CantorRealBase} {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hval : β.HasRealVal a 1) : ∃ N : ℕ, 1 < ∑ n ∈ range N, a n := by
  by_contra hle
  push Not at hle
  have hsum_a : Summable a := summable_of_sum_range_le ha hle
  have htsum_le : ∑' n, a n ≤ 1 := Real.tsum_le_of_sum_range_le ha hle
  obtain ⟨k, hk⟩ := exists_pos_of_hasRealVal_one ha hval
  have hlt : ∑' n, a n / β.partialProd (n + 1) < ∑' n, a n :=
    Summable.tsum_lt_tsum_of_nonneg (i := k)
      (fun n ↦ div_nonneg (ha n) (β.partialProd_pos _).le)
      (fun n ↦ div_le_self (ha n) (β.partialProd_ge_one (n + 1)))
      (div_lt_self hk (β.one_lt_partialProd (Nat.succ_pos k))) hsum_a
  rw [((hasRealVal_iff _ _ _).1 hval).tsum_eq] at hlt
  linarith

private lemma exists_range_sum_gt_one_iff_one_lt_tsum_ennreal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∃ N : ℕ, 1 < ∑ n ∈ range N, a n) ↔ 1 < ∑' n, ENNReal.ofReal (a n) := by
  constructor
  · rintro ⟨N, hN⟩
    have hsum_eq : ENNReal.ofReal (∑ n ∈ range N, a n) = ∑ n ∈ range N, ENNReal.ofReal (a n) :=
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ha n
    have hlt1 : (1 : ENNReal) < ENNReal.ofReal (∑ n ∈ range N, a n) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hN)).2 hN
    rw [hsum_eq] at hlt1
    exact hlt1.trans_le (sum_le_tsum (range N))
  · intro hlt
    by_contra hle
    push Not at hle
    have hle_enn : ∀ N, ∑ n ∈ range N, ENNReal.ofReal (a n) ≤ 1 := fun N ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ha n, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hle N)
    have htsum : ∑' n, ENNReal.ofReal (a n) ≤ 1 := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le hle_enn
    exact hlt.not_ge htsum

/-- Characterization of nonnegative sequences of polynomial growth admitting a real base `b > 1`
with `val_b(a) = 1`. -/
theorem exists_realBase_hasRealVal_one_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) :
    (∃ b : ℝ, ∃ hb : 1 < b, (const b hb).HasRealVal a 1) ↔
      ∃ N : ℕ, 1 < ∑ n ∈ range N, a n := by
  constructor
  · rintro ⟨b, hb, hval⟩
    exact exists_range_sum_gt_one_of_hasRealVal_one ha hval
  · rintro ⟨N, hN⟩
    obtain ⟨d, hd⟩ := hO
    let g : ℝ → ℝ := fun x ↦ ∑ n ∈ range N, a n * x ^ (n + 1)
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : 1 < g 1 := by simpa [g] using hN
    obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hg_cont.continuousOn ⟨by linarith, hg1.le⟩
    have hx₀_pos : 0 < x₀ := hx₀.1.lt_of_ne' fun h ↦ by rw [h, hg0] at hgx₀; norm_num at hgx₀
    have hx₀_lt1 : x₀ < 1 := hx₀.2.lt_of_ne fun h ↦ by rw [h] at hgx₀; linarith
    let f : ℝ → ℝ := fun x ↦ ∑' n, a n * x ^ (n + 1)
    have hf_cont : ContinuousOn f (Set.Icc 0 x₀) :=
      continuousOn_powerSeries_of_isBigO_pow ha hd hx₀_pos.le hx₀_lt1
    have hf0 : f 0 = 0 := by simp [f]
    have hfx₀ : 1 ≤ f x₀ := by
      rw [← hgx₀]
      exact (summable_of_isBigO_pow ha hd hx₀_pos.le hx₀_lt1).sum_le_tsum (range N)
        fun n _ ↦ mul_nonneg (ha n) (pow_nonneg hx₀_pos.le _)
    obtain ⟨γ, hγ, hfγ⟩ := intermediate_value_Icc hx₀_pos.le hf_cont ⟨by linarith, hfx₀⟩
    have hγ_pos : 0 < γ := hγ.1.lt_of_ne' fun h ↦ by rw [h, hf0] at hfγ; norm_num at hfγ
    have hγ_lt1 : γ < 1 := hγ.2.trans_lt hx₀_lt1
    refine ⟨γ⁻¹, (one_lt_inv₀ hγ_pos).2 hγ_lt1, ?_⟩
    have hsum : HasSum (fun n ↦ a n * γ ^ (n + 1)) 1 := by
      have h := (summable_of_isBigO_pow ha hd hγ_pos.le hγ_lt1).hasSum
      exact hfγ ▸ h
    rw [hasRealVal_iff]
    refine hsum.congr_fun fun n ↦ ?_
    rw [partialProd_const, div_eq_mul_inv, inv_pow, inv_inv]

/-- Equivalent `ENNReal` `tsum` form of the real-base existence characterization for a
nonnegative sequence `a` of polynomial growth. -/
theorem exists_realBase_hasRealVal_one_iff_ennreal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) :
    (∃ b : ℝ, ∃ hb : 1 < b, (const b hb).HasRealVal a 1) ↔
      1 < ∑' n, ENNReal.ofReal (a n) :=
  (exists_realBase_hasRealVal_one_iff ha hO).trans
    (exists_range_sum_gt_one_iff_one_lt_tsum_ennreal ha)

/-- Combined real-base existence, uniqueness, and bounds for a nonnegative sequence of polynomial
growth whose partial sums exceed `1`. -/
theorem existsUnique_realBase_hasRealVal_one {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d))
    (hgt : ∃ N : ℕ, 1 < ∑ n ∈ range N, a n) :
    ∃! b : ℝ, ∃ hb : 1 < b, (const b hb).HasRealVal a 1 ∧ a 0 ≤ b ∧
      ((∀ n, a n ≤ a 0) → b ≤ a 0 + 1) := by
  obtain ⟨b, hb, hval⟩ := (exists_realBase_hasRealVal_one_iff ha hO).2 hgt
  refine ⟨b, ⟨hb, hval, realBase_ge_apply_zero_of_hasRealVal_one ha hb hval,
    fun hmax ↦ realBase_le_add_one_of_le_apply_zero ha hmax hb hval⟩, ?_⟩
  rintro b' ⟨hb', hval', _, _⟩
  exact realBase_hasRealVal_one_unique ha hb' hb hval' hval

private lemma prod_one_add_ge_one_add_sum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    1 + ∑ n ∈ range N, a n ≤ ∏ n ∈ range N, (a n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nn : 0 ≤ ∑ n ∈ range N, a n := Finset.sum_nonneg fun n _ ↦ ha n
    have haN : 0 ≤ a N := ha N
    nlinarith

private lemma infinite_pos_of_tendsto_sum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop atTop) :
    Set.Infinite {n : ℕ | 0 < a n} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let s := hfin.toFinset
  let M := s.sup id + 1
  have hconst : ∀ N ≥ M, ∑ n ∈ range N, a n = ∑ n ∈ range M, a n := fun N hN ↦ by
    symm
    refine Finset.sum_subset (Finset.range_mono hN) fun n _ hnm ↦ ?_
    have hge : M ≤ n := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnm)
    by_contra hne
    have hpos : 0 < a n := lt_of_le_of_ne (ha n) (Ne.symm hne)
    have hmem : n ∈ s := hfin.mem_toFinset.2 hpos
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  obtain ⟨N, hNM, hgt⟩ := exists_lt_of_tendsto_atTop hsum M (∑ n ∈ range M, a n)
  rw [hconst N hNM] at hgt
  exact lt_irrefl _ hgt

private noncomputable def blockIndex {m : ℕ → ℕ} (hm : StrictMono m) (i : ℕ) : ℕ :=
  Nat.find (hm.tendsto_atTop.eventually_ge_atTop i).exists

private def blockStart (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else m (k - 1) + 1

private def blockLen (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  m k + 1 - blockStart m k

private lemma blockStart_le {m : ℕ → ℕ} (hm : StrictMono m) (k : ℕ) :
    blockStart m k ≤ m k := by
  cases k with
  | zero => simp [blockStart]
  | succ k => simpa [blockStart] using hm (Nat.lt_succ_self k)

private lemma blockLen_pos {m : ℕ → ℕ} (hm : StrictMono m) (k : ℕ) : 0 < blockLen m k := by
  have := blockStart_le hm k; dsimp [blockLen]; omega

private lemma blockIndex_eq_of_mem_Ico {m : ℕ → ℕ} (hm : StrictMono m) {k i : ℕ}
    (hi : i ∈ Finset.Ico (blockStart m k) (m k + 1)) : blockIndex hm i = k := by
  rw [Finset.mem_Ico] at hi
  apply le_antisymm (Nat.find_min' _ (by omega))
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    simp only [blockStart, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hi
    by_contra h
    have hlt : blockIndex hm i ≤ k := Nat.le_of_lt_succ (lt_of_not_ge h)
    have h1 : m (blockIndex hm i) ≤ m k := hm.monotone hlt
    have h2 : i ≤ m (blockIndex hm i) := by
      dsimp only [blockIndex]
      exact Nat.find_spec (hm.tendsto_atTop.eventually_ge_atTop i).exists
    omega

private lemma block_prod_eq {a : ℕ → ℝ} {m : ℕ → ℕ} (hm : StrictMono m)
    (hm_pos : ∀ k, 0 < a (m k)) (k : ℕ) :
    ∏ i ∈ Finset.Ico (blockStart m k) (m k + 1),
      (a (m (blockIndex hm i)) + 1) ^ ((blockLen m (blockIndex hm i) : ℝ)⁻¹) =
    a (m k) + 1 := by
  have heq : ∀ i ∈ Finset.Ico (blockStart m k) (m k + 1),
      (a (m (blockIndex hm i)) + 1) ^ ((blockLen m (blockIndex hm i) : ℝ)⁻¹) =
      (a (m k) + 1) ^ ((blockLen m k : ℝ)⁻¹) := fun i hi ↦ by
    rw [blockIndex_eq_of_mem_Ico hm hi]
  rw [Finset.prod_congr rfl heq, Finset.prod_const, Nat.card_Ico]
  change ((a (m k) + 1) ^ ((blockLen m k : ℝ)⁻¹)) ^ (blockLen m k) = a (m k) + 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hm_pos k]),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (blockLen_pos hm k).ne'), Real.rpow_one]

/-- For any nonnegative real sequence `a` with divergent partial sums `∑_{n<N} a_n → +∞`, there
exists a Cantor real base `β` with `val_β(a) = 1`. -/
theorem exists_cantorRealBase_hasRealVal_one_of_tendsto_sum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop atTop) :
    ∃ β : CantorRealBase, β.HasRealVal a 1 := by
  have hinf : Set.Infinite {n : ℕ | 0 < a n} := infinite_pos_of_tendsto_sum ha hsum
  let m : ℕ → ℕ := Nat.nth (fun n ↦ 0 < a n)
  have hm_strict : StrictMono m := Nat.nth_strictMono hinf
  have hm_pos : ∀ k, 0 < a (m k) := fun k ↦ Nat.nth_mem_of_infinite hinf k
  have hm_range : Set.range m = {n : ℕ | 0 < a n} := Nat.range_nth_of_infinite hinf
  have ha_zero_of_not_mem : ∀ n, n ∉ Set.range m → a n = 0 := fun n hn ↦ by
    rw [hm_range, Set.mem_ofPred_eq, not_lt] at hn
    exact le_antisymm hn (ha n)
  have ha_zero_lt_m0 : ∀ n < m 0, a n = 0 := fun n hnm ↦ ha_zero_of_not_mem n fun ⟨j, hj⟩ ↦
    (hm_strict.monotone (Nat.zero_le j)).not_gt (hj ▸ hnm)
  have ha_zero_between : ∀ k n, m k < n → n < m (k + 1) → a n = 0 := fun k n h1 h2 ↦
    ha_zero_of_not_mem n fun ⟨j, hj⟩ ↦ by
      have hj1 : k < j := hm_strict.lt_iff_lt.1 (hj ▸ h1)
      have hj2 : j < k + 1 := hm_strict.lt_iff_lt.1 (hj ▸ h2)
      omega
  let b : ℕ → ℝ := fun i ↦
    (a (m (blockIndex hm_strict i)) + 1) ^ ((blockLen m (blockIndex hm_strict i) : ℝ)⁻¹)
  have hb_gt1 : ∀ i, 1 < b i := fun i ↦
    Real.one_lt_rpow (by linarith [hm_pos (blockIndex hm_strict i)])
      (inv_pos.2 (Nat.cast_pos.2 (blockLen_pos hm_strict (blockIndex hm_strict i))))
  have hblock_prod : ∀ k, ∏ i ∈ Finset.Ico (blockStart m k) (m k + 1), b i = a (m k) + 1 :=
    block_prod_eq hm_strict hm_pos
  have hprod_mk : ∀ k, ∏ i ∈ range (m k + 1), b i = ∏ n ∈ range (m k + 1), (a n + 1) := by
    intro k
    induction k with
    | zero =>
      have hL : ∏ i ∈ range (m 0 + 1), b i = a (m 0) + 1 := by
        rw [← Nat.Ico_zero_eq_range]; exact hblock_prod 0
      rw [hL, Finset.prod_range_succ, Finset.prod_eq_one (fun n hn ↦ by
        rw [ha_zero_lt_m0 n (Finset.mem_range.1 hn), zero_add]), one_mul]
    | succ k ih =>
      have hle : m k + 1 ≤ m (k + 1) + 1 := Nat.succ_le_succ (hm_strict.monotone (Nat.le_succ k))
      have hst : blockStart m (k + 1) = m k + 1 := by simp [blockStart]
      rw [← Finset.prod_range_mul_prod_Ico b hle, ih, ← hst, hblock_prod (k + 1),
        ← Finset.prod_range_mul_prod_Ico (fun n ↦ a n + 1) hle]
      congr 1
      rw [Finset.prod_Ico_succ_top (hm_strict (Nat.lt_succ_self k)),
        Finset.prod_eq_one (fun n hn ↦ by
          rw [Finset.mem_Ico] at hn
          rw [ha_zero_between k n (by omega) hn.2, zero_add]), one_mul]
  have hprod_tendsto : Tendsto (fun n ↦ ∏ i ∈ range n, b i) atTop atTop := by
    have hmono : Monotone (fun n ↦ ∏ i ∈ range n, b i) := fun _ _ h ↦
      Finset.prod_mono_of_subset_of_one_le₀ (Finset.range_mono h)
        (fun i _ ↦ (zero_lt_one.trans (hb_gt1 i)).le) (fun _ _ ↦ le_rfl)
        (fun i _ _ ↦ (hb_gt1 i).le)
    refine tendsto_atTop_atTop.2 fun M ↦ ?_
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 hsum) M
    obtain ⟨k, hk⟩ := (hm_strict.tendsto_atTop.eventually_ge_atTop N).exists
    refine ⟨m k + 1, fun n hn ↦ ?_⟩
    calc M ≤ ∑ i ∈ range N, a i := hN N le_rfl
      _ ≤ 1 + ∑ i ∈ range (m k + 1), a i := by
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (hk.trans (Nat.le_succ _))) fun i _ _ ↦ ha i
          linarith
      _ ≤ ∏ i ∈ range (m k + 1), (a i + 1) := prod_one_add_ge_one_add_sum ha (m k + 1)
      _ = ∏ i ∈ range (m k + 1), b i := (hprod_mk k).symm
      _ ≤ ∏ i ∈ range n, b i := hmono hn
  let β : CantorRealBase := ⟨b, hb_gt1, hprod_tendsto⟩
  have hpart_mk : ∀ k, ∑ n ∈ range (m k + 1), a n / β.partialProd (n + 1) =
      1 - (β.partialProd (m k + 1))⁻¹ := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn ↦ by
        rw [ha_zero_lt_m0 n (Finset.mem_range.1 hn), zero_div]), zero_add]
      have hP : β.partialProd (m 0 + 1) = a (m 0) + 1 := by
        simp only [β, partialProd_def]
        rw [← Nat.Ico_zero_eq_range]; exact hblock_prod 0
      rw [hP]
      have hne : a (m 0) + 1 ≠ 0 := by linarith [hm_pos 0]
      field_simp [hne]; ring
    | succ k ih =>
      have hle : m k + 1 ≤ m (k + 1) + 1 := Nat.succ_le_succ (hm_strict.monotone (Nat.le_succ k))
      rw [← Finset.sum_range_add_sum_Ico _ hle, ih,
        Finset.sum_Ico_succ_top (hm_strict (Nat.lt_succ_self k)),
        Finset.sum_eq_zero (fun n hn ↦ by
          rw [Finset.mem_Ico] at hn
          rw [ha_zero_between k n (by omega) hn.2, zero_div]), zero_add]
      have hP : β.partialProd (m (k + 1) + 1) =
          β.partialProd (m k + 1) * (a (m (k + 1)) + 1) := by
        simp only [β, partialProd_def]
        rw [← Finset.prod_range_mul_prod_Ico b hle,
          show m k + 1 = blockStart m (k + 1) by simp [blockStart], hblock_prod (k + 1)]
      rw [hP]
      have hne1 : β.partialProd (m k + 1) ≠ 0 := β.partialProd_ne_zero _
      have hne2 : a (m (k + 1)) + 1 ≠ 0 := by linarith [hm_pos (k + 1)]
      field_simp [hne1, hne2]; ring
  refine ⟨β, ?_⟩
  rw [hasRealVal_iff, hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ div_nonneg (ha n) (β.partialProd_pos _).le)]
  have hsub : Tendsto (fun k ↦ ∑ n ∈ range (m k + 1), a n / β.partialProd (n + 1)) atTop (𝓝 1) := by
    simp_rw [hpart_mk]
    have hinv : Tendsto (fun k ↦ (β.partialProd (m k + 1))⁻¹) atTop (𝓝 0) :=
      β.tendsto_inv_partialProd_zero.comp ((tendsto_add_atTop_nat 1).comp hm_strict.tendsto_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hmono : Monotone (fun N ↦ ∑ n ∈ range N, a n / β.partialProd (n + 1)) :=
    fun _ _ hN ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      fun i _ _ ↦ div_nonneg (ha i) (β.partialProd_pos _).le
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hsub.eventually (lt_mem_nhds hy)).exists
    exact eventually_atTop.2 ⟨m k + 1, fun N hN ↦ hk.trans_le (hmono hN)⟩
  · refine Eventually.of_forall fun N ↦ ?_
    obtain ⟨k, hk⟩ := (hm_strict.tendsto_atTop.eventually_ge_atTop N).exists
    have hle : ∑ n ∈ range N, a n / β.partialProd (n + 1) ≤
        ∑ n ∈ range (m k + 1), a n / β.partialProd (n + 1) :=
      hmono (hk.trans (Nat.le_succ _))
    rw [hpart_mk k] at hle
    have hinv : 0 < (β.partialProd (m k + 1))⁻¹ := inv_pos.2 (β.partialProd_pos _)
    linarith

/-- Full characterization of nonnegative real sequences admitting a Cantor real base `β` with
`val_β(a) = 1`: this holds iff some partial sum exceeds `1`. -/
theorem exists_cantorRealBase_hasRealVal_one_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∃ β : CantorRealBase, β.HasRealVal a 1) ↔ ∃ N : ℕ, 1 < ∑ n ∈ range N, a n := by
  constructor
  · rintro ⟨β, hval⟩
    exact exists_range_sum_gt_one_of_hasRealVal_one ha hval
  · intro hgt
    by_cases hsum : Summable a
    · have hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d) := by
        refine ⟨0, ?_⟩
        have ht := hsum.tendsto_atTop_zero
        have hbdd : ∀ᶠ n in atTop, ‖a n‖ ≤ 1 * ‖((n : ℝ) ^ (0 : ℕ))‖ := by
          refine (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
          rw [pow_zero, norm_one, mul_one, Real.norm_of_nonneg (ha n)]
          exact hn.le
        exact Asymptotics.isBigO_iff.2 ⟨1, hbdd⟩
      obtain ⟨b, hb, hval⟩ := (exists_realBase_hasRealVal_one_iff ha hO).2 hgt
      exact ⟨const b hb, hval⟩
    · have hdiv : Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop atTop :=
        (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).1 hsum
      exact exists_cantorRealBase_hasRealVal_one_of_tendsto_sum ha hdiv

/-- Equivalent `ENNReal` `tsum` form of the Cantor-real-base existence characterization:
there exists a Cantor real base `β` with `val_β(a) = 1` iff `1 < ∑' n, ENNReal.ofReal (a n)`. -/
theorem exists_cantorRealBase_hasRealVal_one_iff_ennreal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∃ β : CantorRealBase, β.HasRealVal a 1) ↔ 1 < ∑' n, ENNReal.ofReal (a n) :=
  (exists_cantorRealBase_hasRealVal_one_iff ha).trans
    (exists_range_sum_gt_one_iff_one_lt_tsum_ennreal ha)

end CantorRealBase

end Papers.arxiv_2102_07722
