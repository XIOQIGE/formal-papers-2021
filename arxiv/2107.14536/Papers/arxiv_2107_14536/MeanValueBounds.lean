module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.MeanValueReduction

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Fractional-Power Mean-Value Bounds and Dyadic Geometric Assembly

Mean-value estimates for fractional-power exponential sums $f(\alpha; P)$ and dyadic sums
$g(\alpha; P)$, together with the geometric dyadic assembly lemma and scaling corollary for
Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.14536».fracExpSum_meanValue_of_dyadic`: geometric dyadic assembly from
  `dyadicFracExpSum` mean-value bounds to `fracExpSum` mean-value bounds preserving both
  $\eta > 0$ and $\eta = 0$ without logarithmic loss.
- `Papers.«arxiv-2107.14536».dyadicFracExpSum_meanValue_le`: mean-value estimate
  $\int_{-\kappa}^\kappa \|g(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta + \varepsilon}$
  for $\varepsilon > 0$ in the supercritical range $2t \ge (\lfloor 2\theta \rfloor + 1)
  (\lfloor 2\theta \rfloor + 2)$.
- `Papers.«arxiv-2107.14536».fracExpSum_meanValue_le`: mean-value estimate
  $\int_{-\kappa}^\kappa \|f(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta + \varepsilon}$
  for $\varepsilon > 0$ in the supercritical range.
- `Papers.«arxiv-2107.14536».scaled_fracExpSum_meanValue_le`: scaled mean-value estimate
  $\int_{-\kappa}^\kappa \|f(\lambda \alpha; P)\|^{2t}\,d\alpha \le
  C \kappa P^{2t - \theta + \varepsilon}$ for $\kappa |\lambda| \ge 1$.

## Source correspondence

- `main.tex` (`\label{thm2.3.4}`, `\label{thm2.1.4}`,
  `\label{cor2.3.5}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators

/-! ### Part 1: Geometric dyadic assembly without logarithmic loss -/

private lemma dyadic_Icc_eq_union {P : ℝ} (hP : 1 ≤ P) :
    let M : ℕ := Nat.log 2 ⌊P⌋₊
    Finset.Icc 1 ⌊P⌋₊ = insert 1 ((Finset.range M).biUnion fun m ↦
      Finset.Ioc ⌊P / (2 ^ (m + 1) : ℝ)⌋₊ ⌊P / (2 ^ m : ℝ)⌋₊) := by
  intro M
  have hP_pos : 0 < P := by linarith
  have hfl_ge1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP)
  have hpow_le_fl : 2 ^ M ≤ ⌊P⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hfl_lt_pow : ⌊P⌋₊ < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊P⌋₊
  have h2M_le_P : (2 ^ M : ℝ) ≤ P :=
    (by exact_mod_cast hpow_le_fl : (2 ^ M : ℝ) ≤ (⌊P⌋₊ : ℝ)).trans (Nat.floor_le hP_pos.le)
  have hP_lt_2M1 : P < (2 ^ (M + 1) : ℝ) := by
    have h1 : (⌊P⌋₊ : ℝ) + 1 ≤ (2 ^ (M + 1) : ℝ) := by exact_mod_cast hfl_lt_pow
    linarith [Nat.lt_floor_add_one P]
  have hfl_div_M : ⌊P / (2 ^ M : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg hP_pos.le (by positivity))]
    have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
    refine ⟨by simpa using (one_le_div h2M_pos).mpr h2M_le_P, (div_lt_iff₀ h2M_pos).mpr ?_⟩
    norm_num
    rw [pow_succ, mul_comm] at hP_lt_2M1
    exact hP_lt_2M1
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨hx1, hxP⟩
    rcases eq_or_lt_of_le hx1 with rfl | hx2
    · exact Or.inl rfl
    · right
      have hfl_x : ⌊P / (2 ^ M : ℝ)⌋₊ < x := by rw [hfl_div_M]; exact hx2
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      let S : Finset ℕ := (Finset.range (M + 1)).filter fun m ↦ x ≤ ⌊P / (2 ^ m : ℝ)⌋₊
      have h0_mem : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero, div_one]
        exact ⟨Nat.succ_pos M, hxP⟩
      let m0 : ℕ := S.max' ⟨0, h0_mem⟩
      have hm0_mem : m0 ∈ S := S.max'_mem ⟨0, h0_mem⟩
      have hm0_lt_succ : m0 < M + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm0_mem).1
      have hm0_le : x ≤ ⌊P / (2 ^ m0 : ℝ)⌋₊ := (Finset.mem_filter.mp hm0_mem).2
      have hm0_ne_M : m0 ≠ M := by
        intro hM; rw [hM] at hm0_le; exact not_lt_of_ge hm0_le hfl_x
      have hm0_lt : m0 < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm0_lt_succ) hm0_ne_M
      have hsucc_not : m0 + 1 ∉ S := fun hmem ↦ by
        have hle := Finset.le_max' S (m0 + 1) hmem
        exact Nat.not_succ_le_self m0 hle
      have hgt_floor : ⌊P / (2 ^ (m0 + 1) : ℝ)⌋₊ < x := by
        by_contra! hle
        exact hsucc_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
      exact ⟨m0, hm0_lt, hgt_floor, hm0_le⟩
  · rintro (rfl | ⟨m, hm, hlo, hhi⟩)
    · exact ⟨le_rfl, hfl_ge1⟩
    · refine ⟨by omega, hhi.trans (Nat.floor_mono ?_)⟩
      exact div_le_self hP_pos.le (by exact_mod_cast Nat.one_le_two_pow)

private lemma pairwiseDisjoint_dyadic_Ioc (P : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 ⌊P⌋₊)) : Set ℕ)
      (fun m ↦ Finset.Ioc ⌊P / (2 ^ (m + 1) : ℝ)⌋₊ ⌊P / (2 ^ m : ℝ)⌋₊) := by
  intro m₁ _ m₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Ioc] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : ⌊P / (2 ^ m₂ : ℝ)⌋₊ ≤ ⌊P / (2 ^ (m₁ + 1) : ℝ)⌋₊ := by
      rcases le_or_gt P 0 with hP0 | hP0
      · have h1 : P / (2 ^ m₂ : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP0 (by positivity)
        have h2 : P / (2 ^ (m₁ + 1) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP0 (by positivity)
        rw [Nat.floor_of_nonpos h1, Nat.floor_of_nonpos h2]
      · refine Nat.floor_mono (div_le_div_of_nonneg_left hP0.le (by positivity) ?_)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hmono : ⌊P / (2 ^ m₁ : ℝ)⌋₊ ≤ ⌊P / (2 ^ (m₂ + 1) : ℝ)⌋₊ := by
      rcases le_or_gt P 0 with hP0 | hP0
      · have h1 : P / (2 ^ m₁ : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP0 (by positivity)
        have h2 : P / (2 ^ (m₂ + 1) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP0 (by positivity)
        rw [Nat.floor_of_nonpos h1, Nat.floor_of_nonpos h2]
      · refine Nat.floor_mono (div_le_div_of_nonneg_left hP0.le (by positivity) ?_)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma one_notMem_dyadic_biUnion (P : ℝ) :
    1 ∉ (Finset.range (Nat.log 2 ⌊P⌋₊)).biUnion (fun m ↦
      Finset.Ioc ⌊P / (2 ^ (m + 1) : ℝ)⌋₊ ⌊P / (2 ^ m : ℝ)⌋₊) := by
  rw [Finset.mem_biUnion]
  rintro ⟨m, hm, hmem⟩
  rw [Finset.mem_Ioc] at hmem
  have hpow_le : 2 ^ Nat.log 2 ⌊P⌋₊ ≤ ⌊P⌋₊ := by
    rcases eq_or_ne ⌊P⌋₊ 0 with h0 | hne
    · simp [h0] at hm
    · exact Nat.pow_log_le_self 2 hne
  have hm1_le : m + 1 ≤ Nat.log 2 ⌊P⌋₊ := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
  have h1_le_div : 1 ≤ P / (2 ^ (m + 1) : ℝ) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have hpow : 2 ^ (m + 1) ≤ 2 ^ Nat.log 2 ⌊P⌋₊ := Nat.pow_le_pow_right (by norm_num) hm1_le
    have hP_pos : 0 < P := by
      rcases le_or_gt P 0 with hP0 | hP0
      · simp [Nat.floor_of_nonpos hP0] at hm
      · exact hP0
    exact (by exact_mod_cast (hpow.trans hpow_le) : (2 ^ (m + 1) : ℝ) ≤ (⌊P⌋₊ : ℝ)).trans
      (Nat.floor_le hP_pos.le)
  have h1_le_fl : 1 ≤ ⌊P / (2 ^ (m + 1) : ℝ)⌋₊ := Nat.le_floor (by simpa using h1_le_div)
  omega

private lemma fracExpSum_eq_one_add_sum_dyadic (θ : ℝ) {P : ℝ} (hP : 1 ≤ P) (α : ℝ) :
    fracExpSum θ P α =
      CircleMethod.stdExp (α * (1 : ℝ) ^ θ) +
        ∑ m ∈ Finset.range (Nat.log 2 ⌊P⌋₊),
          dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α := by
  rw [fracExpSum_def, dyadic_Icc_eq_union hP, Finset.sum_insert (one_notMem_dyadic_biUnion P),
    Finset.sum_biUnion (pairwiseDisjoint_dyadic_Ioc P)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dyadicFracExpSum_def]
    have hmul : 2 * (P / (2 ^ (m + 1) : ℝ)) = P / (2 ^ m : ℝ) := by
      rw [pow_succ]; ring
    rw [hmul]

private lemma sum_rpow_one_sub_add_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ n ≤ 2 ^ (n - 1) * (a ^ n + b ^ n) := by
  have h1 : (a + b) / 2 ≤ ((a ^ n + b ^ n) / 2) ^ ((1 : ℝ) / (n : ℝ)) := by
    let f : Bool → ℝ := fun c ↦ if c then a else b
    let w : Bool → ℝ := fun _ ↦ 1 / 2
    have hho := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset Bool)
      (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) w f
      (fun _ ↦ by norm_num) (fun c ↦ by dsimp [f]; split_ifs <;> assumption)
    have hsum_w : ∑ c : Bool, w c = 1 := by simp [w]
    have hsum_wf : ∑ c : Bool, w c * f c = (a + b) / 2 := by
      rw [Fintype.sum_bool]; simp [w, f]; ring
    have hsum_wfp : ∑ c : Bool, w c * (f c) ^ (n : ℝ) = (a ^ n + b ^ n) / 2 := by
      rw [Fintype.sum_bool]; simp [w, f, Real.rpow_natCast]; ring
    rw [hsum_w, Real.one_rpow, one_mul, hsum_wf, hsum_wfp] at hho
    rwa [one_div]
  have hpow : ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
    have h2 : (((a ^ n + b ^ n) / 2) ^ ((1 : ℝ) / (n : ℝ))) ^ n = (a ^ n + b ^ n) / 2 := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity)]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp [hn0]
    exact (pow_le_pow_left₀ (by positivity) h1 n).trans_eq h2
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)] at hpow
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk, pow_succ, Nat.add_sub_cancel]; ring
  rw [h2n] at hpow
  nlinarith

private lemma geometric_holder_sum_le {q : ℝ} (hq : 1 < q) (t : ℕ) (ht : 1 ≤ t)
    (M : ℕ) (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) :
    (∑ m ∈ Finset.range M, b m) ^ (2 * t) ≤
      (1 - q⁻¹)⁻¹ ^ (2 * t - 1) *
        ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) * (b m) ^ (2 * t) := by
  let p : ℝ := (2 * t : ℕ)
  have hp1 : (1 : ℝ) ≤ p := by
    have h1 : (1 : ℕ) ≤ 2 * t := by omega
    dsimp [p]; exact_mod_cast h1
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by linarith
  let r : ℝ := q⁻¹
  have hr_nn : 0 ≤ r := inv_nonneg.mpr hq_pos.le
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hq
  let w : ℕ → ℝ := fun m ↦ r ^ m
  let f : ℕ → ℝ := fun m ↦ q ^ m * b m
  have hho := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.range M) hp1 w f
    (fun _ ↦ by positivity) (fun m ↦ by dsimp [f]; exact mul_nonneg (by positivity) (hb m))
  have hlhs : ∑ m ∈ Finset.range M, w m * f m = ∑ m ∈ Finset.range M, b m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [w, r, f]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow, one_mul]
  have hw_le : ∑ m ∈ Finset.range M, w m ≤ (1 - q⁻¹)⁻¹ := by
    have hsum_r := (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum (Finset.range M)
      (fun m _ ↦ pow_nonneg hr_nn m)
    exact hsum_r.trans_eq (tsum_geometric_of_lt_one hr_nn hr_lt)
  have hhr : ∑ m ∈ Finset.range M, w m * (f m) ^ p =
      ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) * (b m) ^ (2 * t) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h2t : (p : ℝ) = ((2 * t : ℕ) : ℝ) := rfl
    rw [h2t, Real.rpow_natCast]
    dsimp [w, r, f]
    rw [mul_pow, ← mul_assoc, inv_pow, ← pow_mul]
    have hpow_div : (q ^ m)⁻¹ * q ^ (m * (2 * t)) = q ^ ((2 * t - 1) * m) := by
      have hmul : m * (2 * t) = (2 * t - 1) * m + m := by
        obtain ⟨d, hd⟩ : ∃ d, 2 * t = d + 1 := ⟨2 * t - 1, by omega⟩
        rw [hd, Nat.add_sub_cancel]; ring
      rw [hmul, pow_add, mul_comm (q ^ ((2 * t - 1) * m)) (q ^ m), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero m hq_pos.ne'), one_mul]
    rw [← mul_assoc]; congr 1
    rw [show (q ^ m)⁻¹ * q ^ (m * 2 * t) = (q ^ m)⁻¹ * q ^ (m * (2 * t)) by ring_nf]
    exact hpow_div
  rw [hlhs, hhr] at hho
  have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun m _ ↦ hb m) hho hp_pos.le
  have hmul_rpow :
      ((∑ m ∈ Finset.range M, w m) ^ (1 - p⁻¹) *
        (∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) * (b m) ^ (2 * t)) ^ p⁻¹) ^ p =
      (∑ m ∈ Finset.range M, w m) ^ (2 * t - 1) *
        ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) * (b m) ^ (2 * t) := by
    have hsum1_nn : 0 ≤ ∑ m ∈ Finset.range M, w m := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum2_nn : 0 ≤ ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) * (b m) ^ (2 * t) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (pow_nonneg (hb m) _)
    rw [Real.mul_rpow (Real.rpow_nonneg hsum1_nn _) (Real.rpow_nonneg hsum2_nn _),
      ← Real.rpow_mul hsum1_nn, ← Real.rpow_mul hsum2_nn,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    congr 1
    have hexp : (1 - p⁻¹) * p = ((2 * t - 1 : ℕ) : ℝ) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne', Nat.cast_sub (by omega)]
      simp [p]
    rw [hexp, Real.rpow_natCast]
  rw [hmul_rpow, show (∑ m ∈ Finset.range M, b m) ^ p =
    (∑ m ∈ Finset.range M, b m) ^ (2 * t) by rw [Real.rpow_natCast]] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (by positivity) (pow_nonneg (hb m) _)))
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hw_le _

/-- Geometric dyadic assembly: if the dyadic exponential sum satisfies a moment bound
$\int_{-\kappa}^\kappa \|g(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta + \eta}$ with
positive exponent $2t - \theta + \eta > 0$, then `fracExpSum` satisfies the same bound up to a
constant factor depending only on $\theta$, $t$, $\eta$, and $C$, without any $\log P$ loss. -/
theorem fracExpSum_meanValue_of_dyadic {θ : ℝ} {t : ℕ} {η C : ℝ}
    (ht : 1 ≤ t) (hexp : 0 < (2 * t : ℝ) - θ + η) (hC : 0 < C)
    (hdyad : ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + η)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        C' * κ * P ^ ((2 * t : ℝ) - θ + η) := by
  let γ : ℝ := (2 * t : ℝ) - θ + η
  have hγ_pos : 0 < γ := hexp
  let q : ℝ := (2 : ℝ) ^ (γ / (4 * (t : ℝ)))
  have hq_gt1 : 1 < q := by
    have hq_exp : 0 < γ / (4 * (t : ℝ)) := by positivity
    exact Real.one_lt_rpow (by norm_num) hq_exp
  have hq_pos : 0 < q := by linarith
  let r_geom : ℝ := q ^ (2 * t - 1) * (2 : ℝ) ^ (-γ)
  have hr_geom_nn : 0 ≤ r_geom := by dsimp [r_geom]; positivity
  have hr_geom_lt1 : r_geom < 1 := by
    have hqpow : q ^ (2 * t - 1) = (2 : ℝ) ^ (((2 * t - 1 : ℕ) : ℝ) * (γ / (4 * (t : ℝ)))) := by
      dsimp [q]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (γ / (4 * (t : ℝ)))) (2 * t - 1),
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hexp_neg : ((2 * t - 1 : ℕ) : ℝ) * (γ / (4 * (t : ℝ))) - γ < 0 := by
      have h2t_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hlt : ((2 * t - 1 : ℕ) : ℝ) < 2 * (t : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have hhalf : ((2 * t - 1 : ℕ) : ℝ) * (γ / (4 * (t : ℝ))) < γ / 2 := by
        calc ((2 * t - 1 : ℕ) : ℝ) * (γ / (4 * (t : ℝ)))
            < (2 * (t : ℝ)) * (γ / (4 * (t : ℝ))) :=
              mul_lt_mul_of_pos_right hlt (by positivity)
          _ = γ / 2 := by field_simp; ring
      linarith
    have hprod : r_geom = (2 : ℝ) ^ (((2 * t - 1 : ℕ) : ℝ) * (γ / (4 * (t : ℝ))) - γ) := by
      dsimp [r_geom]
      rw [hqpow, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
    rw [hprod]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
  let C_geom : ℝ := (1 - q⁻¹)⁻¹ ^ (2 * t - 1) * (2 : ℝ) ^ (-γ) * (1 - r_geom)⁻¹
  let C' : ℝ := (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ (2 * t - 1) * C_geom * C
  have hC'_pos : 0 < C' := by
    have h1 : 0 < (1 - q⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq_gt1))
    have h2 : 0 < (1 - r_geom)⁻¹ := inv_pos.mpr (sub_pos.mpr hr_geom_lt1)
    dsimp [C', C_geom]; positivity
  refine ⟨C', hC'_pos, fun {P κ} hP hκ ↦ ?_⟩
  let M : ℕ := Nat.log 2 ⌊P⌋₊
  have hP_pos : 0 < P := by linarith
  have h2t_ge2 : 2 ≤ 2 * t := by omega
  have hpointwise : ∀ α : ℝ,
      ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        (2 : ℝ) ^ (2 * t - 1) * (1 +
          (1 - q⁻¹)⁻¹ ^ (2 * t - 1) *
            ∑ m ∈ Finset.range M,
              q ^ ((2 * t - 1) * m) * ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)) :=
    fun α ↦ by
    have hdecomp := fracExpSum_eq_one_add_sum_dyadic θ hP α
    have htri : ‖fracExpSum θ P α‖ ≤
        1 + ∑ m ∈ Finset.range M, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
      rw [CircleMethod.norm_stdExp]
    have hpow1 : ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        (1 + ∑ m ∈ Finset.range M, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖) ^ (2 * t) :=
      pow_le_pow_left₀ (norm_nonneg _) htri _
    have hsum_nn : (0 : ℝ) ≤ ∑ m ∈ Finset.range M, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hpow2 := sum_rpow_one_sub_add_le (n := 2 * t) (by omega)
      (zero_le_one : (0 : ℝ) ≤ 1) hsum_nn
    rw [one_pow] at hpow2
    have hpow3 := geometric_holder_sum_le hq_gt1 t ht M
      (fun m ↦ ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖) (fun _ ↦ norm_nonneg _)
    exact hpow1.trans (hpow2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  let F_rhs : ℝ → ℝ := fun α ↦
    (2 : ℝ) ^ (2 * t - 1) * (1 +
      (1 - q⁻¹)⁻¹ ^ (2 * t - 1) *
        ∑ m ∈ Finset.range M,
          q ^ ((2 * t - 1) * m) * ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t))
  have hcont_lhs : Continuous (fun α : ℝ ↦ ‖fracExpSum θ P α‖ ^ (2 * t)) := by
    simp only [fracExpSum_def]; fun_prop
  have hcont_term : ∀ m : ℕ, Continuous (fun α : ℝ ↦
      q ^ ((2 * t - 1) * m) * ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)) :=
    fun m ↦ by simp only [dyadicFracExpSum_def]; fun_prop
  have hcont_rhs : Continuous F_rhs := by
    dsimp [F_rhs]; simp only [dyadicFracExpSum_def]; fun_prop
  have hint_le : ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
      ∫ α in Set.Icc (-κ) κ, F_rhs α :=
    setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc measurableSet_Icc
      fun α _ ↦ hpointwise α
  have hF_eq : ∫ α in Set.Icc (-κ) κ, F_rhs α =
      (2 : ℝ) ^ (2 * t - 1) * (2 * κ + (1 - q⁻¹)⁻¹ ^ (2 * t - 1) *
        ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) *
          ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)) := by
    let μ := volume.restrict (Set.Icc (-κ) κ)
    have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := continuousOn_const.integrableOn_Icc
    have hint_sum : Integrable (fun α : ℝ ↦
        (1 - q⁻¹)⁻¹ ^ (2 * t - 1) * ∑ m ∈ Finset.range M,
          q ^ ((2 * t - 1) * m) * ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)) μ :=
      (Continuous.integrableOn_Icc (by simp only [dyadicFracExpSum_def]; fun_prop))
    have hconst : ∫ _α in Set.Icc (-κ) κ, (1 : ℝ) = 2 * κ := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one,
        sub_neg_eq_add, max_eq_left (by linarith)]; ring
    have hsum_int :
        ∫ α in Set.Icc (-κ) κ,
          ∑ m ∈ Finset.range M,
            q ^ ((2 * t - 1) * m) * ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t) =
        ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) *
          ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t) := by
      rw [integral_finsetSum (Finset.range M) fun m _ ↦ (hcont_term m).integrableOn_Icc]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact integral_const_mul _ _
    dsimp [F_rhs]
    rw [integral_const_mul, integral_add hint1 hint_sum, hconst, integral_const_mul, hsum_int]
  have hPm_ge1 : ∀ m ∈ Finset.range M, 1 ≤ P / (2 ^ (m + 1) : ℝ) := fun m hm ↦ by
    rw [Finset.mem_range] at hm
    have hfl_ge1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP)
    have hpow_le : 2 ^ M ≤ ⌊P⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have hm1_le : 2 ^ (m + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hm
    have hle_P : (2 ^ (m + 1) : ℝ) ≤ P :=
      (by exact_mod_cast (hm1_le.trans hpow_le) : (2 ^ (m + 1) : ℝ) ≤ (⌊P⌋₊ : ℝ)).trans
        (Nat.floor_le hP_pos.le)
    exact (one_le_div (by positivity)).mpr hle_P
  have hsum_dyad_le :
      (∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) *
        ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)) ≤
      (2 : ℝ) ^ (-γ) * (1 - r_geom)⁻¹ * C * κ * P ^ γ := by
    have hterm_le : ∀ m ∈ Finset.range M,
        q ^ ((2 * t - 1) * m) *
          ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t) ≤
        ((2 : ℝ) ^ (-γ) * C * κ * P ^ γ) * r_geom ^ m := fun m hm ↦ by
      have hdm := hdyad (hPm_ge1 m hm) hκ
      have hdiv_rpow : (P / (2 ^ (m + 1) : ℝ)) ^ γ =
          P ^ γ * ((2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ m) := by
        rw [Real.div_rpow hP_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        have h2m : (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * γ)) =
            (2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ m := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) m, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        rw [h2m]
      calc q ^ ((2 * t - 1) * m) *
              ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)
          ≤ q ^ ((2 * t - 1) * m) * (C * κ * (P / (2 ^ (m + 1) : ℝ)) ^ γ) :=
            mul_le_mul_of_nonneg_left hdm (by positivity)
        _ = ((2 : ℝ) ^ (-γ) * C * κ * P ^ γ) * (q ^ (2 * t - 1) * (2 : ℝ) ^ (-γ)) ^ m := by
            rw [hdiv_rpow, mul_pow, ← pow_mul, mul_comm (2 * t - 1) m]
            ring
    have hgeom : ∑ m ∈ Finset.range M, r_geom ^ m ≤ (1 - r_geom)⁻¹ :=
      ((summable_geometric_of_lt_one hr_geom_nn hr_geom_lt1).sum_le_tsum (Finset.range M)
        (fun m _ ↦ pow_nonneg hr_geom_nn m)).trans_eq
        (tsum_geometric_of_lt_one hr_geom_nn hr_geom_lt1)
    calc ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) *
            ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t)
        ≤ ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-γ) * C * κ * P ^ γ) * r_geom ^ m :=
          Finset.sum_le_sum hterm_le
      _ = ((2 : ℝ) ^ (-γ) * C * κ * P ^ γ) * ∑ m ∈ Finset.range M, r_geom ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ (-γ) * C * κ * P ^ γ) * (1 - r_geom)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (2 : ℝ) ^ (-γ) * (1 - r_geom)⁻¹ * C * κ * P ^ γ := by ring
  have h1_le_Pγ : 1 ≤ P ^ γ := Real.one_le_rpow hP hγ_pos.le
  have h2t_mul : (2 : ℝ) ^ (2 * t - 1) * (2 * κ) = (2 : ℝ) ^ (2 * t) * κ := by
    have hpow2 : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (2 * t - 1) * 2 := by
      have hsub : 2 * t = (2 * t - 1) + 1 := by omega
      rw [hsub, pow_succ, Nat.add_sub_cancel]
    rw [hpow2]; ring
  have hC1_nn : 0 ≤ (2 : ℝ) ^ (2 * t - 1) * (1 - q⁻¹)⁻¹ ^ (2 * t - 1) := by
    have : 0 ≤ (1 - q⁻¹)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hq_gt1).le)
    positivity
  calc ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P α‖ ^ (2 * t)
      ≤ ∫ α in Set.Icc (-κ) κ, F_rhs α := hint_le
    _ = (2 : ℝ) ^ (2 * t - 1) * (2 * κ) +
          (2 : ℝ) ^ (2 * t - 1) * (1 - q⁻¹)⁻¹ ^ (2 * t - 1) *
            ∑ m ∈ Finset.range M, q ^ ((2 * t - 1) * m) *
              ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ (P / (2 ^ (m + 1) : ℝ)) α‖ ^ (2 * t) := by
          rw [hF_eq]; ring
    _ ≤ (2 : ℝ) ^ (2 * t) * κ * P ^ γ +
          (2 : ℝ) ^ (2 * t - 1) * (1 - q⁻¹)⁻¹ ^ (2 * t - 1) *
            ((2 : ℝ) ^ (-γ) * (1 - r_geom)⁻¹ * C * κ * P ^ γ) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsum_dyad_le hC1_nn)
          rw [h2t_mul]
          exact le_mul_of_one_le_right (by positivity) h1_le_Pγ
    _ = C' * κ * P ^ γ := by dsimp [C', C_geom]; ring

/-! ### Part 2: Unconditional supercritical mean-value estimates and scaling -/

/-- Supercritical mean-value estimate for the dyadic exponential sum $g(\alpha; P)$: for
non-integral $\theta > 2$, $2t \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$,
and $\varepsilon > 0$, there exists $C > 0$ independent of $P$ and $\kappa$ such that
$\int_{-\kappa}^\kappa \|g(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta + \varepsilon}$
for all $P \ge 1$ and $\kappa \ge 1$. -/
theorem dyadicFracExpSum_meanValue_le {θ : ℝ} {t : ℕ} {ε : ℝ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
  let k : ℕ := ⌊2 * θ⌋₊ + 1
  have hk : k = ⌊2 * θ⌋₊ + 1 := rfl
  have hk_ge5 : 5 ≤ k := by
    have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hk_ge1 : 1 ≤ k := by omega
  have hcrit_le : MeasureTheory.vinogradovCritical k ≤ t := by
    rw [MeasureTheory.vinogradovCritical_def]
    exact Nat.div_le_of_le_mul ht
  have ht_ge1 : 1 ≤ t := by
    have h2 : 2 * MeasureTheory.vinogradovCritical k = k * (k + 1) :=
      MeasureTheory.two_mul_vinogradovCritical k
    have hk2 : 2 ≤ k * (k + 1) := by nlinarith
    have hpos : 0 < MeasureTheory.vinogradovCritical k := by omega
    exact hpos.trans_le hcrit_le
  obtain ⟨C₁, P₀, hC₁, hP₀, hred⟩ :=
    dyadicFracExpSum_meanValue_le_vinogradovCount hθ hθ_nint hk ht_ge1
  obtain ⟨C₂, hC₂, hbdg⟩ :=
    MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_supercritical hk_ge1 hcrit_le
      (ε := 2 * ε) (by linarith)
  have h2crit : ((k * (k + 1) : ℕ) : ℝ) / 2 = (MeasureTheory.vinogradovCritical k : ℝ) := by
    have h2 : 2 * MeasureTheory.vinogradovCritical k = k * (k + 1) :=
      MeasureTheory.two_mul_vinogradovCritical k
    have hcast : (2 : ℝ) * (MeasureTheory.vinogradovCritical k : ℝ) =
        ((k * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  let exp₂ : ℝ := (2 * t : ℝ) - (MeasureTheory.vinogradovCritical k : ℝ) + 2 * ε
  have hexp₂_pos : 0 < exp₂ := by
    have hle : (MeasureTheory.vinogradovCritical k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hcrit_le
    dsimp [exp₂]; linarith
  let C_hi : ℝ := C₁ * C₂ * (2 : ℝ) ^ exp₂
  let C_lo : ℝ := 2 * (2 * P₀) ^ (2 * t)
  let C : ℝ := max C_hi C_lo
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_lo]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {P κ} hP hκ ↦ ?_⟩
  have hk_gt : 2 * θ < (k : ℝ) := by
    dsimp [k]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
  have ht15 : 15 ≤ t := by
    have hkk_nat : 30 ≤ k * (k + 1) := by nlinarith
    have h2crit_le : k * (k + 1) ≤ 2 * t := by dsimp [k] at ht ⊢; exact ht
    omega
  have hexp_main : 0 ≤ (2 * t : ℝ) - θ + ε := by
    have hk5_real : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge5
    have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hθ_lt_t : θ < 2 * (t : ℝ) := by
      have hk_le_2t : (k * (k + 1) : ℕ) ≤ 2 * t := by dsimp [k]; exact ht
      have h_le1 : k ≤ k * (k + 1) := Nat.le_mul_of_pos_right k (by positivity)
      have h_lt : 2 * θ < ((2 * t : ℕ) : ℝ) :=
        hk_gt.trans_le (by exact_mod_cast (h_le1.trans hk_le_2t))
      push_cast at h_lt; linarith
    linarith
  rcases le_or_gt P₀ P with hP_ge | hP_lt
  · have h1 := hred hP_ge hκ
    let Y : ℕ := 1 + ⌊Real.sqrt P⌋₊
    have hY_ge1 : 1 ≤ Y := by omega
    have h2 := hbdg Y hY_ge1
    have hP_pos : 0 < P := by linarith
    have hY_le : (Y : ℝ) ≤ 2 * P ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
      have hfl := Nat.floor_le (Real.sqrt_nonneg P)
      dsimp [Y]; push_cast; linarith
    have hYrpow : (Y : ℝ) ^ exp₂ ≤ (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2) := by
      calc (Y : ℝ) ^ exp₂ ≤ (2 * P ^ ((1 : ℝ) / 2)) ^ exp₂ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hY_le hexp₂_pos.le
        _ = (2 : ℝ) ^ exp₂ * (P ^ ((1 : ℝ) / 2)) ^ exp₂ :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
        _ = (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2) := by
            rw [← Real.rpow_mul hP_pos.le]; congr 2; ring
    have hexp_sum : ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) + exp₂ / 2 =
        (2 * t : ℝ) - θ + ε := by
      dsimp [exp₂]; rw [← h2crit]; ring
    have hPrpow : P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) * P ^ (exp₂ / 2) =
        P ^ ((2 * t : ℝ) - θ + ε) := by
      rw [← Real.rpow_add hP_pos, hexp_sum]
    have hJ_bd : (MeasureTheory.vinogradovCount t k Y : ℝ) ≤
        C₂ * (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2) := by
      refine h2.trans ?_
      have h_eq : (2 * (t : ℝ) - (MeasureTheory.vinogradovCritical k : ℝ) + 2 * ε) = exp₂ := rfl
      rw [h_eq]
      exact (mul_le_mul_of_nonneg_left hYrpow hC₂.le).trans_eq (by ring)
    have hPbase_nn : 0 ≤ C₁ * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) := by
      have : 0 ≤ P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) := Real.rpow_nonneg hP_pos.le _
      positivity
    calc ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t)
        ≤ C₁ * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
            (MeasureTheory.vinogradovCount t k Y : ℝ) := h1
      _ ≤ C₁ * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
            (C₂ * (2 : ℝ) ^ exp₂ * P ^ (exp₂ / 2)) :=
          mul_le_mul_of_nonneg_left hJ_bd hPbase_nn
      _ = C_hi * κ * (P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) * P ^ (exp₂ / 2)) := by
          dsimp [C_hi]; ring
      _ = C_hi * κ * P ^ ((2 * t : ℝ) - θ + ε) := by rw [hPrpow]
      _ ≤ C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
          have : 0 ≤ P ^ ((2 * t : ℝ) - θ + ε) := Real.rpow_nonneg hP_pos.le _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) this
  · have hP_pos : 0 < P := by linarith
    have hpt : ∀ α : ℝ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤ (2 * P₀) ^ (2 * t) := fun α ↦ by
      have htri : ‖dyadicFracExpSum θ P α‖ ≤ 2 * P₀ := by
        rw [dyadicFracExpSum_def]
        refine (norm_sum_le _ _).trans ?_
        have hcard : (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).card ≤ ⌊2 * P⌋₊ := by
          rw [Nat.card_Ioc]; omega
        calc ∑ _x ∈ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊, ‖CircleMethod.stdExp _‖
            = ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).card : ℝ) := by
              simp [CircleMethod.norm_stdExp]
          _ ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast hcard
          _ ≤ 2 * P := Nat.floor_le (by positivity)
          _ ≤ 2 * P₀ := by linarith
      exact pow_le_pow_left₀ (norm_nonneg _) htri _
    have hcont : Continuous (fun α : ℝ ↦ ‖dyadicFracExpSum θ P α‖ ^ (2 * t)) := by
      simp only [dyadicFracExpSum_def]; fun_prop
    have hint : ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        ∫ _α in Set.Icc (-κ) κ, (2 * P₀) ^ (2 * t) :=
      setIntegral_mono_on hcont.integrableOn_Icc continuousOn_const.integrableOn_Icc
        measurableSet_Icc fun α _ ↦ hpt α
    have hconst : ∫ _α in Set.Icc (-κ) κ, (2 * P₀) ^ (2 * t) = (2 * P₀) ^ (2 * t) * (2 * κ) := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
        sub_neg_eq_add, max_eq_left (by linarith)]; ring
    have h1_le : 1 ≤ P ^ ((2 * t : ℝ) - θ + ε) := Real.one_le_rpow hP hexp_main
    calc ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t)
        ≤ C_lo * κ := by rw [hconst] at hint; dsimp [C_lo]; linarith
      _ ≤ C_lo * κ * P ^ ((2 * t : ℝ) - θ + ε) :=
          le_mul_of_one_le_right (by dsimp [C_lo]; positivity) h1_le
      _ ≤ C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
          have : 0 ≤ P ^ ((2 * t : ℝ) - θ + ε) := Real.rpow_nonneg hP_pos.le _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) this

/-- Supercritical mean-value estimate for the full fractional-power exponential sum $f(\alpha; P)$:
for non-integral $\theta > 2$, $2t \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$,
and $\varepsilon > 0$, there exists $C > 0$ independent of $P$ and $\kappa$ such that
$\int_{-\kappa}^\kappa \|f(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{2t - \theta + \varepsilon}$
for all $P \ge 1$ and $\kappa \ge 1$. -/
theorem fracExpSum_meanValue_le {θ : ℝ} {t : ℕ} {ε : ℝ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
  obtain ⟨C₀, hC₀, hdyad⟩ := dyadicFracExpSum_meanValue_le hθ hθ_nint ht hε
  have hk5 : 5 ≤ ⌊2 * θ⌋₊ + 1 := by
    have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have ht15 : 15 ≤ t := by
    have h30 : 30 ≤ (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) := by nlinarith
    omega
  have ht1 : 1 ≤ t := by omega
  have hexp_pos : 0 < (2 * t : ℝ) - θ + ε := by
    have hth : 2 * θ < ((⌊2 * θ⌋₊ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
    have hk_le : ⌊2 * θ⌋₊ + 1 ≤ (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hθ_lt_2t : 2 * θ < ((2 * t : ℕ) : ℝ) :=
      hth.trans_le (by exact_mod_cast (hk_le.trans ht))
    push_cast at hθ_lt_2t
    linarith
  exact fracExpSum_meanValue_of_dyadic ht1 hexp_pos hC₀ hdyad

/-- Scaled supercritical mean-value estimate for $f(\lambda \alpha; P)$: for any fixed real
$\lambda$, non-integral $\theta > 2$,
$2t \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2)$, and $\varepsilon > 0$, there
exists $C > 0$ depending only on $\varepsilon$, $\lambda$, $t$, and $\theta$ such that
$\int_{-\kappa}^\kappa \|f(\lambda \alpha; P)\|^{2t}\,d\alpha \le
C \kappa P^{2t - \theta + \varepsilon}$ whenever $P \ge 1$ and $\kappa |\lambda| \ge 1$. -/
theorem scaled_fracExpSum_meanValue_le {θ : ℝ} {t : ℕ} (lam : ℝ) {ε : ℝ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    (ht : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ 2 * t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P κ : ℝ}, 1 ≤ P → 1 ≤ κ * |lam| →
      ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t) ≤
        C * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
  obtain ⟨C₀, hC₀, hmain⟩ := fracExpSum_meanValue_le hθ hθ_nint ht hε
  refine ⟨C₀ * max 1 |lam| / max 1 |lam| + C₀ * |lam|, ?_, fun {P κ} hP hκlam ↦ ?_⟩
  · by_cases hlam0 : lam = 0
    · simp [hlam0, hC₀]
    · positivity
  · have hlam_abs_pos : 0 < |lam| := by
      by_contra! hle
      have h0 : |lam| = 0 := le_antisymm hle (abs_nonneg lam)
      rw [h0, mul_zero] at hκlam; linarith
    have hlam_ne : lam ≠ 0 := abs_pos.mp hlam_abs_pos
    have hκ_pos : 0 < κ := by
      by_contra! hle
      have hle0 : κ * |lam| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hlam_abs_pos.le
      linarith
    let κ' : ℝ := κ * |lam|
    have hint_eq : ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t) =
        |lam|⁻¹ * ∫ u in Set.Icc (-κ') κ', ‖fracExpSum θ P u‖ ^ (2 * t) := by
      let F : ℝ → ℝ := fun u ↦ (Set.Icc (-κ') κ').indicator (fun v ↦ ‖fracExpSum θ P v‖ ^ (2 * t)) u
      have hF_eq : ∀ α : ℝ,
          (Set.Icc (-κ) κ).indicator (fun α ↦ ‖fracExpSum θ P (lam * α)‖ ^ (2 * t)) α =
            F (|lam| * α) := fun α ↦ by
        have hmem_iff : α ∈ Set.Icc (-κ) κ ↔ |lam| * α ∈ Set.Icc (-κ') κ' := by
          simp only [Set.mem_Icc, κ']
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by nlinarith, by nlinarith⟩
          · rintro ⟨h1, h2⟩
            exact ⟨le_of_mul_le_mul_left (by linarith) hlam_abs_pos,
              le_of_mul_le_mul_left (by linarith) hlam_abs_pos⟩
        have hnorm : ‖fracExpSum θ P (lam * α)‖ = ‖fracExpSum θ P (|lam| * α)‖ := by
          rcases le_or_gt 0 lam with hpos | hneg
          · rw [abs_of_nonneg hpos]
          · rw [abs_of_neg hneg, neg_mul, ← star_fracExpSum, norm_star]
        by_cases hα : α ∈ Set.Icc (-κ) κ
        · have hα' : |lam| * α ∈ Set.Icc (-κ') κ' := hmem_iff.mp hα
          simp only [Set.indicator_of_mem hα, F, Set.indicator_of_mem hα', hnorm]
        · have hα' : |lam| * α ∉ Set.Icc (-κ') κ' := fun h ↦ hα (hmem_iff.mpr h)
          simp only [Set.indicator_of_notMem hα, F, Set.indicator_of_notMem hα']
      rw [← integral_indicator measurableSet_Icc,
        integral_congr_ae (Filter.Eventually.of_forall hF_eq),
        Measure.integral_comp_mul_left F |lam|, smul_eq_mul, abs_of_pos (inv_pos.mpr hlam_abs_pos)]
      congr 1
      exact integral_indicator measurableSet_Icc
    have hbd := hmain (P := P) (κ := κ') hP hκlam
    have hP_pos : 0 < P := by linarith
    have hP_nn : 0 ≤ P ^ ((2 * t : ℝ) - θ + ε) := Real.rpow_nonneg hP_pos.le _
    calc ∫ α in Set.Icc (-κ) κ, ‖fracExpSum θ P (lam * α)‖ ^ (2 * t)
        = |lam|⁻¹ * ∫ u in Set.Icc (-κ') κ', ‖fracExpSum θ P u‖ ^ (2 * t) := hint_eq
      _ ≤ |lam|⁻¹ * (C₀ * κ' * P ^ ((2 * t : ℝ) - θ + ε)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C₀ * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
          dsimp [κ']; field_simp [hlam_abs_pos.ne']
      _ ≤ (C₀ * max 1 |lam| / max 1 |lam| + C₀ * |lam|) * κ * P ^ ((2 * t : ℝ) - θ + ε) := by
          have hC_ge : C₀ ≤ C₀ * max 1 |lam| / max 1 |lam| + C₀ * |lam| := by
            have h1 : 0 < max 1 |lam| := by positivity
            have heq : C₀ * max 1 |lam| / max 1 |lam| = C₀ := by field_simp [h1.ne']
            rw [heq]; linarith [mul_nonneg hC₀.le (abs_nonneg lam)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge hκ_pos.le) hP_nn

end Papers.arxiv_2107_14536
