module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity, Boundary Limits, and Exact Inversion of the Stirling Distribution Sum

This module proves continuity, strict monotonicity, right-hand and large-argument limits, unique
exact invertibility of $S'_{n,m}(\theta) = s$ on $(0, \infty)$ for $2 \le m \le n$ and
$s \in (0, 1)$, the transition point $\theta_t$ (`` item 2,
``), and the complementary and Fu's $F_s$ inversion equivalences
(``, ``) of Swaine L. Chen and Nico M. Temme
(`arXiv:2111.11221v1`).

## Main declarations

* `Papers.arxiv_2111_11221.strictMonoOn_stirlingSumS`: strict monotonicity of
  $\theta \mapsto S'_{n,m}(\theta)$ on $(0, \infty)$ for $2 \le m \le n$.
* `Papers.arxiv_2111_11221.tendsto_stirlingSumS_zero_and_atTop`: boundary limits
  $S'_{n,m}(\theta) \to 0$ as $\theta \to 0^+$ and $S'_{n,m}(\theta) \to 1$ as $\theta \to +\infty$.
* `Papers.arxiv_2111_11221.existsUnique_stirlingSumS_eq` / `invertStirlingSumS`: unique positive
  solution of $S'_{n,m}(\theta) = s$.
* `Papers.arxiv_2111_11221.transitionPoint` / `transitionPoint_spec`: the transition value
  $\theta_t$ satisfying $S'_{n,m}(\theta_t) = T'_{n,m}(\theta_t) = 1/2$ and $F_s(\theta_t) = 0$.
* `Papers.arxiv_2111_11221.stirlingSumS_eq_iff_stirlingSumT_eq` / `fuFs_eq_iff`: Remarks 4.1
  and 4.2.

## Source correspondence

* `SumAsy02-Rev.tex`, ``,
  `` (item 2), ``, ``,
  ``, `` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Polynomial Topology

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `θ ↦ (ascPochhammer ℝ n).eval θ` on `ℝ`. -/
theorem continuous_eval_ascPochhammer (n : ℕ) :
    Continuous (fun θ : ℝ ↦ (ascPochhammer ℝ n).eval θ) := by
  have heq : (fun θ : ℝ ↦ (ascPochhammer ℝ n).eval θ) =
      fun θ : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ k :=
    funext (ascPochhammer_eval_eq_sum_signedStirlingFirst n)
  rw [heq]
  exact continuous_finset_sum_real _ _ fun k _ ↦ by continuity

/-- Continuity of `θ ↦ S'_{n,m}(θ)` on `(0, ∞)`. -/
theorem continuousOn_stirlingSumS (n m : ℕ) :
    ContinuousOn (stirlingSumS n m) (Set.Ioi 0) := by
  rw [funext (stirlingSumS_eq_sum_stirlingFirst n m)]
  refine ContinuousOn.div ?_ (continuous_eval_ascPochhammer n).continuousOn
    (fun θ hθ ↦ (ascPochhammer_pos n θ hθ).ne')
  exact (continuous_finset_sum_real _ _ fun k _ ↦ by continuity).continuousOn

/-- Strict monotonicity of `θ ↦ S'_{n,m}(θ)` on `(0, ∞)` for `2 ≤ m ≤ n` (``). -/
theorem strictMonoOn_stirlingSumS {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    StrictMonoOn (stirlingSumS n m) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [Set.mem_Ioi] at hθ₁ hθ₂
  set A : ℝ → ℝ := fun θ ↦ ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * θ ^ (k - m)
  set B : ℝ → ℝ := fun θ ↦ ∑ k ∈ Finset.Ico 1 m, (Nat.stirlingFirst n k : ℝ) * (1 / θ) ^ (m - k)
  have hA_pos : ∀ {θ : ℝ}, 0 < θ → 0 < A θ := fun {θ} hθ ↦ by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨n, Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩, ?_⟩
    rw [Nat.stirlingFirst_self, Nat.cast_one, one_mul]
    exact pow_pos hθ (n - m)
  have hB_pos : ∀ {θ : ℝ}, 0 < θ → 0 < B θ := fun {θ} hθ ↦ by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩, ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.stirlingFirst_one_right]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (pow_pos (by positivity) (m - 1))
  have hrep : ∀ {θ : ℝ}, 0 < θ → stirlingSumS n m θ = A θ / (A θ + B θ) := fun {θ} hθ ↦ by
    have hθm : θ ^ m ≠ 0 := pow_ne_zero m hθ.ne'
    have hA_mul : θ ^ m * A θ = ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hk.1]
    have hB_mul : θ ^ m * B θ = ∑ k ∈ Finset.range m, (Nat.stirlingFirst n k : ℝ) * θ ^ k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.stirlingFirst_succ_zero,
        Nat.cast_zero, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hpow : θ ^ m * (1 / θ) ^ (m - k) = θ ^ k := by
        rw [one_div, inv_pow, ← div_eq_mul_inv,
          div_eq_iff (pow_ne_zero (m - k) hθ.ne'), ← pow_add, Nat.add_sub_of_le hk.2.le]
      rw [mul_left_comm, hpow]
    have hpoch := sum_range_add_sum_Icc_stirlingFirst n m θ
    rw [stirlingSumS_eq_sum_stirlingFirst, ← hpoch, ← hA_mul, ← hB_mul, ← mul_add, add_comm (A θ),
      mul_div_mul_left _ _ hθm, add_comm]
  have hA_le : A θ₁ ≤ A θ₂ := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₁.le hlt.le (k - m)) (Nat.cast_nonneg _)
  have hB_lt : B θ₂ < B θ₁ := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hθ₁ hlt.le) (m - k))
        (Nat.cast_nonneg _)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [Nat.stirlingFirst_one_right]
      refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos d))
      exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt hθ₁ hlt) (by positivity) (by omega)
  rw [hrep hθ₁, hrep hθ₂, div_lt_div_iff₀ (add_pos (hA_pos hθ₁) (hB_pos hθ₁))
    (add_pos (hA_pos hθ₂) (hB_pos hθ₂))]
  nlinarith [hA_pos hθ₁, hA_pos hθ₂, hB_pos hθ₁, hB_pos hθ₂]

/-- Right-hand limit `S'_{n,m}(θ) → 0` as `θ → 0⁺` for `2 ≤ m ≤ n`, and limit `S'_{n,m}(θ) → 1`
as `θ → +∞` for `m ≤ n` (``, L383). -/
theorem tendsto_stirlingSumS_zero_and_atTop {n m : ℕ} (hmn : m ≤ n) :
    (2 ≤ m → Tendsto (stirlingSumS n m) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (stirlingSumS n m) atTop (𝓝 1) := by
  constructor
  · intro hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hcongr : stirlingSumS (d + 1) m =ᶠ[𝓝[>] 0] fun θ : ℝ ↦
        (θ * ∑ k ∈ Finset.Icc m (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 2)) /
          (∑ k ∈ Finset.Icc 1 (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      rw [Set.mem_Ioi] at hθ
      have hθ0 : θ ≠ 0 := hθ.ne'
      have hnum : (∑ k ∈ Finset.Icc m (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ k) =
          θ * (θ * ∑ k ∈ Finset.Icc m (d + 1),
            (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk2 : 2 ≤ k := le_trans hm hk.1
        have hpow : θ ^ k = θ ^ (k - 2) * (θ * θ) := by
          rw [← sq, ← pow_add, Nat.sub_add_cancel hk2]
        rw [hpow]
        ring
      have hden : (ascPochhammer ℝ (d + 1)).eval θ =
          θ * ∑ k ∈ Finset.Icc 1 (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 1) := by
        rw [ascPochhammer_eval_eq_sum_signedStirlingFirst]
        simp_rw [neg_one_pow_mul_signedStirlingFirst]
        have hr : Finset.range (d + 1 + 1) = insert 0 (Finset.Icc 1 (d + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp), Nat.stirlingFirst_succ_zero,
          Nat.cast_zero, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hpow : θ ^ k = θ ^ (k - 1) * θ := by
          rw [← pow_succ, Nat.sub_add_cancel hk.1]
        rw [hpow]
        ring
      rw [stirlingSumS_eq_sum_stirlingFirst, hnum, hden, mul_div_mul_left _ _ hθ0]
    refine Tendsto.congr' hcongr.symm ?_
    have hnum_cont : Continuous fun θ : ℝ ↦
        θ * ∑ k ∈ Finset.Icc m (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 2) :=
      continuous_id.mul (continuous_finset_sum_real _ _ fun k _ ↦ by continuity)
    have hden_cont : Continuous fun θ : ℝ ↦
        ∑ k ∈ Finset.Icc 1 (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 1) :=
      continuous_finset_sum_real _ _ fun k _ ↦ by continuity
    have hden0 :
        (∑ k ∈ Finset.Icc 1 (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * (0 : ℝ) ^ (k - 1)) =
          (d.factorial : ℝ) := by
      have hsplit : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), show 1 - 1 = 0 by rfl, pow_zero, mul_one,
        Nat.stirlingFirst_one_right]
      have hrest :
          ∑ k ∈ Finset.Icc 2 (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * (0 : ℝ) ^ (k - 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [zero_pow (by omega), mul_zero]
      rw [hrest, add_zero]
    have hlim : Tendsto (fun θ : ℝ ↦
        (θ * ∑ k ∈ Finset.Icc m (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 2)) /
          (∑ k ∈ Finset.Icc 1 (d + 1), (Nat.stirlingFirst (d + 1) k : ℝ) * θ ^ (k - 1))) (𝓝 0)
        (𝓝 ((0 * ∑ k ∈ Finset.Icc m (d + 1),
          (Nat.stirlingFirst (d + 1) k : ℝ) * (0 : ℝ) ^ (k - 2)) / (d.factorial : ℝ))) :=
      (hnum_cont.tendsto 0).div (hden0 ▸ hden_cont.tendsto 0)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    rw [zero_mul, zero_div] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · by_cases hm2 : 2 ≤ m
    · suffices Tendsto (fun θ : ℝ ↦ 1 - stirlingSumT n m θ) atTop (𝓝 (1 - 0)) by
        rw [sub_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
        rw [stirlingSumT_eq_one_sub n m hθ, sub_sub_cancel]
      refine tendsto_const_nhds.sub ?_
      have hnn : ∀ᶠ θ : ℝ in atTop, 0 ≤ stirlingSumT n m θ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
        rw [stirlingSumT_eq_sum_stirlingFirst]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (ascPochhammer_pos n θ hθ).le
      have hle : ∀ᶠ θ : ℝ in atTop,
          stirlingSumT n m θ ≤
            ∑ k ∈ Finset.range m, (Nat.stirlingFirst n k : ℝ) * (1 / θ) ^ (n - k) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
        rw [stirlingSumT_eq_sum_stirlingFirst, Finset.sum_div]
        have hpoch_ge : θ ^ n ≤ (ascPochhammer ℝ n).eval θ := by
          rw [ascPochhammer_eval_eq_sum_signedStirlingFirst]
          simp_rw [neg_one_pow_mul_signedStirlingFirst]
          have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
          calc θ ^ n = (Nat.stirlingFirst n n : ℝ) * θ ^ n := by simp [Nat.stirlingFirst_self]
            _ ≤ ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : ℝ) * θ ^ k :=
              Finset.single_le_sum (f := fun k ↦ (Nat.stirlingFirst n k : ℝ) * θ ^ k)
                (fun k _ ↦ by positivity) hmem
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hle1 : (Nat.stirlingFirst n k : ℝ) * θ ^ k / (ascPochhammer ℝ n).eval θ ≤
            (Nat.stirlingFirst n k : ℝ) * θ ^ k / θ ^ n :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hθ n) hpoch_ge
        refine hle1.trans_eq ?_
        have hpow : θ ^ k / θ ^ n = (1 / θ) ^ (n - k) := by
          have hle_kn : k ≤ n := by omega
          rw [one_div, inv_pow, ← one_div, div_eq_div_iff (pow_ne_zero n hθ.ne')
            (pow_ne_zero (n - k) hθ.ne'), one_mul, ← pow_add, Nat.add_sub_of_le hle_kn]
        rw [mul_div_assoc, hpow]
      have hlim0 : Tendsto (fun θ : ℝ ↦
          ∑ k ∈ Finset.range m, (Nat.stirlingFirst n k : ℝ) * (1 / θ) ^ (n - k)) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ k ∈ Finset.range m, (0 : ℝ) by simp]
        refine tendsto_finset_sum_real _ _ _ fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hnk : n - k ≠ 0 := by omega
        have hpow0 : (0 : ℝ) ^ (n - k) = 0 := zero_pow hnk
        have ht : Tendsto (fun θ : ℝ ↦ (Nat.stirlingFirst n k : ℝ) * (1 / θ) ^ (n - k)) atTop
            (𝓝 ((Nat.stirlingFirst n k : ℝ) * (0 : ℝ) ^ (n - k))) :=
          ((tendsto_const_nhds.div_atTop tendsto_id).pow (n - k)).const_mul _
        simpa [hpow0] using ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 hnn hle
    · push Not at hm2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
      interval_cases m
      · exact ((stirlingSumS_zero_and_one n hθ).1).symm
      · exact ((stirlingSumS_zero_and_one n hθ).2 hmn).symm

/-- Existence and uniqueness of `θ > 0` solving `S'_{n,m}(θ) = s` for `2 ≤ m ≤ n` and
`s ∈ (0, 1)` (``). -/
theorem existsUnique_stirlingSumS_eq {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! θ : ℝ, 0 < θ ∧ stirlingSumS n m θ = s := by
  have h0 := (tendsto_stirlingSumS_zero_and_atTop hmn).1 hm
  have h1 := (tendsto_stirlingSumS_zero_and_atTop hmn).2
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((h0.eventually (eventually_lt_nhds hs.1)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hab⟩ :=
    ((h1.eventually (eventually_gt_nhds hs.2)).and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (stirlingSumS n m) (Set.Icc a b) :=
    (continuousOn_stirlingSumS n m).mono fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
    intermediate_value_Icc hab.le hcont ⟨ha_lt.le, hb_gt.le⟩
  have hθ_pos : 0 < θ := ha_pos.trans_le hθ_mem.1
  refine ⟨θ, ⟨hθ_pos, hθ_eq⟩, fun θ' hθ' ↦ ?_⟩
  exact (strictMonoOn_stirlingSumS hm hmn).injOn hθ'.1 hθ_pos (hθ'.2.trans hθ_eq.symm)

/-- Unique positive inverse `θ` solving `S'_{n,m}(θ) = s` for `2 ≤ m ≤ n` and `s ∈ (0, 1)`
(``), totalized by `0` outside the valid parameter domain. -/
def invertStirlingSumS (n m : ℕ) (s : ℝ) : ℝ :=
  if h : 2 ≤ m ∧ m ≤ n ∧ s ∈ Set.Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_stirlingSumS_eq h.1 h.2.1 h.2.2).exists
  else 0

/-- Positivity of `invertStirlingSumS n m s` on `2 ≤ m ≤ n` and `s ∈ (0, 1)`. -/
theorem invertStirlingSumS_pos {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invertStirlingSumS n m s := by
  have h : 2 ≤ m ∧ m ≤ n ∧ s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm, hmn, hs⟩
  rw [invertStirlingSumS, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_stirlingSumS_eq hm hmn hs).exists).1

@[simp]
theorem stirlingSumS_invertStirlingSumS {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    stirlingSumS n m (invertStirlingSumS n m s) = s := by
  have h : 2 ≤ m ∧ m ≤ n ∧ s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm, hmn, hs⟩
  rw [invertStirlingSumS, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_stirlingSumS_eq hm hmn hs).exists).2

@[simp]
theorem invertStirlingSumS_stirlingSumS {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {θ : ℝ} (hθ : 0 < θ) :
    invertStirlingSumS n m (stirlingSumS n m θ) = θ := by
  have hs : stirlingSumS n m θ ∈ Set.Ioo (0 : ℝ) 1 := stirlingSumS_mem_Ioo hm hmn hθ
  exact (existsUnique_stirlingSumS_eq hm hmn hs).unique
    ⟨invertStirlingSumS_pos hm hmn hs, stirlingSumS_invertStirlingSumS hm hmn hs⟩ ⟨hθ, rfl⟩

/-- The transition point `θ_t > 0` at which `S'_{n,m}(θ_t) = T'_{n,m}(θ_t) = 1/2` and Fu's
statistic `F_s` vanishes (``, `` item 2). -/
def transitionPoint (n m : ℕ) : ℝ :=
  invertStirlingSumS n m (1 / 2)

theorem transitionPoint_def (n m : ℕ) :
    transitionPoint n m = invertStirlingSumS n m (1 / 2) := by rfl

/-- Positivity and defining changeover identities `S'_{n,m}(θ_t) = 1/2`, `T'_{n,m}(θ_t) = 1/2`,
and `F_s(θ_t) = 0` at the transition point `θ_t` for `2 ≤ m ≤ n` (``,
`` item 2). -/
theorem transitionPoint_spec {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    0 < transitionPoint n m ∧
      stirlingSumS n m (transitionPoint n m) = 1 / 2 ∧
      stirlingSumT n m (transitionPoint n m) = 1 / 2 ∧
      fuFs n m (transitionPoint n m) = 0 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hpos : 0 < transitionPoint n m := invertStirlingSumS_pos hm hmn hs
  have hS : stirlingSumS n m (transitionPoint n m) = 1 / 2 :=
    stirlingSumS_invertStirlingSumS hm hmn hs
  have hT : stirlingSumT n m (transitionPoint n m) = 1 / 2 := by
    rw [stirlingSumT_eq_one_sub n m hpos, hS]
    norm_num
  have hF : fuFs n m (transitionPoint n m) = 0 := by
    rw [fuFs_def, hS]
    norm_num
  exact ⟨hpos, hS, hT, hF⟩

/-- Complementary inversion equivalence `S'_{n,m}(θ) = s ↔ T'_{n,m}(θ) = 1 - s` for `θ > 0`
(``). -/
theorem stirlingSumS_eq_iff_stirlingSumT_eq (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    stirlingSumS n m θ = s ↔ stirlingSumT n m θ = 1 - s := by
  rw [stirlingSumT_eq_one_sub n m hθ]
  constructor <;> intro h <;> linarith

/-- Equivalence of solving `F_s = f` (`f ∈ ℝ`) with `S'_{n,m}(θ) = e^f / (1 + e^f)` and
`T'_{n,m}(θ) = 1 / (1 + e^f)` for `2 ≤ m ≤ n` and `θ > 0` (``,
``). -/
theorem fuFs_eq_iff {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {θ : ℝ} (hθ : 0 < θ) (f : ℝ) :
    (fuFs n m θ = f ↔ stirlingSumS n m θ = Real.exp f / (1 + Real.exp f)) ∧
      (fuFs n m θ = f ↔ stirlingSumT n m θ = 1 / (1 + Real.exp f)) := by
  have hmem := stirlingSumS_mem_Ioo hm hmn hθ
  have h1S : 0 < 1 - stirlingSumS n m θ := sub_pos.mpr hmem.2
  have hrat_pos : 0 < stirlingSumS n m θ / (1 - stirlingSumS n m θ) := div_pos hmem.1 h1S
  have hexp1 : (1 : ℝ) + Real.exp f ≠ 0 := by positivity
  have hfirst : fuFs n m θ = f ↔ stirlingSumS n m θ = Real.exp f / (1 + Real.exp f) := by
    rw [fuFs_def]
    constructor <;> intro h
    · have hexp_eq : stirlingSumS n m θ / (1 - stirlingSumS n m θ) = Real.exp f := by
        rw [← h, Real.exp_log hrat_pos]
      rw [div_eq_iff h1S.ne'] at hexp_eq
      rw [eq_div_iff hexp1]
      linarith
    · have hrat_eq : stirlingSumS n m θ / (1 - stirlingSumS n m θ) = Real.exp f := by
        rw [h]
        field_simp
        ring
      rw [hrat_eq, Real.log_exp]
  refine ⟨hfirst, hfirst.trans ?_⟩
  rw [stirlingSumS_eq_iff_stirlingSumT_eq n m hθ]
  have hsub : 1 - Real.exp f / (1 + Real.exp f) = 1 / (1 + Real.exp f) := by
    field_simp
    ring
  rw [hsub]

end Papers.arxiv_2111_11221
