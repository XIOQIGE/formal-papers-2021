module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Atar, Isaac Keslassy, Gal Mendelson,
   Ariel Orda, Shay Vargaftik, "On the Persistent-Idle Load Distribution Policy Under Batch
   Arrivals and Random Service Capacity", arXiv:2103.12140v1, https://arxiv.org/abs/2103.12140v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12140.Excursion
public import PaperLib.Probability.RandomWalk.ReflectedWalkMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Lyapunov Function, Drift Parameters, and Reflected-Walk Moment Bound

Formalization of the Lyapunov function $\mathcal{L}(\alpha) = \sum_{i=1}^n \alpha_i^{1+\gamma}$,
finite sublevel balls, existence of drift parameters $(\gamma, \varepsilon, u, C_{\mathrm{rrw}},
\mathcal{C})$, the Appendix reflected random walk bound Eq. (65) / Eq. (86), and the
one-excursion quadratic moment bound.

## Main declarations

* `lyapunovFun`, `lyapunovBall`, `finite_lyapunovBall`: Lyapunov function
  $\mathcal{L}(\alpha) = \sum_i \alpha_i^{1+\gamma}$ and finite sublevel ball
  $\{\alpha : \sum_i \alpha_i \le \mathcal{C}\}$.
* `sub_nat_rpow_le`: Convexity bound for draining queues.
* `exists_piDriftParams`: Existence of $\gamma \in (0, 1]$, $\varepsilon > 0$, $u > s_{\max}^2$,
  $C_{\mathrm{rrw}} \ge 0$, and $\mathcal{C} > 0$.
* `piExc_rrw_bound`: Reflected random walk bound Eq. (86) for server $l_0$ using
  `ProbabilityTheory.integral_reflectedWalk_random_rpow_le`.
* `piExc_second_moment_le`: One-excursion quadratic moment bound in $\max(Q_M(\alpha), 1)^2$.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3, and Section 5 (`Appendix`), Eq. (86).

## Formalization notes

* Eq. (65) (`main.tex:904`) and Eq. (86) (`main.tex:1483`) print
  $16\sigma_i + 8\sigma_i^{1/2}(\beta_i)^+$ in place of
  $16\sigma_i^2 + 8\sigma_i(\beta_i)^+$. We use the corrected variance coefficient from
  `ProbabilityTheory.integral_reflectedWalk_random_rpow_le`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Lyapunov function and finite sublevel ball -/

/-- Lyapunov function $\mathcal{L}(\alpha) = \sum_{i=1}^n \alpha_i^{1+\gamma}$. -/
noncomputable def lyapunovFun {n : ℕ} (γ : ℝ) (α : FullState n) : ℝ :=
  ∑ i : Fin n, (α.1 i : ℝ) ^ (1 + γ)

theorem lyapunovFun_def {n : ℕ} (γ : ℝ) (α : FullState n) :
    lyapunovFun γ α = ∑ i : Fin n, (α.1 i : ℝ) ^ (1 + γ) := by
  rfl

theorem lyapunovFun_nonneg {n : ℕ} (γ : ℝ) (α : FullState n) : 0 ≤ lyapunovFun γ α :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem lyapunovFun_le_mul_sq {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (α : FullState n) :
    lyapunovFun γ α ≤ (n : ℝ) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  rw [lyapunovFun_def]
  have hterm : ∀ i : Fin n, (α.1 i : ℝ) ^ (1 + γ) ≤ (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
    intro i
    have hM1 : (1 : ℝ) ≤ (max (maxQueue α.1) 1 : ℝ) := by
      exact_mod_cast le_max_right (maxQueue α.1) 1
    have hqM : (α.1 i : ℝ) ≤ (max (maxQueue α.1) 1 : ℝ) := by
      exact_mod_cast (le_maxQueue α.1 i).trans (le_max_left _ 1)
    have h1 : (α.1 i : ℝ) ^ (1 + γ) ≤ (max (maxQueue α.1) 1 : ℝ) ^ (1 + γ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hqM (by linarith)
    have h2 : (max (maxQueue α.1) 1 : ℝ) ^ (1 + γ) ≤ (max (maxQueue α.1) 1 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    simpa only [Real.rpow_two] using h1.trans h2
  calc
    ∑ i : Fin n, (α.1 i : ℝ) ^ (1 + γ)
        ≤ ∑ _ : Fin n, (max (maxQueue α.1) 1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by simp

/-- Sublevel ball $B(\mathcal{C}) = \{\alpha \in \hat{\mathcal{A}} :
\sum_i \alpha_i \le \mathcal{C}\}$. -/
def lyapunovBall {n : ℕ} (C_set : ℝ) : Set (FullState n) :=
  {α | ∑ i : Fin n, (α.1 i : ℝ) ≤ C_set}

@[simp] theorem mem_lyapunovBall_iff {n : ℕ} (C_set : ℝ) (α : FullState n) :
    α ∈ lyapunovBall C_set ↔ ∑ i : Fin n, (α.1 i : ℝ) ≤ C_set := by
  rfl

theorem finite_lyapunovBall (n : ℕ) (C_set : ℝ) : (lyapunovBall (n := n) C_set).Finite := by
  let N : ℕ := Nat.floor (max C_set 0)
  have hsub : lyapunovBall (n := n) C_set ⊆
      (Set.pi Set.univ fun _ : Fin n ↦ (Finset.Iic N : Set ℕ)) ×ˢ (Set.univ : Set (Fin n)) := by
    intro α hα
    refine ⟨fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_Iic.mpr ?_), Set.mem_univ _⟩
    have hle : (α.1 i : ℝ) ≤ ∑ j : Fin n, (α.1 j : ℝ) :=
      Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α.1 j)) (Finset.mem_univ i)
    exact Nat.le_floor (hle.trans (hα.trans (le_max_left _ 0)))
  exact ((Set.Finite.pi fun _ ↦ (Finset.Iic N).finite_toSet).prod Set.finite_univ).subset hsub

theorem emptyState_mem_lyapunovBall {n : ℕ} {C_set : ℝ} (hC : 0 ≤ C_set) (i : Fin n) :
    emptyState i ∈ lyapunovBall C_set := by
  simp [hC]

/-! ### Elementary algebraic inequalities and drift parameters -/

/-- Taylor/convexity inequality: for $0 < \gamma \le 1$ and $Q, R \in \mathbb{N}$,
$([Q - R]^+)^{1+\gamma} - Q^{1+\gamma} \le -Q^\gamma (Q \wedge R)$. -/
theorem sub_nat_rpow_le (Q R : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) :
    ((Q - R : ℕ) : ℝ) ^ (1 + γ) - (Q : ℝ) ^ (1 + γ) ≤
      -((Q : ℝ) ^ γ) * min (Q : ℝ) (R : ℝ) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp [Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < 1 + γ)),
      Real.zero_rpow (ne_of_gt hγ0)]
  · have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    let x : ℝ := max 0 (1 - (R : ℝ) / (Q : ℝ))
    have hx0 : 0 ≤ x := le_max_left _ _
    have hx1 : x ≤ 1 := max_le zero_le_one (sub_le_self 1 (div_nonneg (Nat.cast_nonneg R)
      (le_of_lt hQ_pos)))
    have hqr_eq : ((Q - R : ℕ) : ℝ) = (Q : ℝ) * x := by
      by_cases hle : R ≤ Q
      · rw [Nat.cast_sub hle]
        have hx_eq : x = 1 - (R : ℝ) / (Q : ℝ) := max_eq_right <| sub_nonneg.mpr <|
          (div_le_one hQ_pos).mpr (Nat.cast_le.mpr hle)
        rw [hx_eq, mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hQ_pos)]
      · have hlt : Q ≤ R := Nat.le_of_not_le hle
        rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero]
        have hx_eq : x = 0 := max_eq_left <| sub_nonpos.mpr <|
          (one_le_div hQ_pos).mpr (Nat.cast_le.mpr hlt)
        rw [hx_eq, mul_zero]
    have hx_pow : x ^ (1 + γ) ≤ x := Real.rpow_le_self_of_le_one hx0 hx1 (by linarith)
    have hmul : (Q : ℝ) ^ (1 + γ) * x ^ (1 + γ) - (Q : ℝ) ^ (1 + γ) ≤
        (Q : ℝ) ^ (1 + γ) * (x - 1) := by
      have := mul_le_mul_of_nonneg_left hx_pow (Real.rpow_nonneg (le_of_lt hQ_pos) (1 + γ))
      linarith
    have hleft : ((Q - R : ℕ) : ℝ) ^ (1 + γ) = (Q : ℝ) ^ (1 + γ) * x ^ (1 + γ) := by
      rw [hqr_eq, Real.mul_rpow (le_of_lt hQ_pos) hx0]
    have hright : (Q : ℝ) ^ (1 + γ) * (x - 1) = -((Q : ℝ) ^ γ) * min (Q : ℝ) (R : ℝ) := by
      have hQsplit : (Q : ℝ) ^ (1 + γ) = (Q : ℝ) ^ γ * (Q : ℝ) := by
        rw [add_comm, Real.rpow_add hQ_pos, Real.rpow_one]
      have hx_sub : (Q : ℝ) * (x - 1) = -min (Q : ℝ) (R : ℝ) := by
        by_cases hle : (R : ℝ) ≤ (Q : ℝ)
        · have hx_eq : x = 1 - (R : ℝ) / (Q : ℝ) := max_eq_right <| sub_nonneg.mpr <|
            (div_le_one hQ_pos).mpr hle
          rw [hx_eq, min_eq_right hle, mul_sub_left_distrib, mul_sub, mul_one,
            mul_div_cancel₀ _ (ne_of_gt hQ_pos)]
          ring
        · have hlt : (Q : ℝ) ≤ (R : ℝ) := le_of_not_ge hle
          have hx_eq : x = 0 := max_eq_left <| sub_nonpos.mpr <| (one_le_div hQ_pos).mpr hlt
          rw [hx_eq, min_eq_left hlt]
          ring
      rw [hQsplit, mul_assoc, hx_sub]
      ring
    linarith [hleft, hmul, hright]

private lemma exists_rpow_threshold {ε C_rrw a_coeff : ℝ} (hε : 0 < ε) (hC : 0 ≤ C_rrw)
    (ha : 0 ≤ a_coeff) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {smax : ℕ} (hsmax : 1 ≤ smax) :
    ∃ u : ℝ, (smax : ℝ) ^ 2 < u ∧
      ∀ x : ℝ, u / (smax : ℝ) < x →
        ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
          a_coeff * x ^ γ < 0 := by
  let α : ℝ := min γ ((1 + γ) / 4)
  have hα_pos : 0 < α := lt_min hγ0 (by linarith)
  have hα_le_γ : α ≤ γ := min_le_left _ _
  have hα_le_q : α ≤ (1 + γ) / 4 := min_le_right _ _
  have hα_le_one : α ≤ 1 := hα_le_γ.trans hγ1
  let K : ℝ := ε + C_rrw + a_coeff
  have hK_pos : 0 < K := by positivity
  let X₀ : ℝ := max 1 (((K / (2 * ε)) + 1) ^ (1 / α))
  have hsmax_pos : (0 : ℝ) < (smax : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := max ((smax : ℝ) ^ 2 + 1) (X₀ * (smax : ℝ) + 1)
  refine ⟨u, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hX₀_lt : X₀ < u / (smax : ℝ) := (lt_div_iff₀ hsmax_pos).mpr (by
    have : X₀ * (smax : ℝ) + 1 ≤ u := le_max_right _ _
    linarith)
  have hx_gt : X₀ < x := hX₀_lt.trans hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) (le_of_lt hx_gt)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h_base : ((K / (2 * ε)) + 1) ^ (1 / α) < x := lt_of_le_of_lt (le_max_right _ _) hx_gt
  have hxα : K / (2 * ε) + 1 < x ^ α := by
    have hrhs : ((K / (2 * ε) + 1) ^ (1 / α)) ^ α = K / (2 * ε) + 1 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hα_pos), Real.rpow_one]
    calc
      K / (2 * ε) + 1 = ((K / (2 * ε) + 1) ^ (1 / α)) ^ α := hrhs.symm
      _ < x ^ α := Real.rpow_lt_rpow (by positivity) h_base hα_pos
  have hK_lt : K < 2 * ε * x ^ α := by
    have h1 : K / (2 * ε) < x ^ α := by linarith
    have h2 : K < x ^ α * (2 * ε) := (div_lt_iff₀ (by positivity)).mp h1
    linarith
  have hpow1 : x ≤ x ^ (1 + γ - α) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 : ℝ) ≤ 1 + γ - α)
  have hpow2 : x ^ ((3 : ℝ) / 4 * (1 + γ)) ≤ x ^ (1 + γ - α) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hpow3 : x ^ γ ≤ x ^ (1 + γ - α) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsplit : x ^ (1 + γ) = x ^ (1 + γ - α) * x ^ α := by
    rw [← Real.rpow_add hx_pos, sub_add_cancel]
  have hrem_pos : 0 < x ^ (1 + γ - α) := Real.rpow_pos_of_pos hx_pos _
  have hmain : ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
      a_coeff * x ^ γ ≤ (K - 2 * ε * x ^ α) * x ^ (1 + γ - α) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hpow1 (le_of_lt hε)
    have h2 := mul_le_mul_of_nonneg_left hpow2 hC
    have h3 := mul_le_mul_of_nonneg_left hpow3 ha
    linarith
  have hneg : (K - 2 * ε * x ^ α) * x ^ (1 + γ - α) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hrem_pos
  exact hmain.trans_lt hneg

/-- Existence of Lyapunov drift parameters $(\gamma, \varepsilon, u, C_{\mathrm{rrw}}, \mathcal{C})$
under the subcritical load condition $\lambda < \sum_{i=1}^n \mu_i$. -/
theorem exists_piDriftParams {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    ∃ (γ ε u C_rrw C_set : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ (smax : ℝ) ^ 2 < u ∧ 0 ≤ C_rrw ∧ 0 < C_set ∧
      (∀ i : Fin n,
        (16 * (sigmaASq νA + sigmaSSq νS i) +
          8 * Real.sqrt (sigmaASq νA + sigmaSSq νS i) * max 0 (lam νA - mu νS i)) ^
            ((1 + γ) / 2) ≤ C_rrw) ∧
      (∀ j : Fin n,
        (max 0 (lam νA - mu νS j)) ^ (1 + γ) -
          ∑ i ∈ Finset.univ.erase j, mu νS i ≤ -2 * ε) ∧
      (∀ x : ℝ, u / (smax : ℝ) < x →
        ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
          ((n : ℝ) - 1) * (smax : ℝ) * x ^ γ < 0) ∧
      (n : ℝ) * ((smax : ℝ) * u +
        (ε * u +
          (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
            (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))) * u ^ (1 + γ) +
          C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))) ^ (1 / γ)) < C_set ∧
      (n : ℝ) * ((n : ℝ) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
        2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
        ε * (1 + lam νA) + 1) ^ (1 / γ) < C_set := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : NeZero n := ⟨by omega⟩
  let ε₀ : ℝ := (∑ i : Fin n, mu νS i) - lam νA
  have hε₀ : 0 < ε₀ := sub_pos.mpr hsub
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (mu νS)
  have hμmin : 1 ≤ μmin := (Finset.le_inf'_iff Finset.univ_nonempty (mu νS)).mpr
    fun i _ ↦ one_le_mu νS hS_supp i
  let ε : ℝ := min ε₀ μmin / 4
  have hε : 0 < ε := by positivity
  let g : Fin n → ℝ → ℝ := fun j x ↦
    (max 0 (lam νA - mu νS j)) ^ (1 + x) - ∑ i ∈ Finset.univ.erase j, mu νS i
  have hg0 : ∀ j : Fin n, g j 0 ≤ -4 * ε := by
    intro j
    have hsplit : ∑ i : Fin n, mu νS i = mu νS j + ∑ i ∈ Finset.univ.erase j, mu νS i :=
      (Finset.add_sum_erase Finset.univ (mu νS) (Finset.mem_univ j)).symm
    have hg_eq : g j 0 = max 0 (lam νA - mu νS j) - ∑ i ∈ Finset.univ.erase j, mu νS i := by
      simp [g]
    have h_erase : μmin ≤ ∑ i ∈ Finset.univ.erase j, mu νS i := by
      have hne : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp <| by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i₀, hi₀⟩ := hne
      calc
        μmin ≤ mu νS i₀ := Finset.inf'_le (mu νS) (Finset.mem_univ i₀)
        _ ≤ ∑ i ∈ Finset.univ.erase j, mu νS i :=
          Finset.single_le_sum (fun i _ ↦ (zero_le_one.trans (one_le_mu νS hS_supp i))) hi₀
    have h4 : 4 * ε ≤ min ε₀ μmin := by dsimp only [ε]; linarith
    have hε₀_eq : ε₀ = (∑ i : Fin n, mu νS i) - lam νA := rfl
    rw [hg_eq]
    by_cases hlm : lam νA ≤ mu νS j
    · rw [max_eq_left (sub_nonpos.mpr hlm), zero_sub]
      have : min ε₀ μmin ≤ μmin := min_le_right _ _
      linarith
    · rw [max_eq_right (sub_pos.mpr (lt_of_not_ge hlm)).le]
      have : min ε₀ μmin ≤ ε₀ := min_le_left _ _
      linarith
  have hg_cont : ∀ j : Fin n, ContinuousAt (g j) 0 := fun j ↦ by
    refine ContinuousAt.sub ?_ continuousAt_const
    by_cases hc : max 0 (lam νA - mu νS j) = 0
    · have hev : (fun x : ℝ ↦ (max 0 (lam νA - mu νS j)) ^ (1 + x)) =ᶠ[nhds 0] fun _ ↦ 0 := by
        filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
        rw [hc, Real.zero_rpow (by linarith)]
      exact (continuousAt_congr hev).mpr continuousAt_const
    · exact ((Real.continuous_const_rpow hc).comp (continuous_const.add continuous_id)).continuousAt
  have hδ : ∀ j : Fin n, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc 0 δ, g j x ≤ -2 * ε := by
    intro j
    have hlt : g j 0 < -2 * ε := by linarith [hg0 j]
    obtain ⟨U, hU_nhds, hU_lt⟩ := ((hg_cont j).eventually (gt_mem_nhds hlt)).exists_mem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨δ / 2, half_pos hδ_pos, fun x hx ↦ le_of_lt (hU_lt x (hball (Metric.mem_ball.mpr ?_)))⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  choose δ hδ_pos hδ_le using hδ
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty (f := δ)).mpr fun j _ ↦ hδ_pos j
  let γ : ℝ := min 1 δmin
  have hγ0 : 0 < γ := lt_min zero_lt_one hδmin_pos
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγ_le_δ : ∀ j : Fin n, γ ∈ Set.Icc 0 (δ j) := fun j ↦
    ⟨le_of_lt hγ0, (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ j))⟩
  have hgγ : ∀ j : Fin n, g j γ ≤ -2 * ε := fun j ↦ hδ_le j γ (hγ_le_δ j)
  let cTerm : Fin n → ℝ := fun i ↦
    (16 * (sigmaASq νA + sigmaSSq νS i) +
      8 * Real.sqrt (sigmaASq νA + sigmaSSq νS i) * max 0 (lam νA - mu νS i)) ^ ((1 + γ) / 2)
  let C_rrw : ℝ := Finset.univ.sup' Finset.univ_nonempty cTerm
  have hC_rrw_nn : 0 ≤ C_rrw := by
    have h0 : 0 ≤ cTerm 0 := Real.rpow_nonneg (by
      have := sigmaASq_nonneg νA; have := sigmaSSq_nonneg νS 0; positivity) _
    exact h0.trans (Finset.le_sup' cTerm (Finset.mem_univ 0))
  have ha_nn : 0 ≤ ((n : ℝ) - 1) * (smax : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
      (Nat.cast_nonneg smax)
  obtain ⟨u, hu_gt, hu_neg⟩ := exists_rpow_threshold hε hC_rrw_nn ha_nn hγ0 hγ1 hsmax
  let T1 : ℝ := (n : ℝ) * ((smax : ℝ) * u +
    (ε * u +
      (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))) * u ^ (1 + γ) +
      C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))) ^ (1 / γ))
  let T2 : ℝ := (n : ℝ) * ((n : ℝ) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
    2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
    ε * (1 + lam νA) + 1) ^ (1 / γ)
  let C_set : ℝ := 1 + max 0 (max T1 T2)
  refine ⟨γ, ε, u, C_rrw, C_set, hγ0, hγ1, hε, hu_gt, hC_rrw_nn, by positivity,
    fun i ↦ Finset.le_sup' cTerm (Finset.mem_univ i), hgγ, hu_neg, ?_, ?_⟩
  · exact lt_of_le_of_lt ((le_max_left T1 T2).trans (le_max_right 0 _)) (lt_one_add _)
  · exact lt_of_le_of_lt ((le_max_right T1 T2).trans (le_max_right 0 _)) (lt_one_add _)

/-! ### Reflected random walk moment bound (Eq. (86)) -/

private lemma measurePreserving_exc_coord' {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) :
    MeasurePreserving (fun w : ExcOmega n ↦ w m) (excLaw νA νS) (slotNoiseMeasure νA νS) :=
  ⟨measurable_pi_apply m, by
    rw [excLaw_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ slotNoiseMeasure νA νS) m⟩

private lemma measurePreserving_exc_arr {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) :
    MeasurePreserving (fun w : ExcOmega n ↦ (w m).1) (excLaw νA νS) νA := by
  have hmp1 : MeasurePreserving (fun p : ℕ × (Fin n → ℕ) ↦ p.1) (slotNoiseMeasure νA νS) νA := by
    rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_fst
  exact hmp1.comp (measurePreserving_exc_coord' νA νS m)

private lemma measurePreserving_exc_srv {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) (i : Fin n) :
    MeasurePreserving (fun w : ExcOmega n ↦ (w m).2 i) (excLaw νA νS) (νS i) := by
  have hmp2 : MeasurePreserving (fun p : ℕ × (Fin n → ℕ) ↦ p.2)
      (slotNoiseMeasure νA νS) (Measure.pi νS) := by
    rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_snd
  exact (measurePreserving_eval νS i).comp (hmp2.comp (measurePreserving_exc_coord' νA νS m))

private lemma ae_service_pos_exc {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ w ∂(excLaw νA νS), ∀ (m : ℕ) (i : Fin n), 1 ≤ (w m).2 i ∧ (w m).2 i ≤ smax := by
  refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ ?_
  exact (measurePreserving_exc_srv νA νS m i).quasiMeasurePreserving.ae (hS_supp i)

theorem measurable_piExcState {n : ℕ} (α : FullState n) (l₀ : Fin n) (m : ℕ) :
    Measurable (piExcState α l₀ m) := by
  induction m with
  | zero =>
    rw [show piExcState α l₀ 0 = fun _ ↦ α from funext (piExcState_zero α l₀)]
    exact measurable_const
  | succ m ih =>
    have hcomp : piExcState α l₀ (m + 1) =
        (fun p : FullState n × (ℕ × (Fin n → ℕ)) ↦ piStep p.1.1 l₀ p.2.1 p.2.2) ∘
          (fun w ↦ (piExcState α l₀ m w, w m)) :=
      funext (piExcState_succ α l₀ m)
    rw [hcomp]
    exact (measurable_of_countable _).comp (ih.prodMk (measurable_pi_apply m))

theorem measurable_piExcState_piExcDelta {n : ℕ} (α : FullState n) (l₀ : Fin n) :
    Measurable (fun w : ExcOmega n ↦ piExcState α l₀ (piExcDelta α l₀ w) w) := fun s _ ↦ by
  have heq : (fun w : ExcOmega n ↦ piExcState α l₀ (piExcDelta α l₀ w) w) ⁻¹' s =
      ⋃ m : ℕ, {w | piExcDelta α l₀ w = m} ∩ {w | piExcState α l₀ m w ∈ s} := by
    ext w; simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    (measurable_piExcDelta α l₀ (measurableSet_singleton m)).inter
      (measurable_piExcState α l₀ m (Set.to_countable s).measurableSet)

/-- Queue length at the Last-Idle server $l_0$ along a single excursion matches the canonical
reflected random walk with i.i.d. increments $a(k+1) - s_{l_0}(k+1)$. -/
theorem piExc_self_eq_reflectedWalk {n : ℕ} {α : FullState n} {l₀ : Fin n} (hl₀ : α.1 l₀ = 0)
    (m : ℕ) (w : ExcOmega n) :
    ((piExcState α l₀ m w).1 l₀ : ℝ) =
      ProbabilityTheory.reflectedWalk (fun k (u : ExcOmega n) ↦ ((u k).1 : ℝ) - ((u k).2 l₀ : ℝ))
        m w := by
  induction m with
  | zero => simp [hl₀, ProbabilityTheory.reflectedWalk_zero]
  | succ m ih =>
    rw [piExcState_succ, fst_piStep, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ProbabilityTheory.reflectedWalk_succ, ← ih]
    set q : ℕ := (piExcState α l₀ m w).1 l₀
    set a : ℕ := (w m).1
    set s : ℕ := (w m).2 l₀
    by_cases h : s ≤ q + a
    · have h' : (s : ℝ) ≤ (q : ℝ) + (a : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub h, max_eq_right (by linarith)]
      push_cast; ring
    · have hlt : q + a ≤ s := le_of_not_ge h
      have hlt' : (q : ℝ) + (a : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlt
      rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero, max_eq_left (by linarith)]

private lemma memLp_exc_arr {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA) (m : ℕ) :
    MemLp (fun w : ExcOmega n ↦ ((w m).1 : ℝ)) 2 (excLaw νA νS) := by
  have hm : Measurable (fun w : ExcOmega n ↦ ((w m).1 : ℝ)) :=
    (measurable_of_countable (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ))).comp (measurable_pi_apply m)
  rw [MeasureTheory.memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact (measurePreserving_exc_arr νA νS m).integrable_comp_of_integrable hA_int

private lemma memLp_exc_srv {n smax : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (m : ℕ) (i : Fin n) :
    MemLp (fun w : ExcOmega n ↦ ((w m).2 i : ℝ)) 2 (excLaw νA νS) := by
  have hm : Measurable (fun w : ExcOmega n ↦ ((w m).2 i : ℝ)) :=
    (measurable_of_countable (fun p : ℕ × (Fin n → ℕ) ↦ (p.2 i : ℝ))).comp (measurable_pi_apply m)
  refine MemLp.of_bound hm.aestronglyMeasurable (smax : ℝ) ?_
  filter_upwards [(measurePreserving_exc_srv νA νS m i).quasiMeasurePreserving.ae (hS_supp i)]
    with w hw
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr hw.2

private lemma indepFun_exc_arr_srv {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (l₀ : Fin n) :
    IndepFun (fun w : ExcOmega n ↦ ((w 0).1 : ℝ)) (fun w : ExcOmega n ↦ ((w 0).2 l₀ : ℝ))
      (excLaw νA νS) := by
  have hm_prod : Measurable (fun p : ℕ × (Fin n → ℕ) ↦ ((p.1 : ℝ), (p.2 l₀ : ℝ))) :=
    measurable_of_countable _
  have hm1 : Measurable (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ)) := measurable_of_countable _
  have hm2 : Measurable (fun p : ℕ × (Fin n → ℕ) ↦ (p.2 l₀ : ℝ)) := measurable_of_countable _
  have hslot : IndepFun (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ))
      (fun p : ℕ × (Fin n → ℕ) ↦ (p.2 l₀ : ℝ)) (slotNoiseMeasure νA νS) := by
    have hprod_ind :
        IndepFun (Prod.fst : ℕ × (Fin n → ℕ) → ℕ) Prod.snd (slotNoiseMeasure νA νS) := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable, slotNoiseMeasure_def]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    exact hprod_ind.comp
      (measurable_of_countable (fun a : ℕ ↦ (a : ℝ)))
      (measurable_of_countable (fun q : Fin n → ℕ ↦ (q l₀ : ℝ)))
  have hmp := measurePreserving_exc_coord' νA νS 0
  have hm1_w : Measurable (fun w : ExcOmega n ↦ ((w 0).1 : ℝ)) :=
    hm1.comp (measurable_pi_apply 0)
  have hm2_w : Measurable (fun w : ExcOmega n ↦ ((w 0).2 l₀ : ℝ)) :=
    hm2.comp (measurable_pi_apply 0)
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    hm1_w.aemeasurable hm2_w.aemeasurable]
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    hm1.aemeasurable hm2.aemeasurable] at hslot
  have heq1 : (excLaw νA νS).map (fun w ↦ (((w 0).1 : ℝ), ((w 0).2 l₀ : ℝ))) =
      (slotNoiseMeasure νA νS).map (fun p : ℕ × (Fin n → ℕ) ↦ ((p.1 : ℝ), (p.2 l₀ : ℝ))) := by
    rw [← hmp.map_eq, Measure.map_map hm_prod hmp.measurable]; rfl
  have heq2 : (excLaw νA νS).map (fun w : ExcOmega n ↦ ((w 0).1 : ℝ)) =
      (slotNoiseMeasure νA νS).map (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ)) := by
    rw [← hmp.map_eq, Measure.map_map hm1 hmp.measurable]; rfl
  have heq3 : (excLaw νA νS).map (fun w : ExcOmega n ↦ ((w 0).2 l₀ : ℝ)) =
      (slotNoiseMeasure νA νS).map (fun p : ℕ × (Fin n → ℕ) ↦ (p.2 l₀ : ℝ)) := by
    rw [← hmp.map_eq, Measure.map_map hm2 hmp.measurable]; rfl
  rw [heq1, heq2, heq3, hslot]

/-- Integrability of the Last-Idle queue length $(1+\gamma)$-moment over one excursion. -/
theorem piExc_self_rpow_integrable {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (α : FullState n) (l₀ : Fin n) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Integrable (fun w : ExcOmega n ↦
      ((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ) ^ (1 + γ)) (excLaw νA νS) := by
  let M : ℕ := max (minOtherQueue α.1 l₀) 1
  have hle_arr : ∀ (m : ℕ) (w : ExcOmega n),
      (piExcState α l₀ m w).1 l₀ ≤ α.1 l₀ + ∑ r ∈ Finset.range m, (w r).1 := by
    intro m w
    induction m with
    | zero => simp
    | succ m ih =>
      rw [piExcState_succ, fst_piStep, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_range_succ]
      omega
  have hbound : ∀ᵐ w ∂(excLaw νA νS),
      ‖((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ) ^ (1 + γ)‖ ≤
        1 + ((α.1 l₀ : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ)) ^ 2 := by
    filter_upwards [ae_service_pos_exc νA νS hS_supp] with w hw
    have hD_le : piExcDelta α l₀ w ≤ M :=
      (piExcDelta_bounds_of_pos hn α l₀ fun m i ↦ (hw m i).1).2
    have hq_le : ((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ) ≤
        (α.1 l₀ : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ) := by
      have h1 := hle_arr (piExcDelta α l₀ w) w
      have h2 : ∑ r ∈ Finset.range (piExcDelta α l₀ w), (w r).1 ≤
          ∑ r ∈ Finset.range M, (w r).1 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hD_le)
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 (α.1 l₀))
    set Z : ℝ := ((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ)
    set B : ℝ := (α.1 l₀ : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    by_cases hZ1 : Z ≤ 1
    · have h1 : Z ^ (1 + γ) ≤ 1 ^ (1 + γ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hZ1 (by linarith)
      rw [Real.one_rpow] at h1
      linarith [sq_nonneg B]
    · have hZ0 : 0 ≤ Z := Nat.cast_nonneg _
      have hB0 : 0 ≤ B := by positivity
      have h1leZ : 1 ≤ Z := le_of_not_ge hZ1
      have h1 : Z ^ (1 + γ) ≤ Z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1leZ (by linarith)
      rw [Real.rpow_two] at h1
      have h2 : Z ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) hq_le
      change Z ^ (1 + γ) ≤ 1 + B ^ 2
      linarith
  have hint_dom : Integrable (fun w : ExcOmega n ↦
      1 + ((α.1 l₀ : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ)) ^ 2) (excLaw νA νS) := by
    refine (integrable_const (1 : ℝ)).add ?_
    have hmem : MemLp (fun w : ExcOmega n ↦ (α.1 l₀ : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ))
        2 (excLaw νA νS) :=
      (memLp_const _).add
        (MeasureTheory.memLp_finsetSum _ fun r _ ↦ memLp_exc_arr νA νS hA_int r)
    exact (MeasureTheory.memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hmeas_q : Measurable (fun w : ExcOmega n ↦
      ((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ) ^ (1 + γ)) :=
    (measurable_of_countable (fun β : FullState n ↦ (β.1 l₀ : ℝ) ^ (1 + γ))).comp
      (measurable_piExcState_piExcDelta α l₀)
  exact hint_dom.mono' hmeas_q.aestronglyMeasurable hbound

/-- Reflected random walk bound Eq. (86) (with corrected variance coefficient from
`ProbabilityTheory.integral_reflectedWalk_random_rpow_le`): when $\alpha_{l_0} = 0$, the
$(1+\gamma)$-moment of $Q_{l_0}(\Delta)$ under `excLaw` satisfies
$\mathbb{E}[Q_{l_0}(\Delta)^{1+\gamma}] \le
([\lambda-\mu_{l_0}]^+)^{1+\gamma} \mathbb{E}[\Delta^{1+\gamma}] +
C_{\mathrm{rrw}} \mathbb{E}[\Delta^{\frac{3}{4}(1+\gamma)}]$. -/
theorem piExc_rrw_bound {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    {α : FullState n} {l₀ : Fin n} (hl₀ : α.1 l₀ = 0)
    {γ C_rrw : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC_rrw : (16 * (sigmaASq νA + sigmaSSq νS l₀) +
      8 * Real.sqrt (sigmaASq νA + sigmaSSq νS l₀) * max 0 (lam νA - mu νS l₀)) ^
        ((1 + γ) / 2) ≤ C_rrw) :
    ∫ w, ((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ) ^ (1 + γ) ∂(excLaw νA νS) ≤
      (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) *
        ∫ w, (piExcDelta α l₀ w : ℝ) ^ (1 + γ) ∂(excLaw νA νS) +
      C_rrw * ∫ w, (piExcDelta α l₀ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂(excLaw νA νS) := by
  let P := excLaw νA νS
  let X : ℕ → ExcOmega n → ℝ := fun k w ↦ ((w k).1 : ℝ) - ((w k).2 l₀ : ℝ)
  let Δ' : ExcOmega n → ℕ := fun w ↦ max (piExcDelta α l₀ w) 1
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    (measurable_of_countable (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ) - (p.2 l₀ : ℝ))).comp
      (measurable_pi_apply k)
  have hX_indep : iIndepFun X P := by
    have hi : iIndepFun (fun k (w : ExcOmega n) ↦ w k) P := by
      dsimp only [P]; rw [excLaw_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ slotNoiseMeasure νA νS)
        (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
    exact hi.comp (fun _ p ↦ (p.1 : ℝ) - (p.2 l₀ : ℝ))
      fun _ ↦ measurable_of_countable _
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ by
    refine ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    have hmpk := measurePreserving_exc_coord' νA νS k
    have hmp0 := measurePreserving_exc_coord' νA νS 0
    have heqk : P.map (X k) = (slotNoiseMeasure νA νS).map
        (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ) - (p.2 l₀ : ℝ)) := by
      rw [← hmpk.map_eq, Measure.map_map (measurable_of_countable _) hmpk.measurable]; rfl
    have heq0 : P.map (X 0) = (slotNoiseMeasure νA νS).map
        (fun p : ℕ × (Fin n → ℕ) ↦ (p.1 : ℝ) - (p.2 l₀ : ℝ)) := by
      rw [← hmp0.map_eq, Measure.map_map (measurable_of_countable _) hmp0.measurable]; rfl
    rw [heqk, heq0]
  have hX_memLp : MemLp (X 0) 2 P :=
    (memLp_exc_arr νA νS hA_int 0).sub (memLp_exc_srv νA νS hS_supp 0 l₀)
  have hΔ'_meas : Measurable Δ' := (measurable_piExcDelta α l₀).max measurable_const
  have hΔ'_pos : ∀ w, 1 ≤ Δ' w := fun w ↦ le_max_right _ _
  have hΔ'_indep : IndepFun Δ' (fun w k ↦ X k w) P := by
    have heq : (fun w k ↦ X k w) = (fun (u : ℕ → ℝ) k ↦ u k) ∘
        (fun w m ↦ ((w m).1 : ℝ) - ((w m).2 l₀ : ℝ)) := rfl
    have h1 : Δ' = (fun d : ℕ ↦ max d 1) ∘ piExcDelta α l₀ := rfl
    rw [h1, heq]
    exact (indepFun_piExcDelta_netIncrement νA νS α l₀).comp
      (measurable_of_countable _) measurable_id
  let M : ℕ := max (minOtherQueue α.1 l₀) 1
  have hae_pos := ae_service_pos_exc νA νS hS_supp
  have hae_Δ : ∀ᵐ w ∂P, Δ' w = piExcDelta α l₀ w := by
    filter_upwards [hae_pos] with w hw
    exact max_eq_left (piExcDelta_bounds_of_pos hn α l₀ fun m i ↦ (hw m i).1).1
  have hΔ'_int : Integrable (fun w ↦ (Δ' w : ℝ) ^ (1 + γ)) P := by
    refine (integrable_const ((M : ℝ) ^ (1 + γ))).mono'
      (((measurable_from_top.comp hΔ'_meas).pow_const _).aestronglyMeasurable) ?_
    filter_upwards [hae_pos] with w hw
    have hb := piExcDelta_bounds_of_pos hn α l₀ fun m i ↦ (hw m i).1
    have hle : Δ' w ≤ M := max_le hb.2 (le_max_right _ _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by linarith)
  have hrrw := ProbabilityTheory.integral_reflectedWalk_random_rpow_le
    hX_meas hX_indep hX_ident hX_memLp hΔ'_meas hΔ'_pos hΔ'_indep hγ0 hγ1 hΔ'_int
  have ha_eq : ∫ w : ExcOmega n, ((w 0).1 : ℝ) ∂P = lam νA := by
    have ha_mp := measurePreserving_exc_arr νA νS 0
    rw [lam_def]
    calc
      ∫ w : ExcOmega n, ((w 0).1 : ℝ) ∂P
          = ∫ a : ℕ, (a : ℝ) ∂(P.map fun w : ExcOmega n ↦ (w 0).1) :=
        (integral_map ha_mp.measurable.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable).symm
      _ = ∫ a : ℕ, (a : ℝ) ∂νA := by rw [show P = excLaw νA νS from rfl, ha_mp.map_eq]
  have hs_eq : ∫ w : ExcOmega n, ((w 0).2 l₀ : ℝ) ∂P = mu νS l₀ := by
    have hs_mp := measurePreserving_exc_srv νA νS 0 l₀
    rw [mu_def]
    calc
      ∫ w : ExcOmega n, ((w 0).2 l₀ : ℝ) ∂P
          = ∫ s : ℕ, (s : ℝ) ∂(P.map fun w : ExcOmega n ↦ (w 0).2 l₀) :=
        (integral_map hs_mp.measurable.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable).symm
      _ = ∫ s : ℕ, (s : ℝ) ∂(νS l₀) := by rw [show P = excLaw νA νS from rfl, hs_mp.map_eq]
  have hmean : ∫ w, X 0 w ∂P = lam νA - mu νS l₀ := by
    have ha_int := (memLp_exc_arr νA νS hA_int 0).integrable one_le_two
    have hs_int := (memLp_exc_srv νA νS hS_supp 0 l₀).integrable one_le_two
    change ∫ w, ((w 0).1 : ℝ) - ((w 0).2 l₀ : ℝ) ∂P = _
    rw [integral_sub ha_int hs_int, ha_eq, hs_eq]
  have hvar : ∫ w, (X 0 w - ∫ z, X 0 z ∂P) ^ 2 ∂P = sigmaASq νA + sigmaSSq νS l₀ := by
    rw [← ProbabilityTheory.variance_eq_integral (hX_meas 0).aemeasurable]
    let a₀ : ExcOmega n → ℝ := fun w ↦ ((w 0).1 : ℝ)
    let s₀ : ExcOmega n → ℝ := fun w ↦ ((w 0).2 l₀ : ℝ)
    have ha_mp := measurePreserving_exc_arr νA νS 0
    have hs_mp := measurePreserving_exc_srv νA νS 0 l₀
    have ha_lp : MemLp a₀ 2 P := memLp_exc_arr νA νS hA_int 0
    have hs_lp : MemLp s₀ 2 P := memLp_exc_srv νA νS hS_supp 0 l₀
    have hind := indepFun_exc_arr_srv νA νS l₀
    have hcov : cov[a₀, s₀; P] = 0 := hind.covariance_eq_zero ha_lp hs_lp
    have hsub_v : Var[a₀ - s₀; P] = Var[a₀; P] - 2 * cov[a₀, s₀; P] + Var[s₀; P] :=
      ProbabilityTheory.variance_sub ha_lp hs_lp
    change Var[a₀ - s₀; P] = _
    rw [hsub_v, hcov, mul_zero, sub_zero,
      ProbabilityTheory.variance_eq_integral ha_lp.aestronglyMeasurable.aemeasurable,
      ProbabilityTheory.variance_eq_integral hs_lp.aestronglyMeasurable.aemeasurable]
    have ha_v : ∫ w, (a₀ w - ∫ z, a₀ z ∂P) ^ 2 ∂P = sigmaASq νA := by
      rw [show (∫ z, a₀ z ∂P) = lam νA from ha_eq, sigmaASq_def]
      calc
        ∫ w : ExcOmega n, (a₀ w - lam νA) ^ 2 ∂P
            = ∫ a : ℕ, ((a : ℝ) - lam νA) ^ 2 ∂(P.map fun w : ExcOmega n ↦ (w 0).1) :=
          (integral_map ha_mp.measurable.aemeasurable
            (measurable_of_countable
              (fun a : ℕ ↦ ((a : ℝ) - lam νA) ^ 2)).aestronglyMeasurable).symm
        _ = ∫ a : ℕ, ((a : ℝ) - lam νA) ^ 2 ∂νA := by
          rw [show P = excLaw νA νS from rfl, ha_mp.map_eq]
    have hs_v : ∫ w, (s₀ w - ∫ z, s₀ z ∂P) ^ 2 ∂P = sigmaSSq νS l₀ := by
      rw [show (∫ z, s₀ z ∂P) = mu νS l₀ from hs_eq, sigmaSSq_def]
      calc
        ∫ w : ExcOmega n, (s₀ w - mu νS l₀) ^ 2 ∂P
            = ∫ s : ℕ, ((s : ℝ) - mu νS l₀) ^ 2 ∂(P.map fun w : ExcOmega n ↦ (w 0).2 l₀) :=
          (integral_map hs_mp.measurable.aemeasurable
            (measurable_of_countable
              (fun s : ℕ ↦ ((s : ℝ) - mu νS l₀) ^ 2)).aestronglyMeasurable).symm
        _ = ∫ s : ℕ, ((s : ℝ) - mu νS l₀) ^ 2 ∂(νS l₀) := by
          rw [show P = excLaw νA νS from rfl, hs_mp.map_eq]
    rw [ha_v, hs_v]
  have hvar' : ∫ w, (X 0 w - (lam νA - mu νS l₀)) ^ 2 ∂P = sigmaASq νA + sigmaSSq νS l₀ := by
    rw [← hmean, hvar]
  have hL_eq : ∫ w, ((piExcState α l₀ (piExcDelta α l₀ w) w).1 l₀ : ℝ) ^ (1 + γ) ∂P =
      ∫ w, (ProbabilityTheory.reflectedWalk X (Δ' w) w) ^ (1 + γ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae_Δ] with w hw
    rw [hw, piExc_self_eq_reflectedWalk hl₀]
  have hD1_eq : ∫ w, (Δ' w : ℝ) ^ (1 + γ) ∂P =
      ∫ w, (piExcDelta α l₀ w : ℝ) ^ (1 + γ) ∂P :=
    integral_congr_ae (hae_Δ.mono fun w hw ↦ by simp [hw])
  have hD2_eq : ∫ w, (Δ' w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P =
      ∫ w, (piExcDelta α l₀ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P :=
    integral_congr_ae (hae_Δ.mono fun w hw ↦ by simp [hw])
  have hI_nonneg : 0 ≤ ∫ w, (piExcDelta α l₀ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P :=
    integral_nonneg fun w ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  dsimp only [P] at hrrw hL_eq hD1_eq hD2_eq hI_nonneg ⊢
  rw [hL_eq]
  refine hrrw.trans ?_
  rw [hmean, hvar', hD1_eq, hD2_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC_rrw hI_nonneg)

/-! ### Single-excursion second moment bound -/

/-- Quadratic moment bound over one excursion under `excLaw νA νS`:
$\mathbb{E}[(Q_M(\Delta) \vee 1)^2] \le 2(1 + \mathbb{E}[a^2])(Q_M(\alpha) \vee 1)^2$. -/
theorem piExc_second_moment_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (α : FullState n) (l₀ : Fin n) :
    Integrable (fun w : ExcOmega n ↦
        (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ^ 2) (excLaw νA νS) ∧
      ∫ w : ExcOmega n,
          (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ^ 2 ∂(excLaw νA νS) ≤
        2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  let P := excLaw νA νS
  let M : ℕ := max (maxQueue α.1) 1
  have hM_pos : 1 ≤ M := le_max_right _ _
  have hq_step : ∀ (k : ℕ) (w : ExcOmega n) (j : Fin n),
      (piExcState α l₀ k w).1 j ≤ M + ∑ r ∈ Finset.range k, (w r).1 := by
    intro k w j
    induction k with
    | zero =>
      rw [piExcState_zero]
      exact ((le_maxQueue α.1 j).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
    | succ k ihk =>
      rw [piExcState_succ, fst_piStep, Finset.sum_range_succ]
      have hk : (piExcState α l₀ k w).1 j + (if l₀ = j then (w k).1 else 0) - (w k).2 j ≤
          (piExcState α l₀ k w).1 j + (w k).1 := by split_ifs <;> omega
      omega
  have hq_le : ∀ (m : ℕ) (w : ExcOmega n) (i : Fin n), m ≤ M →
      (piExcState α l₀ m w).1 i ≤ M + ∑ r ∈ Finset.range M, (w r).1 := fun m w i hm ↦
    (hq_step m w i).trans
      (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hm)) M)
  let B : ExcOmega n → ℝ := fun w ↦
    2 * (M : ℝ) ^ 2 + 2 * (M : ℝ) * ∑ r ∈ Finset.range M, ((w r).1 : ℝ) ^ 2
  have hB_int : Integrable B P := by
    refine (integrable_const _).add ((MeasureTheory.integrable_finsetSum (Finset.range M)
      fun r _ ↦
        (measurePreserving_exc_arr νA νS r).integrable_comp_of_integrable hA_int).const_mul _)
  have hae_le_B : ∀ᵐ w ∂P,
      (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ^ 2 ≤ B w := by
    filter_upwards [ae_service_pos_exc νA νS hS_supp] with w hw
    have hD_le : piExcDelta α l₀ w ≤ M :=
      (piExcDelta_bounds_of_pos hn α l₀ fun m j ↦ (hw m j).1).2.trans
        (max_le_max (minOtherQueue_le_maxQueue hn α.1 l₀) le_rfl)
    have hmax_le : max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 ≤
        M + ∑ r ∈ Finset.range M, (w r).1 := by
      refine max_le (maxQueue_le fun i ↦ hq_le (piExcDelta α l₀ w) w i hD_le) ?_
      exact hM_pos.trans (Nat.le_add_right _ _)
    have hmax_cast : (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ≤
        (M : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hmax_le
      push_cast at this
      exact this
    have hsq1 : (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ^ 2 ≤
        ((M : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ)) ^ 2 := by
      refine sq_le_sq' ?_ hmax_cast
      have h1 : (0 : ℝ) ≤ (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) := by
        positivity
      have h2 : (0 : ℝ) ≤ (M : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ) := by positivity
      linarith
    have hsq2 : ((M : ℝ) + ∑ r ∈ Finset.range M, ((w r).1 : ℝ)) ^ 2 ≤
        2 * (M : ℝ) ^ 2 + 2 * (M : ℝ) * ∑ r ∈ Finset.range M, ((w r).1 : ℝ) ^ 2 := by
      have hadd := add_sq_le (a := (M : ℝ)) (b := ∑ r ∈ Finset.range M, ((w r).1 : ℝ))
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range M) (f := fun r ↦ ((w r).1 : ℝ))
      rw [Finset.card_range] at hcs
      linarith
    exact hsq1.trans hsq2
  have hmeas : Measurable (fun w : ExcOmega n ↦
      (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ^ 2) :=
    (measurable_of_countable (fun β : FullState n ↦
      (max (maxQueue β.1) 1 : ℝ) ^ 2)).comp (measurable_piExcState_piExcDelta α l₀)
  have hint_lhs : Integrable (fun w : ExcOmega n ↦
      (max (maxQueue (piExcState α l₀ (piExcDelta α l₀ w) w).1) 1 : ℝ) ^ 2) P :=
    hB_int.mono' hmeas.aestronglyMeasurable <| by
      filter_upwards [hae_le_B] with w hw
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hw
  have hB_eq : ∫ w, B w ∂P = 2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (M : ℝ) ^ 2 := by
    have hterm_int : ∀ r : ℕ, Integrable (fun w : ExcOmega n ↦ ((w r).1 : ℝ) ^ 2) P := fun r ↦
      (measurePreserving_exc_arr νA νS r).integrable_comp_of_integrable hA_int
    have hsum_int : Integrable (fun w : ExcOmega n ↦ ∑ r ∈ Finset.range M, ((w r).1 : ℝ) ^ 2) P :=
      MeasureTheory.integrable_finsetSum (Finset.range M) fun r _ ↦ hterm_int r
    have hterm_eq : ∀ r : ℕ, ∫ w : ExcOmega n, ((w r).1 : ℝ) ^ 2 ∂P = ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA :=
      fun r ↦ by
        have hmp := measurePreserving_exc_arr νA νS r
        calc
          ∫ w : ExcOmega n, ((w r).1 : ℝ) ^ 2 ∂P
              = ∫ a : ℕ, (a : ℝ) ^ 2 ∂(P.map fun w : ExcOmega n ↦ (w r).1) :=
            (integral_map hmp.measurable.aemeasurable
              (measurable_of_countable (fun a : ℕ ↦ (a : ℝ) ^ 2)).aestronglyMeasurable).symm
          _ = ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA := by rw [show P = excLaw νA νS from rfl, hmp.map_eq]
    have hP1 : P.real Set.univ = 1 := by simp [P, Measure.real_def]
    simp only [B]
    rw [integral_add (integrable_const _) (hsum_int.const_mul _),
      integral_const, smul_eq_mul, hP1, one_mul,
      integral_const_mul, MeasureTheory.integral_finsetSum (Finset.range M) fun r _ ↦ hterm_int r]
    simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hM_cast : (M : ℝ) = max (maxQueue α.1 : ℝ) 1 := by simp [M]
  refine ⟨hint_lhs, (integral_mono_ae hint_lhs hB_int hae_le_B).trans_eq ?_⟩
  rw [hB_eq, hM_cast]

end Papers.arxiv_2103_12140
