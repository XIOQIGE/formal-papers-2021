module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Hosseini, Vijay V. Vazirani,
   "Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
   Arrow-Debreu", arXiv:2105.10704, https://arxiv.org/abs/2105.10704. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_10704.CuttingPlane
public import Papers.arxiv_2105_10704.LinearModels
public import Papers.arxiv_2105_10704.NashBargaining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Convergence of the Central Cutting-Plane Algorithm (`thm.ccp`)

Unconditional proof (under standard Lean axioms) of Theorem 5 (`thm.ccp`,
`main.tex:763-769`) of Hosseini and Vazirani,
*Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
Arrow-Debreu* (`arXiv:2105.10704`).

## Main results

* `Papers.arxiv_2105_10704.thm_ccp_linear_convergence`: geometric decay $O(\rho^t)$ of the
  inscribed-ball radius $\sigma^{(t)}$, the incumbent objective gap
  $f(v^*) - \underline{f}_t$, and $O((\sqrt{\rho})^t)$ convergence of the incumbent utility
  vector to `nashSolution M.toNashGame` on any uniformly strictly feasible compact convex
  subdomain containing an optimal allocation.
* `Papers.arxiv_2105_10704.thm_ccp_safeguarded`: unconditional linear convergence on every
  feasible *1LAD* market via the explicit superlevel-safe domain
  `M.safeguardedDomain (M.superlevelMargin x₀)`.
* `Papers.arxiv_2105_10704.thm_ccp_unmodified_of_uniform`: linear convergence of unmodified
  Algorithm 1 over $D = \mathcal{X}$ whenever every fractional perfect matching is strictly
  feasible.
* `Papers.arxiv_2105_10704.ccp_nondegenerate_witness`: concrete 2-agent *1LAD* witness
  satisfying all hypotheses of `thm_ccp_unmodified_of_uniform`.
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators

section PigeonholeLemmas

variable {A : Type*} [Fintype A]

private theorem sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

/-- Grid pigeonhole lemma in `A → ℝ`: any finite set `S` of points inside the Euclidean ball
`l2Dist (v k) v* ≤ R` whose pairwise distances exceed `ε` has cardinality at most
`(⌊2 * R * √|A| / ε⌋ + 1) ^ |A|`. -/
private theorem card_separated_ball_le {ι : Type*} {S : Finset ι} {v : ι → A → ℝ} {vstar : A → ℝ}
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hball : ∀ k ∈ S, l2Dist (v k) vstar ≤ R)
    (hsep : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → ε < l2Dist (v k₁) (v k₂)) :
    S.card ≤ (Nat.floor (2 * R * Real.sqrt (Fintype.card A) / ε) + 1) ^ Fintype.card A := by
  classical
  by_cases hA : Nonempty A
  · have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card A) := Real.sqrt_pos.mpr hcard_pos
    let h : ℝ := ε / Real.sqrt (Fintype.card A)
    have hh_pos : 0 < h := div_pos hε hsqrt_pos
    let M : ℕ := Nat.floor (2 * R * Real.sqrt (Fintype.card A) / ε) + 1
    have h2Rh : 2 * R / h = 2 * R * Real.sqrt (Fintype.card A) / ε := by
      dsimp only [h]; field_simp
    let bucket : ι → (A → Fin M) := fun k i ↦
      let q : ℕ := Nat.floor ((v k i - vstar i + R) / h)
      ⟨min q (M - 1), by omega⟩
    have hcoord_le : ∀ k ∈ S, ∀ i : A, |v k i - vstar i| ≤ R := by
      intro k hk i
      have hsq_le : (v k i - vstar i) ^ 2 ≤ l2DistSq (v k) vstar := by
        rw [l2DistSq_apply]
        exact Finset.single_le_sum (f := fun j : A ↦ (v k j - vstar j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      calc
        |v k i - vstar i| = Real.sqrt ((v k i - vstar i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (l2DistSq (v k) vstar) := Real.sqrt_le_sqrt hsq_le
        _ ≤ R := by rw [← l2Dist_apply]; exact hball k hk
    have hq_lt : ∀ k ∈ S, ∀ i : A, Nat.floor ((v k i - vstar i + R) / h) < M := by
      intro k hk i
      have hc := (abs_le.mp (hcoord_le k hk i)).2
      have hle : (v k i - vstar i + R) / h ≤ 2 * R * Real.sqrt (Fintype.card A) / ε := by
        rw [← h2Rh]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos)
      have hfl := Nat.floor_mono hle
      dsimp only [M]
      omega
    have hinj : Set.InjOn bucket (S : Set ι) := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have hdiff_lt : ∀ i : A, |v k₁ i - v k₂ i| < h := by
        intro i
        have hi := congr_fun heq i
        have hq1 := hq_lt k₁ hk₁ i
        have hq2 := hq_lt k₂ hk₂ i
        have hfl_eq : Nat.floor ((v k₁ i - vstar i + R) / h) =
            Nat.floor ((v k₂ i - vstar i + R) / h) := by
          have := congrArg Fin.val hi
          dsimp only [bucket] at this
          omega
        have hnn1 : 0 ≤ (v k₁ i - vstar i + R) / h :=
          div_nonneg (by linarith [(abs_le.mp (hcoord_le k₁ hk₁ i)).1]) (le_of_lt hh_pos)
        have hnn2 : 0 ≤ (v k₂ i - vstar i + R) / h :=
          div_nonneg (by linarith [(abs_le.mp (hcoord_le k₂ hk₂ i)).1]) (le_of_lt hh_pos)
        have ha1 := Nat.floor_le hnn1
        have hb1 := Nat.lt_floor_add_one ((v k₁ i - vstar i + R) / h)
        have ha2 := Nat.floor_le hnn2
        have hb2 := Nat.lt_floor_add_one ((v k₂ i - vstar i + R) / h)
        rw [hfl_eq] at ha1 hb1
        have hq_abs : |(v k₁ i - vstar i + R) / h - (v k₂ i - vstar i + R) / h| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        have hrew : (v k₁ i - vstar i + R) / h - (v k₂ i - vstar i + R) / h =
            (v k₁ i - v k₂ i) / h := by ring
        rw [hrew, abs_div, abs_of_pos hh_pos, div_lt_one hh_pos] at hq_abs
        exact hq_abs
      have hsq_lt : l2DistSq (v k₁) (v k₂) < ε ^ 2 := by
        calc
          l2DistSq (v k₁) (v k₂) < ∑ _i : A, h ^ 2 := by
            rw [l2DistSq_apply]
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
            have hlt := hdiff_lt i
            have habs : (v k₁ i - v k₂ i) ^ 2 = |v k₁ i - v k₂ i| ^ 2 := (sq_abs _).symm
            rw [habs]
            exact sq_lt_sq' (by linarith [abs_nonneg (v k₁ i - v k₂ i)]) hlt
          _ = (Fintype.card A : ℝ) * h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ε ^ 2 := by
            dsimp only [h]
            rw [div_pow, Real.sq_sqrt (le_of_lt hcard_pos)]
            field_simp
      have hdist_lt : l2Dist (v k₁) (v k₂) < ε := by
        calc
          l2Dist (v k₁) (v k₂) = Real.sqrt (l2DistSq (v k₁) (v k₂)) := l2Dist_apply _ _
          _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (l2DistSq_nonneg _ _) hsq_lt
          _ = ε := Real.sqrt_sq (le_of_lt hε)
      linarith [hsep k₁ hk₁ k₂ hk₂ hne]
    calc
      S.card ≤ (Finset.univ : Finset (A → Fin M)).card :=
        Finset.card_le_card_of_injOn bucket (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = M ^ Fintype.card A := by simp [Fintype.card_pi]
  · have hemp : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hA)
    rw [hemp, pow_zero]
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    by_contra hne
    have h0 : l2Dist (v k₁) (v k₂) = 0 := by
      have : IsEmpty A := not_nonempty_iff.mp hA
      simp [l2Dist_apply, l2DistSq_apply]
    linarith [hsep k₁ hk₁ k₂ hk₂ hne]

/-- Grid + monotone-value pigeonhole lemma for the small-radius regime: if every $t \in S$ lies
in `l2Dist (v t) v* ≤ R` with $0 \le d_t \le D_0 \sigma_0$, and whenever $t < s$ in $S$ satisfy
`l2Dist (v t) (v s) < ε` we have $d_s \le d_t - \sigma_0 / 2$, then
$|S| \le (\lfloor 2 R \sqrt{|A|} / \varepsilon \rfloor + 1)^{|A|}
\cdot (\lfloor 2 D_0 \rfloor + 1)$. -/
private theorem card_small_regime_le {S : Finset ℕ} {v : ℕ → A → ℝ} {d : ℕ → ℝ} {vstar : A → ℝ}
    {R ε σ₀ D₀ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hσ₀ : 0 < σ₀)
    (hball : ∀ t ∈ S, l2Dist (v t) vstar ≤ R)
    (hd_nn : ∀ t ∈ S, 0 ≤ d t) (hd_le : ∀ t ∈ S, d t ≤ D₀ * σ₀)
    (hdrop : ∀ t ∈ S, ∀ s ∈ S, t < s → l2Dist (v t) (v s) < ε → d s ≤ d t - σ₀ / 2) :
    S.card ≤
      (Nat.floor (2 * R * Real.sqrt (Fintype.card A) / ε) + 1) ^ Fintype.card A *
        (Nat.floor (2 * D₀) + 1) := by
  classical
  let L : ℕ := Nat.floor (2 * D₀) + 1
  by_cases hA : Nonempty A
  · have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card A) := Real.sqrt_pos.mpr hcard_pos
    let h : ℝ := ε / Real.sqrt (Fintype.card A)
    have hh_pos : 0 < h := div_pos hε hsqrt_pos
    let M : ℕ := Nat.floor (2 * R * Real.sqrt (Fintype.card A) / ε) + 1
    have h2Rh : 2 * R / h = 2 * R * Real.sqrt (Fintype.card A) / ε := by
      dsimp only [h]; field_simp
    let bucket : ℕ → (A → Fin M) × Fin L := fun t ↦
      (fun i ↦ ⟨min (Nat.floor ((v t i - vstar i + R) / h)) (M - 1), by omega⟩,
       ⟨min (Nat.floor (2 * d t / σ₀)) (L - 1), by omega⟩)
    have hcoord_le : ∀ t ∈ S, ∀ i : A, |v t i - vstar i| ≤ R := by
      intro t ht i
      have hsq_le : (v t i - vstar i) ^ 2 ≤ l2DistSq (v t) vstar := by
        rw [l2DistSq_apply]
        exact Finset.single_le_sum (f := fun j : A ↦ (v t j - vstar j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      calc
        |v t i - vstar i| = Real.sqrt ((v t i - vstar i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (l2DistSq (v t) vstar) := Real.sqrt_le_sqrt hsq_le
        _ ≤ R := by rw [← l2Dist_apply]; exact hball t ht
    have hq_lt : ∀ t ∈ S, ∀ i : A, Nat.floor ((v t i - vstar i + R) / h) < M := by
      intro t ht i
      have hc := (abs_le.mp (hcoord_le t ht i)).2
      have hle : (v t i - vstar i + R) / h ≤ 2 * R * Real.sqrt (Fintype.card A) / ε := by
        rw [← h2Rh]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos)
      have hfl := Nat.floor_mono hle
      dsimp only [M]; omega
    have hd_lt : ∀ t ∈ S, Nat.floor (2 * d t / σ₀) < L := by
      intro t ht
      have hle : 2 * d t / σ₀ ≤ 2 * D₀ := by
        rw [div_le_iff₀ hσ₀]
        linarith [hd_le t ht]
      have hfl := Nat.floor_mono hle
      dsimp only [L]; omega
    have hinj : Set.InjOn bucket (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have hlt_case : ∀ {a b : ℕ}, a ∈ S → b ∈ S → bucket a = bucket b → a < b → False := by
        intro a b ha hb hab hlt
        have h1 := congrArg Prod.fst hab
        have h2 := congrArg Prod.snd hab
        have hdiff_lt : ∀ i : A, |v a i - v b i| < h := by
          intro i
          have hi := congrArg Fin.val (congr_fun h1 i)
          have hq1 := hq_lt a ha i
          have hq2 := hq_lt b hb i
          dsimp only [bucket] at hi
          have hfl_eq : Nat.floor ((v a i - vstar i + R) / h) =
              Nat.floor ((v b i - vstar i + R) / h) := by omega
          have hnn1 : 0 ≤ (v a i - vstar i + R) / h :=
            div_nonneg (by linarith [(abs_le.mp (hcoord_le a ha i)).1]) (le_of_lt hh_pos)
          have hnn2 : 0 ≤ (v b i - vstar i + R) / h :=
            div_nonneg (by linarith [(abs_le.mp (hcoord_le b hb i)).1]) (le_of_lt hh_pos)
          have ha1 := Nat.floor_le hnn1
          have hb1 := Nat.lt_floor_add_one ((v a i - vstar i + R) / h)
          have ha2 := Nat.floor_le hnn2
          have hb2 := Nat.lt_floor_add_one ((v b i - vstar i + R) / h)
          rw [hfl_eq] at ha1 hb1
          have hq_abs : |(v a i - vstar i + R) / h - (v b i - vstar i + R) / h| < 1 := by
            rw [abs_lt]; constructor <;> linarith
          have hrew : (v a i - vstar i + R) / h - (v b i - vstar i + R) / h =
              (v a i - v b i) / h := by ring
          rw [hrew, abs_div, abs_of_pos hh_pos, div_lt_one hh_pos] at hq_abs
          exact hq_abs
        have hdist_lt : l2Dist (v a) (v b) < ε := by
          have hsq_lt : l2DistSq (v a) (v b) < ε ^ 2 := by
            calc
              l2DistSq (v a) (v b) < ∑ _i : A, h ^ 2 := by
                rw [l2DistSq_apply]
                refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
                have habs : (v a i - v b i) ^ 2 = |v a i - v b i| ^ 2 := (sq_abs _).symm
                rw [habs]
                exact sq_lt_sq' (by linarith [abs_nonneg (v a i - v b i)]) (hdiff_lt i)
              _ = (Fintype.card A : ℝ) * h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
              _ = ε ^ 2 := by
                dsimp only [h]; rw [div_pow, Real.sq_sqrt (le_of_lt hcard_pos)]; field_simp
          calc
            l2Dist (v a) (v b) = Real.sqrt (l2DistSq (v a) (v b)) := l2Dist_apply _ _
            _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (l2DistSq_nonneg _ _) hsq_lt
            _ = ε := Real.sqrt_sq (le_of_lt hε)
        have hdrop_t := hdrop a ha b hb hlt hdist_lt
        have hd1 := hd_lt a ha
        have hd2 := hd_lt b hb
        have h2val := congrArg Fin.val h2
        dsimp only [bucket] at h2val
        have hd_fl_eq : Nat.floor (2 * d a / σ₀) = Nat.floor (2 * d b / σ₀) := by omega
        have hle_step : 2 * d b / σ₀ + 1 ≤ 2 * d a / σ₀ := by
          have : 2 * d a / σ₀ - 2 * d b / σ₀ = 2 * (d a - d b) / σ₀ := by ring
          have h1 : 1 ≤ 2 * (d a - d b) / σ₀ := by rw [le_div_iff₀ hσ₀]; linarith
          linarith
        have hnn2 : 0 ≤ 2 * d b / σ₀ := div_nonneg (by linarith [hd_nn b hb]) (le_of_lt hσ₀)
        have h2 : (Nat.floor (2 * d b / σ₀) + 1 : ℕ) ≤ Nat.floor (2 * d a / σ₀) := by
          refine Nat.le_floor ?_
          push_cast
          linarith [Nat.floor_le hnn2]
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case ht₁ ht₂ heq hlt
      · exact hlt_case ht₂ ht₁ heq.symm hgt
    calc
      S.card ≤ (Finset.univ : Finset ((A → Fin M) × Fin L)).card :=
        Finset.card_le_card_of_injOn bucket (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = M ^ Fintype.card A * L := by simp [Fintype.card_prod, Fintype.card_pi]
  · have hemp : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hA)
    rw [hemp, pow_zero, one_mul]
    let bucket : ℕ → Fin L := fun t ↦ ⟨min (Nat.floor (2 * d t / σ₀)) (L - 1), by omega⟩
    have hd_lt : ∀ t ∈ S, Nat.floor (2 * d t / σ₀) < L := by
      intro t ht
      have hle : 2 * d t / σ₀ ≤ 2 * D₀ := by rw [div_le_iff₀ hσ₀]; linarith [hd_le t ht]
      have hfl := Nat.floor_mono hle
      dsimp only [L]; omega
    have hinj : Set.InjOn bucket (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have hlt_case : ∀ {a b : ℕ}, a ∈ S → b ∈ S → bucket a = bucket b → a < b → False := by
        intro a b ha hb hab hlt
        have h0 : l2Dist (v a) (v b) < ε := by
          have : IsEmpty A := not_nonempty_iff.mp hA
          simpa [l2Dist_apply, l2DistSq_apply] using hε
        have hdrop_t := hdrop a ha b hb hlt h0
        have hd1 := hd_lt a ha
        have hd2 := hd_lt b hb
        have hval := congrArg Fin.val hab
        dsimp only [bucket] at hval
        have hd_fl_eq : Nat.floor (2 * d a / σ₀) = Nat.floor (2 * d b / σ₀) := by omega
        have hnn2 : 0 ≤ 2 * d b / σ₀ := div_nonneg (by linarith [hd_nn b hb]) (le_of_lt hσ₀)
        have hle_step : 2 * d b / σ₀ + 1 ≤ 2 * d a / σ₀ := by
          have h1 : 1 ≤ 2 * (d a - d b) / σ₀ := by rw [le_div_iff₀ hσ₀]; linarith
          have : 2 * d a / σ₀ - 2 * d b / σ₀ = 2 * (d a - d b) / σ₀ := by ring
          linarith
        have h2 : (Nat.floor (2 * d b / σ₀) + 1 : ℕ) ≤ Nat.floor (2 * d a / σ₀) := by
          refine Nat.le_floor ?_
          push_cast
          linarith [Nat.floor_le hnn2]
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case ht₁ ht₂ heq hlt
      · exact hlt_case ht₂ ht₁ heq.symm hgt
    calc
      S.card ≤ (Finset.univ : Finset (Fin L)).card :=
        Finset.card_le_card_of_injOn bucket (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = L := by simp

end PigeonholeLemmas

section LinearConvergence

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Theorem 5 (`thm.ccp`, `main.tex:763-769`) — Linear convergence of Central Cutting-Plane
Algorithm 1 on any uniformly strictly feasible compact convex subdomain containing an optimal
allocation**: there exist $C > 0$ and $\rho \in (0, 1)$ such that for every iteration $t \ge 1$,
both the inscribed-ball radius $\sigma^{(t)}$ and the incumbent objective gap
$f(v^*) - \underline{f}_t$ decay geometrically as $O(\rho^t)$, and the incumbent utility vector
converges linearly at rate $O((\sqrt{\rho})^t)$ to the unique Nash bargaining solution
$v^* = \text{nashSolution } M.\text{toNashGame}$. -/
theorem thm_ccp_linear_convergence (M : OneSidedLinearAD A)
    {D : Set (Matrix A A ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hD_sub : D ⊆ M.safeguardedDomain δ)
    {xstar : Matrix A A ℝ} (hxstar_D : xstar ∈ D)
    (hxstar_opt : M.agentUtility xstar = nashSolution M.toNashGame)
    {xSeq : ℕ → Matrix A A ℝ} {ηSeq σSeq : ℕ → ℝ}
    (hrun : IsCCPRun M D xSeq ηSeq σSeq) :
    ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (t : ℕ) (ht : 0 < t),
        σSeq t ≤ C * ρ ^ t ∧
        M.cpObj xstar - ccpLowerBound M xSeq t ht ≤
          (1 + Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2)) * C * ρ ^ t ∧
        ∃ k < t,
          l2Dist (M.agentUtility (xSeq k)) (nashSolution M.toNashGame) ≤
            Real.sqrt (2 * M.utilityBound ^ 2 *
              (1 + Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2)) * C) * (Real.sqrt ρ) ^ t := by
  let v : ℕ → A → ℝ := fun k ↦ M.agentUtility (xSeq k)
  let vstar : A → ℝ := nashSolution M.toNashGame
  let B : ℝ := M.utilityBound
  have hB_ge1 : 1 ≤ B := M.one_le_utilityBound
  have hB_pos : 0 < B := by linarith
  let μ : ℝ := 1 / B ^ 2
  have hμ_pos : 0 < μ := by positivity
  let L : ℝ := 1 / δ ^ 2
  have hL_pos : 0 < L := by positivity
  let CM : ℝ := 1 + Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2)
  have hCM_ge2 : 2 ≤ CM := by
    have hnn : (0 : ℝ) ≤ (Fintype.card A : ℝ) / δ ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    dsimp only [CM]; linarith
  have hCM_pos : 0 < CM := by linarith
  have hrun' := (isCCPRun_iff M D xSeq ηSeq σSeq).mp hrun
  -- Every iterate `xSeq k` lies in `D ⊆ M.safeguardedDomain δ`.
  have hx_mem_D : ∀ k : ℕ, xSeq k ∈ D := fun k ↦ by
    cases k with
    | zero => exact hrun'.1
    | succ m =>
      exact ((isCentralLPFeasible_iff ..).mp
        ((isCentralLPOptimal_iff ..).mp (hrun'.2 (m + 1) (Nat.succ_pos m))).1).1
  have hx_ds : ∀ k : ℕ, IsFractionalPerfectMatching (xSeq k) :=
    fun k ↦ ((OneSidedLinearAD.mem_safeguardedDomain_iff M δ _).mp (hD_sub (hx_mem_D k))).1
  have hv_margin : ∀ k : ℕ, ∀ i : A, δ ≤ v k i - M.disagreement i :=
    fun k i ↦ by
      linarith [((OneSidedLinearAD.mem_safeguardedDomain_iff M δ _).mp
        (hD_sub (hx_mem_D k))).2 i]
  have hv_str : ∀ k : ℕ, ∀ i : A, M.disagreement i < v k i :=
    fun k i ↦ by linarith [hv_margin k i]
  have hv_leB : ∀ k : ℕ, ∀ i : A, v k i - M.disagreement i ≤ B :=
    fun k i ↦ M.utility_sub_le_utilityBound (hx_ds k) i
  have hxstar_sg := (OneSidedLinearAD.mem_safeguardedDomain_iff M δ xstar).mp (hD_sub hxstar_D)
  have hvstar_margin : ∀ i : A, δ ≤ vstar i - M.disagreement i := fun i ↦ by
    dsimp only [vstar]; rw [← hxstar_opt]; linarith [hxstar_sg.2 i]
  have hvstar_str : ∀ i : A, M.disagreement i < vstar i :=
    fun i ↦ by linarith [hvstar_margin i]
  have hvstar_leB : ∀ i : A, vstar i - M.disagreement i ≤ B := fun i ↦ by
    dsimp only [vstar]; rw [← hxstar_opt]; exact M.utility_sub_le_utilityBound hxstar_sg.1 i
  -- Step 1: Monotonicity of `ccpLowerBound`, `σSeq`, and `gap ≤ CM * σSeq`.
  have hcp_le_star : ∀ k : ℕ, M.cpObj (xSeq k) ≤ M.cpObj xstar := by
    intro k
    have hk_sf : M.IsStrictlyFeasible (xSeq k) :=
      (OneSidedLinearAD.isStrictlyFeasible_iff M (xSeq k)).mpr ⟨hx_ds k, hv_str k⟩
    have hxstar_sf : M.IsStrictlyFeasible xstar :=
      (OneSidedLinearAD.isStrictlyFeasible_iff M xstar).mpr
        ⟨hxstar_sg.1, fun i ↦ by rw [hxstar_opt]; exact hvstar_str i⟩
    exact (M.eq_nashSolution_iff_isMaxOn_cp hxstar_sf).mp hxstar_opt hk_sf
  have hfLB_le_star : ∀ (t : ℕ) (ht : 0 < t), ccpLowerBound M xSeq t ht ≤ M.cpObj xstar :=
    fun t ht ↦ by
      rw [ccpLowerBound_apply]
      exact Finset.sup'_le _ _ fun k _ ↦ hcp_le_star k
  have hfLB_mono : ∀ {t s : ℕ} (ht : 0 < t) (hs : 0 < s), t ≤ s →
      ccpLowerBound M xSeq t ht ≤ ccpLowerBound M xSeq s hs := by
    intro t s ht hs hts
    rw [ccpLowerBound_apply, ccpLowerBound_apply]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    exact Finset.le_sup' (f := fun j ↦ M.cpObj (xSeq j))
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hts))
  have hfLB_ge_at : ∀ {k s : ℕ} (hs : 0 < s), k < s →
      M.cpObj (xSeq k) ≤ ccpLowerBound M xSeq s hs := fun hs hks ↦ by
    rw [ccpLowerBound_apply]
    exact Finset.le_sup' (f := fun j ↦ M.cpObj (xSeq j)) (Finset.mem_range.mpr hks)
  have hnorm_le : ∀ k : ℕ, 1 + cutNormalNorm M.disagreement (v k) ≤ CM := by
    intro k
    dsimp only [CM]
    rw [cutNormalNorm_apply]
    refine add_le_add le_rfl (Real.sqrt_le_sqrt (add_le_add le_rfl ?_))
    calc
      ∑ i : A, (logGrad M.disagreement (v k) i) ^ 2 ≤ ∑ _i : A, (1 / δ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [logGrad_apply, inv_pow, one_div]
        exact inv_anti₀ (sq_pos_of_pos hδ) (sq_le_sq' (by linarith [hv_margin k i]) (hv_margin k i))
      _ = (Fintype.card A : ℝ) / δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hgap_le_sigma : ∀ (t : ℕ) (ht : 0 < t),
      M.cpObj xstar - ccpLowerBound M xSeq t ht ≤ CM * σSeq t := by
    intro t ht
    let Δ := M.cpObj xstar - ccpLowerBound M xSeq t ht
    let σc := Δ / CM
    have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (hfLB_le_star t ht)
    have hσc_nn : 0 ≤ σc := div_nonneg hΔ_nn (le_of_lt hCM_pos)
    have hfeas_star : IsCentralLPFeasible M D (ccpCutSet M xSeq t) (ccpLowerBound M xSeq t ht)
        xstar (ccpLowerBound M xSeq t ht + σc) σc := by
      rw [isCentralLPFeasible_iff]
      refine ⟨hxstar_D, le_rfl, fun vhat hvhat ↦ ?_⟩
      rcases (mem_ccpCutSet_iff M xSeq t vhat).mp hvhat with ⟨k, _, rfl⟩
      have hcut_star : M.cpObj xstar ≤
          tangentCut M.disagreement (v k) (M.agentUtility xstar) := by
        rw [M.cpObj_eq_logObj]
        exact logObj_le_tangentCut (hv_str k) (fun i ↦ by rw [hxstar_opt]; exact hvstar_str i)
      have hmul : σc * (1 + cutNormalNorm M.disagreement (v k)) ≤ Δ := by
        calc
          σc * (1 + cutNormalNorm M.disagreement (v k)) ≤ σc * CM :=
            mul_le_mul_of_nonneg_left (hnorm_le k) hσc_nn
          _ = Δ := div_mul_cancel₀ Δ (ne_of_gt hCM_pos)
      linarith
    have hle : σc ≤ σSeq t :=
      ((isCentralLPOptimal_iff ..).mp (hrun'.2 t ht)).2 xstar _ σc hfeas_star
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hCM_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hCM_pos)] at this
  have hσ_nn : ∀ (t : ℕ) (ht : 0 < t), 0 ≤ σSeq t := fun t ht ↦ by
    have h1 := hgap_le_sigma t ht
    have h2 : 0 ≤ M.cpObj xstar - ccpLowerBound M xSeq t ht := sub_nonneg.mpr (hfLB_le_star t ht)
    nlinarith
  have hσ_anti : ∀ {t s : ℕ} (ht : 0 < t) (hs : 0 < s), t ≤ s → σSeq s ≤ σSeq t := by
    intro t s ht hs hts
    have hfeas_t : IsCentralLPFeasible M D (ccpCutSet M xSeq t) (ccpLowerBound M xSeq t ht)
        (xSeq s) (ηSeq s) (σSeq s) := by
      have hs_f := (isCentralLPFeasible_iff ..).mp ((isCentralLPOptimal_iff ..).mp (hrun'.2 s hs)).1
      rw [isCentralLPFeasible_iff]
      refine ⟨hs_f.1, le_trans (add_le_add (hfLB_mono ht hs hts) le_rfl) hs_f.2.1,
        fun vhat hvhat ↦ hs_f.2.2 vhat ?_⟩
      rcases (mem_ccpCutSet_iff M xSeq t vhat).mp hvhat with ⟨k, hkt, rfl⟩
      exact (mem_ccpCutSet_iff M xSeq s _).mpr ⟨k, lt_of_lt_of_le hkt hts, rfl⟩
    exact ((isCentralLPOptimal_iff ..).mp (hrun'.2 t ht)).2 (xSeq s) (ηSeq s) (σSeq s) hfeas_t
  -- Helper: given `σSeq t ≤ C * ρ ^ t`, automatically deduce the incumbent distance bound.
  have hconclude : ∀ (C ρ : ℝ), 0 < C → 0 < ρ → ρ < 1 →
      (∀ (t : ℕ) (ht : 0 < t), σSeq t ≤ C * ρ ^ t) →
      ∃ (C' ρ' : ℝ), 0 < C' ∧ 0 < ρ' ∧ ρ' < 1 ∧
        ∀ (t : ℕ) (ht : 0 < t),
          σSeq t ≤ C' * ρ' ^ t ∧
          M.cpObj xstar - ccpLowerBound M xSeq t ht ≤ CM * C' * ρ' ^ t ∧
          ∃ k < t, l2Dist (v k) vstar ≤ Real.sqrt (2 * B ^ 2 * CM * C') * (Real.sqrt ρ') ^ t := by
    intro C ρ hC hρ0 hρ1 hbound
    refine ⟨C, ρ, hC, hρ0, hρ1, fun t ht ↦ ?_⟩
    have hσt := hbound t ht
    have hgap := le_trans (hgap_le_sigma t ht) (mul_le_mul_of_nonneg_left hσt (le_of_lt hCM_pos))
    refine ⟨hσt, by linarith, ?_⟩
    rcases Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt ht))
      (fun k ↦ M.cpObj (xSeq k)) with ⟨k, hk_mem, hk_eq⟩
    refine ⟨k, Finset.mem_range.mp hk_mem, ?_⟩
    have hsc := logObj_strongConcave (c := M.disagreement) (u := vstar) (v := v k) (B := B)
      hvstar_str (hv_str k) hvstar_leB (hv_leB k)
    have hfo : ∑ i : A, logGrad M.disagreement vstar i * (v k i - vstar i) ≤ 0 := by
      have h1 := nashSolution_firstOrder M.toNashGame
        (M.agentUtility_mem_toNashGame_feasible (hx_ds k))
      have hrew : ∑ i : A, logGrad M.disagreement vstar i * (v k i - vstar i) =
          ∑ i : A, (v k i - vstar i) / (vstar i - M.disagreement i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [logGrad_apply]; ring
      rw [hrew]
      simpa only [OneSidedLinearAD.toNashGame_disagreement, vstar] using h1
    have hsc2 : (1 / (2 * B ^ 2)) * l2DistSq (v k) vstar ≤ M.cpObj xstar - M.cpObj (xSeq k) := by
      have h1 : logObj M.disagreement vstar = M.cpObj xstar := by
        rw [M.cpObj_eq_logObj, hxstar_opt]
      have h2 : logObj M.disagreement (v k) = M.cpObj (xSeq k) := (M.cpObj_eq_logObj _).symm
      rw [tangentCut_apply] at hsc
      linarith
    have hsq_le : l2DistSq (v k) vstar ≤ (2 * B ^ 2 * CM * C) * ρ ^ t := by
      have hk_gap : M.cpObj xstar - M.cpObj (xSeq k) ≤ CM * C * ρ ^ t := by
        rw [ccpLowerBound_apply, hk_eq] at hgap
        linarith
      have h2B2 : 0 < 2 * B ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsc2 (le_of_lt h2B2)
      have hL : 2 * B ^ 2 * (1 / (2 * B ^ 2) * l2DistSq (v k) vstar) = l2DistSq (v k) vstar := by
        field_simp
      rw [hL] at hmul
      nlinarith
    calc
      l2Dist (v k) vstar = Real.sqrt (l2DistSq (v k) vstar) := l2Dist_apply _ _
      _ ≤ Real.sqrt ((2 * B ^ 2 * CM * C) * ρ ^ t) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (2 * B ^ 2 * CM * C) * Real.sqrt (ρ ^ t) :=
        Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * B ^ 2 * CM * C) * (Real.sqrt ρ) ^ t := by
        rw [sqrt_pow_nat (le_of_lt hρ0) t]
  -- Trivial case: `σSeq 1 = 0`.
  by_cases hσ1 : σSeq 1 = 0
  · refine hconclude 1 (1 / 2) zero_lt_one (by norm_num) (by norm_num) fun t ht ↦ ?_
    have hle : σSeq t ≤ 0 := by rw [← hσ1]; exact hσ_anti zero_lt_one ht ht
    exact le_trans hle (by positivity)
  have hσ1_pos : 0 < σSeq 1 := lt_of_le_of_ne (hσ_nn 1 zero_lt_one) (Ne.symm hσ1)
  -- Step 2: Master pairwise inequalities A and B for all `t < s` (`s ≥ 1`).
  let d : ℕ → ℝ := fun k ↦ -∑ i : A, logGrad M.disagreement vstar i * (v k i - vstar i)
  have hd_nn : ∀ k : ℕ, 0 ≤ d k := fun k ↦ by
    have h1 := nashSolution_firstOrder M.toNashGame
      (M.agentUtility_mem_toNashGame_feasible (hx_ds k))
    dsimp only [d]
    have hrew : ∑ i : A, logGrad M.disagreement vstar i * (v k i - vstar i) =
        ∑ i : A, (v k i - vstar i) / (vstar i - M.disagreement i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [logGrad_apply]; ring
    rw [hrew]
    simpa only [OneSidedLinearAD.toNashGame_disagreement, vstar] using neg_nonneg.mpr h1
  have hgrad_split : ∀ t s : ℕ,
      ∑ i : A, logGrad M.disagreement (v t) i * (v s i - v t i) =
        d t - d s + ∑ i : A, (logGrad M.disagreement (v t) i - logGrad M.disagreement vstar i) *
          (v s i - v t i) := by
    intro t s
    dsimp only [d]
    have : -(∑ i : A, logGrad M.disagreement vstar i * (v t i - vstar i)) -
        -(∑ i : A, logGrad M.disagreement vstar i * (v s i - vstar i)) =
        ∑ i : A, logGrad M.disagreement vstar i * (v s i - v t i) := by
      rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcut_pair : ∀ {t s : ℕ} (hs : 0 < s), t < s →
      ccpLowerBound M xSeq s hs + 2 * σSeq s ≤
        M.cpObj (xSeq t) + d t - d s + L * l2Dist (v t) vstar * l2Dist (v s) (v t) := by
    intro t s hs hts
    have hs_f := (isCentralLPFeasible_iff ..).mp ((isCentralLPOptimal_iff ..).mp (hrun'.2 s hs)).1
    have hcut := hs_f.2.2 (v t) ((mem_ccpCutSet_iff M xSeq s _).mpr ⟨t, hts, rfl⟩)
    have hnorm1 : 1 ≤ cutNormalNorm M.disagreement (v t) := one_le_cutNormalNorm _ _
    have h2σ : ccpLowerBound M xSeq s hs + 2 * σSeq s ≤
        tangentCut M.disagreement (v t) (v s) := by
      have hlb := hs_f.2.1
      nlinarith [hσ_nn s hs]
    have hlip := sum_logGrad_sub_mul_le hδ (hv_margin t) hvstar_margin (w := v s)
    rw [tangentCut_apply, hgrad_split t s, ← M.cpObj_eq_logObj] at h2σ
    linarith
  have hmasterA : ∀ {t s : ℕ} (hs : 0 < s), t < s →
      2 * σSeq s ≤ d t - d s + L * l2Dist (v t) vstar * l2Dist (v s) (v t) := by
    intro t s hs hts
    have h1 := hcut_pair hs hts
    have h2 := hfLB_ge_at hs hts
    linarith
  have hmasterB : ∀ {t s : ℕ} (hs : 0 < s), t < s →
      d s + (μ / 2) * l2DistSq (v t) vstar + 2 * σSeq s -
        (M.cpObj xstar - ccpLowerBound M xSeq s hs) ≤
        L * l2Dist (v t) vstar * l2Dist (v s) (v t) := by
    intro t s hs hts
    have h1 := hcut_pair hs hts
    have hsc := logObj_strongConcave (c := M.disagreement) (u := vstar) (v := v t) (B := B)
      hvstar_str (hv_str t) hvstar_leB (hv_leB t)
    have hlog_star : logObj M.disagreement vstar = M.cpObj xstar := by
      rw [M.cpObj_eq_logObj, hxstar_opt]
    have hlog_t : logObj M.disagreement (v t) = M.cpObj (xSeq t) := (M.cpObj_eq_logObj _).symm
    have htan : tangentCut M.disagreement vstar (v t) = M.cpObj xstar - d t := by
      rw [tangentCut_apply, hlog_star]; dsimp only [d]; ring
    rw [hlog_t, htan] at hsc
    have hμ2 : 1 / (2 * B ^ 2) = μ / 2 := by dsimp only [μ]; ring
    rw [hμ2] at hsc
    linarith
  -- Step 3: Universal epoch & shell constants (completely independent of scale `σ₀`).
  let D₀ : ℝ := (1 + 8 * L / μ) * CM
  let Ksmall : ℕ :=
    (Nat.floor (16 * L * CM / μ * Real.sqrt (Fintype.card A)) + 1) ^ Fintype.card A *
      (Nat.floor (2 * D₀) + 1)
  let Kshell : ℕ :=
    (Nat.floor (20 * L / μ * Real.sqrt (Fintype.card A)) + 1) ^ Fintype.card A
  -- Diameter bound `l2Dist (v k) vstar < 2 ^ J₀ * Rinit`.
  let Rinit : ℝ := 2 * Real.sqrt (CM * σSeq 1 / μ)
  have hRinit_pos : 0 < Rinit := by positivity
  have hdiam_le : ∀ k : ℕ, l2Dist (v k) vstar ≤ Real.sqrt (Fintype.card A) * B := by
    intro k
    have hsq : l2DistSq (v k) vstar ≤ (Fintype.card A : ℝ) * B ^ 2 := by
      calc
        l2DistSq (v k) vstar ≤ ∑ _i : A, B ^ 2 := by
          rw [l2DistSq_apply]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : 0 ≤ v k i - M.disagreement i := le_of_lt (sub_pos.mpr (hv_str k i))
          have h2 : 0 ≤ vstar i - M.disagreement i := le_of_lt (sub_pos.mpr (hvstar_str i))
          have h3 : v k i - M.disagreement i ≤ B := hv_leB k i
          have h4 : vstar i - M.disagreement i ≤ B := hvstar_leB i
          have hdiff : |v k i - vstar i| ≤ B := by
            rw [abs_le]; constructor <;> linarith
          have habs : (v k i - vstar i) ^ 2 = |v k i - vstar i| ^ 2 := (sq_abs _).symm
          rw [habs]
          exact sq_le_sq' (by linarith [abs_nonneg (v k i - vstar i)]) hdiff
        _ = (Fintype.card A : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      l2Dist (v k) vstar = Real.sqrt (l2DistSq (v k) vstar) := l2Dist_apply _ _
      _ ≤ Real.sqrt ((Fintype.card A : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Fintype.card A) * B := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_of_lt hB_pos)]
  rcases exists_nat_gt ((Real.sqrt (Fintype.card A) * B + 1) / Rinit) with ⟨J₀, hJ₀_nat⟩
  have hJ₀ : (Real.sqrt (Fintype.card A) * B + 1) / Rinit < (2 : ℝ) ^ J₀ := by
    have h2pow : (J₀ : ℝ) < (2 : ℝ) ^ J₀ := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hdiam_lt : ∀ k : ℕ, l2Dist (v k) vstar < (2 : ℝ) ^ J₀ * Rinit := fun k ↦ by
    have h1 : Real.sqrt (Fintype.card A) * B + 1 < (2 : ℝ) ^ J₀ * Rinit :=
      (div_lt_iff₀ hRinit_pos).mp hJ₀
    linarith [hdiam_le k]
  -- Step 4: Bound on total iterations `T` while `σSeq T ≥ (1 / 2) ^ K * σSeq 1`.
  have hiter_bound : ∀ (K T : ℕ), 0 < K → 0 < T →
      ((1 / 2 : ℝ) ^ K) * σSeq 1 ≤ σSeq T →
      T ≤ (Ksmall + Kshell) * K + Kshell * J₀ := by
    classical
    intro K T hK_pos hT_pos hσT_ge
    let I : Finset ℕ := (Finset.range T).image (· + 1)
    have hI_card : I.card = T := by
      rw [Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]
    have hI_mem : ∀ t ∈ I, 1 ≤ t ∧ t ≤ T := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm
      omega
    have hex_epoch : ∀ t ∈ I, ∃ k < K,
        (1 / 2 : ℝ) ^ (k + 1) * σSeq 1 ≤ σSeq t ∧ σSeq t ≤ (1 / 2 : ℝ) ^ k * σSeq 1 := by
      intro t ht
      have ht1 := (hI_mem t ht).1
      have htT := (hI_mem t ht).2
      have hlo : (1 / 2 : ℝ) ^ K * σSeq 1 ≤ σSeq t :=
        le_trans hσT_ge (hσ_anti (by omega) hT_pos htT)
      have hhi : σSeq t ≤ σSeq 1 := hσ_anti zero_lt_one (by omega) ht1
      let E := (Finset.range K).filter fun k ↦ σSeq t ≤ (1 / 2 : ℝ) ^ k * σSeq 1
      have hE_ne : E.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, by
        simpa using hhi⟩⟩
      let k := E.max' hE_ne
      have hk_mem := Finset.mem_filter.mp (Finset.max'_mem E hE_ne)
      have hk_lt : k < K := Finset.mem_range.mp hk_mem.1
      refine ⟨k, hk_lt, ?_, hk_mem.2⟩
      by_cases hk1 : k + 1 < K
      · by_contra hnot
        push Not at hnot
        have hmem1 : k + 1 ∈ E :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, le_of_lt hnot⟩
        have hle := Finset.le_max' E (k + 1) hmem1
        omega
      · have heq : k + 1 = K := by omega
        rwa [heq]
    let R₀ : ℕ → ℝ := fun k ↦ 2 * Real.sqrt (CM * ((1 / 2 : ℝ) ^ k * σSeq 1) / μ)
    let Small : ℕ → Finset ℕ := fun k ↦
      I.filter fun t ↦
        (1 / 2 : ℝ) ^ (k + 1) * σSeq 1 ≤ σSeq t ∧
        σSeq t ≤ (1 / 2 : ℝ) ^ k * σSeq 1 ∧
        l2Dist (v t) vstar ≤ R₀ k
    let Large : Finset ℕ :=
      I.filter fun t ↦
        (∀ s : ℕ, t < s → (μ / 4 / L) * l2Dist (v t) vstar ≤ l2Dist (v s) (v t)) ∧
        (1 / 2 : ℝ) ^ K * Rinit < l2Dist (v t) vstar
    have hSmall_le : ∀ k < K, (Small k).card ≤ Ksmall := by
      intro k _
      let σ₀ : ℝ := (1 / 2 : ℝ) ^ k * σSeq 1
      have hσ₀_pos : 0 < σ₀ := by positivity
      have hR₀_pos : 0 < R₀ k := by positivity
      let ε₀ : ℝ := σ₀ / (2 * L * R₀ k)
      have hε₀_pos : 0 < ε₀ := by positivity
      have hd_le_small : ∀ s ∈ Small k, d s ≤ D₀ * σ₀ := by
        intro s hs
        have hsI := (Finset.mem_filter.mp hs).1
        have hs_cond := (Finset.mem_filter.mp hs).2
        have hs_pos : 0 < s := by linarith [(hI_mem s hsI).1]
        have hΔs : M.cpObj xstar - ccpLowerBound M xSeq s hs_pos ≤ CM * σ₀ :=
          le_trans (hgap_le_sigma s hs_pos)
            (mul_le_mul_of_nonneg_left hs_cond.2.1 (le_of_lt hCM_pos))
        rcases Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hs_pos))
          (fun j ↦ M.cpObj (xSeq j)) with ⟨kstar, hkstar_mem, hkstar_eq⟩
        have hkstar_lt : kstar < s := Finset.mem_range.mp hkstar_mem
        have hr_kstar : l2Dist (v kstar) vstar ≤ R₀ k := by
          have hsc := logObj_strongConcave (c := M.disagreement) (u := vstar) (v := v kstar)
            (B := B) hvstar_str (hv_str kstar) hvstar_leB (hv_leB kstar)
          have hlog_star : logObj M.disagreement vstar = M.cpObj xstar := by
            rw [M.cpObj_eq_logObj, hxstar_opt]
          have hlog_k : logObj M.disagreement (v kstar) = M.cpObj (xSeq kstar) :=
            (M.cpObj_eq_logObj _).symm
          have htan : tangentCut M.disagreement vstar (v kstar) = M.cpObj xstar - d kstar := by
            rw [tangentCut_apply, hlog_star]; dsimp only [d]; ring
          rw [hlog_k, htan] at hsc
          have hμ2 : 1 / (2 * B ^ 2) = μ / 2 := by dsimp only [μ]; ring
          rw [hμ2] at hsc
          have hsq : l2DistSq (v kstar) vstar ≤ 4 * (CM * σ₀ / μ) := by
            have h1 : (μ / 2) * l2DistSq (v kstar) vstar ≤ CM * σ₀ := by
              have h2 : M.cpObj xstar - M.cpObj (xSeq kstar) ≤ CM * σ₀ := by
                rw [ccpLowerBound_apply, hkstar_eq] at hΔs
                exact hΔs
              linarith [hd_nn kstar]
            have h2 := mul_le_mul_of_nonneg_left h1
              (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 4) hμ_pos))
            have hL : 4 / μ * (μ / 2 * l2DistSq (v kstar) vstar) =
                2 * l2DistSq (v kstar) vstar := by field_simp; ring
            have hR : 4 / μ * (CM * σ₀) = 4 * (CM * σ₀ / μ) := by ring
            have hnn_sq : 0 ≤ l2DistSq (v kstar) vstar := l2DistSq_nonneg _ _
            linarith
          calc
            l2Dist (v kstar) vstar = Real.sqrt (l2DistSq (v kstar) vstar) := l2Dist_apply _ _
            _ ≤ Real.sqrt (4 * (CM * σ₀ / μ)) := Real.sqrt_le_sqrt hsq
            _ = R₀ k := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
        have hB := hmasterB hs_pos hkstar_lt
        have htri : l2Dist (v s) (v kstar) ≤ 2 * R₀ k := by
          calc
            l2Dist (v s) (v kstar) ≤ l2Dist (v s) vstar + l2Dist vstar (v kstar) :=
              l2Dist_triangle _ _ _
            _ = l2Dist (v s) vstar + l2Dist (v kstar) vstar := by rw [l2Dist_comm vstar]
            _ ≤ R₀ k + R₀ k := add_le_add hs_cond.2.2 hr_kstar
            _ = 2 * R₀ k := by ring
        have hR₀_sq : R₀ k ^ 2 = 4 * (CM * σ₀ / μ) := by
          dsimp only [R₀, σ₀]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have hprod : L * l2Dist (v kstar) vstar * l2Dist (v s) (v kstar) ≤
            L * R₀ k * (2 * R₀ k) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hr_kstar (le_of_lt hL_pos)) htri
            (l2Dist_nonneg _ _) (by positivity)
        have h2LR : L * R₀ k * (2 * R₀ k) = (8 * L / μ) * CM * σ₀ := by
          have : L * R₀ k * (2 * R₀ k) = 2 * L * R₀ k ^ 2 := by ring
          rw [this, hR₀_sq]; ring
        have hμ_sq_nn : 0 ≤ (μ / 2) * l2DistSq (v kstar) vstar :=
          mul_nonneg (by positivity) (l2DistSq_nonneg _ _)
        dsimp only [D₀]
        linarith [hσ_nn s hs_pos]
      have hcard := card_small_regime_le (S := Small k) (v := v) (d := d) (vstar := vstar)
        hR₀_pos hε₀_pos hσ₀_pos
        (fun t ht ↦ (Finset.mem_filter.mp ht).2.2.2)
        (fun t _ ↦ hd_nn t) hd_le_small
        (fun t ht s hs hts hdist ↦ by
          have ht_c := (Finset.mem_filter.mp ht).2
          have hsI := (Finset.mem_filter.mp hs).1
          have hs_c := (Finset.mem_filter.mp hs).2
          have hs_pos : 0 < s := by linarith [(hI_mem s hsI).1]
          have hA := hmasterA hs_pos hts
          have hσs_ge : σ₀ / 2 ≤ σSeq s := by
            have h1 : (1 / 2 : ℝ) ^ (k + 1) * σSeq 1 = σ₀ / 2 := by
              dsimp only [σ₀]; rw [pow_succ]; ring
            linarith [hs_c.1]
          have hLterm : L * l2Dist (v t) vstar * l2Dist (v s) (v t) ≤ σ₀ / 2 := by
            rw [l2Dist_comm (v s) (v t)]
            calc
              L * l2Dist (v t) vstar * l2Dist (v t) (v s) ≤ L * R₀ k * ε₀ :=
                mul_le_mul (mul_le_mul_of_nonneg_left ht_c.2.2 (le_of_lt hL_pos))
                  (le_of_lt hdist) (l2Dist_nonneg _ _) (by positivity)
              _ = σ₀ / 2 := by
                dsimp only [ε₀]
                have hLne : L ≠ 0 := ne_of_gt hL_pos
                have hRne : R₀ k ≠ 0 := ne_of_gt hR₀_pos
                field_simp
          linarith)
      have hratio : 2 * R₀ k * Real.sqrt (Fintype.card A) / ε₀ =
          16 * L * CM / μ * Real.sqrt (Fintype.card A) := by
        have hR₀_sq : R₀ k ^ 2 = 4 * (CM * σ₀ / μ) := by
          dsimp only [R₀, σ₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hσ_ne : σ₀ ≠ 0 := ne_of_gt hσ₀_pos
        have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        have hR_ne : R₀ k ≠ 0 := ne_of_gt hR₀_pos
        dsimp only [ε₀]
        calc
          2 * R₀ k * Real.sqrt (Fintype.card A) / (σ₀ / (2 * L * R₀ k)) =
              4 * L * R₀ k ^ 2 * Real.sqrt (Fintype.card A) / σ₀ := by field_simp; ring
          _ = 4 * L * (4 * (CM * σ₀ / μ)) * Real.sqrt (Fintype.card A) / σ₀ := by rw [hR₀_sq]
          _ = 16 * L * CM / μ * Real.sqrt (Fintype.card A) := by field_simp; ring
      rwa [hratio] at hcard
    let Shell : ℕ → Finset ℕ := fun j ↦
      Large.filter fun t ↦
        (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ K * Rinit) ≤ l2Dist (v t) vstar ∧
        l2Dist (v t) vstar ≤ (2 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ K * Rinit)
    have hShell_le : ∀ j : ℕ, (Shell j).card ≤ Kshell := by
      intro j
      let Rj : ℝ := (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ K * Rinit)
      have hRj_pos : 0 < Rj := by positivity
      let εj : ℝ := (μ / 5 / L) * Rj
      have hεj_pos : 0 < εj := by positivity
      have hcard := card_separated_ball_le (S := Shell j) (v := v) (vstar := vstar)
        (R := 2 * Rj) (ε := εj) (by positivity) hεj_pos
        (fun t ht ↦ by
          have h2 := (Finset.mem_filter.mp ht).2.2
          have : (2 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ K * Rinit) = 2 * Rj := by
            dsimp only [Rj]; rw [pow_succ]; ring
          linarith)
        (fun t₁ ht₁ t₂ ht₂ hne ↦ by
          have hsep_lt : ∀ {a b : ℕ}, a ∈ Shell j → a < b → εj < l2Dist (v a) (v b) := by
            intro a b ha hlt
            have ha_L := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have ha_lo : Rj ≤ l2Dist (v a) vstar := (Finset.mem_filter.mp ha).2.1
            have hsep := ha_L.1 b hlt
            rw [l2Dist_comm (v a) (v b)]
            have h1 : (μ / 5 / L) * Rj < (μ / 4 / L) * Rj := by
              have hcoef : μ / 5 / L < μ / 4 / L :=
                div_lt_div_of_pos_right
                  (div_lt_div_of_pos_left hμ_pos (by norm_num) (by norm_num)) hL_pos
              exact mul_lt_mul_of_pos_right hcoef hRj_pos
            have h2 : (μ / 4 / L) * Rj ≤ (μ / 4 / L) * l2Dist (v a) vstar :=
              mul_le_mul_of_nonneg_left ha_lo (by positivity)
            linarith
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hsep_lt ht₁ hlt
          · rw [l2Dist_comm]; exact hsep_lt ht₂ hgt)
      have hratio : 2 * (2 * Rj) * Real.sqrt (Fintype.card A) / εj =
          20 * L / μ * Real.sqrt (Fintype.card A) := by
        dsimp only [εj]
        have hRj_ne : Rj ≠ 0 := ne_of_gt hRj_pos
        have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        field_simp
        ring
      rwa [hratio] at hcard
    have hLarge_cover : Large ⊆ (Finset.range (K + J₀)).biUnion Shell := by
      intro t ht
      have hlo : (1 / 2 : ℝ) ^ K * Rinit < l2Dist (v t) vstar := (Finset.mem_filter.mp ht).2.2
      have hhi : l2Dist (v t) vstar < (2 : ℝ) ^ J₀ * Rinit := hdiam_lt t
      let base : ℝ := (1 / 2 : ℝ) ^ K * Rinit
      have htop : (2 : ℝ) ^ (K + J₀) * base = (2 : ℝ) ^ J₀ * Rinit := by
        dsimp only [base]
        rw [pow_add, mul_comm ((2 : ℝ) ^ K), mul_assoc, ← mul_assoc ((2 : ℝ) ^ K), ← mul_pow]
        norm_num
      let G := (Finset.range (K + J₀)).filter fun j ↦ (2 : ℝ) ^ j * base ≤ l2Dist (v t) vstar
      have hG_ne : G.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [pow_zero, one_mul]; exact le_of_lt hlo⟩⟩
      let j := G.max' hG_ne
      have hj_mem := Finset.mem_filter.mp (Finset.max'_mem G hG_ne)
      have hj_lt : j < K + J₀ := Finset.mem_range.mp hj_mem.1
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
        Finset.mem_filter.mpr ⟨ht, hj_mem.2, ?_⟩⟩
      by_cases hj1 : j + 1 < K + J₀
      · by_contra hgt
        push Not at hgt
        have hmem1 : j + 1 ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, le_of_lt hgt⟩
        have hle := Finset.le_max' G (j + 1) hmem1
        omega
      · have heq : j + 1 = K + J₀ := by omega
        rw [heq, htop]
        exact le_of_lt hhi
    have hI_cover : I ⊆ ((Finset.range K).biUnion Small) ∪ Large := by
      intro t ht
      rcases hex_epoch t ht with ⟨k, hk_lt, hk_lo, hk_hi⟩
      by_cases hsm : l2Dist (v t) vstar ≤ R₀ k
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨ht, hk_lo, hk_hi, hsm⟩⟩)
      · push Not at hsm
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩)
        · intro s hts
          have hs_pos : 0 < s := by omega
          have ht_pos : 0 < t := by linarith [(hI_mem t ht).1]
          have hB := hmasterB hs_pos hts
          have hΔs : M.cpObj xstar - ccpLowerBound M xSeq s hs_pos ≤
              CM * ((1 / 2 : ℝ) ^ k * σSeq 1) := by
            calc
              M.cpObj xstar - ccpLowerBound M xSeq s hs_pos ≤
                  M.cpObj xstar - ccpLowerBound M xSeq t ht_pos := by
                linarith [hfLB_mono ht_pos hs_pos (le_of_lt hts)]
              _ ≤ CM * σSeq t := hgap_le_sigma t ht_pos
              _ ≤ CM * ((1 / 2 : ℝ) ^ k * σSeq 1) :=
                mul_le_mul_of_nonneg_left hk_hi (le_of_lt hCM_pos)
          have hr_sq : 4 * (CM * ((1 / 2 : ℝ) ^ k * σSeq 1) / μ) < l2DistSq (v t) vstar := by
            have hR0_pos : 0 < R₀ k := by positivity
            have h1 : R₀ k ^ 2 < l2Dist (v t) vstar ^ 2 :=
              sq_lt_sq' (by linarith [l2Dist_nonneg (v t) vstar]) hsm
            have h2 : R₀ k ^ 2 = 4 * (CM * ((1 / 2 : ℝ) ^ k * σSeq 1) / μ) := by
              dsimp only [R₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
            have h3 : l2Dist (v t) vstar ^ 2 = l2DistSq (v t) vstar := l2Dist_sq _ _
            linarith
          have hμr : (μ / 4) * l2DistSq (v t) vstar ≤
              L * l2Dist (v t) vstar * l2Dist (v s) (v t) := by
            have hΔ_le : M.cpObj xstar - ccpLowerBound M xSeq s hs_pos ≤
                (μ / 4) * l2DistSq (v t) vstar := by
              have h1 := mul_lt_mul_of_pos_left hr_sq (show 0 < μ / 4 by positivity)
              have h2 : μ / 4 * (4 * (CM * ((1 / 2 : ℝ) ^ k * σSeq 1) / μ)) =
                  CM * ((1 / 2 : ℝ) ^ k * σSeq 1) := by
                have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
                field_simp
              linarith
            linarith [hd_nn s, hσ_nn s hs_pos]
          have hr_pos : 0 < l2Dist (v t) vstar := lt_trans (by positivity) hsm
          have hsq_eq : l2DistSq (v t) vstar = l2Dist (v t) vstar * l2Dist (v t) vstar := by
            rw [← sq, l2Dist_sq]
          rw [hsq_eq] at hμr
          have hdiv : (μ / 4) * l2Dist (v t) vstar ≤ L * l2Dist (v s) (v t) := by nlinarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
          linarith
        · have hpow_le : ((1 / 2 : ℝ) ^ K) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
            calc
              ((1 / 2 : ℝ) ^ K) ^ 2 = (1 / 2 : ℝ) ^ (2 * K) := by rw [← pow_mul, mul_comm]
              _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hR_le : (1 / 2 : ℝ) ^ K * Rinit ≤ R₀ k := by
            dsimp only [Rinit, R₀]
            have h1 : (1 / 2 : ℝ) ^ K * (2 * Real.sqrt (CM * σSeq 1 / μ)) =
                2 * Real.sqrt (CM * (((1 / 2 : ℝ) ^ K) ^ 2 * σSeq 1) / μ) := by
              have hrew : CM * (((1 / 2 : ℝ) ^ K) ^ 2 * σSeq 1) / μ =
                  ((1 / 2 : ℝ) ^ K) ^ 2 * (CM * σSeq 1 / μ) := by ring
              rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
              ring
            rw [h1]
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hσ1_pos))
                (le_of_lt hCM_pos))
              (le_of_lt hμ_pos)
          linarith
    calc
      T = I.card := hI_card.symm
      _ ≤ (((Finset.range K).biUnion Small) ∪ Large).card := Finset.card_le_card hI_cover
      _ ≤ ((Finset.range K).biUnion Small).card + Large.card := Finset.card_union_le _ _
      _ ≤ (∑ k ∈ Finset.range K, (Small k).card) +
          (∑ j ∈ Finset.range (K + J₀), (Shell j).card) :=
        add_le_add Finset.card_biUnion_le (le_trans (Finset.card_le_card hLarge_cover)
          Finset.card_biUnion_le)
      _ ≤ (∑ _k ∈ Finset.range K, Ksmall) + (∑ _j ∈ Finset.range (K + J₀), Kshell) :=
        add_le_add (Finset.sum_le_sum fun k hk ↦ hSmall_le k (Finset.mem_range.mp hk))
          (Finset.sum_le_sum fun j _ ↦ hShell_le j)
      _ = K * Ksmall + (K + J₀) * Kshell := by simp [Finset.sum_const]
      _ = (Ksmall + Kshell) * K + Kshell * J₀ := by ring
  -- Step 5: Invert the linear epoch bound to obtain `σSeq t ≤ C * ρ ^ t` with `ρ ∈ (0, 1)`.
  let A_step : ℕ := Ksmall + Kshell + 1
  let B_off : ℕ := Kshell * J₀
  have hA_pos : 0 < A_step := Nat.succ_pos _
  have hA_rpos : (0 : ℝ) < A_step := Nat.cast_pos.mpr hA_pos
  let ρ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / A_step)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hρ_pow_A : ρ ^ A_step = 1 / 2 := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hA_rpos),
      Real.rpow_one]
  let C_lin : ℝ := σSeq 1 * (2 : ℝ) ^ (B_off + A_step + 1)
  have hC_pos : 0 < C_lin := by positivity
  refine hconclude C_lin ρ hC_pos hρ_pos hρ_lt1 fun t ht ↦ ?_
  by_cases hsmall : t ≤ B_off + A_step
  · have hρ_ge : (1 / 2 : ℝ) ^ (B_off + A_step + 1) ≤ ρ ^ t := by
      have h1 : ρ ^ (B_off + A_step) ≤ ρ ^ t :=
        pow_le_pow_of_le_one (le_of_lt hρ_pos) (le_of_lt hρ_lt1) hsmall
      have h2 : (1 / 2 : ℝ) ≤ ρ := by
        dsimp only [ρ]
        have hle1 : (1 : ℝ) / A_step ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hA_pos) (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
          (by norm_num) hle1
      have h3 : (1 / 2 : ℝ) ^ (B_off + A_step + 1) ≤ (1 / 2 : ℝ) ^ (B_off + A_step) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
      have h4 : (1 / 2 : ℝ) ^ (B_off + A_step) ≤ ρ ^ (B_off + A_step) :=
        pow_le_pow_left₀ (by norm_num) h2 _
      linarith
    have hmul : σSeq 1 ≤ C_lin * ρ ^ t := by
      calc
        σSeq 1 = σSeq 1 * (2 : ℝ) ^ (B_off + A_step + 1) * (1 / 2 : ℝ) ^ (B_off + A_step + 1) := by
          rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ C_lin * ρ ^ t := mul_le_mul_of_nonneg_left hρ_ge (le_of_lt hC_pos)
    exact le_trans (hσ_anti zero_lt_one ht ht) hmul
  · push Not at hsmall
    let K : ℕ := (t - B_off - 1) / A_step
    have hK_pos : 0 < K := Nat.div_pos (by omega) hA_pos
    have hKt : (Ksmall + Kshell) * K + Kshell * J₀ < t := by
      have hdiv : A_step * K ≤ t - B_off - 1 := Nat.mul_div_le (t - B_off - 1) A_step
      have : (Ksmall + Kshell) * K ≤ A_step * K := Nat.mul_le_mul_right K (Nat.le_succ _)
      dsimp only [B_off] at hdiv
      omega
    have hσt_lt : σSeq t < (1 / 2 : ℝ) ^ K * σSeq 1 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (hiter_bound K t hK_pos ht hge) hKt
    have ht_le : t ≤ A_step * (K + 1) + B_off := by
      have hmod := Nat.lt_mul_div_succ (t - B_off - 1) hA_pos
      dsimp only [K]
      have : A_step * ((t - B_off - 1) / A_step + 1) =
          ((t - B_off - 1) / A_step + 1) * A_step := mul_comm _ _
      omega
    have hρ_ge : (1 / 2 : ℝ) ^ (K + B_off + A_step + 1) ≤ ρ ^ t := by
      have h1 : ρ ^ (A_step * (K + 1) + B_off) ≤ ρ ^ t :=
        pow_le_pow_of_le_one (le_of_lt hρ_pos) (le_of_lt hρ_lt1) ht_le
      have h2 : ρ ^ (A_step * (K + 1)) = (1 / 2 : ℝ) ^ (K + 1) := by
        rw [pow_mul, hρ_pow_A]
      have h3 : (1 / 2 : ℝ) ≤ ρ := by
        dsimp only [ρ]
        have hle1 : (1 : ℝ) / A_step ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hA_pos) (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
          (by norm_num) hle1
      have h4 : (1 / 2 : ℝ) ^ B_off ≤ ρ ^ B_off := pow_le_pow_left₀ (by norm_num) h3 _
      have h5 : (1 / 2 : ℝ) ^ (K + 1 + B_off) ≤ ρ ^ (A_step * (K + 1) + B_off) := by
        rw [pow_add (1 / 2 : ℝ) (K + 1) B_off, pow_add ρ (A_step * (K + 1)) B_off, h2]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : (1 / 2 : ℝ) ^ (K + B_off + A_step + 1) ≤ (1 / 2 : ℝ) ^ (K + 1 + B_off) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hbound_t : (1 / 2 : ℝ) ^ K * σSeq 1 ≤ C_lin * ρ ^ t := by
      calc
        (1 / 2 : ℝ) ^ K * σSeq 1 =
            C_lin * (1 / 2 : ℝ) ^ (K + B_off + A_step + 1) := by
          dsimp only [C_lin]
          have : K + B_off + A_step + 1 = K + (B_off + A_step + 1) := by omega
          rw [this, pow_add (1 / 2 : ℝ) K (B_off + A_step + 1)]
          have hcancel :
              (2 : ℝ) ^ (B_off + A_step + 1) * (1 / 2 : ℝ) ^ (B_off + A_step + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc
            (1 / 2 : ℝ) ^ K * σSeq 1 =
                σSeq 1 * ((2 : ℝ) ^ (B_off + A_step + 1) * (1 / 2 : ℝ) ^ (B_off + A_step + 1)) *
                  (1 / 2 : ℝ) ^ K := by rw [hcancel]; ring
            _ = σSeq 1 * (2 : ℝ) ^ (B_off + A_step + 1) *
                ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (B_off + A_step + 1)) := by ring
        _ ≤ C_lin * ρ ^ t := mul_le_mul_of_nonneg_left hρ_ge (le_of_lt hC_pos)
    exact le_of_lt (lt_of_lt_of_le hσt_lt hbound_t)

/-- **Corollary (`thm.ccp` on EVERY feasible *1LAD* instance via the explicit superlevel
safeguard)**: for any feasible *1LAD* market `M` and any strictly feasible initial point `x₀`,
using `D = M.safeguardedDomain (M.superlevelMargin x₀)`, an Algorithm 1 run exists and converges
linearly to `nashSolution M.toNashGame`. -/
theorem thm_ccp_safeguarded (M : OneSidedLinearAD A) {x₀ : Matrix A A ℝ}
    (hx₀ : M.IsStrictlyFeasible x₀) :
    let δ := M.superlevelMargin x₀
    let D := M.safeguardedDomain δ
    ∃ xSeq ηSeq σSeq,
      xSeq 0 = x₀ ∧ IsCCPRun M D xSeq ηSeq σSeq ∧
      ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ t : ℕ, 0 < t →
          σSeq t ≤ C * ρ ^ t ∧
          ∃ k < t,
            l2Dist (M.agentUtility (xSeq k)) (nashSolution M.toNashGame) ≤
              Real.sqrt (2 * M.utilityBound ^ 2 *
                (1 + Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2)) * C) * (Real.sqrt ρ) ^ t := by
  let δ := M.superlevelMargin x₀
  let D := M.safeguardedDomain δ
  have hδ : 0 < δ := M.superlevelMargin_pos x₀
  have hx₀_D : x₀ ∈ D := M.mem_safeguardedDomain_of_cpObj_le hx₀ le_rfl
  rcases M.exists_optimal_allocation with ⟨xstar, hxstar_sf, hxstar_opt⟩
  have hxstar_D : xstar ∈ D := by
    have hge : M.cpObj x₀ ≤ M.cpObj xstar :=
      (M.eq_nashSolution_iff_isMaxOn_cp hxstar_sf).mp hxstar_opt hx₀
    exact M.mem_safeguardedDomain_of_cpObj_le hxstar_sf hge
  rcases exists_ccpRun M (M.isCompact_safeguardedDomain δ) hx₀_D with
    ⟨xSeq, ηSeq, σSeq, h0, hrun⟩
  rcases thm_ccp_linear_convergence M hδ (subset_refl D) hxstar_D hxstar_opt hrun with
    ⟨C, ρ, hC, hρ0, hρ1, hconv⟩
  exact ⟨xSeq, ηSeq, σSeq, h0, hrun, C, ρ, hC, hρ0, hρ1, fun t ht ↦
    ⟨(hconv t ht).1, (hconv t ht).2.2⟩⟩

/-- **Corollary (`thm.ccp` for unmodified Algorithm 1 under uniform strict feasibility)**: whenever
every fractional perfect matching $x \in \mathcal{X}$ gives $u_i(x) > c_i$ (e.g. $u_{ij} > c_i$
for all $i, j$), unmodified Algorithm 1 over $D = \mathcal{X}$ converges linearly to
`nashSolution M.toNashGame`. -/
theorem thm_ccp_unmodified_of_uniform (M : OneSidedLinearAD A)
    (hunif : ∀ x : Matrix A A ℝ, IsFractionalPerfectMatching x →
      ∀ i, M.disagreement i < M.agentUtility x i)
    {xSeq : ℕ → Matrix A A ℝ} {ηSeq σSeq : ℕ → ℝ}
    (hrun : IsCCPRun M (doublyStochastic ℝ A : Set (Matrix A A ℝ)) xSeq ηSeq σSeq) :
    ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ t : ℕ, 0 < t →
        σSeq t ≤ C * ρ ^ t ∧
        ∃ k < t,
          l2Dist (M.agentUtility (xSeq k)) (nashSolution M.toNashGame) ≤
            C * (Real.sqrt ρ) ^ t := by
  have hδ_ex : ∃ δ > 0, (doublyStochastic ℝ A : Set (Matrix A A ℝ)) ⊆ M.safeguardedDomain δ := by
    by_cases hA : Nonempty A
    · let g : Matrix A A ℝ → ℝ := fun x ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : A ↦ M.agentUtility x i - M.disagreement i
      have hg_cont : Continuous g :=
        Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
          ((continuous_apply i).comp M.continuous_agentUtility).sub continuous_const
      rcases isCompact_doublyStochastic.exists_isMinOn ⟨1, OneMemClass.one_mem _⟩
        hg_cont.continuousOn with ⟨xmin, hxmin_ds, hxmin_min⟩
      have hδ_pos : 0 < g xmin := by
        rw [Finset.lt_inf'_iff]
        intro i _
        exact sub_pos.mpr (hunif xmin hxmin_ds i)
      refine ⟨g xmin, hδ_pos, fun x hx ↦ (OneSidedLinearAD.mem_safeguardedDomain_iff ..).mpr
        ⟨hx, fun i ↦ ?_⟩⟩
      have h1 : g xmin ≤ g x := hxmin_min hx
      have h2 : g x ≤ M.agentUtility x i - M.disagreement i :=
        Finset.inf'_le _ (Finset.mem_univ i)
      linarith
    · refine ⟨1, zero_lt_one, fun x hx ↦ (OneSidedLinearAD.mem_safeguardedDomain_iff ..).mpr
        ⟨hx, fun i ↦ False.elim (hA ⟨i⟩)⟩⟩
  rcases hδ_ex with ⟨δ, hδ_pos, hsub⟩
  rcases M.exists_optimal_allocation with ⟨xstar, hxstar_sf, hxstar_opt⟩
  have hxstar_D : xstar ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) :=
    ((OneSidedLinearAD.isStrictlyFeasible_iff M xstar).mp hxstar_sf).1
  rcases thm_ccp_linear_convergence M hδ_pos hsub hxstar_D hxstar_opt hrun with
    ⟨C, ρ, hC, hρ0, hρ1, hconv⟩
  let C' := max C (Real.sqrt (2 * M.utilityBound ^ 2 *
    (1 + Real.sqrt (1 + (Fintype.card A : ℝ) / δ ^ 2)) * C))
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', ρ, hC'_pos, hρ0, hρ1, fun t ht ↦ ?_⟩
  rcases hconv t ht with ⟨hσ, _, k, hkt, hdist⟩
  refine ⟨le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    k, hkt, le_trans hdist (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Concrete non-degenerate 2-agent *1LAD* instance satisfying all hypotheses of
`thm_ccp_unmodified_of_uniform` and admitting a linearly convergent Algorithm 1 run. -/
theorem ccp_nondegenerate_witness :
    ∃ (M : OneSidedLinearAD (Fin 2)) (xSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (ηSeq σSeq : ℕ → ℝ),
      IsCCPRun M (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ)) xSeq ηSeq σSeq ∧
      ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ t : ℕ, 0 < t → σSeq t ≤ C * ρ ^ t := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 2
  have hunif : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, IsFractionalPerfectMatching x →
      ∀ i : Fin 2, (1 / 2 : ℝ) < ∑ j : Fin 2, u i j * x i j := by
    intro x hx i
    have hge : 2 * ∑ j : Fin 2, x i j ≤ ∑ j : Fin 2, u i j * x i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h2 : (2 : ℝ) ≤ u i j := by dsimp [u]; split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right h2 (nonneg_of_mem_doublyStochastic hx)
    rw [sum_row_of_mem_doublyStochastic hx i] at hge
    linarith
  have h1_ds : IsFractionalPerfectMatching (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    OneMemClass.one_mem _
  let M : OneSidedLinearAD (Fin 2) :=
    { u := u
      u_nonneg := fun i j ↦ by dsimp [u]; split_ifs <;> norm_num
      disagreement := fun _ ↦ 1 / 2
      disagreement_nonneg := fun _ ↦ by norm_num
      exists_strictlyFeasible := ⟨1, h1_ds, hunif 1 h1_ds⟩ }
  rcases exists_ccpRun M isCompact_doublyStochastic h1_ds with ⟨xSeq, ηSeq, σSeq, _, hrun⟩
  rcases thm_ccp_unmodified_of_uniform M (fun x hx i ↦ by
      rw [OneSidedLinearAD.agentUtility_apply]; exact hunif x hx i) hrun with
    ⟨C, ρ, hC, hρ0, hρ1, hconv⟩
  exact ⟨M, xSeq, ηSeq, σSeq, hrun, C, ρ, hC, hρ0, hρ1, fun t ht ↦ (hconv t ht).1⟩

end LinearConvergence

end Papers.arxiv_2105_10704
