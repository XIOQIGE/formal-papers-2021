module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.TwoTypeBranching

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# PDE and Characteristic Bridges for the Two-Type Immortal Branching Process

Formalizes the generating-function PDE derivation (`main.tex:509-516`), method-of-characteristics
ODE reduction (`main.tex:528-538`), special characteristic verification (`main.tex:662-677`), and
master-equation-to-PDE series bridge for the two-type immortal branching process of Krapivsky and
Redner (`arXiv:2101.04498`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Summability and Partial Derivatives of the Joint Generating Function -/

private lemma summable_prod_of_bound (f : ℕ → ℕ → ℝ) {a b C : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : ∀ m n : ℕ, |f m n| ≤ C * ((m : ℝ) + (n : ℝ) + 1) * a ^ m * b ^ n) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
  have ha_norm : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ha]; exact ha1
  have hb_norm : ‖b‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hb]; exact hb1
  have hA0 : Summable (fun m : ℕ ↦ a ^ m) := summable_geometric_of_lt_one ha ha1
  have hA1 : Summable (fun m : ℕ ↦ (m : ℝ) * a ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 ha_norm
  have hB0 : Summable (fun n : ℕ ↦ b ^ n) := summable_geometric_of_lt_one hb hb1
  have hB1 : Summable (fun n : ℕ ↦ (n : ℝ) * b ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hb_norm
  have h1 : Summable (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * a ^ p.1) * b ^ p.2) :=
    Summable.mul_of_nonneg hA1 hB0 (fun m ↦ by positivity) (fun n ↦ by positivity)
  have h2 : Summable (fun p : ℕ × ℕ ↦ a ^ p.1 * ((p.2 : ℝ) * b ^ p.2)) :=
    Summable.mul_of_nonneg hA0 hB1 (fun m ↦ by positivity) (fun n ↦ by positivity)
  have h3 : Summable (fun p : ℕ × ℕ ↦ a ^ p.1 * b ^ p.2) :=
    Summable.mul_of_nonneg hA0 hB0 (fun m ↦ by positivity) (fun n ↦ by positivity)
  have hdom : Summable (fun p : ℕ × ℕ ↦
      C * (((p.1 : ℝ) * a ^ p.1) * b ^ p.2 + a ^ p.1 * ((p.2 : ℝ) * b ^ p.2) +
        a ^ p.1 * b ^ p.2)) :=
    ((h1.add h2).add h3).mul_left C
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  rw [Real.norm_eq_abs]
  refine (hf p.1 p.2).trans_eq ?_
  ring

/-- Absolute summability of the joint generating function series `twoTypeGenFun P x y t` on the
open polydisc $\{|x| < 1,\, |y| < 1\}$ whenever `|P m n t| ≤ 1` for all $m, n \in \mathbb{N}$. -/
theorem summable_twoTypeGenFun_terms_of_bdd (P : ℕ → ℕ → ℝ → ℝ) {x y t : ℝ}
    (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
  refine summable_prod_of_bound (fun m n ↦ x ^ m * y ^ n * P m n t)
    (abs_nonneg x) hx (abs_nonneg y) hy (C := 1) fun m n ↦ ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ 1 * ((m : ℝ) + (n : ℝ) + 1) := by linarith
  calc |x| ^ m * |y| ^ n * |P m n t|
      ≤ |x| ^ m * |y| ^ n * 1 := by gcongr; exact hbdd m n
    _ = 1 * (|x| ^ m * |y| ^ n) := by ring
    _ ≤ (1 * ((m : ℝ) + (n : ℝ) + 1)) * (|x| ^ m * |y| ^ n) := by gcongr
    _ = 1 * ((m : ℝ) + (n : ℝ) + 1) * |x| ^ m * |y| ^ n := by ring

private lemma abs_twoTypeMasterRhs_le (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hbdd : ∀ m n : ℕ, ∀ t : ℝ, 0 ≤ t → |P m n t| ≤ 1)
    (m n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    |twoTypeMasterRhs r γ β P m n τ| ≤
      (4 * |r| + 2 * |γ| + 2 * |β| + 2) * ((m : ℝ) + (n : ℝ) + 1) := by
  rw [twoTypeMasterRhs_def]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : |if m = 0 then (0 : ℝ) else (r * ((m : ℝ) - 1) + β) * P (m - 1) n τ| ≤
      |r| * (m : ℝ) + |β| := by
    split_ifs with hm
    · simp only [abs_zero]; positivity
    · rw [abs_mul]
      have hm1 : |(m : ℝ) - 1| ≤ (m : ℝ) := by
        have hm_pos : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hcoeff : |r * ((m : ℝ) - 1) + β| ≤ |r| * (m : ℝ) + |β| := by
        calc |r * ((m : ℝ) - 1) + β|
            ≤ |r * ((m : ℝ) - 1)| + |β| := abs_add_le _ _
          _ = |r| * |(m : ℝ) - 1| + |β| := by rw [abs_mul]
          _ ≤ |r| * (m : ℝ) + |β| := by gcongr
      calc |r * ((m : ℝ) - 1) + β| * |P (m - 1) n τ|
          ≤ (|r| * (m : ℝ) + |β|) * 1 :=
            mul_le_mul hcoeff (hbdd (m - 1) n τ hτ) (abs_nonneg _) (by positivity)
        _ = |r| * (m : ℝ) + |β| := mul_one _
  have h2 : |if n < 2 then (0 : ℝ) else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) τ| ≤
      |r| * ((m : ℝ) + 1) := by
    split_ifs with hn
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      calc |r| * ((m : ℝ) + 1) * |P (m + 1) (n - 2) τ|
          ≤ |r| * ((m : ℝ) + 1) * 1 := by
            gcongr; exact hbdd (m + 1) (n - 2) τ hτ
        _ = |r| * ((m : ℝ) + 1) := mul_one _
  have h3 : |if n = 0 then (0 : ℝ) else (1 - 2 * r) * (m : ℝ) * P m (n - 1) τ| ≤
      (1 + 2 * |r|) * (m : ℝ) := by
    split_ifs with hn
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_mul, abs_of_nonneg hm_nonneg]
      have h12r : |1 - 2 * r| ≤ 1 + 2 * |r| := by
        simpa [abs_mul] using abs_sub (1 : ℝ) (2 * r)
      calc |1 - 2 * r| * (m : ℝ) * |P m (n - 1) τ|
          ≤ (1 + 2 * |r|) * (m : ℝ) * 1 := by
            gcongr; exact hbdd m (n - 1) τ hτ
        _ = (1 + 2 * |r|) * (m : ℝ) := mul_one _
  have h4 : |γ * ((n : ℝ) + 1) * P m (n + 1) τ| ≤ |γ| * ((n : ℝ) + 1) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    calc |γ| * ((n : ℝ) + 1) * |P m (n + 1) τ|
        ≤ |γ| * ((n : ℝ) + 1) * 1 := by
          gcongr; exact hbdd m (n + 1) τ hτ
      _ = |γ| * ((n : ℝ) + 1) := mul_one _
  have h5 : |((m : ℝ) + γ * (n : ℝ) + β) * P m n τ| ≤
      (m : ℝ) + |γ| * (n : ℝ) + |β| := by
    rw [abs_mul]
    have hab : |(m : ℝ) + γ * (n : ℝ) + β| ≤ (m : ℝ) + |γ| * (n : ℝ) + |β| := by
      calc |(m : ℝ) + γ * (n : ℝ) + β|
          ≤ |(m : ℝ) + γ * (n : ℝ)| + |β| := abs_add_le _ _
        _ ≤ |(m : ℝ)| + |γ * (n : ℝ)| + |β| := add_le_add (abs_add_le _ _) le_rfl
        _ = (m : ℝ) + |γ| * (n : ℝ) + |β| := by
            rw [abs_of_nonneg hm_nonneg, abs_mul, abs_of_nonneg hn_nonneg]
    calc |(m : ℝ) + γ * (n : ℝ) + β| * |P m n τ|
        ≤ ((m : ℝ) + |γ| * (n : ℝ) + |β|) * 1 :=
          mul_le_mul hab (hbdd m n τ hτ) (abs_nonneg _) (by positivity)
      _ = (m : ℝ) + |γ| * (n : ℝ) + |β| := mul_one _
  have htri1 : |(if m = 0 then (0 : ℝ) else (r * ((m : ℝ) - 1) + β) * P (m - 1) n τ) +
        (if n < 2 then (0 : ℝ) else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) τ)| ≤
      (|r| * (m : ℝ) + |β|) + |r| * ((m : ℝ) + 1) :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  have htri2 : |((if m = 0 then (0 : ℝ) else (r * ((m : ℝ) - 1) + β) * P (m - 1) n τ) +
          (if n < 2 then (0 : ℝ) else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) τ)) +
        (if n = 0 then (0 : ℝ) else (1 - 2 * r) * (m : ℝ) * P m (n - 1) τ)| ≤
      (|r| * (m : ℝ) + |β|) + |r| * ((m : ℝ) + 1) + (1 + 2 * |r|) * (m : ℝ) :=
    (abs_add_le _ _).trans (add_le_add htri1 h3)
  have htri3 : |(((if m = 0 then (0 : ℝ) else (r * ((m : ℝ) - 1) + β) * P (m - 1) n τ) +
          (if n < 2 then (0 : ℝ) else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) τ)) +
        (if n = 0 then (0 : ℝ) else (1 - 2 * r) * (m : ℝ) * P m (n - 1) τ)) +
        γ * ((n : ℝ) + 1) * P m (n + 1) τ| ≤
      (|r| * (m : ℝ) + |β|) + |r| * ((m : ℝ) + 1) + (1 + 2 * |r|) * (m : ℝ) +
        |γ| * ((n : ℝ) + 1) :=
    (abs_add_le _ _).trans (add_le_add htri2 h4)
  have htri : |((((if m = 0 then (0 : ℝ) else (r * ((m : ℝ) - 1) + β) * P (m - 1) n τ) +
          (if n < 2 then (0 : ℝ) else r * ((m : ℝ) + 1) * P (m + 1) (n - 2) τ)) +
        (if n = 0 then (0 : ℝ) else (1 - 2 * r) * (m : ℝ) * P m (n - 1) τ)) +
        γ * ((n : ℝ) + 1) * P m (n + 1) τ) -
        ((m : ℝ) + γ * (n : ℝ) + β) * P m n τ| ≤
      (|r| * (m : ℝ) + |β|) + |r| * ((m : ℝ) + 1) + (1 + 2 * |r|) * (m : ℝ) +
        |γ| * ((n : ℝ) + 1) + ((m : ℝ) + |γ| * (n : ℝ) + |β|) :=
    (abs_sub _ _).trans (add_le_add htri3 h5)
  refine htri.trans ?_
  have hr_nonneg : (0 : ℝ) ≤ |r| := abs_nonneg r
  have hγ_nonneg : (0 : ℝ) ≤ |γ| := abs_nonneg γ
  have hβ_nonneg : (0 : ℝ) ≤ |β| := abs_nonneg β
  nlinarith

private lemma hasDerivAt_twoTypeGenFun_t (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hsol : IsTwoTypeBranchingSol r γ β P)
    (hbdd : ∀ m n : ℕ, ∀ t : ℝ, 0 ≤ t → |P m n t| ≤ 1)
    {x y t : ℝ} (hx : |x| < 1) (hy : |y| < 1) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ twoTypeGenFun P x y τ)
      (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 t) t := by
  have hsol' := (isTwoTypeBranchingSol_def r γ β P).mp hsol
  have hu : Summable (fun p : ℕ × ℕ ↦
      (4 * |r| + 2 * |γ| + 2 * |β| + 2) * ((p.1 : ℝ) + (p.2 : ℝ) + 1) *
        |x| ^ p.1 * |y| ^ p.2) :=
    summable_prod_of_bound (fun m n ↦
      (4 * |r| + 2 * |γ| + 2 * |β| + 2) * ((m : ℝ) + (n : ℝ) + 1) * |x| ^ m * |y| ^ n)
      (abs_nonneg x) hx (abs_nonneg y) hy
      (C := 4 * |r| + 2 * |γ| + 2 * |β| + 2) fun m n ↦
        (abs_of_nonneg (by positivity)).le
  have hfun : (fun τ : ℝ ↦ twoTypeGenFun P x y τ) =
      fun τ : ℝ ↦ ∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * P p.1 p.2 τ := by
    ext τ
    exact twoTypeGenFun_def P x y τ
  rw [hfun]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (τ : ℝ) ↦ x ^ p.1 * y ^ p.2 * P p.1 p.2 τ)
    (g' := fun (p : ℕ × ℕ) (τ : ℝ) ↦ x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 τ)
    hu isOpen_Ioi isPreconnected_Ioi (fun p τ hτ ↦ ?_) (fun p τ hτ ↦ ?_) (Set.mem_Ioi.mpr ht)
    (summable_twoTypeGenFun_terms_of_bdd P (fun m n ↦ hbdd m n t ht.le) hx hy)
    (Set.mem_Ioi.mpr ht)
  · have hτ_pos : 0 < τ := Set.mem_Ioi.mp hτ
    have hnhds : Set.Ici (0 : ℝ) ∈ nhds τ :=
      Filter.mem_of_superset (Ioi_mem_nhds hτ_pos) Set.Ioi_subset_Ici_self
    have hd : HasDerivAt (P p.1 p.2) (twoTypeMasterRhs r γ β P p.1 p.2 τ) τ :=
      (hsol' p.1 p.2 τ hτ_pos.le).hasDerivAt hnhds
    exact hd.const_mul (x ^ p.1 * y ^ p.2)
  · have hτ_pos : 0 < τ := Set.mem_Ioi.mp hτ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    have hmaster := abs_twoTypeMasterRhs_le r γ β P hbdd p.1 p.2 hτ_pos.le
    calc |x| ^ p.1 * |y| ^ p.2 * |twoTypeMasterRhs r γ β P p.1 p.2 τ|
        ≤ |x| ^ p.1 * |y| ^ p.2 *
            ((4 * |r| + 2 * |γ| + 2 * |β| + 2) * ((p.1 : ℝ) + (p.2 : ℝ) + 1)) := by
          gcongr
      _ = (4 * |r| + 2 * |γ| + 2 * |β| + 2) * ((p.1 : ℝ) + (p.2 : ℝ) + 1) *
            |x| ^ p.1 * |y| ^ p.2 := by ring

/-- Termwise partial derivative of `twoTypeGenFun P x y t` with respect to $x$ inside the open
polydisc $\{|x| < 1,\, |y| < 1\}$ whenever `|P m n t| ≤ 1` for all $m, n \in \mathbb{N}$. -/
theorem hasDerivAt_twoTypeGenFun_x (P : ℕ → ℕ → ℝ → ℝ) {x y t : ℝ}
    (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    HasDerivAt (fun ξ : ℝ ↦ twoTypeGenFun P ξ y t)
      (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) x := by
  let R : ℝ := (|x| + 1) / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hxR : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp [R]; linarith
  have hu : Summable (fun p : ℕ × ℕ ↦
      (1 / R) * ((p.1 : ℝ) + (p.2 : ℝ) + 1) * R ^ p.1 * |y| ^ p.2) :=
    summable_prod_of_bound (fun m n ↦
      (1 / R) * ((m : ℝ) + (n : ℝ) + 1) * R ^ m * |y| ^ n)
      hR_pos.le hR_lt (abs_nonneg y) hy (C := 1 / R) fun m n ↦
        (abs_of_nonneg (by positivity)).le
  have hfun : (fun ξ : ℝ ↦ twoTypeGenFun P ξ y t) =
      fun ξ : ℝ ↦ ∑' p : ℕ × ℕ, ξ ^ p.1 * y ^ p.2 * P p.1 p.2 t := by
    ext ξ
    exact twoTypeGenFun_def P ξ y t
  rw [hfun]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (ξ : ℝ) ↦ ξ ^ p.1 * y ^ p.2 * P p.1 p.2 t)
    (g' := fun (p : ℕ × ℕ) (ξ : ℝ) ↦ (p.1 : ℝ) * ξ ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun p ξ _ ↦ ?_) (fun p ξ hξ ↦ ?_) hxR
    (summable_twoTypeGenFun_terms_of_bdd P hbdd hx hy) hxR
  · have hp : HasDerivAt (fun z : ℝ ↦ z ^ p.1) ((p.1 : ℝ) * ξ ^ (p.1 - 1)) ξ :=
      hasDerivAt_pow p.1 ξ
    refine ((hp.mul_const (y ^ p.2)).mul_const (P p.1 p.2 t)).congr_deriv ?_
    ring
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hξ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p.1),
      abs_pow, abs_pow]
    cases h1 : p.1 with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      positivity
    | succ k =>
      have hle : |ξ| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg ξ) hξ.le k
      have hk1 : (k + 1 : ℕ) - 1 = k := rfl
      rw [hk1]
      have hR_eq : (1 / R) * R ^ (k + 1) = R ^ k := by
        rw [pow_succ']
        field_simp [hR_pos.ne']
      calc ((k + 1 : ℕ) : ℝ) * |ξ| ^ k * |y| ^ p.2 * |P (k + 1) p.2 t|
          ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * |y| ^ p.2 * 1 := by
            gcongr; exact hbdd (k + 1) p.2
        _ = (1 / R) * ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |y| ^ p.2 := by
            rw [← hR_eq]; ring
        _ ≤ (1 / R) * (((k + 1 : ℕ) : ℝ) + (p.2 : ℝ) + 1) * R ^ (k + 1) * |y| ^ p.2 := by
            have hn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
            gcongr
            linarith

/-- Termwise partial derivative of `twoTypeGenFun P x y t` with respect to $y$ inside the open
polydisc $\{|x| < 1,\, |y| < 1\}$ whenever `|P m n t| ≤ 1` for all $m, n \in \mathbb{N}$. -/
theorem hasDerivAt_twoTypeGenFun_y (P : ℕ → ℕ → ℝ → ℝ) {x y t : ℝ}
    (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    HasDerivAt (fun η : ℝ ↦ twoTypeGenFun P x η t)
      (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) y := by
  let R : ℝ := (|y| + 1) / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hyR : y ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp [R]; linarith
  have hu : Summable (fun p : ℕ × ℕ ↦
      (1 / R) * ((p.1 : ℝ) + (p.2 : ℝ) + 1) * |x| ^ p.1 * R ^ p.2) :=
    summable_prod_of_bound (fun m n ↦
      (1 / R) * ((m : ℝ) + (n : ℝ) + 1) * |x| ^ m * R ^ n)
      (abs_nonneg x) hx hR_pos.le hR_lt (C := 1 / R) fun m n ↦
        (abs_of_nonneg (by positivity)).le
  have hfun : (fun η : ℝ ↦ twoTypeGenFun P x η t) =
      fun η : ℝ ↦ ∑' p : ℕ × ℕ, x ^ p.1 * η ^ p.2 * P p.1 p.2 t := by
    ext η
    exact twoTypeGenFun_def P x η t
  rw [hfun]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (η : ℝ) ↦ x ^ p.1 * η ^ p.2 * P p.1 p.2 t)
    (g' := fun (p : ℕ × ℕ) (η : ℝ) ↦ (p.2 : ℝ) * x ^ p.1 * η ^ (p.2 - 1) * P p.1 p.2 t)
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun p η _ ↦ ?_) (fun p η hη ↦ ?_) hyR
    (summable_twoTypeGenFun_terms_of_bdd P hbdd hx hy) hyR
  · have hp : HasDerivAt (fun z : ℝ ↦ z ^ p.2) ((p.2 : ℝ) * η ^ (p.2 - 1)) η :=
      hasDerivAt_pow p.2 η
    refine (((hp.const_mul (x ^ p.1)).mul_const (P p.1 p.2 t))).congr_deriv ?_
    ring
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p.2),
      abs_pow, abs_pow]
    cases h2 : p.2 with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      positivity
    | succ k =>
      have hle : |η| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg η) hη.le k
      have hk1 : (k + 1 : ℕ) - 1 = k := rfl
      rw [hk1]
      have hR_eq : (1 / R) * R ^ (k + 1) = R ^ k := by
        rw [pow_succ']
        field_simp [hR_pos.ne']
      calc (k + 1 : ℕ) * |x| ^ p.1 * |η| ^ k * |P p.1 (k + 1) t|
          ≤ (k + 1 : ℕ) * |x| ^ p.1 * R ^ k * 1 := by
            gcongr; exact hbdd p.1 (k + 1)
        _ = (1 / R) * ((k + 1 : ℕ) : ℝ) * |x| ^ p.1 * R ^ (k + 1) := by
            rw [← hR_eq]; ring
        _ ≤ (1 / R) * ((p.1 : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) * |x| ^ p.1 * R ^ (k + 1) := by
            have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
            gcongr
            linarith

/-! ### 2. Characteristic Bridges and Uniqueness -/

/-- Generating function PDE `\eqref{P-eq}` (`main.tex:514`) for `twoTypeSpecialGenFun β` on the
positivity domain $1 + \frac{t}{4}(2 - x - y) > 0$. -/
theorem isTwoTypeGenFunPDE_twoTypeSpecialGenFun (β : ℝ) :
    IsTwoTypeGenFunPDE (1 / 4) 1 β
      {p : ℝ × ℝ × ℝ | 0 < 1 + (p.2.2 / 4) * (2 - p.1 - p.2.1)}
      (twoTypeSpecialGenFun β) := by
  rw [isTwoTypeGenFunPDE_def]
  intro p hp
  exact twoTypeSpecialGenFun_pde hp

/-- Verification of the characteristic ODEs `\eqref{char}` (`main.tex:522-527`) for the
special Riccati characteristic `(characteristicSpecialX X Y T, fun t ↦ 1 + (Y - 1) * exp (t - T))`
at $r = 1/4$ and $\gamma = 1$. -/
theorem isTwoTypeCharacteristic_special (X Y T : ℝ) :
    let I : Set ℝ := {t : ℝ | (T - t) / 4 + 1 / (2 - X - Y) ≠ 0}
    IsTwoTypeCharacteristic (1 / 4) 1 I (characteristicSpecialX X Y T)
      (fun t ↦ 1 + (Y - 1) * Real.exp (t - T)) := by
  intro I
  rw [isTwoTypeCharacteristic_def]
  intro t ht
  have hden : (T - t) / 4 + 1 / (2 - X - Y) ≠ 0 := ht
  refine ⟨?_, ?_⟩
  · have hd1 : HasDerivAt (fun τ : ℝ ↦ 1 + (1 - Y) * Real.exp (τ - T))
        ((1 - Y) * Real.exp (t - T)) t := by
      have hd : HasDerivAt (fun τ : ℝ ↦ τ - T) 1 t := (hasDerivAt_id' t).sub_const T
      simpa using ((hd.exp).const_mul (1 - Y)).const_add 1
    have hd2 : HasDerivAt (fun τ : ℝ ↦ 1 / ((T - τ) / 4 + 1 / (2 - X - Y)))
        ((1 / 4) / ((T - t) / 4 + 1 / (2 - X - Y)) ^ 2) t := by
      have hd_aff : HasDerivAt (fun τ : ℝ ↦ (T - τ) / 4 + 1 / (2 - X - Y)) (-1 / 4) t := by
        have hd_sub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t :=
          ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).congr_deriv (by ring)
        simpa using (hd_sub.div_const 4).add_const (1 / (2 - X - Y)) |>.congr_deriv (by ring)
      exact ((hasDerivAt_const t (1 : ℝ)).fun_div hd_aff hden).congr_deriv (by ring)
    have hfun : characteristicSpecialX X Y T = fun τ : ℝ ↦
        (1 + (1 - Y) * Real.exp (τ - T)) - 1 / ((T - τ) / 4 + 1 / (2 - X - Y)) := by
      ext τ
      exact characteristicSpecialX_def X Y T τ
    rw [hfun]
    refine (hd1.sub hd2).congr_deriv ?_
    rw [twoTypeU_def]
    dsimp only
    have hsub : (1 + (1 - Y) * Real.exp (t - T) - 1 / ((T - t) / 4 + 1 / (2 - X - Y))) -
        (1 + (Y - 1) * Real.exp (t - T)) =
        2 * (1 - Y) * Real.exp (t - T) - 1 / ((T - t) / 4 + 1 / (2 - X - Y)) := by
      ring
    rw [hsub]
    generalize ((T - t) / 4 + 1 / (2 - X - Y)) = d at hden ⊢
    generalize Real.exp (t - T) = E
    field_simp [hden]
    ring
  · have hd : HasDerivAt (fun τ : ℝ ↦ τ - T) 1 t := (hasDerivAt_id' t).sub_const T
    have hy : HasDerivAt (fun τ : ℝ ↦ 1 + (Y - 1) * Real.exp (τ - T))
        ((Y - 1) * Real.exp (t - T)) t := by
      simpa using ((hd.exp).const_mul (Y - 1)).const_add 1
    refine hy.congr_deriv ?_
    rw [twoTypeV_def]
    ring

/-- Differentiation along a characteristic (`main.tex:531-534`): if $\mathcal{G}$ solves
`\eqref{P-eq}` on $D$ and $(x, y)$ solves `\eqref{char}` on $I$, then
$$\frac{d}{dt}\,\mathcal{G}(x(t), y(t), t) = \beta(x(t) - 1)\,\mathcal{G}(x(t), y(t), t).$$ -/
theorem hasDerivAt_comp_twoTypeCharacteristic {r γ β : ℝ} {D : Set (ℝ × ℝ × ℝ)} {I : Set ℝ}
    {𝒢 : ℝ → ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (hpde : IsTwoTypeGenFunPDE r γ β D 𝒢)
    (hchar : IsTwoTypeCharacteristic r γ I x y)
    {t : ℝ} (ht : t ∈ I) (htD : (x t, y t, t) ∈ D)
    {g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (hdiff : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 𝒢 q.1 q.2.1 q.2.2) g' (x t, y t, t)) :
    HasDerivAt (fun τ ↦ 𝒢 (x τ) (y τ) τ)
      (twoTypeW β (x t) * 𝒢 (x t) (y t) t) t := by
  have hchar_t := (isTwoTypeCharacteristic_def r γ I x y).mp hchar t ht
  have hpde_t := (isTwoTypeGenFunPDE_def r γ β D 𝒢).mp hpde (x t, y t, t) htD
  have hpath : HasFDerivAt (fun τ : ℝ ↦ (x τ, y τ, τ))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (twoTypeU r (x t) (y t))
        |>.prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (twoTypeV γ (y t))
          |>.prod (ContinuousLinearMap.id ℝ ℝ))) t :=
    (hchar_t.1.hasFDerivAt).prodMk ((hchar_t.2.hasFDerivAt).prodMk (hasFDerivAt_id t))
  have hcomp := hdiff.comp t hpath
  have hcomp_deriv : HasDerivAt (fun τ : ℝ ↦ 𝒢 (x τ) (y τ) τ)
      ((g' ∘SL ((ContinuousLinearMap.id ℝ ℝ).smulRight (twoTypeU r (x t) (y t))
        |>.prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (twoTypeV γ (y t))
          |>.prod (ContinuousLinearMap.id ℝ ℝ)))) 1) t :=
    hcomp.hasDerivAt
  have hx_part : HasDerivAt (fun ξ : ℝ ↦ 𝒢 ξ (y t) t) (g' (1, 0, 0)) (x t) := by
    have hp : HasFDerivAt (fun ξ : ℝ ↦ (ξ, y t, t))
        ((ContinuousLinearMap.id ℝ ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) (x t) :=
      (hasFDerivAt_id (x t)).prodMk
        ((hasFDerivAt_const (y t) (x t)).prodMk (hasFDerivAt_const t (x t)))
    exact (hdiff.comp (x t) hp).hasDerivAt
  have hy_part : HasDerivAt (fun η : ℝ ↦ 𝒢 (x t) η t) (g' (0, 1, 0)) (y t) := by
    have hp : HasFDerivAt (fun η : ℝ ↦ (x t, η, t))
        ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) (y t) :=
      (hasFDerivAt_const (x t) (y t)).prodMk
        ((hasFDerivAt_id (y t)).prodMk (hasFDerivAt_const t (y t)))
    exact (hdiff.comp (y t) hp).hasDerivAt
  have ht_part : HasDerivAt (fun τ : ℝ ↦ 𝒢 (x t) (y t) τ) (g' (0, 0, 1)) t := by
    have hp : HasFDerivAt (fun τ : ℝ ↦ (x t, y t, τ))
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) t :=
      (hasFDerivAt_const (x t) t).prodMk ((hasFDerivAt_const (y t) t).prodMk (hasFDerivAt_id t))
    exact (hdiff.comp t hp).hasDerivAt
  refine hcomp_deriv.congr_deriv ?_
  have hvec : (twoTypeU r (x t) (y t), twoTypeV γ (y t), (1 : ℝ)) =
      twoTypeU r (x t) (y t) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      twoTypeV γ (y t) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul]
  rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [← hx_part.deriv, ← hy_part.deriv, ← ht_part.deriv]
  linarith [hpde_t]

/-- Exponential solution along characteristics `\eqref{P-sol}` (`main.tex:537`): if $\mathcal{G}$
solves `\eqref{P-eq}` on $D$ and $(x, y)$ is a characteristic on $[0, T]$ with
$(x(t), y(t), t) \in D$ and $\mathcal{G}(x(0), y(0), 0) = 1$, then
$$\mathcal{G}(x(T), y(T), T) = \exp\!\left(\beta \int_0^T (x(\tau) - 1)\,d\tau\right).$$ -/
theorem twoTypeGenFun_eq_exp_integral_of_pde {r γ β T : ℝ} (hT : 0 ≤ T)
    {D : Set (ℝ × ℝ × ℝ)} {𝒢 : ℝ → ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (hpde : IsTwoTypeGenFunPDE r γ β D 𝒢)
    (hchar : IsTwoTypeCharacteristic r γ (Set.Icc 0 T) x y)
    (hD : ∀ t ∈ Set.Icc 0 T, (x t, y t, t) ∈ D)
    (hdiff : ∀ t ∈ Set.Icc 0 T,
      ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 𝒢 q.1 q.2.1 q.2.2) g' (x t, y t, t))
    (h0 : 𝒢 (x 0) (y 0) 0 = 1) :
    𝒢 (x T) (y T) T = Real.exp (β * ∫ τ in (0 : ℝ)..T, (x τ - 1)) := by
  have hchar' := (isTwoTypeCharacteristic_def r γ (Set.Icc 0 T) x y).mp hchar
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hchar' t ht).1.continuousAt.continuousWithinAt
  have hf_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ 𝒢 (x τ) (y τ) τ)
        (twoTypeW β (x t) * 𝒢 (x t) (y t) t) t := by
    intro t ht
    obtain ⟨g', hg'⟩ := hdiff t ht
    exact hasDerivAt_comp_twoTypeCharacteristic hpde hchar ht (hD t ht) hg'
  exact twoTypeGenFun_characteristic_sol (f := fun τ ↦ 𝒢 (x τ) (y τ) τ) hT hx_cont h0 hf_ode

/-- Uniqueness along the special Riccati characteristic (`main.tex:676-683`): any differentiable
solution $\mathcal{G}$ of `\eqref{P-eq}` with $r = 1/4, \gamma = 1$ satisfying the initial
condition $\mathcal{G}(x(0), y(0), 0) = 1$ along `(characteristicSpecialX X Y T,
fun τ ↦ 1 + (Y - 1) * exp (τ - T))` agrees with `twoTypeSpecialGenFun β X Y T` at $(X, Y, T)$
whenever $T \ge 0$, $2 - X - Y \ne 0$, and $1 + \frac{T}{4}(2 - X - Y) > 0$. -/
theorem twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde {β X Y T : ℝ} (hT : 0 ≤ T)
    (hXY : 2 - X - Y ≠ 0) (hpos : 0 < 1 + (T / 4) * (2 - X - Y))
    {D : Set (ℝ × ℝ × ℝ)} {𝒢 : ℝ → ℝ → ℝ → ℝ}
    (hpde : IsTwoTypeGenFunPDE (1 / 4) 1 β D 𝒢)
    (hD : ∀ t ∈ Set.Icc 0 T,
      (characteristicSpecialX X Y T t, 1 + (Y - 1) * Real.exp (t - T), t) ∈ D)
    (hdiff : ∀ t ∈ Set.Icc 0 T,
      ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 𝒢 q.1 q.2.1 q.2.2) g'
          (characteristicSpecialX X Y T t, 1 + (Y - 1) * Real.exp (t - T), t))
    (h0 : 𝒢 (characteristicSpecialX X Y T 0) (1 + (Y - 1) * Real.exp (-T)) 0 = 1) :
    𝒢 X Y T = twoTypeSpecialGenFun β X Y T := by
  let x : ℝ → ℝ := characteristicSpecialX X Y T
  let y : ℝ → ℝ := fun τ ↦ 1 + (Y - 1) * Real.exp (τ - T)
  have hchar_all := isTwoTypeCharacteristic_special X Y T
  have hchar' := (isTwoTypeCharacteristic_def (1 / 4) 1
    {t : ℝ | (T - t) / 4 + 1 / (2 - X - Y) ≠ 0} x y).mp hchar_all
  have hden : ∀ t ∈ Set.Icc 0 T, (T - t) / 4 + 1 / (2 - X - Y) ≠ 0 := by
    intro t ht hzero
    have haff : 0 < 1 + ((T - t) / 4) * (2 - X - Y) := by
      rcases le_total 0 (2 - X - Y) with hge | hle
      · have : 0 ≤ ((T - t) / 4) * (2 - X - Y) := by
          have : 0 ≤ T - t := sub_nonneg.mpr ht.2
          positivity
        linarith
      · have : (T / 4) * (2 - X - Y) ≤ ((T - t) / 4) * (2 - X - Y) := by
          nlinarith [ht.1]
        linarith
    have hmul := congr_arg (fun w : ℝ ↦ 4 * (2 - X - Y) * w) hzero
    field_simp [hXY] at hmul
    linarith
  have hchar : IsTwoTypeCharacteristic (1 / 4) 1 (Set.Icc 0 T) x y := by
    rw [isTwoTypeCharacteristic_def]
    intro t ht
    exact hchar' t (hden t ht)
  have hint := twoTypeGenFun_eq_exp_integral_of_pde hT hpde hchar hD hdiff
    (by simpa [x, y] using h0)
  have hxT : x T = X := characteristicSpecialX_terminal hXY
  have hyT : y T = Y := by simp [y]
  rw [hxT, hyT] at hint
  rw [hint, exp_beta_integral_characteristicSpecialX hT hXY hpos, twoTypeSpecialGenFun_def]

/-- Uniqueness along the diagonal characteristic $X + Y = 2$ (`main.tex:676-683`): any
differentiable solution $\mathcal{G}$ of `\eqref{P-eq}` with $r = 1/4, \gamma = 1$ satisfying
$\mathcal{G}(x(0), y(0), 0) = 1$ along the linear characteristic
$x(t) = 1 + (1 - Y)e^{t - T},\; y(t) = 1 + (Y - 1)e^{t - T}$ agrees with
`twoTypeSpecialGenFun β X Y T` at $(X, Y, T)$ whenever $T \ge 0$ and $X + Y = 2$. -/
theorem twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde_of_add_eq_two {β X Y T : ℝ} (hT : 0 ≤ T)
    (hXY : X + Y = 2) {D : Set (ℝ × ℝ × ℝ)} {𝒢 : ℝ → ℝ → ℝ → ℝ}
    (hpde : IsTwoTypeGenFunPDE (1 / 4) 1 β D 𝒢)
    (hD : ∀ t ∈ Set.Icc 0 T,
      (1 + (1 - Y) * Real.exp (t - T), 1 + (Y - 1) * Real.exp (t - T), t) ∈ D)
    (hdiff : ∀ t ∈ Set.Icc 0 T,
      ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 𝒢 q.1 q.2.1 q.2.2) g'
          (1 + (1 - Y) * Real.exp (t - T), 1 + (Y - 1) * Real.exp (t - T), t))
    (h0 : 𝒢 (1 + (1 - Y) * Real.exp (-T)) (1 + (Y - 1) * Real.exp (-T)) 0 = 1) :
    𝒢 X Y T = twoTypeSpecialGenFun β X Y T := by
  let x : ℝ → ℝ := fun τ ↦ 1 + (1 - Y) * Real.exp (τ - T)
  let y : ℝ → ℝ := fun τ ↦ 1 + (Y - 1) * Real.exp (τ - T)
  have hchar : IsTwoTypeCharacteristic (1 / 4) 1 (Set.Icc 0 T) x y := by
    rw [isTwoTypeCharacteristic_def]
    intro t _
    have hd : HasDerivAt (fun τ : ℝ ↦ τ - T) 1 t := (hasDerivAt_id' t).sub_const T
    refine ⟨?_, ?_⟩
    · have hx_deriv : HasDerivAt x ((1 - Y) * Real.exp (t - T)) t := by
        simpa [x] using ((hd.exp).const_mul (1 - Y)).const_add 1
      refine hx_deriv.congr_deriv ?_
      rw [twoTypeU_def]
      dsimp only [x, y]
      ring
    · have hy_deriv : HasDerivAt y ((Y - 1) * Real.exp (t - T)) t := by
        simpa [y] using ((hd.exp).const_mul (Y - 1)).const_add 1
      refine hy_deriv.congr_deriv ?_
      rw [twoTypeV_def]
      dsimp only [y]
      ring
  have hint := twoTypeGenFun_eq_exp_integral_of_pde hT hpde hchar hD hdiff
    (by simpa [x, y] using h0)
  have hxT : x T = X := by
    dsimp [x]
    simp only [sub_self, Real.exp_zero, mul_one]
    linarith [hXY]
  have hyT : y T = Y := by
    dsimp [y]
    simp only [sub_self, Real.exp_zero, mul_one]
    ring
  rw [hxT, hyT] at hint
  let F : ℝ → ℝ := fun τ ↦ (1 - Y) * Real.exp (τ - T)
  have hF_deriv : ∀ τ ∈ Set.uIcc 0 T, HasDerivAt F (x τ - 1) τ := by
    intro τ _
    have hd : HasDerivAt (fun u : ℝ ↦ u - T) 1 τ := (hasDerivAt_id' τ).sub_const T
    have hF : HasDerivAt F ((1 - Y) * Real.exp (τ - T)) τ := by
      simpa [F] using (hd.exp).const_mul (1 - Y)
    refine hF.congr_deriv ?_
    dsimp [x]
    ring
  have hint_integrable : IntervalIntegrable (fun τ : ℝ ↦ x τ - 1) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable fun τ _ ↦ ?_
    have hcont : Continuous (fun u : ℝ ↦ x u - 1) :=
      (continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const)))).sub
        continuous_const
    exact hcont.continuousAt.continuousWithinAt
  have hint_eq : (∫ τ in (0 : ℝ)..T, (x τ - 1)) = (1 - Y) * (1 - Real.exp (-T)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_integrable]
    dsimp [F]
    simp only [sub_self, Real.exp_zero, mul_one, zero_sub]
    ring
  rw [hint, hint_eq, twoTypeSpecialGenFun_def]
  have h2XY : 2 - X - Y = 0 := by linarith [hXY]
  rw [h2XY, mul_zero, add_zero, Real.one_rpow, div_one]
  congr 1
  ring

/-- Fréchet differentiability of `twoTypeSpecialGenFun β` on the open positivity domain
$\{(x, y, t) \in \mathbb{R}^3 \mid 1 + \frac{t}{4}(2 - x - y) > 0\}$. -/
theorem hasFDerivAt_twoTypeSpecialGenFun (β : ℝ) {q : ℝ × ℝ × ℝ}
    (hq : 0 < 1 + (q.2.2 / 4) * (2 - q.1 - q.2.1)) :
    ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ twoTypeSpecialGenFun β p.1 p.2.1 p.2.2) g' q := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ twoTypeSpecialGenFun β p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦
        Real.exp (β * (1 - Real.exp (-p.2.2)) * (1 - p.2.1)) /
          (1 + (p.2.2 / 4) * (2 - p.1 - p.2.1)) ^ (4 * β) := by
    ext p
    exact twoTypeSpecialGenFun_def β p.1 p.2.1 p.2.2
  rw [hfun]
  let hx := (hasFDerivAt_id (𝕜 := ℝ) q).fst
  let hy := (hasFDerivAt_id (𝕜 := ℝ) q).snd.fst
  let ht := (hasFDerivAt_id (𝕜 := ℝ) q).snd.snd
  let hnum :=
    ((((hasFDerivAt_const (1 : ℝ) q).fun_sub ht.fun_neg.exp).const_mul β).fun_mul
      ((hasFDerivAt_const (1 : ℝ) q).fun_sub hy)).exp
  let hden_base :=
    (hasFDerivAt_const (1 : ℝ) q).fun_add
      ((ht.mul_const (4 : ℝ)⁻¹).fun_mul
        (((hasFDerivAt_const (2 : ℝ) q).fun_sub hx).fun_sub hy))
  have hden_pos : 0 < 1 + (q.2.2 * (4 : ℝ)⁻¹) * (2 - q.1 - q.2.1) := hq
  let hden := hden_base.rpow_const (p := 4 * β) (Or.inl hden_pos.ne')
  exact ⟨_, hnum.fun_mul
    ((hasFDerivAt_inv' (Real.rpow_pos_of_pos hden_pos (4 * β)).ne').comp q hden)⟩

/-- Domain-invariance instantiation of `twoTypeSpecialGenFun β` for the hypotheses of
`twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde` whenever $2 - X - Y \ne 0$ and
$1 + \frac{T}{4}(2 - X - Y) > 0$. -/
theorem isTwoTypeGenFunPDE_twoTypeSpecialGenFun_characteristic_hypotheses
    (β X Y T : ℝ) (hXY : 2 - X - Y ≠ 0) (hpos : 0 < 1 + (T / 4) * (2 - X - Y)) :
    let D : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < 1 + (p.2.2 / 4) * (2 - p.1 - p.2.1)}
    IsTwoTypeGenFunPDE (1 / 4) 1 β D (twoTypeSpecialGenFun β) ∧
      (∀ t ∈ Set.Icc 0 T,
        (characteristicSpecialX X Y T t, 1 + (Y - 1) * Real.exp (t - T), t) ∈ D) ∧
      (∀ t ∈ Set.Icc 0 T,
        ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ twoTypeSpecialGenFun β q.1 q.2.1 q.2.2) g'
            (characteristicSpecialX X Y T t, 1 + (Y - 1) * Real.exp (t - T), t)) ∧
      twoTypeSpecialGenFun β (characteristicSpecialX X Y T 0)
        (1 + (Y - 1) * Real.exp (-T)) 0 = 1 := by
  intro D
  have hmem : ∀ t ∈ Set.Icc 0 T,
      (characteristicSpecialX X Y T t, 1 + (Y - 1) * Real.exp (t - T), t) ∈ D := by
    intro t ht
    rw [Set.mem_ofPred_eq, characteristicSpecialX_def]
    have haff : 0 < 1 + ((T - t) / 4) * (2 - X - Y) := by
      rcases le_total 0 (2 - X - Y) with hge | hle
      · have : 0 ≤ ((T - t) / 4) * (2 - X - Y) := by
          have : 0 ≤ T - t := sub_nonneg.mpr ht.2
          positivity
        linarith
      · have : (T / 4) * (2 - X - Y) ≤ ((T - t) / 4) * (2 - X - Y) := by
          nlinarith [ht.1]
        linarith
    have hden_eq : (T - t) / 4 + 1 / (2 - X - Y) =
        (1 + ((T - t) / 4) * (2 - X - Y)) / (2 - X - Y) := by
      rw [add_div, mul_div_cancel_right₀ _ hXY, add_comm]
    have hsub : 2 - (1 + (1 - Y) * Real.exp (t - T) -
        1 / ((T - t) / 4 + 1 / (2 - X - Y))) - (1 + (Y - 1) * Real.exp (t - T)) =
        (2 - X - Y) / (1 + ((T - t) / 4) * (2 - X - Y)) := by
      have h1 : 2 - (1 + (1 - Y) * Real.exp (t - T) -
          1 / ((T - t) / 4 + 1 / (2 - X - Y))) - (1 + (Y - 1) * Real.exp (t - T)) =
          1 / ((T - t) / 4 + 1 / (2 - X - Y)) := by
        ring
      rw [h1, hden_eq, one_div_div]
    have hid : 1 + (t / 4) * (2 -
        (1 + (1 - Y) * Real.exp (t - T) - 1 / ((T - t) / 4 + 1 / (2 - X - Y))) -
        (1 + (Y - 1) * Real.exp (t - T))) =
        (1 + (T / 4) * (2 - X - Y)) / (1 + ((T - t) / 4) * (2 - X - Y)) := by
      rw [hsub, mul_div_assoc', one_add_div haff.ne']
      congr 1
      ring
    rw [hid]
    exact div_pos hpos haff
  exact ⟨isTwoTypeGenFunPDE_twoTypeSpecialGenFun β, hmem,
    fun t ht ↦ hasFDerivAt_twoTypeSpecialGenFun β (hmem t ht),
    twoTypeSpecialGenFun_zero_time β (characteristicSpecialX X Y T 0)
      (1 + (Y - 1) * Real.exp (-T))⟩

/-- Domain-invariance instantiation of `twoTypeSpecialGenFun β` for the hypotheses of
`twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde_of_add_eq_two` for all
$\beta, Y, T \in \mathbb{R}$. -/
theorem isTwoTypeGenFunPDE_twoTypeSpecialGenFun_diag_hypotheses (β Y T : ℝ) :
    let D : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < 1 + (p.2.2 / 4) * (2 - p.1 - p.2.1)}
    IsTwoTypeGenFunPDE (1 / 4) 1 β D (twoTypeSpecialGenFun β) ∧
      (∀ t ∈ Set.Icc 0 T,
        (1 + (1 - Y) * Real.exp (t - T), 1 + (Y - 1) * Real.exp (t - T), t) ∈ D) ∧
      (∀ t ∈ Set.Icc 0 T,
        ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ twoTypeSpecialGenFun β q.1 q.2.1 q.2.2) g'
            (1 + (1 - Y) * Real.exp (t - T), 1 + (Y - 1) * Real.exp (t - T), t)) ∧
      twoTypeSpecialGenFun β (1 + (1 - Y) * Real.exp (-T))
        (1 + (Y - 1) * Real.exp (-T)) 0 = 1 := by
  intro D
  have hmem : ∀ t ∈ Set.Icc 0 T,
      (1 + (1 - Y) * Real.exp (t - T), 1 + (Y - 1) * Real.exp (t - T), t) ∈ D := by
    intro t _
    rw [Set.mem_ofPred_eq]
    have hid : 1 + (t / 4) * (2 - (1 + (1 - Y) * Real.exp (t - T)) -
        (1 + (Y - 1) * Real.exp (t - T))) = 1 := by
      ring
    rw [hid]
    exact zero_lt_one
  exact ⟨isTwoTypeGenFunPDE_twoTypeSpecialGenFun β, hmem,
    fun t ht ↦ hasFDerivAt_twoTypeSpecialGenFun β (hmem t ht),
    twoTypeSpecialGenFun_zero_time β (1 + (1 - Y) * Real.exp (-T))
      (1 + (Y - 1) * Real.exp (-T))⟩

/-- Concrete non-vacuity witness for `twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde` at
$(\beta, X, Y, T) = (1, 0, 0, 1)$ realized by `twoTypeSpecialGenFun 1`. -/
theorem twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde_witness :
    let D : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < 1 + (p.2.2 / 4) * (2 - p.1 - p.2.1)}
    (0 : ℝ) ≤ 1 ∧ 2 - (0 : ℝ) - 0 ≠ 0 ∧ 0 < 1 + ((1 : ℝ) / 4) * (2 - 0 - 0) ∧
      IsTwoTypeGenFunPDE (1 / 4) 1 1 D (twoTypeSpecialGenFun 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (characteristicSpecialX 0 0 1 t, 1 + ((0 : ℝ) - 1) * Real.exp (t - 1), t) ∈ D) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ twoTypeSpecialGenFun 1 q.1 q.2.1 q.2.2) g'
            (characteristicSpecialX 0 0 1 t, 1 + ((0 : ℝ) - 1) * Real.exp (t - 1), t)) ∧
      twoTypeSpecialGenFun 1 (characteristicSpecialX 0 0 1 0)
        (1 + ((0 : ℝ) - 1) * Real.exp (-1)) 0 = 1 := by
  have hT : (0 : ℝ) ≤ 1 := by norm_num
  have hXY : 2 - (0 : ℝ) - 0 ≠ 0 := by norm_num
  have hpos : 0 < 1 + ((1 : ℝ) / 4) * (2 - 0 - 0) := by norm_num
  dsimp only
  exact ⟨hT, hXY, hpos,
    isTwoTypeGenFunPDE_twoTypeSpecialGenFun_characteristic_hypotheses 1 0 0 1 hXY hpos⟩

/-- Concrete non-vacuity witness for `twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde_of_add_eq_two`
at $(\beta, X, Y, T) = (1, 1, 1, 1)$ realized by `twoTypeSpecialGenFun 1`. -/
theorem twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde_of_add_eq_two_witness :
    let D : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < 1 + (p.2.2 / 4) * (2 - p.1 - p.2.1)}
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) + 1 = 2 ∧
      IsTwoTypeGenFunPDE (1 / 4) 1 1 D (twoTypeSpecialGenFun 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 + (1 - (1 : ℝ)) * Real.exp (t - 1),
          1 + ((1 : ℝ) - 1) * Real.exp (t - 1), t) ∈ D) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ twoTypeSpecialGenFun 1 q.1 q.2.1 q.2.2) g'
            (1 + (1 - (1 : ℝ)) * Real.exp (t - 1),
              1 + ((1 : ℝ) - 1) * Real.exp (t - 1), t)) ∧
      twoTypeSpecialGenFun 1 (1 + (1 - (1 : ℝ)) * Real.exp (-1))
        (1 + ((1 : ℝ) - 1) * Real.exp (-1)) 0 = 1 := by
  have hT : (0 : ℝ) ≤ 1 := by norm_num
  have hXY : (1 : ℝ) + 1 = 2 := by norm_num
  dsimp only
  exact ⟨hT, hXY, isTwoTypeGenFunPDE_twoTypeSpecialGenFun_diag_hypotheses 1 1 1⟩

/-! ### 3. Master-Equation-to-PDE Series Bridge -/

private lemma prod_add_fst_injective (k : ℕ) :
    Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + k, p.2)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma prod_add_snd_injective (k : ℕ) :
    Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + k)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma summable_prod_ite_fst_lt {f : ℕ → ℕ → ℝ} (k : ℕ)
    (hf : Summable (fun p : ℕ × ℕ ↦ f (p.1 + k) p.2)) :
    Summable (fun p : ℕ × ℕ ↦ if p.1 < k then (0 : ℝ) else f p.1 p.2) := by
  have hzero : ∀ p : ℕ × ℕ, p ∉ Set.range (fun q : ℕ × ℕ ↦ (q.1 + k, q.2)) →
      (if p.1 < k then (0 : ℝ) else f p.1 p.2) = 0 := by
    rintro ⟨m, n⟩ hm
    rcases le_or_gt k m with hm' | hm'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm'
      exfalso; exact hm ⟨(j, n), rfl⟩
    · simp [hm']
  rw [← (prod_add_fst_injective k).summable_iff hzero]
  refine hf.congr fun p ↦ ?_
  simp

private lemma summable_prod_ite_snd_lt {f : ℕ → ℕ → ℝ} (k : ℕ)
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 (p.2 + k))) :
    Summable (fun p : ℕ × ℕ ↦ if p.2 < k then (0 : ℝ) else f p.1 p.2) := by
  have hzero : ∀ p : ℕ × ℕ, p ∉ Set.range (fun q : ℕ × ℕ ↦ (q.1, q.2 + k)) →
      (if p.2 < k then (0 : ℝ) else f p.1 p.2) = 0 := by
    rintro ⟨m, n⟩ hm
    rcases le_or_gt k n with hn' | hn'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn'
      exfalso; exact hm ⟨(m, j), rfl⟩
    · simp [hn']
  rw [← (prod_add_snd_injective k).summable_iff hzero]
  refine hf.congr fun p ↦ ?_
  simp

private lemma tsum_prod_shift_fst {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f (p.1 + 1) p.2)) :
    (∑' p : ℕ × ℕ, if p.1 = 0 then (0 : ℝ) else f p.1 p.2) =
      ∑' p : ℕ × ℕ, f (p.1 + 1) p.2 := by
  have hsumm_ite : Summable (fun p : ℕ × ℕ ↦ if p.1 = 0 then (0 : ℝ) else f p.1 p.2) := by
    simpa [Nat.lt_one_iff] using summable_prod_ite_fst_lt 1 hf
  have hsig : Summable (fun m : ℕ ↦ ∑' n : ℕ, if m = 0 then (0 : ℝ) else f m n) := by
    have h := ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hsumm_ite).sigma
    simpa [Equiv.sigmaEquivProd] using h
  rw [hsumm_ite.tsum_prod, hf.tsum_prod]
  dsimp only
  rw [hsig.tsum_eq_zero_add]
  simp

private lemma tsum_prod_shift_snd {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 (p.2 + 1))) :
    (∑' p : ℕ × ℕ, if p.2 = 0 then (0 : ℝ) else f p.1 p.2) =
      ∑' p : ℕ × ℕ, f p.1 (p.2 + 1) := by
  have hsumm_ite : Summable (fun p : ℕ × ℕ ↦ if p.2 = 0 then (0 : ℝ) else f p.1 p.2) := by
    simpa [Nat.lt_one_iff] using summable_prod_ite_snd_lt 1 hf
  rw [hsumm_ite.tsum_prod, hf.tsum_prod]
  dsimp only
  refine tsum_congr fun m ↦ ?_
  have hm : Summable (fun n : ℕ ↦ f m (n + 1)) :=
    hf.comp_injective (Prod.mk_right_injective m)
  have hm_ite : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else f m n) := by
    rw [← summable_nat_add_iff 1]
    simpa using hm
  rw [hm_ite.tsum_eq_zero_add]
  simp

private lemma tsum_prod_shift_snd_two {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 (p.2 + 2))) :
    (∑' p : ℕ × ℕ, if p.2 < 2 then (0 : ℝ) else f p.1 p.2) =
      ∑' p : ℕ × ℕ, f p.1 (p.2 + 2) := by
  have hsumm_ite := summable_prod_ite_snd_lt 2 hf
  rw [hsumm_ite.tsum_prod, hf.tsum_prod]
  dsimp only
  refine tsum_congr fun m ↦ ?_
  have hm : Summable (fun n : ℕ ↦ f m (n + 2)) :=
    hf.comp_injective (Prod.mk_right_injective m)
  have hm_ite : Summable (fun n : ℕ ↦ if n < 2 then (0 : ℝ) else f m n) := by
    rw [← summable_nat_add_iff 2]
    simpa using hm
  rw [hm_ite.tsum_eq_zero_add]
  have hm_ite1 : Summable (fun n : ℕ ↦ if n + 1 < 2 then (0 : ℝ) else f m (n + 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa [add_assoc] using hm
  rw [hm_ite1.tsum_eq_zero_add]
  simp

private lemma tsum_prod_unshift_fst {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2))
    (hf0 : ∀ n : ℕ, f 0 n = 0) :
    (∑' p : ℕ × ℕ, f (p.1 + 1) p.2) = ∑' p : ℕ × ℕ, f p.1 p.2 := by
  have h1 : Summable (fun p : ℕ × ℕ ↦ f (p.1 + 1) p.2) :=
    hf.comp_injective (prod_add_fst_injective 1)
  have hsig : Summable (fun m : ℕ ↦ ∑' n : ℕ, f m n) := by
    have h := ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hf).sigma
    simpa [Equiv.sigmaEquivProd] using h
  rw [h1.tsum_prod, hf.tsum_prod]
  dsimp only
  rw [hsig.tsum_eq_zero_add]
  simp [hf0]

private lemma tsum_prod_unshift_snd {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2))
    (hf0 : ∀ m : ℕ, f m 0 = 0) :
    (∑' p : ℕ × ℕ, f p.1 (p.2 + 1)) = ∑' p : ℕ × ℕ, f p.1 p.2 := by
  have h1 : Summable (fun p : ℕ × ℕ ↦ f p.1 (p.2 + 1)) :=
    hf.comp_injective (prod_add_snd_injective 1)
  rw [h1.tsum_prod, hf.tsum_prod]
  dsimp only
  refine tsum_congr fun m ↦ ?_
  have hm : Summable (fun n : ℕ ↦ f m n) := hf.comp_injective (Prod.mk_right_injective m)
  rw [hm.tsum_eq_zero_add, hf0 m, zero_add]

private lemma summable_twoTypeGenFun_m_mul (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ} (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
  refine summable_prod_of_bound (fun m n ↦ (m : ℝ) * x ^ m * y ^ n * P m n t)
    (abs_nonneg x) hx (abs_nonneg y) hy (C := 1) fun m n ↦ ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow, abs_pow]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm1 : (m : ℝ) ≤ 1 * ((m : ℝ) + (n : ℝ) + 1) := by linarith
  calc (m : ℝ) * |x| ^ m * |y| ^ n * |P m n t|
      ≤ (m : ℝ) * |x| ^ m * |y| ^ n * 1 := by gcongr; exact hbdd m n
    _ = (m : ℝ) * (|x| ^ m * |y| ^ n) := by ring
    _ ≤ (1 * ((m : ℝ) + (n : ℝ) + 1)) * (|x| ^ m * |y| ^ n) := by gcongr
    _ = 1 * ((m : ℝ) + (n : ℝ) + 1) * |x| ^ m * |y| ^ n := by ring

private lemma summable_twoTypeGenFun_n_mul (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ} (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
  refine summable_prod_of_bound (fun m n ↦ (n : ℝ) * x ^ m * y ^ n * P m n t)
    (abs_nonneg x) hx (abs_nonneg y) hy (C := 1) fun m n ↦ ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow, abs_pow]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn1 : (n : ℝ) ≤ 1 * ((m : ℝ) + (n : ℝ) + 1) := by linarith
  calc (n : ℝ) * |x| ^ m * |y| ^ n * |P m n t|
      ≤ (n : ℝ) * |x| ^ m * |y| ^ n * 1 := by gcongr; exact hbdd m n
    _ = (n : ℝ) * (|x| ^ m * |y| ^ n) := by ring
    _ ≤ (1 * ((m : ℝ) + (n : ℝ) + 1)) * (|x| ^ m * |y| ^ n) := by gcongr
    _ = 1 * ((m : ℝ) + (n : ℝ) + 1) * |x| ^ m * |y| ^ n := by ring

private lemma summable_twoTypeGenFun_dx (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ} (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) := by
  let R : ℝ := (|x| + 1) / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < 1 := by dsimp [R]; linarith
  refine summable_prod_of_bound (fun m n ↦ (m : ℝ) * x ^ (m - 1) * y ^ n * P m n t)
    hR_pos.le hR_lt (abs_nonneg y) hy (C := 1 / R) fun m n ↦ ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow, abs_pow]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    positivity
  | succ k =>
    have hle : |x| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg x) (by dsimp [R]; linarith) k
    have hk1 : (k + 1 : ℕ) - 1 = k := rfl
    rw [hk1]
    have hR_eq : (1 / R) * R ^ (k + 1) = R ^ k := by
      rw [pow_succ']
      field_simp [hR_pos.ne']
    calc ((k + 1 : ℕ) : ℝ) * |x| ^ k * |y| ^ n * |P (k + 1) n t|
        ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * |y| ^ n * 1 := by
          gcongr; exact hbdd (k + 1) n
      _ = (1 / R) * ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |y| ^ n := by
          rw [← hR_eq]; ring
      _ ≤ (1 / R) * (((k + 1 : ℕ) : ℝ) + (n : ℝ) + 1) * R ^ (k + 1) * |y| ^ n := by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          gcongr
          linarith

private lemma summable_twoTypeGenFun_dy (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ} (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) := by
  let R : ℝ := (|y| + 1) / 2
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < 1 := by dsimp [R]; linarith
  refine summable_prod_of_bound (fun m n ↦ (n : ℝ) * x ^ m * y ^ (n - 1) * P m n t)
    (abs_nonneg x) hx hR_pos.le hR_lt (C := 1 / R) fun m n ↦ ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow, abs_pow]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    positivity
  | succ k =>
    have hle : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) (by dsimp [R]; linarith) k
    have hk1 : (k + 1 : ℕ) - 1 = k := rfl
    rw [hk1]
    have hR_eq : (1 / R) * R ^ (k + 1) = R ^ k := by
      rw [pow_succ']
      field_simp [hR_pos.ne']
    calc ((k + 1 : ℕ) : ℝ) * |x| ^ m * |y| ^ k * |P m (k + 1) t|
        ≤ ((k + 1 : ℕ) : ℝ) * |x| ^ m * R ^ k * 1 := by
          gcongr; exact hbdd m (k + 1)
      _ = (1 / R) * ((k + 1 : ℕ) : ℝ) * |x| ^ m * R ^ (k + 1) := by
          rw [← hR_eq]; ring
      _ ≤ (1 / R) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) * |x| ^ m * R ^ (k + 1) := by
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          gcongr
          linarith

private lemma summable_twoTypeGenFun_dx_shift (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ}
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + 1) * x ^ p.1 * y ^ p.2 * P (p.1 + 1) p.2 t) := by
  refine (hs_dx.comp_injective (prod_add_fst_injective 1)).congr fun p ↦ ?_
  simp

private lemma summable_twoTypeGenFun_dy_shift (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ}
    (hs_dy : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) + 1) * x ^ p.1 * y ^ p.2 * P p.1 (p.2 + 1) t) := by
  refine (hs_dy.comp_injective (prod_add_snd_injective 1)).congr fun p ↦ ?_
  simp

private lemma tsum_twoTypeGenFun_m_eq (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ}
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) =
      x * (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) := by
  have hs_dx_shift := summable_twoTypeGenFun_dx_shift P hs_dx
  have hdx_unshift : (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) =
      ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) * x ^ p.1 * y ^ p.2 * P (p.1 + 1) p.2 t := by
    have h := tsum_prod_unshift_fst (f := fun m n ↦ (m : ℝ) * x ^ (m - 1) * y ^ n * P m n t)
      hs_dx (fun n ↦ by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  have h1 : (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) =
      ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) * x ^ (p.1 + 1) * y ^ p.2 * P (p.1 + 1) p.2 t := by
    have h := tsum_prod_unshift_fst (f := fun m n ↦ (m : ℝ) * x ^ m * y ^ n * P m n t)
      hs_m (fun n ↦ by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  rw [h1, hdx_unshift, ← hs_dx_shift.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [pow_succ']
  ring

private lemma tsum_twoTypeGenFun_n_eq (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ}
    (hs_n : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_dy : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) =
      y * (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) := by
  have hs_dy_shift := summable_twoTypeGenFun_dy_shift P hs_dy
  have hdy_unshift : (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) =
      ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) * x ^ p.1 * y ^ p.2 * P p.1 (p.2 + 1) t := by
    have h := tsum_prod_unshift_snd (f := fun m n ↦ (n : ℝ) * x ^ m * y ^ (n - 1) * P m n t)
      hs_dy (fun m ↦ by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  have h1 : (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) =
      ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) * x ^ p.1 * y ^ (p.2 + 1) * P p.1 (p.2 + 1) t := by
    have h := tsum_prod_unshift_snd (f := fun m n ↦ (n : ℝ) * x ^ m * y ^ n * P m n t)
      hs_n (fun m ↦ by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  rw [h1, hdy_unshift, ← hs_dy_shift.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [pow_succ']
  ring

private lemma summable_master_term1 (r β x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs0 : Summable (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦
      if p.1 = 0 then (0 : ℝ) else
        x ^ p.1 * y ^ p.2 * ((r * ((p.1 : ℝ) - 1) + β) * P (p.1 - 1) p.2 t)) := by
  have hs1_shift : Summable (fun p : ℕ × ℕ ↦
      x ^ (p.1 + 1) * y ^ p.2 * ((r * (p.1 : ℝ) + β) * P p.1 p.2 t)) := by
    refine ((hs_m.mul_left (r * x)).add (hs0.mul_left (β * x))).congr fun p ↦ ?_
    rw [pow_succ']; ring
  simpa [Nat.lt_one_iff] using summable_prod_ite_fst_lt
    (f := fun m n ↦ x ^ m * y ^ n * ((r * ((m : ℝ) - 1) + β) * P (m - 1) n t)) 1
    (hs1_shift.congr fun p ↦ by simp)

private lemma tsum_master_term1 (r β x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs0 : Summable (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ,
        if p.1 = 0 then (0 : ℝ) else
          x ^ p.1 * y ^ p.2 * ((r * ((p.1 : ℝ) - 1) + β) * P (p.1 - 1) p.2 t)) =
      r * x ^ 2 * (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) +
        β * x * (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
  have hs1_shift : Summable (fun p : ℕ × ℕ ↦
      x ^ (p.1 + 1) * y ^ p.2 * ((r * (p.1 : ℝ) + β) * P p.1 p.2 t)) := by
    refine ((hs_m.mul_left (r * x)).add (hs0.mul_left (β * x))).congr fun p ↦ ?_
    rw [pow_succ']; ring
  have hsh := tsum_prod_shift_fst (f := fun m n ↦
    x ^ m * y ^ n * ((r * ((m : ℝ) - 1) + β) * P (m - 1) n t))
    (hs1_shift.congr fun p ↦ by simp)
  have hsplit : (∑' p : ℕ × ℕ,
        x ^ (p.1 + 1) * y ^ p.2 * ((r * (((p.1 + 1 : ℕ) : ℝ) - 1) + β) *
          P ((p.1 + 1) - 1) p.2 t)) =
      ∑' p : ℕ × ℕ,
        (r * x * ((p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) +
          β * x * (x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) := by
    refine tsum_congr fun p ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel]
    rw [pow_succ']
    ring
  have hs1a : Summable (fun p : ℕ × ℕ ↦ r * x * ((p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) :=
    hs_m.mul_left (r * x)
  have hs1b : Summable (fun p : ℕ × ℕ ↦ β * x * (x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) :=
    hs0.mul_left (β * x)
  rw [hsh, hsplit, hs1a.tsum_add hs1b, hs_m.tsum_mul_left, hs0.tsum_mul_left,
    tsum_twoTypeGenFun_m_eq P hs_m hs_dx]
  ring

private lemma summable_master_term2 (r x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦
      if p.2 < 2 then (0 : ℝ) else
        x ^ p.1 * y ^ p.2 * (r * ((p.1 : ℝ) + 1) * P (p.1 + 1) (p.2 - 2) t)) := by
  have hs_dx_shift := summable_twoTypeGenFun_dx_shift P hs_dx
  have hs2_shift : Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ (p.2 + 2) * (r * ((p.1 : ℝ) + 1) * P (p.1 + 1) p.2 t)) := by
    refine (hs_dx_shift.mul_left (r * y ^ 2)).congr fun p ↦ ?_
    rw [pow_add]
    ring
  exact summable_prod_ite_snd_lt
    (f := fun m n ↦ x ^ m * y ^ n * (r * ((m : ℝ) + 1) * P (m + 1) (n - 2) t)) 2
    (hs2_shift.congr fun p ↦ by simp)

private lemma tsum_master_term2 (r x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ,
        if p.2 < 2 then (0 : ℝ) else
          x ^ p.1 * y ^ p.2 * (r * ((p.1 : ℝ) + 1) * P (p.1 + 1) (p.2 - 2) t)) =
      r * y ^ 2 * (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) := by
  have hs_dx_shift := summable_twoTypeGenFun_dx_shift P hs_dx
  have hs2_shift : Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ (p.2 + 2) * (r * ((p.1 : ℝ) + 1) * P (p.1 + 1) p.2 t)) := by
    refine (hs_dx_shift.mul_left (r * y ^ 2)).congr fun p ↦ ?_
    rw [pow_add]
    ring
  have hdx_unshift : (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) =
      ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) * x ^ p.1 * y ^ p.2 * P (p.1 + 1) p.2 t := by
    have h := tsum_prod_unshift_fst (f := fun m n ↦ (m : ℝ) * x ^ (m - 1) * y ^ n * P m n t)
      hs_dx (fun n ↦ by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  have hsh := tsum_prod_shift_snd_two (f := fun m n ↦
    x ^ m * y ^ n * (r * ((m : ℝ) + 1) * P (m + 1) (n - 2) t)) hs2_shift
  rw [hsh, hdx_unshift, ← hs_dx_shift.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  simp only [Nat.add_sub_cancel]
  rw [pow_add]
  ring

private lemma summable_master_term3 (r x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦
      if p.2 = 0 then (0 : ℝ) else
        x ^ p.1 * y ^ p.2 * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 (p.2 - 1) t)) := by
  have hs3_shift : Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ (p.2 + 1) * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 p.2 t)) := by
    refine (hs_m.mul_left ((1 - 2 * r) * y)).congr fun p ↦ ?_
    rw [pow_succ']
    ring
  simpa [Nat.lt_one_iff] using summable_prod_ite_snd_lt
    (f := fun m n ↦ x ^ m * y ^ n * ((1 - 2 * r) * (m : ℝ) * P m (n - 1) t)) 1
    (hs3_shift.congr fun p ↦ by simp)

private lemma tsum_master_term3 (r x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ,
        if p.2 = 0 then (0 : ℝ) else
          x ^ p.1 * y ^ p.2 * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 (p.2 - 1) t)) =
      (1 - 2 * r) * x * y *
        (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) := by
  have hs3_shift : Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ (p.2 + 1) * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 p.2 t)) := by
    refine (hs_m.mul_left ((1 - 2 * r) * y)).congr fun p ↦ ?_
    rw [pow_succ']
    ring
  have hsh := tsum_prod_shift_snd (f := fun m n ↦
    x ^ m * y ^ n * ((1 - 2 * r) * (m : ℝ) * P m (n - 1) t)) hs3_shift
  have hclean : (∑' p : ℕ × ℕ,
        x ^ p.1 * y ^ (p.2 + 1) * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 ((p.2 + 1) - 1) t)) =
      ∑' p : ℕ × ℕ, x ^ p.1 * y ^ (p.2 + 1) * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 p.2 t) := by
    refine tsum_congr fun p ↦ ?_
    simp
  rw [hsh, hclean]
  have hmul : (∑' p : ℕ × ℕ, x ^ p.1 * y ^ (p.2 + 1) * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 p.2 t)) =
      (1 - 2 * r) * y * (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
    rw [← hs_m.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [pow_succ']
    ring
  rw [hmul, tsum_twoTypeGenFun_m_eq P hs_m hs_dx]
  ring

private lemma summable_master_term4 (γ x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs_dy : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ p.2 * (γ * ((p.2 : ℝ) + 1) * P p.1 (p.2 + 1) t)) := by
  refine ((summable_twoTypeGenFun_dy_shift P hs_dy).mul_left γ).congr fun p ↦ ?_
  ring

private lemma tsum_master_term4 (γ x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs_dy : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ,
        x ^ p.1 * y ^ p.2 * (γ * ((p.2 : ℝ) + 1) * P p.1 (p.2 + 1) t)) =
      γ * (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) := by
  have hs_dy_shift := summable_twoTypeGenFun_dy_shift P hs_dy
  have hdy_unshift : (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) =
      ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) * x ^ p.1 * y ^ p.2 * P p.1 (p.2 + 1) t := by
    have h := tsum_prod_unshift_snd (f := fun m n ↦ (n : ℝ) * x ^ m * y ^ (n - 1) * P m n t)
      hs_dy (fun m ↦ by simp)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  rw [hdy_unshift, ← hs_dy_shift.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  ring

private lemma summable_master_term5 (γ β x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs0 : Summable (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_n : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) :
    Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ p.2 * (((p.1 : ℝ) + γ * (p.2 : ℝ) + β) * P p.1 p.2 t)) := by
  refine ((hs_m.add (hs_n.mul_left γ)).add (hs0.mul_left β)).congr fun p ↦ ?_
  ring

private lemma tsum_master_term5 (γ β x y t : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hs0 : Summable (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_m : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_n : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t))
    (hs_dx : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t))
    (hs_dy : Summable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t)) :
    (∑' p : ℕ × ℕ,
        x ^ p.1 * y ^ p.2 * (((p.1 : ℝ) + γ * (p.2 : ℝ) + β) * P p.1 p.2 t)) =
      x * (∑' p : ℕ × ℕ, (p.1 : ℝ) * x ^ (p.1 - 1) * y ^ p.2 * P p.1 p.2 t) +
        γ * y * (∑' p : ℕ × ℕ, (p.2 : ℝ) * x ^ p.1 * y ^ (p.2 - 1) * P p.1 p.2 t) +
        β * (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
  have hsplit : (fun p : ℕ × ℕ ↦
        x ^ p.1 * y ^ p.2 * (((p.1 : ℝ) + γ * (p.2 : ℝ) + β) * P p.1 p.2 t)) =
      fun p : ℕ × ℕ ↦
        ((p.1 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t +
          γ * ((p.2 : ℝ) * x ^ p.1 * y ^ p.2 * P p.1 p.2 t)) +
          β * (x ^ p.1 * y ^ p.2 * P p.1 p.2 t) := by
    ext p; ring
  rw [hsplit, (hs_m.add (hs_n.mul_left γ)).tsum_add (hs0.mul_left β),
    hs_m.tsum_add (hs_n.mul_left γ), hs_n.tsum_mul_left, hs0.tsum_mul_left,
    tsum_twoTypeGenFun_m_eq P hs_m hs_dx, tsum_twoTypeGenFun_n_eq P hs_n hs_dy]
  ring

/-- Master-equation-to-PDE generating function identity (`main.tex:509-516`) at fixed time $t$:
for any sequence `P : ℕ → ℕ → ℝ → ℝ` with `|P m n t| ≤ 1` for all $m, n$ and any $|x| < 1$,
$|y| < 1$,
$$\sum_{m, n \ge 0} x^m y^n\,\mathrm{twoTypeMasterRhs}(r, \gamma, \beta, P, m, n, t) =
  -U(r, x, y)\,\partial_x \mathcal{P} - V(\gamma, y)\,\partial_y \mathcal{P} +
  W(\beta, x)\,\mathcal{P}.$$ -/
theorem tsum_twoTypeMasterRhs_eq_of_bdd (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    {x y t : ℝ} (hbdd : ∀ m n : ℕ, |P m n t| ≤ 1) (hx : |x| < 1) (hy : |y| < 1) :
    (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 t) =
      -twoTypeU r x y * deriv (fun ξ ↦ twoTypeGenFun P ξ y t) x -
        twoTypeV γ y * deriv (fun η ↦ twoTypeGenFun P x η t) y +
        twoTypeW β x * twoTypeGenFun P x y t := by
  have hdx := (hasDerivAt_twoTypeGenFun_x P hbdd hx hy).deriv
  have hdy := (hasDerivAt_twoTypeGenFun_y P hbdd hx hy).deriv
  rw [hdx, hdy, twoTypeGenFun_def, twoTypeU_def, twoTypeV_def, twoTypeW_def]
  have hs0 := summable_twoTypeGenFun_terms_of_bdd P hbdd hx hy
  have hs_m := summable_twoTypeGenFun_m_mul P hbdd hx hy
  have hs_n := summable_twoTypeGenFun_n_mul P hbdd hx hy
  have hs_dx := summable_twoTypeGenFun_dx P hbdd hx hy
  have hs_dy := summable_twoTypeGenFun_dy P hbdd hx hy
  have hs1 := summable_master_term1 r β x y t P hs0 hs_m
  have hs2 := summable_master_term2 r x y t P hs_dx
  have hs3 := summable_master_term3 r x y t P hs_m
  have hs4 := summable_master_term4 γ x y t P hs_dy
  have hs5 := summable_master_term5 γ β x y t P hs0 hs_m hs_n
  have hmaster_split : (fun p : ℕ × ℕ ↦
        x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 t) =
      fun p : ℕ × ℕ ↦
        (((if p.1 = 0 then (0 : ℝ) else
            x ^ p.1 * y ^ p.2 * ((r * ((p.1 : ℝ) - 1) + β) * P (p.1 - 1) p.2 t)) +
          (if p.2 < 2 then (0 : ℝ) else
            x ^ p.1 * y ^ p.2 * (r * ((p.1 : ℝ) + 1) * P (p.1 + 1) (p.2 - 2) t))) +
          (if p.2 = 0 then (0 : ℝ) else
            x ^ p.1 * y ^ p.2 * ((1 - 2 * r) * (p.1 : ℝ) * P p.1 (p.2 - 1) t))) +
          x ^ p.1 * y ^ p.2 * (γ * ((p.2 : ℝ) + 1) * P p.1 (p.2 + 1) t) -
          x ^ p.1 * y ^ p.2 * (((p.1 : ℝ) + γ * (p.2 : ℝ) + β) * P p.1 p.2 t) := by
    ext p
    rw [twoTypeMasterRhs_def]
    split_ifs <;> ring
  rw [hmaster_split, (((hs1.add hs2).add hs3).add hs4).tsum_sub hs5,
    ((hs1.add hs2).add hs3).tsum_add hs4, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2,
    tsum_master_term1 r β x y t P hs0 hs_m hs_dx,
    tsum_master_term2 r x y t P hs_dx,
    tsum_master_term3 r x y t P hs_m hs_dx,
    tsum_master_term4 γ x y t P hs_dy,
    tsum_master_term5 γ β x y t P hs0 hs_m hs_n hs_dx hs_dy]
  ring

/-- Derivation of the first-order hyperbolic PDE `\eqref{P-eq}` (`main.tex:509-516`) from the
two-type master equation `\eqref{master_long}` for any uniformly bounded solution `P` on the
open polydisc $\{|x| < 1,\, |y| < 1,\, t > 0\}$. -/
theorem isTwoTypeGenFunPDE_twoTypeGenFun_of_sol (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    (hsol : IsTwoTypeBranchingSol r γ β P)
    (hbdd : ∀ m n : ℕ, ∀ t : ℝ, 0 ≤ t → |P m n t| ≤ 1) :
    IsTwoTypeGenFunPDE r γ β
      {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ |p.2.1| < 1 ∧ 0 < p.2.2}
      (twoTypeGenFun P) := by
  rw [isTwoTypeGenFunPDE_def]
  rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
  have hdt := (hasDerivAt_twoTypeGenFun_t r γ β P hsol hbdd hx hy ht).deriv
  have htsum := tsum_twoTypeMasterRhs_eq_of_bdd r γ β P (fun m n ↦ hbdd m n t ht.le) hx hy
  dsimp only
  linarith

end Papers.arxiv_2101_04498

end
