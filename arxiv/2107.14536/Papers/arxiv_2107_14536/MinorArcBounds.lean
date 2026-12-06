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

public import Papers.arxiv_2107_14536.HigherDerivativeTest

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Repaired Minor-Arc Exponential Sum Bounds (Lemma 4.2)

Formalization of the repaired **Lemma 4.2** (`\label{lemma2.4.2}`, `\label{eq2.4.3}`) for
Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms. Using van der Corput's $(q + 2)$-th derivative
bound (`exists_higher_deriv_stdExp_bound`) over dyadic blocks, we establish the sharp bound
$\sup_{\alpha \in \mathfrak{m}} |f(\lambda \alpha; P)| \ll_\varepsilon P^{1 - 4^{-\theta}/\theta
+ \varepsilon}$ (as well as the logarithmic-factor form $(1 + \log P) P^{1 - 4^{-\theta}/\theta}$
on $\mathfrak{m}^+$).

## Main declarations

- `Papers.arxiv_2107_14536.norm_fracExpSum_minorArcsPos_le_log`: logarithmic-factor bound
  $C (1 + \log P) P^{1 - 4^{-\theta}/\theta}$ on $\mathfrak{m}^+$.
- `Papers.arxiv_2107_14536.norm_fracExpSum_minorArcsPos_le`: $O_\varepsilon(P^{1 -
  4^{-\theta}/\theta + \varepsilon})$ bound on $\mathfrak{m}^+$.
- `Papers.arxiv_2107_14536.norm_fracExpSum_minorArcs_le`: $O_\varepsilon(P^{1 -
  4^{-\theta}/\theta + \varepsilon})$ bound on the full minor arcs
  $\mathfrak{m} = \mathfrak{m}^+ \cup \mathfrak{m}^-$.

## Source correspondence

- `main.tex` (`\label{lemma2.4.2}`, `\label{eq2.4.3}`).

## Formalization notes

See `README.md#formalization-notes` for the literal `(4.3)` exponent note in Lemma 4.2:
the sharp bound is $P^{1 - 4^{-\theta}/\theta + \varepsilon}$ rather than
$P^{1 - 4^{-\theta} + \varepsilon}$.
-/

public section

namespace Papers.arxiv_2107_14536

open scoped BigOperators

private lemma iteratedDeriv_const_mul_rpow (c θ : ℝ) :
    ∀ (r : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv r (fun t : ℝ ↦ c * t ^ θ) x =
        c * (∏ j ∈ Finset.range r, (θ - (j : ℝ))) * x ^ (θ - (r : ℝ)) := by
  intro r
  induction r with
  | zero => intro x _; simp
  | succ r ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have heq : Set.EqOn (iteratedDeriv r (fun t : ℝ ↦ c * t ^ θ))
        (fun t : ℝ ↦ c * (∏ j ∈ Finset.range r, (θ - (j : ℝ))) * t ^ (θ - (r : ℝ)))
        (Set.Ioi 0) := fun _ ht ↦ ih ht
    have hd : HasDerivAt
        (fun t : ℝ ↦ c * (∏ j ∈ Finset.range r, (θ - (j : ℝ))) * t ^ (θ - (r : ℝ)))
        (c * (∏ j ∈ Finset.range r, (θ - (j : ℝ))) *
          ((θ - (r : ℝ)) * x ^ (θ - (r : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    rw [(hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx))).deriv,
      Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show θ - (r : ℝ) - 1 = θ - ((r : ℝ) + 1) by ring]
    ring

private lemma contDiffOn_const_mul_rpow_Ioc (c θ : ℝ) (n : ℕ) {X : ℝ} (hX : 0 < X) :
    ContDiffOn ℝ (n : ℕ) (fun t : ℝ ↦ c * t ^ θ) (Set.Ioc X (2 * X)) :=
  contDiffOn_const.mul
    (ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ ht ↦ (hX.trans ht.1).ne')

private lemma sum_Ioc_telescope_antitone {a : ℕ → ℕ} (ha : ∀ m, a (m + 1) ≤ a m)
    (f : ℕ → ℂ) (k : ℕ) :
    ∑ x ∈ Finset.Ioc (a k) (a 0), f x =
      ∑ m ∈ Finset.range k, ∑ x ∈ Finset.Ioc (a (m + 1)) (a m), f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : a (k + 1) ≤ a k := ha k
    have hk0 : a k ≤ a 0 := antitone_nat_of_succ_le ha (Nat.zero_le k)
    have hsplit : Finset.Ioc (a (k + 1)) (a 0) =
        Finset.Ioc (a (k + 1)) (a k) ∪ Finset.Ioc (a k) (a 0) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc (a (k + 1)) (a k)) (Finset.Ioc (a k) (a 0)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ, add_comm]

private lemma norm_sum_Icc_stdExp_le {P : ℝ} (hP : 0 ≤ P) (g : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (g x)‖ ≤ P := by
  calc ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, CircleMethod.stdExp (g x)‖
      ≤ ∑ _x ∈ Finset.Icc 1 ⌊P⌋₊, ‖CircleMethod.stdExp (g _x)‖ := norm_sum_le _ _
    _ = ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) := by simp [CircleMethod.norm_stdExp]
    _ = (⌊P⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
    _ ≤ P := Nat.floor_le hP

private lemma norm_sum_Ioc_stdExp_le {A B : ℝ} (hB : 0 ≤ B) (g : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, CircleMethod.stdExp (g x)‖ ≤ B := by
  calc ‖∑ x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, CircleMethod.stdExp (g x)‖
      ≤ ∑ _x ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, ‖CircleMethod.stdExp (g _x)‖ := norm_sum_le _ _
    _ = ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).card : ℝ) := by simp [CircleMethod.norm_stdExp]
    _ ≤ (⌊B⌋₊ : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
    _ ≤ B := Nat.floor_le hB

/-- Logarithmic-factor repaired **Lemma 4.2** (`\label{lemma2.4.2}`, `\label{eq2.4.3}`): for
non-integral $\theta > 2$ and $\lambda \ne 0$, there exists $C > 0$ depending only on $\theta$ and
$\lambda$ such that $\sup_{\alpha \in \mathfrak{m}^+} |f(\lambda \alpha; P)| \le
C (1 + \log P) P^{1 - 4^{-\theta}/\theta}$ for all $P \ge 1$. -/
theorem norm_fracExpSum_minorArcsPos_le_log {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ α ∈ minorArcsPos θ P,
      ‖fracExpSum θ P (lam * α)‖ ≤ C * (1 + Real.log P) * P ^ (1 - arcDelta0 θ / θ) := by
  set q : ℕ := ⌊θ⌋₊
  have hθ_pos : 0 < θ := by linarith
  have hq_ge2 : 2 ≤ q := Nat.le_floor (by exact_mod_cast hθ.le)
  have hq_le : (q : ℝ) ≤ θ := Nat.floor_le hθ_pos.le
  have hq_gt : θ < (q : ℝ) + 1 := Nat.lt_floor_add_one θ
  set D : ℝ := (2 : ℝ) ^ (q + 2) - 2
  have h2q2 : (16 : ℝ) ≤ (2 : ℝ) ^ (q + 2) := by
    have h16_nat : 16 ≤ 2 ^ (q + 2) :=
      show 2 ^ 4 ≤ 2 ^ (q + 2) from Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast h16_nat
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hq4_le : q + 4 ≤ 2 ^ (q + 2) := by
    have aux : ∀ k : ℕ, k + 4 ≤ 2 ^ (k + 2) := fun k ↦ by
      induction k with
      | zero => decide
      | succ k ih => rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ]; omega
    exact aux q
  have hexp_X_nn : 0 ≤ 1 - ((q + 2 : ℕ) : ℝ) / D := by
    have h4 : ((q + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + 2) := by exact_mod_cast hq4_le
    refine sub_nonneg.mpr ((div_le_one hD_pos).mpr ?_)
    dsimp [D]; push_cast at h4 ⊢; linarith
  have hD_lt_4θ : D < (4 : ℝ) ^ θ := by
    have h1 : (2 : ℝ) ^ (q + 2) ≤ (2 : ℝ) ^ (θ + 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (q + 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h2 : (2 : ℝ) ^ (θ + 2) < (2 : ℝ) ^ (2 * θ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (2 * θ) = (4 : ℝ) ^ θ := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        mul_comm 2 θ]
    dsimp [D]; linarith
  have hnum_gt1 : 1 < ((q + 2 : ℕ) : ℝ) - θ - arcOmega θ := by
    have hfract : Int.fract θ = θ - (q : ℝ) :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (q : ℤ), by push_cast; ring⟩
    have hω : arcOmega θ ≤ (1 - Int.fract θ) / 12 := by
      rw [arcOmega_def]; exact min_le_left _ _
    have hfract_lt : Int.fract θ < 1 := Int.fract_lt_one θ
    rw [hfract] at hω
    push_cast; linarith
  have heta_ge_δ : arcDelta0 θ ≤ (((q + 2 : ℕ) : ℝ) - θ - arcOmega θ) / D := by
    rw [arcDelta0_def, Real.rpow_neg (by norm_num)]
    calc ((4 : ℝ) ^ θ)⁻¹ ≤ D⁻¹ := inv_anti₀ hD_pos hD_lt_4θ.le
      _ = 1 / D := (one_div D).symm
      _ ≤ (((q + 2 : ℕ) : ℝ) - θ - arcOmega θ) / D :=
          div_le_div_of_nonneg_right hnum_gt1.le hD_pos.le
  have hδ_lt_div : arcDelta0 θ / θ ≤ arcDelta0 θ :=
    div_le_self (arcDelta0_pos θ).le (by linarith)
  let a : ℕ → ℝ := fun r ↦ |∏ j ∈ Finset.range r, (θ - (j : ℝ))|
  have ha_pos : ∀ r : ℕ, 0 < a r := fun r ↦ by
    dsimp [a]
    rw [abs_pos, Finset.prod_ne_zero_iff]
    intro j _
    exact sub_ne_zero.mpr (hθ_nint j)
  let c₁ : ℕ → ℝ := fun r ↦ a r * min 1 ((2 : ℝ) ^ (θ - (r : ℝ)))
  let c₂ : ℕ → ℝ := fun r ↦ a r * max 1 ((2 : ℝ) ^ (θ - (r : ℝ)))
  have hc : ∀ r ∈ Finset.Icc 1 (q + 2), 0 < c₁ r ∧ c₁ r ≤ c₂ r := fun r _ ↦ by
    have h2pos : 0 < (2 : ℝ) ^ (θ - (r : ℝ)) := by positivity
    exact ⟨mul_pos (ha_pos r) (lt_min zero_lt_one h2pos),
      mul_le_mul_of_nonneg_left min_le_max (ha_pos r).le⟩
  obtain ⟨C_vdc, hCvdc_pos, hCvdc⟩ := exists_higher_deriv_stdExp_bound q hc
  set B₁ : ℝ := C_vdc * (|lam| ^ (1 / D) + |lam|⁻¹)
  have hB₁_pos : 0 < B₁ := by
    have : 0 < |lam| := abs_pos.mpr hlam
    positivity
  set C : ℝ := 3 + B₁ * (Real.log 2)⁻¹
  have hC_pos : 0 < C := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C, hC_pos, fun {P} hP α hα ↦ ?_⟩
  rw [minorArcsPos_def, Set.mem_Ico] at hα
  have hP_pos : 0 < P := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) hα.1
  have h1_le_log : 1 ≤ 1 + Real.log P := by linarith [Real.log_nonneg hP]
  have hδθ_pos : 0 < arcDelta0 θ / θ := div_pos (arcDelta0_pos θ) hθ_pos
  have hδθ_lt1 : arcDelta0 θ / θ < 1 := by
    have h4 : arcDelta0 θ < 1 := by
      rw [arcDelta0_def]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    calc arcDelta0 θ / θ ≤ arcDelta0 θ := hδ_lt_div
      _ < 1 := h4
  set X₀ : ℝ := P ^ (1 - arcDelta0 θ / θ)
  have hX₀_ge1 : 1 ≤ X₀ := Real.one_le_rpow hP (by linarith)
  have hX₀_pos : 0 < X₀ := by linarith
  have hX₀_le_P : X₀ ≤ P := by
    conv_rhs => rw [← Real.rpow_one P]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  by_cases hP_small : P ≤ 2 * X₀
  · calc ‖fracExpSum θ P (lam * α)‖
        ≤ P := by rw [fracExpSum_def]; exact norm_sum_Icc_stdExp_le hP_pos.le _
      _ ≤ 2 * X₀ := hP_small
      _ ≤ C * (1 + Real.log P) * X₀ := by
          have h2C : 2 ≤ C := by
            dsimp [C]
            linarith [show 0 ≤ B₁ * (Real.log 2)⁻¹ by positivity]
          exact mul_le_mul_of_nonneg_right
            (h2C.trans (le_mul_of_one_le_right hC_pos.le h1_le_log)) hX₀_pos.le
  push Not at hP_small
  set M : ℕ := Nat.log 2 ⌊P / X₀⌋₊
  have hPX₀_ge2 : 2 ≤ ⌊P / X₀⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    exact (le_div_iff₀ hX₀_pos).mpr hP_small.le
  have h2M_le : (2 : ℝ) ^ M ≤ P / X₀ := by
    have h1 : 2 ^ M ≤ ⌊P / X₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ M ≤ (⌊P / X₀⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hPX₀_lt_2M1 : P / X₀ < (2 : ℝ) ^ (M + 1) := by
    have h1 : ⌊P / X₀⌋₊ + 1 ≤ 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (⌊P / X₀⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (P / X₀)]
  have hXM_ge : X₀ ≤ P / (2 : ℝ) ^ M := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ hX₀_pos).mp h2M_le
  have hXM_lt : P / (2 : ℝ) ^ M < 2 * X₀ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : P < X₀ * (2 : ℝ) ^ (M + 1) := (div_lt_iff₀' hX₀_pos).mp hPX₀_lt_2M1
    rw [pow_succ] at h1; linarith
  have hM_log : (M : ℝ) ≤ Real.log P / Real.log 2 := by
    have h2M_le_P : (2 : ℝ) ^ M ≤ P := by
      have h1 : (2 : ℝ) ^ M * X₀ ≤ P := (le_div_iff₀ hX₀_pos).mp h2M_le
      nlinarith
    have hlog := Real.log_le_log (by positivity) h2M_le_P
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  have hdyad_bd : ∀ m ∈ Finset.range M,
      ‖∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ⌊P / (2 : ℝ) ^ m⌋₊,
        CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ ≤ B₁ * X₀ := fun m hm ↦ by
    rw [Finset.mem_range] at hm
    set X : ℝ := P / (2 : ℝ) ^ (m + 1)
    have h2X : 2 * X = P / (2 : ℝ) ^ m := by dsimp [X]; rw [pow_succ]; ring
    have hX_ge_XM : P / (2 : ℝ) ^ M ≤ X := by
      dsimp [X]
      exact div_le_div_of_nonneg_left hP_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hX_ge_X₀ : X₀ ≤ X := hXM_ge.trans hX_ge_XM
    have hX_ge1 : 1 ≤ X := hX₀_ge1.trans hX_ge_X₀
    have hX_pos : 0 < X := by linarith
    have hX_le_P : X ≤ P := div_le_self hP_pos.le (one_le_pow₀ (by norm_num))
    set F : ℝ := |lam * α| * X ^ θ
    have hF_pos : 0 < F := by positivity
    have hderivs : ∀ r ∈ Finset.Icc 1 (q + 2), ∀ x ∈ Set.Ioc X (2 * X),
        c₁ r * F * X ^ (-(r : ℤ)) ≤ |iteratedDeriv r (fun t : ℝ ↦ (lam * α) * t ^ θ) x| ∧
          |iteratedDeriv r (fun t : ℝ ↦ (lam * α) * t ^ θ) x| ≤
            c₂ r * F * X ^ (-(r : ℤ)) := by
      intro r hr x hx
      have hx_pos : 0 < x := hX_pos.trans hx.1
      rw [iteratedDeriv_const_mul_rpow (lam * α) θ r hx_pos, abs_mul, abs_mul]
      have hx_pow :
          min 1 ((2 : ℝ) ^ (θ - (r : ℝ))) * X ^ (θ - (r : ℝ)) ≤ x ^ (θ - (r : ℝ)) ∧
            x ^ (θ - (r : ℝ)) ≤ max 1 ((2 : ℝ) ^ (θ - (r : ℝ))) * X ^ (θ - (r : ℝ)) := by
        rcases le_or_gt 0 (θ - (r : ℝ)) with hexp | hexp
        · have hlo : X ^ (θ - (r : ℝ)) ≤ x ^ (θ - (r : ℝ)) :=
            Real.rpow_le_rpow hX_pos.le hx.1.le hexp
          have hhi : x ^ (θ - (r : ℝ)) ≤ (2 * X) ^ (θ - (r : ℝ)) :=
            Real.rpow_le_rpow hx_pos.le hx.2 hexp
          rw [Real.mul_rpow (by norm_num) hX_pos.le] at hhi
          exact ⟨(mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans hlo,
            hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
        · have hlo : (2 * X) ^ (θ - (r : ℝ)) ≤ x ^ (θ - (r : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hx_pos hx.2 hexp.le
          have hhi : x ^ (θ - (r : ℝ)) ≤ X ^ (θ - (r : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hX_pos hx.1.le hexp.le
          rw [Real.mul_rpow (by norm_num) hX_pos.le] at hlo
          exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hlo,
            hhi.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))⟩
      have hX_split : X ^ θ * X ^ (-(r : ℤ)) = X ^ (θ - (r : ℝ)) := by
        rw [← Real.rpow_intCast X (-(r : ℤ)), Int.cast_neg, Int.cast_natCast,
          ← Real.rpow_add hX_pos, sub_eq_add_neg]
      rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      have hbd1 : c₁ r * F * X ^ (-(r : ℤ)) =
          |lam * α| * (a r * (min 1 ((2 : ℝ) ^ (θ - (r : ℝ))) * X ^ (θ - (r : ℝ)))) := by
        dsimp [c₁, F, a]; rw [← hX_split]; ring
      have hbd2 : c₂ r * F * X ^ (-(r : ℤ)) =
          |lam * α| * (a r * (max 1 ((2 : ℝ) ^ (θ - (r : ℝ))) * X ^ (θ - (r : ℝ)))) := by
        dsimp [c₂, F, a]; rw [← hX_split]; ring
      rw [hbd1, hbd2, show |lam * α| * a r * x ^ (θ - (r : ℝ)) =
        |lam * α| * (a r * x ^ (θ - (r : ℝ))) by dsimp [a]; ring]
      exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow.1 (ha_pos r).le)
          (abs_nonneg _),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow.2 (ha_pos r).le)
          (abs_nonneg _)⟩
    have hvdc := hCvdc X F (fun t : ℝ ↦ (lam * α) * t ^ θ) hX_pos hF_pos
      (contDiffOn_const_mul_rpow_Ioc (lam * α) θ (q + 2) hX_pos) hderivs
    rw [h2X] at hvdc
    have hterm1 : F ^ (1 / D) * X ^ (1 - ((q + 2 : ℕ) : ℝ) / D) ≤ |lam| ^ (1 / D) * X₀ := by
      have hF_hi : F ≤ |lam| * P ^ (θ + arcOmega θ) := by
        dsimp [F]
        rw [abs_mul, abs_of_pos hα_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
        calc α * X ^ θ ≤ P ^ arcOmega θ * P ^ θ :=
              mul_le_mul hα.2.le (Real.rpow_le_rpow hX_pos.le hX_le_P hθ_pos.le)
                (by positivity) (by positivity)
          _ = P ^ (θ + arcOmega θ) := by rw [← Real.rpow_add hP_pos, add_comm]
      have h1 : F ^ (1 / D) ≤ |lam| ^ (1 / D) * P ^ ((θ + arcOmega θ) / D) := by
        calc F ^ (1 / D) ≤ (|lam| * P ^ (θ + arcOmega θ)) ^ (1 / D) :=
              Real.rpow_le_rpow hF_pos.le hF_hi (by positivity)
          _ = |lam| ^ (1 / D) * P ^ ((θ + arcOmega θ) / D) := by
              rw [Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul hP_pos.le,
                mul_one_div]
      have h2 : X ^ (1 - ((q + 2 : ℕ) : ℝ) / D) ≤ P ^ (1 - ((q + 2 : ℕ) : ℝ) / D) :=
        Real.rpow_le_rpow hX_pos.le hX_le_P hexp_X_nn
      calc F ^ (1 / D) * X ^ (1 - ((q + 2 : ℕ) : ℝ) / D)
          ≤ (|lam| ^ (1 / D) * P ^ ((θ + arcOmega θ) / D)) *
              P ^ (1 - ((q + 2 : ℕ) : ℝ) / D) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = |lam| ^ (1 / D) * P ^ (1 - (((q + 2 : ℕ) : ℝ) - θ - arcOmega θ) / D) := by
            rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; ring
        _ ≤ |lam| ^ (1 / D) * X₀ := by
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hP ?_) (by positivity)
            linarith
    have hterm2 : F⁻¹ * X ≤ |lam|⁻¹ * X₀ := by
      have hα_inv : α⁻¹ ≤ P ^ (θ - arcDelta0 θ) := by
        calc α⁻¹ ≤ (P ^ (-θ + arcDelta0 θ))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hP_pos _) hα.1
          _ = P ^ (-(-θ + arcDelta0 θ)) := (Real.rpow_neg hP_pos.le _).symm
          _ = P ^ (θ - arcDelta0 θ) := by congr 1; ring
      have hX_inv : X ^ (1 - θ) ≤ X₀ ^ (1 - θ) :=
        Real.rpow_le_rpow_of_nonpos hX₀_pos hX_ge_X₀ (by linarith)
      have hX₀_pow : P ^ (θ - arcDelta0 θ) * X₀ ^ (1 - θ) = X₀ := by
        dsimp [X₀]
        rw [← Real.rpow_mul hP_pos.le, ← Real.rpow_add hP_pos]
        congr 1; field_simp [hθ_pos.ne']; ring
      have hF_eq : F⁻¹ * X = |lam|⁻¹ * (α⁻¹ * X ^ (1 - θ)) := by
        dsimp [F]
        rw [abs_mul, abs_of_pos hα_pos, mul_inv, mul_inv]
        have hX1 : X ^ (-θ) * X = X ^ (1 - θ) := by
          conv_lhs => rhs; rw [← Real.rpow_one X]
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        rw [← Real.rpow_neg hX_pos.le]
        calc |lam|⁻¹ * α⁻¹ * X ^ (-θ) * X = |lam|⁻¹ * (α⁻¹ * (X ^ (-θ) * X)) := by ring
          _ = |lam|⁻¹ * (α⁻¹ * X ^ (1 - θ)) := by rw [hX1]
      rw [hF_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc α⁻¹ * X ^ (1 - θ) ≤ P ^ (θ - arcDelta0 θ) * X₀ ^ (1 - θ) :=
            mul_le_mul hα_inv hX_inv (by positivity) (by positivity)
        _ = X₀ := hX₀_pow
    rw [show (2 : ℝ) ^ (q + 2) - 2 = D from rfl] at hvdc
    calc ‖∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ⌊P / (2 : ℝ) ^ m⌋₊,
            CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖
        ≤ C_vdc * (F ^ (1 / D) * X ^ (1 - ((q + 2 : ℕ) : ℝ) / D) + F⁻¹ * X) := hvdc
      _ ≤ C_vdc * (|lam| ^ (1 / D) * X₀ + |lam|⁻¹ * X₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCvdc_pos.le
      _ = B₁ * X₀ := by dsimp [B₁]; ring
  set a_seq : ℕ → ℕ := fun m ↦ ⌊P / (2 : ℝ) ^ m⌋₊
  have ha_anti : ∀ m, a_seq (m + 1) ≤ a_seq m := fun m ↦ Nat.floor_mono <|
    div_le_div_of_nonneg_left hP_pos.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hIcc_split : fracExpSum θ P (lam * α) =
      (∑ x ∈ Finset.Icc 1 ⌊X₀⌋₊, CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)) +
      (∑ x ∈ Finset.Ioc ⌊X₀⌋₊ ⌊P / (2 : ℝ) ^ M⌋₊,
        CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)) +
      (∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ M⌋₊ ⌊P⌋₊,
        CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)) := by
    have hfl1 : ⌊X₀⌋₊ ≤ ⌊P / (2 : ℝ) ^ M⌋₊ := Nat.floor_mono hXM_ge
    have hfl2 : ⌊P / (2 : ℝ) ^ M⌋₊ ≤ ⌊P⌋₊ :=
      Nat.floor_mono (div_le_self hP_pos.le (one_le_pow₀ (by norm_num)))
    have h1 : Finset.Icc 1 ⌊P⌋₊ = Finset.Icc 1 ⌊P / (2 : ℝ) ^ M⌋₊ ∪
        Finset.Ioc ⌊P / (2 : ℝ) ^ M⌋₊ ⌊P⌋₊ := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have h2 : Finset.Icc 1 ⌊P / (2 : ℝ) ^ M⌋₊ = Finset.Icc 1 ⌊X₀⌋₊ ∪
        Finset.Ioc ⌊X₀⌋₊ ⌊P / (2 : ℝ) ^ M⌋₊ := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hd1 :
        Disjoint (Finset.Icc 1 ⌊P / (2 : ℝ) ^ M⌋₊) (Finset.Ioc ⌊P / (2 : ℝ) ^ M⌋₊ ⌊P⌋₊) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    have hd2 : Disjoint (Finset.Icc 1 ⌊X₀⌋₊) (Finset.Ioc ⌊X₀⌋₊ ⌊P / (2 : ℝ) ^ M⌋₊) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    rw [fracExpSum_def, h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
  have hpart1 : ‖∑ x ∈ Finset.Icc 1 ⌊X₀⌋₊, CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ ≤ X₀ :=
    norm_sum_Icc_stdExp_le hX₀_pos.le _
  have hpart2 : ‖∑ x ∈ Finset.Ioc ⌊X₀⌋₊ ⌊P / (2 : ℝ) ^ M⌋₊,
      CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ ≤ 2 * X₀ :=
    (norm_sum_Ioc_stdExp_le (div_nonneg hP_pos.le (by positivity)) _).trans hXM_lt.le
  have hpart3 : ‖∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ M⌋₊ ⌊P⌋₊,
      CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ ≤ (M : ℝ) * B₁ * X₀ := by
    have htel := sum_Ioc_telescope_antitone ha_anti
      (fun x ↦ CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)) M
    simp only [a_seq, pow_zero, div_one] at htel
    rw [htel]
    calc ‖∑ m ∈ Finset.range M, ∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ⌊P / (2 : ℝ) ^ m⌋₊,
            CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖
        ≤ ∑ m ∈ Finset.range M, ‖∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ (m + 1)⌋₊ ⌊P / (2 : ℝ) ^ m⌋₊,
            CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range M, B₁ * X₀ := Finset.sum_le_sum hdyad_bd
      _ = (M : ℝ) * B₁ * X₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc ‖fracExpSum θ P (lam * α)‖
      ≤ ‖∑ x ∈ Finset.Icc 1 ⌊X₀⌋₊, CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ +
          ‖∑ x ∈ Finset.Ioc ⌊X₀⌋₊ ⌊P / (2 : ℝ) ^ M⌋₊,
            CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ +
          ‖∑ x ∈ Finset.Ioc ⌊P / (2 : ℝ) ^ M⌋₊ ⌊P⌋₊,
            CircleMethod.stdExp ((lam * α) * (x : ℝ) ^ θ)‖ := by
        rw [hIcc_split]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ X₀ + 2 * X₀ + (M : ℝ) * B₁ * X₀ := add_le_add (add_le_add hpart1 hpart2) hpart3
    _ = (3 + (M : ℝ) * B₁) * X₀ := by ring
    _ ≤ (3 + (Real.log P / Real.log 2) * B₁) * X₀ := by
        refine mul_le_mul_of_nonneg_right ?_ hX₀_pos.le
        have := mul_le_mul_of_nonneg_right hM_log hB₁_pos.le
        linarith
    _ ≤ C * (1 + Real.log P) * X₀ := by
        have h1 : 3 + Real.log P / Real.log 2 * B₁ ≤
            (3 + B₁ * (Real.log 2)⁻¹) * (1 + Real.log P) := by
          have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hinv : 0 ≤ B₁ * (Real.log 2)⁻¹ := by positivity
          have hexp : (3 + B₁ * (Real.log 2)⁻¹) * (1 + Real.log P) =
              3 + 3 * Real.log P + B₁ * (Real.log 2)⁻¹ +
                Real.log P / Real.log 2 * B₁ := by ring
          linarith
        exact mul_le_mul_of_nonneg_right h1 hX₀_pos.le

/-- Repaired **Lemma 4.2** (`\label{lemma2.4.2}`, `\label{eq2.4.3}`) on $\mathfrak{m}^+$: for
non-integral $\theta > 2$, $\lambda \ne 0$, and $\varepsilon > 0$, there exists $C > 0$ depending
only on $\theta$, $\lambda$, and $\varepsilon$ such that
$\sup_{\alpha \in \mathfrak{m}^+} |f(\lambda \alpha; P)| \le
C P^{1 - 4^{-\theta}/\theta + \varepsilon}$ for all $P \ge 1$. -/
theorem norm_fracExpSum_minorArcsPos_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {lam : ℝ} (hlam : lam ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ α ∈ minorArcsPos θ P,
      ‖fracExpSum θ P (lam * α)‖ ≤ C * P ^ (1 - arcDelta0 θ / θ + ε) := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_fracExpSum_minorArcsPos_le_log hθ hθ_nint hlam
  refine ⟨C₀ * (1 + ε⁻¹), by positivity, fun {P} hP α hα ↦ ?_⟩
  have hP_pos : 0 < P := by linarith
  have hlog_le : 1 + Real.log P ≤ (1 + ε⁻¹) * P ^ ε := by
    have h1 : 1 ≤ P ^ ε := Real.one_le_rpow hP hε.le
    have h2 : Real.log P ≤ P ^ ε / ε := Real.log_le_rpow_div hP_pos.le hε
    linarith [show P ^ ε / ε = ε⁻¹ * P ^ ε by ring]
  calc ‖fracExpSum θ P (lam * α)‖
      ≤ C₀ * (1 + Real.log P) * P ^ (1 - arcDelta0 θ / θ) := hbd hP α hα
    _ ≤ C₀ * ((1 + ε⁻¹) * P ^ ε) * P ^ (1 - arcDelta0 θ / θ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le hC₀.le) (by positivity)
    _ = C₀ * (1 + ε⁻¹) * P ^ (1 - arcDelta0 θ / θ + ε) := by
        rw [← mul_assoc C₀ (1 + ε⁻¹) (P ^ ε), mul_assoc (C₀ * (1 + ε⁻¹)),
          ← Real.rpow_add hP_pos]
        congr 2; ring

/-- Repaired **Lemma 4.2** on the full minor arcs $\mathfrak{m} = \mathfrak{m}^+ \cup
\mathfrak{m}^-$. -/
theorem norm_fracExpSum_minorArcs_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {lam : ℝ} (hlam : lam ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ α ∈ minorArcs θ P,
      ‖fracExpSum θ P (lam * α)‖ ≤ C * P ^ (1 - arcDelta0 θ / θ + ε) := by
  obtain ⟨C, hC, hbd⟩ := norm_fracExpSum_minorArcsPos_le hθ hθ_nint hlam hε
  refine ⟨C, hC, fun {P} hP α hα ↦ ?_⟩
  have hP_pos : 0 < P := by linarith
  rw [minorArcs_eq_union hP_pos] at hα
  rcases hα with hpos | hneg
  · exact hbd hP α hpos
  · rw [minorArcsNeg_def, Set.mem_Ioc] at hneg
    have hneg_mem : -α ∈ minorArcsPos θ P := by
      rw [minorArcsPos_def, Set.mem_Ico]
      exact ⟨by linarith, by linarith⟩
    have hnorm : ‖fracExpSum θ P (lam * α)‖ = ‖fracExpSum θ P (lam * (-α))‖ := by
      rw [← norm_star, star_fracExpSum, neg_mul_eq_mul_neg]
    rw [hnorm]
    exact hbd hP (-α) hneg_mem

end Papers.arxiv_2107_14536
