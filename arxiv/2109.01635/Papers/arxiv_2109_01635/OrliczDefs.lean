module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orlicz Norms, Online `L₁` Sensitivities, and Online Coresets (`arXiv:2109.01635`)

Core definitions and norm properties for Section 2 of Braverman–Wei–Zhou (`arXiv:2109.01635`):
Orlicz loss functions (`main.tex:418`), weighted and unweighted Orlicz norms (`main.tex:417`),
online `L₁` sensitivities (`main.tex:421-425`), and online coresets (`main.tex:559-561`).

## Main definitions

- `Papers.arxiv_2109_01635.OrliczFunction`: strictly increasing, convex, even loss function with
  `G(0) = 0` and quadratic growth `G(y) / G(x) ≤ C_G (y / x)²`.
- `Papers.arxiv_2109_01635.weightedOrliczModular`, `weightedOrliczNorm`, `orliczNorm`:
  weighted and unweighted Orlicz norms.
- `Papers.arxiv_2109_01635.onlineL1Sensitivity`: online `L₁` row sensitivity.
- `Papers.arxiv_2109_01635.IsOnlineCoreset`: prefix-preserving weighted-row coreset.

## Main results

- `Papers.arxiv_2109_01635.weightedOrliczNorm_spec`: existence and uniqueness of `α > 0` solving
  `∑ i, w i * G (|y i| / α) = 1`.
- `Papers.arxiv_2109_01635.weightedOrliczNorm_add_le`, `weightedOrliczNorm_smul`: triangle
  inequality and absolute homogeneity.
-/

public section

namespace Papers.arxiv_2109_01635

open Finset Set
open scoped BigOperators

/-- An **Orlicz loss function** `G : ℝ → ℝ` satisfying the standing assumptions of Section 2
(`main.tex:418`, citing Song–Woodruff–Yang–Zhang–Zhou 2019). -/
@[ext]
structure OrliczFunction where
  /-- Underlying real function. -/
  toFun : ℝ → ℝ
  /-- Strictly increasing on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn toFun (Set.Ici 0)
  /-- Convex on `[0, ∞)`. -/
  convexOn : ConvexOn ℝ (Set.Ici 0) toFun
  /-- Vanishes at `0`. -/
  map_zero : toFun 0 = 0
  /-- Evenness: `G(-x) = G(x)`. -/
  even : ∀ x, toFun (-x) = toFun x
  /-- Quadratic growth condition `∃ C_G > 0, ∀ 0 < x < y, G(y) / G(x) ≤ C_G (y / x)²`. -/
  quadGrowth : ∃ C > 0, ∀ {x y : ℝ}, 0 < x → x < y →
    toFun y / toFun x ≤ C * (y / x) ^ 2

instance : FunLike OrliczFunction ℝ ℝ where
  coe G := G.toFun
  coe_injective G₁ G₂ h := by
    cases G₁; cases G₂; congr 1

namespace OrliczFunction

variable (G : OrliczFunction)

@[simp]
theorem apply_zero : G 0 = 0 := G.map_zero

theorem apply_neg (x : ℝ) : G (-x) = G x := G.even x

theorem apply_abs (x : ℝ) : G |x| = G x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, G.apply_neg]

theorem apply_pos {x : ℝ} (hx : 0 < x) : 0 < G x := by
  have h : G 0 < G x := G.strictMonoOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
  rwa [G.apply_zero] at h

theorem apply_nonneg (x : ℝ) : 0 ≤ G x := by
  rw [← G.apply_abs]
  rcases eq_or_lt_of_le (abs_nonneg x) with h | h
  · rw [← h, G.apply_zero]
  · exact (G.apply_pos h).le

/-- Slope monotonicity on `(0, ∞)`: `G(x) / x ≤ G(y) / y` for `0 < x ≤ y`. -/
theorem div_le_div_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    G x / x ≤ G y / y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have ht0 : 0 ≤ x / y := div_nonneg hx.le hy.le
  have ht1 : x / y ≤ 1 := (div_le_one hy).mpr hxy
  have hconv : G ((1 - x / y) * 0 + (x / y) * y) ≤ (1 - x / y) * G 0 + (x / y) * G y :=
    G.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.le (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [mul_zero, zero_add, G.apply_zero] at hconv
  rw [div_mul_cancel₀ x hy.ne'] at hconv
  rw [div_le_div_iff₀ hx hy]
  have h := mul_le_mul_of_nonneg_right hconv hy.le
  have h1 : x / y * G y * y = G y * x := by field_simp [hy.ne']
  linarith

/-- Sub-homogeneity on `[0, 1]`: `G(t * x) ≤ t * G(x)` for `0 ≤ t ≤ 1` and `0 ≤ x`. -/
theorem map_mul_le_of_le_one {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    G (t * x) ≤ t * G x := by
  have hconv : G ((1 - t) * 0 + t * x) ≤ (1 - t) * G 0 + t * G x :=
    G.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx (sub_nonneg.mpr ht1) ht0 (by ring)
  simpa [G.apply_zero] using hconv

/-- Super-homogeneity on `[1, ∞)`: `t * G(x) ≤ G(t * x)` for `1 ≤ t` and `0 ≤ x`. -/
theorem mul_map_le_of_one_le {t x : ℝ} (ht : 1 ≤ t) (hx : 0 ≤ x) :
    t * G x ≤ G (t * x) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h := G.map_mul_le_of_le_one (t := t⁻¹) (x := t * x)
    (inv_nonneg.mpr ht_pos.le) (inv_le_one_of_one_le₀ ht) (mul_nonneg ht_pos.le hx)
  rw [inv_mul_cancel_left₀ ht_pos.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ht_pos.le
  rwa [mul_inv_cancel_left₀ ht_pos.ne'] at h2

/-- Continuity of an Orlicz function on `[0, ∞)`. -/
theorem continuousOn_Ici : ContinuousOn G (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hG1 : 0 < G 1 := G.apply_pos zero_lt_one
    refine ⟨min 1 (ε / (2 * G 1)), lt_min zero_lt_one (by positivity), fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy] at hdist
    have hy1 : y ≤ 1 := (hdist.trans_le (min_le_left _ _)).le
    have hy2 : y < ε / (2 * G 1) := hdist.trans_le (min_le_right _ _)
    rw [Real.dist_eq, G.apply_zero, sub_zero, abs_of_nonneg (G.apply_nonneg y)]
    have hle : G y ≤ y * G 1 := by simpa using G.map_mul_le_of_le_one hy hy1 zero_le_one
    calc
      G y ≤ y * G 1 := hle
      _ < (ε / (2 * G 1)) * G 1 := mul_lt_mul_of_pos_right hy2 hG1
      _ = ε / 2 := by field_simp [hG1.ne']
      _ < ε := half_lt_self hε
  · have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    have hcont_oi : ContinuousOn G (Set.Ioi 0) :=
      G.convexOn.continuousOn_interior.mono (by simp)
    have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := hopen.mem_nhds hx_pos
    exact (hcont_oi.continuousAt hnhds).continuousWithinAt

/-- The standard `L_2` Orlicz function `G(t) = t²`. -/
def sq : OrliczFunction where
  toFun t := t ^ 2
  strictMonoOn a ha b hb hab := by
    change a ^ 2 < b ^ 2
    nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
  convexOn := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  map_zero := by norm_num
  even x := by ring
  quadGrowth := ⟨1, zero_lt_one, fun {_ _} _ _ ↦ by
    rw [one_mul, div_pow]⟩

theorem sq_apply (t : ℝ) : sq t = t ^ 2 := by
  rfl

/-- The standard `L_1` Orlicz function `G(t) = |t|`. -/
def abs : OrliczFunction where
  toFun t := |t|
  strictMonoOn a ha b hb hab := by
    change |a| < |b|
    rwa [abs_of_nonneg (Set.mem_Ici.mp ha), abs_of_nonneg (Set.mem_Ici.mp hb)]
  convexOn := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [abs_of_nonneg (Set.mem_Ici.mp hx), abs_of_nonneg (Set.mem_Ici.mp hy),
      abs_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
  map_zero := abs_zero
  even x := abs_neg x
  quadGrowth := ⟨1, zero_lt_one, fun {x y} hx hxy ↦ by
    have hy : 0 < y := hx.trans hxy
    rw [one_mul, abs_of_pos hx, abs_of_pos hy]
    have h1 : 1 ≤ y / x := (one_le_div hx).mpr hxy.le
    nlinarith [div_pos hy hx]⟩

theorem abs_apply (t : ℝ) : abs t = |t| := by
  rfl

end OrliczFunction

/-- Weighted Orlicz modular `∑ i, w i * G (|y i| / α)`. -/
@[expose]
noncomputable def weightedOrliczModular {m : ℕ} (G : OrliczFunction) (w y : Fin m → ℝ)
    (α : ℝ) : ℝ :=
  ∑ i : Fin m, w i * G (|y i| / α)

theorem weightedOrliczModular_eq {m : ℕ} (G : OrliczFunction) (w y : Fin m → ℝ) (α : ℝ) :
    weightedOrliczModular G w y α = ∑ i : Fin m, w i * G (|y i| / α) := rfl

/-- **Weighted Orlicz norm** `‖y‖_{G, w}`: `0` if `w i * |y i| = 0` for all `i`, and otherwise the
unique `α > 0` such that `∑ i, w i * G (|y i| / α) = 1` (`main.tex:417`, `main.tex:559-561`). -/
@[expose]
noncomputable def weightedOrliczNorm {m : ℕ} (G : OrliczFunction) (w y : Fin m → ℝ) : ℝ := by
  classical
  exact if ∃ i : Fin m, 0 < w i ∧ y i ≠ 0 then
    sInf {α : ℝ | 0 < α ∧ weightedOrliczModular G w y α ≤ 1}
  else 0

theorem weightedOrliczNorm_eq_zero_of_not_exists {m : ℕ} (G : OrliczFunction) {w y : Fin m → ℝ}
    (h : ¬∃ i : Fin m, 0 < w i ∧ y i ≠ 0) : weightedOrliczNorm G w y = 0 := by
  classical simp [weightedOrliczNorm, h]

theorem weightedOrliczNorm_congr {m : ℕ} (G : OrliczFunction) {w₁ w₂ y₁ y₂ : Fin m → ℝ}
    (hmod : ∀ α, weightedOrliczModular G w₁ y₁ α = weightedOrliczModular G w₂ y₂ α)
    (hex : (∃ i : Fin m, 0 < w₁ i ∧ y₁ i ≠ 0) ↔ (∃ i : Fin m, 0 < w₂ i ∧ y₂ i ≠ 0)) :
    weightedOrliczNorm G w₁ y₁ = weightedOrliczNorm G w₂ y₂ := by
  classical simp only [weightedOrliczNorm, hex, hmod]

/-- **Unweighted Orlicz norm** `‖y‖_G` (`main.tex:417`). -/
@[expose]
noncomputable def orliczNorm {m : ℕ} (G : OrliczFunction) (y : Fin m → ℝ) : ℝ :=
  weightedOrliczNorm G (fun _ ↦ 1) y

theorem orliczNorm_eq {m : ℕ} (G : OrliczFunction) (y : Fin m → ℝ) :
    orliczNorm G y = weightedOrliczNorm G (fun _ ↦ 1) y := rfl

theorem weightedOrliczModular_strictAntiOn {m : ℕ} (G : OrliczFunction) {w y : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0) :
    StrictAntiOn (weightedOrliczModular G w y) (Set.Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨i₀, hwi₀, hyi₀⟩ := hne
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have hle : |y i| / b ≤ |y i| / a :=
      div_le_div_of_nonneg_left (abs_nonneg _) ha hab.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (G.strictMonoOn (div_nonneg (abs_nonneg _) hb.le)
        (div_nonneg (abs_nonneg _) ha.le) hlt).le
  · refine mul_lt_mul_of_pos_left ?_ hwi₀
    have hlt : |y i₀| / b < |y i₀| / a :=
      div_lt_div_of_pos_left (abs_pos.mpr hyi₀) ha hab
    exact G.strictMonoOn (div_nonneg (abs_nonneg _) hb.le)
      (div_nonneg (abs_nonneg _) ha.le) hlt

theorem weightedOrliczModular_continuousOn {m : ℕ} (G : OrliczFunction) (w y : Fin m → ℝ) :
    ContinuousOn (weightedOrliczModular G w y) (Set.Ioi 0) := by
  unfold weightedOrliczModular
  have hterm : ∀ i : Fin m, ContinuousOn (fun α ↦ w i * G (|y i| / α)) (Set.Ioi 0) := fun i ↦
    continuousOn_const.mul <|
      G.continuousOn_Ici.comp
        (continuousOn_const.div continuousOn_id fun a ha ↦ (Set.mem_Ioi.mp ha).ne')
        (fun a ha ↦ div_nonneg (abs_nonneg _) (Set.mem_Ioi.mp ha).le)
  have hsum : ∀ s : Finset (Fin m),
      ContinuousOn (fun α ↦ ∑ i ∈ s, w i * G (|y i| / α)) (Set.Ioi 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih =>
      have heq : (fun α ↦ ∑ j ∈ insert i s, w j * G (|y j| / α)) =
          fun α ↦ w i * G (|y i| / α) + ∑ j ∈ s, w j * G (|y j| / α) := by
        ext α; exact Finset.sum_insert hi
      rw [heq]
      exact (hterm i).add ih
  exact hsum Finset.univ

/-- Existence and uniqueness of the solution `α > 0` to `∑ i, w i * G (|y i| / α) = 1`,
equalling `weightedOrliczNorm G w y` (`main.tex:417`). -/
theorem weightedOrliczNorm_spec {m : ℕ} (G : OrliczFunction) {w y : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0) :
    0 < weightedOrliczNorm G w y ∧
      weightedOrliczModular G w y (weightedOrliczNorm G w y) = 1 ∧
      ∀ α : ℝ, 0 < α → weightedOrliczModular G w y α = 1 → α = weightedOrliczNorm G w y := by
  obtain ⟨i₀, hwi₀, hyi₀⟩ := hne
  have hG1 : 0 < G 1 := G.apply_pos zero_lt_one
  have hex_lo : ∃ a > 0, 1 ≤ weightedOrliczModular G w y a := by
    let t : ℝ := max 1 (1 / (w i₀ * G 1))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    refine ⟨|y i₀| / t, div_pos (abs_pos.mpr hyi₀) ht_pos, ?_⟩
    have hterm : 1 ≤ w i₀ * G (|y i₀| / (|y i₀| / t)) := by
      rw [div_div_cancel₀ (abs_pos.mpr hyi₀).ne']
      have hGt : t * G 1 ≤ G t := by simpa using G.mul_map_le_of_one_le ht1 zero_le_one
      have ht2 : 1 / (w i₀ * G 1) ≤ t := le_max_right _ _
      calc
        (1 : ℝ) = w i₀ * ((1 / (w i₀ * G 1)) * G 1) := by field_simp [hwi₀.ne', hG1.ne']
        _ ≤ w i₀ * (t * G 1) := by gcongr
        _ ≤ w i₀ * G t := by gcongr
    have hsingle := Finset.single_le_sum (f := fun i ↦ w i * G (|y i| / (|y i₀| / t)))
      (fun i _ ↦ mul_nonneg (hw i) (G.apply_nonneg _)) (Finset.mem_univ i₀)
    exact hterm.trans hsingle
  have hex_hi : ∃ b > 0, weightedOrliczModular G w y b ≤ 1 := by
    let W : ℝ := (∑ i : Fin m, w i * |y i|) + 1
    have hW : 0 < W := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)) zero_lt_one
    let M : ℝ := max (∑ i : Fin m, |y i|) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let b : ℝ := max M (W * G 1)
    have hb_pos : 0 < b := lt_of_lt_of_le hM (le_max_left _ _)
    refine ⟨b, hb_pos, ?_⟩
    have hle : weightedOrliczModular G w y b ≤ (∑ i : Fin m, w i * |y i|) / b * G 1 := by
      rw [weightedOrliczModular, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hratio_le1 : |y i| / b ≤ 1 := by
        rw [div_le_one hb_pos]
        have h1 : |y i| ≤ ∑ j : Fin m, |y j| :=
          Finset.single_le_sum (f := fun j : Fin m ↦ |y j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
        exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hGi : G (|y i| / b) ≤ (|y i| / b) * G 1 := by
        simpa using G.map_mul_le_of_le_one (div_nonneg (abs_nonneg _) hb_pos.le)
          hratio_le1 zero_le_one
      calc
        w i * G (|y i| / b) ≤ w i * ((|y i| / b) * G 1) :=
          mul_le_mul_of_nonneg_left hGi (hw i)
        _ = w i * |y i| / b * G 1 := by ring
    refine hle.trans ?_
    have hWb : W * G 1 ≤ b := le_max_right _ _
    have hsum_le : ∑ i : Fin m, w i * |y i| ≤ W := by linarith
    calc
      (∑ i : Fin m, w i * |y i|) / b * G 1 ≤ W / b * G 1 := by gcongr
      _ = (W * G 1) / b := by ring
      _ ≤ 1 := (div_le_one hb_pos).mpr hWb
  obtain ⟨a, ha_pos, ha_ge⟩ := hex_lo
  obtain ⟨b, hb_pos, hb_le⟩ := hex_hi
  have hab : a ≤ b := by
    by_contra hba
    push Not at hba
    have hlt := weightedOrliczModular_strictAntiOn G hw ⟨i₀, hwi₀, hyi₀⟩ hb_pos ha_pos hba
    linarith
  have hcont_ab : ContinuousOn (weightedOrliczModular G w y) (Set.Icc a b) :=
    (weightedOrliczModular_continuousOn G w y).mono fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ :=
    intermediate_value_Icc' hab hcont_ab ⟨hb_le, ha_ge⟩
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le ha_pos hα₀_mem.1
  have huniq : ∀ α : ℝ, 0 < α → weightedOrliczModular G w y α = 1 → α = α₀ := by
    intro α hα hα_eq
    rcases lt_trichotomy α α₀ with hlt | rfl | hgt
    · exact False.elim ((weightedOrliczModular_strictAntiOn G hw ⟨i₀, hwi₀, hyi₀⟩
        hα hα₀_pos hlt).ne (hα₀_eq.trans hα_eq.symm))
    · rfl
    · exact False.elim ((weightedOrliczModular_strictAntiOn G hw ⟨i₀, hwi₀, hyi₀⟩
        hα₀_pos hα hgt).ne (hα_eq.trans hα₀_eq.symm))
  have hnorm_eq : weightedOrliczNorm G w y = α₀ := by
    have hex : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0 := ⟨i₀, hwi₀, hyi₀⟩
    unfold weightedOrliczNorm
    simp only [hex, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, fun t ht ↦ ht.1.le⟩ ⟨hα₀_pos, hα₀_eq.le⟩
    · refine le_csInf ⟨α₀, hα₀_pos, hα₀_eq.le⟩ fun t ht ↦ ?_
      by_contra hlt
      push Not at hlt
      have hgt := weightedOrliczModular_strictAntiOn G hw ⟨i₀, hwi₀, hyi₀⟩ ht.1 hα₀_pos hlt
      linarith [ht.2]
  rw [hnorm_eq]
  exact ⟨hα₀_pos, hα₀_eq, huniq⟩

theorem weightedOrliczNorm_nonneg {m : ℕ} (G : OrliczFunction) {w y : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ weightedOrliczNorm G w y := by
  classical
  by_cases hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
  · exact (weightedOrliczNorm_spec G hw hne).1.le
  · simp [weightedOrliczNorm, hne]

theorem weightedOrliczNorm_le_iff {m : ℕ} (G : OrliczFunction) {w y : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) {α : ℝ} (hα : 0 < α) :
    weightedOrliczNorm G w y ≤ α ↔ weightedOrliczModular G w y α ≤ 1 := by
  classical
  by_cases hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
  · obtain ⟨hpos, heq, _⟩ := weightedOrliczNorm_spec G hw hne
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact heq.le
      · exact ((weightedOrliczModular_strictAntiOn G hw hne hpos hα hlt).trans_eq heq).le
    · intro hmod
      by_contra hgt
      push Not at hgt
      have hlt := weightedOrliczModular_strictAntiOn G hw hne hα hpos hgt
      linarith
  · have hzero : weightedOrliczNorm G w y = 0 := by simp [weightedOrliczNorm, hne]
    have hmod0 : weightedOrliczModular G w y α = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hwi : 0 < w i
      · have hyi : y i = 0 := by
          by_contra hne'
          exact hne ⟨i, hwi, hne'⟩
        simp [hyi]
      · have hwi0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
        simp [hwi0]
    simp [hzero, hmod0, hα.le]

/-- Triangle inequality for the weighted Orlicz norm. -/
theorem weightedOrliczNorm_add_le {m : ℕ} (G : OrliczFunction) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x y : Fin m → ℝ) :
    weightedOrliczNorm G w (x + y) ≤ weightedOrliczNorm G w x + weightedOrliczNorm G w y := by
  classical
  by_cases hxy : ∃ i : Fin m, 0 < w i ∧ (x + y) i ≠ 0
  · by_cases hx : ∃ i : Fin m, 0 < w i ∧ x i ≠ 0
    · by_cases hy : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
      · obtain ⟨hax, heqx, _⟩ := weightedOrliczNorm_spec G hw hx
        obtain ⟨hay, heqy, _⟩ := weightedOrliczNorm_spec G hw hy
        set ax := weightedOrliczNorm G w x
        set ay := weightedOrliczNorm G w y
        have hab : 0 < ax + ay := add_pos hax hay
        rw [weightedOrliczNorm_le_iff G hw hab]
        have hle : weightedOrliczModular G w (x + y) (ax + ay) ≤
            (ax / (ax + ay)) * weightedOrliczModular G w x ax +
              (ay / (ax + ay)) * weightedOrliczModular G w y ay := by
          unfold weightedOrliczModular
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri : |x i + y i| / (ax + ay) ≤
              (ax / (ax + ay)) * (|x i| / ax) + (ay / (ax + ay)) * (|y i| / ay) := by
            have heq : (ax / (ax + ay)) * (|x i| / ax) + (ay / (ax + ay)) * (|y i| / ay) =
                (|x i| + |y i|) / (ax + ay) := by field_simp [hax.ne', hay.ne', hab.ne']
            rw [heq]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) hab.le
          have hmono : G (|x i + y i| / (ax + ay)) ≤
              G ((ax / (ax + ay)) * (|x i| / ax) + (ay / (ax + ay)) * (|y i| / ay)) := by
            rcases eq_or_lt_of_le htri with heq | hlt
            · rw [heq]
            · exact (G.strictMonoOn (div_nonneg (abs_nonneg _) hab.le)
                (add_nonneg (mul_nonneg (div_nonneg hax.le hab.le)
                  (div_nonneg (abs_nonneg _) hax.le))
                  (mul_nonneg (div_nonneg hay.le hab.le)
                    (div_nonneg (abs_nonneg _) hay.le)))
                hlt).le
          have hconv := G.convexOn.2
            (show (|x i| / ax) ∈ Set.Ici (0 : ℝ) from div_nonneg (abs_nonneg _) hax.le)
            (show (|y i| / ay) ∈ Set.Ici (0 : ℝ) from div_nonneg (abs_nonneg _) hay.le)
            (div_nonneg hax.le hab.le)
            (div_nonneg hay.le hab.le) (by field_simp [hab.ne'])
          simp only [smul_eq_mul] at hconv
          have hcomb := hmono.trans hconv
          calc
            w i * G (|(x + y) i| / (ax + ay))
                ≤ w i * ((ax / (ax + ay)) * G (|x i| / ax) +
                    (ay / (ax + ay)) * G (|y i| / ay)) :=
                  mul_le_mul_of_nonneg_left hcomb (hw i)
            _ = ax / (ax + ay) * (w i * G (|x i| / ax)) +
                  ay / (ax + ay) * (w i * G (|y i| / ay)) := by ring
        calc
          weightedOrliczModular G w (x + y) (ax + ay)
              ≤ (ax / (ax + ay)) * 1 + (ay / (ax + ay)) * 1 := by simpa [heqx, heqy] using hle
          _ = 1 := by field_simp [hab.ne']
      · have hy0 : ∀ i, 0 < w i → y i = 0 := fun i hi ↦ by
          by_contra hne; exact hy ⟨i, hi, hne⟩
        have heq_mod :
            ∀ α, weightedOrliczModular G w (x + y) α = weightedOrliczModular G w x α := by
          intro α
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hwi : 0 < w i
          · simp [hy0 i hwi]
          · have h0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
            simp [h0]
        have hny : weightedOrliczNorm G w y = 0 := by
          unfold weightedOrliczNorm
          simp [hy]
        have hnx : weightedOrliczNorm G w (x + y) = weightedOrliczNorm G w x := by
          unfold weightedOrliczNorm
          simp only [hxy, hx, ↓reduceIte, heq_mod]
        linarith
    · have hx0 : ∀ i, 0 < w i → x i = 0 := fun i hi ↦ by
        by_contra hne; exact hx ⟨i, hi, hne⟩
      have hy : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0 := by
        obtain ⟨i, hwi, hne⟩ := hxy
        exact ⟨i, hwi, by simpa [hx0 i hwi] using hne⟩
      have heq_mod :
          ∀ α, weightedOrliczModular G w (x + y) α = weightedOrliczModular G w y α := by
        intro α
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hwi : 0 < w i
        · simp [hx0 i hwi]
        · have h0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
          simp [h0]
      have hnx : weightedOrliczNorm G w x = 0 := by
        unfold weightedOrliczNorm
        simp [hx]
      have hny : weightedOrliczNorm G w (x + y) = weightedOrliczNorm G w y := by
        unfold weightedOrliczNorm
        simp only [hxy, hy, ↓reduceIte, heq_mod]
      linarith
  · have h0 : weightedOrliczNorm G w (x + y) = 0 := by
      unfold weightedOrliczNorm
      simp only [hxy, ↓reduceIte]
    rw [h0]
    exact add_nonneg (weightedOrliczNorm_nonneg G hw) (weightedOrliczNorm_nonneg G hw)

/-- Absolute homogeneity of the weighted Orlicz norm. -/
theorem weightedOrliczNorm_smul {m : ℕ} (G : OrliczFunction) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (c : ℝ) (y : Fin m → ℝ) :
    weightedOrliczNorm G w (c • y) = |c| * weightedOrliczNorm G w y := by
  classical
  by_cases hc : c = 0
  · subst hc
    unfold weightedOrliczNorm
    simp
  · by_cases hy : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
    · have hcy : ∃ i : Fin m, 0 < w i ∧ (c • y) i ≠ 0 := by
        obtain ⟨i, hwi, hyi⟩ := hy
        exact ⟨i, hwi, mul_ne_zero hc hyi⟩
      obtain ⟨ha, heqa, _⟩ := weightedOrliczNorm_spec G hw hy
      obtain ⟨_, _, huniq⟩ := weightedOrliczNorm_spec G hw hcy
      have hpos : 0 < |c| * weightedOrliczNorm G w y := mul_pos (abs_pos.mpr hc) ha
      have hmod : weightedOrliczModular G w (c • y) (|c| * weightedOrliczNorm G w y) = 1 := by
        rw [← heqa]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        rw [mul_div_mul_left _ _ (abs_pos.mpr hc).ne']
      exact (huniq _ hpos hmod).symm
    · have hcy : ¬∃ i : Fin m, 0 < w i ∧ (c • y) i ≠ 0 := by
        rintro ⟨i, hwi, hne⟩
        exact hy ⟨i, hwi, right_ne_zero_of_mul hne⟩
      unfold weightedOrliczNorm
      simp only [hy, hcy, ↓reduceIte, mul_zero]

/-- For `G(t) = t²`, the weighted Orlicz norm equals `√(∑ i, w i * (y i)²)`. -/
theorem weightedOrliczNorm_sq {m : ℕ} {w y : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedOrliczNorm OrliczFunction.sq w y = Real.sqrt (∑ i : Fin m, w i * (y i) ^ 2) := by
  classical
  by_cases hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
  · obtain ⟨i₀, hwi₀, hyi₀⟩ := hne
    have hsum_pos : 0 < ∑ i : Fin m, w i * (y i) ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) ?_
      exact ⟨i₀, Finset.mem_univ i₀, mul_pos hwi₀ (sq_pos_of_ne_zero hyi₀)⟩
    have hrt_pos : 0 < Real.sqrt (∑ i : Fin m, w i * (y i) ^ 2) := Real.sqrt_pos.mpr hsum_pos
    obtain ⟨_, _, huniq⟩ := weightedOrliczNorm_spec OrliczFunction.sq hw ⟨i₀, hwi₀, hyi₀⟩
    symm
    refine huniq _ hrt_pos ?_
    unfold weightedOrliczModular
    simp only [OrliczFunction.sq_apply, div_pow, sq_abs, Real.sq_sqrt hsum_pos.le]
    have hmul : ∑ i : Fin m, w i * ((y i) ^ 2 / ∑ j : Fin m, w j * (y j) ^ 2) =
        (∑ i : Fin m, w i * (y i) ^ 2) / ∑ j : Fin m, w j * (y j) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, div_self hsum_pos.ne']
  · have hsum0 : ∑ i : Fin m, w i * (y i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hwi : 0 < w i
      · have hyi : y i = 0 := by by_contra h; exact hne ⟨i, hwi, h⟩
        simp [hyi]
      · have h0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
        simp [h0]
    unfold weightedOrliczNorm
    simp [hne, hsum0]

/-- For `G(t) = |t|`, the weighted Orlicz norm equals `∑ i, w i * |y i|`. -/
theorem weightedOrliczNorm_abs {m : ℕ} {w y : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedOrliczNorm OrliczFunction.abs w y = ∑ i : Fin m, w i * |y i| := by
  classical
  by_cases hne : ∃ i : Fin m, 0 < w i ∧ y i ≠ 0
  · obtain ⟨i₀, hwi₀, hyi₀⟩ := hne
    have hsum_pos : 0 < ∑ i : Fin m, w i * |y i| := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)) ?_
      exact ⟨i₀, Finset.mem_univ i₀, mul_pos hwi₀ (abs_pos.mpr hyi₀)⟩
    obtain ⟨_, _, huniq⟩ := weightedOrliczNorm_spec OrliczFunction.abs hw ⟨i₀, hwi₀, hyi₀⟩
    symm
    refine huniq _ hsum_pos ?_
    unfold weightedOrliczModular
    simp only [OrliczFunction.abs_apply, abs_div, abs_abs, abs_of_pos hsum_pos]
    have hmul : ∑ i : Fin m, w i * (|y i| / ∑ j : Fin m, w j * |y j|) =
        (∑ i : Fin m, w i * |y i|) / ∑ j : Fin m, w j * |y j| := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, div_self hsum_pos.ne']
  · have hsum0 : ∑ i : Fin m, w i * |y i| = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hwi : 0 < w i
      · have hyi : y i = 0 := by by_contra h; exact hne ⟨i, hwi, h⟩
        simp [hyi]
      · have h0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
        simp [h0]
    unfold weightedOrliczNorm
    simp [hne, hsum0]

/-- **Online `L₁` sensitivity** of row `i` of `A ∈ ℝ^{n × d}` (`main.tex:421-425`). -/
@[expose]
noncomputable def onlineL1Sensitivity {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin d → ℝ,
    0 < (∑ j ∈ Finset.univ.filter (· ≤ i), |∑ k : Fin d, A j k * x k|) ∧
    r = |∑ k : Fin d, A i k * x k| /
      (∑ j ∈ Finset.univ.filter (· ≤ i), |∑ k : Fin d, A j k * x k|)}

theorem onlineL1Sensitivity_eq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    onlineL1Sensitivity A i =
      sSup {r : ℝ | ∃ x : Fin d → ℝ,
        0 < (∑ j ∈ Finset.univ.filter (· ≤ i), |∑ k : Fin d, A j k * x k|) ∧
        r = |∑ k : Fin d, A i k * x k| /
          (∑ j ∈ Finset.univ.filter (· ≤ i), |∑ k : Fin d, A j k * x k|)} := rfl

theorem onlineL1Sensitivity_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    0 ≤ onlineL1Sensitivity A i := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, hpos, rfl⟩
  exact div_nonneg (abs_nonneg _) hpos.le

theorem onlineL1Sensitivity_le_one {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    onlineL1Sensitivity A i ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨x, hpos, rfl⟩
  rw [div_le_one hpos]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ |∑ k : Fin d, A j k * x k|)
    (fun j _ ↦ abs_nonneg _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

/-- **Online Coreset** (`main.tex:559-561`): nonnegative row weights `w : Fin n → ℝ` whose
prefixes approximate `f` on every prefix `A_i` (`i ∈ [n]`) within `(1 ± ε)`. -/
@[expose]
def IsOnlineCoreset {n d : ℕ} (f : (Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ → ℝ)
    (ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ w i) ∧
    ∀ k : Fin n,
      let prefA : Fin n → ℝ := fun j ↦ if j ≤ k then 1 else 0
      let prefW : Fin n → ℝ := fun j ↦ if j ≤ k then w j else 0
      |f prefW A - f prefA A| ≤ ε * f prefA A

theorem isOnlineCoreset_iff {n d : ℕ} (f : (Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ → ℝ)
    (ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) :
    IsOnlineCoreset f ε A w ↔
      (∀ i : Fin n, 0 ≤ w i) ∧
        ∀ k : Fin n,
          |f (fun j ↦ if j ≤ k then w j else 0) A - f (fun j ↦ if j ≤ k then 1 else 0) A| ≤
            ε * f (fun j ↦ if j ≤ k then 1 else 0) A := Iff.rfl

end Papers.arxiv_2109_01635
