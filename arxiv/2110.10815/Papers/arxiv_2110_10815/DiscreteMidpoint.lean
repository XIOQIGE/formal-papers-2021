module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2110_10815.Defs
import Mathlib.Algebra.Ring.GeomSum

/-!
# Convergence Analysis of Modified (Midpoint) Discrete Feedback Alignment

Formalizes the 2-layer and `L`-layer modified ("midpoint") Feedback Alignment discretizations from
Section 5.2 and Appendix D.1 (`app_discreteFAconv.tex`) of `arXiv:2110.10815v1` under standard Lean
axioms.

## Main declarations

- 2-layer: `midpointTwo_snd_eq_sq_div`, `midpointTwo_step_mapsTo_Icc`,
  `midpointTwo_seq_monotone_bounded`, `midpointTwo_one_step_exact`,
  `conv_discreteFA_prefactor_counterexample`, `conv_discreteFA_global`,
  `conv_discreteFA_asymptotic_rate`.
- `L`-layer: `midpointMulti_layer_power_law`, `midpointMulti_seq_monotone_bounded`,
  `conv_discreteFA_multiL_no_eta_uniform_const`, `conv_discreteFA_multiL_counterexample`,
  `conv_discreteFA_multiL_global`, `conv_discreteFA_multiL_asymptotic_rate`.

## Source correspondence & errata

- `discrete.tex:66–95` (``, ``) and
  `app_discreteFAconv.tex` (``–``, ``,
  ``), `arXiv:2110.10815v1`.
- Errata (`arXiv:2110.10815v1`): `discrete.tex:71` (`3 λ` with asymptotic rate) and
  `discrete.tex:89–93` / `app_discreteFAconv.tex:168–170` (`η`-independent `C_λ > 0` at asymptotic
  rate); refuted and repaired in both global and asymptotic-rate forms above.
-/

public section

namespace Papers.arxiv_2110_10815

open Set
open scoped BigOperators

/-! ### 1. Polynomial Recurrence and Nonlinear Contraction Engine -/

private lemma geom_partial_sum_le_inv {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, q ^ j ≤ 1 / (1 - q) := by
  have h_id : (∑ j ∈ Finset.range t, q ^ j) * (1 - q) = 1 - q ^ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (sub_pos.mpr hq₁), h_id]; linarith [pow_nonneg hq₀ t]

private lemma asymptotic_rate_of_quadratic_defect {e : ℕ → ℝ} {emax q₀ qStar B : ℝ}
    (hemax : 0 < emax) (hq₀_nn : 0 ≤ q₀) (hq₀_lt : q₀ < 1) (hqStar : 0 < qStar) (hB : 0 ≤ B)
    (he_nn : ∀ t, 0 ≤ e t) (he_glob : ∀ t, e t ≤ emax * q₀ ^ t)
    (he_step : ∀ t, e (t + 1) ≤ e t * (qStar + B * e t)) :
    ∃ C > 0, ∀ t : ℕ, e t ≤ C * qStar ^ t := by
  let c : ℝ := B / qStar; have hc : 0 ≤ c := div_nonneg hB hqStar.le
  have h_prod : ∀ t : ℕ, e t ≤ emax * Real.exp (∑ j ∈ Finset.range t, c * e j) * qStar ^ t := by
    intro t; induction t with
    | zero => simpa using he_glob 0
    | succ t ih =>
      have h1 : qStar + B * e t = qStar * (c * e t + 1) := by
        dsimp only [c]; field_simp [hqStar.ne']; ring
      have h3 : e (t + 1) ≤ e t * (qStar * Real.exp (c * e t)) :=
        (he_step t).trans ((congrArg (e t * ·) h1).le.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hqStar.le) (he_nn t)))
      exact (h3.trans (mul_le_mul_of_nonneg_right ih
        (mul_nonneg hqStar.le (Real.exp_pos _).le))).trans_eq
        (by rw [Finset.sum_range_succ, Real.exp_add, pow_succ]; ring)
  refine ⟨emax * Real.exp (c * emax * (1 / (1 - q₀))), by positivity, fun t ↦ ?_⟩
  have hfactor : ∑ j ∈ Finset.range t, c * (emax * q₀ ^ j) =
      c * emax * ∑ j ∈ Finset.range t, q₀ ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∑ j ∈ Finset.range t, c * e j ≤ c * emax * (1 / (1 - q₀)) :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (he_glob j) hc).trans
      (hfactor.le.trans (mul_le_mul_of_nonneg_left
        (geom_partial_sum_le_inv hq₀_nn hq₀_lt t) (by positivity)))
  exact (h_prod t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hemax.le) (pow_nonneg hqStar.le t))

private lemma rpow_inv_natCast_pow {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : n ≠ 0) :
    (u ^ ((1 : ℝ) / (n : ℝ))) ^ n = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

private lemma cube_root_cubed {u : ℝ} (hu : 0 ≤ u) : (u ^ ((1 : ℝ) / 3)) ^ 3 = u := by
  simpa using rpow_inv_natCast_pow hu (by decide : (3 : ℕ) ≠ 0)

private lemma cube_root_sq {u : ℝ} (hu : 0 ≤ u) :
    (u ^ ((1 : ℝ) / 3)) ^ 2 = u ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

private lemma geom_sum₂_le_mul_pow {r x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) (m : ℕ) :
    ∑ i ∈ Finset.range m, r ^ i * x ^ (m - 1 - i) ≤ (m : ℝ) * r ^ (m - 1) := by
  have hr0 : 0 ≤ r := hx0.trans hxr
  refine (Finset.sum_le_sum (g := fun _ ↦ r ^ (m - 1)) fun i hi ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxr _) (pow_nonneg hr0 i)).trans_eq
    (by have := Finset.mem_range.mp hi; rw [← pow_add]; exact congrArg (r ^ ·) (by omega))

private lemma poly_geom_sum_bounds {γ : ℕ} (hγ : 3 ≤ γ) {r x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    r ^ (γ - 1) ≤ ∑ j ∈ Finset.range γ, r ^ j * x ^ (γ - 1 - j) ∧
      (∑ j ∈ Finset.range γ, r ^ j * x ^ (γ - 1 - j)) ≤ (γ : ℝ) * r ^ (γ - 1) ∧
      (γ : ℝ) * r ^ (γ - 1) - (∑ j ∈ Finset.range γ, r ^ j * x ^ (γ - 1 - j)) ≤
        (γ : ℝ) ^ 2 * r ^ (γ - 2) * (r - x) := by
  have hr0 : 0 ≤ r := hx0.trans hxr
  have hlow : r ^ (γ - 1) ≤ ∑ j ∈ Finset.range γ, r ^ j * x ^ (γ - 1 - j) := by
    simpa using Finset.single_le_sum (f := fun j ↦ r ^ j * x ^ (γ - 1 - j))
      (fun _ _ ↦ mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hx0 _))
      (Finset.mem_range.mpr (by omega : γ - 1 < γ))
  refine ⟨hlow, geom_sum₂_le_mul_pow hx0 hxr γ, ?_⟩
  calc
    (γ : ℝ) * r ^ (γ - 1) - ∑ j ∈ Finset.range γ, r ^ j * x ^ (γ - 1 - j)
      = ∑ j ∈ Finset.range γ, (r ^ (γ - 1) - r ^ j * x ^ (γ - 1 - j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ _j ∈ Finset.range γ, (γ : ℝ) * r ^ (γ - 2) * (r - x) := Finset.sum_le_sum fun j hj ↦ by
        have hj_lt : j < γ := Finset.mem_range.mp hj
        set m := γ - 1 - j
        rw [show r ^ (γ - 1) = r ^ j * r ^ m by rw [← pow_add]; exact congrArg (r ^ ·) (by omega),
          ← mul_sub]
        by_cases hm : m = 0
        · rw [hm, pow_zero, pow_zero, sub_self, mul_zero]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr hxr)
        · rw [← geom_sum₂_mul r x m]
          have hexp : r ^ j * (((m : ℝ) * r ^ (m - 1)) * (r - x)) =
              (m : ℝ) * r ^ (γ - 2) * (r - x) := by
            rw [show r ^ j * (((m : ℝ) * r ^ (m - 1)) * (r - x)) =
              (m : ℝ) * (r ^ j * r ^ (m - 1)) * (r - x) by ring, ← pow_add,
              show j + (m - 1) = γ - 2 by omega]
          have hm_le : (m : ℝ) ≤ (γ : ℝ) := Nat.cast_le.mpr (by omega)
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (geom_sum₂_le_mul_pow hx0 hxr m) (sub_nonneg.mpr hxr)) (pow_nonneg hr0 j)).trans
            (hexp.le.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hm_le (pow_nonneg hr0 (γ - 2))) (sub_nonneg.mpr hxr)))
    _ = (γ : ℝ) ^ 2 * r ^ (γ - 2) * (r - x) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma poly_rec_convergence {γ : ℕ} (hγ : 3 ≤ γ) {η α K lam r : ℝ} (hη₀ : 0 < η)
    (hα : 0 < α) (hK : 0 < K) (hr : 0 < r) (hKr : K * r ^ γ = lam)
    (hη : η * (α * (γ : ℝ) * (K * r ^ (γ - 1))) < 1) (x : ℕ → ℝ) (hx0_init : x 0 = 0)
    (hx_step : ∀ t, x (t + 1) = x t + η * α * (lam - K * x t ^ γ)) :
    (∀ t, 0 ≤ x t ∧ x t ≤ r ∧ x t ≤ x (t + 1)) ∧
    (∀ t, |K * x t ^ γ - lam| ≤ (γ : ℝ) * lam * (1 - η * α * K * r ^ (γ - 1)) ^ t) ∧
    (∃ C > 0, ∀ t, |K * x t ^ γ - lam| ≤
      C * (1 - η * α * (γ : ℝ) * K * r ^ (γ - 1)) ^ t) := by
  have hfac : ∀ k, r - x (k + 1) = (r - x k) *
      (1 - η * α * K * ∑ j ∈ Finset.range γ, r ^ j * x k ^ (γ - 1 - j)) := fun k ↦ by
    rw [hx_step k, ← hKr, show K * r ^ γ - K * x k ^ γ = K * (r ^ γ - x k ^ γ) by ring,
      ← geom_sum₂_mul r (x k) γ]; ring
  have h_Icc : ∀ k, x k ∈ Icc 0 r := fun k ↦ by
    induction k with
    | zero => rw [hx0_init]; exact ⟨le_rfl, hr.le⟩
    | succ k ih =>
      have hdiff : 0 ≤ lam - K * x k ^ γ := by rw [← hKr]; nlinarith [pow_le_pow_left₀ ih.1 ih.2 γ]
      obtain ⟨_, hSu, _⟩ := poly_geom_sum_bounds hγ ih.1 ih.2
      have h1 : η * α * K * (∑ j ∈ Finset.range γ, r ^ j * x k ^ (γ - 1 - j)) < 1 :=
        ((mul_le_mul_of_nonneg_left hSu (by positivity)).trans_eq (by ring)).trans_lt hη
      refine ⟨by rw [hx_step k]; exact add_nonneg ih.1 (by positivity), ?_⟩
      linarith [show 0 ≤ r - x (k + 1) by
        rw [hfac k]; exact mul_nonneg (sub_nonneg.mpr ih.2) (by linarith)]
  have h_mono : ∀ t, 0 ≤ x t ∧ x t ≤ r ∧ x t ≤ x (t + 1) := fun t ↦ by
    obtain ⟨hx0, hxr⟩ := h_Icc t
    have hdiff : 0 ≤ lam - K * x t ^ γ := by rw [← hKr]; nlinarith [pow_le_pow_left₀ hx0 hxr γ]
    exact ⟨hx0, hxr, by rw [hx_step t]; exact le_add_of_nonneg_right (by positivity)⟩
  let e : ℕ → ℝ := fun t ↦ r - x t; let q₀ : ℝ := 1 - η * α * K * r ^ (γ - 1)
  let qStar : ℝ := 1 - η * α * (γ : ℝ) * K * r ^ (γ - 1)
  have hqStar_pos : 0 < qStar := by dsimp only [qStar]; linarith
  have hge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast (by omega : 1 ≤ γ)
  have hq₀_nn : 0 ≤ q₀ := by
    dsimp only [q₀]
    linarith [mul_le_mul_of_nonneg_right hge1 (by positivity : 0 ≤ η * α * K * r ^ (γ - 1)),
      show (γ : ℝ) * (η * α * K * r ^ (γ - 1)) = η * (α * (γ : ℝ) * (K * r ^ (γ - 1))) by ring]
  have he_nn : ∀ t, 0 ≤ e t := fun t ↦ sub_nonneg.mpr (h_Icc t).2
  have herr : ∀ k, e k ≤ r * q₀ ^ k := fun k ↦ by
    induction k with
    | zero => dsimp only [e]; rw [hx0_init]; simp
    | succ k ih =>
      obtain ⟨hSl, _, _⟩ := poly_geom_sum_bounds hγ (h_Icc k).1 (h_Icc k).2
      have hle : 1 - η * α * K * ∑ j ∈ Finset.range γ, r ^ j * x k ^ (γ - 1 - j) ≤ q₀ := by
        dsimp only [q₀]; linarith [mul_le_mul_of_nonneg_left hSl (by positivity : 0 ≤ η * α * K)]
      dsimp only [e]; rw [hfac k]
      exact (mul_le_mul_of_nonneg_left hle (he_nn k)).trans
        ((mul_le_mul_of_nonneg_right ih hq₀_nn).trans_eq (by rw [pow_succ]; ring))
  have hprod : ∀ t, |K * x t ^ γ - lam| ≤ K * ((γ : ℝ) * r ^ (γ - 1)) * e t := fun t ↦ by
    have hx0 : 0 ≤ x t := (h_Icc t).1
    obtain ⟨_, hSu, _⟩ := poly_geom_sum_bounds hγ hx0 (h_Icc t).2
    have hdiff : K * x t ^ γ - lam =
        -(K * (∑ j ∈ Finset.range γ, r ^ j * x t ^ (γ - 1 - j)) * e t) := by
      dsimp only [e]; rw [← hKr, show K * x t ^ γ - K * r ^ γ = -(K * (r ^ γ - x t ^ γ)) by ring,
        ← geom_sum₂_mul r (x t) γ]; ring
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range γ, r ^ j * x t ^ (γ - 1 - j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr.le j) (pow_nonneg hx0 _)
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hK.le hsum_nn) (he_nn t))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSu hK.le) (he_nn t)
  refine ⟨h_mono, fun t ↦ ?_, ?_⟩
  · have hr_split : r ^ (γ - 1) * r = r ^ γ := by rw [← pow_succ, show γ - 1 + 1 = γ by omega]
    exact ((hprod t).trans (mul_le_mul_of_nonneg_left (herr t) (by positivity))).trans_eq
      (by rw [show K * ((γ : ℝ) * r ^ (γ - 1)) * (r * q₀ ^ t) =
        (γ : ℝ) * (K * (r ^ (γ - 1) * r)) * q₀ ^ t by ring, hr_split, hKr])
  · let B : ℝ := η * α * K * (γ : ℝ) ^ 2 * r ^ (γ - 2)
    have he_quad : ∀ t, e (t + 1) ≤ e t * (qStar + B * e t) := fun t ↦ by
      obtain ⟨_, _, hSd⟩ := poly_geom_sum_bounds hγ (h_Icc t).1 (h_Icc t).2
      dsimp only [e]; rw [hfac t]; refine mul_le_mul_of_nonneg_left ?_ (he_nn t)
      dsimp only [qStar, B]
      linarith [mul_le_mul_of_nonneg_left hSd (by positivity : 0 ≤ η * α * K)]
    have hq₀_lt : q₀ < 1 := by
      dsimp only [q₀]; linarith [show 0 < η * α * K * r ^ (γ - 1) by positivity]
    obtain ⟨Ce, hCe_pos, hCe⟩ := asymptotic_rate_of_quadratic_defect hr hq₀_nn hq₀_lt
      hqStar_pos (by dsimp only [B]; positivity) he_nn herr he_quad
    exact ⟨K * ((γ : ℝ) * r ^ (γ - 1)) * Ce, by positivity, fun t ↦
      (hprod t).trans ((mul_le_mul_of_nonneg_left (hCe t) (by positivity)).trans_eq (by ring))⟩

/-! ### 2. Two-Layer Midpoint Feedback Alignment -/

private lemma midpointTwo_snd_eq_of_ne_zero {η d lam : ℝ} (hd : d ≠ 0) (t : ℕ) :
    (midpointFASeqTwo η d lam 0 0 t).2 = (midpointFASeqTwo η d lam 0 0 t).1 ^ 2 / (2 * d) := by
  induction t with
  | zero => rw [midpointFASeqTwo_zero]; simp
  | succ t ih => rw [midpointFASeqTwo_succ]; dsimp only; rw [ih]; field_simp; ring

/-- Under zero initialization `(x₀, y₀) = (0, 0)` with `0 < d` and `0 < lam`, `y_t = x_t² / (2 d)`
and `x_{t+1} = x_t + η d lam (1 - x_t³ / r³)` where `r = (2 d lam)^{1/3}`. -/
theorem midpointTwo_snd_eq_sq_div {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) (t : ℕ) :
    (midpointFASeqTwo η d lam 0 0 t).2 = (midpointFASeqTwo η d lam 0 0 t).1 ^ 2 / (2 * d) ∧
      (midpointFASeqTwo η d lam 0 0 (t + 1)).1 =
        (midpointFASeqTwo η d lam 0 0 t).1 +
          η * d * lam * (1 - (midpointFASeqTwo η d lam 0 0 t).1 ^ 3 /
            ((2 * d * lam) ^ ((1 : ℝ) / 3)) ^ 3) := by
  have hsnd := midpointTwo_snd_eq_of_ne_zero (η := η) (lam := lam) hd.ne' t
  refine ⟨hsnd, ?_⟩
  rw [midpointFASeqTwo_succ]; dsimp only; rw [hsnd, cube_root_cubed (by positivity)]
  have hd' : d ≠ 0 := hd.ne'; have hlam' : lam ≠ 0 := hlam.ne'; field_simp

/-- For `0 < d`, `0 < lam`, and `0 < η < 2 / (3 (2 d lam)^{2/3})`, the reduced cubic update map
`x ↦ x + η d lam (1 - x³ / r³)` with `r = (2 d lam)^{1/3}` maps `[0, r]` into `[0, r]`. -/
theorem midpointTwo_step_mapsTo_Icc {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 2 / (3 * (2 * d * lam) ^ ((2 : ℝ) / 3))) :
    let r := (2 * d * lam) ^ ((1 : ℝ) / 3)
    MapsTo (fun x ↦ x + η * d * lam * (1 - x ^ 3 / r ^ 3)) (Icc 0 r) (Icc 0 r) := by
  dsimp only; intro x hx; dsimp only
  set r := (2 * d * lam) ^ ((1 : ℝ) / 3)
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hr3 : r ^ 3 = 2 * d * lam := cube_root_cubed (by positivity)
  rw [show x + η * d * lam * (1 - x ^ 3 / r ^ 3) = x + η / 2 * (r ^ 3 - x ^ 3) by
    rw [show η * d * lam = η * (2 * d * lam) / 2 by ring, ← hr3]; field_simp [hr_ne]]
  rw [← cube_root_sq (by positivity : 0 ≤ 2 * d * lam)] at hη
  have hη_bd : 3 * η * r ^ 2 < 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 3 * r ^ 2)).mp hη]
  refine ⟨by nlinarith [hx.1, pow_le_pow_left₀ hx.1 hx.2 3], ?_⟩
  have hquad : x ^ 2 + r * x + r ^ 2 ≤ 3 * r ^ 2 := by nlinarith [hx.1, hx.2]
  have hfac : r - (x + η / 2 * (r ^ 3 - x ^ 3)) =
      (r - x) * (1 - η / 2 * (x ^ 2 + r * x + r ^ 2)) := by ring
  linarith [show 0 ≤ r - (x + η / 2 * (r ^ 3 - x ^ 3)) by
    rw [hfac]; exact mul_nonneg (sub_nonneg.mpr hx.2) (by nlinarith)]

private lemma twoLayer_poly_inst {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 2 / (3 * (2 * d * lam) ^ ((2 : ℝ) / 3))) :
    (∀ t, 0 ≤ (midpointFASeqTwo η d lam 0 0 t).1 ∧
      (midpointFASeqTwo η d lam 0 0 t).1 ≤ (2 * d * lam) ^ ((1 : ℝ) / 3) ∧
      (midpointFASeqTwo η d lam 0 0 t).1 ≤ (midpointFASeqTwo η d lam 0 0 (t + 1)).1) ∧
    (∀ t, |(midpointFASeqTwo η d lam 0 0 t).2 * (midpointFASeqTwo η d lam 0 0 t).1 - lam| ≤
      3 * lam * (1 - η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3)) ^ t) ∧
    (∃ C > 0, ∀ t,
      |(midpointFASeqTwo η d lam 0 0 t).2 * (midpointFASeqTwo η d lam 0 0 t).1 - lam| ≤
        C * (1 - 3 * η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3)) ^ t) := by
  set r := (2 * d * lam) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr2 : r ^ 2 = (2 * d * lam) ^ ((2 : ℝ) / 3) := cube_root_sq (by positivity)
  have hd_inv : d * (1 / (2 * d)) = 1 / 2 := by field_simp [hd.ne']
  have hKr : (1 / (2 * d)) * r ^ 3 = lam := by
    rw [cube_root_cubed (by positivity)]; field_simp [hd.ne']
  have hη' : η * (d * ((3 : ℕ) : ℝ) * ((1 / (2 * d)) * r ^ (3 - 1))) < 1 := by
    have hbd := (lt_div_iff₀ (by positivity : 0 < 3 * (2 * d * lam) ^ ((2 : ℝ) / 3))).mp hη
    rw [show (3 - 1 : ℕ) = 2 by decide, Nat.cast_ofNat, hr2,
      show d * 3 * (1 / (2 * d) * (2 * d * lam) ^ ((2 : ℝ) / 3)) =
        3 * (d * (1 / (2 * d))) * (2 * d * lam) ^ ((2 : ℝ) / 3) by ring, hd_inv]; linarith
  obtain ⟨hmono, hglob, C, hC, hasym⟩ := poly_rec_convergence (by decide : 3 ≤ 3) hη₀ hd
    (by positivity) hr_pos hKr hη' (fun t ↦ (midpointFASeqTwo η d lam 0 0 t).1)
    (by rw [midpointFASeqTwo_zero]) (fun t ↦ by
      rw [midpointFASeqTwo_succ]; dsimp only; rw [midpointTwo_snd_eq_of_ne_zero hd.ne' t]; ring)
  have hprod : ∀ t, (1 / (2 * d)) * (midpointFASeqTwo η d lam 0 0 t).1 ^ 3 =
      (midpointFASeqTwo η d lam 0 0 t).2 * (midpointFASeqTwo η d lam 0 0 t).1 := fun t ↦ by
    rw [midpointTwo_snd_eq_of_ne_zero hd.ne' t]; ring
  have hq0 : 1 - η * d * (1 / (2 * d)) * r ^ (3 - 1) =
      1 - η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3) := by
    rw [show (3 - 1 : ℕ) = 2 by decide, hr2,
      show η * d * (1 / (2 * d)) = η * (d * (1 / (2 * d))) by ring, hd_inv]; ring
  have hqS : 1 - η * d * ((3 : ℕ) : ℝ) * (1 / (2 * d)) * r ^ (3 - 1) =
      1 - 3 * η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3) := by
    rw [show (3 - 1 : ℕ) = 2 by decide, Nat.cast_ofNat, hr2,
      show η * d * 3 * (1 / (2 * d)) = 3 * η * (d * (1 / (2 * d))) by ring, hd_inv]; ring
  exact ⟨hmono, fun t ↦ by simpa only [hprod t, Nat.cast_ofNat, hq0] using hglob t,
    ⟨C, hC, fun t ↦ by simpa only [hprod t, hqS] using hasym t⟩⟩

/-- Under zero initialization `(x₀, y₀) = (0, 0)` with `0 < d`, `0 < lam`, and admissible `η`,
`0 ≤ x_t ≤ (2 d lam)^{1/3}` and `x_t ≤ x_{t+1}` for all `t`. -/
theorem midpointTwo_seq_monotone_bounded {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 2 / (3 * (2 * d * lam) ^ ((2 : ℝ) / 3))) (t : ℕ) :
    0 ≤ (midpointFASeqTwo η d lam 0 0 t).1 ∧
      (midpointFASeqTwo η d lam 0 0 t).1 ≤ (2 * d * lam) ^ ((1 : ℝ) / 3) ∧
      (midpointFASeqTwo η d lam 0 0 t).1 ≤ (midpointFASeqTwo η d lam 0 0 (t + 1)).1 :=
  (twoLayer_poly_inst hd hlam hη₀ hη).1 t

/-- If `0 < d`, `0 < lam`, and `η = 2 / (2 d lam)^{2/3}`, the zero-initialized 2-layer midpoint
sequence reaches exact equilibrium in one step: `x_t = (2 d lam)^{1/3}` and `x_t y_t = lam`. -/
theorem midpointTwo_one_step_exact {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hη : η = 2 / (2 * d * lam) ^ ((2 : ℝ) / 3)) {t : ℕ} (ht : 1 ≤ t) :
    (midpointFASeqTwo η d lam 0 0 t).1 = (2 * d * lam) ^ ((1 : ℝ) / 3) ∧
      (midpointFASeqTwo η d lam 0 0 t).1 * (midpointFASeqTwo η d lam 0 0 t).2 = lam := by
  set r := (2 * d * lam) ^ ((1 : ℝ) / 3)
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hr3 : r ^ 3 = 2 * d * lam := cube_root_cubed (by positivity)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero =>
    have hx1 : (midpointFASeqTwo η d lam 0 0 1).1 = r := by
      rw [midpointFASeqTwo_succ, midpointFASeqTwo_zero]; dsimp only
      rw [hη, ← cube_root_sq (by positivity),
        show (0 : ℝ) + 2 / r ^ 2 * d * (lam - 0 * 0) = (2 * d * lam) / r ^ 2 by ring, ← hr3]
      field_simp
    refine ⟨hx1, ?_⟩; rw [(midpointTwo_snd_eq_sq_div hd hlam 1).1, hx1,
      show r * (r ^ 2 / (2 * d)) = r ^ 3 / (2 * d) by ring, hr3]
    have hd_ne : d ≠ 0 := hd.ne'; field_simp
  | succ k ih =>
    obtain ⟨hxk, hprod⟩ := ih (Nat.succ_pos k); rw [midpointFASeqTwo_succ]; dsimp only
    rw [show (midpointFASeqTwo η d lam 0 0 (k + 1)).2 *
      (midpointFASeqTwo η d lam 0 0 (k + 1)).1 = lam by linarith [hprod], sub_self]
    exact ⟨by linarith [hxk], by linear_combination hprod⟩

/-- Concrete rational counterexample (`d = 1`, `lam = 1 / 2`, `η = 3 / 5`, `t = 1`) showing that
prefactor `3 lam` fails with rate `1 - (3 η / 2) (2 d lam)^{2/3}` (`973 / 2000 > 3 / 20`). -/
theorem conv_discreteFA_prefactor_counterexample :
    let d : ℝ := 1; let lam : ℝ := 1 / 2; let η : ℝ := 3 / 5
    0 < d ∧ 0 < lam ∧ 0 < η ∧ η < 2 / (3 * (2 * d * lam) ^ ((2 : ℝ) / 3)) ∧
      3 * lam * (1 - 3 * η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3)) ^ 1 <
        |(midpointFASeqTwo η d lam 0 0 1).2 * (midpointFASeqTwo η d lam 0 0 1).1 - lam| := by
  dsimp only; rw [show (2 * (1 : ℝ) * (1 / 2)) ^ ((2 : ℝ) / 3) = 1 by
    rw [show (2 * (1 : ℝ) * (1 / 2)) = 1 by norm_num, Real.one_rpow],
    midpointFASeqTwo_succ, midpointFASeqTwo_zero]; dsimp only; norm_num

/-- Global linear convergence of zero-initialized 2-layer midpoint Feedback Alignment:
`|y_t x_t - lam| ≤ 3 lam (1 - (η / 2) (2 d lam)^{2/3})^t` for all `t : ℕ`. -/
theorem conv_discreteFA_global {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 2 / (3 * (2 * d * lam) ^ ((2 : ℝ) / 3))) (t : ℕ) :
    |(midpointFASeqTwo η d lam 0 0 t).2 * (midpointFASeqTwo η d lam 0 0 t).1 - lam| ≤
      3 * lam * (1 - η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3)) ^ t :=
  (twoLayer_poly_inst hd hlam hη₀ hη).2.1 t

/-- Asymptotic-rate linear convergence of zero-initialized 2-layer midpoint Feedback Alignment:
there exists `C > 0` with `|y_t x_t - lam| ≤ C (1 - (3 η / 2) (2 d lam)^{2/3})^t` for all `t`. -/
theorem conv_discreteFA_asymptotic_rate {η d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hη₀ : 0 < η) (hη : η < 2 / (3 * (2 * d * lam) ^ ((2 : ℝ) / 3))) :
    ∃ C > 0, ∀ t : ℕ,
      |(midpointFASeqTwo η d lam 0 0 t).2 * (midpointFASeqTwo η d lam 0 0 t).1 - lam| ≤
        C * (1 - 3 * η / 2 * (2 * d * lam) ^ ((2 : ℝ) / 3)) ^ t :=
  (twoLayer_poly_inst hd hlam hη₀ hη).2.2

/-! ### 3. Multi-Layer Midpoint Feedback Alignment -/

private lemma binary_telescoping_prod (a b : ℝ) (k : ℕ) :
    (b - a) * (∏ j ∈ Finset.range k, (b ^ (2 ^ j) + a ^ (2 ^ j))) = b ^ (2 ^ k) - a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul, pow_mul]; ring

private lemma sum_two_pow_fin (L : ℕ) : ∑ j : Fin L, 2 ^ j.val = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih]
    have := Nat.one_le_pow L 2 (by decide); omega

private lemma prod_filter_lt_fin {L k : ℕ} (hk : k < L) (f : ℕ → ℝ) :
    (∏ j ∈ Finset.univ.filter (· < (⟨k, hk⟩ : Fin L)), f j.val) = ∏ i ∈ Finset.range k, f i :=
  Finset.prod_bij (fun j _ ↦ j.val)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ hxy ↦ Fin.ext hxy)
    (fun i hi ↦ ⟨⟨i, Nat.lt_trans (Finset.mem_range.mp hi) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma faLayerConst_pos {L : ℕ} {d : Fin (L - 1) → ℝ} (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ)
    (ℓ : Fin L) : 0 < faLayerConst d ℓ := by
  by_cases h : ℓ.val < L - 1
  · rw [faLayerConst_of_lt d ℓ h]; exact hd ⟨ℓ.val, h⟩
  · rw [faLayerConst_last d ℓ h]; exact zero_lt_one

private lemma layerInitCoeff_pos {L : ℕ} {d : Fin (L - 1) → ℝ} (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ)
    (ℓ : Fin L) : 0 < layerInitCoeff d ℓ := by
  rcases ℓ with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [layerInitCoeff_zero]; exact zero_lt_one
    | succ k =>
      rw [layerInitCoeff_succ]
      exact mul_pos (div_pos (faLayerConst_pos hd ⟨k + 1, hk⟩)
        (mul_pos (by positivity) (faLayerConst_pos hd ⟨0, by omega⟩)))
        (Finset.prod_pos fun j hj ↦ ih j.val (Finset.mem_filter.mp hj).2 j.isLt)

private lemma layerProdConst_pos {L : ℕ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) : 0 < layerProdConst d := by
  rw [layerProdConst_def]; exact Finset.prod_pos fun ℓ _ ↦ layerInitCoeff_pos hd ℓ

/-- Under zero initialization `θ₀ = 0` for `L ≥ 2` layers with `d ℓ > 0`, every layer iterate of
the `L`-layer midpoint recurrence satisfies `θ_ℓ^{(t)} = κ_ℓ (θ_0^{(t)})^{2^ℓ}` and
`θ_0^{(t+1)} = θ_0^{(t)} + η d_0 (lam - 𝔎 (θ_0^{(t)})^{2^L - 1})`. -/
theorem midpointMulti_layer_power_law {L : ℕ} (hL : 2 ≤ L) {η : ℝ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam : ℝ} (t : ℕ) :
    (∀ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ =
      layerInitCoeff d ℓ * (midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩) ^ (2 ^ ℓ.val)) ∧
    midpointFASeqMulti η d lam 0 (t + 1) ⟨0, by omega⟩ =
      midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ + η * faLayerConst d ⟨0, by omega⟩ *
        (lam - layerProdConst d *
          (midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩) ^ (2 ^ L - 1)) := by
  have hL0 : 0 < L := by omega
  have hd0_pos : 0 < faLayerConst d ⟨0, hL0⟩ := faLayerConst_pos hd ⟨0, hL0⟩
  have h_inv : ∀ n : ℕ, ∀ ℓ : Fin L, midpointFASeqMulti η d lam 0 n ℓ =
      layerInitCoeff d ℓ * (midpointFASeqMulti η d lam 0 n ⟨0, hL0⟩) ^ (2 ^ ℓ.val) := fun n ↦ by
    induction n with
    | zero => intro ℓ; rw [midpointFASeqMulti_zero]; simp [zero_pow (by positivity : 2 ^ ℓ.val ≠ 0)]
    | succ n ihn =>
      set a := midpointFASeqMulti η d lam 0 n ⟨0, hL0⟩
      set b := midpointFASeqMulti η d lam 0 (n + 1) ⟨0, hL0⟩
      set err := lam - ∏ j : Fin L, midpointFASeqMulti η d lam 0 n j
      have hη_err : η * err = (b - a) / faLayerConst d ⟨0, hL0⟩ := by
        rw [eq_div_iff hd0_pos.ne']; dsimp only [a, b, err]
        rw [midpointFASeqMulti_succ_apply,
          show Finset.univ.filter (· < (⟨0, hL0⟩ : Fin L)) = ∅ by ext x; simp [Fin.lt_def],
          Finset.prod_empty, mul_one]; ring
      intro ⟨k, hk⟩
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        cases k with
        | zero => rw [layerInitCoeff_zero]; simp [b]
        | succ k =>
          rw [midpointFASeqMulti_succ_apply, ihn ⟨k + 1, hk⟩]
          let S := Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L))
          have hcongr : (∏ j ∈ S, (midpointFASeqMulti η d lam 0 (n + 1) j +
              midpointFASeqMulti η d lam 0 n j) / 2) =
              ∏ j ∈ S, layerInitCoeff d j * ((b ^ (2 ^ j.val) + a ^ (2 ^ j.val)) / 2) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [ihk j.val (Finset.mem_filter.mp hj).2 j.isLt, ihn j]; dsimp only [a, b]; ring
          have hmid : (∏ j ∈ S, (midpointFASeqMulti η d lam 0 (n + 1) j +
              midpointFASeqMulti η d lam 0 n j) / 2) = (∏ j ∈ S, layerInitCoeff d j) *
              ((∏ i ∈ Finset.range (k + 1), (b ^ (2 ^ i) + a ^ (2 ^ i))) / (2 : ℝ) ^ (k + 1)) := by
            rw [hcongr, Finset.prod_mul_distrib,
              prod_filter_lt_fin hk (fun i ↦ (b ^ (2 ^ i) + a ^ (2 ^ i)) / 2),
              Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
          dsimp only [err] at hη_err
          rw [show η * faLayerConst d ⟨k + 1, hk⟩ *
              (∏ j ∈ S, (midpointFASeqMulti η d lam 0 (n + 1) j +
                midpointFASeqMulti η d lam 0 n j) / 2) *
              (lam - ∏ j : Fin L, midpointFASeqMulti η d lam 0 n j) =
            faLayerConst d ⟨k + 1, hk⟩ *
              (∏ j ∈ S, (midpointFASeqMulti η d lam 0 (n + 1) j +
                midpointFASeqMulti η d lam 0 n j) / 2) *
              (η * (lam - ∏ j : Fin L, midpointFASeqMulti η d lam 0 n j)) by ring, hη_err, hmid,
            show faLayerConst d ⟨k + 1, hk⟩ * ((∏ j ∈ S, layerInitCoeff d j) *
              ((∏ i ∈ Finset.range (k + 1), (b ^ (2 ^ i) + a ^ (2 ^ i))) / (2 : ℝ) ^ (k + 1))) *
              ((b - a) / faLayerConst d ⟨0, hL0⟩) =
              ((faLayerConst d ⟨k + 1, hk⟩ / ((2 : ℝ) ^ (k + 1) * faLayerConst d ⟨0, hL0⟩)) *
                ∏ j ∈ S, layerInitCoeff d j) *
              ((b - a) * ∏ i ∈ Finset.range (k + 1), (b ^ (2 ^ i) + a ^ (2 ^ i))) by ring,
            ← layerInitCoeff_succ d k hk, binary_telescoping_prod]; ring
  refine ⟨h_inv t, ?_⟩
  rw [midpointFASeqMulti_succ_apply,
    show Finset.univ.filter (· < (⟨0, hL0⟩ : Fin L)) = ∅ by ext x; simp [Fin.lt_def],
    Finset.prod_empty, mul_one, Finset.prod_congr rfl fun j _ ↦ h_inv t j,
    Finset.prod_mul_distrib, ← layerProdConst_def, Finset.prod_pow_eq_pow_sum, sum_two_pow_fin]

private lemma midpointMulti_prod_eq {L : ℕ} (hL : 2 ≤ L) {η : ℝ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam : ℝ} (t : ℕ) :
    (∏ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ) =
      layerProdConst d * (midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩) ^ (2 ^ L - 1) := by
  have hinv := (midpointMulti_layer_power_law hL hd (η := η) (lam := lam) t).1
  rw [Finset.prod_congr rfl fun ℓ _ ↦ hinv ℓ, Finset.prod_mul_distrib, ← layerProdConst_def,
    Finset.prod_pow_eq_pow_sum, sum_two_pow_fin]

private lemma multiL_root_identities {L : ℕ} (hL : 2 ≤ L) {K lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) :
    let r := (lam / K) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))
    3 ≤ 2 ^ L - 1 ∧ ((2 ^ L - 1 : ℕ) : ℝ) = (2 ^ L - 1 : ℝ) ∧ (0 : ℝ) < (2 ^ L - 1 : ℝ) ∧
      0 < r ∧ K * r ^ (2 ^ L - 1) = lam ∧
      K * r ^ (2 ^ L - 2) = (K * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) := by
  dsimp only; let γ : ℕ := 2 ^ L - 1
  have h2L : 4 ≤ 2 ^ L := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hL)
  have hγ_pos : 0 < γ := by omega
  have hγ_cast : (γ : ℝ) = (2 ^ L - 1 : ℝ) := by
    dsimp only [γ]; rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  set r := (lam / K) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))
  have hr_pow : r ^ γ = lam / K := by
    dsimp only [r]; rw [← hγ_cast]; exact rpow_inv_natCast_pow (div_nonneg hlam.le hK.le) hγ_pos.ne'
  refine ⟨by omega, hγ_cast, by rw [← hγ_cast]; positivity,
    Real.rpow_pos_of_pos (div_pos hlam hK) _, by rw [hr_pow, mul_div_cancel₀ lam hK.ne'], ?_⟩
  rw [show 2 ^ L - 2 = γ - 1 by omega]
  refine (pow_left_inj₀ (by positivity) (by positivity) hγ_pos.ne').mp ?_
  have hrhs : ((K * lam ^ (γ - 1)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ^ γ = K * lam ^ (γ - 1) := by
    rw [← hγ_cast]; exact rpow_inv_natCast_pow (by positivity) hγ_pos.ne'
  rw [hrhs, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hr_pow, div_pow,
    show K ^ γ = K * K ^ (γ - 1) by rw [← pow_succ', show γ - 1 + 1 = γ by omega], mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ hK.ne')]

private lemma multiL_poly_inst {L : ℕ} (hL : 2 ≤ L) {η : ℝ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam : ℝ} (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 1 / (faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
      (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)))) :
    (∀ t, 0 ≤ midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ ∧
      midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ ≤
        (lam / layerProdConst d) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) ∧
      midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ ≤
        midpointFASeqMulti η d lam 0 (t + 1) ⟨0, by omega⟩) ∧
    (∀ t, |(∏ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ) - lam| ≤
      (2 ^ L - 1 : ℝ) * lam *
        (1 - η * faLayerConst d ⟨0, by omega⟩ *
          (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ^ t) ∧
    (∃ C > 0, ∀ t, |(∏ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ) - lam| ≤
      C * (1 - η * faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
        (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ^ t) := by
  have hL0 : 0 < L := by omega
  have hK : 0 < layerProdConst d := layerProdConst_pos hd
  have hd0 : 0 < faLayerConst d ⟨0, hL0⟩ := faLayerConst_pos hd ⟨0, hL0⟩
  obtain ⟨hγ3, hγ_cast, h2L_pos, hr_pos, hKr, hKderiv⟩ := multiL_root_identities hL hK hlam
  set r := (lam / layerProdConst d) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))
  have hsub : 2 ^ L - 1 - 1 = 2 ^ L - 2 := by omega
  have hη' : η * (faLayerConst d ⟨0, hL0⟩ * ((2 ^ L - 1 : ℕ) : ℝ) *
      (layerProdConst d * r ^ (2 ^ L - 1 - 1))) < 1 := by
    rw [hsub, hKderiv, hγ_cast]; exact (lt_div_iff₀ (by positivity)).mp hη
  obtain ⟨hmono, hglob, C, hC, hasym⟩ := poly_rec_convergence hγ3 hη₀ hd0 hK hr_pos hKr hη'
    (fun t ↦ midpointFASeqMulti η d lam 0 t ⟨0, hL0⟩) (by rw [midpointFASeqMulti_zero]; rfl)
    (fun t ↦ (midpointMulti_layer_power_law hL hd (η := η) (lam := lam) t).2)
  have hq0 : 1 - η * faLayerConst d ⟨0, hL0⟩ * layerProdConst d * r ^ (2 ^ L - 1 - 1) =
      1 - η * faLayerConst d ⟨0, hL0⟩ *
        (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) := by
    rw [hsub, ← hKderiv]; ring
  have hqS : 1 - η * faLayerConst d ⟨0, hL0⟩ * ((2 ^ L - 1 : ℕ) : ℝ) *
      layerProdConst d * r ^ (2 ^ L - 1 - 1) =
      1 - η * faLayerConst d ⟨0, hL0⟩ * (2 ^ L - 1 : ℝ) *
        (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) := by
    rw [hsub, ← hKderiv, hγ_cast]; ring
  refine ⟨hmono, fun t ↦ ?_, ⟨C, hC, fun t ↦ ?_⟩⟩
  · rw [midpointMulti_prod_eq hL hd t]; simpa only [hγ_cast, hq0] using hglob t
  · rw [midpointMulti_prod_eq hL hd t]; simpa only [hqS] using hasym t

/-- Under zero initialization `θ₀ = 0` for `L ≥ 2` layers with `d ℓ > 0`, `lam > 0`, and admissible
`η`, `0 ≤ θ_0^{(t)} ≤ (lam / 𝔎)^{1 / (2^L - 1)}` and `θ_0^{(t)} ≤ θ_0^{(t+1)}` for all `t : ℕ`. -/
theorem midpointMulti_seq_monotone_bounded {L : ℕ} (hL : 2 ≤ L) {η : ℝ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam : ℝ} (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 1 / (faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
      (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)))) (t : ℕ) :
    0 ≤ midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ ∧
      midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ ≤
        (lam / layerProdConst d) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) ∧
      midpointFASeqMulti η d lam 0 t ⟨0, by omega⟩ ≤
        midpointFASeqMulti η d lam 0 (t + 1) ⟨0, by omega⟩ :=
  (multiL_poly_inst hL hd hlam hη₀ hη).1 t

/-- General refutation of a step-size-independent prefactor `C_lam > 0` with the asymptotic rate in
`L`-layer midpoint FA: for every `L ≥ 2`, `d ℓ > 0`, `lam > 0`, `K_cand > 0`, and `C_lam > 0`,
some admissible `η` and `t ∈ {1, 2}` violate the `C_lam`-prefactor bound. -/
theorem conv_discreteFA_multiL_no_eta_uniform_const {L : ℕ} (hL : 2 ≤ L)
    {d : Fin (L - 1) → ℝ} (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam K_cand C_lam : ℝ}
    (hlam : 0 < lam) (hK : 0 < K_cand) (hC : 0 < C_lam) :
    ∃ η : ℝ, ∃ t : ℕ, 0 < η ∧
      η < 1 / (faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
        (K_cand * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ∧
      (t = 1 ∨ t = 2) ∧
      C_lam * (1 - η * faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
        (K_cand * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ^ t <
        |(∏ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ) - lam| := by
  let γ : ℕ := 2 ^ L - 1; have hL0 : 0 < L := by omega
  have hKact : 0 < layerProdConst d := layerProdConst_pos hd
  have hd0 : 0 < faLayerConst d ⟨0, hL0⟩ := faLayerConst_pos hd ⟨0, hL0⟩
  obtain ⟨hγ3, _, h2L_pos, _, _, _⟩ := multiL_root_identities hL hK hlam
  let A := faLayerConst d ⟨0, hL0⟩ * (2 ^ L - 1 : ℝ) *
    (K_cand * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))
  have hA_pos : 0 < A := by positivity
  let ηStar := 1 / A; have hηStar_pos : 0 < ηStar := div_pos one_pos hA_pos
  let r₀ := ηStar * faLayerConst d ⟨0, hL0⟩ * lam; have hr₀_pos : 0 < r₀ := by positivity
  let u := layerProdConst d * r₀ ^ γ; have hu_pos : 0 < u := by positivity
  have hx1_eq : ∀ η : ℝ,
      midpointFASeqMulti η d lam 0 1 ⟨0, hL0⟩ = η * faLayerConst d ⟨0, hL0⟩ * lam := fun η ↦ by
    rw [(midpointMulti_layer_power_law hL hd (η := η) (lam := lam) 0).2, midpointFASeqMulti_zero]
    simp [zero_pow (by omega : 2 ^ L - 1 ≠ 0)]
  have heta_props : ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      0 < (1 - δ) * ηStar ∧ (1 - δ) * ηStar < 1 / A ∧
        1 - ((1 - δ) * ηStar) * faLayerConst d ⟨0, hL0⟩ * (2 ^ L - 1 : ℝ) *
          (K_cand * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) = δ ∧
        (∏ ℓ : Fin L, midpointFASeqMulti ((1 - δ) * ηStar) d lam 0 1 ℓ) = (1 - δ) ^ γ * u := by
    intro δ hδ0 hδ1
    refine ⟨mul_pos (sub_pos.mpr hδ1) hηStar_pos, by dsimp only [ηStar]; nlinarith, ?_, ?_⟩
    · have hηA : ((1 - δ) * ηStar) * A = 1 - δ := by dsimp only [ηStar]; field_simp [hA_pos.ne']
      linarith [show ((1 - δ) * ηStar) * faLayerConst d ⟨0, hL0⟩ * (2 ^ L - 1 : ℝ) *
        (K_cand * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)) = ((1 - δ) * ηStar) * A by
          dsimp only [A]; ring]
    · rw [midpointMulti_prod_eq hL hd 1, hx1_eq]
      change layerProdConst d * (((1 - δ) * ηStar) * faLayerConst d ⟨0, hL0⟩ * lam) ^ γ =
        (1 - δ) ^ γ * (layerProdConst d * r₀ ^ γ)
      rw [show ((1 - δ) * ηStar) * faLayerConst d ⟨0, hL0⟩ * lam = (1 - δ) * r₀ by
        dsimp only [r₀]; ring, mul_pow]; ring
  by_cases hu_eq : u = lam
  · let δ := min (1 / 6 : ℝ) (lam / (2 * C_lam)); have hδ6 : δ ≤ 1 / 6 := min_le_left _ _
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hlam (by positivity))
    obtain ⟨hη0, hηA, hbase, _⟩ := heta_props hδ0 (by linarith)
    let η := (1 - δ) * ηStar; refine ⟨η, 2, hη0, hηA, Or.inr rfl, ?_⟩
    rw [hbase, midpointMulti_prod_eq hL hd 2]
    have hx2_eq : midpointFASeqMulti η d lam 0 2 ⟨0, hL0⟩ =
        (1 - δ) * (1 + (1 - (1 - δ) ^ γ)) * r₀ := by
      rw [(midpointMulti_layer_power_law hL hd (η := η) (lam := lam) 1).2, hx1_eq η]
      have hx1_r0 : η * faLayerConst d ⟨0, hL0⟩ * lam = (1 - δ) * r₀ := by dsimp only [η, r₀]; ring
      change η * faLayerConst d ⟨0, hL0⟩ * lam + η * faLayerConst d ⟨0, hL0⟩ *
        (lam - layerProdConst d * (η * faLayerConst d ⟨0, hL0⟩ * lam) ^ γ) =
        (1 - δ) * (1 + (1 - (1 - δ) ^ γ)) * r₀
      rw [hx1_r0, mul_pow, show layerProdConst d * ((1 - δ) ^ γ * r₀ ^ γ) = (1 - δ) ^ γ * u by
        dsimp only [u]; ring, hu_eq]; ring
    have hpow3 : (1 - δ) ^ γ ≤ (1 - δ) ^ 3 := by
      rw [show γ = 3 + (γ - 3) by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (by linarith) 3)
        (pow_le_one₀ (by linarith) (by linarith))
    have hfac_ge : 1 + δ ≤ (1 - δ) * (1 + (1 - (1 - δ) ^ γ)) := by
      have h2 : 0 ≤ δ * ((1 - 6 * δ) + δ ^ 2 * (4 - δ)) :=
        mul_nonneg hδ0.le (add_nonneg (by linarith) (mul_nonneg (sq_nonneg δ) (by linarith)))
      linarith [show (1 - δ) * (1 + (1 - (1 - δ) ^ 3)) - (1 + δ) =
        δ * ((1 - 6 * δ) + δ ^ 2 * (4 - δ)) by ring,
        mul_le_mul_of_nonneg_left (by linarith : 1 + (1 - (1 - δ) ^ 3) ≤
          1 + (1 - (1 - δ) ^ γ)) (by linarith : 0 ≤ 1 - δ)]
    have hx2_ge : (1 + δ) * r₀ ≤ midpointFASeqMulti η d lam 0 2 ⟨0, hL0⟩ := by
      rw [hx2_eq]; exact mul_le_mul_of_nonneg_right hfac_ge hr₀_pos.le
    have h1d_pow : 1 + δ ≤ (1 + δ) ^ γ := by
      rw [show γ = 1 + (γ - 1) by omega, pow_add, pow_one]
      exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    have hp2_ge : (1 + δ) * lam ≤
        layerProdConst d * (midpointFASeqMulti η d lam 0 2 ⟨0, hL0⟩) ^ γ := by
      calc (1 + δ) * lam = (1 + δ) * u := by rw [hu_eq]
        _ ≤ (1 + δ) ^ γ * u := mul_le_mul_of_nonneg_right h1d_pow hu_pos.le
        _ = layerProdConst d * ((1 + δ) * r₀) ^ γ := by
            dsimp only [u, r₀]; rw [mul_pow, mul_pow, mul_pow]; ring
        _ ≤ layerProdConst d * (midpointFASeqMulti η d lam 0 2 ⟨0, hL0⟩) ^ γ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx2_ge γ) hKact.le
    have hCδ : C_lam * δ ≤ lam / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
    have hCδ2 : C_lam * δ ^ 2 < lam * δ := by
      rw [sq, ← mul_assoc]; exact mul_lt_mul_of_pos_right (by linarith) hδ0
    change C_lam * δ ^ 2 < |layerProdConst d * (midpointFASeqMulti η d lam 0 2 ⟨0, hL0⟩) ^ γ - lam|
    rw [abs_of_nonneg (by linarith [mul_pos hδ0 hlam, hp2_ge])]; linarith
  · have hdiff_pos : 0 < |u - lam| := abs_sub_pos.mpr hu_eq
    have hdenom_pos : 0 < (γ : ℝ) * u + C_lam := by positivity
    let δ := min (1 / 2 : ℝ) (|u - lam| / (2 * ((γ : ℝ) * u + C_lam)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hdiff_pos (by positivity))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨hη0, hηA, hbase, hp1⟩ := heta_props hδ0 hδ1
    refine ⟨(1 - δ) * ηStar, 1, hη0, hηA, Or.inl rfl, ?_⟩
    rw [hbase, pow_one, hp1]
    have hbern : 1 - (γ : ℝ) * δ ≤ (1 - δ) ^ γ := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) γ
    have hp1_ge : u - ((γ : ℝ) * u) * δ ≤ (1 - δ) ^ γ * u := by
      linarith [mul_le_mul_of_nonneg_right hbern hu_pos.le,
        show (1 - (γ : ℝ) * δ) * u = u - ((γ : ℝ) * u) * δ by ring]
    have hp1_le : (1 - δ) ^ γ * u ≤ u :=
      mul_le_of_le_one_left hu_pos.le (pow_le_one₀ (by linarith) (by linarith))
    have hcanc : ((γ : ℝ) * u + C_lam) * (|u - lam| / (2 * ((γ : ℝ) * u + C_lam))) =
        |u - lam| / 2 := by field_simp [hdenom_pos.ne']
    have hsmall : ((γ : ℝ) * u) * δ + C_lam * δ ≤ |u - lam| / 2 := by
      linarith [(mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) _) hdenom_pos.le).trans_eq
        hcanc, show ((γ : ℝ) * u + C_lam) * δ = ((γ : ℝ) * u) * δ + C_lam * δ by ring]
    have htri := abs_sub_le u ((1 - δ) ^ γ * u) lam
    rw [abs_of_nonneg (by linarith : 0 ≤ u - (1 - δ) ^ γ * u)] at htri; linarith

/-- Concrete `L = 3` counterexample (`d = (1, 4)`, `lam = 1`, `η = 1 / 8`, `t = 1`,
`7 / 8 < 2097151 / 2097152`) refuting prefactor `(2^3 - 1) lam` at the asymptotic rate. -/
theorem conv_discreteFA_multiL_counterexample :
    let d : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 else 4
    let lam : ℝ := 1; let η : ℝ := 1 / 8
    (∀ ℓ : Fin 2, 0 < d ℓ) ∧ 0 < lam ∧ 0 < η ∧
      η < 1 / (faLayerConst (L := 3) d ⟨0, by decide⟩ * (2 ^ 3 - 1 : ℝ) *
        (layerProdConst (L := 3) d * lam ^ (2 ^ 3 - 2)) ^ ((1 : ℝ) / (2 ^ 3 - 1 : ℝ))) ∧
      (2 ^ 3 - 1 : ℝ) * lam *
          (1 - η * faLayerConst (L := 3) d ⟨0, by decide⟩ * (2 ^ 3 - 1 : ℝ) *
            (layerProdConst (L := 3) d * lam ^ (2 ^ 3 - 2)) ^ ((1 : ℝ) / (2 ^ 3 - 1 : ℝ))) ^ 1 <
        |(∏ ℓ : Fin 3, midpointFASeqMulti η d lam 0 1 ℓ) - lam| := by
  dsimp only; set d : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 else 4
  have hd : ∀ ℓ : Fin 2, 0 < d ℓ := fun ℓ ↦ by fin_cases ℓ <;> dsimp [d] <;> norm_num
  have hd0 : faLayerConst (L := 3) d ⟨0, by decide⟩ = 1 :=
    faLayerConst_of_lt (L := 3) d ⟨0, by decide⟩ (by decide)
  have hc0 : layerInitCoeff (L := 3) d ⟨0, by decide⟩ = 1 :=
    layerInitCoeff_zero (L := 3) d (by decide)
  have hc1 : layerInitCoeff (L := 3) d ⟨1, by decide⟩ = 2 := by
    rw [layerInitCoeff_succ (L := 3) d 0 (by decide),
      faLayerConst_of_lt (L := 3) d ⟨1, by decide⟩ (by decide), hd0,
      show Finset.univ.filter (· < (⟨1, by decide⟩ : Fin 3)) = {⟨0, by decide⟩} by decide,
      Finset.prod_singleton, hc0]; dsimp [d]; norm_num
  have hc2 : layerInitCoeff (L := 3) d ⟨2, by decide⟩ = 1 / 2 := by
    rw [layerInitCoeff_succ (L := 3) d 1 (by decide),
      faLayerConst_last (L := 3) d ⟨2, by decide⟩ (by decide), hd0,
      show Finset.univ.filter (· < (⟨2, by decide⟩ : Fin 3)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} by decide,
      Finset.prod_pair (by decide), hc0, hc1]; norm_num
  have hK : layerProdConst (L := 3) d = 1 := by
    rw [layerProdConst_def, Fin.prod_univ_three]
    change layerInitCoeff (L := 3) d ⟨0, by decide⟩ * layerInitCoeff (L := 3) d ⟨1, by decide⟩ *
      layerInitCoeff (L := 3) d ⟨2, by decide⟩ = 1; rw [hc0, hc1, hc2]; norm_num
  have hx1 : midpointFASeqMulti (L := 3) (1 / 8) d 1 0 1 ⟨0, by decide⟩ = 1 / 8 := by
    have hstep := (midpointMulti_layer_power_law (by decide : 2 ≤ 3) hd (η := (1 / 8 : ℝ))
      (lam := (1 : ℝ)) 0).2
    rw [midpointFASeqMulti_zero, hd0, hK] at hstep; norm_num at hstep; exact hstep
  have hprod1 : (∏ ℓ : Fin 3, midpointFASeqMulti (1 / 8) d 1 0 1 ℓ) = (1 / 8 : ℝ) ^ 7 := by
    rw [midpointMulti_prod_eq (by decide : 2 ≤ 3) hd 1, hK, hx1]; norm_num
  rw [hd0, hK, hprod1, show ((1 : ℝ) * (1 : ℝ) ^ (2 ^ 3 - 2)) ^ ((1 : ℝ) / (2 ^ 3 - 1 : ℝ)) = 1 by
    rw [show (1 : ℝ) * (1 : ℝ) ^ (2 ^ 3 - 2) = 1 by norm_num, Real.one_rpow]]
  exact ⟨hd, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Global linear convergence of zero-initialized `L`-layer midpoint Feedback Alignment:
`|(∏_ℓ θ_ℓ^{(t)}) - lam| ≤ (2^L - 1) lam (1 - η d_0 (𝔎 lam^{2^L - 2})^{1 / (2^L - 1)})^t`. -/
theorem conv_discreteFA_multiL_global {L : ℕ} (hL : 2 ≤ L) {η : ℝ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam : ℝ} (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 1 / (faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
      (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)))) (t : ℕ) :
    |(∏ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ) - lam| ≤
      (2 ^ L - 1 : ℝ) * lam *
        (1 - η * faLayerConst d ⟨0, by omega⟩ *
          (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ^ t :=
  (multiL_poly_inst hL hd hlam hη₀ hη).2.1 t

/-- Asymptotic-rate linear convergence of zero-initialized `L`-layer midpoint Feedback Alignment
at contraction factor `1 - η d_0 (2^L - 1) (𝔎 lam^{2^L - 2})^{1 / (2^L - 1)}`. -/
theorem conv_discreteFA_multiL_asymptotic_rate {L : ℕ} (hL : 2 ≤ L) {η : ℝ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ ℓ : Fin (L - 1), 0 < d ℓ) {lam : ℝ} (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη : η < 1 / (faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
      (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ)))) :
    ∃ C > 0, ∀ t : ℕ,
      |(∏ ℓ : Fin L, midpointFASeqMulti η d lam 0 t ℓ) - lam| ≤
        C * (1 - η * faLayerConst d ⟨0, by omega⟩ * (2 ^ L - 1 : ℝ) *
          (layerProdConst d * lam ^ (2 ^ L - 2)) ^ ((1 : ℝ) / (2 ^ L - 1 : ℝ))) ^ t :=
  (multiL_poly_inst hL hd hlam hη₀ hη).2.2

end Papers.arxiv_2110_10815

end
