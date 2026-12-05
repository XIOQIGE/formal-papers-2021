module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Papers.arxiv_2102_00445.PolyominoesRecurrences

/-!
# Section 3: Kernel Equations for $\mathcal{CP}^{bt}$ and $\mathcal{CP}^t$ / $\mathcal{CP}^b$

Formalization of the first half of Section 3 of `arXiv:2102.00445v1` (`main.tex` lines 407–540,
606) under standard Lean axioms: catalytic summation over `y`-graded families, the closed-form
bivariate series $G^{bt}(u; x, y, p, q)$ (`\eqref{eq1Gbu}`), the kernel equation
`\eqref{eq1Gu}` and Lemma 3.1 (`\label{lem1u}`, `\eqref{eq1Gu1}`) for $G^t(u; x, y, p, q)$,
and $(p, q)$-swap symmetry $G^b(u; x, y, p, q) = G^t(u; x, y, q, p)$.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries Papers.arxiv_2102_00445

/-! ### 1. `BivSeries` Unit Infrastructure -/

private lemma bivCoeff_sub (m k : ℕ) (S₁ S₂ : BivSeries) :
    bivCoeff m k (S₁ - S₂) = bivCoeff m k S₁ - bivCoeff m k S₂ := by simp [bivCoeff_def]

lemma sec3_bivCoeff_zero_zero (S : BivSeries) :
    bivCoeff 0 0 S = PowerSeries.constantCoeff (PowerSeries.constantCoeff S) := by
  rw [bivCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_zero_eq_constantCoeff]

lemma sec3_isUnit_bivSeries_iff {S : BivSeries} : IsUnit S ↔ IsUnit (bivCoeff 0 0 S) := by
  rw [sec3_bivCoeff_zero_zero]
  exact PowerSeries.isUnit_iff_constantCoeff.trans PowerSeries.isUnit_iff_constantCoeff

lemma sec3_isUnit_one_sub_ySer_mul (u : BivSeries) : IsUnit (1 - ySer * u) := by
  rw [sec3_isUnit_bivSeries_iff, sec3_bivCoeff_zero_zero]; simp [ySer_def]

lemma sec3_xSer_ne_zero : (xSer : BivSeries) ≠ 0 := fun h ↦ by
  have hc : bivCoeff 1 0 xSer = 0 := by rw [h, bivCoeff_zero]
  rw [xSer_def, bivCoeff_def] at hc; simp at hc

lemma sec3_ySer_ne_zero : (ySer : BivSeries) ≠ 0 := fun h ↦ by
  have hc : bivCoeff 0 1 ySer = 0 := by rw [h, bivCoeff_zero]
  rw [ySer_def, bivCoeff_def] at hc; simp at hc

private lemma sec3_one_sub_ySer_ne_zero : (1 - ySer : BivSeries) ≠ 0 := by
  simpa [mul_one] using (sec3_isUnit_one_sub_ySer_mul 1).ne_zero

/-! ### 2. Catalytic Summation Helpers and Equation `\eqref{eq1Gbu}` -/

/-- Predicate asserting that the coefficient of $y^j$ in $F(a)$ vanishes for $j < a$. -/
abbrev Sec3IsYGraded (F : ℕ → BivSeries) : Prop := ∀ a m j, j < a → bivCoeff m j (F a) = 0

lemma sec3IsYGraded_G_bt_a : Sec3IsYGraded G_bt_a :=
  fun _ _ _ h ↦ by rw [G_bt_a_def]; exact bivCoeff_genSeriesOf_eq_zero_of_lt _ _ h
lemma sec3IsYGraded_G_t_a : Sec3IsYGraded G_t_a :=
  fun _ _ _ h ↦ by rw [G_t_a_def]; exact bivCoeff_genSeriesOf_eq_zero_of_lt _ _ h
lemma sec3IsYGraded_G_b_a : Sec3IsYGraded G_b_a :=
  fun _ _ _ h ↦ by rw [G_b_a_def]; exact bivCoeff_genSeriesOf_eq_zero_of_lt _ _ h
lemma sec3IsYGraded_G_a : Sec3IsYGraded G_a :=
  fun _ _ _ h ↦ by rw [G_a_def]; exact bivCoeff_genSeriesOf_eq_zero_of_lt _ _ h

lemma sec3IsYGraded_add {F₁ F₂ : ℕ → BivSeries}
    (h₁ : Sec3IsYGraded F₁) (h₂ : Sec3IsYGraded F₂) :
    Sec3IsYGraded (fun a ↦ F₁ a + F₂ a) := fun a m j h ↦ by
  rw [bivCoeff_add, h₁ a m j h, h₂ a m j h, add_zero]

lemma sec3IsYGraded_const_mul {F : ℕ → BivSeries} (hF : Sec3IsYGraded F) (c : BivSeries) :
    Sec3IsYGraded (fun a ↦ c * F a) := fun _ _ _ h ↦ bivCoeff_mul_eq_zero_of_gt hF c h

private lemma bivCoeff_ySer_pow_mul_eq_zero {d m j : ℕ} (hjd : j < d) (S : BivSeries) :
    bivCoeff m j (ySer ^ d * S) = 0 := by
  rw [ySer_def, ← map_pow, bivCoeff_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have := Finset.mem_antidiagonal.mp hpq
  rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]

private lemma bivCoeff_mul_eq_zero_of_low_zero {C D : BivSeries} {m k : ℕ}
    (hD : ∀ m' k', k' ≤ k → bivCoeff m' k' D = 0) : bivCoeff m k (C * D) = 0 := by
  simp only [bivCoeff_def, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  have hz := hD p.2 q.2 (by have := Finset.mem_antidiagonal.mp hq; omega)
  rw [bivCoeff_def] at hz; rw [hz, mul_zero]

private lemma bivCoeff_mul_graded_prod_eq_zero {K H : ℕ → BivSeries}
    (hK : Sec3IsYGraded K) (hH : Sec3IsYGraded H) {d s m j : ℕ} (hj : j < d + s) (U : BivSeries) :
    bivCoeff m j (U * (K d * H s)) = 0 := by
  refine bivCoeff_mul_eq_zero_of_low_zero fun m' j' hj' ↦ ?_
  simp only [bivCoeff_def, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  have := Finset.mem_antidiagonal.mp hq
  rcases lt_or_ge q.1 d with hqd | hqd
  · have hz := hK d p.1 q.1 hqd; rw [bivCoeff_def] at hz; rw [hz, zero_mul]
  · have hz := hH s p.2 q.2 (by omega); rw [bivCoeff_def] at hz; rw [hz, mul_zero]

lemma sec3_bivCoeff_mul_evalU_eq_sum_Icc {F : ℕ → BivSeries} (hF : Sec3IsYGraded F)
    (C u : BivSeries) (m k N : ℕ) (hkN : k ≤ N) :
    bivCoeff m k (C * evalU F u) = bivCoeff m k (C * ∑ a ∈ Finset.Icc 1 N, F a * u ^ (a - 1)) := by
  rw [← sub_eq_zero, ← bivCoeff_sub, ← mul_sub]
  refine bivCoeff_mul_eq_zero_of_low_zero fun m' k' hk' ↦ ?_
  rw [bivCoeff_sub, coeff_evalU_eq_sum_Icc hF u (hk'.trans hkN), bivCoeff_sum, sub_self]

lemma sec3_evalU_congr_pos {F₁ F₂ : ℕ → BivSeries} (h : ∀ a, 1 ≤ a → F₁ a = F₂ a)
    (u : BivSeries) : evalU F₁ u = evalU F₂ u :=
  bivSeries_ext fun _ _ ↦ by
    rw [evalU_def, evalU_def, bivCoeff_mk, bivCoeff_mk]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [h a (Finset.mem_Icc.mp ha).1]

lemma sec3_evalU_add (F₁ F₂ : ℕ → BivSeries) (u : BivSeries) :
    evalU (fun a ↦ F₁ a + F₂ a) u = evalU F₁ u + evalU F₂ u :=
  bivSeries_ext fun _ _ ↦ by
    rw [evalU_def, evalU_def, evalU_def, bivCoeff_add, bivCoeff_mk, bivCoeff_mk, bivCoeff_mk,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_mul, bivCoeff_add]

lemma sec3_evalU_const_mul {F : ℕ → BivSeries} (hF : Sec3IsYGraded F) (c u : BivSeries) :
    evalU (fun a ↦ c * F a) u = c * evalU F u := bivSeries_ext fun m k ↦ by
  have h1 := sec3_bivCoeff_mul_evalU_eq_sum_Icc (sec3IsYGraded_const_mul hF c) 1 u m k k le_rfl
  have h2 := sec3_bivCoeff_mul_evalU_eq_sum_Icc hF c u m k k le_rfl
  simp only [one_mul] at h1; rw [h1, h2, Finset.mul_sum]
  exact congrArg (bivCoeff m k) (Finset.sum_congr rfl fun _ _ ↦ by ring)

lemma sec3_sumFrom_one_eq_evalU_one (H : ℕ → BivSeries) : sumFrom H 1 = evalU H 1 :=
  bivSeries_ext fun _ _ ↦ by simp [sumFrom_def, evalU_def]

lemma sec3IsYGraded_ySer_pow : Sec3IsYGraded (fun a ↦ ySer ^ a) :=
  fun _ _ _ h ↦ by simpa using bivCoeff_ySer_pow_mul_eq_zero h 1

lemma sec3IsYGraded_lin_ySer_pow :
    Sec3IsYGraded (fun a ↦ ((a - 1 : ℕ) : BivSeries) * ySer ^ a) :=
  fun _ _ _ h ↦ bivCoeff_mul_eq_zero_of_gt sec3IsYGraded_ySer_pow _ h

lemma sec3_evalU_ySer_pow (u : BivSeries) :
    (1 - ySer * u) * evalU (fun a ↦ ySer ^ a) u = ySer := bivSeries_ext fun m k ↦ by
  rw [sec3_bivCoeff_mul_evalU_eq_sum_Icc sec3IsYGraded_ySer_pow _ u m k (k + 1) (Nat.le_succ k)]
  have hbij : (∑ a ∈ Finset.Icc 1 (k + 1), ySer ^ a * u ^ (a - 1)) =
      ySer * ∑ i ∈ Finset.range (k + 1), (ySer * u) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a - 1)
      (fun _ ha ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
      (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩,
        Nat.add_sub_cancel i 1⟩)
      (fun a ha ↦ by
        have := Finset.mem_Icc.mp ha
        rw [mul_pow, ← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega])
  have hsum : (1 - ySer * u) * ∑ a ∈ Finset.Icc 1 (k + 1), ySer ^ a * u ^ (a - 1) =
      ySer - ySer ^ (k + 2) * u ^ (k + 1) := by
    rw [hbij, mul_left_comm, mul_comm (1 - ySer * u), geom_sum_mul_neg]; ring
  rw [hsum, bivCoeff_sub, bivCoeff_ySer_pow_mul_eq_zero (by omega : k < k + 2), sub_zero]

lemma sec3IsYGraded_cauchy {K H : ℕ → BivSeries}
    (hK : Sec3IsYGraded K) (hH : Sec3IsYGraded H) :
    Sec3IsYGraded (fun a ↦ ∑ s ∈ Finset.Icc 1 (a - 1), K (a - s) * H s) := fun a m j hja ↦ by
  rw [bivCoeff_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_; have := Finset.mem_Icc.mp hs
  simpa using bivCoeff_mul_graded_prod_eq_zero hK hH (by omega : j < (a - s) + s) 1

lemma sec3_evalU_cauchy_Icc {K H : ℕ → BivSeries}
    (hK : Sec3IsYGraded K) (hH : Sec3IsYGraded H) (u : BivSeries) :
    evalU (fun a ↦ ∑ s ∈ Finset.Icc 1 (a - 1), K (a - s) * H s) u = u * evalU K u * evalU H u :=
  bivSeries_ext fun m k ↦ by
    have h1 := sec3_bivCoeff_mul_evalU_eq_sum_Icc (sec3IsYGraded_cauchy hK hH) 1 u m k k le_rfl
    have h2 := sec3_bivCoeff_mul_evalU_eq_sum_Icc hH (u * evalU K u) u m k k le_rfl
    have h3 := sec3_bivCoeff_mul_evalU_eq_sum_Icc hK
      (u * ∑ s ∈ Finset.Icc 1 k, H s * u ^ (s - 1)) u m k k le_rfl
    simp only [one_mul] at h1
    rw [h1, h2, show (u * evalU K u) * ∑ s ∈ Finset.Icc 1 k, H s * u ^ (s - 1) =
      (u * ∑ s ∈ Finset.Icc 1 k, H s * u ^ (s - 1)) * evalU K u by ring, h3]
    have hexp : (u * ∑ s ∈ Finset.Icc 1 k, H s * u ^ (s - 1)) *
        (∑ d ∈ Finset.Icc 1 k, K d * u ^ (d - 1)) =
        ∑ ds ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k, u ^ (ds.1 + ds.2 - 1) * (K ds.1 * H ds.2) := by
      rw [Finset.mul_sum, Finset.sum_product]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hd hs
      rw [show u * (H s * u ^ (s - 1)) * (K d * u ^ (d - 1)) =
        (u ^ 1 * u ^ (s - 1) * u ^ (d - 1)) * (K d * H s) by ring,
        ← pow_add, ← pow_add, show 1 + (s - 1) + (d - 1) = d + s - 1 by omega]
    rw [hexp, bivCoeff_sum, bivCoeff_sum]
    have hfilt : (∑ ds ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun ds ↦ ds.1 + ds.2 ≤ k),
        bivCoeff m k (u ^ (ds.1 + ds.2 - 1) * (K ds.1 * H ds.2))) =
        ∑ ds ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k,
          bivCoeff m k (u ^ (ds.1 + ds.2 - 1) * (K ds.1 * H ds.2)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ds _ ↦ ?_
      split_ifs with hle; · exact rfl
      · exact (bivCoeff_mul_graded_prod_eq_zero hK hH (by omega) _).symm
    have hL : (∑ a ∈ Finset.Icc 1 k,
        bivCoeff m k ((∑ s ∈ Finset.Icc 1 (a - 1), K (a - s) * H s) * u ^ (a - 1))) =
        ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.2 < p.1),
          bivCoeff m k (u ^ (p.1 - 1) * (K (p.1 - p.2) * H p.2)) := by
      rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha; rw [Finset.sum_mul, bivCoeff_sum, ← Finset.sum_filter,
        show (Finset.Icc 1 k).filter (fun s ↦ s < a) = Finset.Icc 1 (a - 1) by
          ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg (bivCoeff m k) (by ring)
    rw [← hfilt, hL]
    refine Finset.sum_bij (fun p _ ↦ (p.1 - p.2, p.2))
      (fun ⟨a, s⟩ hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
                          exact ⟨⟨⟨by omega, by omega⟩, hp.1.2⟩, by omega⟩)
      (fun ⟨a₁, s₁⟩ h₁ ⟨a₂, s₂⟩ h₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
        obtain ⟨_, h2⟩ := Prod.mk.inj heq; exact Prod.ext (by omega) h2)
      (fun ⟨d, s⟩ hds ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hds
        exact ⟨(d + s, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hds.2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          by omega⟩, by simp⟩)
      (fun ⟨a, s⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [show a - s + s = a by omega])

lemma sec3_evalU_lin_ySer_pow (u : BivSeries) :
    (1 - ySer * u) ^ 2 * evalU (fun a ↦ ((a - 1 : ℕ) : BivSeries) * ySer ^ a) u =
      ySer ^ 2 * u := by
  have hcongr : ∀ a, 1 ≤ a → ((a - 1 : ℕ) : BivSeries) * ySer ^ a =
      ∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * ySer ^ s := fun a _ ↦ by
    have hs : (∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * ySer ^ s) =
        ∑ _ ∈ Finset.Icc 1 (a - 1), ySer ^ a :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.mem_Icc] at hs; rw [← pow_add, show a - s + s = a by omega]
    rw [hs, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show a - 1 + 1 - 1 = a - 1 by omega]
  rw [sec3_evalU_congr_pos hcongr u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow sec3IsYGraded_ySer_pow]
  linear_combination (u * (1 - ySer * u) * evalU (fun a ↦ ySer ^ a) u + ySer * u) *
    sec3_evalU_ySer_pow u

lemma sec3IsYGraded_sumFrom_succ {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) :
    Sec3IsYGraded (fun a ↦ sumFrom H (a + 1)) := fun a m j hja ↦ by
  have h1 := bivCoeff_mul_sumFrom hH 1 (a + 1) m j
  rw [one_mul, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h1; exact h1

private lemma sum_Icc_swap_lt {M : Type*} [AddCommMonoid M] {l : ℕ} (hl : 1 ≤ l) (k : ℕ)
    (f : ℕ → ℕ → M) :
    (∑ a ∈ Finset.Icc l k, ∑ s ∈ Finset.Icc (a + 1) k, f a s) =
      ∑ s ∈ Finset.Icc l k, ∑ a ∈ Finset.Icc l (s - 1), f a s := by
  have h1 : ∀ a ∈ Finset.Icc l k, (∑ s ∈ Finset.Icc (a + 1) k, f a s) =
      ∑ s ∈ Finset.Icc l k, if a < s then f a s else 0 := fun a ha ↦ by
    rw [Finset.mem_Icc] at ha; rw [← Finset.sum_filter]
    congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have h2 : ∀ s ∈ Finset.Icc l k, (∑ a ∈ Finset.Icc l (s - 1), f a s) =
      ∑ a ∈ Finset.Icc l k, if a < s then f a s else 0 := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs; rw [← Finset.sum_filter]
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun s hs ↦ (h2 s hs).symm

lemma sec3_evalU_sumFrom_succ {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) (u : BivSeries) :
    (1 - u) * evalU (fun a ↦ sumFrom H (a + 1)) u = evalU H 1 - evalU H u :=
  bivSeries_ext fun m k ↦ by
    rw [sec3_bivCoeff_mul_evalU_eq_sum_Icc (sec3IsYGraded_sumFrom_succ hH) _ u m k k le_rfl]
    have htrunc : bivCoeff m k ((1 - u) * ∑ a ∈ Finset.Icc 1 k, sumFrom H (a + 1) * u ^ (a - 1)) =
        bivCoeff m k ((1 - u) * ∑ a ∈ Finset.Icc 1 k,
          (∑ s ∈ Finset.Icc (a + 1) k, H s) * u ^ (a - 1)) := by
      simp only [Finset.mul_sum, bivCoeff_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsf := bivCoeff_mul_sumFrom hH ((1 - u) * u ^ (a - 1)) (a + 1) m k
      rw [Nat.max_eq_right (by omega : 1 ≤ a + 1), ← bivCoeff_sum, ← Finset.mul_sum] at hsf
      exact (congrArg (bivCoeff m k) (by ring)).trans
        (hsf.trans (congrArg (bivCoeff m k) (by ring)))
    have hbij : (∑ a ∈ Finset.Icc 1 k, (∑ s ∈ Finset.Icc (a + 1) k, H s) * u ^ (a - 1)) =
        ∑ s ∈ Finset.Icc 1 k, H s * (∑ i ∈ Finset.range (s - 1), u ^ i) := by
      simp_rw [Finset.sum_mul]; rw [sum_Icc_swap_lt le_rfl]
      refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun a _ ↦ a - 1)
        (fun a ha ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha; omega))
        (fun a₁ h₁ a₂ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
        (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩,
          Nat.add_sub_cancel i 1⟩)
        (fun _ _ ↦ rfl)
    have hswap : (1 - u) * (∑ a ∈ Finset.Icc 1 k,
        (∑ s ∈ Finset.Icc (a + 1) k, H s) * u ^ (a - 1)) =
        (∑ s ∈ Finset.Icc 1 k, H s * (1 : BivSeries) ^ (s - 1)) -
          (∑ s ∈ Finset.Icc 1 k, H s * u ^ (s - 1)) := by
      rw [hbij, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [mul_left_comm, mul_comm (1 - u), geom_sum_mul_neg, one_pow]; ring
    have hB := sec3_bivCoeff_mul_evalU_eq_sum_Icc hH 1 1 m k k le_rfl
    have hC := sec3_bivCoeff_mul_evalU_eq_sum_Icc hH 1 u m k k le_rfl
    simp only [one_mul] at hB hC; rw [htrunc, hswap, bivCoeff_sub, bivCoeff_sub, hB, hC]

private lemma sumFrom_sumFrom_succ {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) {a₀ : ℕ}
    (ha₀ : 1 ≤ a₀) :
    sumFrom (fun t ↦ sumFrom H (t + 1)) a₀ =
      sumFrom (fun s ↦ ((s - a₀ : ℕ) : BivSeries) * H s) a₀ := bivSeries_ext fun m k ↦ by
  have hL := bivCoeff_mul_sumFrom (sec3IsYGraded_sumFrom_succ hH) 1 a₀ m k
  have hR := bivCoeff_mul_sumFrom
    (fun s _ _ hjs ↦ bivCoeff_mul_eq_zero_of_gt hH ((s - a₀ : ℕ) : BivSeries) hjs) 1 a₀ m k
  simp only [one_mul, Nat.max_eq_right ha₀] at hL hR; rw [hL, hR]
  have hinner : ∀ t ∈ Finset.Icc a₀ k,
      bivCoeff m k (sumFrom H (t + 1)) = bivCoeff m k (∑ s ∈ Finset.Icc (t + 1) k, H s) :=
    fun t _ ↦ by
      have ht := bivCoeff_mul_sumFrom hH 1 (t + 1) m k
      simp only [one_mul, Nat.max_eq_right (by omega : 1 ≤ t + 1)] at ht; rw [ht, bivCoeff_sum]
  rw [Finset.sum_congr rfl hinner, ← bivCoeff_sum, ← bivCoeff_sum]; congr 1
  rw [sum_Icc_swap_lt ha₀]; refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show s - 1 + 1 - a₀ = s - a₀ by omega]

lemma sec3IsYGraded_sumFrom_lin {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) :
    Sec3IsYGraded (fun a ↦ sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 1)) := by
  intro a m j hja
  have h1 := bivCoeff_mul_sumFrom (H := fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s)
    (fun s _ _ hjs ↦ bivCoeff_mul_eq_zero_of_gt hH ((s - 1 - a : ℕ) : BivSeries) hjs) 1 (a + 1) m j
  rw [one_mul, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h1; exact h1

lemma sec3_evalU_sumFrom_lin {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) (u : BivSeries) :
    (1 - u) ^ 2 *
        evalU (fun a ↦ sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 1)) u =
      (1 - u) * derivUAtOne H - evalU H 1 + evalU H u := by
  have hcongr : evalU (fun a ↦ sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 1)) u =
      evalU (fun a ↦ sumFrom (fun t ↦ sumFrom H (t + 1)) (a + 1)) u :=
    sec3_evalU_congr_pos (fun a _ ↦ by
      rw [sumFrom_sumFrom_succ hH (by omega : 1 ≤ a + 1)]
      congr 1; ext s; rw [show s - (a + 1) = s - 1 - a by omega]) u
  have hderiv : derivUAtOne H = evalU (fun t ↦ sumFrom H (t + 1)) 1 := by
    rw [derivUAtOne_def, ← sumFrom_sumFrom_succ hH le_rfl, sec3_sumFrom_one_eq_evalU_one]
  rw [hcongr, hderiv]
  linear_combination (1 - u) * sec3_evalU_sumFrom_succ (sec3IsYGraded_sumFrom_succ hH) u -
    sec3_evalU_sumFrom_succ hH u

/-- Tail geometric $y$-summation bridge series for row-convex kernel equations. -/
noncomputable def sec3YGeomBridge (H : ℕ → BivSeries) (a : ℕ) : BivSeries :=
  (∑ s ∈ Finset.Icc 2 a, (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) +
    (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) * sumFrom H (a + 1)

lemma sec3YGeomBridge_def (H : ℕ → BivSeries) (a : ℕ) :
    sec3YGeomBridge H a =
      (∑ s ∈ Finset.Icc 2 a, (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) +
        (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) * sumFrom H (a + 1) := by
  unfold sec3YGeomBridge; rfl

lemma sec3IsYGraded_yGeomBridge {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) :
    Sec3IsYGraded (sec3YGeomBridge H) :=
  sec3IsYGraded_add (fun a m j hja ↦ by
    rw [bivCoeff_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
    rw [Finset.sum_mul, bivCoeff_sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    simpa using bivCoeff_mul_graded_prod_eq_zero sec3IsYGraded_ySer_pow hH
      (d := i) (s := s) (by omega) 1)
    (fun _ _ _ hja ↦ bivCoeff_mul_eq_zero_of_gt (sec3IsYGraded_sumFrom_succ hH) _ hja)

private lemma one_sub_ySer_mul_yGeomBridge {H : ℕ → BivSeries} (hH : Sec3IsYGraded H)
    {a : ℕ} (ha : 1 ≤ a) :
    (1 - ySer) * sec3YGeomBridge H a =
      ySer * (∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H s) +
        ySer * H a + ySer * sumFrom H (a + 1) + (-evalU H 1) * ySer ^ a := by
  have hsum2 : (∑ s ∈ Finset.Icc 2 a,
        (1 - ySer) * ((∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H s)) =
      ∑ s ∈ Finset.Icc 1 a, (ySer ^ (a + 1 - s) - ySer ^ a) * H s := by
    have hsub : (∑ s ∈ Finset.Icc 2 a,
          (1 - ySer) * ((∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H s)) =
        ∑ s ∈ Finset.Icc 2 a, (ySer ^ (a + 1 - s) - ySer ^ a) * H s :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.mem_Icc] at hs; rw [← mul_assoc, one_sub_ySer_mul_sum_Icc (by omega) (by omega)]
    rw [hsub]
    exact Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun s hs hns ↦ by
      rw [Finset.mem_Icc] at hs hns
      rw [show s = 1 by omega, Nat.add_sub_cancel, sub_self, zero_mul]
  dsimp only [sec3YGeomBridge]; rw [mul_add, Finset.mul_sum, hsum2, ← mul_assoc,
    one_sub_ySer_mul_sum_Icc le_rfl ha]
  have hsplit : (∑ s ∈ Finset.Icc 1 a, (ySer ^ (a + 1 - s) - ySer ^ a) * H s) =
      ySer * (∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H s) + ySer * H a -
        ySer ^ a * ∑ s ∈ Finset.Icc 1 a, H s := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; rw [sub_eq_sub_iff_add_eq_add]
    congr 1
    rw [show Finset.Icc 1 a = Finset.Icc 1 (a - 1) ∪ {a} by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega,
      Finset.sum_union (by simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega),
      Finset.sum_singleton, show a + 1 - a = 1 by omega, pow_one]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
    rw [show a + 1 - s = (a - s) + 1 by omega, pow_succ']; ring
  have htot := sum_Icc_add_sumFrom hH a
  rw [sec3_sumFrom_one_eq_evalU_one] at htot; rw [hsplit]; linear_combination -ySer ^ a * htot

lemma sec3_evalU_yGeomBridge {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) (u : BivSeries) :
    (1 - u) * (1 - ySer * u) * evalU (sec3YGeomBridge H) u =
      ySer * u * (evalU H 1 - evalU H u) := by
  refine mul_left_cancel₀ sec3_one_sub_ySer_ne_zero ?_
  have hmul := (sec3_evalU_const_mul (sec3IsYGraded_yGeomBridge hH) (1 - ySer) u).symm.trans
    (sec3_evalU_congr_pos (fun a ha ↦ one_sub_ySer_mul_yGeomBridge hH ha) u)
  rw [sec3_evalU_add, sec3_evalU_add, sec3_evalU_add,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_ySer_pow hH) ySer u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow hH u, sec3_evalU_const_mul hH ySer u,
    sec3_evalU_const_mul (sec3IsYGraded_sumFrom_succ hH) ySer u,
    sec3_evalU_const_mul sec3IsYGraded_ySer_pow (-evalU H 1) u] at hmul
  linear_combination (1 - u) * (1 - ySer * u) * hmul +
    (ySer * u * (1 - u) * evalU H u - (1 - u) * evalU H 1) * sec3_evalU_ySer_pow u +
    ySer * (1 - ySer * u) * sec3_evalU_sumFrom_succ hH u

lemma sec3_evalU_of_G_bt_rec {x₀ : BivSeries} {H_bt : ℕ → BivSeries} (hbt : Sec3IsYGraded H_bt)
    (hrec : ∀ {a : ℕ}, 1 ≤ a → H_bt a = x₀ * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + pSer + qSer) * x₀ * ySer ^ (a - s) * H_bt s +
      pSer * qSer * x₀ * H_bt a)
    (u : BivSeries) :
    ((1 - pSer * qSer * x₀) * (1 - ySer * u) ^ 2 -
        x₀ * ySer * u * (-ySer * u * (pSer + qSer - 1) + pSer + qSer)) *
      evalU H_bt u = x₀ * ySer * (1 - ySer * u) := by
  have hsum : ∀ a, 1 ≤ a → H_bt a = x₀ * ySer ^ a +
      x₀ * (∑ s ∈ Finset.Icc 1 (a - 1), (((a - s - 1 : ℕ) : BivSeries) * ySer ^ (a - s)) *
        H_bt s) +
      ((pSer + qSer) * x₀) * (∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H_bt s) +
      pSer * qSer * x₀ * H_bt a := fun a ha ↦ by
    have hs1 : (∑ s ∈ Finset.Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + pSer + qSer) * x₀ * ySer ^ (a - s) * H_bt s) =
        x₀ * (∑ s ∈ Finset.Icc 1 (a - 1),
          (((a - s - 1 : ℕ) : BivSeries) * ySer ^ (a - s)) * H_bt s) +
        ((pSer + qSer) * x₀) * (∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H_bt s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [show a - 1 - s = a - s - 1 by omega]; ring
    conv_lhs => rw [hrec ha, hs1]
    ring
  have h1 := sec3_evalU_congr_pos hsum u
  rw [sec3_evalU_add, sec3_evalU_add, sec3_evalU_add,
    sec3_evalU_const_mul sec3IsYGraded_ySer_pow x₀ u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_lin_ySer_pow hbt) x₀ u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_lin_ySer_pow hbt u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_ySer_pow hbt) ((pSer + qSer) * x₀) u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow hbt u,
    sec3_evalU_const_mul hbt (pSer * qSer * x₀) u] at h1
  linear_combination (1 - ySer * u) ^ 2 * h1 +
    (x₀ * (1 - ySer * u) + (pSer + qSer) * x₀ * u * (1 - ySer * u) * evalU H_bt u) *
      sec3_evalU_ySer_pow u + (x₀ * u * evalU H_bt u) * sec3_evalU_lin_ySer_pow u

/-- Denominator polynomial $(1 - p q x)(1 - y u)^2 - x y u (-y u (p + q - 1) + p + q)$ of
$G^{bt}(u; x, y, p, q)$ in `\eqref{eq1Gbu}` (`main.tex` line 429). -/
noncomputable def sec3BotTopDenom (u : BivSeries) : BivSeries :=
  (1 - pSer * qSer * xSer) * (1 - ySer * u) ^ 2 -
    xSer * ySer * u * (-ySer * u * (pSer + qSer - 1) + pSer + qSer)

lemma sec3BotTopDenom_def (u : BivSeries) :
    sec3BotTopDenom u = (1 - pSer * qSer * xSer) * (1 - ySer * u) ^ 2 -
      xSer * ySer * u * (-ySer * u * (pSer + qSer - 1) + pSer + qSer) := by
  unfold sec3BotTopDenom; rfl

lemma isUnit_sec3BotTopDenom (u : BivSeries) : IsUnit (sec3BotTopDenom u) := by
  rw [sec3_isUnit_bivSeries_iff, sec3BotTopDenom_def, sec3_bivCoeff_zero_zero]
  simp [xSer_def, ySer_def]

/-- Cleared-denominator functional equation `\eqref{eq1Gbu}` (`main.tex` lines 425–430) for
$G^{bt}(u; x, y, p, q)$ over $\mathcal{CP}^{bt}$. -/
theorem G_bt_evalU_eq (u : BivSeries) :
    ((1 - pSer * qSer * xSer) * (1 - ySer * u) ^ 2 -
        xSer * ySer * u * (-ySer * u * (pSer + qSer - 1) + pSer + qSer)) *
      evalU G_bt_a u = xSer * ySer * (1 - ySer * u) :=
  sec3_evalU_of_G_bt_rec sec3IsYGraded_G_bt_a G_bt_a_rec u

/-- Solved closed-form expression `\eqref{eq1Gbu}` (`main.tex` line 429) for
$G^{bt}(u; x, y, p, q)$ in `BivSeries`. -/
theorem G_bt_evalU_closed (u : BivSeries) :
    evalU G_bt_a u = xSer * ySer * (1 - ySer * u) * Ring.inverse (sec3BotTopDenom u) := by
  have h := G_bt_evalU_eq u; rw [← sec3BotTopDenom_def] at h
  linear_combination Ring.inverse (sec3BotTopDenom u) * h -
    evalU G_bt_a u * Ring.inverse_mul_cancel (sec3BotTopDenom u) (isUnit_sec3BotTopDenom u)

/-! ### 3. Equation `\eqref{eq1Gu}`, Kernel Root `sec3UPrime`, Lemma 3.1, and `(p, q)`-Symmetry -/

lemma sec3_pull_lin_Icc {S : Finset ℕ} {x₀ : BivSeries} {a : ℕ} {H : ℕ → BivSeries} :
    (∑ s ∈ S, ((a - 1 - s : ℕ) : BivSeries) * x₀ * ySer ^ (a - s) * H s) =
      x₀ * ∑ s ∈ S, (((a - s - 1 : ℕ) : BivSeries) * ySer ^ (a - s)) * H s := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show a - 1 - s = a - s - 1 by omega]; ring

lemma sec3_pull_ySer_Icc {S : Finset ℕ} {x₀ : BivSeries} {a : ℕ} (H : ℕ → BivSeries) :
    (∑ s ∈ S, x₀ * ySer ^ (a - s) * H s) = x₀ * ∑ s ∈ S, ySer ^ (a - s) * H s := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sec3_pull_yGeom_Icc {S : Finset ℕ} {x₀ : BivSeries} {a : ℕ} (H : ℕ → BivSeries) :
    (∑ s ∈ S, x₀ * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H s) =
      x₀ * ∑ s ∈ S, (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H s := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sec3_evalU_of_G_t_rec {x₀ : BivSeries} {H_bt H_t : ℕ → BivSeries}
    (hbt : Sec3IsYGraded H_bt) (ht : Sec3IsYGraded H_t)
    (hrec : ∀ {a : ℕ}, 1 ≤ a → H_t a = x₀ * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * x₀ * ySer ^ (a - s) * H_bt s +
      qSer * ∑ s ∈ Finset.Icc 1 (a - 1), x₀ * ySer ^ (a - s) * H_bt s +
      pSer * ∑ s ∈ Finset.Icc 1 (a - 1), x₀ * ySer ^ (a - s) * H_t s +
      pSer * qSer * x₀ * H_t a +
      ∑ s ∈ Finset.Icc 2 a, x₀ * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H_t s +
      x₀ * ((∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) + qSer) * sumFrom H_t (a + 1))
    (u : BivSeries) :
    ((1 - pSer * qSer * x₀) * (1 - u) * (1 - ySer * u) + qSer * x₀ * (1 - ySer * u) -
        pSer * x₀ * ySer * u * (1 - u) + x₀ * ySer * u) * (1 - ySer * u) * evalU H_t u =
      x₀ * ySer * (1 - u) * (1 - ySer * u) +
        (x₀ * ySer ^ 2 * u ^ 2 + qSer * x₀ * ySer * u * (1 - ySer * u)) * (1 - u) *
          evalU H_bt u +
        (x₀ * ySer * u + qSer * x₀ * (1 - ySer * u)) * (1 - ySer * u) * evalU H_t 1 := by
  have hsum : ∀ a, 1 ≤ a → H_t a = x₀ * ySer ^ a +
      x₀ * ∑ s ∈ Finset.Icc 1 (a - 1), (((a - s - 1 : ℕ) : BivSeries) * ySer ^ (a - s)) *
        H_bt s +
      (qSer * x₀) * ∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H_bt s +
      (pSer * x₀) * ∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H_t s +
      pSer * qSer * x₀ * H_t a + x₀ * sec3YGeomBridge H_t a +
      (qSer * x₀) * sumFrom H_t (a + 1) := fun a ha ↦ by
    conv_lhs => rw [hrec ha, sec3_pull_lin_Icc, sec3_pull_ySer_Icc H_bt, sec3_pull_ySer_Icc H_t,
      sec3_pull_yGeom_Icc H_t]
    dsimp only [sec3YGeomBridge]; ring
  have h1 := sec3_evalU_congr_pos hsum u
  simp only [sec3_evalU_add] at h1
  rw [sec3_evalU_const_mul sec3IsYGraded_ySer_pow x₀ u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_lin_ySer_pow hbt) x₀ u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_lin_ySer_pow hbt u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_ySer_pow hbt) (qSer * x₀) u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow hbt u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_ySer_pow ht) (pSer * x₀) u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow ht u,
    sec3_evalU_const_mul ht (pSer * qSer * x₀) u,
    sec3_evalU_const_mul (sec3IsYGraded_yGeomBridge ht) x₀ u,
    sec3_evalU_const_mul (sec3IsYGraded_sumFrom_succ ht) (qSer * x₀) u] at h1
  linear_combination (1 - u) * (1 - ySer * u) ^ 2 * h1 +
    (x₀ * (1 - u) * (1 - ySer * u) +
        x₀ * u * (1 - u) * (1 - ySer * u) * (qSer * evalU H_bt u + pSer * evalU H_t u)) *
      sec3_evalU_ySer_pow u + (x₀ * u * (1 - u) * evalU H_bt u) * sec3_evalU_lin_ySer_pow u +
    (x₀ * (1 - ySer * u)) * sec3_evalU_yGeomBridge ht u +
    (qSer * x₀ * (1 - ySer * u) ^ 2) * sec3_evalU_sumFrom_succ ht u

/-- Cleared kernel polynomial $(1 - p q x)(1 - u)(1 - y u) + q x (1 - y u) - p x y u (1 - u) +
x y u$ of `\eqref{eq1Gu}` (`main.tex` lines 517, 522). -/
noncomputable def sec3TopKernelCleared (u : BivSeries) : BivSeries :=
  (1 - pSer * qSer * xSer) * (1 - u) * (1 - ySer * u) + qSer * xSer * (1 - ySer * u) -
    pSer * xSer * ySer * u * (1 - u) + xSer * ySer * u

lemma sec3TopKernelCleared_def (u : BivSeries) :
    sec3TopKernelCleared u =
      (1 - pSer * qSer * xSer) * (1 - u) * (1 - ySer * u) + qSer * xSer * (1 - ySer * u) -
        pSer * xSer * ySer * u * (1 - u) + xSer * ySer * u := by
  unfold sec3TopKernelCleared; rfl

/-- Cleared functional equation `\eqref{eq1Gu}` (`main.tex` lines 516–520) for
$G^t(u; x, y, p, q)$ over $\mathcal{CP}^t$. -/
theorem G_t_evalU_kernel_eq (u : BivSeries) :
    sec3TopKernelCleared u * (1 - ySer * u) * evalU G_t_a u =
      xSer * ySer * (1 - u) * (1 - ySer * u) +
        (xSer * ySer ^ 2 * u ^ 2 + qSer * xSer * ySer * u * (1 - ySer * u)) * (1 - u) *
          evalU G_bt_a u +
        (xSer * ySer * u + qSer * xSer * (1 - ySer * u)) * (1 - ySer * u) * G_t_series := by
  rw [sec3TopKernelCleared_def, ← evalU_G_t_a_one]
  exact sec3_evalU_of_G_t_rec sec3IsYGraded_G_bt_a sec3IsYGraded_G_t_a G_t_a_rec u

/-- Quadratic $u^2$-coefficient factor $1 + p(1 - q)x$ of `sec3TopKernelCleared` (`main.tex`
line 525). -/
noncomputable def sec3TopQuadA : BivSeries := 1 + pSer * (1 - qSer) * xSer
lemma sec3TopQuadA_def : sec3TopQuadA = 1 + pSer * (1 - qSer) * xSer := by unfold sec3TopQuadA; rfl

/-- Linear $u$-coefficient $1 + y - p q x - x y (1 - p)(1 - q)$ of `sec3TopKernelCleared`
(`main.tex` line 525). -/
noncomputable def sec3TopQuadB : BivSeries :=
  1 + ySer - pSer * qSer * xSer - xSer * ySer * (1 - pSer) * (1 - qSer)
lemma sec3TopQuadB_def :
    sec3TopQuadB = 1 + ySer - pSer * qSer * xSer - xSer * ySer * (1 - pSer) * (1 - qSer) := by
  unfold sec3TopQuadB; rfl

/-- Constant $u^0$-term $1 + q(1 - p)x$ of `sec3TopKernelCleared` (`main.tex` line 525). -/
noncomputable def sec3TopQuadC : BivSeries := 1 + qSer * (1 - pSer) * xSer
lemma sec3TopQuadC_def : sec3TopQuadC = 1 + qSer * (1 - pSer) * xSer := by unfold sec3TopQuadC; rfl

/-- Square-root radical $\sqrt{B_t^2 - 4 y A_t C_t}$ in `BivSeries` with $(x, y) = (0, 0)$
constant term $1$ and $x = 0$ specialization $1 - y$ (`main.tex` line 525). -/
noncomputable def sec3TopRad : BivSeries :=
  (1 - ySer) * PowerSeries.posSqrt (Ring.inverse ((1 - ySer) ^ 2) *
    (sec3TopQuadB ^ 2 - 4 * ySer * sec3TopQuadA * sec3TopQuadC))

lemma sec3TopRad_def :
    sec3TopRad = (1 - ySer) * PowerSeries.posSqrt (Ring.inverse ((1 - ySer) ^ 2) *
      (sec3TopQuadB ^ 2 - 4 * ySer * sec3TopQuadA * sec3TopQuadC)) := by
  unfold sec3TopRad; rfl

private lemma constantCoeff_sec3TopRad_arg :
    PowerSeries.constantCoeff (Ring.inverse ((1 - ySer) ^ 2) *
      (sec3TopQuadB ^ 2 - 4 * ySer * sec3TopQuadA * sec3TopQuadC)) = 1 := by
  have hu : IsUnit ((1 - ySer) ^ 2) := by
    simpa [mul_one] using (sec3_isUnit_one_sub_ySer_mul 1).pow 2
  have hinv := congrArg PowerSeries.constantCoeff (Ring.inverse_mul_cancel _ hu)
  simp only [map_mul, map_pow, map_sub, map_one, ySer_def, PowerSeries.constantCoeff_C] at hinv
  have hdt : PowerSeries.constantCoeff
      (sec3TopQuadB ^ 2 - 4 * ySer * sec3TopQuadA * sec3TopQuadC) = (1 - PowerSeries.X) ^ 2 := by
    simp only [sec3TopQuadA_def, sec3TopQuadB_def, sec3TopQuadC_def, map_sub, map_add, map_mul,
      map_pow, map_one, map_ofNat, xSer_def, ySer_def, pSer_def, qSer_def,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]; ring
  rw [map_mul, hdt, ySer_def, hinv]

lemma sec3TopRad_sq :
    sec3TopRad ^ 2 = sec3TopQuadB ^ 2 - 4 * ySer * sec3TopQuadA * sec3TopQuadC := by
  have hu : IsUnit ((1 - ySer) ^ 2) := by
    simpa [mul_one] using (sec3_isUnit_one_sub_ySer_mul 1).pow 2
  rw [sec3TopRad_def, mul_pow, PowerSeries.posSqrt_sq constantCoeff_sec3TopRad_arg, ← mul_assoc,
    Ring.mul_inverse_cancel _ hu, one_mul]

lemma constantCoeff_sec3TopRad :
    PowerSeries.constantCoeff sec3TopRad = 1 - PowerSeries.X := by
  rw [sec3TopRad_def, map_mul, PowerSeries.constantCoeff_posSqrt, mul_one,
    map_sub, map_one, ySer_def, PowerSeries.constantCoeff_C]

private lemma constantCoeff_sec3TopQuadB_add_rad :
    PowerSeries.constantCoeff (sec3TopQuadB + sec3TopRad) = 2 := by
  rw [map_add, constantCoeff_sec3TopRad]
  simp only [sec3TopQuadB_def, map_sub, map_add, map_mul, map_one, xSer_def, ySer_def,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]; ring

lemma sec3_isUnit_natCast_coeffPQ {n : ℕ} (hn : (n : ℚ) ≠ 0) : IsUnit (n : CoeffPQ) :=
  isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ CoeffPQ (n : ℚ)⁻¹, by
    rw [← map_natCast (algebraMap ℚ CoeffPQ) n, ← map_mul, mul_inv_cancel₀ hn, map_one]⟩

private lemma isUnit_sec3TopQuadB_add_rad : IsUnit (sec3TopQuadB + sec3TopRad) := by
  rw [sec3_isUnit_bivSeries_iff, sec3_bivCoeff_zero_zero, constantCoeff_sec3TopQuadB_add_rad,
    map_ofNat]
  exact sec3_isUnit_natCast_coeffPQ (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)

/-- Formal power series kernel root $u' \in \mathrm{BivSeries}$ annihilating
`sec3TopKernelCleared` (`main.tex` line 525). -/
noncomputable def sec3UPrime : BivSeries :=
  2 * sec3TopQuadC * Ring.inverse (sec3TopQuadB + sec3TopRad)

lemma sec3UPrime_def :
    sec3UPrime = 2 * sec3TopQuadC * Ring.inverse (sec3TopQuadB + sec3TopRad) := by
  unfold sec3UPrime; rfl

/-- Quadratic formula relation $2 y (1 + p(1 - q)x) u' = B_t - \sqrt{B_t^2 - 4 y A_t C_t}$
matching `main.tex` line 525. -/
theorem sec3UPrime_quad_formula :
    2 * ySer * sec3TopQuadA * sec3UPrime = sec3TopQuadB - sec3TopRad := by
  rw [sec3UPrime_def]
  linear_combination Ring.inverse (sec3TopQuadB + sec3TopRad) * sec3TopRad_sq +
    (sec3TopQuadB - sec3TopRad) * Ring.mul_inverse_cancel _ isUnit_sec3TopQuadB_add_rad

/-- `sec3UPrime` annihilates `sec3TopKernelCleared` (`main.tex` line 522). -/
theorem sec3TopKernelCleared_sec3UPrime : sec3TopKernelCleared sec3UPrime = 0 := by
  have hquad : ∀ u : BivSeries, sec3TopKernelCleared u =
      ySer * sec3TopQuadA * u ^ 2 - sec3TopQuadB * u + sec3TopQuadC := fun u ↦ by
    rw [sec3TopKernelCleared_def, sec3TopQuadA_def, sec3TopQuadB_def, sec3TopQuadC_def]; ring
  have h4ne : (4 * ySer * sec3TopQuadA : BivSeries) ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp only [sec3TopQuadA_def, map_mul, map_add, map_sub, map_one, map_ofNat, xSer_def, ySer_def,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, mul_zero, add_zero, mul_one,
      map_zero] at hc
    have hc1 := congrArg (PowerSeries.coeff 1) hc; simp [PowerSeries.coeff_one_X] at hc1
  refine mul_left_cancel₀ h4ne ?_; rw [mul_zero, hquad]
  linear_combination (2 * ySer * sec3TopQuadA * sec3UPrime - sec3TopQuadB - sec3TopRad) *
    sec3UPrime_quad_formula + sec3TopRad_sq

lemma sec3UPrime_denom_ne_zero : ySer * sec3UPrime + qSer * (1 - ySer * sec3UPrime) ≠ 0 := by
  intro h; have hc := congrArg PowerSeries.constantCoeff h
  have hu0 : PowerSeries.constantCoeff sec3UPrime = 1 := by
    have hinv := congrArg PowerSeries.constantCoeff
      (Ring.mul_inverse_cancel _ isUnit_sec3TopQuadB_add_rad)
    rw [map_mul, constantCoeff_sec3TopQuadB_add_rad, map_one] at hinv
    rw [sec3UPrime_def, map_mul, map_mul, sec3TopQuadC_def]
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, xSer_def,
      PowerSeries.constantCoeff_X, mul_zero, add_zero, mul_one]; exact hinv
  simp only [map_add, map_mul, map_sub, map_one, hu0, ySer_def, qSer_def,
    PowerSeries.constantCoeff_C, map_zero, mul_one] at hc
  have hc1 := congrArg (PowerSeries.coeff 1) hc
  simp only [map_add, PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, zero_sub, mul_neg, mul_one, map_zero] at hc1
  have hq0 := congrArg (evalPQ 0 0) (show qVar = 1 by linear_combination -hc1); simp at hq0

/-- Lemma 3.1 (`\label{lem1u}`, `\eqref{eq1Gu1}`, `main.tex` lines 533–539): closed-form equation
determining $G^t(1; x, y, p, q)$ (`G_t_series`) in terms of $u'$ (`sec3UPrime`). -/
theorem lem3_1_G_t_series :
    (ySer * sec3UPrime + qSer * (1 - ySer * sec3UPrime)) * G_t_series =
      ySer * (sec3UPrime - 1) +
        (ySer * sec3UPrime + qSer * (1 - ySer * sec3UPrime)) *
          (xSer * ySer ^ 2 * sec3UPrime * (sec3UPrime - 1) *
            Ring.inverse ((1 - pSer * qSer * xSer) * (1 - ySer * sec3UPrime) ^ 2 -
              xSer * ySer * sec3UPrime * (pSer + qSer) * (1 - ySer * sec3UPrime) -
              xSer * ySer ^ 2 * sec3UPrime ^ 2)) := by
  have hk := G_t_evalU_kernel_eq sec3UPrime
  rw [sec3TopKernelCleared_sec3UPrime, zero_mul, zero_mul] at hk
  have hx : ySer * (1 - sec3UPrime) * (1 - ySer * sec3UPrime) +
      (ySer * sec3UPrime + qSer * (1 - ySer * sec3UPrime)) *
        (ySer * sec3UPrime * (1 - sec3UPrime) * evalU G_bt_a sec3UPrime +
          (1 - ySer * sec3UPrime) * G_t_series) = 0 :=
    mul_left_cancel₀ sec3_xSer_ne_zero (by rw [mul_zero]; linear_combination -hk)
  rw [show (1 - pSer * qSer * xSer) * (1 - ySer * sec3UPrime) ^ 2 -
      xSer * ySer * sec3UPrime * (pSer + qSer) * (1 - ySer * sec3UPrime) -
      xSer * ySer ^ 2 * sec3UPrime ^ 2 = sec3BotTopDenom sec3UPrime by
    rw [sec3BotTopDenom_def]; ring]
  rw [G_bt_evalU_closed sec3UPrime] at hx
  refine mul_left_cancel₀ (sec3_isUnit_one_sub_ySer_mul sec3UPrime).ne_zero ?_
  linear_combination hx

/-- Ring automorphism on `BivSeries` swapping the level indeterminates $p \leftrightarrow q$. -/
noncomputable def bivSwapPQ : BivSeries →+* BivSeries :=
  PowerSeries.map (PowerSeries.map swapPQ.toRingHom)

lemma bivSwapPQ_def : bivSwapPQ = PowerSeries.map (PowerSeries.map swapPQ.toRingHom) := by
  unfold bivSwapPQ; rfl

@[simp] lemma bivCoeff_bivSwapPQ (m k : ℕ) (S : BivSeries) :
    bivCoeff m k (bivSwapPQ S) = swapPQ (bivCoeff m k S) := by
  rw [bivSwapPQ_def, bivCoeff_def, PowerSeries.coeff_map, PowerSeries.coeff_map, ← bivCoeff_def]
  rfl

@[simp] lemma bivSwapPQ_xSer : bivSwapPQ xSer = xSer := by
  rw [bivSwapPQ_def, xSer_def, PowerSeries.map_X]
@[simp] lemma bivSwapPQ_ySer : bivSwapPQ ySer = ySer := by
  rw [bivSwapPQ_def, ySer_def, PowerSeries.map_C, PowerSeries.map_X]
@[simp] lemma bivSwapPQ_pSer : bivSwapPQ pSer = qSer := by
  rw [bivSwapPQ_def, pSer_def, qSer_def, PowerSeries.map_C, PowerSeries.map_C]; simp
@[simp] lemma bivSwapPQ_qSer : bivSwapPQ qSer = pSer := by
  rw [bivSwapPQ_def, pSer_def, qSer_def, PowerSeries.map_C, PowerSeries.map_C]; simp

@[simp] lemma bivSwapPQ_bivSwapPQ (S : BivSeries) : bivSwapPQ (bivSwapPQ S) = S :=
  bivSeries_ext fun m k ↦ by
    rw [bivCoeff_bivSwapPQ, bivCoeff_bivSwapPQ]
    change MvPolynomial.rename Bool.not (MvPolynomial.rename Bool.not (bivCoeff m k S)) = _
    rw [MvPolynomial.rename_rename, show (Bool.not ∘ Bool.not) = id by ext b; cases b <;> rfl,
      MvPolynomial.rename_id, AlgHom.id_apply]

/-- Symmetry identity $G^b(u; x, y, p, q) = G^t(u; x, y, q, p)$ (`main.tex` line 606). -/
theorem G_b_evalU_eq_swap_pq (u : BivSeries) :
    evalU G_b_a u = bivSwapPQ (evalU G_t_a (bivSwapPQ u)) := bivSeries_ext fun m k ↦ by
  rw [bivCoeff_bivSwapPQ, evalU_def, evalU_def, bivCoeff_mk, bivCoeff_mk, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show G_b_a a * u ^ (a - 1) = bivSwapPQ (G_t_a a * (bivSwapPQ u) ^ (a - 1)) by
    rw [map_mul, map_pow, bivSwapPQ_bivSwapPQ, G_b_a_eq_swap_pq, bivSwapPQ_def], bivCoeff_bivSwapPQ]

/-- Specialization $G^b(1; x, y, p, q) = G^t(1; x, y, q, p)$ at $u = 1$. -/
theorem G_b_series_eq_swap_pq : G_b_series = bivSwapPQ G_t_series := by
  rw [← evalU_G_b_a_one, G_b_evalU_eq_swap_pq, map_one, evalU_G_t_a_one]

end Papers.arxiv_2102_00445
