module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
public import Papers.arxiv_2109_07182.Z2Action
public import Papers.arxiv_2109_07182.RealizabilityHelpers
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Realizability and Root-Modulus Orderings for $(2, 1)$ (Theorem 3)

This module formalizes Theorem 3 (`\label{tm21}`) of Vladimir Petrov Kostov, *The disconnectedness
of certain sets defined after uni-variate polynomials* (`arXiv:2109.07182`, CC0 1.0):

- `theorem3_part1`: every sign pattern $\sigma$ of odd degree $d \ge 3$ compatible with $(2, 1)$
  is realizable.
- `theorem3_part2`: when $(\sigma, (2, 1))$ is compatible and $\sigma$ has both an even-degree
  monomial and an odd-degree monomial with negative sign, all five orderings among
  $-\beta < 0$ and $0 < \alpha_1 < \alpha_2$ are realizable.
- `theorem3_part3`: when $(\sigma, (2, 1))$ is compatible and all odd-degree monomials have
  positive sign, only the ordering $\beta < \alpha_1 < \alpha_2$ is realizable.
- `theorem3_part4`: when $(\sigma, (2, 1))$ is compatible and all even-degree monomials have
  positive sign, only the ordering $\alpha_1 < \alpha_2 < \beta$ is realizable.

All proofs proceed under standard Lean axioms.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`):
  Section 2 (`\label{tm21}`, lines 416–449) and Section 4 (`\label{secprtm21}`, lines 936–1022).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set Filter Topology

public section

/-! ### Private algebraic, root-multiplicity, interval, and reciprocal helpers -/

private lemma odd_pow_neg_of_neg {x : ℝ} (hx : x < 0) {k : ℕ} (hk : Odd k) : x ^ k < 0 := by
  have hneg : x = -(-x) := (neg_neg x).symm
  rw [hneg, hk.neg_pow]
  exact neg_lt_zero.mpr (pow_pos (neg_pos.mpr hx) k)

private lemma even_pow_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) {k : ℕ} (hk : Even k) :
    0 < x ^ k := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hx) m

private lemma exists_pow_eq_linear {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    ∃ x_c > 0, (x_c ^ m : ℝ) = c := by
  let M : ℝ := max 1 (c + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
  have hM_ge : c < M ^ m := by
    have hle : M ≤ M ^ m := le_self_pow₀ hM1 (by omega)
    have hlt : c < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith
  obtain ⟨x_c, hx_mem, hx_eq⟩ := intermediate_value_Ioo hMpos.le
    (continuous_pow m).continuousOn ⟨by linarith, hM_ge⟩
  exact ⟨x_c, hx_mem.1, hx_eq⟩

private lemma rootMultiplicity_le_two_of_deriv2_ne_zero {P : ℝ[X]} {r : ℝ}
    (hderiv2 : (derivative (derivative P)).eval r ≠ 0) :
    P.rootMultiplicity r ≤ 2 := by
  by_contra hgt
  have hge : 3 ≤ P.rootMultiplicity r := by omega
  obtain ⟨Q, hQ⟩ := dvd_trans (pow_dvd_pow (X - C r) hge) (pow_rootMultiplicity_dvd P r)
  have hd1 : derivative P =
      (X - C r) ^ 2 * (C 3 * Q + (X - C r) * derivative Q) := by
    rw [hQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, sub_zero, mul_one]
    ring
  apply hderiv2
  rw [hd1, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
  simp

private lemma realizes_from_perturbed {d pos neg : ℕ} {R : ℝ[X]} {σ : SignPattern d}
    (hdeg : R.natDegree = d) (hlc : 0 < R.leadingCoeff)
    (hsign : HasSignPattern (coeffsOf d R) σ) (hcard : R.roots.card ≤ pos + neg)
    (Spos : Finset ℝ) (hSpos_card : Spos.card = pos)
    (hSpos : ∀ r ∈ Spos, 0 < r ∧ R.IsRoot r)
    (Sneg : Finset ℝ) (hSneg_card : Sneg.card = neg)
    (hSneg : ∀ r ∈ Sneg, r < 0 ∧ R.IsRoot r) :
    ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧ ∀ x : ℝ, (polyOf a).IsRoot x ↔ R.IsRoot x := by
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  let M := normalizeMonic R
  let a := coeffsOf d M
  have hM_mon : M.Monic := normalizeMonic_monic hR_ne
  have hM_deg : M.natDegree = d := by rw [normalizeMonic_natDegree hR_ne, hdeg]
  have ha_poly : polyOf a = M := polyOf_coeffsOf hM_mon hM_deg
  have ha_sign : HasSignPattern a σ := hasSignPattern_coeffsOf_normalizeMonic hlc hsign
  have ha_card : (polyOf a).roots.card ≤ pos + neg := by
    rwa [ha_poly, normalizeMonic_roots hR_ne]
  have hiff : ∀ x : ℝ, (polyOf a).IsRoot x ↔ R.IsRoot x := by
    intro x
    rw [IsRoot.def, IsRoot.def, ha_poly, normalizeMonic_eval, mul_eq_zero, inv_eq_zero,
      or_iff_right hlc.ne']
  refine ⟨a, realizes_of_bounds ha_sign ha_card Spos hSpos_card ?_ Sneg hSneg_card ?_, hiff⟩
  · exact fun r hr ↦ ⟨(hSpos r hr).1, (hiff r).mpr (hSpos r hr).2⟩
  · exact fun r hr ↦ ⟨(hSneg r hr).1, (hiff r).mpr (hSneg r hr).2⟩

private lemma realizes_two_one_of_intervals {d : ℕ} (P : ℝ[X]) (σ : SignPattern d)
    (hdeg : P.natDegree = d) (hlc : 0 < P.leadingCoeff)
    (hsigns : ∀ j : Fin d, P.coeff j.val ≠ 0 →
      decide (0 < P.coeff j.val) = σ.signs j.castSucc)
    (hnr : d - 3 ≤ ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card)
    {p₁ q₁ p₂ q₂ n₁ n₂ : ℝ}
    (hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁) (hqp : q₁ ≤ p₂) (hpq₂ : p₂ < q₂)
    (hn₂ : n₂ < 0) (hn₁₂ : n₁ < n₂)
    (h1 : P.eval p₁ * P.eval q₁ < 0) (h2 : P.eval p₂ * P.eval q₂ < 0)
    (h3 : P.eval n₁ * P.eval n₂ < 0) :
    ∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧
        p₁ < α₁ ∧ α₁ < q₁ ∧ p₂ < α₂ ∧ α₂ < q₂ ∧ -n₂ < β ∧ β < -n₁ := by
  let aP : Fin 2 → ℝ := ![p₁, p₂]
  let bP : Fin 2 → ℝ := ![q₁, q₂]
  let aN : Fin 1 → ℝ := ![n₁]
  let bN : Fin 1 → ℝ := ![n₂]
  obtain ⟨a, ha_real, hpos_roots, hneg_roots⟩ := exists_realizes_of_intervals P σ hdeg hlc hsigns
    hnr aP bP
    (fun i ↦ by fin_cases i <;> [exact hp₁; exact hp₁.trans (hpq₁.trans_le hqp)])
    (fun i ↦ by fin_cases i <;> [exact hpq₁; exact hpq₂])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact Or.inl hqp
      · exact Or.inr hqp
      · exact False.elim (hij rfl))
    (fun i ↦ by fin_cases i <;> [exact h1; exact h2])
    aN bN
    (fun i ↦ by fin_cases i; exact hn₂)
    (fun i ↦ by fin_cases i; exact hn₁₂)
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact False.elim (hij rfl))
    (fun i ↦ by fin_cases i; exact h3)
  obtain ⟨α₁, ⟨hα₁_gt, hα₁_lt⟩, hα₁_ev⟩ := hpos_roots 0
  obtain ⟨α₂, ⟨hα₂_gt, hα₂_lt⟩, hα₂_ev⟩ := hpos_roots 1
  obtain ⟨rN, ⟨hrN_gt, hrN_lt⟩, hrN_ev⟩ := hneg_roots 0
  simp only [aP, bP, aN, bN, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hα₁_gt hα₁_lt hα₂_gt hα₂_lt hrN_gt hrN_lt
  refine ⟨a, ha_real, -rN, α₁, α₂, by linarith, by linarith, by linarith, ?_, hα₁_ev, hα₂_ev,
    hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, by linarith, by linarith⟩
  simpa using hrN_ev

private lemma isRoot_recipPoly_iff {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d}
    (ha : Realizes a σ 2 1) (hd : 1 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    (polyOf (coeffsOf d (recipPoly d (polyOf a)))).IsRoot x ↔ (polyOf a).IsRoot x⁻¹ := by
  have h0_ne : (polyOf a).coeff 0 ≠ 0 := by
    rw [coeff_polyOf_of_lt a hd]
    exact (hasSignPattern_iff.mp (realizes_iff.mp ha).2.1 ⟨0, hd⟩).1
  have hmon := monic_recipPoly (d := d) h0_ne
  have hdeg := natDegree_recipPoly (d := d) h0_ne
  rw [polyOf_coeffsOf hmon hdeg, IsRoot.def, IsRoot.def,
    eval_recipPoly d (polyOf a) (natDegree_polyOf a) hx]
  have hpow : x ^ d ≠ 0 := pow_ne_zero d hx
  have hinv : ((polyOf a).coeff 0)⁻¹ ≠ 0 := inv_ne_zero h0_ne
  simp [hpow, hinv]

private lemma theorem3_recip_flip {d : ℕ} {σ : SignPattern d} (hd : 1 ≤ d)
    {a' : Fin d → ℝ} (ha' : Realizes a' (recipSignPattern σ) 2 1)
    {β' α₁' α₂' : ℝ} (hβ' : 0 < β') (hα₁' : 0 < α₁') (hα' : α₁' < α₂')
    (hrβ' : (polyOf a').IsRoot (-β')) (hr₁' : (polyOf a').IsRoot α₁')
    (hr₂' : (polyOf a').IsRoot α₂') :
    let a := coeffsOf d (recipPoly d (polyOf a'))
    Realizes a σ 2 1 ∧ (polyOf a).IsRoot (-β'⁻¹) ∧
      (polyOf a).IsRoot α₂'⁻¹ ∧ (polyOf a).IsRoot α₁'⁻¹ ∧
      0 < β'⁻¹ ∧ 0 < α₂'⁻¹ ∧ α₂'⁻¹ < α₁'⁻¹ := by
  let a := coeffsOf d (recipPoly d (polyOf a'))
  have ha : Realizes a σ 2 1 := by simpa using realizes_recipPoly ha'
  refine ⟨ha, ?_, ?_, ?_, inv_pos.mpr hβ', inv_pos.mpr (hα₁'.trans hα'),
    (inv_lt_inv₀ (hα₁'.trans hα') hα₁').mpr hα'⟩
  · rw [isRoot_recipPoly_iff ha' hd (neg_ne_zero.mpr (inv_ne_zero hβ'.ne'))]
    simpa [inv_neg, inv_inv] using hrβ'
  · rw [isRoot_recipPoly_iff ha' hd (inv_ne_zero (hα₁'.trans hα').ne')]
    simpa [inv_inv] using hr₂'
  · rw [isRoot_recipPoly_iff ha' hd (inv_ne_zero hα₁'.ne')]
    simpa [inv_inv] using hr₁'

private lemma threeTerm_deg_lc_signs {d k : ℕ} {σ : SignPattern d} {P : ℝ[X]}
    {c_d c_k c_0 : ℝ} (hc_d : 0 < c_d) (hc_k : 0 < c_k) (hc_0 : 0 < c_0)
    (hk0 : k ≠ 0) (hkd : k < d) (h0 : σ.signs 0 = true)
    (j : Fin d) (hj_val : j.val = k) (hj_f : σ.signs j.castSucc = false)
    (hcoeff : ∀ m : ℕ, P.coeff m =
      (if m = d then c_d else 0) - (if m = k then c_k else 0) + (if m = 0 then c_0 else 0)) :
    P.natDegree = d ∧ 0 < P.leadingCoeff ∧
      ∀ i : Fin d, P.coeff i.val ≠ 0 → decide (0 < P.coeff i.val) = σ.signs i.castSucc := by
  have hdeg : P.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · simp [hcoeff, show m ≠ d by omega, show m ≠ k by omega, show m ≠ 0 by omega]
    · simp [hcoeff, show d ≠ k by omega, show d ≠ 0 by omega, hc_d.ne']
  have hlc : 0 < P.leadingCoeff := by
    rw [leadingCoeff, hdeg, hcoeff]
    simp [show d ≠ k by omega, show d ≠ 0 by omega, hc_d]
  refine ⟨hdeg, hlc, fun i hi_ne ↦ ?_⟩
  rw [hcoeff] at hi_ne ⊢
  simp only [i.2.ne, ↓reduceIte, zero_sub] at hi_ne ⊢
  by_cases hik : i.val = k
  · rw [show i.castSucc = j.castSucc from Fin.ext (hik.trans hj_val.symm), hj_f, hik]
    simp [hk0, not_lt.mpr (neg_lt_zero.mpr hc_k).le]
  · by_cases hi0 : i.val = 0
    · rw [show i.castSucc = 0 from Fin.ext hi0, h0, hi0]
      simp [hk0.symm, hc_0]
    · simp [hik, hi0] at hi_ne

private lemma fourTerm_deg_lc_signs {d k l : ℕ} {σ : SignPattern d} {P : ℝ[X]}
    {c_d c_k c_l c_0 : ℝ} (hc_d : 0 < c_d) (hc_k : 0 < c_k) (hc_l : 0 < c_l) (hc_0 : 0 < c_0)
    (hk0 : k ≠ 0) (hl0 : l ≠ 0) (hkd : k < d) (hld : l < d) (hkl : k ≠ l)
    (h0 : σ.signs 0 = true)
    (j₁ : Fin d) (hj₁ : j₁.val = k) (hj₁_f : σ.signs j₁.castSucc = false)
    (j₂ : Fin d) (hj₂ : j₂.val = l) (hj₂_f : σ.signs j₂.castSucc = false)
    (hcoeff : ∀ m : ℕ, P.coeff m =
      (if m = d then c_d else 0) - (if m = k then c_k else 0) -
        (if m = l then c_l else 0) + (if m = 0 then c_0 else 0)) :
    P.natDegree = d ∧ 0 < P.leadingCoeff ∧
      ∀ i : Fin d, P.coeff i.val ≠ 0 → decide (0 < P.coeff i.val) = σ.signs i.castSucc := by
  have hdeg : P.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · simp [hcoeff, show m ≠ d by omega, show m ≠ k by omega,
        show m ≠ l by omega, show m ≠ 0 by omega]
    · simp [hcoeff, show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega, hc_d.ne']
  have hlc : 0 < P.leadingCoeff := by
    rw [leadingCoeff, hdeg, hcoeff]
    simp [show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega, hc_d]
  refine ⟨hdeg, hlc, fun i hi_ne ↦ ?_⟩
  rw [hcoeff] at hi_ne ⊢
  simp only [i.2.ne, ↓reduceIte, zero_sub] at hi_ne ⊢
  by_cases hik : i.val = k
  · rw [show i.castSucc = j₁.castSucc from Fin.ext (hik.trans hj₁.symm), hj₁_f, hik]
    simp [hkl, hk0, not_lt.mpr (neg_lt_zero.mpr hc_k).le]
  · by_cases hil : i.val = l
    · rw [show i.castSucc = j₂.castSucc from Fin.ext (hil.trans hj₂.symm), hj₂_f, hil]
      simp [hkl.symm, hl0, not_lt.mpr (neg_lt_zero.mpr hc_l).le]
    · by_cases hi0 : i.val = 0
      · rw [show i.castSucc = 0 from Fin.ext hi0, h0, hi0]
        simp [hk0.symm, hl0.symm, hc_0]
      · simp [hik, hil, hi0] at hi_ne

/-! ### Part (1) Subcase A and Subcase B -/

private lemma theorem3_subcaseA {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = true) (j₁ : Fin d) (hj₁_even : Even j₁.val)
    (hj₁_f : σ.signs j₁.castSucc = false) :
    ∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ β < α₁ := by
  let k : ℕ := j₁.val
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ by
    simp [show j₁.castSucc = 0 from Fin.ext hk0, h0] at hj₁_f
  have hk_ge2 : 2 ≤ k := by rcases hj₁_even with ⟨m, hm⟩; omega
  have hk_lt : k < d := j₁.isLt
  have hkm1_odd : Odd (k - 1) := by rcases hj₁_even with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hdk_odd : Odd (d - k) := by
    rcases hd_odd with ⟨n, hn⟩; rcases hj₁_even with ⟨m, hm⟩; exact ⟨n - m, by omega⟩
  let ε : ℝ := 1 / (2 * (2 : ℝ) ^ d)
  have hε_pos : 0 < ε := by positivity
  let P₀ : ℝ[X] := C ε * X ^ d - X ^ k + 1
  have hP₀_coeff : ∀ m : ℕ, P₀.coeff m =
      (if m = d then ε else 0) - (if m = k then 1 else 0) + (if m = 0 then 1 else 0) := by
    intro m
    simp only [P₀, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one,
      mul_ite, mul_one, mul_zero]
  obtain ⟨hP₀_deg, hP₀_lc, hP₀_signs⟩ := threeTerm_deg_lc_signs hε_pos one_pos one_pos
    hk_ne0 hk_lt h0 j₁ rfl hj₁_f hP₀_coeff
  have hP₀_ne : P₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hP₀_lc.ne'
  have hP₀_deriv : ∀ x : ℝ, (derivative P₀).eval x =
      x ^ (k - 1) * ((d : ℝ) * ε * x ^ (d - k) - (k : ℝ)) := by
    intro x
    have hd_eq : derivative P₀ =
        C ((d : ℝ) * ε) * X ^ (d - 1) - C (k : ℝ) * X ^ (k - 1) := by
      dsimp [P₀]
      rw [derivative_add, derivative_sub, derivative_C_mul_X_pow, derivative_X_pow,
        derivative_one, add_zero, mul_comm ε (d : ℝ)]
    rw [hd_eq]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hpow : x ^ (d - 1) = x ^ (k - 1) * x ^ (d - k) := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    ring
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨x_c, hx_c_pos, hx_c_eq⟩ :=
    exists_pow_eq_linear (m := d - k) (by omega) (div_pos hk_pos (mul_pos hd_pos hε_pos))
  have hx_c_mul : (d : ℝ) * ε * x_c ^ (d - k) = (k : ℝ) := by
    rw [hx_c_eq]; field_simp [hd_pos.ne', hε_pos.ne']
  have hmono_neg : StrictMonoOn (fun x ↦ P₀.eval x) (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0) P₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [Polynomial.deriv, hP₀_deriv]
    exact mul_pos_of_neg_of_neg (odd_pow_neg_of_neg hx hkm1_odd)
      (by have := odd_pow_neg_of_neg hx hdk_odd; nlinarith [mul_pos hd_pos hε_pos])
  have hanti_mid : StrictAntiOn (fun x ↦ P₀.eval x) (Icc 0 x_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x_c) P₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Polynomial.deriv, hP₀_deriv]
    have hpow : x ^ (d - k) < x_c ^ (d - k) := pow_lt_pow_left₀ hx.2 hx.1.le (by omega)
    exact mul_neg_of_pos_of_neg (pow_pos hx.1 _) (by nlinarith [mul_pos hd_pos hε_pos, hx_c_mul])
  have hmono_pos : StrictMonoOn (fun x ↦ P₀.eval x) (Ici x_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x_c) P₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [Polynomial.deriv, hP₀_deriv]
    have hpow : x_c ^ (d - k) < x ^ (d - k) := pow_lt_pow_left₀ hx hx_c_pos.le (by omega)
    exact mul_pos (pow_pos (hx_c_pos.trans hx) _) (by nlinarith [mul_pos hd_pos hε_pos, hx_c_mul])
  have hP₀_neg1 : P₀.eval (-1) = -ε := by
    simp only [P₀, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    rw [hd_odd.neg_one_pow, hj₁_even.neg_one_pow]
    ring
  have hP₀_half_neg : 0 < P₀.eval (-(1 / 2)) := by
    simp only [P₀, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    have hd_le : (1 / 2 : ℝ) ^ d ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd3).trans (by norm_num)
    have hk_le : (1 / 2 : ℝ) ^ k ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge2).trans (by norm_num)
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ d :=
      (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_right₀ (by norm_num) hd3)
    have h16 : (16 : ℝ) ≤ 2 * (2 : ℝ) ^ d := by linarith
    have hε_le : ε ≤ 1 / 16 := by
      dsimp [ε]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h16 |>.trans_eq (by norm_num)
    rw [hd_odd.neg_pow, hj₁_even.neg_pow]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d]
  have hP₀_1 : P₀.eval 1 = ε := by simp [P₀]
  have hP₀_2 : P₀.eval 2 < 0 := by
    simp only [P₀, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    have he2 : ε * (2 : ℝ) ^ d = 1 / 2 := by
      dsimp [ε]; field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
    have hk4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hk_ge2)
    linarith
  have hP₀_xc_neg : P₀.eval x_c < 0 := by
    rcases lt_trichotomy x_c 2 with hlt | rfl | hgt
    · exact (hmono_pos le_rfl hlt.le hlt).trans hP₀_2
    · exact hP₀_2
    · exact (hanti_mid ⟨by norm_num, hgt.le⟩ ⟨hx_c_pos.le, le_rfl⟩ hgt).trans hP₀_2
  have hsimple : ∀ r : ℝ, P₀.eval r = 0 → (derivative P₀).eval r ≠ 0 := by
    intro r hr_ev hr_der
    rw [hP₀_deriv, mul_eq_zero] at hr_der
    rcases hr_der with hpow | hlin
    · have hr0 : r = 0 := eq_zero_of_pow_eq_zero hpow
      subst hr0; simp [P₀, zero_pow (by omega : d ≠ 0), zero_pow hk_ne0] at hr_ev
    · have hr_pow : r ^ (d - k) = x_c ^ (d - k) := by nlinarith [mul_pos hd_pos hε_pos, hx_c_mul]
      have hr_pos : 0 < r := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [zero_pow (by omega : d - k ≠ 0)] at hr_pow; linarith [pow_pos hx_c_pos (d - k)]
        · linarith [odd_pow_neg_of_neg hlt hdk_odd, pow_pos hx_c_pos (d - k)]
      have hreq : r = x_c := by
        rcases lt_trichotomy r x_c with hlt | rfl | hgt
        · linarith [pow_lt_pow_left₀ hlt hr_pos.le (by omega : d - k ≠ 0)]
        · rfl
        · linarith [pow_lt_pow_left₀ hgt hx_c_pos.le (by omega : d - k ≠ 0)]
      subst hreq; linarith [hP₀_xc_neg]
  have hcards : P₀.roots.card ≤ 3 :=
    roots_card_le_three_of_three_monotone hP₀_ne hmono_neg hanti_mid hmono_pos hsimple
  have hnr : d - 3 ≤ ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have hsum := nonreal_card_eq_sub_roots_card hP₀_ne hP₀_deg; omega
  let M : ℝ := max 3 (2 / ε)
  have hM2 : 2 < M := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _)
  have hM1 : 1 ≤ M := by linarith
  have hP₀_M : 0 < P₀.eval M := by
    simp only [P₀, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    have hpow_d : M ^ d = M ^ k * M ^ (d - k) := by rw [← pow_add]; congr 1; omega
    have hM_dk : 2 / ε ≤ M ^ (d - k) :=
      (le_max_right (3 : ℝ) (2 / ε)).trans (le_self_pow₀ hM1 (by omega))
    have hε_dk : 2 ≤ ε * M ^ (d - k) := by
      calc (2 : ℝ) = ε * (2 / ε) := by field_simp [hε_pos.ne']
        _ ≤ ε * M ^ (d - k) := mul_le_mul_of_nonneg_left hM_dk hε_pos.le
    have hMk : 0 < M ^ k := pow_pos (by linarith) k
    have hmul : 2 * M ^ k ≤ ε * M ^ d := by
      rw [hpow_d]
      exact (mul_le_mul_of_nonneg_right hε_dk hMk.le).trans_eq (by ring)
    linarith
  obtain ⟨a, ha_real, β, α₁, α₂, hβ, hα₁, hα₂, hrβ, hr₁, hr₂, h1lt, _, _, _, _, hβ_lt1⟩ :=
    realizes_two_one_of_intervals P₀ σ hP₀_deg hP₀_lc hP₀_signs hnr
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) le_rfl hM2
      (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (-1 : ℝ) < -(1 / 2))
      (mul_neg_of_pos_of_neg (by simpa [hP₀_1] using hε_pos) hP₀_2)
      (mul_neg_of_neg_of_pos hP₀_2 hP₀_M)
      (mul_neg_of_neg_of_pos (by simpa [hP₀_neg1] using neg_lt_zero.mpr hε_pos) hP₀_half_neg)
  exact ⟨a, ha_real, β, α₁, α₂, hβ, hα₁, hα₂, hrβ, hr₁, hr₂, by linarith⟩

private lemma theorem3_subcaseB {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = true) (j₂ : Fin d) (hj₂_odd : Odd j₂.val)
    (hj₂_f : σ.signs j₂.castSucc = false) :
    IsRealizable σ 2 1 := by
  let l : ℕ := j₂.val
  have hl_ge1 : 1 ≤ l := by rcases hj₂_odd with ⟨m, hm⟩; omega
  have hl_lt : l < d := j₂.isLt
  have hlm1_even : Even (l - 1) := by rcases hj₂_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hdl_even : Even (d - l) := by
    rcases hd_odd with ⟨n, hn⟩; rcases hj₂_odd with ⟨m, hm⟩; exact ⟨n - m, by omega⟩
  have hdl_ge2 : 2 ≤ d - l := by rcases hdl_even with ⟨q, hq⟩; omega
  let P₂ : ℝ[X] := X ^ d - X ^ l
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  obtain ⟨x_c, hx_c_pos, hx_c_eq⟩ :=
    exists_pow_eq_linear (m := d - l) (by omega) (div_pos hl_pos hd_pos)
  have hx_c_mul : (d : ℝ) * x_c ^ (d - l) = (l : ℝ) := by rw [hx_c_eq]; field_simp [hd_pos.ne']
  have hx_c_lt1 : x_c < 1 := by
    by_contra hge; push Not at hge
    have h1 : (1 : ℝ) ≤ x_c ^ (d - l) := one_le_pow₀ hge
    have h3 : d ≤ l := by exact_mod_cast (by nlinarith [hx_c_mul] : (d : ℝ) ≤ l)
    omega
  have hP₂_xc : P₂.eval x_c < 0 := by
    simp only [P₂, eval_sub, eval_pow, eval_X]
    have hpow : x_c ^ d = x_c ^ l * x_c ^ (d - l) := by rw [← pow_add]; congr 1; omega
    have hlt1 : x_c ^ (d - l) < 1 := by
      rw [hx_c_eq]; exact (div_lt_one hd_pos).mpr (by exact_mod_cast hl_lt)
    rw [hpow]; nlinarith [pow_pos hx_c_pos l]
  have hP₂_neg_xc : P₂.eval (-x_c) = -P₂.eval x_c := by
    simp only [P₂, eval_sub, eval_pow, eval_X]
    rw [hd_odd.neg_pow, hj₂_odd.neg_pow]; ring
  let ε : ℝ := (-P₂.eval x_c) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let P₂ε : ℝ[X] := P₂ + C ε
  have hP₂ε_coeff : ∀ m : ℕ, P₂ε.coeff m =
      (if m = d then 1 else 0) - (if m = l then 1 else 0) + (if m = 0 then ε else 0) := by
    intro m; simp only [P₂ε, P₂, coeff_add, coeff_sub, coeff_X_pow, coeff_C]
  obtain ⟨hP₂ε_deg, hP₂ε_lc, hP₂ε_signs⟩ := threeTerm_deg_lc_signs one_pos one_pos hε_pos
    (by omega : l ≠ 0) hl_lt h0 j₂ rfl hj₂_f hP₂ε_coeff
  have hP₂ε_ne : P₂ε ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hP₂ε_lc.ne'
  have hP₂ε_deriv : ∀ x : ℝ, (derivative P₂ε).eval x =
      x ^ (l - 1) * ((d : ℝ) * x ^ (d - l) - (l : ℝ)) := by
    intro x
    have hd_eq : derivative P₂ε = C (d : ℝ) * X ^ (d - 1) - C (l : ℝ) * X ^ (l - 1) := by
      dsimp [P₂ε, P₂]
      rw [derivative_add, derivative_sub, derivative_X_pow, derivative_X_pow,
        derivative_C, add_zero]
    rw [hd_eq]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hpow : x ^ (d - 1) = x ^ (l - 1) * x ^ (d - l) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hdl_pow_lt : ∀ x : ℝ, |x| < x_c → x ^ (d - l) < x_c ^ (d - l) := by
    intro x hx
    have hsq : x ^ 2 < x_c ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hx_c_pos])
    rcases hdl_even with ⟨q, hq⟩
    rw [show d - l = 2 * q by omega, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hsq (sq_nonneg x) (by omega)
  have hdl_pow_gt : ∀ x : ℝ, x_c < |x| → x_c ^ (d - l) < x ^ (d - l) := by
    intro x hx
    have hsq : x_c ^ 2 < x ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hx_c_pos])
    rcases hdl_even with ⟨q, hq⟩
    rw [show d - l = 2 * q by omega, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hsq (sq_nonneg x_c) (by omega)
  have hmono_left : StrictMonoOn (fun x ↦ P₂ε.eval x) (Iic (-x_c)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic (-x_c)) P₂ε.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx
    have hx' : x < -x_c := mem_Iio.mp hx
    rw [Polynomial.deriv, hP₂ε_deriv]
    refine mul_pos (even_pow_pos_of_ne_zero (by linarith) hlm1_even) ?_
    have hgt : x_c < |x| := by rw [abs_of_neg (by linarith)]; linarith
    nlinarith [hdl_pow_gt x hgt, hx_c_mul]
  have hanti_left : StrictAntiOn (fun x ↦ P₂ε.eval x) (Icc (-x_c) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-x_c) 0)
      P₂ε.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Polynomial.deriv, hP₂ε_deriv]
    refine mul_neg_of_pos_of_neg (even_pow_pos_of_ne_zero hx.2.ne hlm1_even) ?_
    have hlt : |x| < x_c := by rw [abs_of_neg hx.2]; linarith [hx.1]
    nlinarith [hdl_pow_lt x hlt, hx_c_mul]
  have hanti_right : StrictAntiOn (fun x ↦ P₂ε.eval x) (Icc 0 x_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x_c) P₂ε.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Polynomial.deriv, hP₂ε_deriv]
    refine mul_neg_of_pos_of_neg (even_pow_pos_of_ne_zero hx.1.ne' hlm1_even) ?_
    have hlt : |x| < x_c := by rw [abs_of_pos hx.1]; exact hx.2
    nlinarith [hdl_pow_lt x hlt, hx_c_mul]
  have hanti_mid : StrictAntiOn (fun x ↦ P₂ε.eval x) (Icc (-x_c) x_c) := by
    intro x hx y hy hxy
    rcases le_or_gt y 0 with hy0 | hy0
    · exact hanti_left ⟨hx.1, hxy.le.trans hy0⟩ ⟨hy.1, hy0⟩ hxy
    · rcases le_or_gt x 0 with hx0 | hx0
      · have h1 : P₂ε.eval y < P₂ε.eval 0 := hanti_right ⟨le_rfl, hx_c_pos.le⟩ ⟨hy0.le, hy.2⟩ hy0
        rcases eq_or_lt_of_le hx0 with rfl | hxlt
        · exact h1
        · exact h1.trans (hanti_left ⟨hx.1, hxlt.le⟩ ⟨by linarith, le_rfl⟩ hxlt)
      · exact hanti_right ⟨hx0.le, hx.2⟩ ⟨hy0.le, hy.2⟩ hxy
  have hmono_right : StrictMonoOn (fun x ↦ P₂ε.eval x) (Ici x_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x_c) P₂ε.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [Polynomial.deriv, hP₂ε_deriv]
    refine mul_pos (even_pow_pos_of_ne_zero (hx_c_pos.trans hx).ne' hlm1_even) ?_
    have hgt : x_c < |x| := by rw [abs_of_pos (hx_c_pos.trans hx)]; exact hx
    nlinarith [hdl_pow_gt x hgt, hx_c_mul]
  have hP₂ε_0 : P₂ε.eval 0 = ε := by
    simp [P₂ε, P₂, zero_pow (by omega : d ≠ 0), zero_pow (by omega : l ≠ 0)]
  have hP₂ε_neg_xc : 0 < P₂ε.eval (-x_c) := by
    simp only [P₂ε, eval_add, eval_C, hP₂_neg_xc]; linarith
  have hP₂ε_xc : P₂ε.eval x_c < 0 := by simp only [P₂ε, eval_add, eval_C]; dsimp [ε]; linarith
  have hsimple : ∀ r : ℝ, P₂ε.eval r = 0 → (derivative P₂ε).eval r ≠ 0 := by
    intro r hr_ev hr_der
    rw [hP₂ε_deriv, mul_eq_zero] at hr_der
    rcases hr_der with hpow | hlin
    · have hr0 : r = 0 := eq_zero_of_pow_eq_zero hpow
      subst hr0; linarith [hP₂ε_0]
    · have hr_pow : r ^ (d - l) = x_c ^ (d - l) :=
        mul_left_cancel₀ hd_pos.ne' (by linarith [hx_c_mul])
      rcases lt_trichotomy |r| x_c with hlt | heq | hgt
      · linarith [hdl_pow_lt r hlt]
      · rcases abs_eq hx_c_pos.le |>.mp heq with rfl | rfl
        · linarith [hP₂ε_xc]
        · linarith [hP₂ε_neg_xc]
      · linarith [hdl_pow_gt r hgt]
  have hcards : P₂ε.roots.card ≤ 3 :=
    roots_card_le_three_of_three_monotone hP₂ε_ne hmono_left hanti_mid hmono_right hsimple
  have hnr : d - 3 ≤ ((P₂ε.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have hsum := nonreal_card_eq_sub_roots_card hP₂ε_ne hP₂ε_deg; omega
  let M : ℝ := max 2 (ε + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_gt_xc : x_c < M := by linarith
  have hP₂_M_ge : 3 * M ≤ M ^ d - M ^ l := by
    have hpow : M ^ d = M ^ l * M ^ (d - l) := by rw [← pow_add]; congr 1; omega
    have hM_dl : 4 ≤ M ^ (d - l) := calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM2 2
      _ ≤ M ^ (d - l) := pow_le_pow_right₀ (by linarith) hdl_ge2
    have hMl : M ≤ M ^ l := le_self_pow₀ (by linarith) (by omega : l ≠ 0)
    nlinarith
  have hP₂ε_neg_M : P₂ε.eval (-M) < 0 := by
    simp only [P₂ε, P₂, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    rw [hd_odd.neg_pow, hj₂_odd.neg_pow]
    have hM_ge_eps : ε + 1 ≤ M := le_max_right _ _
    linarith
  have hP₂ε_M : 0 < P₂ε.eval M := by
    simp only [P₂ε, P₂, eval_add, eval_sub, eval_pow, eval_X, eval_C]; linarith
  let p₁ : ℝ := min (x_c / 2) (ε / 2)
  have hp₁_pos : 0 < p₁ := by positivity
  have hp₁_lt_xc : p₁ < x_c := (min_le_left _ _).trans_lt (by linarith)
  have hp₁_pos_ev : 0 < P₂ε.eval p₁ := by
    simp only [P₂ε, P₂, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    have hpow_l : p₁ ^ l ≤ p₁ :=
      (pow_le_pow_of_le_one hp₁_pos.le (hp₁_lt_xc.le.trans hx_c_lt1.le) hl_ge1).trans_eq
        (pow_one p₁)
    have hpow_d : 0 ≤ p₁ ^ d := pow_nonneg hp₁_pos.le d
    have hp₁_eps : p₁ ≤ ε / 2 := min_le_right _ _
    linarith
  obtain ⟨a, ha_real, _⟩ := realizes_two_one_of_intervals P₂ε σ hP₂ε_deg hP₂ε_lc hP₂ε_signs hnr
    hp₁_pos hp₁_lt_xc le_rfl hM_gt_xc (neg_lt_zero.mpr hx_c_pos) (by linarith : -M < -x_c)
    (mul_neg_of_pos_of_neg hp₁_pos_ev hP₂ε_xc) (mul_neg_of_neg_of_pos hP₂ε_xc hP₂ε_M)
    (mul_neg_of_neg_of_pos hP₂ε_neg_M hP₂ε_neg_xc)
  rw [isRealizable_iff]
  exact ⟨a, ha_real⟩

/-- **Theorem 3(1)** (`\label{tm21}`): Every sign pattern $\sigma$ of odd degree $d \ge 3$
compatible with $(2, 1)$ is realizable. -/
theorem theorem3_part1 {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 2 1) :
    IsRealizable σ 2 1 := by
  obtain ⟨hd_odd, hd3, h0, hc2, _⟩ := compat_two_one hcompat
  by_cases heven : ∃ j₁ : Fin d, Even j₁.val ∧ σ.signs j₁.castSucc = false
  · obtain ⟨j₁, hj₁_even, hj₁_f⟩ := heven
    obtain ⟨a, ha, _⟩ := theorem3_subcaseA hd_odd hd3 h0 j₁ hj₁_even hj₁_f
    rw [isRealizable_iff]
    exact ⟨a, ha⟩
  · push Not at heven
    obtain ⟨j₂, hj₂_f⟩ := exists_false_of_two_signChanges hc2
    have hj₂_odd : Odd j₂.val := by
      by_contra hnot
      exact (heven j₂ (Nat.not_odd_iff_even.mp hnot)) hj₂_f
    exact theorem3_subcaseB hd_odd hd3 h0 j₂ hj₂_odd hj₂_f

/-! ### Part (2): Five root-modulus orderings via $U_A(x) = x^d - A x^k - x^l + A$ -/

private noncomputable def familyU (d k l : ℕ) (A : ℝ) : ℝ[X] :=
  X ^ d - C A * X ^ k - X ^ l + C A

private lemma familyU_coeff (d k l : ℕ) (A : ℝ) (m : ℕ) :
    (familyU d k l A).coeff m =
      (if m = d then 1 else 0) - (if m = k then A else 0) - (if m = l then 1 else 0) +
        (if m = 0 then A else 0) := by
  simp only [familyU, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C,
    mul_ite, mul_one, mul_zero]

private lemma familyU_natDegree_and_lc {d k l : ℕ} (A : ℝ) (hkd : k < d) (hld : l < d)
    (hd0 : 0 < d) :
    (familyU d k l A).natDegree = d ∧ (familyU d k l A).leadingCoeff = 1 := by
  have hdeg : (familyU d k l A).natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · simp [familyU_coeff, show m ≠ d by omega, show m ≠ k by omega,
        show m ≠ l by omega, show m ≠ 0 by omega]
    · simp [familyU_coeff, show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega]
  have hlc : (familyU d k l A).leadingCoeff = 1 := by
    rw [leadingCoeff, hdeg, familyU_coeff]
    simp [show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega]
  exact ⟨hdeg, hlc⟩

private lemma familyU_deriv (d k l : ℕ) (A : ℝ) :
    derivative (familyU d k l A) =
      C (d : ℝ) * X ^ (d - 1) - C ((k : ℝ) * A) * X ^ (k - 1) - C (l : ℝ) * X ^ (l - 1) := by
  dsimp [familyU]
  rw [derivative_add, derivative_sub, derivative_sub, derivative_X_pow,
    derivative_C_mul_X_pow, derivative_X_pow, derivative_C, add_zero, mul_comm A (k : ℝ)]

private lemma familyU_eval_neg {d k l : ℕ} (hd : Odd d) (hk : Even k) (hl : Odd l)
    (hld : l < d) (A y : ℝ) :
    (familyU d k l A).eval (-y) = y ^ l * (1 - y ^ (d - l)) + A * (1 - y ^ k) := by
  simp only [familyU, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
    hd.neg_pow, hk.neg_pow, hl.neg_pow]
  have hpow : y ^ d = y ^ l * y ^ (d - l) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

private lemma familyU_eval_deriv_neg_one {d k l : ℕ} (hd : Odd d) (hk : Even k) (hl : Odd l)
    (hk0 : k ≠ 0) (A : ℝ) :
    (derivative (familyU d k l A)).eval (-1) = (d : ℝ) + (k : ℝ) * A - (l : ℝ) := by
  rw [familyU_deriv]
  have hdm1 : Even (d - 1) := by rcases hd with ⟨n, hn⟩; exact ⟨n, by omega⟩
  have hkm1 : Odd (k - 1) := by rcases hk with ⟨n, hn⟩; exact ⟨n - 1, by omega⟩
  have hlm1 : Even (l - 1) := by rcases hl with ⟨n, hn⟩; exact ⟨n, by omega⟩
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hdm1.neg_one_pow,
    hkm1.neg_one_pow, hlm1.neg_one_pow, mul_one, mul_neg]
  ring

private lemma familyU_nonpos_root_eq_neg_one {d k l : ℕ} (hd : Odd d) (hk : Even k) (hl : Odd l)
    (hk0 : k ≠ 0) (hl0 : l ≠ 0) (hld : l < d) {A : ℝ} (hA : 0 < A) {x : ℝ} (hx : x ≤ 0)
    (hev : (familyU d k l A).eval x = 0) :
    x = -1 := by
  let y := -x
  have hy_nonneg : 0 ≤ y := neg_nonneg.mpr hx
  have hevy : y ^ l * (1 - y ^ (d - l)) + A * (1 - y ^ k) = 0 := by
    have h := familyU_eval_neg hd hk hl hld A (-x)
    simpa [y, neg_neg, hev] using h.symm
  rcases eq_or_lt_of_le hy_nonneg with hy0 | hy_pos
  · rw [← hy0, zero_pow hl0, zero_mul, zero_add, zero_pow hk0, sub_zero, mul_one] at hevy
    linarith
  · rcases lt_trichotomy y 1 with hy_lt | hy1 | hy_gt
    · have h1 : 0 < y ^ l * (1 - y ^ (d - l)) :=
        mul_pos (pow_pos hy_pos l) (sub_pos.mpr (pow_lt_one₀ hy_nonneg hy_lt (by omega)))
      have h2 : 0 < A * (1 - y ^ k) :=
        mul_pos hA (sub_pos.mpr (pow_lt_one₀ hy_nonneg hy_lt hk0))
      linarith
    · exact neg_eq_iff_eq_neg.mp hy1
    · have h1 : y ^ l * (1 - y ^ (d - l)) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hy_pos l) (sub_neg.mpr (one_lt_pow₀ hy_gt (by omega)))
      have h2 : A * (1 - y ^ k) < 0 :=
        mul_neg_of_pos_of_neg hA (sub_neg.mpr (one_lt_pow₀ hy_gt hk0))
      linarith

private lemma familyU_deriv_factor {d k l : ℕ} (hkd : k < d) (hld : l < d) (hkl : k ≠ l)
    (hk0 : k ≠ 0) (hl0 : l ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Ioi 0) ∧
      StrictMonoOn g (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → (derivative (familyU d k l A)).eval x = x ^ (max k l - 1) * g x) ∧
      (∃ M > 1, 0 < g M) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases hlk : l < k
  · let g : ℝ → ℝ := fun x ↦ (d : ℝ) * x ^ (d - k) - (k : ℝ) * A - (l : ℝ) / x ^ (k - l)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_const.mul (continuous_pow _)).sub continuous_const).continuousOn.sub
        (continuousOn_const.div (continuous_pow _).continuousOn fun x hx ↦
          pow_ne_zero _ (mem_Ioi.mp hx).ne')
    · intro x hx y hy hxy
      have h1 : (d : ℝ) * x ^ (d - k) < (d : ℝ) * y ^ (d - k) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by omega)) hd0
      have h2 : (l : ℝ) / y ^ (k - l) < (l : ℝ) / x ^ (k - l) :=
        div_lt_div_of_pos_left (by exact_mod_cast (by omega : 0 < l))
          (pow_pos (mem_Ioi.mp hx) _) (pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by omega))
      dsimp [g]; linarith
    · intro x hx
      rw [familyU_deriv]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, g, max_eq_left hlk.le]
      have hpow1 : x ^ (d - 1) = x ^ (k - 1) * x ^ (d - k) := by rw [← pow_add]; congr 1; omega
      have hpow2 : x ^ (k - 1) = x ^ (l - 1) * x ^ (k - l) := by rw [← pow_add]; congr 1; omega
      rw [hpow1, hpow2]
      have hx_ne : x ^ (k - l) ≠ 0 := pow_ne_zero _ hx.ne'
      field_simp [hx_ne]
    · let M : ℝ := max 2 (((k : ℝ) * A + (l : ℝ) + 1) / (d : ℝ))
      refine ⟨M, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_⟩
      have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
      have hdiv : (l : ℝ) / M ^ (k - l) ≤ (l : ℝ) := div_le_self (by positivity) (one_le_pow₀ hM1)
      have hbig : (k : ℝ) * A + (l : ℝ) + 1 ≤ (d : ℝ) * M :=
        (div_le_iff₀ hd0).mp (le_max_right _ _) |>.trans_eq (mul_comm M (d : ℝ))
      have hbig2 : (d : ℝ) * M ≤ (d : ℝ) * M ^ (d - k) :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hM1 (by omega)) hd0.le
      dsimp [g]; linarith
  · have hkl' : k < l := lt_of_le_of_ne (not_lt.mp hlk) hkl
    let g : ℝ → ℝ := fun x ↦ (d : ℝ) * x ^ (d - l) - (l : ℝ) - ((k : ℝ) * A) / x ^ (l - k)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_const.mul (continuous_pow _)).sub continuous_const).continuousOn.sub
        (continuousOn_const.div (continuous_pow _).continuousOn fun x hx ↦
          pow_ne_zero _ (mem_Ioi.mp hx).ne')
    · intro x hx y hy hxy
      have h1 : (d : ℝ) * x ^ (d - l) < (d : ℝ) * y ^ (d - l) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by omega)) hd0
      have hkA_pos : 0 < (k : ℝ) * A := mul_pos (by exact_mod_cast (by omega : 0 < k)) hA
      have h2 : ((k : ℝ) * A) / y ^ (l - k) < ((k : ℝ) * A) / x ^ (l - k) :=
        div_lt_div_of_pos_left hkA_pos (pow_pos (mem_Ioi.mp hx) _)
          (pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by omega))
      dsimp [g]; linarith
    · intro x hx
      rw [familyU_deriv]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, g, max_eq_right hkl'.le]
      have hpow1 : x ^ (d - 1) = x ^ (l - 1) * x ^ (d - l) := by rw [← pow_add]; congr 1; omega
      have hpow2 : x ^ (l - 1) = x ^ (k - 1) * x ^ (l - k) := by rw [← pow_add]; congr 1; omega
      rw [hpow1, hpow2]
      have hx_ne : x ^ (l - k) ≠ 0 := pow_ne_zero _ hx.ne'
      field_simp [hx_ne]; ring
    · let M : ℝ := max 2 (((k : ℝ) * A + (l : ℝ) + 1) / (d : ℝ))
      refine ⟨M, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_⟩
      have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
      have hdiv : ((k : ℝ) * A) / M ^ (l - k) ≤ (k : ℝ) * A :=
        div_le_self (by positivity) (one_le_pow₀ hM1)
      have hbig : (k : ℝ) * A + (l : ℝ) + 1 ≤ (d : ℝ) * M :=
        (div_le_iff₀ hd0).mp (le_max_right _ _) |>.trans_eq (mul_comm M (d : ℝ))
      have hbig2 : (d : ℝ) * M ≤ (d : ℝ) * M ^ (d - l) :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hM1 (by omega)) hd0.le
      dsimp [g]; linarith

private lemma theorem3_part2_base_W {d k l : ℕ} (hd : Odd d) (hk : Even k) (hl : Odd l)
    (hk0 : k ≠ 0) (hl0 : l ≠ 0) (hkd : k < d) (hld : l < d) (hkl : k ≠ l) :
    let A : ℝ := ((d : ℝ) - l + 1) / k
    let W : ℝ[X] := familyU d k l A
    0 < A ∧ W.natDegree = d ∧ W.leadingCoeff = 1 ∧ W.eval (-1) = 0 ∧ W.eval 1 = 0 ∧
      ∃ x_c > 1, W.eval x_c < 0 ∧
        (∃ M > x_c, 0 < W.eval M) ∧
        d - 3 ≤ ((W.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
  intro A W
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hA : 0 < A := by
    have hld' : (l : ℝ) < d := by exact_mod_cast hld
    exact div_pos (by linarith) hk_pos
  obtain ⟨hW_deg, hW_lc⟩ := familyU_natDegree_and_lc (d := d) A hkd hld (by omega)
  have hW_ne : W ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hW_lc]; exact one_ne_zero)
  have hW_neg1 : W.eval (-1) = 0 := by rw [familyU_eval_neg hd hk hl hld A 1]; simp
  have hW_1 : W.eval 1 = 0 := by simp [W, familyU]
  have hkA : (k : ℝ) * A = (d : ℝ) - l + 1 := by dsimp [A]; field_simp [hk_pos.ne']
  have hW_d1 : (derivative W).eval 1 = -1 := by
    rw [familyU_deriv]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, hkA]; ring
  have hW_dneg1 : (derivative W).eval (-1) = 2 * ((d : ℝ) - l) + 1 := by
    rw [familyU_eval_deriv_neg_one hd hk hl hk0 A, hkA]; ring
  obtain ⟨g, hg_cont, hg_mono, hg_fac, M₁, hM₁_gt1, hg_M₁⟩ :=
    familyU_deriv_factor hkd hld hkl hk0 hl0 hA
  have hg_1 : g 1 = -1 := by
    have h := hg_fac 1 zero_lt_one; rw [one_pow, one_mul] at h; linarith [hW_d1]
  have hg_cont_Icc : ContinuousOn g (Icc 1 M₁) :=
    hg_cont.mono (fun x hx ↦ mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx.1))
  obtain ⟨x_c, hx_c_mem, hx_c_g0⟩ :=
    intermediate_value_Ioo hM₁_gt1.le hg_cont_Icc ⟨by linarith [hg_1], hg_M₁⟩
  have hx_c_gt1 : 1 < x_c := hx_c_mem.1
  have hx_c_pos : 0 < x_c := zero_lt_one.trans hx_c_gt1
  have hanti : StrictAntiOn (fun x ↦ W.eval x) (Icc 0 x_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x_c) W.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [Polynomial.deriv, hg_fac x hx.1]
    have hlt := hg_mono (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hx_c_pos) hx.2
    exact mul_neg_of_pos_of_neg (pow_pos hx.1 _) (by linarith [hx_c_g0])
  have hmono : StrictMonoOn (fun x ↦ W.eval x) (Ici x_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x_c) W.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [Polynomial.deriv, hg_fac x (hx_c_pos.trans hx)]
    have hgt := hg_mono (mem_Ioi.mpr hx_c_pos) (mem_Ioi.mpr (hx_c_pos.trans hx)) hx
    exact mul_pos (pow_pos (hx_c_pos.trans hx) _) (by linarith [hx_c_g0])
  have hW_xc_neg : W.eval x_c < 0 := by
    have hlt := hanti ⟨zero_le_one, hx_c_gt1.le⟩ ⟨hx_c_pos.le, le_rfl⟩ hx_c_gt1; linarith [hW_1]
  have hsimple : ∀ r : ℝ, W.eval r = 0 → (derivative W).eval r ≠ 0 := by
    intro r hr_ev
    rcases le_or_gt r 0 with hr_le | hr_pos
    · have hr_eq := familyU_nonpos_root_eq_neg_one hd hk hl hk0 hl0 hld hA hr_le hr_ev
      subst hr_eq; rw [hW_dneg1]
      have : (l : ℝ) < d := by exact_mod_cast hld
      linarith
    · rcases lt_trichotomy r x_c with hlt | rfl | hgt
      · rw [hg_fac r hr_pos]
        have hg_lt := hg_mono (mem_Ioi.mpr hr_pos) (mem_Ioi.mpr hx_c_pos) hlt
        exact (mul_neg_of_pos_of_neg (pow_pos hr_pos _) (by linarith [hx_c_g0])).ne
      · linarith [hW_xc_neg]
      · rw [hg_fac r hr_pos]
        have hg_gt := hg_mono (mem_Ioi.mpr hx_c_pos) (mem_Ioi.mpr hr_pos) hgt
        exact (mul_pos (pow_pos hr_pos _) (by linarith [hx_c_g0])).ne'
  have hW_roots_le : W.roots.card ≤ 3 := by
    have hnodup : W.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro r; rw [count_roots]
      by_cases hr : W.eval r = 0
      · exact rootMultiplicity_le_one_of_deriv_ne_zero (hsimple r hr)
      · rw [Polynomial.rootMultiplicity_eq_zero hr]; exact zero_le_one
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    let S := W.roots.toFinset
    have hsub : S ⊆ (S.filter (· ≤ 0)) ∪ (S.filter (· ∈ Icc 0 x_c)) ∪
        (S.filter (· ∈ Ici x_c)) := by
      intro r hr
      simp only [Finset.mem_union, Finset.mem_filter, hr, true_and, mem_Icc, mem_Ici]
      rcases le_or_gt r 0 with hr0 | hr0
      · exact Or.inl (Or.inl hr0)
      · rcases le_total r x_c with hrx | hxr
        · exact Or.inl (Or.inr ⟨hr0.le, hrx⟩)
        · exact Or.inr hxr
    have hc1 : (S.filter (· ≤ 0)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hW_ne] at hx hy
      rw [familyU_nonpos_root_eq_neg_one hd hk hl hk0 hl0 hld hA hx.2 hx.1,
        familyU_nonpos_root_eq_neg_one hd hk hl hk0 hl0 hld hA hy.2 hy.1]
    have hc2 : (S.filter (· ∈ Icc 0 x_c)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hW_ne] at hx hy
      exact hanti.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
    have hc3 : (S.filter (· ∈ Ici x_c)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hW_ne] at hx hy
      exact hmono.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
    calc W.roots.toFinset.card = S.card := rfl
      _ ≤ ((S.filter (· ≤ 0)) ∪ (S.filter (· ∈ Icc 0 x_c)) ∪ (S.filter (· ∈ Ici x_c))).card :=
        Finset.card_le_card hsub
      _ ≤ ((S.filter (· ≤ 0)) ∪ (S.filter (· ∈ Icc 0 x_c))).card +
          (S.filter (· ∈ Ici x_c)).card := Finset.card_union_le _ _
      _ ≤ (S.filter (· ≤ 0)).card + (S.filter (· ∈ Icc 0 x_c)).card +
          (S.filter (· ∈ Ici x_c)).card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 3 := by omega
  have hnr : d - 3 ≤ ((W.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have hsum := nonreal_card_eq_sub_roots_card hW_ne hW_deg; omega
  let M : ℝ := max (x_c + 1) (A + 3)
  have hM_gt : x_c < M := by linarith [le_max_left (x_c + 1) (A + 3)]
  have hW_M : 0 < W.eval M := by
    simp only [W, familyU, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    have hMk : M ^ k ≤ M ^ (d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hMl : M ^ l ≤ M ^ (d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hMd : M ^ d = M * M ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]; rw [pow_succ']
    have hMge : A + 3 ≤ M := le_max_right _ _
    have hdm1 : 0 < M ^ (d - 1) := pow_pos (by linarith) _
    nlinarith
  exact ⟨hA, hW_deg, hW_lc, hW_neg1, hW_1, x_c, hx_c_gt1, hW_xc_neg, ⟨M, hM_gt, hW_M⟩, hnr⟩

private lemma theorem3_part2_indices {d : ℕ} {σ : SignPattern d}
    (h0 : σ.signs 0 = true) (j₁ : Fin d) (hj₁_even : Even j₁.val)
    (hj₁_f : σ.signs j₁.castSucc = false) (j₂ : Fin d) (hj₂_odd : Odd j₂.val) :
    j₁.val ≠ 0 ∧ j₂.val ≠ 0 ∧ j₁.val ≠ j₂.val ∧ j₁.val < d ∧ j₂.val < d :=
  ⟨fun hk0 ↦ by simp [show j₁.castSucc = 0 from Fin.ext hk0, h0] at hj₁_f,
   by rcases hj₂_odd with ⟨m, hm⟩; omega,
   fun heq ↦ Nat.not_even_iff_odd.mpr hj₂_odd (by rw [← heq]; exact hj₁_even),
   j₁.isLt, j₂.isLt⟩

private lemma theorem3_part2_case_b {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = true) (j₁ : Fin d) (hj₁_even : Even j₁.val)
    (hj₁_f : σ.signs j₁.castSucc = false) (j₂ : Fin d) (hj₂_odd : Odd j₂.val)
    (hj₂_f : σ.signs j₂.castSucc = false) :
    ∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ β = α₁ := by
  let k := j₁.val
  let l := j₂.val
  obtain ⟨hk0, hl0, hkl, hkd, hld⟩ := theorem3_part2_indices h0 j₁ hj₁_even hj₁_f j₂ hj₂_odd
  let A : ℝ := ((d : ℝ) - l + 1) / k
  let W : ℝ[X] := familyU d k l A
  obtain ⟨hA, hW_deg, hW_lc, hW_neg1, hW_1, x_c, hx_c_gt1, hW_xc_neg, ⟨M, hM_gt, hW_M⟩, hnr⟩ :=
    theorem3_part2_base_W hd hj₁_even hj₂_odd hk0 hl0 hkd hld hkl
  have hW_ne : W ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hW_lc]; exact one_ne_zero)
  let P₁ : ℝ[X] := polyOf (stdWitness σ)
  let ΔA : ℝ := (P₁.eval 1 - P₁.eval (-1)) / 2
  let ΔC : ℝ := (P₁.eval 1 + P₁.eval (-1)) / 2
  let Q : ℝ[X] := P₁ - C ΔA * X ^ l - C ΔC
  have hQ_1 : Q.eval 1 = 0 := by
    simp only [Q, eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, ΔA, ΔC]; ring
  have hQ_neg1 : Q.eval (-1) = 0 := by
    simp only [Q, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [hj₂_odd.neg_one_pow]; dsimp [ΔA, ΔC]; ring
  obtain ⟨δ_nr, hδ_nr_pos, hnr_pert⟩ :=
    exists_small_perturbation_roots_le W Q hW_ne hW_deg hd3 hnr
  have hxc_neg_pos : 0 < -W.eval x_c := neg_pos.mpr hW_xc_neg
  let Bnd : ℝ := min (min (A / (|P₁.coeff k| + 1)) (1 / (|P₁.coeff l - ΔA| + 1)))
    (min (A / (|P₁.coeff 0 - ΔC| + 1))
      (min ((-W.eval x_c) / (2 * (|Q.eval x_c| + 1)))
        (W.eval M / (2 * (|Q.eval M| + 1)))))
  have hBnd_pos : 0 < Bnd := by positivity
  let η : ℝ := min (min δ_nr 1) Bnd / 2
  have hη_pos : 0 < η := by positivity
  have hη_nr : |η| < δ_nr := by
    rw [abs_of_pos hη_pos]
    have h1 : η < min δ_nr 1 :=
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans_lt
        (half_lt_self (by positivity))
    exact h1.trans_le (min_le_left _ _)
  have hη_Bnd : η < Bnd :=
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_lt (half_lt_self hBnd_pos)
  let R : ℝ[X] := W + C η * Q
  have hQ_coeff : ∀ m : ℕ, Q.coeff m =
      P₁.coeff m - (if m = l then ΔA else 0) - (if m = 0 then ΔC else 0) := by
    intro m
    simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, mul_ite, mul_one, mul_zero]
  have hW_coeff := familyU_coeff d k l A
  have hR_deg : R.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [coeff_add, coeff_C_mul, hW_coeff m, hQ_coeff m]
      dsimp [P₁]
      rw [coeff_polyOf_of_gt _ hm]
      simp [show m ≠ d by omega, show m ≠ k by omega, show m ≠ l by omega, show m ≠ 0 by omega]
    · rw [coeff_add, coeff_C_mul, hW_coeff d, hQ_coeff d]
      simp only [↓reduceIte, show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega,
        sub_zero, add_zero, P₁, coeff_polyOf_self, mul_one]; linarith
  have hR_lc : 0 < R.leadingCoeff := by
    rw [leadingCoeff, hR_deg, coeff_add, coeff_C_mul, hW_coeff d, hQ_coeff d]
    simp only [↓reduceIte, show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega,
      sub_zero, add_zero, P₁, coeff_polyOf_self, mul_one]; linarith
  have hη_bound : ∀ {c b : ℝ}, 0 < c → η < c / (|b| + 1) → |η * b| < c := by
    intro c b _ hlt
    rw [abs_mul, abs_of_pos hη_pos]
    have h1 : η * (|b| + 1) < c := (lt_div_iff₀ (by linarith [abs_nonneg b])).mp hlt
    nlinarith [abs_nonneg b]
  have hR_sign : HasSignPattern (coeffsOf d R) σ := by
    rw [hasSignPattern_iff]; intro j
    rw [coeffsOf_apply]
    have hR_j : R.coeff j.val =
        ((if j.val = d then 1 else 0) - (if j.val = k then A else 0) -
          (if j.val = l then 1 else 0) + (if j.val = 0 then A else 0)) +
        η * (P₁.coeff j.val - (if j.val = l then ΔA else 0) -
          (if j.val = 0 then ΔC else 0)) := by
      rw [coeff_add, coeff_C_mul, hW_coeff j.val, hQ_coeff j.val]
    have hP₁_ne := (hasSignPattern_iff.mp (hasSignPattern_stdWitness σ) j).1
    have hP₁_dec := (hasSignPattern_iff.mp (hasSignPattern_stdWitness σ) j).2
    have hP₁_eq : P₁.coeff j.val = stdWitness σ j := coeff_polyOf_of_lt _ j.2
    by_cases hjk : j.val = k
    · have hbd : |η * P₁.coeff k| < A := hη_bound hA
        (hη_Bnd.trans_le (le_trans (min_le_left _ _) (min_le_left _ _)))
      have hcoeff : R.coeff j.val = -A + η * P₁.coeff k := by
        rw [hR_j, hjk]
        simp [show k ≠ d by omega, show k ≠ l by omega, show k ≠ 0 by omega]
      have hneg : R.coeff j.val < 0 := by
        rw [hcoeff]; linarith [le_abs_self (η * P₁.coeff k)]
      refine ⟨hneg.ne, ?_⟩
      rw [show j.castSucc = j₁.castSucc from Fin.ext hjk, hj₁_f,
        decide_eq_false (not_lt.mpr hneg.le)]
    · by_cases hjl : j.val = l
      · have hbd : |η * (P₁.coeff l - ΔA)| < 1 := hη_bound zero_lt_one
          (hη_Bnd.trans_le (le_trans (min_le_left _ _) (min_le_right _ _)))
        have hcoeff : R.coeff j.val = -1 + η * (P₁.coeff l - ΔA) := by
          rw [hR_j, hjl]
          simp [show l ≠ d by omega, show l ≠ k by omega, show l ≠ 0 by omega]
        have hneg : R.coeff j.val < 0 := by
          rw [hcoeff]; linarith [le_abs_self (η * (P₁.coeff l - ΔA))]
        refine ⟨hneg.ne, ?_⟩
        rw [show j.castSucc = j₂.castSucc from Fin.ext hjl, hj₂_f,
          decide_eq_false (not_lt.mpr hneg.le)]
      · by_cases hj0 : j.val = 0
        · have hbd : |η * (P₁.coeff 0 - ΔC)| < A := hη_bound hA
            (hη_Bnd.trans_le (le_trans (min_le_right _ _) (min_le_left _ _)))
          have hcoeff : R.coeff j.val = A + η * (P₁.coeff 0 - ΔC) := by
            rw [hR_j, hj0]
            simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega,
              show (0 : ℕ) ≠ l by omega]
          have hpos : 0 < R.coeff j.val := by
            rw [hcoeff]; linarith [neg_abs_le (η * (P₁.coeff 0 - ΔC))]
          refine ⟨hpos.ne', ?_⟩
          rw [show j.castSucc = 0 from Fin.ext hj0, h0, decide_eq_true hpos]
        · have hcoeff : R.coeff j.val = η * stdWitness σ j := by
            rw [hR_j]
            simp [j.2.ne, hjk, hjl, hj0, hP₁_eq]
          rw [hcoeff]
          refine ⟨mul_ne_zero hη_pos.ne' hP₁_ne, ?_⟩
          rw [← hP₁_dec, decide_eq_decide]; exact mul_pos_iff_of_pos_left hη_pos
  have hR_card : R.roots.card ≤ 2 + 1 := hnr_pert η hη_nr hR_deg
  have hR_neg1 : R.IsRoot (-1) := by
    rw [IsRoot.def]; dsimp [R]; rw [eval_add, eval_mul, eval_C, hW_neg1, hQ_neg1]; ring
  have hR_1 : R.IsRoot 1 := by
    rw [IsRoot.def]; dsimp [R]; rw [eval_add, eval_mul, eval_C, hW_1, hQ_1]; ring
  have hR_xc : R.eval x_c < 0 := by
    have hlt := hη_Bnd.trans_le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hbd : |η * Q.eval x_c| < (-W.eval x_c) / 2 := by
      rw [abs_mul, abs_of_pos hη_pos]
      have h1 : η * (2 * (|Q.eval x_c| + 1)) < -W.eval x_c :=
        (lt_div_iff₀ (by positivity)).mp hlt
      nlinarith [abs_nonneg (Q.eval x_c)]
    simp only [R, eval_add, eval_mul, eval_C]; linarith [le_abs_self (η * Q.eval x_c)]
  have hR_M : 0 < R.eval M := by
    have hlt := hη_Bnd.trans_le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hbd : |η * Q.eval M| < W.eval M / 2 := by
      rw [abs_mul, abs_of_pos hη_pos]
      have h1 : η * (2 * (|Q.eval M| + 1)) < W.eval M := (lt_div_iff₀ (by positivity)).mp hlt
      nlinarith [abs_nonneg (Q.eval M)]
    simp only [R, eval_add, eval_mul, eval_C]; linarith [neg_abs_le (η * Q.eval M)]
  obtain ⟨r₂, hr₂_mem, hr₂_ev⟩ :=
    exists_root_Ioo_of_mul_neg R hM_gt (mul_neg_of_neg_of_pos hR_xc hR_M)
  have hr₂_gt1 : 1 < r₂ := hx_c_gt1.trans hr₂_mem.1
  obtain ⟨a, ha_real, hiff⟩ := realizes_from_perturbed hR_deg hR_lc hR_sign hR_card
    {1, r₂} (Finset.card_pair hr₂_gt1.ne)
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨zero_lt_one, hR_1⟩
      · exact ⟨zero_lt_one.trans hr₂_gt1, hr₂_ev⟩)
    {-1} rfl
    (fun r hr ↦ by rw [Finset.mem_singleton] at hr; subst hr; exact ⟨by norm_num, hR_neg1⟩)
  exact ⟨a, ha_real, 1, 1, r₂, zero_lt_one, zero_lt_one, hr₂_gt1, (hiff (-1)).mpr hR_neg1,
    (hiff 1).mpr hR_1, (hiff r₂).mpr hr₂_ev, rfl⟩

private lemma theorem3_part2_case_a {d : ℕ} (hd : Odd d) (_hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = true) (j₁ : Fin d) (hj₁_even : Even j₁.val)
    (hj₁_f : σ.signs j₁.castSucc = false) (j₂ : Fin d) (hj₂_odd : Odd j₂.val)
    (hj₂_f : σ.signs j₂.castSucc = false) :
    ∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ β < α₁ := by
  let k := j₁.val
  let l := j₂.val
  obtain ⟨hk0, hl0, hkl, hkd, hld⟩ := theorem3_part2_indices h0 j₁ hj₁_even hj₁_f j₂ hj₂_odd
  have hk2 : 2 ≤ k := by rcases hj₁_even with ⟨m, hm⟩; omega
  have hdl2 : 2 ≤ d - l := by
    rcases hd with ⟨n, hn⟩; rcases hj₂_odd with ⟨m, hm⟩; omega
  let A : ℝ := ((d : ℝ) - l + 1) / k
  let W : ℝ[X] := familyU d k l A
  obtain ⟨hA, hW_deg, hW_lc, hW_neg1, hW_1, x_c, hx_c_gt1, hW_xc_neg, ⟨M, hM_gt, hW_M⟩, hnr⟩ :=
    theorem3_part2_base_W hd hj₁_even hj₂_odd hk0 hl0 hkd hld hkl
  have hW_ne : W ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hW_lc]; exact one_ne_zero)
  obtain ⟨δ_nr, hδ_nr_pos, hnr_pert⟩ := exists_small_perturbation_nonreal_ge W (X ^ l) hW_ne
  have x_c_pow_pos : 0 < x_c ^ l := pow_pos (zero_lt_one.trans hx_c_gt1) l
  have hxc_neg_pos : 0 < -W.eval x_c := neg_pos.mpr hW_xc_neg
  have hBnd_pos : 0 < min δ_nr ((-W.eval x_c) / (2 * x_c ^ l)) := by positivity
  let ε : ℝ := min (1 / 4) (min δ_nr ((-W.eval x_c) / (2 * x_c ^ l))) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt14 : ε < 1 / 4 :=
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans_lt
      (half_lt_self (by norm_num))
  have hε_nr : |ε| < δ_nr := by
    rw [abs_of_pos hε_pos]
    have h1 : ε < min δ_nr ((-W.eval x_c) / (2 * x_c ^ l)) :=
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_lt
        (half_lt_self hBnd_pos)
    exact h1.trans_le (min_le_left _ _)
  have hε_xc : ε * x_c ^ l < -W.eval x_c := by
    have h1 : ε < (-W.eval x_c) / (2 * x_c ^ l) :=
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_lt
        ((half_lt_self hBnd_pos).trans_le (min_le_right _ _))
    have h2 : ε * (2 * x_c ^ l) < -W.eval x_c := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  let Wε : ℝ[X] := W + C ε * X ^ l
  have hW_coeff := familyU_coeff d k l A
  have hWε_coeff : ∀ m : ℕ, Wε.coeff m =
      (if m = d then 1 else 0) - (if m = k then A else 0) -
        (if m = l then 1 - ε else 0) + (if m = 0 then A else 0) := by
    intro m
    rw [coeff_add, coeff_C_mul, coeff_X_pow, hW_coeff m]
    by_cases hml : m = l
    · simp [hml]; ring
    · simp [hml]
  obtain ⟨hWε_deg, hWε_lc, hWε_signs⟩ := fourTerm_deg_lc_signs one_pos hA (by linarith) hA
    hk0 hl0 hkd hld hkl h0 j₁ rfl hj₁_f j₂ rfl hj₂_f hWε_coeff
  have hWε_nr : d - 3 ≤ ((Wε.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card :=
    hnr.trans (hnr_pert ε hε_nr).2
  have hWε_neg1 : Wε.eval (-1) < 0 := by
    dsimp [Wε]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, hW_neg1, hj₂_odd.neg_one_pow]
    linarith
  have hWε_half_neg : 0 < Wε.eval (-(1 / 2)) := by
    have hW_half := familyU_eval_neg hd hj₁_even hj₂_odd hld A (1 / 2)
    have hpow_dl : (1 / 2 : ℝ) ^ (d - l) ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdl2).trans (by norm_num)
    have hpow_k : (1 / 2 : ℝ) ^ k ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2).trans (by norm_num)
    have hpow_l_pos : 0 < (1 / 2 : ℝ) ^ l := by positivity
    have hodd_l : (-(1 / 2 : ℝ)) ^ l = -((1 / 2 : ℝ) ^ l) := hj₂_odd.neg_pow _
    have h1 : 0 < (1 / 2 : ℝ) ^ l * (1 - ε - (1 / 2 : ℝ) ^ (d - l)) :=
      mul_pos hpow_l_pos (by linarith)
    have h2 : 0 < A * (1 - (1 / 2 : ℝ) ^ k) := mul_pos hA (by linarith)
    dsimp [Wε]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, hW_half, hodd_l]
    linarith
  have hWε_1 : 0 < Wε.eval 1 := by
    dsimp [Wε]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, hW_1, one_pow, mul_one]
    linarith
  have hWε_xc : Wε.eval x_c < 0 := by
    simp only [Wε, eval_add, eval_mul, eval_C, eval_pow, eval_X]; linarith
  have hWε_M : 0 < Wε.eval M := by
    simp only [Wε, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hM_pow : 0 < M ^ l := pow_pos (by linarith) l
    nlinarith
  obtain ⟨a, ha_real, β, α₁, α₂, hβ, hα₁, hα₂, hrβ, hr₁, hr₂, h1lt, _, _, _, _, hβ_lt1⟩ :=
    realizes_two_one_of_intervals Wε σ hWε_deg hWε_lc hWε_signs hWε_nr
      (by norm_num : (0 : ℝ) < 1) hx_c_gt1 le_rfl hM_gt
      (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (-1 : ℝ) < -(1 / 2))
      (mul_neg_of_pos_of_neg hWε_1 hWε_xc) (mul_neg_of_neg_of_pos hWε_xc hWε_M)
      (mul_neg_of_neg_of_pos hWε_neg1 hWε_half_neg)
  exact ⟨a, ha_real, β, α₁, α₂, hβ, hα₁, hα₂, hrβ, hr₁, hr₂, by linarith⟩

private lemma theorem3_part2_case_c {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = true) (j₁ : Fin d) (hj₁_even : Even j₁.val)
    (hj₁_f : σ.signs j₁.castSucc = false) (j₂ : Fin d) (hj₂_odd : Odd j₂.val)
    (hj₂_f : σ.signs j₂.castSucc = false) :
    ∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧
        α₁ < β ∧ β < α₂ := by
  let k := j₁.val
  let l := j₂.val
  obtain ⟨hk0, hl0, hkl, hkd, hld⟩ := theorem3_part2_indices h0 j₁ hj₁_even hj₁_f j₂ hj₂_odd
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let A₀ : ℝ := ((d : ℝ) - l) / k
  have hA₀ : 0 < A₀ := by
    have hld' : (l : ℝ) < d := by exact_mod_cast hld
    exact div_pos (by linarith) hk_pos
  let V : ℝ[X] := familyU d k l A₀
  obtain ⟨hV_deg, hV_lc⟩ := familyU_natDegree_and_lc (d := d) A₀ hkd hld (by omega)
  have hV_ne : V ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hV_lc]; exact one_ne_zero)
  have hV_neg1 : V.eval (-1) = 0 := by rw [familyU_eval_neg hd hj₁_even hj₂_odd hld A₀ 1]; simp
  have hV_1 : V.eval 1 = 0 := by simp [V, familyU]
  have hkA₀ : (k : ℝ) * A₀ = (d : ℝ) - l := by dsimp [A₀]; field_simp [hk_pos.ne']
  have hV_d1 : (derivative V).eval 1 = 0 := by
    rw [familyU_deriv]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, hkA₀]; ring
  have hV_dneg1 : (derivative V).eval (-1) = 2 * ((d : ℝ) - l) := by
    rw [familyU_eval_deriv_neg_one hd hj₁_even hj₂_odd hk0 A₀, hkA₀]; ring
  have hV_d2_1 : (derivative (derivative V)).eval 1 = ((d : ℝ) - l) * ((d : ℝ) + l - k) := by
    have hd2_eq : derivative (derivative V) =
        C ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * X ^ (d - 1 - 1) -
          C ((k : ℝ) * A₀ * ((k - 1 : ℕ) : ℝ)) * X ^ (k - 1 - 1) -
          C ((l : ℝ) * ((l - 1 : ℕ) : ℝ)) * X ^ (l - 1 - 1) := by
      rw [familyU_deriv, derivative_sub, derivative_sub, derivative_C_mul_X_pow,
        derivative_C_mul_X_pow, derivative_C_mul_X_pow]
    rw [hd2_eq]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, hkA₀]
    have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_pred (by omega)
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_pred (by omega)
    have h3 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by exact_mod_cast Nat.cast_pred (by omega)
    rw [h1, h2, h3]; ring
  have hV_d2_1_ne : (derivative (derivative V)).eval 1 ≠ 0 := by
    rw [hV_d2_1]
    have hdl : (l : ℝ) < d := by exact_mod_cast hld
    have hdk : (k : ℝ) < d := by exact_mod_cast hkd
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    exact (mul_pos (by linarith) (by linarith)).ne'
  obtain ⟨g, _, hg_mono, hg_fac, _, _, _⟩ := familyU_deriv_factor hkd hld hkl hk0 hl0 hA₀
  have hg_1 : g 1 = 0 := by
    have h := hg_fac 1 zero_lt_one; rw [one_pow, one_mul] at h; linarith [hV_d1]
  have hanti : StrictAntiOn (fun x ↦ V.eval x) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) V.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [Polynomial.deriv, hg_fac x hx.1]
    have hlt := hg_mono (mem_Ioi.mpr hx.1) (mem_Ioi.mpr zero_lt_one) hx.2
    exact mul_neg_of_pos_of_neg (pow_pos hx.1 _) (by linarith [hg_1])
  have hmono : StrictMonoOn (fun x ↦ V.eval x) (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) V.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [Polynomial.deriv, hg_fac x (zero_lt_one.trans hx)]
    have hgt := hg_mono (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (zero_lt_one.trans hx)) hx
    exact mul_pos (pow_pos (zero_lt_one.trans hx) _) (by linarith [hg_1])
  have hV_roots_le : V.roots.card ≤ 3 := by
    let T : Multiset ℝ := {-1, 1, 1}
    have hsub : V.roots ≤ T := by
      rw [Multiset.le_iff_count]; intro r; rw [count_roots]
      by_cases hr_neg1 : r = -1
      · subst hr_neg1
        have h1 : V.rootMultiplicity (-1) ≤ 1 := by
          refine rootMultiplicity_le_one_of_deriv_ne_zero ?_
          rw [hV_dneg1]
          have : (l : ℝ) < d := by exact_mod_cast hld
          linarith
        have hcT : Multiset.count (-1 : ℝ) T = 1 := by simp [T]; norm_num
        omega
      · by_cases hr_1 : r = 1
        · subst hr_1
          have h2 : V.rootMultiplicity 1 ≤ 2 :=
            rootMultiplicity_le_two_of_deriv2_ne_zero hV_d2_1_ne
          have hcT : Multiset.count (1 : ℝ) T = 2 := by simp [T]; norm_num
          omega
        · have hr_ne0 : V.eval r ≠ 0 := by
            intro hr_ev
            rcases le_or_gt r 0 with hr_le | hr_pos
            · exact hr_neg1 (familyU_nonpos_root_eq_neg_one hd hj₁_even hj₂_odd hk0 hl0 hld
                hA₀ hr_le hr_ev)
            · rcases le_total r 1 with hr1 | hr1
              · exact hr_1 (hanti.injOn ⟨hr_pos.le, hr1⟩ ⟨zero_le_one, le_rfl⟩
                  (hr_ev.trans hV_1.symm))
              · exact hr_1 (hmono.injOn hr1 le_rfl (hr_ev.trans hV_1.symm))
          rw [Polynomial.rootMultiplicity_eq_zero hr_ne0]; exact Nat.zero_le _
    calc V.roots.card ≤ T.card := Multiset.card_le_card hsub
      _ = 3 := by simp [T]
  have hnr : d - 3 ≤ ((V.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have hsum := nonreal_card_eq_sub_roots_card hV_ne hV_deg; omega
  obtain ⟨δ_nr, hδ_nr_pos, hnr_pert⟩ := exists_small_perturbation_nonreal_ge V (-1) hV_ne
  have hV_2 : 0 < V.eval 2 := by
    have h := hmono le_rfl (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 2)
    linarith [hV_1]
  have hV_q : 0 < V.eval (1 / 4) := by
    have h := hanti ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
      (by norm_num : (1 / 4 : ℝ) < 1)
    linarith [hV_1]
  let B : ℝ := min δ_nr (min A₀ (min (V.eval 2) (V.eval (1 / 4))))
  have hB_pos : 0 < B := lt_min hδ_nr_pos (lt_min hA₀ (lt_min hV_2 hV_q))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let δ : ℝ := min (1 / 4) (B / (4 * (d : ℝ)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt12 : δ < 1 / 2 := by linarith
  let y : ℝ := 1 - δ
  have hy_pos : 0 < y := by linarith
  have hy_lt1 : y < 1 := by linarith
  have hV_1δ_pos : 0 < V.eval (1 - δ) := by
    have hlt := hanti ⟨hy_pos.le, hy_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ hy_lt1
    linarith [hV_1]
  have hV_lt : V.eval (1 - δ) < V.eval (-(1 - δ)) := by
    have hneg := familyU_eval_neg hd hj₁_even hj₂_odd hld A₀ y
    have hev : V.eval y = y ^ d - A₀ * y ^ k - y ^ l + A₀ := by simp [V, familyU]
    have hyd : y ^ d = y ^ l * y ^ (d - l) := by rw [← pow_add]; congr 1; omega
    have hdiff : V.eval (-y) - V.eval y = 2 * y ^ l * (1 - y ^ (d - l)) := by
      rw [hneg, hev, hyd]; ring
    have hpow_lt : y ^ (d - l) < 1 := pow_lt_one₀ hy_pos.le hy_lt1 (by omega)
    have hpos : 0 < 2 * y ^ l * (1 - y ^ (d - l)) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hy_pos l)) (by linarith)
    dsimp [y] at hdiff ⊢; linarith
  have hV_m1δ_lt : V.eval (-(1 - δ)) < B := by
    have hneg := familyU_eval_neg hd hj₁_even hj₂_odd hld A₀ y
    have h1my : ∀ m : ℕ, 1 - y ^ m ≤ δ * (m : ℝ) := by
      intro m
      have hgeom := geom_sum_mul y m
      have hsum : ∑ i ∈ Finset.range m, y ^ i ≤ (m : ℝ) := by
        calc ∑ i ∈ Finset.range m, y ^ i
            ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hy_pos.le hy_lt1.le
          _ = (m : ℝ) := by simp
      have hmul : δ * ∑ i ∈ Finset.range m, y ^ i ≤ δ * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsum hδ_pos.le
      have h1my_eq : 1 - y ^ m = δ * ∑ i ∈ Finset.range m, y ^ i := by
        rw [← neg_sub (y ^ m) 1, ← hgeom]; dsimp [y]; ring
      linarith
    have hyl_le : y ^ l ≤ 1 := pow_le_one₀ hy_pos.le hy_lt1.le
    have hdl_le : 1 - y ^ (d - l) ≤ δ * ((d - l : ℕ) : ℝ) := h1my (d - l)
    have hdl_nonneg : 0 ≤ 1 - y ^ (d - l) := by
      linarith [pow_le_one₀ hy_pos.le hy_lt1.le (n := d - l)]
    have hterm1 : y ^ l * (1 - y ^ (d - l)) ≤ δ * (d : ℝ) := by
      have h1 : y ^ l * (1 - y ^ (d - l)) ≤ 1 * (δ * ((d - l : ℕ) : ℝ)) :=
        mul_le_mul hyl_le hdl_le hdl_nonneg zero_le_one
      have h2 : ((d - l : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d l
      nlinarith [hδ_pos]
    have hterm2 : A₀ * (1 - y ^ k) ≤ δ * ((d : ℝ) - l) := by
      have h1 := mul_le_mul_of_nonneg_left (h1my k) hA₀.le
      have h2 : A₀ * (δ * (k : ℝ)) = δ * ((k : ℝ) * A₀) := by ring
      rw [h2, hkA₀] at h1
      exact h1
    have hδd : δ * (d : ℝ) ≤ B / 4 := by
      have h1 : δ * (4 * (d : ℝ)) ≤ B :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      linarith
    have hl_nonneg : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hV_le : V.eval (-y) ≤ 2 * (δ * (d : ℝ)) := by rw [hneg]; nlinarith
    dsimp [y] at hV_le ⊢; linarith
  let t : ℝ := (V.eval (1 - δ) + V.eval (-(1 - δ))) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_gt_1δ : V.eval (1 - δ) < t := by dsimp [t]; linarith
  have ht_lt_m1δ : t < V.eval (-(1 - δ)) := by dsimp [t]; linarith
  have ht_lt_B : t < B := by dsimp [t]; linarith
  have ht_nr : |t| < δ_nr := by
    rw [abs_of_pos ht_pos]; exact ht_lt_B.trans_le (min_le_left _ _)
  have ht_A₀ : t < A₀ := ht_lt_B.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_V2 : t < V.eval 2 :=
    ht_lt_B.trans_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have ht_Vq : t < V.eval (1 / 4) :=
    ht_lt_B.trans_le
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  let Vt : ℝ[X] := V + C t * (-1)
  have hVt_eval : ∀ x : ℝ, Vt.eval x = V.eval x - t := by intro x; simp [Vt]; ring
  have hV_coeff := familyU_coeff d k l A₀
  have hVt_coeff : ∀ m : ℕ, Vt.coeff m =
      (if m = d then 1 else 0) - (if m = k then A₀ else 0) - (if m = l then 1 else 0) +
        (if m = 0 then A₀ - t else 0) := by
    intro m; rw [coeff_add, coeff_C_mul, hV_coeff m]
    by_cases hm0 : m = 0
    · simp [hm0]; ring
    · simp [hm0, coeff_one]
  obtain ⟨hVt_deg, hVt_lc, hVt_signs⟩ := fourTerm_deg_lc_signs one_pos hA₀ one_pos
    (sub_pos.mpr ht_A₀) hk0 hl0 hkd hld hkl h0 j₁ rfl hj₁_f j₂ rfl hj₂_f hVt_coeff
  have hVt_nr :
      d - 3 ≤ ((Vt.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card :=
    hnr.trans (hnr_pert t ht_nr).2
  have hVt_quarter : 0 < Vt.eval (1 / 4) := by rw [hVt_eval]; linarith
  obtain ⟨a, ha_real, β, α₁, α₂, hβ, hα₁, hα₂, hrβ, hr₁, hr₂, _, hα₁_lt, hα₂_gt, _,
      hβ_gt, _⟩ :=
    realizes_two_one_of_intervals Vt σ hVt_deg hVt_lc hVt_signs hVt_nr
      (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (1 / 4 : ℝ) < 1 - δ)
      (by linarith : 1 - δ ≤ 1) (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(1 - δ) < 0) (by linarith : (-1 : ℝ) < -(1 - δ))
      (mul_neg_of_pos_of_neg hVt_quarter (by rw [hVt_eval]; exact sub_neg.mpr ht_gt_1δ))
      (mul_neg_of_neg_of_pos (by rw [hVt_eval, hV_1]; linarith)
        (by rw [hVt_eval]; exact sub_pos.mpr ht_V2))
      (mul_neg_of_neg_of_pos (by rw [hVt_eval, hV_neg1]; linarith)
        (by rw [hVt_eval]; exact sub_pos.mpr ht_lt_m1δ))
  exact ⟨a, ha_real, β, α₁, α₂, hβ, hα₁, hα₂, hrβ, hr₁, hr₂, by linarith, by linarith⟩

/-- **Theorem 3(2)** (`\label{tm21}`): If $(\sigma, (2, 1))$ is compatible and $\sigma$ has both
an even-degree monomial and an odd-degree monomial with negative sign, then all five orderings
among $-\beta < 0$ and $0 < \alpha_1 < \alpha_2$ are realizable. -/
theorem theorem3_part2 {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 2 1)
    (j₁ : Fin d) (hj₁_even : Even j₁.val) (hj₁_f : σ.signs j₁.castSucc = false)
    (j₂ : Fin d) (hj₂_odd : Odd j₂.val) (hj₂_f : σ.signs j₂.castSucc = false) :
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ β < α₁) ∧
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ β = α₁) ∧
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧
        α₁ < β ∧ β < α₂) ∧
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ α₂ = β) ∧
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ α₂ < β) := by
  obtain ⟨hd, hd3, h0, _, _⟩ := compat_two_one hcompat
  have ha := theorem3_part2_case_a hd hd3 h0 j₁ hj₁_even hj₁_f j₂ hj₂_odd hj₂_f
  have hb := theorem3_part2_case_b hd hd3 h0 j₁ hj₁_even hj₁_f j₂ hj₂_odd hj₂_f
  have hc := theorem3_part2_case_c hd hd3 h0 j₁ hj₁_even hj₁_f j₂ hj₂_odd hj₂_f
  let σ' := recipSignPattern σ
  have hcompat' : IsCompatible σ' 2 1 := (isCompatible_recipSignPattern_iff σ 2 1).mpr hcompat
  obtain ⟨_, _, h0', _, _⟩ := compat_two_one hcompat'
  have hj₂_pos : 1 ≤ j₂.val := by rcases hj₂_odd with ⟨m, hm⟩; omega
  have hj₁_pos : 1 ≤ j₁.val := by
    by_contra hlt
    have hk0 : j₁.val = 0 := by omega
    rw [show j₁.castSucc = 0 from Fin.ext hk0, h0] at hj₁_f
    exact Bool.noConfusion hj₁_f
  have hj₁_lt : j₁.val < d := j₁.2
  have hj₂_lt : j₂.val < d := j₂.2
  let j₁' : Fin d := ⟨d - j₂.val, by omega⟩
  let j₂' : Fin d := ⟨d - j₁.val, by omega⟩
  have hj₁'_even : Even j₁'.val := by
    rcases hd with ⟨n, rfl⟩; rcases hj₂_odd with ⟨m, hm⟩; exact ⟨n - m, by dsimp [j₁']; omega⟩
  have hj₂'_odd : Odd j₂'.val := by
    rcases hd with ⟨n, rfl⟩; rcases hj₁_even with ⟨m, hm⟩; exact ⟨n - m, by dsimp [j₂']; omega⟩
  have hj₁'_f : σ'.signs j₁'.castSucc = false := by
    have hrev : j₁'.castSucc.rev = j₂.castSucc := Fin.ext (by simp [j₁']; omega)
    simp [σ', recipSignPattern_signs, h0, hrev, hj₂_f]
  have hj₂'_f : σ'.signs j₂'.castSucc = false := by
    have hrev : j₂'.castSucc.rev = j₁.castSucc := Fin.ext (by simp [j₂']; omega)
    simp [σ', recipSignPattern_signs, h0, hrev, hj₁_f]
  obtain ⟨a'b, ha'b, β'b, α₁'b, α₂'b, hβ'b, hα₁'b, hα'b, hrβ'b, hr₁'b, hr₂'b, hbeq⟩ :=
    theorem3_part2_case_b hd hd3 h0' j₁' hj₁'_even hj₁'_f j₂' hj₂'_odd hj₂'_f
  have hdb := theorem3_recip_flip (by omega) ha'b hβ'b hα₁'b hα'b hrβ'b hr₁'b hr₂'b
  obtain ⟨a'a, ha'a, β'a, α₁'a, α₂'a, hβ'a, hα₁'a, hα'a, hrβ'a, hr₁'a, hr₂'a, halt⟩ :=
    theorem3_part2_case_a hd hd3 h0' j₁' hj₁'_even hj₁'_f j₂' hj₂'_odd hj₂'_f
  have hea := theorem3_recip_flip (by omega) ha'a hβ'a hα₁'a hα'a hrβ'a hr₁'a hr₂'a
  exact ⟨ha, hb, hc,
    ⟨coeffsOf d (recipPoly d (polyOf a'b)), hdb.1, β'b⁻¹, α₂'b⁻¹, α₁'b⁻¹, hdb.2.2.2.2.1,
      hdb.2.2.2.2.2.1, hdb.2.2.2.2.2.2, hdb.2.1, hdb.2.2.1, hdb.2.2.2.1,
      congrArg Inv.inv hbeq.symm⟩,
    ⟨coeffsOf d (recipPoly d (polyOf a'a)), hea.1, β'a⁻¹, α₂'a⁻¹, α₁'a⁻¹, hea.2.2.2.2.1,
      hea.2.2.2.2.2.1, hea.2.2.2.2.2.2, hea.2.1, hea.2.2.1, hea.2.2.2.1,
      (inv_lt_inv₀ hα₁'a hβ'a).mpr halt⟩⟩

/-! ### Parts (3) and (4): Restricted sign patterns -/

/-- **Theorem 3(3)** (`\label{tm21}`): If $(\sigma, (2, 1))$ is compatible and all odd-degree
monomials have positive sign, then $\beta < \alpha_1 < \alpha_2$ is realizable and every
realization of $(\sigma, (2, 1))$ satisfies $\beta < \alpha_1 < \alpha_2$. -/
theorem theorem3_part3 {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 2 1)
    (hodd : ∀ j : Fin d, Odd j.val → σ.signs j.castSucc = true) :
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ β < α₁) ∧
    (∀ {a : Fin d → ℝ}, Realizes a σ 2 1 →
      ∀ {β α₁ α₂ : ℝ}, 0 < β → 0 < α₁ → α₁ < α₂ →
        (polyOf a).IsRoot (-β) → (polyOf a).IsRoot α₁ → (polyOf a).IsRoot α₂ → β < α₁) := by
  obtain ⟨hd, hd3, h0, hc2, _⟩ := compat_two_one hcompat
  obtain ⟨j₁, hj₁_f⟩ := exists_false_of_two_signChanges hc2
  have hj₁_even : Even j₁.val := by
    by_contra hnot
    have hj₁_t := hodd j₁ (Nat.not_even_iff_odd.mp hnot)
    rw [hj₁_t] at hj₁_f
    exact Bool.noConfusion hj₁_f
  refine ⟨theorem3_subcaseA hd hd3 h0 j₁ hj₁_even hj₁_f, ?_⟩
  intro a ha β α₁ _ hβ hα₁ _ hrβ hrα₁ _
  by_contra hle
  push Not at hle
  rcases realizes_iff.mp ha with ⟨_, hsign, _, hneg_cnt⟩
  let P := polyOf a
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP0 : 0 < P.eval 0 := by
    rw [eval_polyOf_zero_of_pos (by omega)]
    have h1 := hasSignPattern_iff.mp hsign ⟨0, by omega⟩
    have hdec : decide (0 < a ⟨0, by omega⟩) = true := by simpa [h0] using h1.2
    exact of_decide_eq_true hdec
  have hP_neg_α₁ : 0 ≤ P.eval (-α₁) := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hrβ.eq_zero.ge
    · by_contra hneg
      push Not at hneg
      obtain ⟨γ, hγ_mem, hγ_ev⟩ :=
        exists_root_Ioo_of_mul_neg P (neg_lt_zero.mpr hα₁) (mul_neg_of_neg_of_pos hneg hP0)
      have hpair : ({-β, γ} : Finset ℝ).val ≤ P.roots.filter (· < 0) := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ ({-β, γ} : Finset ℝ)
        · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [Multiset.count_filter_of_pos (p := (· < 0)) (neg_lt_zero.mpr hβ)]
            exact Multiset.one_le_count_iff_mem.mpr ((mem_roots hP_ne).mpr hrβ)
          · rw [Multiset.count_filter_of_pos (p := (· < 0)) hγ_mem.2]
            exact Multiset.one_le_count_iff_mem.mpr ((mem_roots hP_ne).mpr hγ_ev)
        · rw [Multiset.count_eq_zero_of_notMem hx]
          exact Nat.zero_le _
      have hcard := Multiset.card_le_card hpair
      rw [Finset.card_val, Finset.card_pair (by linarith [hγ_mem.1]),
        ← Multiset.countP_eq_card_filter, ← negRoots_def, hneg_cnt] at hcard
      omega
  have hdiff : 0 < P.eval α₁ - P.eval (-α₁) := by
    rw [eval_sub_eval_neg_of_odd hd a α₁]
    have hpow_pos : 0 < α₁ ^ d := pow_pos hα₁ d
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ Odd j.val), a j * α₁ ^ j.val := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj_odd : Odd j.val := (Finset.mem_filter.mp hj).2
      have haj : 0 < a j := by
        have hdec : decide (0 < a j) = true := by
          rw [(hasSignPattern_iff.mp hsign j).2, hodd j hj_odd]
        exact of_decide_eq_true hdec
      exact (mul_pos haj (pow_pos hα₁ j.val)).le
    linarith
  linarith [hrα₁.eq_zero]

/-- **Theorem 3(4)** (`\label{tm21}`): If $(\sigma, (2, 1))$ is compatible and all even-degree
monomials have positive sign, then $\alpha_1 < \alpha_2 < \beta$ is realizable and every
realization of $(\sigma, (2, 1))$ satisfies $\alpha_1 < \alpha_2 < \beta$. -/
theorem theorem3_part4 {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 2 1)
    (heven : ∀ j : Fin d, Even j.val → σ.signs j.castSucc = true) :
    (∃ a : Fin d → ℝ, Realizes a σ 2 1 ∧
      ∃ β α₁ α₂ : ℝ, 0 < β ∧ 0 < α₁ ∧ α₁ < α₂ ∧
        (polyOf a).IsRoot (-β) ∧ (polyOf a).IsRoot α₁ ∧ (polyOf a).IsRoot α₂ ∧ α₂ < β) ∧
    (∀ {a : Fin d → ℝ}, Realizes a σ 2 1 →
      ∀ {β α₁ α₂ : ℝ}, 0 < β → 0 < α₁ → α₁ < α₂ →
        (polyOf a).IsRoot (-β) → (polyOf a).IsRoot α₁ → (polyOf a).IsRoot α₂ → α₂ < β) := by
  obtain ⟨hd, hd3, h0, _, _⟩ := compat_two_one hcompat
  let σ' := recipSignPattern σ
  have hcompat' : IsCompatible σ' 2 1 := (isCompatible_recipSignPattern_iff σ 2 1).mpr hcompat
  have hodd' : ∀ j : Fin d, Odd j.val → σ'.signs j.castSucc = true := by
    intro j hj
    have hj_pos : 1 ≤ j.val := by rcases hj with ⟨m, hm⟩; omega
    have hj_lt : j.val < d := j.2
    have hj_even : Even (d - j.val) := by
      rcases hd with ⟨n, rfl⟩; rcases hj with ⟨m, hm⟩; exact ⟨n - m, by omega⟩
    let i : Fin d := ⟨d - j.val, by omega⟩
    have hrev : j.castSucc.rev = i.castSucc := Fin.ext (by simp [i])
    simp [σ', recipSignPattern_signs, h0, hrev, heven i hj_even]
  obtain ⟨hex', himp'⟩ := theorem3_part3 hcompat' hodd'
  constructor
  · obtain ⟨a', ha', β', α₁', α₂', hβ', hα₁', hα', hrβ', hr₁', hr₂', hlt'⟩ := hex'
    have hflip := theorem3_recip_flip (by omega) ha' hβ' hα₁' hα' hrβ' hr₁' hr₂'
    exact ⟨coeffsOf d (recipPoly d (polyOf a')), hflip.1, β'⁻¹, α₂'⁻¹, α₁'⁻¹,
      hflip.2.2.2.2.1, hflip.2.2.2.2.2.1, hflip.2.2.2.2.2.2, hflip.2.1, hflip.2.2.1,
      hflip.2.2.2.1, (inv_lt_inv₀ hα₁' hβ').mpr hlt'⟩
  · intro a ha β α₁ α₂ hβ hα₁ hα₂ hrβ hr₁ hr₂
    let a' := coeffsOf d (recipPoly d (polyOf a))
    have ha' : Realizes a' σ' 2 1 := realizes_recipPoly ha
    have hinv : ∀ {x : ℝ}, x ≠ 0 → (polyOf a).IsRoot x → (polyOf a').IsRoot x⁻¹ := by
      intro x hx hr
      rw [isRoot_recipPoly_iff ha (by omega) (inv_ne_zero hx), inv_inv]
      exact hr
    have hlt' := himp' ha' (inv_pos.mpr hβ) (inv_pos.mpr (hα₁.trans hα₂))
      ((inv_lt_inv₀ (hα₁.trans hα₂) hα₁).mpr hα₂)
      (by simpa [inv_neg] using hinv (neg_ne_zero.mpr hβ.ne') hrβ)
      (hinv (hα₁.trans hα₂).ne' hr₂) (hinv hα₁.ne' hr₁)
    exact (inv_lt_inv₀ hβ (hα₁.trans hα₂)).mp hlt'

end

end Papers.arxiv_2109_07182
