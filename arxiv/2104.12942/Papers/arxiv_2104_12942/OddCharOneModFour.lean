module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12942.Defs
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_12942.OddCharHalfPow
import Papers.arxiv_2104_12942.OddCharHelpers

/-!
# Classification of $(-1)$-$\mathrm{PcN}$ Power Functions when $p^m \equiv 1 \pmod{4}$

This module formalizes Section 4 of Wang and Zheng (`arXiv:2104.12942v1`):

- `oddChar_one_mod_four_isPcN`: when $p^m \equiv 1 \pmod{4}$, $v_2(k) = v_2(m)$, and
  $d \cdot \frac{p^k + 1}{2} \equiv \frac{p^m + 1}{2} \pmod{p^m - 1}$, $F(x) = x^d$ is
  $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{p^m}$.
- `oddChar_one_mod_four_examples`: explicit instances $(p, m, d) \in \{(5, 5, 3645),
  (13, 3, 157), (17, 3, 273)\}$ with $k = 1$.

## Main declarations

- `oddChar_one_mod_four_isPcN`, `oddChar_one_mod_four_examples`

## Source correspondence

- `main.tex` (Section 4, Theorem 18 & repaired Example 19).

## Formalization Notes

- In `main.tex` (Section 4, Example 19 after Theorem 18,
  `arXiv:2104.12942v1`), the exponent $d = 111$ for $p = 17, m = 3, k = 1$ does not satisfy
  the congruence and is not $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{17^3}$. The repaired
  exponent $d = 273$ is verified in `oddChar_one_mod_four_examples`, and the counterexample is
  formalized in `Papers/arxiv_2104_12942/Errata.lean`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2104_12942

/-!
### 2. Case $p^m \equiv 1 \pmod{4}$
-/

section OneModFour

private lemma gcd_pow_sub_one_pow_add_one_of_eq_val {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hv : padicValNat 2 k = padicValNat 2 m)
    (hm1 : p ^ m ≡ 1 [MOD 4]) :
    Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  set g := Nat.gcd k m
  set vg := padicValNat 2 g
  have hk_quot_odd : Odd (k / g) := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨q, hq⟩
    have h2_g : 2 ^ vg ∣ g := by
      dsimp only [vg]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 g
    have h2_k : 2 ^ (vg + 1) ∣ k := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m), hq, pow_succ]
      rcases h2_g with ⟨s, hs⟩
      exact ⟨s * q, by change g * (q + q) = 2 ^ vg * 2 * (s * q); rw [hs]; ring⟩
    have hv_k : vg + 1 ≤ padicValNat 2 k := by
      rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', ← Nat.padicValNat_def] at h2_k
      exact h2_k
    have h2_m : 2 ^ (vg + 1) ∣ m := by
      rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hm.ne', ← Nat.padicValNat_def, ← hv]
      exact hv_k
    have h2_g' : 2 ^ (vg + 1) ∣ g := Nat.dvd_gcd h2_k h2_m
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.gcd_ne_zero_left hk.ne'),
      ← Nat.padicValNat_def] at h2_g'
    change vg + 1 ≤ vg at h2_g'
    omega
  have hm_quot_odd : Odd (m / g) := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨q, hq⟩
    have h2_g : 2 ^ vg ∣ g := by
      dsimp only [vg]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 g
    have h2_m : 2 ^ (vg + 1) ∣ m := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right k m), hq, pow_succ]
      rcases h2_g with ⟨s, hs⟩
      exact ⟨s * q, by change g * (q + q) = 2 ^ vg * 2 * (s * q); rw [hs]; ring⟩
    have hv_m : vg + 1 ≤ padicValNat 2 m := by
      rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hm.ne', ← Nat.padicValNat_def] at h2_m
      exact h2_m
    have h2_k : 2 ^ (vg + 1) ∣ k := by
      rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', ← Nat.padicValNat_def, hv]
      exact hv_m
    have h2_g' : 2 ^ (vg + 1) ∣ g := Nat.dvd_gcd h2_k h2_m
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.gcd_ne_zero_left hk.ne'),
      ← Nat.padicValNat_def] at h2_g'
    change vg + 1 ≤ vg at h2_g'
    omega
  have hnot4_m : ¬ 4 ∣ p ^ m + 1 := by
    have hm' : p ^ m % 4 = 1 := hm1; omega
  have hdvd_2g : Nat.gcd (p ^ k - 1) (p ^ m + 1) ∣ p ^ (2 * g) - 1 := by
    have hmul : Nat.gcd (p ^ k - 1) (p ^ m + 1) ∣
        Nat.gcd (p ^ (2 * k) - 1) (p ^ (2 * m) - 1) := by
      refine Nat.dvd_gcd ?_ ?_
      · refine dvd_trans (Nat.gcd_dvd_left _ _) ⟨p ^ k + 1, ?_⟩
        have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
        have hsq : (p ^ k) ^ 2 = (p ^ k - 1) * (p ^ k + 1) + 1 := by zify [hx]; ring
        rw [mul_comm 2 k, pow_mul, hsq, Nat.add_sub_cancel]
      · refine dvd_trans (Nat.gcd_dvd_right _ _) ⟨p ^ m - 1, ?_⟩
        have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
        have hsq : (p ^ m) ^ 2 = (p ^ m + 1) * (p ^ m - 1) + 1 := by zify [hx]; ring
        rw [mul_comm 2 m, pow_mul, hsq, Nat.add_sub_cancel]
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hmul
  set d := Nat.gcd (p ^ k - 1) (p ^ m + 1)
  have h2dvd_d : 2 ∣ d := by
    refine Nat.dvd_gcd ?_ ?_
    · rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, _⟩; exact ⟨t, by omega⟩
    · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
  obtain ⟨s, hs⟩ := h2dvd_d
  have hs_odd : Odd s := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨r, rfl⟩
    apply hnot4_m
    exact dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_right (p ^ k - 1) (p ^ m + 1))
  have hs_eq1 : s = 1 := by
    by_contra hs1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hs1
    have hr_ne2 : r ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hs_odd)
      (even_iff_two_dvd.mpr (h2 ▸ hr_dvd))
    have hr_d : r ∣ d := dvd_trans hr_dvd ⟨2, by omega⟩
    have hr_2g : r ∣ (p ^ g - 1) * (p ^ g + 1) := by
      have hx : 1 ≤ p ^ g := Nat.one_le_pow g p hp1
      have hfac : p ^ (2 * g) - 1 = (p ^ g - 1) * (p ^ g + 1) := by
        zify [hx, Nat.one_le_pow (2 * g) p hp1]; rw [mul_comm 2 g, pow_mul]; ring
      rw [← hfac]; exact dvd_trans hr_d hdvd_2g
    rcases hr_prime.dvd_mul.mp hr_2g with hr_sub | hr_add
    · have hr_m_sub : r ∣ p ^ m - 1 :=
        dvd_trans hr_sub (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_right k m))
      have hr_m_add : r ∣ p ^ m + 1 := dvd_trans hr_d (Nat.gcd_dvd_right _ _)
      have hr_2 : r ∣ (p ^ m + 1) - (p ^ m - 1) := Nat.dvd_sub hr_m_add hr_m_sub
      have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
      rw [show (p ^ m + 1) - (p ^ m - 1) = 2 by omega] at hr_2
      exact hr_ne2 (((Nat.dvd_prime Nat.prime_two).mp hr_2).resolve_left hr_prime.ne_one)
    · have ha_dvd : ∀ q : ℕ, p ^ g + 1 ∣ p ^ (g * (2 * q + 1)) + 1 := by
        intro q; induction q with
        | zero => simp
        | succ n ih =>
          have hx1 : 1 ≤ p ^ g := Nat.one_le_pow g p hp1
          have hx2 : 1 ≤ p ^ (g * (2 * n + 1)) := Nat.one_le_pow _ p hp1
          have hid : (p ^ (g * (2 * (n + 1) + 1)) + 1) + (p ^ g + 1) * (p ^ g - 1) =
              (p ^ g) ^ 2 * (p ^ (g * (2 * n + 1)) + 1) := by
            zify [hx1, hx2, Nat.one_le_pow (g * (2 * (n + 1) + 1)) p hp1]
            rw [show g * (2 * (n + 1) + 1) = g * (2 * n + 1) + g + g by ring, pow_add, pow_add]
            ring
          have hdvd_lhs :
              p ^ g + 1 ∣ (p ^ (g * (2 * (n + 1) + 1)) + 1) + (p ^ g + 1) * (p ^ g - 1) := by
            rw [hid]; exact dvd_mul_of_dvd_right ih _
          exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hdvd_lhs
      obtain ⟨q, hq⟩ := hk_quot_odd
      have hr_k_add : r ∣ p ^ k + 1 := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m), hq]
        exact dvd_trans hr_add (ha_dvd q)
      have hr_k_sub : r ∣ p ^ k - 1 := dvd_trans hr_d (Nat.gcd_dvd_left _ _)
      have hr_2 : r ∣ (p ^ k + 1) - (p ^ k - 1) := Nat.dvd_sub hr_k_add hr_k_sub
      have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
      rw [show (p ^ k + 1) - (p ^ k - 1) = 2 by omega] at hr_2
      exact hr_ne2 (((Nat.dvd_prime Nat.prime_two).mp hr_2).resolve_left hr_prime.ne_one)
  omega

private lemma oddChar_one_mod_four_param {p k m d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m)
    (hd_odd : Odd d) (hodd_half_k : Odd ((p ^ k + 1) / 2))
    (hk_mul : 2 * ((p ^ k + 1) / 2) = p ^ k + 1) (hk1 : p ^ k ≡ 1 [MOD 4])
    (hm_sub_mul : 2 * ((p ^ m - 1) / 2) = p ^ m - 1) (hev_half_m : Even ((p ^ m - 1) / 2))
    (hm1 : p ^ m ≡ 1 [MOD 4])
    (hcong : d * ((p ^ k + 1) / 2) ≡ (p ^ m + 1) / 2 [MOD p ^ m - 1])
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (h4K : (4 : K) ≠ 0) (hrcK : ringChar K = p)
    {ω : K} (hω : ¬ IsSquare ω)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X]))]
    (h2E : (2 : QuadExt ω) ≠ 0) (hrcE : ringChar (QuadExt ω) = p)
    (b₀ : K) (hb₀ : b₀ ≠ 0) (y : K) (hy0 : y ≠ 0) (hym1 : y ≠ -1)
    (hy : y ^ d + (y + 1) ^ d = b₀) :
    let E := QuadExt ω
    let u2E : Eˣ := Units.mk0 (2 : E) h2E
    let hK_u : Kˣ := -(Units.mk0 (4 : K) h4K)⁻¹
    let hE : Eˣ := Units.map (algebraMap K E).toMonoidHom hK_u
    let eta : Kˣ → Kˣ := fun z ↦ z ^ ((p ^ m - 1) / 2)
    ∃ γ : Eˣ,
      (algebraMap K E (y ^ d) = -algebraMap K E b₀ * ((γ : E) + (hE : E)) ^ 2 / (γ : E)) ∧
      (algebraMap K E ((y + 1) ^ d) = algebraMap K E b₀ * ((γ : E) - (hE : E)) ^ 2 / (γ : E)) ∧
      γ ≠ hE ∧ γ ≠ -hE ∧
      ((γ ^ (p ^ m - 1) = 1 ∧
        ((γ ^ ((p ^ k + 1) / 2) : Eˣ) : E) ^ 2 -
          ((u2E⁻¹ : Eˣ) : E) * ((Units.map (algebraMap K E).toMonoidHom
            ((Units.mk0 b₀ hb₀)⁻¹ ^ ((p ^ k + 1) / 2) * eta (Units.mk0 y hy0)) : Eˣ) : E) *
            ((γ ^ ((p ^ k + 1) / 2) : Eˣ) : E) + (hE : E) ^ 2 = 0) ∨
       ((γ * hE⁻¹) ^ (p ^ m + 1) = 1 ∧
        (((γ * hE⁻¹) ^ ((p ^ k - 1) / 2) : Eˣ) : E) ^ 2 -
          ((u2E⁻¹ : Eˣ) : E) * ((Units.map (algebraMap K E).toMonoidHom
            ((Units.mk0 b₀ hb₀)⁻¹ ^ ((p ^ k + 1) / 2) * hK_u ^ ((p ^ k - 3) / 2) *
              eta (Units.mk0 y hy0)) : Eˣ) : E) *
            (((γ * hE⁻¹) ^ ((p ^ k - 1) / 2) : Eˣ) : E) + 1 = 0)) := by
  intro E u2E hK_u hE eta
  have : CharP K p := by
    have hcp : CharP K (ringChar K) := inferInstance; rwa [hrcK] at hcp
  have : CharP E p := by
    have hcp : CharP E (ringChar E) := inferInstance; rwa [hrcE] at hcp
  have : ExpChar E p := ExpChar.prime hp
  have hu2E_inv : ((u2E⁻¹ : Eˣ) : E) * 2 = 1 := by
    dsimp only [u2E]; rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ h2E]
  have hK_4 : 4 * (hK_u : K) + 1 = 0 := by
    dsimp only [hK_u]; rw [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [h4K]; ring
  have hK_pow_p : (hK_u : K) ^ p = (hK_u : K) := by
    have : Fact p.Prime := ⟨hp⟩
    have h4_p : (4 : ZMod p) ^ p = 4 := ZMod.pow_card 4
    have h4_K : (4 : K) ^ p = 4 := by
      have hc := congrArg (ZMod.castHom (dvd_refl p) K) h4_p
      simpa only [map_pow, map_ofNat] using hc
    have h_eq : ((hK_u : K) ^ p) * 4 = (hK_u : K) * 4 := by
      calc ((hK_u : K) ^ p) * 4 = ((hK_u : K) ^ p) * (4 : K) ^ p := by rw [h4_K]
        _ = ((hK_u : K) * 4) ^ p := (mul_pow _ _ _).symm
        _ = (-1 : K) ^ p := by congr 1; linear_combination hK_4
        _ = -1 := (hp.odd_of_ne_two hp2).neg_one_pow
        _ = (hK_u : K) * 4 := by linear_combination -hK_4
    exact mul_right_cancel₀ h4K h_eq
  have hK_pow_pk : hK_u ^ (p ^ k) = hK_u := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val]
    have hpow_n : ∀ n : ℕ, (hK_u : K) ^ (p ^ n) = (hK_u : K) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, hK_pow_p]
    exact hpow_n k
  have hE_val : (hE : E) = algebraMap K E (hK_u : K) := rfl
  have hE_4 : 4 * (hE : E) + 1 = 0 := by
    have hc := congrArg (algebraMap K E) hK_4
    rw [hE_val]; simpa only [map_add, map_mul, map_ofNat, map_one, map_zero] using hc
  have hE_pk : hE ^ (p ^ k) = hE := by rw [← map_pow, hK_pow_pk]
  have heta_sq : ∀ z : Kˣ, eta z ^ 2 = 1 := fun z ↦ by
    dsimp only [eta]; rw [← pow_mul, mul_comm, hm_sub_mul, ← hK]
    exact units_pow_natCard_sub_one_eq_one z
  have heta_pm : ∀ z : Kˣ, eta z = 1 ∨ eta z = -1 := fun z ↦ by
    have h1 : (eta z : K) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (heta_sq z)
    rcases sq_eq_one_iff.mp h1 with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  have heta_odd : ∀ z : Kˣ, eta z ^ d = eta z := fun z ↦ by
    rcases heta_pm z with h | h
    · rw [h, one_pow]
    · rw [h, hd_odd.neg_one_pow]
  have hy1_0 : y + 1 ≠ 0 := fun h0 ↦ hym1 (by linear_combination h0)
  let μ : K := 2 * (hK_u : K) + y ^ d / b₀
  obtain ⟨Δ, hΔ⟩ := quadExt_isSquare_algebraMap hω (μ ^ 2 - 4 * (hK_u : K) ^ 2)
  let γval : E := (-algebraMap K E μ + Δ) / 2
  have hγ_quad : γval ^ 2 + algebraMap K E μ * γval + (hE : E) ^ 2 = 0 := by
    have hΔ2 : Δ ^ 2 = algebraMap K E μ ^ 2 - 4 * (hE : E) ^ 2 := by
      have hΔ' : algebraMap K E (μ ^ 2 - 4 * (hK_u : K) ^ 2) = Δ * Δ := hΔ
      rw [sq, ← hΔ', hE_val]
      simp [map_sub, map_pow, map_mul, map_ofNat]
    dsimp only [γval]; field_simp [h2E]; linear_combination hΔ2
  have hγ0 : γval ≠ 0 := fun h0 ↦ by
    rw [h0] at hγ_quad; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_add, pow_eq_zero_iff] at hγ_quad
    exact hE.ne_zero hγ_quad
  let γ : Eˣ := Units.mk0 γval hγ0
  have hγ_val : (γ : E) = γval := rfl
  have h_plus : ((γ : E) + (hE : E)) ^ 2 / (γ : E) = -algebraMap K E (y ^ d / b₀) := by
    apply mul_right_cancel₀ γ.ne_zero
    rw [div_mul_cancel₀ _ γ.ne_zero]
    have hμ_E : algebraMap K E μ = 2 * (hE : E) + algebraMap K E (y ^ d / b₀) := by
      rw [hE_val]; simp only [μ, map_add, map_mul, map_ofNat]
    rw [hγ_val]; linear_combination hγ_quad - γval * hμ_E
  have h_minus : ((γ : E) - (hE : E)) ^ 2 / (γ : E) = algebraMap K E ((y + 1) ^ d / b₀) := by
    have hdiff_sq :
        ((γ : E) - (hE : E)) ^ 2 / (γ : E) - ((γ : E) + (hE : E)) ^ 2 / (γ : E) = 1 := by
      rw [← sub_div]; apply div_eq_one_iff_eq γ.ne_zero |>.mpr
      linear_combination -(γ : E) * hE_4
    have hsum_b : -algebraMap K E (y ^ d / b₀) + 1 = algebraMap K E ((y + 1) ^ d / b₀) := by
      rw [← (algebraMap K E).map_one, ← map_neg, ← map_add]; congr 1
      field_simp [hb₀]; linear_combination -hy
    linear_combination hdiff_sq + h_plus + hsum_b
  have hxd_eq :
      algebraMap K E (y ^ d) = -algebraMap K E b₀ * ((γ : E) + (hE : E)) ^ 2 / (γ : E) := by
    rw [mul_div_assoc, h_plus, neg_mul_neg, ← map_mul, mul_div_cancel₀ _ hb₀]
  have hx1d_eq : algebraMap K E ((y + 1) ^ d) =
      algebraMap K E b₀ * ((γ : E) - (hE : E)) ^ 2 / (γ : E) := by
    rw [mul_div_assoc, h_minus, ← map_mul, mul_div_cancel₀ _ hb₀]
  have hγ_ne_h : γ ≠ hE := fun h ↦ by
    rw [h, sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at hx1d_eq
    exact pow_ne_zero d hy1_0 ((algebraMap K E).injective (hx1d_eq.trans (map_zero _).symm))
  have hγ_ne_nh : γ ≠ -hE := fun h ↦ by
    rw [h, Units.val_neg, neg_add_cancel, zero_pow two_ne_zero, mul_zero, zero_div] at hxd_eq
    exact pow_ne_zero d hy0 ((algebraMap K E).injective (hxd_eq.trans (map_zero _).symm))
  -- Frobenius `γ^(p^m)` solves the same quadratic over `K`, hence `γ^(p^m) ∈ {γ, hE^2 * γ⁻¹}`:
  have hγ_frob : γ ^ (p ^ m) = γ ∨ γ ^ (p ^ m) = hE ^ 2 * γ⁻¹ := by
    rw [← hγ_val] at hγ_quad
    have hfrob_quad : ((γ : E) ^ (p ^ m)) ^ 2 + algebraMap K E μ * (γ : E) ^ (p ^ m) +
        (hE : E) ^ 2 = 0 := by
      have hh_pm : (hE : E) ^ (p ^ m) = (hE : E) := by
        rw [hE_val, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
      have hμ_pm : (algebraMap K E μ) ^ (p ^ m) = algebraMap K E μ := by
        rw [← map_pow, ← hK, pow_natCard_eq_self_in_field]
      have h1 := congrArg (· ^ (p ^ m)) hγ_quad
      rw [zero_pow (pow_ne_zero m hp.ne_zero), add_pow_expChar_pow, add_pow_expChar_pow,
        mul_pow, ← pow_mul ((γ : E)), mul_comm 2 (p ^ m), pow_mul ((γ : E)),
        ← pow_mul ((hE : E)), mul_comm 2 (p ^ m), pow_mul ((hE : E)), hh_pm, hμ_pm] at h1
      exact h1
    have hfac : ((γ : E) ^ (p ^ m) - (γ : E)) *
        ((γ : E) ^ (p ^ m) - (hE : E) ^ 2 * ((γ⁻¹ : Eˣ) : E)) = 0 := by
      have hinv : (γ : E) * ((γ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv γ
      have hmul : (γ : E) * (((γ : E) ^ (p ^ m) - (γ : E)) *
          ((γ : E) ^ (p ^ m) - (hE : E) ^ 2 * ((γ⁻¹ : Eˣ) : E))) = 0 := by
        linear_combination (γ : E) * hfrob_quad - (γ : E) ^ (p ^ m) * hγ_quad -
          (hE : E) ^ 2 * ((γ : E) ^ (p ^ m) - (γ : E)) * hinv
      exact (mul_eq_zero.mp hmul).resolve_left γ.ne_zero
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sub_eq_zero.mp h1)
    · right; exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sub_eq_zero.mp h2)
  -- Raise `y^d` and `(y+1)^d` to `(p^k + 1) / 2`:
  let uy : Kˣ := Units.mk0 y hy0
  let vy : Kˣ := Units.mk0 (y + 1) hy1_0
  have hy_half : algebraMap K E ((y : K) * (eta uy : K)) =
      -(algebraMap K E b₀ / (γ : E)) ^ ((p ^ k + 1) / 2) *
        ((γ : E) + (hE : E)) ^ (p ^ k + 1) := by
    have h1 : (uy ^ d) ^ ((p ^ k + 1) / 2) = uy * eta uy := by
      have hord : orderOf uy ∣ p ^ m - 1 := by
        rw [← hK, orderOf_dvd_iff_pow_eq_one]; exact units_pow_natCard_sub_one_eq_one uy
      have hde : d * ((p ^ k + 1) / 2) ≡ 1 + (p ^ m - 1) / 2 [MOD p ^ m - 1] := by
        have : (p ^ m + 1) / 2 = 1 + (p ^ m - 1) / 2 := by
          have hm' : p ^ m % 4 = 1 := hm1; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
        rwa [← this]
      calc (uy ^ d) ^ ((p ^ k + 1) / 2) = uy ^ (d * ((p ^ k + 1) / 2)) := (pow_mul uy d _).symm
        _ = uy ^ (1 + (p ^ m - 1) / 2) := by rw [pow_eq_pow_iff_modEq]; exact hde.of_dvd hord
        _ = uy * eta uy := by rw [pow_add, pow_one]
    rw [← pow_mul] at h1
    have h2 := congrArg (fun z : E ↦ z ^ ((p ^ k + 1) / 2)) hxd_eq
    rw [← map_pow, ← pow_mul, show (y ^ (d * ((p ^ k + 1) / 2))) = (y : K) * (eta uy : K) by
      simpa [uy, Units.val_pow_eq_pow_val] using congrArg Units.val h1] at h2
    rw [h2, div_pow, neg_mul, neg_pow, hodd_half_k.neg_one_pow, neg_one_mul, mul_pow,
      div_pow, ← pow_mul, hk_mul]
    ring
  have hy1_half : algebraMap K E (((y + 1 : K)) * (eta vy : K)) =
      (algebraMap K E b₀ / (γ : E)) ^ ((p ^ k + 1) / 2) *
        ((γ : E) - (hE : E)) ^ (p ^ k + 1) := by
    have h1 : (vy ^ d) ^ ((p ^ k + 1) / 2) = vy * eta vy := by
      have hord : orderOf vy ∣ p ^ m - 1 := by
        rw [← hK, orderOf_dvd_iff_pow_eq_one]; exact units_pow_natCard_sub_one_eq_one vy
      have hde : d * ((p ^ k + 1) / 2) ≡ 1 + (p ^ m - 1) / 2 [MOD p ^ m - 1] := by
        have : (p ^ m + 1) / 2 = 1 + (p ^ m - 1) / 2 := by
          have hm' : p ^ m % 4 = 1 := hm1; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
        rwa [← this]
      calc (vy ^ d) ^ ((p ^ k + 1) / 2) = vy ^ (d * ((p ^ k + 1) / 2)) := (pow_mul vy d _).symm
        _ = vy ^ (1 + (p ^ m - 1) / 2) := by rw [pow_eq_pow_iff_modEq]; exact hde.of_dvd hord
        _ = vy * eta vy := by rw [pow_add, pow_one]
    rw [← pow_mul] at h1
    have h2 := congrArg (fun z : E ↦ z ^ ((p ^ k + 1) / 2)) hx1d_eq
    rw [← map_pow, ← pow_mul, show ((y + 1) ^ (d * ((p ^ k + 1) / 2))) =
      (y + 1 : K) * (eta vy : K) by
      simpa [vy, Units.val_pow_eq_pow_val] using congrArg Units.val h1] at h2
    rw [h2, div_pow, mul_pow, div_pow, ← pow_mul, hk_mul]
    ring
  have hfrob := frobenius_pow_add_sub_helpers (p := p) (k := k) (E := E) hp
  refine ⟨γ, hxd_eq, hx1d_eq, hγ_ne_h, hγ_ne_nh, ?_⟩
  rcases hγ_frob with hbr1 | hbr2
  · left
    have hγ_pm : γ ^ (p ^ m - 1) = 1 := by
      apply mul_left_cancel (a := γ)
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp.pos), mul_one]; exact hbr1
    refine ⟨hγ_pm, ?_⟩
    -- Since `γ^(p^m) = γ`, `γ ∈ Kˣ`, so `η(y) = η(y+1)`:
    have heta_eq : eta vy = eta uy := by
      have hfix_sub : ((γ : E) - (hE : E)) ^ (p ^ m) = (γ : E) - (hE : E) := by
        rw [sub_pow_expChar_pow]
        have h1 : (γ : E) ^ (p ^ m) = (γ : E) := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hbr1
        have h2 : (hE : E) ^ (p ^ m) = (hE : E) := by
          rw [hE_val, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
        rw [h1, h2]
      have hfix_add : ((γ : E) + (hE : E)) ^ (p ^ m) = (γ : E) + (hE : E) := by
        rw [add_pow_expChar_pow]
        have h1 : (γ : E) ^ (p ^ m) = (γ : E) := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hbr1
        have h2 : (hE : E) ^ (p ^ m) = (hE : E) := by
          rw [hE_val, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
        rw [h1, h2]
      have hpow_d : ((eta vy * (eta uy)⁻¹) ^ d : Kˣ) = 1 := by
        apply Units.ext; apply (algebraMap K E).injective
        rw [Units.val_one, map_one, Units.val_pow_eq_pow_val, map_pow, Units.val_mul,
          Units.val_inv_eq_inv_val, map_mul, map_inv₀]
        have h_eta_ratio : algebraMap K E (eta vy : K) * (algebraMap K E (eta uy : K))⁻¹ =
            (-(((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ 2) ^ ((p ^ m - 1) / 2) := by
          have h_base : algebraMap K E (((vy ^ d : Kˣ) : K) * ((uy ^ d : Kˣ) : K)⁻¹) =
              -(((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ 2 := by
            simp only [vy, uy, Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, map_inv₀]
            rw [hx1d_eq, hxd_eq]
            have hγh : (γ : E) + (hE : E) ≠ 0 := fun h0 ↦ hγ_ne_nh (Units.ext (by
              rw [Units.val_neg]; linear_combination h0))
            field_simp [hγh, γ.ne_zero, (map_ne_zero (algebraMap K E)).mpr hb₀]
          have h_lhs : algebraMap K E (((vy ^ d : Kˣ) : K) * ((uy ^ d : Kˣ) : K)⁻¹) ^
              ((p ^ m - 1) / 2) = algebraMap K E ((eta vy : K) * (eta uy : K)⁻¹) ^ d := by
            rw [← map_pow, ← map_pow]; congr 1
            dsimp only [eta, vy, uy]
            simp only [Units.val_pow_eq_pow_val, Units.val_mk0]; ring
          rw [← h_base, h_lhs]
          have h_odd_unit : ((eta vy * (eta uy)⁻¹) ^ d : Kˣ) = eta vy * (eta uy)⁻¹ := by
            rw [mul_pow, inv_pow, heta_odd vy, heta_odd uy]
          have h_odd_E := congrArg (fun z : Kˣ ↦ algebraMap K E (z : K)) h_odd_unit.symm
          simpa only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
            map_pow, map_mul, map_inv₀] using h_odd_E
        rw [h_eta_ratio]
        have hquot_fix : (((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ (p ^ m) =
            ((γ : E) - (hE : E)) / ((γ : E) + (hE : E)) := by
          rw [div_pow, hfix_sub, hfix_add]
        have hquot_pm1 : (((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ (p ^ m - 1) = 1 := by
          have hq0 : ((γ : E) - (hE : E)) / ((γ : E) + (hE : E)) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr (fun h ↦ hγ_ne_h (Units.ext h)))
              (fun h0 ↦ hγ_ne_nh (Units.ext (by rw [Units.val_neg]; linear_combination h0)))
          apply mul_left_cancel₀ hq0
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp.pos), mul_one, hquot_fix]
        rw [neg_pow, hev_half_m.neg_one_pow, one_mul,
          ← pow_mul (((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) 2 _,
          hm_sub_mul, hquot_pm1, one_pow]
      rcases heta_pm vy with hvy | hvy <;> rcases heta_pm uy with huy | huy
      · rw [hvy, huy]
      · exfalso; rw [hvy, huy, inv_neg, inv_one, one_mul, hd_odd.neg_one_pow] at hpow_d
        exact neg_one_ne_one_of_odd_prime hp hp2 hm hK (congrArg Units.val hpow_d)
      · exfalso; rw [hvy, huy, inv_one, mul_one, hd_odd.neg_one_pow] at hpow_d
        exact neg_one_ne_one_of_odd_prime hp hp2 hm hK (congrArg Units.val hpow_d)
      · rw [hvy, huy]
    -- Subtract `hy_half` from `hy1_half`:
    have hsub_half : algebraMap K E (eta uy : K) =
        2 * (algebraMap K E b₀ / (γ : E)) ^ ((p ^ k + 1) / 2) *
          ((γ : E) ^ (p ^ k + 1) + (hE : E) ^ 2) := by
      have hlhs : algebraMap K E (((y + 1 : K)) * (eta vy : K)) -
          algebraMap K E ((y : K) * (eta uy : K)) = algebraMap K E (eta uy : K) := by
        rw [heta_eq, ← map_sub]; congr 1; ring
      rw [← hlhs, hy1_half, hy_half]
      have hfro := (hfrob (γ : E) (hE : E)).1
      have hh_pk1 : (hE : E) ^ (p ^ k + 1) = (hE : E) ^ 2 := by
        rw [pow_succ, show (hE : E) ^ (p ^ k) = (hE : E) by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hE_pk, ← sq]
      rw [hh_pk1] at hfro
      linear_combination (algebraMap K E b₀ / (γ : E)) ^ ((p ^ k + 1) / 2) * hfro
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, map_mul, map_pow]
    have hγ_half_ne : (γ : E) ^ ((p ^ k + 1) / 2) ≠ 0 := pow_ne_zero _ γ.ne_zero
    have h_b_inv : b₀ ^ ((p ^ k + 1) / 2) *
        (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) = 1 := by
      have h0 : b₀ * (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (Units.mk0 b₀ hb₀)
      rw [← mul_pow, h0, one_pow]
    have h_b_invE : algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
        algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, h_b_inv, map_one]
    have h_γ_sq : ((γ : E) ^ ((p ^ k + 1) / 2)) ^ 2 = (γ : E) ^ (p ^ k + 1) := by
      rw [← pow_mul, mul_comm, hk_mul]
    rw [h_γ_sq]
    have h1 : algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) *
        (γ : E) ^ ((p ^ k + 1) / 2) * algebraMap K E (eta uy : K) =
        2 * ((γ : E) ^ (p ^ k + 1) + (hE : E) ^ 2) := by
      rw [hsub_half, div_pow]
      calc algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) *
            (γ : E) ^ ((p ^ k + 1) / 2) *
            (2 * (algebraMap K E b₀ ^ ((p ^ k + 1) / 2) /
              (γ : E) ^ ((p ^ k + 1) / 2)) * ((γ : E) ^ (p ^ k + 1) + (hE : E) ^ 2))
          = 2 * (algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
              algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2)) *
              ((γ : E) ^ ((p ^ k + 1) / 2) / (γ : E) ^ ((p ^ k + 1) / 2)) *
              ((γ : E) ^ (p ^ k + 1) + (hE : E) ^ 2) := by ring
        _ = 2 * ((γ : E) ^ (p ^ k + 1) + (hE : E) ^ 2) := by
              rw [h_b_invE, div_self hγ_half_ne]; ring
    linear_combination -((u2E⁻¹ : Eˣ) : E) * h1 -
      ((γ : E) ^ (p ^ k + 1) + (hE : E) ^ 2) * hu2E_inv
  · right
    have hu_pm : (γ * hE⁻¹) ^ (p ^ m + 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_pow, inv_pow,
        show (γ : E) ^ (p ^ m) = (hE : E) ^ 2 * (γ : E)⁻¹ by
          rw [← Units.val_pow_eq_pow_val, hbr2, Units.val_mul, Units.val_pow_eq_pow_val,
            Units.val_inv_eq_inv_val],
        show (hE : E) ^ (p ^ m) = (hE : E) by
          rw [hE_val, ← map_pow, ← hK, pow_natCard_eq_self_in_field]]
      have hinv1 : (γ : E) * (γ : E)⁻¹ = 1 := mul_inv_cancel₀ γ.ne_zero
      have hinv2 : (hE : E) * (hE : E)⁻¹ = 1 := mul_inv_cancel₀ hE.ne_zero
      calc (hE : E) ^ 2 * (γ : E)⁻¹ * (hE : E)⁻¹ * ((γ : E) * (hE : E)⁻¹)
          = ((γ : E) * (γ : E)⁻¹) * ((hE : E) * (hE : E)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hinv1, hinv2, one_pow, mul_one]
    refine ⟨hu_pm, ?_⟩
    -- Since `γ^(p^m) = hE^2 * γ⁻¹`, `η(y+1) = -η(y)`:
    have heta_neg : eta vy = -eta uy := by
      have hh_pm : (hE : E) ^ (p ^ m) = (hE : E) := by
        rw [hE_val, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
      have hanti_sub : ((γ : E) - (hE : E)) ^ (p ^ m) =
          -((γ : E) - (hE : E)) * ((hE : E) * ((γ⁻¹ : Eˣ) : E)) := by
        rw [sub_pow_expChar_pow, show (γ : E) ^ (p ^ m) = (hE : E) ^ 2 * ((γ⁻¹ : Eˣ) : E) by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hbr2, hh_pm]
        have hinv1 : (γ : E) * ((γ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv γ
        linear_combination (hE : E) * hinv1
      have hanti_add : ((γ : E) + (hE : E)) ^ (p ^ m) =
          ((γ : E) + (hE : E)) * ((hE : E) * ((γ⁻¹ : Eˣ) : E)) := by
        rw [add_pow_expChar_pow, show (γ : E) ^ (p ^ m) = (hE : E) ^ 2 * ((γ⁻¹ : Eˣ) : E) by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hbr2, hh_pm]
        have hinv1 : (γ : E) * ((γ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv γ
        linear_combination -(hE : E) * hinv1
      have hpow_d : ((eta vy * (eta uy)⁻¹) ^ d : Kˣ) = -1 := by
        apply Units.ext; apply (algebraMap K E).injective
        rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_pow_eq_pow_val,
          map_pow, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
        have h_eta_ratio : algebraMap K E (eta vy : K) * (algebraMap K E (eta uy : K))⁻¹ =
            (-(((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ 2) ^ ((p ^ m - 1) / 2) := by
          have h_base : algebraMap K E (((vy ^ d : Kˣ) : K) * ((uy ^ d : Kˣ) : K)⁻¹) =
              -(((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ 2 := by
            simp only [vy, uy, Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, map_inv₀]
            rw [hx1d_eq, hxd_eq]
            have hγh : (γ : E) + (hE : E) ≠ 0 := fun h0 ↦ hγ_ne_nh (Units.ext (by
              rw [Units.val_neg]; linear_combination h0))
            field_simp [hγh, γ.ne_zero, (map_ne_zero (algebraMap K E)).mpr hb₀]
          have h_lhs : algebraMap K E (((vy ^ d : Kˣ) : K) * ((uy ^ d : Kˣ) : K)⁻¹) ^
              ((p ^ m - 1) / 2) = algebraMap K E ((eta vy : K) * (eta uy : K)⁻¹) ^ d := by
            rw [← map_pow, ← map_pow]; congr 1
            dsimp only [eta, vy, uy]
            simp only [Units.val_pow_eq_pow_val, Units.val_mk0]; ring
          rw [← h_base, h_lhs]
          have h_odd_unit : ((eta vy * (eta uy)⁻¹) ^ d : Kˣ) = eta vy * (eta uy)⁻¹ := by
            rw [mul_pow, inv_pow, heta_odd vy, heta_odd uy]
          have h_odd_E := congrArg (fun z : Kˣ ↦ algebraMap K E (z : K)) h_odd_unit.symm
          simpa only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
            map_pow, map_mul, map_inv₀] using h_odd_E
        rw [h_eta_ratio]
        have hquot_anti : (((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ (p ^ m) =
            -(((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) := by
          rw [div_pow, hanti_sub, hanti_add]
          have hγh : (γ : E) + (hE : E) ≠ 0 := fun h0 ↦ hγ_ne_nh (Units.ext (by
            rw [Units.val_neg]; linear_combination h0))
          have hγinv : ((γ⁻¹ : Eˣ) : E) ≠ 0 := γ⁻¹.ne_zero
          field_simp [hγh, hE.ne_zero, hγinv]
        have hquot_nm1 : (((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) ^ (p ^ m - 1) = -1 := by
          have hq0 : ((γ : E) - (hE : E)) / ((γ : E) + (hE : E)) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr (fun h ↦ hγ_ne_h (Units.ext h)))
              (fun h0 ↦ hγ_ne_nh (Units.ext (by rw [Units.val_neg]; linear_combination h0)))
          apply mul_left_cancel₀ hq0
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp.pos), hquot_anti]
          ring
        rw [neg_pow, hev_half_m.neg_one_pow, one_mul,
          ← pow_mul (((γ : E) - (hE : E)) / ((γ : E) + (hE : E))) 2 _,
          hm_sub_mul, hquot_nm1, hd_odd.neg_one_pow]
      rcases heta_pm vy with hvy | hvy <;> rcases heta_pm uy with huy | huy
      · exfalso; rw [hvy, huy, inv_one, mul_one, one_pow] at hpow_d
        exact neg_one_ne_one_of_odd_prime hp hp2 hm hK (congrArg Units.val hpow_d).symm
      · rw [hvy, huy, neg_neg]
      · rw [hvy, huy]
      · exfalso; rw [hvy, huy, inv_neg, inv_one, mul_neg, neg_mul, neg_neg, one_mul,
          one_pow] at hpow_d
        exact neg_one_ne_one_of_odd_prime hp hp2 hm hK (congrArg Units.val hpow_d).symm
    -- Add `hy_half` and `hy1_half`:
    have hadd_half : -algebraMap K E (eta uy : K) =
        -2 * (algebraMap K E b₀ / (γ : E)) ^ ((p ^ k + 1) / 2) *
          ((γ : E) ^ (p ^ k) * (hE : E) + (γ : E) * (hE : E)) := by
      have hlhs : algebraMap K E (((y + 1 : K)) * (eta vy : K)) +
          algebraMap K E ((y : K) * (eta uy : K)) = -algebraMap K E (eta uy : K) := by
        rw [heta_neg, Units.val_neg, ← map_add, ← map_neg]; congr 1; ring
      rw [← hlhs, hy1_half, hy_half]
      have hfro := (hfrob (γ : E) (hE : E)).2
      have hh_pk : (hE : E) ^ (p ^ k) = (hE : E) := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hE_pk
      rw [hh_pk] at hfro
      linear_combination -(algebraMap K E b₀ / (γ : E)) ^ ((p ^ k + 1) / 2) * hfro
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, map_mul, map_pow]
    have hhk_sub : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
      have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
    have hhk_sub3 : (p ^ k - 1) / 2 + 1 = (p ^ k + 1) / 2 := by
      have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
    have hhk_sub3' : (p ^ k - 3) / 2 + 1 = (p ^ k - 1) / 2 := by
      have hk' : p ^ k % 4 = 1 := hk1; have : 5 ≤ p ^ k := by
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p); omega
      omega
    set uE : E := (γ : E) * ((hE⁻¹ : Eˣ) : E)
    have hu_sq : (uE ^ ((p ^ k - 1) / 2)) ^ 2 = uE ^ (p ^ k - 1) := by
      rw [← pow_mul, mul_comm, hhk_sub]
    rw [hu_sq]
    have hγ_u : (γ : E) = uE * (hE : E) := by
      dsimp only [uE]; rw [mul_assoc, Units.inv_mul, mul_one]
    have hu0 : uE ≠ 0 := mul_ne_zero γ.ne_zero hE⁻¹.ne_zero
    have hu_half0 : uE ^ ((p ^ k - 1) / 2) ≠ 0 := pow_ne_zero _ hu0
    rw [hγ_u, div_pow, mul_pow, mul_pow] at hadd_half
    have h_simp : algebraMap K E (eta uy : K) =
        2 * (algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
          ((hE : E) ^ ((p ^ k - 3) / 2))⁻¹ *
          (uE ^ ((p ^ k - 1) / 2))⁻¹ * (uE ^ (p ^ k - 1) + 1)) := by
      have hpow1 : (uE * (hE : E)) ^ (p ^ k) * (hE : E) + (uE * (hE : E)) * (hE : E) =
          uE * (hE : E) ^ 2 * (uE ^ (p ^ k - 1) + 1) := by
        rw [mul_pow, show (hE : E) ^ (p ^ k) = (hE : E) by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hE_pk]
        have hupk : uE ^ (p ^ k) = uE ^ (p ^ k - 1) * uE := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow k p hp.pos)]
        rw [hupk]; ring
      have hu_split : uE ^ ((p ^ k + 1) / 2) = uE ^ ((p ^ k - 1) / 2) * uE := by
        rw [← hhk_sub3, pow_succ]
      have hh_split : (hE : E) ^ ((p ^ k + 1) / 2) =
          (hE : E) ^ ((p ^ k - 3) / 2) * (hE : E) ^ 2 := by
        calc (hE : E) ^ ((p ^ k + 1) / 2)
            = (hE : E) ^ ((p ^ k - 1) / 2 + 1) := by rw [hhk_sub3]
          _ = (hE : E) ^ ((p ^ k - 1) / 2) * (hE : E) := pow_succ _ _
          _ = ((hE : E) ^ ((p ^ k - 3) / 2) * (hE : E)) * (hE : E) := by
                rw [← hhk_sub3']; exact congrArg (· * (hE : E)) (pow_succ _ _)
          _ = (hE : E) ^ ((p ^ k - 3) / 2) * (hE : E) ^ 2 := by ring
      rw [← mul_pow (γ : E) ((hE⁻¹ : Eˣ) : E) ((p ^ k + 1) / 2)] at hadd_half
      rw [hpow1, hu_split, hh_split] at hadd_half
      have hh0 : (hE : E) ≠ 0 := hE.ne_zero
      have hh30 : (hE : E) ^ ((p ^ k - 3) / 2) ≠ 0 := pow_ne_zero _ hh0
      have h1' : -algebraMap K E (eta uy : K) =
          -2 * (algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
            ((hE : E) ^ ((p ^ k - 3) / 2))⁻¹ *
            (uE ^ ((p ^ k - 1) / 2))⁻¹ * (uE ^ (p ^ k - 1) + 1)) := by
        rw [hadd_half]; field_simp [hh0, hh30, hu0, hu_half0]
      linear_combination -h1'
    have h_b_inv : b₀ ^ ((p ^ k + 1) / 2) *
        (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) = 1 := by
      have h0 : b₀ * (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (Units.mk0 b₀ hb₀)
      rw [← mul_pow, h0, one_pow]
    have h_b_invE : algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
        algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, h_b_inv, map_one]
    have h_cancel : ((u2E⁻¹ : Eˣ) : E) *
        (algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) *
          (hE : E) ^ ((p ^ k - 3) / 2) *
          algebraMap K E (eta uy : K)) * uE ^ ((p ^ k - 1) / 2) =
        uE ^ (p ^ k - 1) + 1 := by
      rw [h_simp]
      have hh_inv : (hE : E) ^ ((p ^ k - 3) / 2) * ((hE : E) ^ ((p ^ k - 3) / 2))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ hE.ne_zero)
      have hu_inv : uE ^ ((p ^ k - 1) / 2) * (uE ^ ((p ^ k - 1) / 2))⁻¹ = 1 :=
        mul_inv_cancel₀ hu_half0
      calc ((u2E⁻¹ : Eˣ) : E) *
            (algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) *
              (hE : E) ^ ((p ^ k - 3) / 2) *
              (2 * (algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
                ((hE : E) ^ ((p ^ k - 3) / 2))⁻¹ *
                (uE ^ ((p ^ k - 1) / 2))⁻¹ * (uE ^ (p ^ k - 1) + 1)))) *
            uE ^ ((p ^ k - 1) / 2)
          = (((u2E⁻¹ : Eˣ) : E) * 2) *
              (algebraMap K E b₀ ^ ((p ^ k + 1) / 2) *
                algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2)) *
              ((hE : E) ^ ((p ^ k - 3) / 2) * ((hE : E) ^ ((p ^ k - 3) / 2))⁻¹) *
              (uE ^ ((p ^ k - 1) / 2) * (uE ^ ((p ^ k - 1) / 2))⁻¹) *
              (uE ^ (p ^ k - 1) + 1) := by ring
        _ = uE ^ (p ^ k - 1) + 1 := by rw [hu2E_inv, h_b_invE, hh_inv, hu_inv]; ring
    have h_cancel' : ((u2E⁻¹ : Eˣ) : E) *
        ((↑(algebraMap K E) : K →* E) (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K) ^ ((p ^ k + 1) / 2) *
          (↑(algebraMap K E) : K →* E) (hK_u : K) ^ ((p ^ k - 3) / 2) *
          (↑(algebraMap K E) : K →* E) (eta uy : K)) *
        ((γ : E) ^ ((p ^ k - 1) / 2) * ((hE⁻¹ : Eˣ) : E) ^ ((p ^ k - 1) / 2)) =
        uE ^ (p ^ k - 1) + 1 := by
      have hc := h_cancel
      dsimp only [uE] at hc
      rwa [mul_pow] at hc
    linear_combination -h_cancel'

/-- For an odd prime $p$ and positive integers $m, k, d$ with $v_2(k) = v_2(m)$,
$p^m \equiv 1 \pmod{4}$, and $d \cdot \frac{p^k + 1}{2} \equiv \frac{p^m + 1}{2} \pmod{p^m - 1}$,
the power function $F(x) = x^d$ is $(-1)$-$\mathrm{PcN}$ over any finite field $K$ of cardinality
$p^m$. -/
theorem oddChar_one_mod_four_isPcN {p k m d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hd : 0 < d)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hv : padicValNat 2 k = padicValNat 2 m) (hm1 : p ^ m ≡ 1 [MOD 4])
    (hcong : d * ((p ^ k + 1) / 2) ≡ (p ^ m + 1) / 2 [MOD p ^ m - 1]) :
    IsPcN K (-1) (fun x ↦ x ^ d) := by
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 hm hK
  have h4K : (4 : K) ≠ 0 := fun h4 ↦ h2K ((mul_eq_zero.mp (by linear_combination h4 :
    (2 : K) * 2 = 0)).resolve_left h2K)
  have hrcK : ringChar K = p := ringChar_eq_of_natCard_eq_pow hp hm hK
  have : CharP K p := by
    have hcp : CharP K (ringChar K) := inferInstance; rwa [hrcK] at hcp
  have hodd_half_m : Odd ((p ^ m + 1) / 2) := odd_pow_add_one_div_two_of_modEq_one hp hp2 hm1
  have hm_add_mul : 2 * ((p ^ m + 1) / 2) = p ^ m + 1 := pow_add_one_div_two_mul_two hp hp2
  have hm_sub_mul : 2 * ((p ^ m - 1) / 2) = p ^ m - 1 := by
    have hm' : p ^ m % 4 = 1 := hm1; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
  have hev_half_m : Even ((p ^ m - 1) / 2) := by
    have hm' : p ^ m % 4 = 1 := hm1; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    refine ⟨(p ^ m - 1) / 4, by omega⟩
  have hcop_half_m : Nat.Coprime ((p ^ m + 1) / 2) (p ^ m - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd2 : Nat.gcd ((p ^ m + 1) / 2) (p ^ m - 1) ∣
        2 * ((p ^ m + 1) / 2) - (p ^ m - 1) :=
      Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ((p ^ m + 1) / 2) (p ^ m - 1)) 2)
        (Nat.gcd_dvd_right ((p ^ m + 1) / 2) (p ^ m - 1))
    rw [hm_add_mul, show p ^ m + 1 - (p ^ m - 1) = 2 by omega] at hd2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
    · rw [h1]
    · exfalso
      apply Nat.not_even_iff_odd.mpr hodd_half_m
      rw [even_iff_two_dvd]
      conv_lhs => rw [← h2]
      exact Nat.gcd_dvd_left ((p ^ m + 1) / 2) (p ^ m - 1)
  have hcop_prod : Nat.Coprime (d * ((p ^ k + 1) / 2)) (p ^ m - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, hcong.gcd_eq]; exact hcop_half_m
  have hcop_d : Nat.Coprime d (p ^ m - 1) := Nat.Coprime.coprime_mul_right hcop_prod
  have hcop_half_k : Nat.Coprime ((p ^ k + 1) / 2) (p ^ m - 1) :=
    Nat.Coprime.coprime_mul_left hcop_prod
  have hd_odd : Odd d := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨r, rfl⟩
    have h2 : 2 ∣ Nat.gcd (r + r) (p ^ m - 1) :=
      Nat.dvd_gcd ⟨r, by ring⟩ ⟨(p ^ m - 1) / 2, by omega⟩
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_d] at h2
    exact Nat.Prime.not_dvd_one Nat.prime_two h2
  have hodd_half_k : Odd ((p ^ k + 1) / 2) := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨r, hr⟩
    have h2 : 2 ∣ Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) :=
      Nat.dvd_gcd ⟨r, by omega⟩ ⟨(p ^ m - 1) / 2, by omega⟩
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_half_k] at h2
    exact Nat.Prime.not_dvd_one Nat.prime_two h2
  have hk_mul : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have hk1 : p ^ k ≡ 1 [MOD 4] := by
    rcases hodd_half_k with ⟨r, hr⟩; change p ^ k % 4 = 1 % 4; omega
  have hgcd_sub_half : Nat.gcd ((p ^ k - 1) / 2) (p ^ m + 1) = 2 := by
    have h1 := gcd_pow_sub_one_pow_add_one_of_eq_val hp hp2 hk hm hv hm1
    have hhk : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
      have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
    have h2_left : 2 ∣ (p ^ k - 1) / 2 := by
      have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      exact ⟨(p ^ k - 1) / 4, by omega⟩
    have h2_right : 2 ∣ p ^ m + 1 := ⟨(p ^ m + 1) / 2, by omega⟩
    apply Nat.dvd_antisymm
    · conv_rhs => rw [← h1]
      have h_dvd_left : Nat.gcd ((p ^ k - 1) / 2) (p ^ m + 1) ∣ p ^ k - 1 := by
        conv_rhs => rw [← hhk]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ((p ^ k - 1) / 2) (p ^ m + 1)) 2
      exact Nat.dvd_gcd h_dvd_left (Nat.gcd_dvd_right ((p ^ k - 1) / 2) (p ^ m + 1))
    · exact Nat.dvd_gcd h2_left h2_right
  have hcop_K : Nat.Coprime d (Nat.card K - 1) := by rwa [hK]
  refine isPcN_pow_of_ne_one_of_coprime_of_injective hc1 hd hcop_K fun x₁ x₂ hderiv ↦ ?_
  have h_inj_pow : Function.Injective (fun z : K ↦ z ^ d) := by
    intro a b hab
    have ha := pow_eq_pow_of_modEq (mul_pos hd hodd_half_k.pos) hodd_half_m.pos (by rwa [hK]) a
    have hb := pow_eq_pow_of_modEq (mul_pos hd hodd_half_k.pos) hodd_half_m.pos (by rwa [hK]) b
    have hpow_half : a ^ ((p ^ m + 1) / 2) = b ^ ((p ^ m + 1) / 2) := by
      rw [← ha, ← hb, pow_mul, pow_mul]
      exact congrArg (· ^ ((p ^ k + 1) / 2)) hab
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_pow hodd_half_m.pos.ne'] at hpow_half
      exact (pow_eq_zero_iff hodd_half_m.pos.ne' |>.mp hpow_half.symm).symm
    · have hb0 : b ≠ 0 := by
        rintro rfl; rw [zero_pow hodd_half_m.pos.ne'] at hpow_half
        exact ha0 (pow_eq_zero_iff hodd_half_m.pos.ne' |>.mp hpow_half)
      let ua : Kˣ := Units.mk0 a ha0
      let ub : Kˣ := Units.mk0 b hb0
      have hu : ua ^ ((p ^ m + 1) / 2) = ub ^ ((p ^ m + 1) / 2) := Units.ext hpow_half
      have hdiv : ua * ub⁻¹ = 1 := by
        have h1 : (ua * ub⁻¹) ^ ((p ^ m + 1) / 2) = 1 := by
          rw [mul_pow, inv_pow, hu, mul_inv_cancel]
        have h2 : (ua * ub⁻¹) ^ (p ^ m - 1) = 1 := by
          rw [← hK]; exact units_pow_natCard_sub_one_eq_one (ua * ub⁻¹)
        have hg : (ua * ub⁻¹) ^ Nat.gcd ((p ^ m + 1) / 2) (p ^ m - 1) = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
          exact ⟨orderOf_dvd_iff_pow_eq_one.mpr h1, orderOf_dvd_iff_pow_eq_one.mpr h2⟩
        rwa [Nat.coprime_iff_gcd_eq_one.mp hcop_half_m, pow_one] at hg
      exact congrArg Units.val (mul_inv_eq_one.mp hdiv)
  suffices h_at_most_one : ∀ (b : K) (y₁ y₂ : K),
      y₁ ^ d + (y₁ + 1) ^ d = b → y₂ ^ d + (y₂ + 1) ^ d = b → y₁ = y₂ by
    apply h_at_most_one (x₂ ^ d + (x₂ + 1) ^ d) x₁ x₂ _ rfl
    simp only [cDeriv_apply, neg_mul, sub_neg_eq_add] at hderiv
    linear_combination hderiv
  intro b y₁ y₂ hy₁ hy₂
  rcases eq_or_ne b 0 with rfl | hb0
  · have h_solve0 : ∀ y : K, y ^ d + (y + 1) ^ d = 0 → y + 1 = -y := fun y hy ↦
      h_inj_pow (by dsimp only; rw [hd_odd.neg_pow y]; linear_combination hy)
    have h1 := h_solve0 y₁ hy₁
    have h2 := h_solve0 y₂ hy₂
    apply mul_left_cancel₀ h2K
    linear_combination h1 - h2
  · obtain ⟨ω, hω⟩ := exists_not_isSquare_of_odd_prime hp hp2 hm hK
    have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
      ⟨irreducible_X_sq_sub_C hω⟩
    let E := QuadExt ω
    have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hω, hK, ← pow_mul]
    have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
    have hrcE : ringChar E = p := ringChar_eq_of_natCard_eq_pow hp (by omega) hcardE
    have : CharP E p := by
      have hcp : CharP E (ringChar E) := inferInstance; rwa [hrcE] at hcp
    have h2E : (2 : E) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 (by omega) hcardE
    have : ExpChar E p := ExpChar.prime hp
    let u2E : Eˣ := Units.mk0 (2 : E) h2E
    have hu2E_inv : ((u2E⁻¹ : Eˣ) : E) * 2 = 1 := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ h2E]
    let hK_u : Kˣ := -(Units.mk0 (4 : K) h4K)⁻¹
    have hK_4 : 4 * (hK_u : K) + 1 = 0 := by
      dsimp only [hK_u]; rw [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [h4K]; ring
    have hK_pow_p : (hK_u : K) ^ p = (hK_u : K) := by
      have : Fact p.Prime := ⟨hp⟩
      have h4_p : (4 : ZMod p) ^ p = 4 := ZMod.pow_card 4
      have h4_K : (4 : K) ^ p = 4 := by
        have hc := congrArg (ZMod.castHom (dvd_refl p) K) h4_p
        simpa only [map_pow, map_ofNat] using hc
      have h_eq : ((hK_u : K) ^ p) * 4 = (hK_u : K) * 4 := by
        calc ((hK_u : K) ^ p) * 4 = ((hK_u : K) ^ p) * (4 : K) ^ p := by rw [h4_K]
          _ = ((hK_u : K) * 4) ^ p := (mul_pow _ _ _).symm
          _ = (-1 : K) ^ p := by congr 1; linear_combination hK_4
          _ = -1 := (hp.odd_of_ne_two hp2).neg_one_pow
          _ = (hK_u : K) * 4 := by linear_combination -hK_4
      exact mul_right_cancel₀ h4K h_eq
    have hK_pow_pk : hK_u ^ (p ^ k) = hK_u := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val]
      have hpow_n : ∀ n : ℕ, (hK_u : K) ^ (p ^ n) = (hK_u : K) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, hK_pow_p]
      exact hpow_n k
    have hK_half_sq : (hK_u ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
      have hhk : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
        have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
      rw [← pow_mul, mul_comm, hhk]
      apply mul_left_cancel (a := hK_u)
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k p hp.pos), mul_one, hK_pow_pk]
    let hE : Eˣ := Units.map (algebraMap K E).toMonoidHom hK_u
    have hE_val : (hE : E) = algebraMap K E (hK_u : K) := rfl
    have hE_4 : 4 * (hE : E) + 1 = 0 := by
      have hc := congrArg (algebraMap K E) hK_4
      rw [hE_val]; simpa only [map_add, map_mul, map_ofNat, map_one, map_zero] using hc
    have hE_pk : hE ^ (p ^ k) = hE := by rw [← map_pow, hK_pow_pk]
    let eta : Kˣ → Kˣ := fun z ↦ z ^ ((p ^ m - 1) / 2)
    have heta_sq : ∀ z : Kˣ, eta z ^ 2 = 1 := fun z ↦ by
      dsimp only [eta]; rw [← pow_mul, mul_comm, hm_sub_mul, ← hK]
      exact units_pow_natCard_sub_one_eq_one z
    have heta_pm : ∀ z : Kˣ, eta z = 1 ∨ eta z = -1 := fun z ↦ by
      have h1 : (eta z : K) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (heta_sq z)
      rcases sq_eq_one_iff.mp h1 with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext h)
    have h_param := oddChar_one_mod_four_param hp hp2 hk hm hd_odd hodd_half_k hk_mul hk1
      hm_sub_mul hev_half_m hm1 hcong hK h4K hrcK hω h2E hrcE
    -- Now conclude `y₁ = y₂` from `h_param`:
    -- First handle `b = 1` or `b = -1` (reducing `b = -1` via `y ↦ -1 - y`):
    suffices h_not_pm1 : ∀ (b₀ : K) (hb₀ : b₀ ≠ 0),
        (b₀ = 1 → ∀ y : K, y ^ d + (y + 1) ^ d = 1 → y = 0) ∧
        (b₀ ≠ 1 → b₀ ≠ -1 → ∀ a₁ a₂ : K,
          a₁ ^ d + (a₁ + 1) ^ d = b₀ → a₂ ^ d + (a₂ + 1) ^ d = b₀ → a₁ = a₂) by
      rcases eq_or_ne b 1 with rfl | hb1
      · exact (h_not_pm1 1 one_ne_zero).1 rfl y₁ hy₁ |>.trans
          ((h_not_pm1 1 one_ne_zero).1 rfl y₂ hy₂).symm
      · rcases eq_or_ne b (-1) with rfl | hbm1
        · have hflip : ∀ y : K, y ^ d + (y + 1) ^ d = -1 →
              (-1 - y) ^ d + ((-1 - y) + 1) ^ d = 1 := fun y hy ↦ by
            rw [show (-1 : K) - y = -(y + 1) by ring, show -(y + 1) + 1 = -y by ring,
              hd_odd.neg_pow (y + 1), hd_odd.neg_pow y]
            linear_combination -hy
          have h1 := (h_not_pm1 1 one_ne_zero).1 rfl (-1 - y₁) (hflip y₁ hy₁)
          have h2 := (h_not_pm1 1 one_ne_zero).1 rfl (-1 - y₂) (hflip y₂ hy₂)
          linear_combination -h1 + h2
        · exact (h_not_pm1 b hb0).2 hb1 hbm1 y₁ y₂ hy₁ hy₂
    intro b₀ hb₀
    refine ⟨fun hb1 y hy ↦ ?_, fun hb1 hbm1 a₁ a₂ ha₁ ha₂ ↦ ?_⟩
    · rcases hb1 with rfl
      by_contra hy0
      have hym1 : y ≠ -1 := fun h ↦ by
        rw [h, hd_odd.neg_one_pow, neg_add_cancel, zero_pow hd.ne', add_zero] at hy
        exact hc1 hy
      obtain ⟨γ, _, _, hγh, hγnh, hbr⟩ := h_param 1 one_ne_zero y hy0 hym1 hy
      have hmk1 : Units.mk0 (1 : K) one_ne_zero = 1 := Units.ext rfl
      rcases hbr with ⟨hγ_pm, hq1⟩ | ⟨hu_pm, hq2⟩
      · set θ : Eˣ := γ ^ ((p ^ k + 1) / 2)
        have hθ_pm : θ = hE ∨ θ = -hE := by
          have hsq : ((θ : E) - (hE : E)) * ((θ : E) + (hE : E)) = 0 := by
            have hq1' : (θ : E) ^ 2 - ((u2E⁻¹ : Eˣ) : E) *
                (↑(algebraMap K E) : K →* E) (eta (Units.mk0 y hy0) : K) * (θ : E) +
                (hE : E) ^ 2 = 0 := by
              have h0 := hq1
              rw [hmk1, inv_one, one_pow, one_mul, Units.coe_map,
                RingHom.toMonoidHom_eq_coe] at h0
              exact h0
            have hmap1 : (↑(algebraMap K E) : K →* E) 1 = 1 := map_one (algebraMap K E)
            have hmap_m1 : (↑(algebraMap K E) : K →* E) (-1) = -1 := map_neg (algebraMap K E) 1
            rcases heta_pm (Units.mk0 y hy0) with he | he
            · rw [he, Units.val_one, hmap1, mul_one] at hq1'
              have h_sq0 : ((θ : E) + (hE : E)) ^ 2 = 0 := by
                linear_combination hq1' + ((u2E⁻¹ : Eˣ) : E) * (θ : E) * hE_4 -
                  2 * (hE : E) * (θ : E) * hu2E_inv
              rw [sq_eq_zero_iff.mp h_sq0, mul_zero]
            · rw [he, Units.val_neg, Units.val_one, hmap_m1, mul_neg, mul_one] at hq1'
              have h_sq0 : ((θ : E) - (hE : E)) ^ 2 = 0 := by
                linear_combination hq1' - ((u2E⁻¹ : Eˣ) : E) * (θ : E) * hE_4 +
                  2 * (hE : E) * (θ : E) * hu2E_inv
              rw [sq_eq_zero_iff.mp h_sq0, zero_mul]
          rcases mul_eq_zero.mp hsq with h | h
          · exact Or.inl (Units.ext (sub_eq_zero.mp h))
          · exact Or.inr (Units.ext (add_eq_zero_iff_eq_neg.mp h))
        have h_pow_inj : ∀ u v : Eˣ, u ^ (p ^ m - 1) = 1 → v ^ (p ^ m - 1) = 1 →
            u ^ ((p ^ k + 1) / 2) = v ^ ((p ^ k + 1) / 2) → u = v := by
          intro u v hu hv huv
          have h1 : (u * v⁻¹) ^ ((p ^ k + 1) / 2) = 1 := by
            rw [mul_pow, inv_pow, huv, mul_inv_cancel]
          have h2 : (u * v⁻¹) ^ (p ^ m - 1) = 1 := by
            rw [mul_pow, inv_pow, hu, hv, inv_one, mul_one]
          have hg : (u * v⁻¹) ^ Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) = 1 := by
            rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
            exact ⟨orderOf_dvd_iff_pow_eq_one.mpr h1, orderOf_dvd_iff_pow_eq_one.mpr h2⟩
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop_half_k, pow_one] at hg
          exact mul_inv_eq_one.mp hg
        have hord_e : hE ^ (p ^ m - 1) = 1 := by
          rw [← map_pow, ← hK, units_pow_natCard_sub_one_eq_one, map_one]
        have hord_ne : (-hE) ^ (p ^ m - 1) = 1 := by
          rw [neg_pow, (even_iff_two_dvd.mpr ⟨(p ^ m - 1) / 2, hm_sub_mul.symm⟩ :
            Even (p ^ m - 1)).neg_one_pow, one_mul, hord_e]
        have hE_half_pm : hE ^ ((p ^ k + 1) / 2) = hE ∨ hE ^ ((p ^ k + 1) / 2) = -hE := by
          have h1 : hE ^ (p ^ k + 1) = hE ^ 2 := by rw [pow_succ hE (p ^ k), hE_pk, ← sq]
          have h2 : (hE ^ ((p ^ k + 1) / 2)) ^ 2 = hE ^ 2 := by rw [← pow_mul, mul_comm, hk_mul, h1]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h2) with h | h
          · exact Or.inl (Units.ext h)
          · exact Or.inr (Units.ext h)
        have hnegE_half : (-hE) ^ ((p ^ k + 1) / 2) = -(hE ^ ((p ^ k + 1) / 2)) := by
          apply Units.ext
          rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
            Units.val_neg, hodd_half_k.neg_pow]
        rcases hE_half_pm with hh1 | hh2
        · rcases hθ_pm with hθ | hθ
          · exact hγh (h_pow_inj γ hE hγ_pm hord_e (hθ.trans hh1.symm))
          · exact hγnh (h_pow_inj γ (-hE) hγ_pm hord_ne (hθ.trans (by rw [hnegE_half, hh1])))
        · rcases hθ_pm with hθ | hθ
          · exact hγnh (h_pow_inj γ (-hE) hγ_pm hord_ne
              (hθ.trans (by rw [hnegE_half, hh2, neg_neg])))
          · exact hγh (h_pow_inj γ hE hγ_pm hord_e (hθ.trans hh2.symm))
      · set u : Eˣ := γ * hE⁻¹
        set δ : Eˣ := u ^ ((p ^ k - 1) / 2)
        have hδ_pm : δ = 1 ∨ δ = -1 := by
          have hh_half_sq : (hE ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
            rw [← map_pow, ← map_pow, hK_half_sq, map_one]
          have hh_half_pm : (hE : E) ^ ((p ^ k - 1) / 2) = 1 ∨
              (hE : E) ^ ((p ^ k - 1) / 2) = -1 := by
            have h1 := congrArg Units.val hh_half_sq
            simpa [Units.val_pow_eq_pow_val] using sq_eq_one_iff.mp h1
          have hhk_s : (p ^ k - 3) / 2 + 1 = (p ^ k - 1) / 2 := by
            have hk' : p ^ k % 4 = 1 := hk1
            have : 5 ≤ p ^ k := by
              have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p); omega
            omega
          have hcoef : ((u2E⁻¹ : Eˣ) : E) * (hE : E) ^ ((p ^ k - 3) / 2) = -2 ∨
              ((u2E⁻¹ : Eˣ) : E) * (hE : E) ^ ((p ^ k - 3) / 2) = 2 := by
            have hmul_h : (hE : E) ^ ((p ^ k - 3) / 2) * (hE : E) =
                (hE : E) ^ ((p ^ k - 1) / 2) := by
              rw [← pow_succ, hhk_s]
            rcases hh_half_pm with h1 | h1
            · left
              have hinv_h : (hE : E) ^ ((p ^ k - 3) / 2) = ((hE⁻¹ : Eˣ) : E) := by
                apply mul_right_cancel₀ hE.ne_zero; rw [hmul_h, h1, Units.inv_mul]
              rw [hinv_h]
              have hh_inv' : ((hE⁻¹ : Eˣ) : E) * (hE : E) = 1 := Units.inv_mul hE
              linear_combination ((u2E⁻¹ : Eˣ) : E) * ((hE⁻¹ : Eˣ) : E) * hE_4 -
                4 * ((u2E⁻¹ : Eˣ) : E) * hh_inv' - 2 * hu2E_inv
            · right
              have hinv_h : (hE : E) ^ ((p ^ k - 3) / 2) = -((hE⁻¹ : Eˣ) : E) := by
                apply mul_right_cancel₀ hE.ne_zero; rw [hmul_h, h1, neg_mul, Units.inv_mul]
              rw [hinv_h]
              have hh_inv' : ((hE⁻¹ : Eˣ) : E) * (hE : E) = 1 := Units.inv_mul hE
              linear_combination -((u2E⁻¹ : Eˣ) : E) * ((hE⁻¹ : Eˣ) : E) * hE_4 +
                4 * ((u2E⁻¹ : Eˣ) : E) * hh_inv' + 2 * hu2E_inv
          have hq2' : (δ : E) ^ 2 - ((u2E⁻¹ : Eˣ) : E) *
              ((↑(algebraMap K E) : K →* E) (hK_u : K) ^ ((p ^ k - 3) / 2) *
                (↑(algebraMap K E) : K →* E) (Units.mk0 y hy0 : K) ^ ((p ^ m - 1) / 2)) *
              (δ : E) + 1 = 0 := by
            have h0 := hq2
            rw [hmk1, inv_one, one_pow, one_mul, Units.coe_map,
              RingHom.toMonoidHom_eq_coe] at h0
            simpa only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] using h0
          rw [show (↑(algebraMap K E) : K →* E) (hK_u : K) = (hE : E) from hE_val.symm] at hq2'
          have hmap1 : (↑(algebraMap K E) : K →* E) 1 = 1 := map_one (algebraMap K E)
          have hmap_m1 : (↑(algebraMap K E) : K →* E) (-1) = -1 := map_neg (algebraMap K E) 1
          have hsq : ((δ : E) - 1) * ((δ : E) + 1) = 0 := by
            rcases heta_pm (Units.mk0 y hy0) with he | he
            · have he' : (↑(algebraMap K E) : K →* E) (Units.mk0 y hy0 : K) ^ ((p ^ m - 1) / 2) =
                  1 := by
                have h1 := congrArg (fun z : Kˣ ↦ (↑(algebraMap K E) : K →* E) (z : K)) he
                dsimp only [eta] at h1
                rwa [Units.val_pow_eq_pow_val, Units.val_one, map_pow, hmap1] at h1
              rw [he', mul_one] at hq2'
              rcases hcoef with hc | hc <;> rw [hc] at hq2'
              · have : ((δ : E) + 1) ^ 2 = 0 := by linear_combination hq2'
                rw [sq_eq_zero_iff.mp this, mul_zero]
              · have : ((δ : E) - 1) ^ 2 = 0 := by linear_combination hq2'
                rw [sq_eq_zero_iff.mp this, zero_mul]
            · have he' : (↑(algebraMap K E) : K →* E) (Units.mk0 y hy0 : K) ^ ((p ^ m - 1) / 2) =
                  -1 := by
                have h1 := congrArg (fun z : Kˣ ↦ (↑(algebraMap K E) : K →* E) (z : K)) he
                dsimp only [eta] at h1
                rwa [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_pow, hmap_m1] at h1
              rw [he', mul_neg, mul_one, mul_neg] at hq2'
              rcases hcoef with hc | hc <;> rw [hc] at hq2'
              · have : ((δ : E) - 1) ^ 2 = 0 := by linear_combination hq2'
                rw [sq_eq_zero_iff.mp this, zero_mul]
              · have : ((δ : E) + 1) ^ 2 = 0 := by linear_combination hq2'
                rw [sq_eq_zero_iff.mp this, mul_zero]
          rcases mul_eq_zero.mp hsq with h | h
          · exact Or.inl (Units.ext (sub_eq_zero.mp h))
          · exact Or.inr (Units.ext (add_eq_zero_iff_eq_neg.mp h))
        have hu_pk1 : u ^ (p ^ k - 1) = 1 := by
          have hhk : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
            have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
          rw [← hhk, mul_comm, pow_mul]
          rcases hδ_pm with hδ | hδ <;> dsimp only [δ] at hδ <;> rw [hδ] <;> simp
        have hu2 : u ^ 2 = 1 := by
          have hgcd_u := gcd_pow_sub_one_pow_add_one_of_eq_val hp hp2 hk hm hv hm1
          have hpow : u ^ Nat.gcd (p ^ k - 1) (p ^ m + 1) = 1 := by
            rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
            exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hu_pk1, orderOf_dvd_iff_pow_eq_one.mpr hu_pm⟩
          rwa [hgcd_u] at hpow
        have hu2_val : (u : E) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu2
        rcases sq_eq_one_iff.mp hu2_val with hu1 | hum1
        · exact hγh (mul_inv_eq_one.mp (Units.ext hu1))
        · apply hγnh; apply Units.ext
          have hinv_h : ((hE⁻¹ : Eˣ) : E) * (hE : E) = 1 := Units.inv_mul hE
          have hu' : (γ : E) * ((hE⁻¹ : Eˣ) : E) = -1 := hum1
          simp only [Units.val_neg]
          linear_combination (hE : E) * hu' - (γ : E) * hinv_h
    · -- General case `b₀ ≠ 0, 1, -1`:
      have ha_ne : ∀ y : K, y ^ d + (y + 1) ^ d = b₀ → y ≠ 0 ∧ y ≠ -1 := fun y hy ↦
        ⟨by rintro rfl; simp [hd.ne'] at hy; exact hb1 hy.symm,
         by rintro rfl; simp [hd.ne', hd_odd.neg_one_pow] at hy; exact hbm1 hy.symm⟩
      obtain ⟨ha₁0, ha₁m1⟩ := ha_ne a₁ ha₁
      obtain ⟨ha₂0, ha₂m1⟩ := ha_ne a₂ ha₂
      obtain ⟨γ₁, hxd₁, hx1d₁, hγ₁h, hγ₁nh, hbr₁⟩ := h_param b₀ hb₀ a₁ ha₁0 ha₁m1 ha₁
      obtain ⟨γ₂, hxd₂, hx1d₂, hγ₂h, hγ₂nh, hbr₂⟩ := h_param b₀ hb₀ a₂ ha₂0 ha₂m1 ha₂
      have h_same_gamma : (γ₂ = γ₁ ∨ γ₂ = hE ^ 2 * γ₁⁻¹) → a₁ = a₂ := by
        intro hγ_rel
        apply h_inj_pow; apply (algebraMap K E).injective
        rw [hxd₁, hxd₂]
        rcases hγ_rel with rfl | rfl
        · rfl
        · simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
          have hh0 : (hE : E) ≠ 0 := hE.ne_zero
          have hden : (hE : E) ^ 2 * (γ₁ : E)⁻¹ ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 hh0) (inv_ne_zero γ₁.ne_zero)
          field_simp [γ₁.ne_zero, hden]; ring
      have h_neg_gamma_contra : (γ₂ = -γ₁ ∨ γ₂ = -hE ^ 2 * γ₁⁻¹) → False := by
        intro hγ_rel
        have hswap : algebraMap K E (a₂ ^ d) = algebraMap K E ((a₁ + 1) ^ d) := by
          rw [hxd₂, hx1d₁]
          rcases hγ_rel with rfl | rfl
          · simp only [Units.val_neg]
            field_simp [γ₁.ne_zero, neg_ne_zero.mpr γ₁.ne_zero]; ring
          · simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val,
              Units.val_inv_eq_inv_val]
            have hh0 : (hE : E) ≠ 0 := hE.ne_zero
            have hden : -((hE : E) ^ 2) * (γ₁ : E)⁻¹ ≠ 0 :=
              mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hh0)) (inv_ne_zero γ₁.ne_zero)
            field_simp [γ₁.ne_zero, hden]; ring
        have hswap2 : algebraMap K E ((a₂ + 1) ^ d) = algebraMap K E (a₁ ^ d) := by
          rw [hx1d₂, hxd₁]
          rcases hγ_rel with rfl | rfl
          · simp only [Units.val_neg]
            field_simp [γ₁.ne_zero, neg_ne_zero.mpr γ₁.ne_zero]; ring
          · simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val,
              Units.val_inv_eq_inv_val]
            have hh0 : (hE : E) ≠ 0 := hE.ne_zero
            have hden : -((hE : E) ^ 2) * (γ₁ : E)⁻¹ ≠ 0 :=
              mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hh0)) (inv_ne_zero γ₁.ne_zero)
            field_simp [γ₁.ne_zero, hden]; ring
        have ha2 : a₂ = a₁ + 1 := h_inj_pow ((algebraMap K E).injective hswap)
        have ha2' : a₂ + 1 = a₁ := h_inj_pow ((algebraMap K E).injective hswap2)
        apply h2K; linear_combination ha2' - ha2
      have h_cross : ∀ (g₁ g₂ : Eˣ) (x₁ x₂ : K) (hx₁0 : x₁ ≠ 0) (hx₂0 : x₂ ≠ 0),
          g₂ ≠ hE → g₂ ≠ -hE →
          g₁ ^ (p ^ m - 1) = 1 →
          ((g₁ ^ ((p ^ k + 1) / 2) : Eˣ) : E) ^ 2 -
            ((u2E⁻¹ : Eˣ) : E) * ((Units.map (algebraMap K E).toMonoidHom
              ((Units.mk0 b₀ hb₀)⁻¹ ^ ((p ^ k + 1) / 2) *
                (fun z ↦ z ^ ((p ^ m - 1) / 2)) (Units.mk0 x₁ hx₁0)) : Eˣ) : E) *
              ((g₁ ^ ((p ^ k + 1) / 2) : Eˣ) : E) + (hE : E) ^ 2 = 0 →
          (g₂ * hE⁻¹) ^ (p ^ m + 1) = 1 →
          (((g₂ * hE⁻¹) ^ ((p ^ k - 1) / 2) : Eˣ) : E) ^ 2 -
            ((u2E⁻¹ : Eˣ) : E) * ((Units.map (algebraMap K E).toMonoidHom
              ((Units.mk0 b₀ hb₀)⁻¹ ^ ((p ^ k + 1) / 2) * hK_u ^ ((p ^ k - 3) / 2) *
                (fun z ↦ z ^ ((p ^ m - 1) / 2)) (Units.mk0 x₂ hx₂0)) : Eˣ) : E) *
              (((g₂ * hE⁻¹) ^ ((p ^ k - 1) / 2) : Eˣ) : E) + 1 = 0 →
          False := by
        intro g₁ g₂ x₁ x₂ hx₁0 hx₂0 hg₂h hg₂nh hg₁_pm hq_a hu₂_pm hq_b
        set ξ : Eˣ := g₁ ^ ((p ^ k + 1) / 2) * hE⁻¹
        set δ₂ : Eˣ := (g₂ * hE⁻¹) ^ ((p ^ k - 1) / 2)
        have hξ_pm : ξ ^ (p ^ m - 1) = 1 := by
          rw [mul_pow, inv_pow, ← pow_mul, mul_comm ((p ^ k + 1) / 2), pow_mul, hg₁_pm, one_pow,
            ← map_pow, ← hK, units_pow_natCard_sub_one_eq_one, map_one, inv_one, mul_one]
        have h_eq_or_neg : ((ξ : E) - (δ₂ : E)) * ((ξ : E) * (δ₂ : E) - 1) = 0 ∨
            ((ξ : E) + (δ₂ : E)) * ((ξ : E) * (δ₂ : E) + 1) = 0 := by
          have hh_half_sq : (hE ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
            rw [← map_pow, ← map_pow, hK_half_sq, map_one]
          have hh_half_pm : (hE : E) ^ ((p ^ k - 1) / 2) = 1 ∨
              (hE : E) ^ ((p ^ k - 1) / 2) = -1 := by
            simpa [Units.val_pow_eq_pow_val] using sq_eq_one_iff.mp (congrArg Units.val hh_half_sq)
          have hhk_s : (p ^ k - 3) / 2 + 1 = (p ^ k - 1) / 2 := by
            have hk' : p ^ k % 4 = 1 := hk1
            have : 5 ≤ p ^ k := by
              have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p); omega
            omega
          have hq1_ξ : (ξ : E) ^ 2 - ((u2E⁻¹ : Eˣ) : E) *
              (algebraMap K E (((Units.mk0 b₀ hb₀)⁻¹ : Kˣ) : K)) ^ ((p ^ k + 1) / 2) *
              algebraMap K E (eta (Units.mk0 x₁ hx₁0) : K) *
              ((hE⁻¹ : Eˣ) : E) * (ξ : E) + 1 = 0 := by
            have hq1' := hq_a
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
              RingHom.toMonoidHom_eq_coe, map_mul, map_pow] at hq1'
            dsimp only [eta]
            have hinv_h : ((hE⁻¹ : Eˣ) : E) * (hE : E) = 1 := Units.inv_mul hE
            dsimp only [ξ]
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_pow]
            linear_combination ((hE⁻¹ : Eˣ) : E) ^ 2 * hq1' -
              (((hE⁻¹ : Eˣ) : E) * (hE : E) + 1) * hinv_h
          have hq2' := hq_b
          have hmul_h : (hE : E) ^ ((p ^ k - 3) / 2) * (hE : E) =
              (hE : E) ^ ((p ^ k - 1) / 2) := by
            rw [← pow_succ, hhk_s]
          have hinv_h : (hE : E) ^ ((p ^ k - 3) / 2) =
              (hE : E) ^ ((p ^ k - 1) / 2) * ((hE⁻¹ : Eˣ) : E) := by
            apply mul_right_cancel₀ hE.ne_zero
            rw [hmul_h, mul_assoc, Units.inv_mul, mul_one]
          have hmap_m1 : (↑(algebraMap K E) : K →* E) (-1) = -1 := map_neg (algebraMap K E) 1
          rcases hh_half_pm with hh | hh <;> rcases heta_pm (Units.mk0 x₁ hx₁0) with he1 | he1 <;>
            rcases heta_pm (Units.mk0 x₂ hx₂0) with he2 | he2 <;>
            dsimp only [eta] at hq1_ξ hq2' he1 he2 <;>
            rw [he1] at hq1_ξ <;> rw [he2] at hq2' <;>
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
              RingHom.toMonoidHom_eq_coe, map_mul, map_pow] at hq2' <;>
            rw [show (↑(algebraMap K E) : K →* E) (hK_u : K) = (hE : E) from hE_val.symm,
              hinv_h, hh] at hq2' <;>
            simp only [Units.val_one, Units.val_neg, hmap_m1, map_one, map_neg,
              one_mul, neg_one_mul] at hq1_ξ hq2'
          all_goals first
            | (left; linear_combination (δ₂ : E) * hq1_ξ - (ξ : E) * hq2')
            | (right; linear_combination (δ₂ : E) * hq1_ξ + (ξ : E) * hq2')
        have hδ₂_pm1 : δ₂ ^ (p ^ m - 1) = 1 := by
          rcases h_eq_or_neg with h | h <;> rcases mul_eq_zero.mp h with h1 | h1
          · have : δ₂ = ξ := Units.ext (sub_eq_zero.mp h1).symm; rw [this]; exact hξ_pm
          · have : δ₂ = ξ⁻¹ := Units.ext (mul_left_cancel₀ ξ.ne_zero
              (by rw [Units.mul_inv]; linear_combination h1))
            rw [this, inv_pow, hξ_pm, inv_one]
          · have : δ₂ = -ξ := Units.ext (by simp only [Units.val_neg]; linear_combination h1)
            rw [this, neg_pow, (even_iff_two_dvd.mpr ⟨(p ^ m - 1) / 2, hm_sub_mul.symm⟩ :
              Even (p ^ m - 1)).neg_one_pow, one_mul]; exact hξ_pm
          · have : δ₂ = -ξ⁻¹ := Units.ext (mul_left_cancel₀ ξ.ne_zero (by
              have hinv : (ξ : E) * ((ξ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv ξ
              simp only [Units.val_neg]
              linear_combination h1 + hinv))
            rw [this, neg_pow, (even_iff_two_dvd.mpr ⟨(p ^ m - 1) / 2, hm_sub_mul.symm⟩ :
              Even (p ^ m - 1)).neg_one_pow, one_mul, inv_pow, hξ_pm, inv_one]
        have hδ₂_sq : δ₂ ^ 2 = 1 := by
          have hgcd_m : Nat.gcd (p ^ m - 1) (p ^ m + 1) = 2 := by
            apply Nat.dvd_antisymm
            · have hd : Nat.gcd (p ^ m - 1) (p ^ m + 1) ∣ (p ^ m + 1) - (p ^ m - 1) :=
                Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
              have hm' : p ^ m % 4 = 1 := hm1; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
              rwa [show p ^ m + 1 - (p ^ m - 1) = 2 by omega] at hd
            · refine Nat.dvd_gcd ?_ ?_
              · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t, by omega⟩
              · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
          have hpow : δ₂ ^ Nat.gcd (p ^ m - 1) (p ^ m + 1) = 1 := by
            rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
            refine ⟨orderOf_dvd_iff_pow_eq_one.mpr hδ₂_pm1, orderOf_dvd_iff_pow_eq_one.mpr ?_⟩
            dsimp only [δ₂]
            rw [← pow_mul, mul_comm ((p ^ k - 1) / 2), pow_mul, hu₂_pm, one_pow]
          rwa [hgcd_m] at hpow
        have hu₂_pk1 : (g₂ * hE⁻¹) ^ (p ^ k - 1) = 1 := by
          have hhk : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
            have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
          dsimp only [δ₂] at hδ₂_sq
          rw [← hhk, mul_comm 2, pow_mul]; exact hδ₂_sq
        have hu₂_sq : (g₂ * hE⁻¹) ^ 2 = 1 := by
          have hgcd_u := gcd_pow_sub_one_pow_add_one_of_eq_val hp hp2 hk hm hv hm1
          have hpow : (g₂ * hE⁻¹) ^ Nat.gcd (p ^ k - 1) (p ^ m + 1) = 1 := by
            rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
            exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hu₂_pk1, orderOf_dvd_iff_pow_eq_one.mpr hu₂_pm⟩
          rwa [hgcd_u] at hpow
        have hu₂_val : ((g₂ * hE⁻¹ : Eˣ) : E) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu₂_sq
        rcases sq_eq_one_iff.mp hu₂_val with hu1 | hum1
        · exact hg₂h (mul_inv_eq_one.mp (Units.ext hu1))
        · apply hg₂nh; apply Units.ext
          have hinv_h : ((hE⁻¹ : Eˣ) : E) * (hE : E) = 1 := Units.inv_mul hE
          have hu' : (g₂ : E) * ((hE⁻¹ : Eˣ) : E) = -1 := hum1
          simp only [Units.val_neg]; linear_combination (hE : E) * hu' - (g₂ : E) * hinv_h
      rcases hbr₁ with ⟨hγ₁_pm, hq₁⟩ | ⟨hu₁_pm, hq₁⟩ <;>
        rcases hbr₂ with ⟨hγ₂_pm, hq₂⟩ | ⟨hu₂_pm, hq₂⟩
      · -- Both in Branch 1:
        set θ₁ : Eˣ := γ₁ ^ ((p ^ k + 1) / 2)
        set θ₂ : Eˣ := γ₂ ^ ((p ^ k + 1) / 2)
        have h_pow_inj : ∀ u v : Eˣ, u ^ (p ^ m - 1) = 1 → v ^ (p ^ m - 1) = 1 →
            u ^ ((p ^ k + 1) / 2) = v ^ ((p ^ k + 1) / 2) → u = v := by
          intro u v hu hv huv
          have h1 : (u * v⁻¹) ^ ((p ^ k + 1) / 2) = 1 := by
            rw [mul_pow, inv_pow, huv, mul_inv_cancel]
          have h2 : (u * v⁻¹) ^ (p ^ m - 1) = 1 := by
            rw [mul_pow, inv_pow, hu, hv, inv_one, mul_one]
          have hg : (u * v⁻¹) ^ Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) = 1 := by
            rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
            exact ⟨orderOf_dvd_iff_pow_eq_one.mpr h1, orderOf_dvd_iff_pow_eq_one.mpr h2⟩
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop_half_k, pow_one] at hg
          exact mul_inv_eq_one.mp hg
        have hsum_rel : ((θ₁ : E) - (θ₂ : E)) * ((θ₁ : E) * (θ₂ : E) - (hE : E) ^ 2) = 0 ∨
            ((θ₁ : E) + (θ₂ : E)) * ((θ₁ : E) * (θ₂ : E) + (hE : E) ^ 2) = 0 := by
          have hq1' := hq₁
          have hq2' := hq₂
          dsimp only at hq1' hq2'
          have hmap_neg1 : Units.map (algebraMap K E).toMonoidHom (-1) = -1 :=
            Units.ext (by simp)
          rcases heta_pm (Units.mk0 a₁ ha₁0) with he1 | he1 <;>
            rcases heta_pm (Units.mk0 a₂ ha₂0) with he2 | he2
          · dsimp only [eta] at he1 he2
            rw [he1, mul_one] at hq1'; rw [he2, mul_one] at hq2'
            left; linear_combination (θ₂ : E) * hq1' - (θ₁ : E) * hq2'
          · dsimp only [eta] at he1 he2
            rw [he1, mul_one] at hq1'
            rw [he2, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq2'
            right; linear_combination (θ₂ : E) * hq1' + (θ₁ : E) * hq2'
          · dsimp only [eta] at he1 he2
            rw [he1, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq1'
            rw [he2, mul_one] at hq2'
            right; linear_combination (θ₂ : E) * hq1' + (θ₁ : E) * hq2'
          · dsimp only [eta] at he1 he2
            rw [he1, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq1'
            rw [he2, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq2'
            left; linear_combination (θ₂ : E) * hq1' - (θ₁ : E) * hq2'
        rcases hsum_rel with hpos | hneg
        · apply h_same_gamma
          rcases mul_eq_zero.mp hpos with h | h
          · left; exact h_pow_inj γ₂ γ₁ hγ₂_pm hγ₁_pm (Units.ext (sub_eq_zero.mp h).symm)
          · right
            have hθ : θ₂ = hE ^ 2 * θ₁⁻¹ := by
              apply Units.ext; apply mul_left_cancel₀ θ₁.ne_zero
              have hinv : (θ₁ : E) * ((θ₁⁻¹ : Eˣ) : E) = 1 := Units.mul_inv θ₁
              have h' := sub_eq_zero.mp h
              simp only [Units.val_mul, Units.val_pow_eq_pow_val]
              linear_combination h' - (hE : E) ^ 2 * hinv
            apply h_pow_inj γ₂ (hE ^ 2 * γ₁⁻¹) hγ₂_pm
              (by rw [mul_pow, inv_pow, ← pow_mul, mul_comm 2, pow_mul, hγ₁_pm, inv_one,
                mul_one, ← map_pow, ← hK, units_pow_natCard_sub_one_eq_one, map_one, one_pow])
            dsimp only [θ₂, θ₁] at hθ
            conv_rhs =>
              rw [mul_pow, inv_pow, ← pow_mul, hk_mul, pow_succ hE (p ^ k), hE_pk, ← sq]
            exact hθ
        · exfalso; apply h_neg_gamma_contra
          rcases mul_eq_zero.mp hneg with h | h
          · left; apply h_pow_inj γ₂ (-γ₁) hγ₂_pm
              (by rw [neg_pow, (even_iff_two_dvd.mpr ⟨(p ^ m - 1) / 2, hm_sub_mul.symm⟩ :
                Even (p ^ m - 1)).neg_one_pow, one_mul, hγ₁_pm])
            dsimp only [θ₁, θ₂] at h
            rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
            exact Units.ext (by
              simp only [Units.val_pow_eq_pow_val, Units.val_neg, neg_pow,
                hodd_half_k.neg_one_pow, neg_one_mul]
              linear_combination h)
          · right
            have hθ : θ₂ = -hE ^ 2 * θ₁⁻¹ := by
              apply Units.ext; apply mul_left_cancel₀ θ₁.ne_zero
              have hinv : (θ₁ : E) * ((θ₁⁻¹ : Eˣ) : E) = 1 := Units.mul_inv θ₁
              have h' := add_eq_zero_iff_eq_neg.mp h
              simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
              linear_combination h' + (hE : E) ^ 2 * hinv
            apply h_pow_inj γ₂ (-hE ^ 2 * γ₁⁻¹) hγ₂_pm
              (by rw [mul_pow, inv_pow, neg_pow,
                (even_iff_two_dvd.mpr ⟨(p ^ m - 1) / 2, hm_sub_mul.symm⟩ :
                  Even (p ^ m - 1)).neg_one_pow, one_mul, ← pow_mul, mul_comm 2, pow_mul,
                hγ₁_pm, inv_one, mul_one, ← map_pow, ← hK, units_pow_natCard_sub_one_eq_one,
                map_one, one_pow])
            dsimp only [θ₂, θ₁] at hθ
            apply Units.ext
            rw [hθ]
            simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val,
              Units.val_inv_eq_inv_val]
            rw [mul_pow, inv_pow, neg_pow, hodd_half_k.neg_one_pow, neg_one_mul, ← pow_mul,
              hk_mul, pow_succ ((hE : E)) (p ^ k),
              show (hE : E) ^ (p ^ k) = (hE : E) by
                simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hE_pk, ← sq]
      · -- Branch 1 vs Branch 2:
        exact False.elim (h_cross γ₁ γ₂ a₁ a₂ ha₁0 ha₂0 hγ₂h hγ₂nh hγ₁_pm hq₁ hu₂_pm hq₂)
      · -- Branch 2 vs Branch 1:
        exact False.elim (h_cross γ₂ γ₁ a₂ a₁ ha₂0 ha₁0 hγ₁h hγ₁nh hγ₂_pm hq₂ hu₁_pm hq₁)
      · -- Both in Branch 2:
        set u₁ : Eˣ := γ₁ * hE⁻¹
        set u₂ : Eˣ := γ₂ * hE⁻¹
        set δ₁ : Eˣ := u₁ ^ ((p ^ k - 1) / 2)
        set δ₂ : Eˣ := u₂ ^ ((p ^ k - 1) / 2)
        have hsum_rel : ((δ₁ : E) - (δ₂ : E)) * ((δ₁ : E) * (δ₂ : E) - 1) = 0 ∨
            ((δ₁ : E) + (δ₂ : E)) * ((δ₁ : E) * (δ₂ : E) + 1) = 0 := by
          have hq1' := hq₁
          have hq2' := hq₂
          dsimp only at hq1' hq2'
          have hmap_neg1 : Units.map (algebraMap K E).toMonoidHom (-1) = -1 :=
            Units.ext (by simp)
          rcases heta_pm (Units.mk0 a₁ ha₁0) with he1 | he1 <;>
            rcases heta_pm (Units.mk0 a₂ ha₂0) with he2 | he2
          · dsimp only [eta] at he1 he2
            rw [he1, mul_one] at hq1'; rw [he2, mul_one] at hq2'
            left; linear_combination (δ₂ : E) * hq1' - (δ₁ : E) * hq2'
          · dsimp only [eta] at he1 he2
            rw [he1, mul_one] at hq1'
            rw [he2, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq2'
            right; linear_combination (δ₂ : E) * hq1' + (δ₁ : E) * hq2'
          · dsimp only [eta] at he1 he2
            rw [he1, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq1'
            rw [he2, mul_one] at hq2'
            right; linear_combination (δ₂ : E) * hq1' + (δ₁ : E) * hq2'
          · dsimp only [eta] at he1 he2
            rw [he1, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq1'
            rw [he2, map_mul, hmap_neg1, mul_neg, mul_one, Units.val_neg, mul_neg,
              neg_mul] at hq2'
            left; linear_combination (δ₂ : E) * hq1' - (δ₁ : E) * hq2'
        have hev_half_k : Even ((p ^ k - 1) / 2) := by
          have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
          refine ⟨(p ^ k - 1) / 4, by omega⟩
        have h_u_rel : ∀ v : Eˣ, v ^ (p ^ m + 1) = 1 →
            v ^ ((p ^ k - 1) / 2) = 1 → v = 1 ∨ v = -1 := by
          intro v hv_pm hv_half
          have hv2 : v ^ 2 = 1 := by
            have hpow : v ^ Nat.gcd ((p ^ k - 1) / 2) (p ^ m + 1) = 1 := by
              rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
              exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hv_half, orderOf_dvd_iff_pow_eq_one.mpr hv_pm⟩
            rwa [hgcd_sub_half] at hpow
          have hv2_val : (v : E) ^ 2 = 1 := by
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hv2
          rcases sq_eq_one_iff.mp hv2_val with h1 | hm1
          · exact Or.inl (Units.ext h1)
          · exact Or.inr (Units.ext hm1)
        rcases hsum_rel with hpos | hneg
        · have hδ_eq : δ₂ = δ₁ ∨ δ₂ = δ₁⁻¹ := by
            rcases mul_eq_zero.mp hpos with h | h
            · exact Or.inl (Units.ext (sub_eq_zero.mp h).symm)
            · exact Or.inr (Units.ext (mul_left_cancel₀ δ₁.ne_zero
                (by rw [Units.mul_inv]; linear_combination h)))
          have hu_pm_or_neg : u₂ = u₁ ∨ u₂ = -u₁ ∨ u₂ = u₁⁻¹ ∨ u₂ = -u₁⁻¹ := by
            rcases hδ_eq with h | h
            · dsimp only [δ₂, δ₁] at h
              rcases h_u_rel (u₂ * u₁⁻¹)
                (by rw [mul_pow, inv_pow, hu₂_pm, hu₁_pm, inv_one, mul_one])
                (by rw [mul_pow, inv_pow, h, mul_inv_cancel]) with h1 | hm1
              · exact Or.inl (mul_inv_eq_one.mp h1)
              · right; left; apply Units.ext
                have hinv : (u₁ : E) * ((u₁⁻¹ : Eˣ) : E) = 1 := Units.mul_inv u₁
                have hm1' : (u₂ : E) * ((u₁⁻¹ : Eˣ) : E) = -1 := by
                  simpa [Units.val_mul] using congrArg Units.val hm1
                simp only [Units.val_neg]; linear_combination (u₁ : E) * hm1' - (u₂ : E) * hinv
            · dsimp only [δ₂, δ₁] at h
              rcases h_u_rel (u₂ * u₁)
                (by rw [mul_pow, hu₂_pm, hu₁_pm, mul_one])
                (by rw [mul_pow, h, inv_mul_cancel]) with h1 | hm1
              · right; right; left; exact mul_eq_one_iff_eq_inv.mp h1
              · right; right; right; apply Units.ext
                have hinv : (u₁ : E) * ((u₁⁻¹ : Eˣ) : E) = 1 := Units.mul_inv u₁
                have hm1' : (u₂ : E) * (u₁ : E) = -1 := by
                  simpa [Units.val_mul] using congrArg Units.val hm1
                simp only [Units.val_neg]
                linear_combination ((u₁⁻¹ : Eˣ) : E) * hm1' - (u₂ : E) * hinv
          rcases hu_pm_or_neg with h | h | h | h
          · apply h_same_gamma; left
            calc γ₂ = u₂ * hE := (inv_mul_cancel_right γ₂ hE).symm
              _ = u₁ * hE := by rw [h]
              _ = γ₁ := inv_mul_cancel_right γ₁ hE
          · exfalso; apply h_neg_gamma_contra; left
            calc γ₂ = u₂ * hE := (inv_mul_cancel_right γ₂ hE).symm
              _ = (-u₁) * hE := by rw [h]
              _ = -(u₁ * hE) := neg_mul u₁ hE
              _ = -γ₁ := by rw [inv_mul_cancel_right γ₁ hE]
          · apply h_same_gamma; right
            calc γ₂ = u₂ * hE := (inv_mul_cancel_right γ₂ hE).symm
              _ = u₁⁻¹ * hE := by rw [h]
              _ = hE ^ 2 * γ₁⁻¹ := by
                  dsimp only [u₁]
                  rw [mul_inv_rev, inv_inv, mul_right_comm, ← sq]
          · exfalso; apply h_neg_gamma_contra; right
            calc γ₂ = u₂ * hE := (inv_mul_cancel_right γ₂ hE).symm
              _ = (-u₁⁻¹) * hE := by rw [h]
              _ = -hE ^ 2 * γ₁⁻¹ := by
                  dsimp only [u₁]
                  rw [mul_inv_rev, inv_inv, neg_mul, mul_right_comm, ← sq, neg_mul]
        · -- `δ₂ = -δ₁` or `δ₂ = -δ₁⁻¹`: impossible since `(p ^ k - 1) / 2` is even!
          exfalso
          have hδ_neg : δ₂ = -δ₁ ∨ δ₂ = -δ₁⁻¹ := by
            rcases mul_eq_zero.mp hneg with h | h
            · exact Or.inl (Units.ext (by simp only [Units.val_neg]; linear_combination h))
            · exact Or.inr (Units.ext (mul_left_cancel₀ δ₁.ne_zero (by
                have hinv : (δ₁ : E) * ((δ₁⁻¹ : Eˣ) : E) = 1 := Units.mul_inv δ₁
                simp only [Units.val_neg]
                linear_combination h + hinv)))
          have hm2_pos : 0 < m * 2 := by positivity
          have hhk : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
            have hk' : p ^ k % 4 = 1 := hk1; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
          rcases hδ_neg with h | h
          · have hδ_prod : δ₂ * δ₁⁻¹ = -1 := by rw [h, neg_mul, mul_inv_cancel]
            have hsq1 : ((u₂ * u₁⁻¹) ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
              rw [mul_pow, inv_pow]; change (δ₂ * δ₁⁻¹) ^ 2 = 1; rw [hδ_prod]; norm_num
            have hpk1 : (u₂ * u₁⁻¹) ^ (p ^ k - 1) = 1 := by
              rw [← hhk, mul_comm 2, pow_mul]; exact hsq1
            have h2 : (u₂ * u₁⁻¹) ^ 2 = 1 := by
              have hgcd_u := gcd_pow_sub_one_pow_add_one_of_eq_val hp hp2 hk hm hv hm1
              have hpow : (u₂ * u₁⁻¹) ^ Nat.gcd (p ^ k - 1) (p ^ m + 1) = 1 := by
                rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
                exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hpk1, orderOf_dvd_iff_pow_eq_one.mpr
                  (by rw [mul_pow, inv_pow, hu₂_pm, hu₁_pm, inv_one, mul_one])⟩
              rwa [hgcd_u] at hpow
            have hhalf1 : (u₂ * u₁⁻¹) ^ ((p ^ k - 1) / 2) = 1 := by
              rcases hev_half_k with ⟨r, hr⟩
              conv_lhs => rw [hr, ← two_mul, pow_mul]
              rw [h2, one_pow]
            rw [mul_pow, inv_pow] at hhalf1; change δ₂ * δ₁⁻¹ = 1 at hhalf1
            rw [hδ_prod] at hhalf1
            exact neg_one_ne_one_of_odd_prime hp hp2 hm2_pos hcardE (congrArg Units.val hhalf1)
          · have hδ_prod : δ₂ * δ₁ = -1 := by rw [h, neg_mul, inv_mul_cancel]
            have hsq1 : ((u₂ * u₁) ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
              rw [mul_pow]; change (δ₂ * δ₁) ^ 2 = 1; rw [hδ_prod]; norm_num
            have hpk1 : (u₂ * u₁) ^ (p ^ k - 1) = 1 := by
              rw [← hhk, mul_comm 2, pow_mul]; exact hsq1
            have h2 : (u₂ * u₁) ^ 2 = 1 := by
              have hgcd_u := gcd_pow_sub_one_pow_add_one_of_eq_val hp hp2 hk hm hv hm1
              have hpow : (u₂ * u₁) ^ Nat.gcd (p ^ k - 1) (p ^ m + 1) = 1 := by
                rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
                exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hpk1, orderOf_dvd_iff_pow_eq_one.mpr
                  (by rw [mul_pow, hu₂_pm, hu₁_pm, mul_one])⟩
              rwa [hgcd_u] at hpow
            have hhalf1 : (u₂ * u₁) ^ ((p ^ k - 1) / 2) = 1 := by
              rcases hev_half_k with ⟨r, hr⟩
              conv_lhs => rw [hr, ← two_mul, pow_mul]
              rw [h2, one_pow]
            rw [mul_pow] at hhalf1; change δ₂ * δ₁ = 1 at hhalf1
            rw [hδ_prod] at hhalf1
            exact neg_one_ne_one_of_odd_prime hp hp2 hm2_pos hcardE (congrArg Units.val hhalf1)

/-- Concrete instances of Theorem 18 for $c = -1$ and $k = 1$:
$(p, m, d) \in \{(5, 5, 3645), (13, 3, 157), (17, 3, 273)\}$. -/
theorem oddChar_one_mod_four_examples :
    (∀ {K : Type*} [Field K] [Finite K], Nat.card K = 5 ^ 5 →
      IsPcN K (-1) (fun x ↦ x ^ 3645)) ∧
    (∀ {K : Type*} [Field K] [Finite K], Nat.card K = 13 ^ 3 →
      IsPcN K (-1) (fun x ↦ x ^ 157)) ∧
    (∀ {K : Type*} [Field K] [Finite K], Nat.card K = 17 ^ 3 →
      IsPcN K (-1) (fun x ↦ x ^ 273)) := by
  have hv_zero : ∀ {n : ℕ}, n ≠ 0 → ¬ 2 ∣ n → padicValNat 2 n = 0 := by
    intro n hn0 hndvd
    by_contra hne
    have hpos : 1 ≤ padicValNat 2 n := Nat.one_le_iff_ne_zero.mpr hne
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hn0, pow_one] at hpos
    exact hndvd hpos
  have hv15 : padicValNat 2 1 = padicValNat 2 5 := by
    rw [hv_zero (by decide) (by decide), hv_zero (by decide) (by decide)]
  have hv13 : padicValNat 2 1 = padicValNat 2 3 := by
    rw [hv_zero (by decide) (by decide), hv_zero (by decide) (by decide)]
  exact ⟨fun hK ↦ oddChar_one_mod_four_isPcN (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK hv15 (by decide) (by decide),
    fun hK ↦ oddChar_one_mod_four_isPcN (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK hv13 (by decide) (by decide),
    fun hK ↦ oddChar_one_mod_four_isPcN (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK hv13 (by decide) (by decide)⟩

end OneModFour

end Papers.arxiv_2104_12942

