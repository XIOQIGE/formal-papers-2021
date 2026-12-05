module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lampel, Alex Alvarado, Frans M. J.
   Willems, "Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach",
   arXiv:2106.12828 (v1), https://arxiv.org/abs/2106.12828, DOI:
   https://doi.org/10.3390/e24121704. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12828.Defs

/-!
# Discrete Zak Transform Relations, Janssen Identities, and Signal Properties

Formalization of Section 2.1, Example 1 (`ex:DZT`), Janssen's Zak–DFT relations (`eq:Janssen`,
`eq:Janssen2`, Appendix A), the inverse DZT–DFT formula (`eq:IDZTfreq`, Appendix B), and the
shift, modulation (`eq:modProp`, Appendix D), and shifted-DZT (`ex:shift`) properties of
`arXiv:2106.12828v1`.

## Main declarations

* `idzt_time_of_lt`, `dzt_of_support_lt`, `norm_dzt_of_support_lt`, `exDztGaussianSeq`:
  local IDZT inversion on one period and Example 1 (`ex:DZT`, `fig:DZTex`).
* `dzt_eq_sum_dft`, `dzt_eq_exp_mul_dzt_dft`, `dft_eq_sum_dzt`: Janssen's Zak–DFT relations
  and the inverse DZT–DFT formula (Appendices A–B).
* `dzt_shift`, `dzt_shift_mul_left`, `dzt_mul`, `dzt_shift_mod`, `exShift_piecewise`:
  shift, modulation (Appendix D), and Example 3 (`ex:shift`) properties.

## Source correspondence

* `DZT.tex`: `ex:DZT` (`eq:piecewise`, `eq:DZT_ex`, `fig:DZTex`), `eq:Janssen`, `eq:Janssen2`,
  `eq:IDZTfreq`, `eq:dzt_shift`, `eq:shiftL`, `eq:modProp`, `ex:shift`.
* `Appendices/appendix_DFT_Zak.tex`, `Appendices/appendix_inv_DZT.tex`,
  `Appendices/appendix_mod.tex`.

## Formalization Notes

* `DZT.tex:109` (`eq:IDZTfreq`) omits `j` and `appendix_inv_DZT.tex:3,7,11` omit `2π`.
* `DZT.tex:211` (`eq:shiftL`) writes `m` instead of `l` for shift `m = l L`.
-/

public section

open scoped BigOperators ComplexConjugate Real

namespace Papers.arxiv_2106_12828

private lemma mul_exp_mul_exp (a x y : ℂ) :
    a * Complex.exp x * Complex.exp y = a * Complex.exp (x + y) := by
  rw [mul_assoc, ← Complex.exp_add]

private lemma eq_of_dvd_sub {M : ℤ} (hM : 0 < M) {a b : ℤ} (ha0 : 0 ≤ a) (haM : a < M)
    (hb0 : 0 ≤ b) (hbM : b < M) (hd : M ∣ a - b) : a = b := by
  obtain ⟨q, hq⟩ := hd
  by_contra hne
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; simp only [mul_zero] at hq; exact hne (sub_eq_zero.mp hq)
  rcases Int.lt_or_lt_of_ne hq0 with hneg | hpos
  · have hq1 : q ≤ -1 := by omega
    nlinarith
  · have hq1 : 1 ≤ q := by omega
    nlinarith

section CompactSupportAndJanssen

/-- For `0 ≤ l < K`, `idzt_time` recovers `x (n + l * L)` without requiring periodicity of `x`
(`DZT.tex:140`, `eq:IDZT2` restricted to one period). -/
theorem idzt_time_of_lt {L K : ℕ} [NeZero K] (x : ℤ → ℂ) (n : ℤ) {l₀ : ℕ} (hl₀ : l₀ < K) :
    x (n + (l₀ : ℤ) * (L : ℤ)) = (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
      dzt L K x n k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₀ : ℂ) / (K : ℂ)) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hsq : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K),
      Complex.ofReal_natCast]
  simp only [dzt_apply]
  have hswap :
      (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
        ((Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, x (n + (l : ℤ) * (L : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (l : ℂ) / (K : ℂ)))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₀ : ℂ) / (K : ℂ)) =
      (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, x (n + (l : ℤ) * (L : ℤ)) *
        ∑ k ∈ Finset.range K,
          Complex.exp (-(2 * Real.pi * Complex.I * (((l : ℤ) - (l₀ : ℤ)) : ℂ) * (k : ℂ) /
            (K : ℂ))) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, hsq, mul_assoc]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_exp_mul_exp]
    congr 2; push_cast; ring
  rw [hswap]
  have hterm : ∀ l ∈ Finset.range K,
      x (n + (l : ℤ) * (L : ℤ)) *
        ∑ k ∈ Finset.range K,
          Complex.exp (-(2 * Real.pi * Complex.I * (((l : ℤ) - (l₀ : ℤ)) : ℂ) * (k : ℂ) /
            (K : ℂ))) =
        if l = l₀ then (K : ℂ) * x (n + (l₀ : ℤ) * (L : ℤ)) else 0 := by
    intro l hl
    have hl_lt : l < K := Finset.mem_range.mp hl
    have hsum := sum_exp_neg_two_pi_I_mul_div K ((l : ℤ) - (l₀ : ℤ))
    have hexp_eq :
        ∑ k ∈ Finset.range K,
          Complex.exp (-(2 * Real.pi * Complex.I * (((l : ℤ) - (l₀ : ℤ)) : ℂ) * (k : ℂ) /
            (K : ℂ))) =
        (K : ℂ) * periodicDelta K ((l : ℤ) - (l₀ : ℤ)) := by
      convert hsum using 2 with k
      congr 2; push_cast; ring
    rw [hexp_eq, periodicDelta_apply]
    have hdvd_iff : (K : ℤ) ∣ ((l : ℤ) - (l₀ : ℤ)) ↔ l = l₀ := by
      constructor
      · intro hd
        have hzeq := eq_of_dvd_sub hKpos (Int.natCast_nonneg l) (Int.ofNat_lt.mpr hl_lt)
          (Int.natCast_nonneg l₀) (Int.ofNat_lt.mpr hl₀) hd
        exact_mod_cast hzeq
      · intro heq; subst heq; simp
    by_cases heq : l = l₀
    · subst heq; simp [mul_comm]
    · simp [heq, hdvd_iff.not.mpr heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr hl₀, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

/-- Explicit DZT formula for Example 1 (`DZT.tex:41`, `eq:DZT_ex`):
if `g` is `KL`-periodic, agrees with `f` on `[0, L)`, and vanishes on `[L, KL)`, then
`Z_g^{(L,K)}[n,k] = exp(2π i k ⌊n/L⌋ / K) * (1/√K) * f[(n)_L]`. -/
theorem dzt_of_support_lt {L K : ℕ} [NeZero L] [NeZero K] {g f : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ))
    (hf : ∀ r : ℤ, 0 ≤ r → r < L → g r = f r)
    (hsupp : ∀ r : ℤ, (L : ℤ) ≤ r → r < (K * L : ℤ) → g r = 0) (n k : ℤ) :
    dzt L K g n k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((n / (L : ℤ) : ℤ) : ℂ) / (K : ℂ)) *
        ((Real.sqrt K : ℂ)⁻¹ * f (n % (L : ℤ))) := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hr0 : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n hLpos.ne'
  have hrL : n % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos n hLpos
  have hdecomp : n = n % (L : ℤ) + (n / (L : ℤ)) * (L : ℤ) := by
    linarith [Int.emod_add_mul_ediv n L]
  conv_lhs => rw [hdecomp]
  rw [dzt_quasiPeriodic_left hg (n % (L : ℤ)) k (n / (L : ℤ))]
  congr 1
  rw [dzt_apply]
  have hterm : ∀ l ∈ Finset.range K,
      g (n % (L : ℤ) + (l : ℤ) * (L : ℤ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) =
        if l = 0 then f (n % (L : ℤ)) else 0 := by
    intro l hl
    have hl_lt : l < K := Finset.mem_range.mp hl
    by_cases hl0 : l = 0
    · subst hl0
      simp [hf (n % (L : ℤ)) hr0 hrL]
    · have hlo : (L : ℤ) ≤ n % (L : ℤ) + (l : ℤ) * (L : ℤ) := by
        have h1l : (1 : ℤ) ≤ (l : ℤ) := by omega
        nlinarith
      have hhi : n % (L : ℤ) + (l : ℤ) * (L : ℤ) < (K * L : ℤ) := by
        have hl1 : (l : ℤ) + 1 ≤ (K : ℤ) := by omega
        nlinarith
      simp [hl0, hsupp _ hlo hhi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [NeZero.pos K]

/-- Magnitude invariance in `k` for sequences supported on `[0, L)` (`DZT.tex:44`). -/
theorem norm_dzt_of_support_lt {L K : ℕ} [NeZero L] [NeZero K] {g f : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ))
    (hf : ∀ r : ℤ, 0 ≤ r → r < L → g r = f r)
    (hsupp : ∀ r : ℤ, (L : ℤ) ≤ r → r < (K * L : ℤ) → g r = 0) (n k : ℤ) :
    ‖dzt L K g n k‖ = (Real.sqrt K)⁻¹ * ‖f (n % (L : ℤ))‖ := by
  rw [dzt_of_support_lt hg hf hsupp n k, norm_mul, norm_mul]
  have hexp1 :
      ‖Complex.exp (2 * ↑π * Complex.I * ↑k * ↑(n / ↑L) / ↑K)‖ = 1 := by
    rw [show 2 * ↑π * Complex.I * (k : ℂ) * ((n / (L : ℤ) : ℤ) : ℂ) / (K : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((n / (L : ℤ) : ℤ) : ℝ) / (K : ℝ) : ℝ) : ℂ) *
          Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp1, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K)]

/-- Gaussian pulse `f[n]` from Figure 1 (`DZT.tex:48`, `fig:DZTex`) extended `KL`-periodically. -/
noncomputable def exDztGaussianSeq (L K : ℕ) (σ : ℝ) (n : ℤ) : ℂ :=
  if (n % (K * L : ℤ)) < L then
    (Real.exp (-((((n % (K * L : ℤ) : ℤ) : ℝ) - (L : ℝ) / 2) / (σ * ((L : ℝ) / 2))) ^ 2 / 2) :
      ℂ)
  else 0

theorem exDztGaussianSeq_periodic (L K : ℕ) (σ : ℝ) :
    Function.Periodic (exDztGaussianSeq L K σ) (K * L : ℤ) := by
  intro n
  have hmod : (n + (K * L : ℤ)) % (K * L : ℤ) = n % (K * L : ℤ) :=
    Int.add_emod_right n (K * L : ℤ)
  rw [exDztGaussianSeq, exDztGaussianSeq, hmod]

theorem exDztGaussianSeq_dzt_eq {L K : ℕ} [NeZero L] [NeZero K] (σ : ℝ)
    {n : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (k : ℤ) :
    dzt L K (exDztGaussianSeq L K σ) n k =
      (Real.sqrt K : ℂ)⁻¹ *
        (Real.exp (-(((n : ℝ) - (L : ℝ) / 2) / (σ * ((L : ℝ) / 2))) ^ 2 / 2) : ℂ) := by
  let f : ℤ → ℂ := fun m ↦
    (Real.exp (-(((m : ℝ) - (L : ℝ) / 2) / (σ * ((L : ℝ) / 2))) ^ 2 / 2) : ℂ)
  have hf : ∀ r : ℤ, 0 ≤ r → r < L → exDztGaussianSeq L K σ r = f r := by
    intro r hr0 hrL
    have hrKL : r < (K * L : ℤ) := by nlinarith [NeZero.pos K]
    rw [exDztGaussianSeq, Int.emod_eq_of_lt hr0 hrKL]
    simp only [hrL, ↓reduceIte, f]
  have hsupp : ∀ r : ℤ, (L : ℤ) ≤ r → r < (K * L : ℤ) → exDztGaussianSeq L K σ r = 0 := by
    intro r hrL hrKL
    have hr0 : 0 ≤ r := le_trans (Int.natCast_nonneg L) hrL
    rw [exDztGaussianSeq, Int.emod_eq_of_lt hr0 hrKL]
    simp only [not_lt.mpr hrL, ↓reduceIte]
  rw [dzt_of_support_lt (exDztGaussianSeq_periodic L K σ) hf hsupp n k,
    Int.ediv_eq_zero_of_lt hn0 hnL, Int.emod_eq_of_lt hn0 hnL]
  simp [f]

/-- Janssen's Zak–DFT relation (`DZT.tex:94`, `eq:Janssen`, Appendix A):
`Z_x^{(L,K)}[n,k] = (1/√L) ∑_{l=0}^{L-1} X[k + lK] exp(2π i (k + lK) n / (KL))`. -/
theorem dzt_eq_sum_dft {L K : ℕ} [NeZero L] [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (n k : ℤ) :
    dzt L K x n k = (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
      dft (K * L) x (k + l * K) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) * (n : ℂ) /
          ((K * L : ℕ) : ℂ)) := by
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hKLpos : (0 : ℤ) < (K * L : ℕ) :=
    Int.natCast_pos.mpr (Nat.mul_pos (NeZero.pos K) (NeZero.pos L))
  have hneKL : NeZero (K * L) := ⟨Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne L)⟩
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hsqrt : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ =
      ((K : ℂ) * Real.sqrt L)⁻¹ := by
    have hsK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have hsq : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsK, Complex.ofReal_natCast]
    rw [Nat.cast_mul, Real.sqrt_mul hsK, Complex.ofReal_mul, ← mul_inv, ← mul_assoc, hsq]
  have hidft : ∀ l ∈ Finset.range K,
      x (n + (l : ℤ) * (L : ℤ)) = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ k' ∈ Finset.range (K * L),
        dft (K * L) x k' * Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) *
          ((n + (l : ℤ) * (L : ℤ) : ℤ) : ℂ) / ((K * L : ℕ) : ℂ)) := by
    intro l _
    have hx' : Function.Periodic x ((K * L : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hx
    simpa [idft_apply] using idft_from_dzt hx' (n + (l : ℤ) * (L : ℤ))
  calc dzt L K x n k
      = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
          ((Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ k' ∈ Finset.range (K * L),
            dft (K * L) x k' * Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) *
              ((n + (l : ℤ) * (L : ℤ) : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by
          rw [dzt_apply]; congr 1
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [hidft l hl]
    _ = ((K : ℂ) * Real.sqrt L)⁻¹ * ∑ k' ∈ Finset.range (K * L),
          dft (K * L) x k' *
            Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ)) *
            ∑ l ∈ Finset.range K,
              Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                (K : ℂ))) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, hsqrt, mul_assoc]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_exp_mul_exp]
          conv_rhs => rw [← Complex.exp_add]
          have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
          congr 2; push_cast; field_simp [hK, hL]; ring
    _ = (Real.sqrt L : ℂ)⁻¹ * ∑ k' ∈ Finset.range (K * L),
          (if (K : ℤ) ∣ (k - (k' : ℤ)) then
            dft (K * L) x k' *
              Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ))
          else 0) := by
          rw [mul_inv, mul_comm ((K : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [sum_exp_neg_two_pi_I_mul_div K (k - (k' : ℤ)), periodicDelta_apply]
          split_ifs with hdiv
          · rw [mul_one, mul_left_comm, inv_mul_cancel₀ hK, mul_one]
          · simp
    _ = (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
          dft (K * L) x (k + l * K) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) * (n : ℂ) /
              ((K * L : ℕ) : ℂ)) := by
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun k' _ ↦ (((k' : ℤ) - k) % (K * L : ℕ) / K).toNat)
            ?_ ?_ ?_ ?_
          · intro k' hk'
            rw [Finset.mem_filter, Finset.mem_range] at hk'
            rw [Finset.mem_range]
            have h0 : 0 ≤ ((k' : ℤ) - k) % ((K * L : ℕ) : ℤ) :=
              Int.emod_nonneg _ hKLpos.ne'
            have hlt : ((k' : ℤ) - k) % ((K * L : ℕ) : ℤ) < ((K * L : ℕ) : ℤ) :=
              Int.emod_lt_of_pos _ hKLpos
            have hdiv_nonneg : 0 ≤ ((k' : ℤ) - k) % ((K * L : ℕ) : ℤ) / (K : ℤ) :=
              Int.ediv_nonneg h0 hKpos.le
            have hdiv_lt : ((k' : ℤ) - k) % ((K * L : ℕ) : ℤ) / (K : ℤ) < (L : ℤ) := by
              rw [Int.ediv_lt_iff_lt_mul hKpos]
              simpa [Nat.cast_mul, mul_comm] using hlt
            omega
          · intro k₁ hk₁ k₂ hk₂ heq
            rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
            have hd₁ : (K : ℤ) ∣ (((k₁ : ℤ) - k) % ((K * L : ℕ) : ℤ)) := by
              have hmod : ((k₁ : ℤ) - k) % ((K * L : ℕ) : ℤ) =
                  ((k₁ : ℤ) - k) - ((K * L : ℕ) : ℤ) *
                    (((k₁ : ℤ) - k) / ((K * L : ℕ) : ℤ)) := by
                linarith [Int.emod_add_mul_ediv ((k₁ : ℤ) - k) ((K * L : ℕ) : ℤ)]
              rw [hmod]
              refine dvd_sub (dvd_neg.mp (by simpa [neg_sub] using hk₁.2)) ?_
              exact ⟨(L : ℤ) * (((k₁ : ℤ) - k) / ((K * L : ℕ) : ℤ)), by push_cast; ring⟩
            have hd₂ : (K : ℤ) ∣ (((k₂ : ℤ) - k) % ((K * L : ℕ) : ℤ)) := by
              have hmod : ((k₂ : ℤ) - k) % ((K * L : ℕ) : ℤ) =
                  ((k₂ : ℤ) - k) - ((K * L : ℕ) : ℤ) *
                    (((k₂ : ℤ) - k) / ((K * L : ℕ) : ℤ)) := by
                linarith [Int.emod_add_mul_ediv ((k₂ : ℤ) - k) ((K * L : ℕ) : ℤ)]
              rw [hmod]
              refine dvd_sub (dvd_neg.mp (by simpa [neg_sub] using hk₂.2)) ?_
              exact ⟨(L : ℤ) * (((k₂ : ℤ) - k) / ((K * L : ℕ) : ℤ)), by push_cast; ring⟩
            have h01 : 0 ≤ ((k₁ : ℤ) - k) % ((K * L : ℕ) : ℤ) / (K : ℤ) :=
              Int.ediv_nonneg (Int.emod_nonneg _ hKLpos.ne') hKpos.le
            have h02 : 0 ≤ ((k₂ : ℤ) - k) % ((K * L : ℕ) : ℤ) / (K : ℤ) :=
              Int.ediv_nonneg (Int.emod_nonneg _ hKLpos.ne') hKpos.le
            have hq : ((k₁ : ℤ) - k) % ((K * L : ℕ) : ℤ) / (K : ℤ) =
                ((k₂ : ℤ) - k) % ((K * L : ℕ) : ℤ) / (K : ℤ) := by omega
            have hm12 : ((k₁ : ℤ) - k) % ((K * L : ℕ) : ℤ) =
                ((k₂ : ℤ) - k) % ((K * L : ℕ) : ℤ) := by
              obtain ⟨q₁, hq₁⟩ := hd₁
              obtain ⟨q₂, hq₂⟩ := hd₂
              rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ hKpos.ne',
                Int.mul_ediv_cancel_left _ hKpos.ne'] at hq
              rw [hq₁, hq₂, hq]
            have hz : (((k₁ : ℤ) - k : ℤ) : ZMod (K * L)) =
                (((k₂ : ℤ) - k : ℤ) : ZMod (K * L)) :=
              (ZMod.intCast_eq_intCast_iff _ _ (K * L)).mpr hm12
            have hz' : (k₁ : ZMod (K * L)) = (k₂ : ZMod (K * L)) := by
              simpa [sub_left_inj] using hz
            have hval := congrArg ZMod.val hz'
            rwa [ZMod.val_natCast_of_lt hk₁.1, ZMod.val_natCast_of_lt hk₂.1] at hval
          · intro l hl
            rw [Finset.mem_range] at hl
            refine ⟨((k + (l : ℤ) * (K : ℤ)) % ((K * L : ℕ) : ℤ)).toNat, ?_, ?_⟩
            · have h0 : 0 ≤ (k + (l : ℤ) * (K : ℤ)) % ((K * L : ℕ) : ℤ) :=
                Int.emod_nonneg _ hKLpos.ne'
              have hlt : (k + (l : ℤ) * (K : ℤ)) % ((K * L : ℕ) : ℤ) < ((K * L : ℕ) : ℤ) :=
                Int.emod_lt_of_pos _ hKLpos
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              rw [Int.toNat_of_nonneg h0]
              have hq : (k + (l : ℤ) * (K : ℤ)) % ((K * L : ℕ) : ℤ) =
                  k + (l : ℤ) * (K : ℤ) - ((K * L : ℕ) : ℤ) *
                    ((k + (l : ℤ) * (K : ℤ)) / ((K * L : ℕ) : ℤ)) := by
                linarith [Int.emod_add_mul_ediv (k + (l : ℤ) * (K : ℤ)) ((K * L : ℕ) : ℤ)]
              have hsub : k - ((k + (l : ℤ) * (K : ℤ)) % ((K * L : ℕ) : ℤ)) =
                  (K : ℤ) * ((L : ℤ) * ((k + (l : ℤ) * (K : ℤ)) / ((K * L : ℕ) : ℤ)) -
                    (l : ℤ)) := by
                rw [hq]; push_cast; ring
              exact ⟨_, hsub⟩
            · have h0 : 0 ≤ (k + (l : ℤ) * (K : ℤ)) % ((K * L : ℕ) : ℤ) :=
                Int.emod_nonneg _ hKLpos.ne'
              have hlt_l : (l : ℤ) * (K : ℤ) < ((K * L : ℕ) : ℤ) := by
                push_cast; nlinarith [Int.ofNat_lt.mpr hl]
              rw [Int.toNat_of_nonneg h0, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
                show k + (l : ℤ) * (K : ℤ) - k = (l : ℤ) * (K : ℤ) by ring,
                Int.emod_eq_of_lt (mul_nonneg (Int.natCast_nonneg l) hKpos.le) hlt_l,
                Int.mul_ediv_cancel _ hKpos.ne', Int.toNat_natCast]
          · intro k' hk'
            rw [Finset.mem_filter, Finset.mem_range] at hk'
            set r : ℤ := ((k' : ℤ) - k) % ((K * L : ℕ) : ℤ)
            have hr0 : 0 ≤ r := Int.emod_nonneg _ hKLpos.ne'
            have hKdr : (K : ℤ) ∣ r := by
              have hmod : r = ((k' : ℤ) - k) - ((K * L : ℕ) : ℤ) *
                  (((k' : ℤ) - k) / ((K * L : ℕ) : ℤ)) := by
                linarith [Int.emod_add_mul_ediv ((k' : ℤ) - k) ((K * L : ℕ) : ℤ)]
              rw [hmod]
              refine dvd_sub (dvd_neg.mp (by simpa [neg_sub] using hk'.2)) ?_
              exact ⟨(L : ℤ) * (((k' : ℤ) - k) / ((K * L : ℕ) : ℤ)), by push_cast; ring⟩
            have hq0 : 0 ≤ r / (K : ℤ) := Int.ediv_nonneg hr0 hKpos.le
            have hr_eq : ((r / (K : ℤ)).toNat : ℤ) * (K : ℤ) = r := by
              rw [Int.toNat_of_nonneg hq0]
              exact Int.ediv_mul_cancel hKdr
            set q : ℤ := ((k' : ℤ) - k) / ((K * L : ℕ) : ℤ)
            have hshift : k + ((r / (K : ℤ)).toNat : ℤ) * (K : ℤ) =
                (k' : ℤ) - q * ((K * L : ℕ) : ℤ) := by
              have hmod : r + q * ((K * L : ℕ) : ℤ) = (k' : ℤ) - k := by
                dsimp only [r, q]
                have h := Int.emod_add_mul_ediv ((k' : ℤ) - k) ((K * L : ℕ) : ℤ)
                rwa [mul_comm (((k' : ℤ) - k) / ((K * L : ℕ) : ℤ))]
              linarith
            rw [hshift]
            have hdft_per : dft (K * L) x ((k' : ℤ) - q * ((K * L : ℕ) : ℤ)) =
                dft (K * L) x (k' : ℤ) := by
              have h := dft_periodic (K * L) x ((k' : ℤ) - q * ((K * L : ℕ) : ℤ)) q
              simpa [sub_add_cancel] using h.symm
            have hexp_per :
                Complex.exp (2 * Real.pi * Complex.I *
                    ((k : ℂ) + ((r / (K : ℤ)).toNat : ℂ) * (K : ℂ)) * (n : ℂ) /
                    ((K * L : ℕ) : ℂ)) =
                  Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (n : ℂ) /
                    ((K * L : ℕ) : ℂ)) := by
              have heq1 : (k : ℂ) + ((r / (K : ℤ)).toNat : ℂ) * (K : ℂ) =
                  ((k' : ℤ) - q * ((K * L : ℕ) : ℤ) : ℂ) := by
                exact_mod_cast hshift
              rw [heq1]
              have hadd := expPhase_add_mul_period (K * L) ((k' : ℤ) * n) (-q * n)
              rw [expPhase_def, expPhase_def] at hadd
              rw [show Complex.exp (2 * Real.pi * Complex.I *
                    ((k' : ℤ) - q * ((K * L : ℕ) : ℤ) : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ)) =
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((k' : ℤ) * n + -q * n * ((K * L : ℕ) : ℤ) : ℤ) : ℂ) /
                    ((K * L : ℕ) : ℂ)) by congr 1; push_cast; ring, hadd]
              congr 1; push_cast; ring
            rw [hdft_per, hexp_per]

/-- Alternate form of Janssen's Zak–DFT relation (`DZT.tex:103`, `eq:Janssen2`):
`Z_x^{(L,K)}[n,k] = exp(2π i n k / (KL)) * Z_X^{(K,L)}[k, -n]`. -/
theorem dzt_eq_exp_mul_dzt_dft {L K : ℕ} [NeZero L] [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (n k : ℤ) :
    dzt L K x n k =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((K * L : ℕ) : ℂ)) *
        dzt K L (dft (K * L) x) k (-n) := by
  rw [dzt_eq_sum_dft hx n k, dzt_apply]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2; push_cast
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp [hK, hL]

/-- Inverse DZT–DFT relation (`DZT.tex:109`, `eq:IDZTfreq`, Appendix B — repaired with
factor `2π i` in the exponent):
`X[k] = (1/√L) ∑_{n=0}^{L-1} Z_x^{(L,K)}[n,k] exp(-2π i k n / (KL))`. -/
theorem dft_eq_sum_dzt {L K : ℕ} [NeZero L] [NeZero K] (x : ℤ → ℂ) (k : ℤ) :
    dft (K * L) x k = (Real.sqrt L : ℂ)⁻¹ * ∑ n ∈ Finset.range L,
      dzt L K x n k *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ))) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hsK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hsK0 : (Real.sqrt K : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne'
  have hsqrt : (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ =
      (K : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt K : ℂ) := by
    have hsq : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsK, Complex.ofReal_natCast]
    rw [Nat.cast_mul, Real.sqrt_mul hsK, Complex.ofReal_mul]
    field_simp [hsK0]
    rw [sq, hsq]
  have hpart :
      ∑ m ∈ Finset.range (K * L), x (m : ℤ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / ((K * L : ℕ) : ℂ))) =
      ∑ l ∈ Finset.range K, ∑ n ∈ Finset.range L,
        x ((n : ℤ) + (l : ℤ) * (L : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
            ((n : ℂ) + (l : ℂ) * (L : ℂ)) / ((K * L : ℕ) : ℂ))) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun m _ ↦ (m / L, m % L)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt m (NeZero.pos L)⟩
    · intro m₁ _ m₂ _ heq
      have h1 : m₁ / L = m₂ / L := congrArg Prod.fst heq
      have h2 : m₁ % L = m₂ % L := congrArg Prod.snd heq
      rw [← Nat.div_add_mod m₁ L, ← Nat.div_add_mod m₂ L, h1, h2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨p.1 * L + p.2, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : p.1 + 1 ≤ K := hp.1
        nlinarith [hp.2]
      · simp [Nat.add_div_of_dvd_right (dvd_mul_left L p.1),
          Nat.mul_div_cancel _ (NeZero.pos L), Nat.mod_eq_of_lt hp.2,
          Nat.div_eq_of_lt hp.2]
    · intro m _
      have hdm : m % L + (m / L) * L = m := by linarith [Nat.div_add_mod m L]
      have hdmZ : ((m % L : ℕ) : ℤ) + ((m / L : ℕ) : ℤ) * (L : ℤ) = (m : ℤ) := by
        exact_mod_cast hdm
      have hdmC : ((m % L : ℕ) : ℂ) + ((m / L : ℕ) : ℂ) * (L : ℂ) = (m : ℂ) := by
        exact_mod_cast hdm
      rw [hdmZ, hdmC]
  rw [dft_apply, hpart]
  have hidzt : ∀ l ∈ Finset.range K, ∀ n ∈ Finset.range L,
      x ((n : ℤ) + (l : ℤ) * (L : ℤ)) = (Real.sqrt K : ℂ)⁻¹ * ∑ k' ∈ Finset.range K,
        dzt L K x n k' * Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (l : ℂ) / (K : ℂ)) :=
    fun l hl n _ ↦ idzt_time_of_lt x n (Finset.mem_range.mp hl)
  calc (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
        ∑ l ∈ Finset.range K, ∑ n ∈ Finset.range L,
          x ((n : ℤ) + (l : ℤ) * (L : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
              ((n : ℂ) + (l : ℂ) * (L : ℂ)) / ((K * L : ℕ) : ℂ)))
      = (K : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ *
          ∑ l ∈ Finset.range K, ∑ n ∈ Finset.range L, ∑ k' ∈ Finset.range K,
            dzt L K x n k' *
              Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (l : ℂ) / (K : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                ((n : ℂ) + (l : ℂ) * (L : ℂ)) / ((K * L : ℕ) : ℂ))) := by
          rw [hsqrt, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hidzt l hl n hn, mul_assoc, ← mul_assoc (Real.sqrt K : ℂ), mul_inv_cancel₀ hsK0,
            one_mul, Finset.sum_mul]
    _ = (K : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ *
          ∑ n ∈ Finset.range L, ∑ k' ∈ Finset.range K,
            dzt L K x n k' *
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) /
                ((K * L : ℕ) : ℂ))) *
              ∑ l ∈ Finset.range K,
                Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                  (K : ℂ))) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_exp_mul_exp, mul_exp_mul_exp]
          congr 2; push_cast
          have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
          field_simp [hK, hL]; ring
    _ = (Real.sqrt L : ℂ)⁻¹ * ∑ n ∈ Finset.range L,
          dzt L K x n k *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) /
              ((K * L : ℕ) : ℂ))) := by
          rw [mul_comm ((K : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have h0 : 0 ≤ k % (K : ℤ) := Int.emod_nonneg k hKpos.ne'
          have hlt : k % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos k hKpos
          have hkmod : (k % (K : ℤ)).toNat ∈ Finset.range K := by
            rw [Finset.mem_range]; omega
          have hterm : ∀ k' ∈ Finset.range K,
              dzt L K x n k' *
                Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) /
                  ((K * L : ℕ) : ℂ))) *
                ∑ l ∈ Finset.range K,
                  Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                    (K : ℂ))) =
                if k' = (k % (K : ℤ)).toNat then
                  (K : ℂ) * (dzt L K x n k *
                    Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) /
                      ((K * L : ℕ) : ℂ))))
                else 0 := by
            intro k' hk'
            have hk'_lt : k' < K := Finset.mem_range.mp hk'
            rw [sum_exp_neg_two_pi_I_mul_div K (k - (k' : ℤ)), periodicDelta_apply]
            have htoNat : ((k % (K : ℤ)).toNat : ℤ) = k % (K : ℤ) := Int.toNat_of_nonneg h0
            have hdiv_iff : (K : ℤ) ∣ (k - (k' : ℤ)) ↔ k' = (k % (K : ℤ)).toNat := by
              constructor
              · intro hd
                have hk_eq : k = (k % (K : ℤ)) + (k / (K : ℤ)) * (K : ℤ) := by
                  linarith [Int.emod_add_mul_ediv k K]
                have hd2 : (K : ℤ) ∣ ((k % (K : ℤ)) - (k' : ℤ)) := by
                  rw [show (k % (K : ℤ)) - (k' : ℤ) =
                      (k - (k' : ℤ)) - (k / (K : ℤ)) * (K : ℤ) by linarith]
                  exact dvd_sub hd (dvd_mul_left _ _)
                have heqZ := eq_of_dvd_sub hKpos h0 hlt (Int.natCast_nonneg k')
                  (Int.ofNat_lt.mpr hk'_lt) hd2
                omega
              · intro heq
                subst heq
                have hk_eq : k - ((k % (K : ℤ)).toNat : ℤ) = (k / (K : ℤ)) * (K : ℤ) := by
                  rw [htoNat]; linarith [Int.emod_add_mul_ediv k K]
                rw [hk_eq]
                exact dvd_mul_left _ _
            by_cases hkeq : k' = (k % (K : ℤ)).toNat
            · subst hkeq
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdiv_iff.mpr rfl) h),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              have hk_eq : k = (k % (K : ℤ)) + (k / (K : ℤ)) * (K : ℤ) := by
                linarith [Int.emod_add_mul_ediv k K]
              have hdzt_per : dzt L K x n (k % (K : ℤ)) = dzt L K x n k := by
                conv_rhs => rw [hk_eq]
                exact (dzt_periodic_right L K x n (k % (K : ℤ)) (k / (K : ℤ))).symm
              rw [htoNat, hdzt_per]; ring
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdiv_iff.mp h) hkeq),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hkeq)]
              simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp only [hkmod, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

end CompactSupportAndJanssen

section ShiftModulationProperties

/-- Time shift property of the DZT (`DZT.tex:206`, `eq:dzt_shift`):
if `y[n] = x[n - m]`, then `Z_y[n, k] = Z_x[n - m, k]`. -/
theorem dzt_shift (L K : ℕ) (x : ℤ → ℂ) (m n k : ℤ) :
    dzt L K (fun n' ↦ x (n' - m)) n k = dzt L K x (n - m) k := by
  simp only [dzt_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show n + (l : ℤ) * (L : ℤ) - m = (n - m) + (l : ℤ) * (L : ℤ) by ring]

/-- Shift by multiples of `L` (`DZT.tex:211`, `eq:shiftL` — repaired using `l` instead of
`m = lL`): `Z_{x(· - lL)}[n,k] = exp(-2π i k l / K) Z_x[n,k]`. -/
theorem dzt_shift_mul_left {L K : ℕ} [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (l n k : ℤ) :
    dzt L K (fun n' ↦ x (n' - l * L)) n k =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) *
        dzt L K x n k := by
  rw [dzt_shift, show n - l * (L : ℤ) = n + (-l) * (L : ℤ) by ring,
    dzt_quasiPeriodic_left hx n k (-l)]
  congr 2
  push_cast; ring

/-- Modulation property of the DZT (`DZT.tex:220`, `eq:modProp`, Appendix D):
`Z_{x·y}[n, k] = (1/√K) ∑_{l=0}^{K-1} Z_x[n, l] Z_y[n, k - l]`. -/
theorem dzt_mul (L K : ℕ) [NeZero K] (x y : ℤ → ℂ) (n k : ℤ) :
    dzt L K (fun n' ↦ x n' * y n') n k =
      (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
        dzt L K x n l * dzt L K y n (k - l) := by
  calc dzt L K (fun n' ↦ x n' * y n') n k
      = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
          ((Real.sqrt K : ℂ)⁻¹ * ∑ m ∈ Finset.range K,
            dzt L K x n m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (l : ℂ) / (K : ℂ))) *
            y (n + (l : ℤ) * (L : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by
          rw [dzt_apply]; congr 1
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [idzt_time_of_lt x n (Finset.mem_range.mp hl)]
    _ = (Real.sqrt K : ℂ)⁻¹ * ∑ m ∈ Finset.range K, dzt L K x n m *
          ((Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
            y (n + (l : ℤ) * (L : ℤ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((k - (m : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                (K : ℂ)))) := by
          rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext l
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_rhs =>
            rw [Finset.mul_sum]
            arg 2; ext m
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [show (Real.sqrt K : ℂ)⁻¹ * ((Real.sqrt K : ℂ)⁻¹ *
                (dzt L K x n (m : ℤ) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (l : ℂ) / (K : ℂ))) *
                y (n + (l : ℤ) * (L : ℤ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))) =
              (Real.sqrt K : ℂ)⁻¹ * (dzt L K x n (m : ℤ) * ((Real.sqrt K : ℂ)⁻¹ *
                (y (n + (l : ℤ) * (L : ℤ)) *
                  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (l : ℂ) / (K : ℂ)) *
                    Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) /
                      (K : ℂ))))))) by ring,
            ← Complex.exp_add,
            show 2 * Real.pi * Complex.I * (m : ℂ) * (l : ℂ) / (K : ℂ) +
                -(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)) =
              -(2 * Real.pi * Complex.I * ((k - (m : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                (K : ℂ)) by push_cast; ring]
    _ = (Real.sqrt K : ℂ)⁻¹ * ∑ m ∈ Finset.range K, dzt L K x n m * dzt L K y n (k - m) := by
          simp_rw [dzt_apply]

/-- Fundamental-rectangle representation of a shifted DZT (`DZT.tex:265`, `ex:shift`):
`Z_g[n - m, k] = exp(2π i k ⌊(n - m)/L⌋ / K) Z_g[(n - m)_L, k]`. -/
theorem dzt_shift_mod {L K : ℕ} [NeZero K] {g : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (m n k : ℤ) :
    dzt L K g (n - m) k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((((n - m) / (L : ℤ) : ℤ) : ℂ)) / (K : ℂ)) *
        dzt L K g ((n - m) % (L : ℤ)) k := by
  have hdecomp : n - m = ((n - m) % (L : ℤ)) + ((n - m) / (L : ℤ)) * (L : ℤ) := by
    linarith [Int.emod_add_mul_ediv (n - m) L]
  conv_lhs => rw [hdecomp]
  exact dzt_quasiPeriodic_left hg ((n - m) % (L : ℤ)) k ((n - m) / (L : ℤ))

/-- Piecewise evaluation from Example 3 (`DZT.tex:259-263`, `ex:shift`) for `L = 30`, `m = 10`:
on `0 ≤ n < 30`, `Z_g[n - 10, k]` reduces to `exp(-2π i k / K) Z_g[20 + n, k]` for `n < 10`
and `Z_g[n - 10, k]` directly on the fundamental rectangle for `10 ≤ n < 30`. -/
theorem exShift_piecewise {K : ℕ} [NeZero K] {g : ℤ → ℂ}
    (hg : Function.Periodic g (K * 30 : ℤ)) {n : ℤ} (hn0 : 0 ≤ n) (hn30 : n < 30) (k : ℤ) :
    dzt 30 K g (n - 10) k =
      (if n < 10 then
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (K : ℂ))) * dzt 30 K g (20 + n) k
      else dzt 30 K g (n - 10) k) ∧
      0 ≤ (if n < 10 then 20 + n else n - 10) ∧
      (if n < 10 then 20 + n else n - 10) < 30 := by
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with hlt
    · have h := dzt_shift_mod hg 10 n k
      have hdiv : (n - 10) / ((30 : ℕ) : ℤ) = -1 := by omega
      have hmod : (n - 10) % ((30 : ℕ) : ℤ) = 20 + n := by omega
      rw [hdiv, hmod] at h
      rw [h]
      congr 1; congr 1; push_cast; ring
    · rfl
  · split_ifs <;> omega
  · split_ifs <;> omega

end ShiftModulationProperties

end Papers.arxiv_2106_12828
