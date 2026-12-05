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

public import Papers.arxiv_2106_12828.ZakBasis

/-!
# Discrete Zak Transform 2D-DFT Product Identities and Circular Convolution

Formalization of the 2D-DFT product identities (`eq:DZTproductInv`, `eq:DZTproduct`, Appendix C)
and the circular convolution property (`eq:convProp`, Appendix E) of `arXiv:2106.12828v1`.

## Main declarations

* `sum_dzt_mul_conj_exp_eq_seqInner`, `dzt_mul_conj_eq_sum_seqInner`: 2D-DFT DZT product
  identities (`eq:DZTproductInv`, `eq:DZTproduct`, Appendix C).
* `dzt_circConv`: DZT of circular convolution (`eq:convProp`, Appendix E).

## Source correspondence

* `DZT.tex`: `eq:DZTproductInv`, `eq:DZTproduct`, `eq:convProp`.
* `Appendices/appendix_prod.tex`, `Appendices/appendix_conv.tex`.
-/

public section

open scoped BigOperators ComplexConjugate Real

namespace Papers.arxiv_2106_12828

private lemma eq_of_dvd_sub'' {M : ℤ} (hM : 0 < M) {a b : ℤ} (ha0 : 0 ≤ a) (haM : a < M)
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

section ProductAndConvolution

/-- 2D-DFT inner product relation for DZT products (`DZT.tex:186`, `eq:DZTproductInv`,
Appendix C): `∑_{n=0}^{L-1} ∑_{k=0}^{K-1} Z_x[n,k] Z_y*[n,k] exp(2π i (mk/K - ln/L)) =
⟨x, y_{m,l}⟩`. -/
theorem sum_dzt_mul_conj_exp_eq_seqInner {L K : ℕ} [NeZero L] [NeZero K]
    (x : ℤ → ℂ) {y : ℤ → ℂ} (hy : Function.Periodic y (K * L : ℤ)) (m l : ℤ) :
    ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
      dzt L K x n k * star (dzt L K y n k) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
      seqInner (K * L) x (tfShift L y m l) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hsq : (Real.sqrt K : ℂ)⁻¹ * (starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
  have hexpand :
      ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
        dzt L K x n k * star (dzt L K y n k) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
      (K : ℂ)⁻¹ * ∑ n ∈ Finset.range L, ∑ l₁ ∈ Finset.range K, ∑ l₂ ∈ Finset.range K,
        x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) * star (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
          ∑ k ∈ Finset.range K,
            Complex.exp (-(2 * Real.pi * Complex.I *
              (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc ∑ k ∈ Finset.range K,
          dzt L K x n k * star (dzt L K y n k) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ)))
        = (K : ℂ)⁻¹ * ∑ k ∈ Finset.range K, ∑ l₁ ∈ Finset.range K, ∑ l₂ ∈ Finset.range K,
            x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
              (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I *
                (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dzt_apply, star_mul', map_sum, Complex.star_def, map_mul, Int.cast_natCast]
          rw [show ((Real.sqrt K : ℂ)⁻¹ *
                ∑ l₁ ∈ Finset.range K, x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l₁ : ℂ) / (K : ℂ)))) *
                ((starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹ *
                  ∑ l₂ ∈ Finset.range K, (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
                    (starRingEnd ℂ)
                      (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l₂ : ℂ) / (K : ℂ))))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
              (K : ℂ)⁻¹ * ((∑ l₁ ∈ Finset.range K, x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l₁ : ℂ) / (K : ℂ)))) *
                (∑ l₂ ∈ Finset.range K, (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₂ : ℂ) / (K : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ)))) by
            have hconj : ∀ l₂ : ℕ,
                (starRingEnd ℂ)
                  (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l₂ : ℂ) / (K : ℂ)))) =
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₂ : ℂ) / (K : ℂ)) := by
              intro l₂
              rw [← Complex.exp_conj]
              congr 1
              simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
                Complex.conj_I, map_natCast]
              ring
            simp_rw [hconj, ← hsq]
            ring]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
          rw [show x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l₁ : ℂ) / (K : ℂ))) *
                ((starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₂ : ℂ) / (K : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
              x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
                (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l₁ : ℂ) / (K : ℂ))) *
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₂ : ℂ) / (K : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ)))) by ring,
            ← Complex.exp_add, ← Complex.exp_add,
            show x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
                (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
                Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
                Complex.exp (-(2 * Real.pi * Complex.I *
                  (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ))) =
              x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
                (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
                  Complex.exp (-(2 * Real.pi * Complex.I *
                    (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ)))) by ring,
            ← Complex.exp_add]
          congr 2; push_cast; field_simp [hK, hL]; ring
      _ = (K : ℂ)⁻¹ * ∑ l₁ ∈ Finset.range K, ∑ l₂ ∈ Finset.range K,
            x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
              (starRingEnd ℂ) (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
              ∑ k ∈ Finset.range K,
                Complex.exp (-(2 * Real.pi * Complex.I *
                  (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ))) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
          rw [← Finset.mul_sum]
  rw [hexpand, Finset.mul_sum]
  have hsift : ∀ n ∈ Finset.range L,
      (K : ℂ)⁻¹ * ∑ l₁ ∈ Finset.range K, ∑ l₂ ∈ Finset.range K,
        x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) * star (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
          ∑ k ∈ Finset.range K,
            Complex.exp (-(2 * Real.pi * Complex.I *
              (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ))) =
      ∑ l₁ ∈ Finset.range K,
        x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
          star (y ((n : ℤ) + ((l₁ : ℤ) - m) * (L : ℤ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) := by
    intro n _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    set l₂_target := (((l₁ : ℤ) - m) % (K : ℤ)).toNat
    have h0 : 0 ≤ ((l₁ : ℤ) - m) % (K : ℤ) := Int.emod_nonneg _ hKpos.ne'
    have hlt : ((l₁ : ℤ) - m) % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos _ hKpos
    have hl₂_mem : l₂_target ∈ Finset.range K := by rw [Finset.mem_range]; omega
    have htoNat : (l₂_target : ℤ) = ((l₁ : ℤ) - m) % (K : ℤ) := Int.toNat_of_nonneg h0
    have hterm : ∀ l₂ ∈ Finset.range K,
        x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) * star (y ((n : ℤ) + (l₂ : ℤ) * (L : ℤ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) *
          ∑ k ∈ Finset.range K,
            Complex.exp (-(2 * Real.pi * Complex.I *
              (((l₁ : ℤ) - (l₂ : ℤ) - m : ℤ) : ℂ) * (k : ℂ) / (K : ℂ))) =
          if l₂ = l₂_target then
            (K : ℂ) * (x ((n : ℤ) + (l₁ : ℤ) * (L : ℤ)) *
              star (y ((n : ℤ) + ((l₁ : ℤ) - m) * (L : ℤ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))))
          else 0 := by
      intro l₂ hl₂
      have hl₂_lt : l₂ < K := Finset.mem_range.mp hl₂
      rw [sum_exp_neg_two_pi_I_mul_div K ((l₁ : ℤ) - (l₂ : ℤ) - m), periodicDelta_apply]
      have hdvd_iff : (K : ℤ) ∣ ((l₁ : ℤ) - (l₂ : ℤ) - m) ↔ l₂ = l₂_target := by
        constructor
        · intro hd
          have hq : ((l₁ : ℤ) - m) = ((l₁ : ℤ) - m) % (K : ℤ) +
              (((l₁ : ℤ) - m) / (K : ℤ)) * (K : ℤ) := by
            linarith [Int.emod_add_mul_ediv ((l₁ : ℤ) - m) K]
          have hd2 : (K : ℤ) ∣ (((l₁ : ℤ) - m) % (K : ℤ) - (l₂ : ℤ)) := by
            rw [show ((l₁ : ℤ) - m) % (K : ℤ) - (l₂ : ℤ) =
                ((l₁ : ℤ) - (l₂ : ℤ) - m) - (((l₁ : ℤ) - m) / (K : ℤ)) * (K : ℤ) by linarith]
            exact dvd_sub hd (dvd_mul_left _ _)
          have heqZ := eq_of_dvd_sub'' hKpos h0 hlt (Int.natCast_nonneg l₂)
            (Int.ofNat_lt.mpr hl₂_lt) hd2
          omega
        · intro heq
          subst heq
          have hq : ((l₁ : ℤ) - m) = (l₂_target : ℤ) +
              (((l₁ : ℤ) - m) / (K : ℤ)) * (K : ℤ) := by
            rw [htoNat]; linarith [Int.emod_add_mul_ediv ((l₁ : ℤ) - m) K]
          rw [show (l₁ : ℤ) - (l₂_target : ℤ) - m = (((l₁ : ℤ) - m) / (K : ℤ)) * (K : ℤ) by
              linarith]
          exact dvd_mul_left _ _
      by_cases h1 : (K : ℤ) ∣ ((l₁ : ℤ) - (l₂ : ℤ) - m) <;>
        by_cases h2 : l₂ = l₂_target
      · subst h2
        simp only [h1, ↓reduceIte]
        have hy_eq : y ((n : ℤ) + (l₂_target : ℤ) * (L : ℤ)) =
            y ((n : ℤ) + ((l₁ : ℤ) - m) * (L : ℤ)) := by
          have hq : ((l₁ : ℤ) - m) = ((l₁ : ℤ) - m) % (K : ℤ) +
              (((l₁ : ℤ) - m) / (K : ℤ)) * (K : ℤ) := by
            linarith [Int.emod_add_mul_ediv ((l₁ : ℤ) - m) K]
          have harg : (n : ℤ) + ((l₁ : ℤ) - m) * (L : ℤ) =
              ((n : ℤ) + (l₂_target : ℤ) * (L : ℤ)) +
                (((l₁ : ℤ) - m) / (K : ℤ)) * (K * L : ℤ) := by
            rw [htoNat]; linear_combination (L : ℤ) * hq
          rw [harg]
          simpa only [Int.cast_id] using
            (hy.int_mul (((l₁ : ℤ) - m) / (K : ℤ)) ((n : ℤ) + (l₂_target : ℤ) * (L : ℤ))).symm
        rw [hy_eq]; ring
      · exact absurd (hdvd_iff.mp h1) h2
      · exact absurd (hdvd_iff.mpr h2) h1
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hl₂_mem, ← mul_assoc, inv_mul_cancel₀ hK]
  rw [Finset.sum_congr rfl hsift, seqInner_apply, Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ (p.2 + p.1 * L)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    have hle : p.1 + 1 ≤ K := hp.1
    nlinarith [hp.2]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.2 = p₂.2 := by
      have := congrArg (· % L) heq
      simpa [Nat.mod_eq_of_lt hp₁.2, Nat.mod_eq_of_lt hp₂.2] using this
    have h2 : p₁.1 = p₂.1 := by nlinarith [h1, NeZero.pos L]
    ext <;> assumption
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨(r / L, r % L), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by linarith)), Finset.mem_range.mpr (Nat.mod_lt r (NeZero.pos L))⟩,
      ?_⟩
    linarith [Nat.div_add_mod r L]
  · intro p _
    rw [tfShift_apply, star_mul', Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_natCast]
    have hexp_per :
        Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (p.2 : ℂ) / (L : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) *
            ((p.2 + p.1 * L : ℕ) : ℂ) / (L : ℂ))) := by
      have hadd := expPhase_add_mul_period L (-(l * (p.2 : ℤ))) (-(l * (p.1 : ℤ)))
      rw [expPhase_def, expPhase_def] at hadd
      convert hadd.symm using 2 <;> (push_cast; ring)
    have harg1 : (p.2 : ℤ) + (p.1 : ℤ) * (L : ℤ) = ((p.2 + p.1 * L : ℕ) : ℤ) := by push_cast; ring
    have harg2 : (p.2 : ℤ) + ((p.1 : ℤ) - m) * (L : ℤ) =
        ((p.2 + p.1 * L : ℕ) : ℤ) - m * (L : ℤ) := by push_cast; ring
    rw [harg1, harg2, mul_assoc, hexp_per]
    congr 1
    congr 1
    congr 1
    push_cast; ring

/-- Inverse 2D-DFT DZT product identity (`DZT.tex:195`, `eq:DZTproduct`):
`Z_x[n,k] Z_y*[n,k] = (1/(KL)) ∑_{m=0}^{K-1} ∑_{l=0}^{L-1} ⟨x, y_{m,l}⟩`
`exp(-2π i (km/K - nl/L))`. -/
theorem dzt_mul_conj_eq_sum_seqInner {L K : ℕ} [NeZero L] [NeZero K]
    {x y : ℤ → ℂ} (hx : Function.Periodic x (K * L : ℤ))
    (hy : Function.Periodic y (K * L : ℤ)) (n k : ℤ) :
    dzt L K x n k * star (dzt L K y n k) =
      ((K * L : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
        seqInner (K * L) x (tfShift L y m l) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hKL : ((K * L : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne L))
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  set n₀ := n % (L : ℤ)
  set qn := n / (L : ℤ)
  set k₀ := k % (K : ℤ)
  set qk := k / (K : ℤ)
  have hn₀0 : 0 ≤ n₀ := Int.emod_nonneg n hLpos.ne'
  have hn₀L : n₀ < L := Int.emod_lt_of_pos n hLpos
  have hk₀0 : 0 ≤ k₀ := Int.emod_nonneg k hKpos.ne'
  have hk₀K : k₀ < K := Int.emod_lt_of_pos k hKpos
  have hred_lhs : dzt L K x n k * star (dzt L K y n k) =
      dzt L K x n₀ k₀ * star (dzt L K y n₀ k₀) := by
    have hn_eq : n = n₀ + qn * (L : ℤ) := by linarith [Int.emod_add_mul_ediv n L]
    have hk_eq : k = k₀ + qk * (K : ℤ) := by linarith [Int.emod_add_mul_ediv k K]
    have hzx : dzt L K x n k =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ)) *
          dzt L K x n₀ k₀ := by
      conv_lhs => rw [hn_eq, dzt_quasiPeriodic_left hx n₀ k qn, hk_eq, dzt_periodic_right]
      rw [← hk_eq]
    have hzy : dzt L K y n k =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ)) *
          dzt L K y n₀ k₀ := by
      conv_lhs => rw [hn_eq, dzt_quasiPeriodic_left hy n₀ k qn, hk_eq, dzt_periodic_right]
      rw [← hk_eq]
    rw [hzx, hzy, star_mul']
    have hunit :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast]
      rw [show 2 * ↑π * Complex.I * ↑k * ↑qn / ↑K + 2 * ↑π * -Complex.I * ↑k * ↑qn / ↑K = 0 by
        ring, Complex.exp_zero]
    rw [show (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ)) *
            dzt L K x n₀ k₀) *
          (star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ))) *
            star (dzt L K y n₀ k₀)) =
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (qn : ℂ) / (K : ℂ)))) *
          (dzt L K x n₀ k₀ * star (dzt L K y n₀ k₀)) by ring,
      hunit, one_mul]
  have hred_rhs :
      ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
        seqInner (K * L) x (tfShift L y m l) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) =
      ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
        seqInner (K * L) x (tfShift L y m l) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ)))) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    have hexpK := expPhase_add_mul_period K (-(k₀ * (m : ℤ))) (-(qk * (m : ℤ)))
    have hexpL := expPhase_add_mul_period L (n₀ * (l : ℤ)) (qn * (l : ℤ))
    have hk_eq : k₀ + qk * (K : ℤ) = k := by linarith [Int.emod_add_mul_ediv k K]
    have hn_eq : n₀ + qn * (L : ℤ) = n := by linarith [Int.emod_add_mul_ediv n L]
    rw [expPhase_def, expPhase_def] at hexpK hexpL
    have hsplit1 :
        Complex.exp (-(2 * Real.pi * Complex.I *
          ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (l : ℂ) / (L : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hsplit2 :
        Complex.exp (-(2 * Real.pi * Complex.I *
          ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k₀ : ℂ) * (m : ℂ) / (K : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (n₀ : ℂ) * (l : ℂ) / (L : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit1, hsplit2]
    congr 1
    · convert hexpK using 2
      · rw [← hk_eq]; push_cast; ring
      · push_cast; ring
    · convert hexpL using 2
      · rw [← hn_eq]; push_cast; ring
      · push_cast; ring
  rw [hred_lhs, hred_rhs]
  have hsub : ∀ m l : ℕ,
      seqInner (K * L) x (tfShift L y m l) =
        ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K,
          dzt L K x n' k' * star (dzt L K y n' k') *
            Complex.exp (2 * Real.pi * Complex.I *
              ((m : ℂ) * (k' : ℂ) / (K : ℂ) - (l : ℂ) * (n' : ℂ) / (L : ℂ))) :=
    fun m l ↦ (sum_dzt_mul_conj_exp_eq_seqInner x hy m l).symm
  calc dzt L K x n₀ k₀ * star (dzt L K y n₀ k₀)
      = ((K * L : ℕ) : ℂ)⁻¹ * ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K,
          dzt L K x n' k' * star (dzt L K y n' k') *
            ((∑ m ∈ Finset.range K,
                Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ - (k' : ℤ) : ℤ) : ℂ) * (m : ℂ) /
                  (K : ℂ)))) *
              (∑ l ∈ Finset.range L,
                Complex.exp (2 * Real.pi * Complex.I * ((n₀ - (n' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                  (L : ℂ)))) := by
          have hn₀_nat : n₀.toNat ∈ Finset.range L := by rw [Finset.mem_range]; omega
          have hk₀_nat : k₀.toNat ∈ Finset.range K := by rw [Finset.mem_range]; omega
          have hsum_n' : ∀ n' ∈ Finset.range L,
              ∑ k' ∈ Finset.range K, dzt L K x n' k' * star (dzt L K y n' k') *
                ((∑ m ∈ Finset.range K,
                    Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ - (k' : ℤ) : ℤ) : ℂ) * (m : ℂ) /
                      (K : ℂ)))) *
                  (∑ l ∈ Finset.range L,
                    Complex.exp (2 * Real.pi * Complex.I * ((n₀ - (n' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                      (L : ℂ)))) =
                if n' = n₀.toNat then
                  (K * L : ℂ) * (dzt L K x n₀ k₀ * star (dzt L K y n₀ k₀))
                else 0 := by
            intro n' hn'
            have hn'_lt : n' < L := Finset.mem_range.mp hn'
            rw [sum_exp_pos_two_pi_I_mul_div L (n₀ - (n' : ℤ)), periodicDelta_apply]
            have hdn_iff : (L : ℤ) ∣ (n₀ - (n' : ℤ)) ↔ n' = n₀.toNat := by
              constructor
              · intro hd
                have heqZ := eq_of_dvd_sub'' hLpos hn₀0 hn₀L (Int.natCast_nonneg n')
                  (Int.ofNat_lt.mpr hn'_lt) hd
                omega
              · intro heq; subst heq
                rw [show (n₀.toNat : ℤ) = n₀ by omega, sub_self]
                exact dvd_zero _
            by_cases hneq : n' = n₀.toNat
            · have hdn : (L : ℤ) ∣ (n₀ - (n' : ℤ)) := hdn_iff.mpr hneq
              have hn'Z : (n' : ℤ) = n₀ := by omega
              simp only [hdn, ↓reduceIte, mul_one]
              conv_rhs => simp only [hneq, ↓reduceIte]
              have hinner : ∀ k' ∈ Finset.range K,
                  dzt L K x n' k' * star (dzt L K y n' k') *
                    ((∑ m ∈ Finset.range K,
                        Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ - (k' : ℤ) : ℤ) : ℂ) *
                          (m : ℂ) / (K : ℂ)))) * (L : ℂ)) =
                    if k' = k₀.toNat then
                      (K * L : ℂ) * (dzt L K x n₀ k₀ * star (dzt L K y n₀ k₀))
                    else 0 := by
                intro k' hk'
                have hk'_lt : k' < K := Finset.mem_range.mp hk'
                rw [sum_exp_neg_two_pi_I_mul_div K (k₀ - (k' : ℤ)), periodicDelta_apply]
                have hdk_iff : (K : ℤ) ∣ (k₀ - (k' : ℤ)) ↔ k' = k₀.toNat := by
                  constructor
                  · intro hd
                    have heqZ := eq_of_dvd_sub'' hKpos hk₀0 hk₀K (Int.natCast_nonneg k')
                      (Int.ofNat_lt.mpr hk'_lt) hd
                    omega
                  · intro heq; subst heq
                    rw [show (k₀.toNat : ℤ) = k₀ by omega, sub_self]
                    exact dvd_zero _
                by_cases hkeq : k' = k₀.toNat
                · have hdk : (K : ℤ) ∣ (k₀ - (k' : ℤ)) := hdk_iff.mpr hkeq
                  have hk'Z : (k' : ℤ) = k₀ := by omega
                  simp only [hdk, ↓reduceIte, mul_one]
                  conv_rhs => simp only [hkeq, ↓reduceIte]
                  rw [hn'Z, hk'Z]
                  ring
                · have hndk : ¬ (K : ℤ) ∣ (k₀ - (k' : ℤ)) := hdk_iff.not.mpr hkeq
                  simp only [hndk, ↓reduceIte, mul_zero, zero_mul]
                  simp only [hkeq, ↓reduceIte]
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
              simp [hk₀_nat]
            · have hndn : ¬ (L : ℤ) ∣ (n₀ - (n' : ℤ)) := hdn_iff.not.mpr hneq
              simp only [hndn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
              simp only [hneq, ↓reduceIte]
          rw [Finset.sum_congr rfl hsum_n', Finset.sum_ite_eq']
          simp only [hn₀_nat, ↓reduceIte]
          rw [← Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hKL, one_mul]
    _ = ((K * L : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
          seqInner (K * L) x (tfShift L y m l) *
            Complex.exp (-(2 * Real.pi * Complex.I *
              ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ)))) := by
          congr 1
          have hlhs_eq :
              ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K,
                dzt L K x n' k' * star (dzt L K y n' k') *
                  ((∑ m ∈ Finset.range K,
                      Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ - (k' : ℤ) : ℤ) : ℂ) *
                        (m : ℂ) / (K : ℂ)))) *
                    (∑ l ∈ Finset.range L,
                      Complex.exp (2 * Real.pi * Complex.I * ((n₀ - (n' : ℤ) : ℤ) : ℂ) *
                        (l : ℂ) / (L : ℂ)))) =
              ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K, ∑ m ∈ Finset.range K,
                ∑ l ∈ Finset.range L,
                  dzt L K x n' k' * star (dzt L K y n' k') *
                    (Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ - (k' : ℤ) : ℤ) : ℂ) *
                        (m : ℂ) / (K : ℂ))) *
                      Complex.exp (2 * Real.pi * Complex.I * ((n₀ - (n' : ℤ) : ℤ) : ℂ) *
                        (l : ℂ) / (L : ℂ))) := by
            refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
          have hrhs_eq :
              ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
                seqInner (K * L) x (tfShift L y m l) *
                  Complex.exp (-(2 * Real.pi * Complex.I *
                    ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ)))) =
              ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K, ∑ m ∈ Finset.range K,
                ∑ l ∈ Finset.range L,
                  dzt L K x n' k' * star (dzt L K y n' k') *
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((m : ℂ) * (k' : ℂ) / (K : ℂ) - (l : ℂ) * (n' : ℂ) / (L : ℂ))) *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ)))) := by
            calc ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
                  seqInner (K * L) x (tfShift L y m l) *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ))))
                = ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L, ∑ n' ∈ Finset.range L,
                    ∑ k' ∈ Finset.range K,
                      dzt L K x n' k' * star (dzt L K y n' k') *
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((m : ℂ) * (k' : ℂ) / (K : ℂ) - (l : ℂ) * (n' : ℂ) / (L : ℂ))) *
                        Complex.exp (-(2 * Real.pi * Complex.I *
                          ((k₀ : ℂ) * (m : ℂ) / (K : ℂ) - (n₀ : ℂ) * (l : ℂ) / (L : ℂ)))) := by
                    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
                    rw [hsub m l]
                    simp only [Finset.sum_mul]
              _ = ∑ m ∈ Finset.range K, ∑ n' ∈ Finset.range L, ∑ l ∈ Finset.range L,
                    ∑ k' ∈ Finset.range K, _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ m ∈ Finset.range K, ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K,
                    ∑ l ∈ Finset.range L, _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ n' ∈ Finset.range L, ∑ m ∈ Finset.range K, ∑ k' ∈ Finset.range K,
                    ∑ l ∈ Finset.range L, _ := Finset.sum_comm
              _ = ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K, ∑ m ∈ Finset.range K,
                    ∑ l ∈ Finset.range L, _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hlhs_eq, hrhs_eq]
          refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun k' _ ↦
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Complex.exp_add]
          conv_rhs => rw [mul_assoc, ← Complex.exp_add]
          congr 1; congr 1; push_cast; field_simp [hK, hL]; ring

/-- Circular convolution property of the DZT (`DZT.tex:231`, `eq:convProp`, Appendix E):
`Z_{x ⊛ y}[n, k] = √K ∑_{m=0}^{L-1} Z_x[m, k] Z_y[n - m, k]`. -/
theorem dzt_circConv {L K : ℕ} [NeZero L] [NeZero K] (x : ℤ → ℂ) {y : ℤ → ℂ}
    (hy : Function.Periodic y (K * L : ℤ)) (n k : ℤ) :
    dzt L K (circConv (K * L) x y) n k =
      (Real.sqrt K : ℂ) * ∑ m ∈ Finset.range L, dzt L K x m k * dzt L K y (n - m) k := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hconv_per : Function.Periodic (circConv (K * L) x y) ((K * L : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using circConv_periodic (x := x) hy
  have hy_per : Function.Periodic y ((K * L : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hy
  have hprod : ∀ l ∈ Finset.range L,
      dft (K * L) (circConv (K * L) x y) (k + (l : ℤ) * (K : ℤ)) =
        (Real.sqrt (K * L : ℕ) : ℂ) *
          dft (K * L) x (k + (l : ℤ) * (K : ℤ)) *
          dft (K * L) y (k + (l : ℤ) * (K : ℤ)) :=
    fun l _ ↦ dft_circConv hy_per (k + (l : ℤ) * (K : ℤ))
  have hx_dft : ∀ l ∈ Finset.range L,
      dft (K * L) x (k + (l : ℤ) * (K : ℤ)) =
        (Real.sqrt L : ℂ)⁻¹ * ∑ n' ∈ Finset.range L,
          dzt L K x n' k *
            Complex.exp (-(2 * Real.pi * Complex.I *
              ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n' : ℂ) / ((K * L : ℕ) : ℂ))) := by
    intro l _
    rw [dft_eq_sum_dzt x (k + (l : ℤ) * (K : ℤ))]
    congr 1
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [dzt_periodic_right L K x n' k l]
  have hy_dft : ∀ l ∈ Finset.range L,
      dft (K * L) y (k + (l : ℤ) * (K : ℤ)) =
        (Real.sqrt L : ℂ)⁻¹ * ∑ n'' ∈ Finset.range L,
          dzt L K y n'' k *
            Complex.exp (-(2 * Real.pi * Complex.I *
              ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n'' : ℂ) / ((K * L : ℕ) : ℂ))) := by
    intro l _
    rw [dft_eq_sum_dzt y (k + (l : ℤ) * (K : ℤ))]
    congr 1
    refine Finset.sum_congr rfl fun n'' _ ↦ ?_
    rw [dzt_periodic_right L K y n'' k l]
  have hsqrt_comb :
      (Real.sqrt L : ℂ)⁻¹ * ((Real.sqrt (K * L : ℕ) : ℂ) *
        ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹)) =
      (Real.sqrt K : ℂ) * (L : ℂ)⁻¹ := by
    have hsK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have hsL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have hsL0 : (Real.sqrt L : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))).ne'
    have hsqL : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsL, Complex.ofReal_natCast]
    rw [Nat.cast_mul, Real.sqrt_mul hsK, Complex.ofReal_mul]
    field_simp [hsL0]
    rw [sq, hsqL, mul_comm]
  rw [dzt_eq_sum_dft (by simpa [Nat.cast_mul] using hconv_per) n k]
  calc (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
        dft (K * L) (circConv (K * L) x y) (k + (l : ℤ) * (K : ℤ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) * (n : ℂ) /
            ((K * L : ℕ) : ℂ))
      = (Real.sqrt K : ℂ) * (L : ℂ)⁻¹ * ∑ n' ∈ Finset.range L, ∑ n'' ∈ Finset.range L,
          dzt L K x n' k * dzt L K y n'' k *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
              (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) *
            ∑ l ∈ Finset.range L,
              Complex.exp (-(2 * Real.pi * Complex.I *
                (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) / (L : ℂ))) := by
          have hstep :
              (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
                dft (K * L) (circConv (K * L) x y) (k + (l : ℤ) * (K : ℤ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) *
                    (n : ℂ) / ((K * L : ℕ) : ℂ)) =
              (Real.sqrt K : ℂ) * (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ∑ n' ∈ Finset.range L,
                ∑ n'' ∈ Finset.range L,
                  dzt L K x n' k * dzt L K y n'' k *
                    Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                      (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) / (L : ℂ))) := by
            conv_rhs => rw [← hsqrt_comb, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [hprod l hl, hx_dft l hl, hy_dft l hl]
            rw [show (Real.sqrt (K * L : ℕ) : ℂ) *
                  ((Real.sqrt L : ℂ)⁻¹ * ∑ n' ∈ Finset.range L, dzt L K x n' k *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n' : ℂ) / ((K * L : ℕ) : ℂ)))) *
                  ((Real.sqrt L : ℂ)⁻¹ * ∑ n'' ∈ Finset.range L, dzt L K y n'' k *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n'' : ℂ) / ((K * L : ℕ) : ℂ)))) *
                  Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) *
                    (n : ℂ) / ((K * L : ℕ) : ℂ)) =
                ((Real.sqrt (K * L : ℕ) : ℂ) * ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹)) *
                  ((∑ n' ∈ Finset.range L, dzt L K x n' k *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n' : ℂ) / ((K * L : ℕ) : ℂ)))) *
                   (∑ n'' ∈ Finset.range L, dzt L K y n'' k *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n'' : ℂ) / ((K * L : ℕ) : ℂ)))) *
                   Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) *
                    (n : ℂ) / ((K * L : ℕ) : ℂ))) by ring]
            congr 1
            rw [Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun n'' _ ↦ ?_
            rw [show (dzt L K x n' k *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n' : ℂ) / ((K * L : ℕ) : ℂ)))) *
                  (dzt L K y n'' k *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n'' : ℂ) / ((K * L : ℕ) : ℂ)))) *
                  Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) *
                    (n : ℂ) / ((K * L : ℕ) : ℂ)) =
                (dzt L K x n' k * dzt L K y n'' k) *
                  (Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n' : ℂ) / ((K * L : ℕ) : ℂ))) *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      ((k + (l : ℤ) * (K : ℤ) : ℤ) : ℂ) * (n'' : ℂ) / ((K * L : ℕ) : ℂ))) *
                    Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + (l : ℂ) * (K : ℂ)) *
                      (n : ℂ) / ((K * L : ℕ) : ℂ))) by ring,
              ← Complex.exp_add, ← Complex.exp_add,
              show (dzt L K x n' k * dzt L K y n'' k) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                    (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) *
                  Complex.exp (-(2 * Real.pi * Complex.I *
                    (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) / (L : ℂ))) =
                (dzt L K x n' k * dzt L K y n'' k) *
                  (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                      (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) *
                    Complex.exp (-(2 * Real.pi * Complex.I *
                      (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) / (L : ℂ)))) by ring,
              ← Complex.exp_add]
            congr 1; congr 1; push_cast; field_simp [hK, hL]; ring
          rw [hstep]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n'' _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = (Real.sqrt K : ℂ) * ∑ n' ∈ Finset.range L, dzt L K x n' k * dzt L K y (n - n') k := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun n' _ ↦ ?_
          set n''₀ := ((n - (n' : ℤ)) % (L : ℤ)).toNat
          have h0 : 0 ≤ (n - (n' : ℤ)) % (L : ℤ) := Int.emod_nonneg _ hLpos.ne'
          have hlt : (n - (n' : ℤ)) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
          have hn''_mem : n''₀ ∈ Finset.range L := by rw [Finset.mem_range]; omega
          have htoNat : (n''₀ : ℤ) = (n - (n' : ℤ)) % (L : ℤ) := Int.toNat_of_nonneg h0
          set q : ℤ := (n - (n' : ℤ)) / (L : ℤ)
          have hdiv_eq : (n''₀ : ℤ) + q * (L : ℤ) = n - (n' : ℤ) := by
            rw [htoNat]; linarith [Int.emod_add_mul_ediv (n - (n' : ℤ)) L]
          have hterm : ∀ n'' ∈ Finset.range L,
              dzt L K x n' k * dzt L K y n'' k *
                Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                  (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) *
                ∑ l ∈ Finset.range L,
                  Complex.exp (-(2 * Real.pi * Complex.I *
                    (((n' : ℤ) + (n'' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) / (L : ℂ))) =
                if n'' = n''₀ then
                  (L : ℂ) * (dzt L K x n' k * dzt L K y (n - n') k)
                else 0 := by
            intro n'' hn''
            have hn''_lt : n'' < L := Finset.mem_range.mp hn''
            rw [sum_exp_neg_two_pi_I_mul_div L ((n' : ℤ) + (n'' : ℤ) - n), periodicDelta_apply]
            have hdvd_iff : (L : ℤ) ∣ ((n' : ℤ) + (n'' : ℤ) - n) ↔ n'' = n''₀ := by
              constructor
              · intro hd
                have hd2 : (L : ℤ) ∣ ((n'' : ℤ) - (n''₀ : ℤ)) := by
                  rw [show (n'' : ℤ) - (n''₀ : ℤ) =
                      ((n' : ℤ) + (n'' : ℤ) - n) + q * (L : ℤ) by linarith]
                  exact dvd_add hd (dvd_mul_left _ _)
                have heqZ := eq_of_dvd_sub'' hLpos (Int.natCast_nonneg n'')
                  (Int.ofNat_lt.mpr hn''_lt) (Int.natCast_nonneg n''₀)
                  (by omega) hd2
                exact_mod_cast heqZ
              · intro heq; subst heq
                rw [show (n' : ℤ) + (n''₀ : ℤ) - n = -(q * (L : ℤ)) by linarith]
                exact dvd_neg.mpr (dvd_mul_left _ _)
            by_cases h1 : (L : ℤ) ∣ ((n' : ℤ) + (n'' : ℤ) - n) <;>
              by_cases h2 : n'' = n''₀
            · subst h2
              simp only [h1, ↓reduceIte]
              have hqp := dzt_quasiPeriodic_left hy (n''₀ : ℤ) k q
              rw [hdiv_eq] at hqp
              have hexp_simp :
                  Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
                    (((n' : ℤ) + (n''₀ : ℤ) - n : ℤ) : ℂ) / ((K * L : ℕ) : ℂ))) =
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ) / (K : ℂ)) := by
                congr 1
                have harg : (n' : ℤ) + (n''₀ : ℤ) - n = -(q * (L : ℤ)) := by linarith
                rw [harg]; push_cast; field_simp [hK, hL]
              rw [hexp_simp, hqp]
              ring
            · exact absurd (hdvd_iff.mp h1) h2
            · exact absurd (hdvd_iff.mpr h2) h1
            · simp [h1, h2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hn''_mem, ← mul_assoc, inv_mul_cancel₀ hL]

end ProductAndConvolution

end Papers.arxiv_2106_12828
