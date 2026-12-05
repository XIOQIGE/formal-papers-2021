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

public import Papers.arxiv_2106_12828.ZakProduct

/-!
# Pulse-Shaping OFDM Overlay for OTFS

Formalization of the OFDM-based OTFS overlay (Section 3 of `arXiv:2106.12828v1`,
`overlay.tex`): the inverse symplectic finite Fourier transform (`isfft`, `eq:ISFFT`), pulse-shaping
OFDM modulation and demodulation (`ofdmMod`, `ofdmDemod`, `eq:OFDM_mod`, `eq:ofdm_analysis`), the
symplectic finite Fourier transform (`sfft`, `eq:SFFT`), pulse biorthogonality
(`IsBiorthogonalPulses`, `eq:biorthogonality`), equivalence with IDZT/DZT for rectangular pulses
(`rectPulse`, `eq:OFDM_rect`, `eq:OFDM_IDZT`, `eq:SFFT_derivation`), and the Zak-domain overlay
product identity and biorthogonality characterization for nonrectangular pulses (`eq:OFDM_DZT`,
`eq:Zs`, `eq:overlay_chain`), together with a nonrectangular biorthogonal pulse pair witness.

## Main declarations

* `isfft`, `sfft`, `sfft_isfft_cancel`: ISFFT/SFFT pair and mutual inversion on `[0, L) × [0, K)`.
* `ofdmMod`, `ofdmDemod`, `ofdmMod_periodic`: Heisenberg / pulse-shaping OFDM synthesis and
  analysis operators.
* `IsBiorthogonalPulses`, `ofdmDemod_ofdmMod_eq_of_isBiorthogonal`: TF biorthogonality and
  noiseless TF-symbol recovery.
* `rectPulse`, `dzt_rectPulse`, `isBiorthogonal_rectPulse`, `ofdmMod_rectPulse_eq_idzt`,
  `sfft_ofdmDemod_rectPulse_eq_dzt`: rectangular pulse overlay equivalence with IDZT/DZT.
* `ofdmMod_isfft_eq`, `dzt_ofdmMod_isfft`, `sfft_ofdmDemod_ofdmMod_isfft`,
  `isBiorthogonalPulses_iff_dzt_mul_conj`, `sfft_ofdmDemod_ofdmMod_isfft_eq_of_isBiorthogonal`:
  nonrectangular pulse Zak-domain product equations and DD-symbol recovery.
* `exNonrectPulse`, `exNonrectDual`, `isBiorthogonal_exNonrect`: concrete `L = 2, K = 2`
  nonrectangular biorthogonal pulse pair.

## Source correspondence

* `overlay.tex`: `eq:ISFFT`, `eq:OFDM_mod`, `eq:ofdm_analysis`, `eq:SFFT`, `eq:biorthogonality`,
  `eq:OFDM_rect`, `eq:OFDM_IDZT`, `eq:SFFT_derivation`, `eq:OFDM_DZT`, `eq:Zs`, `eq:overlay_chain`.

## Formalization Notes

* `overlay.tex:53` (`eq:OFDM_rect`) writes an extra outer `∑_{m=0}^{K-1}` and exponent `k/L` for
  `l/L`; formalized for fixed block index `m` and exponent `l/L`.
* `overlay.tex:74` (`eq:OFDM_DZT`) omits `j` in both complex exponentials; `overlay.tex:79` and
  `overlay.tex:83` (`eq:Zs`) omit modular reduction `(n)_L` and `(k)_K` in `Z_x`;
  `overlay.tex:93` (`eq:overlay_chain`) omits `(n)_L` and `(k)_K` in `Z_x`.
-/

public section

open scoped BigOperators ComplexConjugate Real

namespace Papers.arxiv_2106_12828

private lemma eq_of_dvd_sub_overlay {M : ℤ} (hM : 0 < M) {a b : ℤ} (ha0 : 0 ≤ a) (haM : a < M)
    (hb0 : 0 ≤ b) (hbM : b < M) (hd : M ∣ a - b) : a = b := by
  obtain ⟨q, hq⟩ := hd
  have hq0 : q = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hneg | hpos <;> nlinarith
  subst hq0; omega

private lemma dvd_sub_nat_iff_eq_emod {M : ℕ} [NeZero M] (a : ℤ) {b : ℕ} (hb : b < M) :
    (M : ℤ) ∣ a - (b : ℤ) ↔ b = (a % (M : ℤ)).toNat := by
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr (NeZero.pos M)
  have ha0 : 0 ≤ a % (M : ℤ) := Int.emod_nonneg a hMpos.ne'
  have haM : a % (M : ℤ) < M := Int.emod_lt_of_pos a hMpos
  constructor
  · intro hd
    have hd2 : (M : ℤ) ∣ a % (M : ℤ) - (b : ℤ) := by
      rw [show a % (M : ℤ) - (b : ℤ) = (a - (b : ℤ)) - (a / (M : ℤ)) * (M : ℤ) by
        linarith [Int.emod_add_mul_ediv a M]]
      exact dvd_sub hd (dvd_mul_left _ _)
    have heq := eq_of_dvd_sub_overlay hMpos ha0 haM (Int.natCast_nonneg b)
      (Int.ofNat_lt.mpr hb) hd2
    omega
  · intro heq
    rw [heq, Int.toNat_of_nonneg ha0,
      show a - a % (M : ℤ) = (a / (M : ℤ)) * (M : ℤ) by linarith [Int.emod_add_mul_ediv a M]]
    exact dvd_mul_left _ _

private lemma sum_range_mul_periodicDelta {M : ℕ} [NeZero M] (f : ℕ → ℂ) (a : ℤ) :
    ∑ j ∈ Finset.range M, f j * ((M : ℂ) * periodicDelta M (a - (j : ℤ))) =
      (M : ℂ) * f (a % (M : ℤ)).toNat := by
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr (NeZero.pos M)
  set j₀ := (a % (M : ℤ)).toNat
  have hj₀ : j₀ ∈ Finset.range M := by
    rw [Finset.mem_range]
    have h0 := Int.emod_nonneg a hMpos.ne'
    have hlt := Int.emod_lt_of_pos a hMpos
    omega
  have hterm : ∀ j ∈ Finset.range M,
      f j * ((M : ℂ) * periodicDelta M (a - (j : ℤ))) =
        if j = j₀ then (M : ℂ) * f j₀ else 0 := by
    intro j hj
    have hd := dvd_sub_nat_iff_eq_emod a (Finset.mem_range.mp hj)
    rw [periodicDelta_apply]
    by_cases hjeq : j = j₀
    · subst hjeq; simp [hd.mpr rfl, mul_comm]
    · simp [hjeq, hd.not.mpr hjeq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hj₀]

private lemma sum_range_periodic_shift {M : ℕ} [NeZero M] {f : ℤ → ℂ}
    (hf : Function.Periodic f (M : ℤ)) (s : ℤ) :
    ∑ n ∈ Finset.range M, f ((n : ℤ) + s) = ∑ n ∈ Finset.range M, f (n : ℤ) := by
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr (NeZero.pos M)
  refine Finset.sum_bij (fun n _ ↦ (((n : ℤ) + s) % (M : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro n _
    rw [Finset.mem_range]
    have h0 := Int.emod_nonneg ((n : ℤ) + s) hMpos.ne'
    have hlt := Int.emod_lt_of_pos ((n : ℤ) + s) hMpos
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_range] at hn₁ hn₂
    have h01 := Int.emod_nonneg ((n₁ : ℤ) + s) hMpos.ne'
    have h02 := Int.emod_nonneg ((n₂ : ℤ) + s) hMpos.ne'
    have hmod : ((n₁ : ℤ) + s) % (M : ℤ) = ((n₂ : ℤ) + s) % (M : ℤ) := by omega
    have hz : (((n₁ : ℤ) + s : ℤ) : ZMod M) = (((n₂ : ℤ) + s : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff _ _ M).mpr hmod
    have hz' : (n₁ : ZMod M) = (n₂ : ZMod M) := by simpa [add_right_cancel_iff] using hz
    have hval := congrArg ZMod.val hz'
    rwa [ZMod.val_natCast_of_lt hn₁, ZMod.val_natCast_of_lt hn₂] at hval
  · intro r hr
    rw [Finset.mem_range] at hr
    have h0 := Int.emod_nonneg ((r : ℤ) - s) hMpos.ne'
    have hlt := Int.emod_lt_of_pos ((r : ℤ) - s) hMpos
    refine ⟨(((r : ℤ) - s) % (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg h0, Int.add_emod, Int.emod_emod, ← Int.add_emod,
      show (r : ℤ) - s + s = (r : ℤ) by ring,
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hr), Int.toNat_natCast]
  · intro n _
    have h0 := Int.emod_nonneg ((n : ℤ) + s) hMpos.ne'
    set r : ℤ := ((n : ℤ) + s) % (M : ℤ)
    have hdiv : r + (((n : ℤ) + s) / (M : ℤ)) * (M : ℤ) = (n : ℤ) + s := by
      linarith [Int.emod_add_mul_ediv ((n : ℤ) + s) M]
    have hp := hf.int_mul (((n : ℤ) + s) / (M : ℤ)) r
    simp only [Int.cast_id] at hp
    rw [hdiv] at hp
    rw [Int.toNat_of_nonneg h0, hp]

private lemma inv_sqrt_mul_inv_sqrt (M : ℕ) :
    (Real.sqrt M : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹ = (M : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M),
    Complex.ofReal_natCast]

private lemma conj_exp_two_pi_I_div (M : ℕ) (a b : ℤ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (M : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (M : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  ring

private lemma sum_four_factor {M₁ M₂ : ℕ} (f g₁ g₂ : ℕ → ℕ → ℂ) :
    ∑ l ∈ Finset.range M₁, ∑ m ∈ Finset.range M₂, ∑ n' ∈ Finset.range M₁,
      ∑ k' ∈ Finset.range M₂, f n' k' * (g₁ k' m * g₂ n' l) =
    ∑ n' ∈ Finset.range M₁, ∑ k' ∈ Finset.range M₂,
      f n' k' * ((∑ m ∈ Finset.range M₂, g₁ k' m) * (∑ l ∈ Finset.range M₁, g₂ n' l)) := by
  calc ∑ l ∈ Finset.range M₁, ∑ m ∈ Finset.range M₂, ∑ n' ∈ Finset.range M₁,
        ∑ k' ∈ Finset.range M₂, f n' k' * (g₁ k' m * g₂ n' l)
      = ∑ l ∈ Finset.range M₁, ∑ n' ∈ Finset.range M₁, ∑ m ∈ Finset.range M₂,
          ∑ k' ∈ Finset.range M₂, f n' k' * (g₁ k' m * g₂ n' l) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n' ∈ Finset.range M₁, ∑ l ∈ Finset.range M₁, ∑ k' ∈ Finset.range M₂,
          ∑ m ∈ Finset.range M₂, f n' k' * (g₁ k' m * g₂ n' l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n' ∈ Finset.range M₁, ∑ k' ∈ Finset.range M₂, ∑ l ∈ Finset.range M₁,
          ∑ m ∈ Finset.range M₂, f n' k' * (g₁ k' m * g₂ n' l) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [← mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

private lemma collapse_two_periodicDelta {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (F : ℕ → ℕ → ℂ) (x₁ x₂ : ℤ) :
    ((M₂ * M₁ : ℕ) : ℂ)⁻¹ *
      ∑ a ∈ Finset.range M₁, ∑ b ∈ Finset.range M₂,
        F a b * ((M₂ : ℂ) * periodicDelta M₂ (x₂ - (b : ℤ)) *
          ((M₁ : ℂ) * periodicDelta M₁ (x₁ - (a : ℤ)))) =
      F (x₁ % (M₁ : ℤ)).toNat (x₂ % (M₂ : ℤ)).toNat := by
  have hM12 : ((M₂ * M₁ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne M₂) (NeZero.ne M₁))
  have hinner : ∀ a ∈ Finset.range M₁,
      ∑ b ∈ Finset.range M₂, F a b *
        ((M₂ : ℂ) * periodicDelta M₂ (x₂ - (b : ℤ)) *
          ((M₁ : ℂ) * periodicDelta M₁ (x₁ - (a : ℤ)))) =
      (M₂ : ℂ) * (F a (x₂ % (M₂ : ℤ)).toNat *
        ((M₁ : ℂ) * periodicDelta M₁ (x₁ - (a : ℤ)))) := by
    intro a _
    have hpull :
        ∑ b ∈ Finset.range M₂, F a b *
          ((M₂ : ℂ) * periodicDelta M₂ (x₂ - (b : ℤ)) *
            ((M₁ : ℂ) * periodicDelta M₁ (x₁ - (a : ℤ)))) =
        (∑ b ∈ Finset.range M₂, F a b * ((M₂ : ℂ) * periodicDelta M₂ (x₂ - (b : ℤ)))) *
          ((M₁ : ℂ) * periodicDelta M₁ (x₁ - (a : ℤ))) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpull, sum_range_mul_periodicDelta (M := M₂) (F a) x₂]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_range_mul_periodicDelta (M := M₁) (fun a ↦ F a (x₂ % (M₂ : ℤ)).toNat) x₁]
  calc ((M₂ * M₁ : ℕ) : ℂ)⁻¹ *
        ((M₂ : ℂ) * ((M₁ : ℂ) * F (x₁ % (M₁ : ℤ)).toNat (x₂ % (M₂ : ℤ)).toNat))
      = ((M₂ * M₁ : ℕ) : ℂ)⁻¹ * ((M₂ * M₁ : ℕ) : ℂ) *
          F (x₁ % (M₁ : ℤ)).toNat (x₂ % (M₂ : ℤ)).toNat := by rw [Nat.cast_mul]; ring
    _ = F (x₁ % (M₁ : ℤ)).toNat (x₂ % (M₂ : ℤ)).toNat := by
        rw [inv_mul_cancel₀ hM12, one_mul]

section TransformsAndOperators

/-- Inverse Symplectic Finite Fourier Transform (`overlay.tex:12`, `eq:ISFFT`):
`a_{m,l} = (1/√(KL)) ∑_{n=0}^{L-1} ∑_{k=0}^{K-1} Z[n,k] exp(2π i (mk/K - ln/L))`. -/
noncomputable def isfft (L K : ℕ) (Z : ℤ → ℤ → ℂ) (m l : ℤ) : ℂ :=
  (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
    Z n k * Complex.exp (2 * Real.pi * Complex.I *
      ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ)))

theorem isfft_def (L K : ℕ) (Z : ℤ → ℤ → ℂ) :
    isfft L K Z = fun (m l : ℤ) ↦ (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
        Z n k * Complex.exp (2 * Real.pi * Complex.I *
          ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) := by rfl

@[simp]
theorem isfft_apply (L K : ℕ) (Z : ℤ → ℤ → ℂ) (m l : ℤ) :
    isfft L K Z m l = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
        Z n k * Complex.exp (2 * Real.pi * Complex.I *
          ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) := by rfl

/-- Pulse-shaping OFDM modulator / Heisenberg transform (`overlay.tex:19-22`, `eq:OFDM_mod`):
`s[n] = ∑_{m=0}^{K-1} ∑_{l=0}^{L-1} a[m,l] g_{m,l}[n]`. -/
noncomputable def ofdmMod (L K : ℕ) (g : ℤ → ℂ) (a : ℤ → ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L, a m l * tfShift L g m l n

theorem ofdmMod_def (L K : ℕ) (g : ℤ → ℂ) (a : ℤ → ℤ → ℂ) :
    ofdmMod L K g a = fun n ↦
      ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L, a m l * tfShift L g m l n := by rfl

@[simp]
theorem ofdmMod_apply (L K : ℕ) (g : ℤ → ℂ) (a : ℤ → ℤ → ℂ) (n : ℤ) :
    ofdmMod L K g a n =
      ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L, a m l * tfShift L g m l n := by rfl

/-- When the transmit pulse `g` is `KL`-periodic, the OFDM signal `ofdmMod L K g a` is
`KL`-periodic (`overlay.tex:8`). -/
theorem ofdmMod_periodic {L K : ℕ} {g : ℤ → ℂ} (hg : Function.Periodic g (K * L : ℤ))
    (a : ℤ → ℤ → ℂ) : Function.Periodic (ofdmMod L K g a) (K * L : ℤ) := by
  intro n
  by_cases hL0 : L = 0
  · subst hL0; simp [ofdmMod_apply]
  · have : NeZero L := ⟨hL0⟩
    simp only [ofdmMod_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    simp only [tfShift_apply]
    have harg : n + (K : ℤ) * (L : ℤ) - (m : ℤ) * (L : ℤ) =
        (n - (m : ℤ) * (L : ℤ)) + (K * L : ℤ) := by ring
    rw [harg, hg]
    congr 1
    have hadd := expPhase_add_mul_period L ((l : ℤ) * n) ((l : ℤ) * (K : ℤ))
    rw [show (l : ℤ) * n + (l : ℤ) * (K : ℤ) * (L : ℤ) =
      (l : ℤ) * (n + (K : ℤ) * (L : ℤ)) by ring, expPhase_def, expPhase_def] at hadd
    convert hadd using 2 <;> (push_cast; ring)

/-- Pulse-shaping OFDM demodulator / analysis operator (`overlay.tex:25`, `eq:ofdm_analysis`):
`â[m,l] = ⟨r, γ_{m,l}⟩`. -/
noncomputable def ofdmDemod (L K : ℕ) (γ r : ℤ → ℂ) (m l : ℤ) : ℂ :=
  seqInner (K * L) r (tfShift L γ m l)

theorem ofdmDemod_def (L K : ℕ) (γ r : ℤ → ℂ) :
    ofdmDemod L K γ r = fun m l ↦ seqInner (K * L) r (tfShift L γ m l) := by rfl

@[simp]
theorem ofdmDemod_apply (L K : ℕ) (γ r : ℤ → ℂ) (m l : ℤ) :
    ofdmDemod L K γ r m l = seqInner (K * L) r (tfShift L γ m l) := by rfl

/-- Symplectic Finite Fourier Transform (`overlay.tex:32`, `eq:SFFT`):
`Z_y[n,k] = (1/√(KL)) ∑_{l=0}^{L-1} ∑_{m=0}^{K-1} â[m,l] exp(-2π i (km/K - nl/L))`. -/
noncomputable def sfft (L K : ℕ) (aHat : ℤ → ℤ → ℂ) (n k : ℤ) : ℂ :=
  (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ∑ m ∈ Finset.range K,
    aHat m l * Complex.exp (-(2 * Real.pi * Complex.I *
      ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ))))

theorem sfft_def (L K : ℕ) (aHat : ℤ → ℤ → ℂ) :
    sfft L K aHat = fun (n k : ℤ) ↦ (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
      ∑ l ∈ Finset.range L, ∑ m ∈ Finset.range K,
        aHat m l * Complex.exp (-(2 * Real.pi * Complex.I *
          ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) := by rfl

@[simp]
theorem sfft_apply (L K : ℕ) (aHat : ℤ → ℤ → ℂ) (n k : ℤ) :
    sfft L K aHat n k = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
      ∑ l ∈ Finset.range L, ∑ m ∈ Finset.range K,
        aHat m l * Complex.exp (-(2 * Real.pi * Complex.I *
          ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) := by rfl

/-- General modular evaluation of `sfft L K (isfft L K Z) n k`. -/
theorem sfft_isfft_mod (L K : ℕ) [NeZero L] [NeZero K] (Z : ℤ → ℤ → ℂ) (n k : ℤ) :
    sfft L K (isfft L K Z) n k = Z (n % (L : ℤ)) (k % (K : ℤ)) := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hstep1 :
      sfft L K (isfft L K Z) n k =
      ((K * L : ℕ) : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ∑ m ∈ Finset.range K,
        ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K,
          Z (n' : ℤ) (k' : ℤ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (m : ℂ) /
                (K : ℂ))) *
             Complex.exp (2 * Real.pi * Complex.I * ((n - (n' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                (L : ℂ))) := by
    rw [sfft_apply]
    have hpull : ∀ l m : ℕ,
        isfft L K Z m l * Complex.exp (-(2 * Real.pi * Complex.I *
            ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) =
          (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ n' ∈ Finset.range L, ∑ k' ∈ Finset.range K,
            Z (n' : ℤ) (k' : ℤ) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (m : ℂ) /
                  (K : ℂ))) *
               Complex.exp (2 * Real.pi * Complex.I * ((n - (n' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                  (L : ℂ))) := by
      intro l m
      rw [isfft_apply, mul_assoc]
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, inv_sqrt_mul_inv_sqrt]
  rw [hstep1, sum_four_factor]
  simp_rw [sum_exp_neg_two_pi_I_mul_div K, sum_exp_pos_two_pi_I_mul_div L]
  rw [collapse_two_periodicDelta (fun n' k' ↦ Z (n' : ℤ) (k' : ℤ)) n k,
    Int.toNat_of_nonneg (Int.emod_nonneg n hLpos.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg k hKpos.ne')]

/-- General modular evaluation of `isfft L K (sfft L K a) m l`. -/
theorem isfft_sfft_mod (L K : ℕ) [NeZero L] [NeZero K] (a : ℤ → ℤ → ℂ) (m l : ℤ) :
    isfft L K (sfft L K a) m l = a (m % (K : ℤ)) (l % (L : ℤ)) := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hstep1 :
      isfft L K (sfft L K a) m l =
      ((K * L : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
        ∑ l' ∈ Finset.range L, ∑ m' ∈ Finset.range K,
          a (m' : ℤ) (l' : ℤ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((m - (m' : ℤ) : ℤ) : ℂ) * (k : ℂ) /
                (K : ℂ)) *
             Complex.exp (-(2 * Real.pi * Complex.I * ((l - (l' : ℤ) : ℤ) : ℂ) * (n : ℂ) /
                (L : ℂ)))) := by
    rw [isfft_apply]
    have hpull : ∀ n k : ℕ,
        sfft L K a n k * Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
          (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ l' ∈ Finset.range L, ∑ m' ∈ Finset.range K,
            a (m' : ℤ) (l' : ℤ) *
              (Complex.exp (2 * Real.pi * Complex.I * ((m - (m' : ℤ) : ℤ) : ℂ) * (k : ℂ) /
                  (K : ℂ)) *
               Complex.exp (-(2 * Real.pi * Complex.I * ((l - (l' : ℤ) : ℤ) : ℂ) * (n : ℂ) /
                  (L : ℂ)))) := by
      intro n k
      rw [sfft_apply, mul_assoc]
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, inv_sqrt_mul_inv_sqrt]
  rw [hstep1, sum_four_factor]
  simp_rw [sum_exp_pos_two_pi_I_mul_div K, sum_exp_neg_two_pi_I_mul_div L]
  rw [collapse_two_periodicDelta (fun l' m' ↦ a (m' : ℤ) (l' : ℤ)) l m,
    Int.toNat_of_nonneg (Int.emod_nonneg m hKpos.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg l hLpos.ne')]

/-- SFFT is the left inverse of ISFFT on `[0, L) × [0, K)` (`overlay.tex:32`). -/
theorem sfft_isfft (L K : ℕ) [NeZero L] [NeZero K] (Z : ℤ → ℤ → ℂ)
    {n k : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (hk0 : 0 ≤ k) (hkK : k < K) :
    sfft L K (isfft L K Z) n k = Z n k := by
  rw [sfft_isfft_mod, Int.emod_eq_of_lt hn0 hnL, Int.emod_eq_of_lt hk0 hkK]

/-- ISFFT is the left inverse of SFFT on `[0, K) × [0, L)` (`overlay.tex:12, 32`). -/
theorem isfft_sfft (L K : ℕ) [NeZero L] [NeZero K] (a : ℤ → ℤ → ℂ)
    {m l : ℤ} (hm0 : 0 ≤ m) (hmK : m < K) (hl0 : 0 ≤ l) (hlL : l < L) :
    isfft L K (sfft L K a) m l = a m l := by
  rw [isfft_sfft_mod, Int.emod_eq_of_lt hm0 hmK, Int.emod_eq_of_lt hl0 hlL]

/-- Mutual inversion of `sfft` and `isfft` on fundamental blocks (`overlay.tex:12, 32`). -/
theorem sfft_isfft_cancel (L K : ℕ) [NeZero L] [NeZero K] (Z a : ℤ → ℤ → ℂ) :
    (∀ n k : ℤ, 0 ≤ n → n < L → 0 ≤ k → k < K →
      sfft L K (isfft L K Z) n k = Z n k) ∧
    (∀ m l : ℤ, 0 ≤ m → m < K → 0 ≤ l → l < L →
      isfft L K (sfft L K a) m l = a m l) :=
  ⟨fun _ _ hn0 hnL hk0 hkK ↦ sfft_isfft L K Z hn0 hnL hk0 hkK,
   fun _ _ hm0 hmK hl0 hlL ↦ isfft_sfft L K a hm0 hmK hl0 hlL⟩

end TransformsAndOperators

section Biorthogonality

/-- Time-frequency biorthogonality condition for `KL`-periodic transmit and receive pulses `g`, `γ`
(`overlay.tex:39`, `eq:biorthogonality`): `⟨g, γ_{m,l}⟩ = δ[m] δ[l]` for `0 ≤ m < K, 0 ≤ l < L`. -/
def IsBiorthogonalPulses (L K : ℕ) (g γ : ℤ → ℂ) : Prop :=
  ∀ m l : ℤ, 0 ≤ m → m < K → 0 ≤ l → l < L →
    seqInner (K * L) g (tfShift L γ m l) = kroneckerDelta m * kroneckerDelta l

theorem isBiorthogonalPulses_def (L K : ℕ) (g γ : ℤ → ℂ) :
    IsBiorthogonalPulses L K g γ =
      (∀ m l : ℤ, 0 ≤ m → m < K → 0 ≤ l → l < L →
        seqInner (K * L) g (tfShift L γ m l) = kroneckerDelta m * kroneckerDelta l) := by rfl

@[simp]
theorem isBiorthogonalPulses_iff (L K : ℕ) (g γ : ℤ → ℂ) :
    IsBiorthogonalPulses L K g γ ↔
      (∀ m l : ℤ, 0 ≤ m → m < K → 0 ≤ l → l < L →
        seqInner (K * L) g (tfShift L γ m l) = kroneckerDelta m * kroneckerDelta l) := Iff.rfl

/-- Periodicity of `tfShift L γ m l` in the shift parameters `(m, l)` modulo `(K, L)` when `γ` is
`KL`-periodic. -/
theorem tfShift_periodic_indices {L K : ℕ} [NeZero L] {γ : ℤ → ℂ}
    (hγ : Function.Periodic γ (K * L : ℤ)) (m l q₁ q₂ n : ℤ) :
    tfShift L γ (m + q₁ * K) (l + q₂ * L) n = tfShift L γ m l n := by
  simp only [tfShift_apply]
  have hγ_eq : γ (n - (m + q₁ * (K : ℤ)) * (L : ℤ)) = γ (n - m * (L : ℤ)) := by
    rw [show n - (m + q₁ * (K : ℤ)) * (L : ℤ) = (n - m * (L : ℤ)) + (-q₁) * (K * L : ℤ) by ring]
    simpa only [Int.cast_id] using hγ.int_mul (-q₁) (n - m * (L : ℤ))
  have hexp_eq :
      Complex.exp (2 * Real.pi * Complex.I * ((l + q₂ * (L : ℤ) : ℤ) : ℂ) * (n : ℂ) / (L : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) := by
    have hadd := expPhase_add_mul_period L (l * n) (q₂ * n)
    rw [expPhase_def, expPhase_def] at hadd
    convert hadd using 2 <;> (push_cast; ring)
  rw [hγ_eq, hexp_eq]

/-- Shift invariance of the TF inner product: `⟨g_{m,l}, γ_{m₀,l₀}⟩ = ⟨g, γ_{m₀ - m, l₀ - l}⟩`
for `KL`-periodic pulses `g`, `γ`. -/
theorem seqInner_tfShift_eq {L K : ℕ} [NeZero L] [NeZero K] {g γ : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (hγ : Function.Periodic γ (K * L : ℤ))
    (m l m₀ l₀ : ℤ) :
    seqInner (K * L) (tfShift L g m l) (tfShift L γ m₀ l₀) =
      seqInner (K * L) g (tfShift L γ (m₀ - m) (l₀ - l)) := by
  have hneKL : NeZero (K * L) := ⟨Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne L)⟩
  let F : ℤ → ℂ := fun n ↦
    g (n - m * (L : ℤ)) * star (γ (n - m₀ * (L : ℤ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((l - l₀ : ℤ) : ℂ) * (n : ℂ) / (L : ℂ))
  have hF_per : Function.Periodic F ((K * L : ℕ) : ℤ) := by
    intro n
    simp only [F]
    have hg_eq : g (n + ((K * L : ℕ) : ℤ) - m * (L : ℤ)) = g (n - m * (L : ℤ)) := by
      rw [show n + ((K * L : ℕ) : ℤ) - m * (L : ℤ) = (n - m * (L : ℤ)) + (K * L : ℤ) by
        push_cast; ring]
      exact hg (n - m * (L : ℤ))
    have hγ_eq : γ (n + ((K * L : ℕ) : ℤ) - m₀ * (L : ℤ)) = γ (n - m₀ * (L : ℤ)) := by
      rw [show n + ((K * L : ℕ) : ℤ) - m₀ * (L : ℤ) = (n - m₀ * (L : ℤ)) + (K * L : ℤ) by
        push_cast; ring]
      exact hγ (n - m₀ * (L : ℤ))
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * ((l - l₀ : ℤ) : ℂ) *
            ((n + ((K * L : ℕ) : ℤ) : ℤ) : ℂ) / (L : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((l - l₀ : ℤ) : ℂ) * (n : ℂ) / (L : ℂ)) := by
      have hadd := expPhase_add_mul_period L ((l - l₀) * n) ((l - l₀) * (K : ℤ))
      rw [expPhase_def, expPhase_def] at hadd
      convert hadd using 2 <;> (push_cast; ring)
    rw [hg_eq, hγ_eq, hexp_eq]
  have h1 : seqInner (K * L) (tfShift L g m l) (tfShift L γ m₀ l₀) =
      ∑ n ∈ Finset.range (K * L), F (n : ℤ) := by
    rw [seqInner_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [tfShift_apply, star_mul', conj_exp_two_pi_I_div, F]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h2 : seqInner (K * L) g (tfShift L γ (m₀ - m) (l₀ - l)) =
      ∑ n ∈ Finset.range (K * L), F ((n : ℤ) + m * (L : ℤ)) := by
    rw [seqInner_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [tfShift_apply, star_mul', conj_exp_two_pi_I_div, F]
    have hg_eq : (n : ℤ) + m * (L : ℤ) - m * (L : ℤ) = (n : ℤ) := by ring
    have hγ_eq : (n : ℤ) + m * (L : ℤ) - m₀ * (L : ℤ) = (n : ℤ) - (m₀ - m) * (L : ℤ) := by ring
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * ((l - l₀ : ℤ) : ℂ) *
            (((n : ℤ) + m * (L : ℤ) : ℤ) : ℂ) / (L : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * ((l₀ - l : ℤ) : ℂ) * ((n : ℤ) : ℂ) /
            (L : ℂ))) := by
      have hadd := expPhase_add_mul_period L ((l - l₀) * (n : ℤ)) ((l - l₀) * m)
      rw [expPhase_def, expPhase_def] at hadd
      rw [show Complex.exp (2 * Real.pi * Complex.I * ((l - l₀ : ℤ) : ℂ) *
            (((n : ℤ) + m * (L : ℤ) : ℤ) : ℂ) / (L : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            (((l - l₀) * (n : ℤ) + (l - l₀) * m * (L : ℤ) : ℤ) : ℂ) / (L : ℂ)) by
          congr 1; push_cast; ring, hadd]
      congr 1; push_cast; ring
    rw [hg_eq, hγ_eq, hexp_eq, ← mul_assoc]
  rw [h1, h2, sum_range_periodic_shift hF_per (m * (L : ℤ))]

/-- In the absence of a channel (`r = s`), pulse-shaping OFDM demodulation recovers the TF
symbols `a[m₀, l₀]` whenever `g` and `γ` are `KL`-periodic and biorthogonal
(`overlay.tex:37-40`). -/
theorem ofdmDemod_ofdmMod_eq_of_isBiorthogonal {L K : ℕ} [NeZero L] [NeZero K]
    {g γ : ℤ → ℂ} (hg : Function.Periodic g (K * L : ℤ)) (hγ : Function.Periodic γ (K * L : ℤ))
    (hb : IsBiorthogonalPulses L K g γ) (a : ℤ → ℤ → ℂ)
    {m₀ l₀ : ℤ} (hm₀ : 0 ≤ m₀) (hm₀K : m₀ < K) (hl₀ : 0 ≤ l₀) (hl₀L : l₀ < L) :
    ofdmDemod L K γ (ofdmMod L K g a) m₀ l₀ = a m₀ l₀ := by
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hm₀_nat : m₀.toNat ∈ Finset.range K := by rw [Finset.mem_range]; omega
  have hl₀_nat : l₀.toNat ∈ Finset.range L := by rw [Finset.mem_range]; omega
  rw [ofdmDemod_apply, seqInner_apply]
  have hlin :
      ∑ n ∈ Finset.range (K * L),
        ofdmMod L K g a (n : ℤ) * star (tfShift L γ m₀ l₀ (n : ℤ)) =
      ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L,
        a (m : ℤ) (l : ℤ) * seqInner (K * L) (tfShift L g m l) (tfShift L γ m₀ l₀) := by
    simp only [ofdmMod_apply, Finset.sum_mul, Finset.mul_sum, seqInner_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hlin]
  have hterm : ∀ m ∈ Finset.range K, ∀ l ∈ Finset.range L,
      a (m : ℤ) (l : ℤ) * seqInner (K * L) (tfShift L g m l) (tfShift L γ m₀ l₀) =
        if m = m₀.toNat then (if l = l₀.toNat then a m₀ l₀ else 0) else 0 := by
    intro m hm l hl
    have hm_lt : m < K := Finset.mem_range.mp hm
    have hl_lt : l < L := Finset.mem_range.mp hl
    rw [seqInner_tfShift_eq hg hγ]
    set dm := (m₀ - (m : ℤ)) % (K : ℤ)
    set dl := (l₀ - (l : ℤ)) % (L : ℤ)
    have hshift_eq : seqInner (K * L) g (tfShift L γ (m₀ - (m : ℤ)) (l₀ - (l : ℤ))) =
        seqInner (K * L) g (tfShift L γ dm dl) := by
      rw [seqInner_apply, seqInner_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      have hdm : dm + ((m₀ - (m : ℤ)) / (K : ℤ)) * (K : ℤ) = m₀ - (m : ℤ) := by
        linarith [Int.emod_add_mul_ediv (m₀ - (m : ℤ)) K]
      have hdl : dl + ((l₀ - (l : ℤ)) / (L : ℤ)) * (L : ℤ) = l₀ - (l : ℤ) := by
        linarith [Int.emod_add_mul_ediv (l₀ - (l : ℤ)) L]
      rw [← hdm, ← hdl]
      exact tfShift_periodic_indices hγ dm dl ((m₀ - (m : ℤ)) / K) ((l₀ - (l : ℤ)) / L) n
    rw [hshift_eq, hb dm dl (Int.emod_nonneg _ hKpos.ne') (Int.emod_lt_of_pos _ hKpos)
      (Int.emod_nonneg _ hLpos.ne') (Int.emod_lt_of_pos _ hLpos)]
    have hdm_iff : dm = 0 ↔ m = m₀.toNat := by
      have hd := dvd_sub_nat_iff_eq_emod m₀ hm_lt
      rw [Int.emod_eq_of_lt hm₀ hm₀K, Int.dvd_iff_emod_eq_zero] at hd
      exact hd.trans (by omega)
    have hdl_iff : dl = 0 ↔ l = l₀.toNat := by
      have hd := dvd_sub_nat_iff_eq_emod l₀ hl_lt
      rw [Int.emod_eq_of_lt hl₀ hl₀L, Int.dvd_iff_emod_eq_zero] at hd
      exact hd.trans (by omega)
    by_cases hmeq : m = m₀.toNat <;> by_cases hleq : l = l₀.toNat
    · simp [hmeq, hleq, hdm_iff.mpr hmeq, hdl_iff.mpr hleq,
        Int.toNat_of_nonneg hm₀, Int.toNat_of_nonneg hl₀]
    · simp [hmeq, hleq, mt hdl_iff.mp hleq]
    · simp [hmeq, mt hdm_iff.mp hmeq]
    · simp [hmeq, mt hdm_iff.mp hmeq]
  have houter : ∀ m ∈ Finset.range K,
      ∑ l ∈ Finset.range L,
        a (m : ℤ) (l : ℤ) * seqInner (K * L) (tfShift L g m l) (tfShift L γ m₀ l₀) =
        if m = m₀.toNat then a m₀ l₀ else 0 := by
    intro m hm
    rw [Finset.sum_congr rfl (hterm m hm)]
    by_cases hmeq : m = m₀.toNat
    · simp [hmeq, hl₀_nat]
    · simp [hmeq]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  simp [hm₀_nat]

end Biorthogonality

section RectangularPulses

/-- `KL`-periodic rectangular pulse (`overlay.tex:46-49`): equals `1/√L` on `[0, L)` mod `KL`,
and `0` on `[L, KL)` mod `KL`. -/
noncomputable def rectPulse (L K : ℕ) (n : ℤ) : ℂ :=
  if (n % (K * L : ℤ)) < L then (Real.sqrt L : ℂ)⁻¹ else 0

theorem rectPulse_def (L K : ℕ) :
    rectPulse L K = fun n ↦
      if (n % (K * L : ℤ)) < L then (Real.sqrt L : ℂ)⁻¹ else 0 := by rfl

@[simp]
theorem rectPulse_apply (L K : ℕ) (n : ℤ) :
    rectPulse L K n = if (n % (K * L : ℤ)) < L then (Real.sqrt L : ℂ)⁻¹ else 0 := by rfl

/-- The rectangular pulse `rectPulse L K` is `KL`-periodic (`overlay.tex:8`). -/
theorem rectPulse_periodic (L K : ℕ) : Function.Periodic (rectPulse L K) (K * L : ℤ) := by
  intro n; simp only [rectPulse_apply, Int.add_emod_right]

/-- Evaluation of `rectPulse L K` on `[0, L)`. -/
theorem rectPulse_of_lt {L K : ℕ} [NeZero K] {n : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) :
    rectPulse L K n = (Real.sqrt L : ℂ)⁻¹ := by
  have hnKL : n < (K * L : ℤ) := by nlinarith [NeZero.pos K]
  rw [rectPulse_apply, Int.emod_eq_of_lt hn0 hnKL]; simp [hnL]

/-- Evaluation of `rectPulse L K` on `[L, KL)`. -/
theorem rectPulse_of_ge_lt {L K : ℕ} {n : ℤ} (hnL : (L : ℤ) ≤ n) (hnKL : n < (K * L : ℤ)) :
    rectPulse L K n = 0 := by
  rw [rectPulse_apply, Int.emod_eq_of_lt (le_trans (Int.natCast_nonneg L) hnL) hnKL]
  simp [not_lt.mpr hnL]

/-- Discrete Zak transform of the rectangular pulse (`overlay.tex:58`):
`Z_γ[n,k] = exp(2π i k ⌊n/L⌋ / K) / √(KL)`, reducing to `1/√(KL)` on `0 ≤ n < L`. -/
theorem dzt_rectPulse (L K : ℕ) [NeZero L] [NeZero K] (n k : ℤ) :
    dzt L K (rectPulse L K) n k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((n / (L : ℤ) : ℤ) : ℂ) / (K : ℂ)) *
        (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ := by
  have hsqrt : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg K), Nat.cast_mul]
  rw [dzt_of_support_lt (rectPulse_periodic L K)
    (fun _ hr0 hrL ↦ rectPulse_of_lt hr0 hrL)
    (fun _ hrL hrKL ↦ rectPulse_of_ge_lt hrL hrKL) n k, mul_assoc, hsqrt]

theorem dzt_rectPulse_of_lt (L K : ℕ) [NeZero L] [NeZero K] {n : ℤ} (hn0 : 0 ≤ n)
    (hnL : n < L) (k : ℤ) :
    dzt L K (rectPulse L K) n k = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ := by
  rw [dzt_rectPulse, Int.ediv_eq_zero_of_lt hn0 hnL]; simp

/-- The rectangular pulse `rectPulse L K` is self-biorthogonal (`overlay.tex:39, 46-49`). -/
theorem isBiorthogonal_rectPulse (L K : ℕ) [NeZero L] [NeZero K] :
    IsBiorthogonalPulses L K (rectPulse L K) (rectPulse L K) := by
  intro m l hm0 hmK hl0 hlL
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsq : (Real.sqrt L : ℂ)⁻¹ * star ((Real.sqrt L : ℂ)⁻¹) = (L : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, inv_sqrt_mul_inv_sqrt]
  rw [seqInner_apply]
  have hsplit :
      ∑ n ∈ Finset.range (K * L),
        rectPulse L K (n : ℤ) * star (tfShift L (rectPulse L K) m l (n : ℤ)) =
      ∑ n ∈ Finset.range L,
        rectPulse L K (n : ℤ) * star (tfShift L (rectPulse L K) m l (n : ℤ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_mul_of_pos_left L (NeZero.pos K)), add_eq_left]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [rectPulse_of_ge_lt (Int.ofNat_le.mpr hn.1) (by exact_mod_cast hn.2), zero_mul]
  rw [hsplit]
  by_cases hm0_eq : m = 0
  · subst hm0_eq
    have hterm : ∀ n ∈ Finset.range L,
        rectPulse L K (n : ℤ) * star (tfShift L (rectPulse L K) 0 l (n : ℤ)) =
          (L : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))) := by
      intro n hn
      have hrec := rectPulse_of_lt (K := K) (Int.natCast_nonneg n)
        (Int.ofNat_lt.mpr (Finset.mem_range.mp hn))
      rw [tfShift_apply, zero_mul, sub_zero, hrec, star_mul', ← mul_assoc, hsq,
        conj_exp_two_pi_I_div]
      simp only [Int.cast_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_exp_neg_two_pi_I_mul_div L l,
      periodicDelta_apply, ← mul_assoc, inv_mul_cancel₀ hL, one_mul, kroneckerDelta_zero, one_mul]
    have hdl : (L : ℤ) ∣ l ↔ l = 0 := by
      constructor
      · intro hd; by_contra hne; have := Int.le_of_dvd (by omega) hd; omega
      · intro h0; subst h0; exact dvd_zero _
    simp [kroneckerDelta_apply, hdl]
  · have hzero : ∀ n ∈ Finset.range L,
        rectPulse L K (n : ℤ) * star (tfShift L (rectPulse L K) m l (n : ℤ)) = 0 := by
      intro n hn
      have hnL : n < L := Finset.mem_range.mp hn
      have hlo : 0 ≤ (n : ℤ) + ((K : ℤ) - m) * (L : ℤ) := by
        have : 1 ≤ (K : ℤ) - m := by omega
        nlinarith [Int.natCast_nonneg n, NeZero.pos L]
      have hhi : (n : ℤ) + ((K : ℤ) - m) * (L : ℤ) < (K * L : ℤ) := by
        have : (K : ℤ) - m ≤ (K : ℤ) - 1 := by omega
        nlinarith [Int.ofNat_lt.mpr hnL]
      have hmod : ((n : ℤ) - m * (L : ℤ)) % (K * L : ℤ) =
          (n : ℤ) + ((K : ℤ) - m) * (L : ℤ) := by
        rw [show (n : ℤ) - m * (L : ℤ) =
            ((n : ℤ) + ((K : ℤ) - m) * (L : ℤ)) + (-1) * (K * L : ℤ) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo hhi]
      have hgeL : (L : ℤ) ≤ ((n : ℤ) - m * (L : ℤ)) % (K * L : ℤ) := by
        rw [hmod]; have : 1 ≤ (K : ℤ) - m := by omega
        nlinarith [Int.natCast_nonneg n, NeZero.pos L]
      simp only [tfShift_apply, rectPulse_apply, not_lt.mpr hgeL, ↓reduceIte, zero_mul, star_zero,
        mul_zero]
    rw [Finset.sum_eq_zero hzero]
    simp [hm0_eq]

/-- Rectangular pulse OFDM synthesis (`overlay.tex:53`, `eq:OFDM_rect` — repaired without the
extraneous `∑ m` and with exponent `l/L`):
`ofdmMod L K (rectPulse L K) a (n + mL) = (1/√L) ∑_{l=0}^{L-1} a[m,l] exp(2π i l n / L)`. -/
theorem ofdmMod_rectPulse_eq_idft {L K : ℕ} [NeZero L] [NeZero K] (a : ℤ → ℤ → ℂ)
    {n m : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (hm0 : 0 ≤ m) (hmK : m < K) :
    ofdmMod L K (rectPulse L K) a (n + m * L) =
      (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
        a m l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) := by
  have hm_nat : m.toNat ∈ Finset.range K := by rw [Finset.mem_range]; omega
  rw [ofdmMod_apply]
  have hterm : ∀ m' ∈ Finset.range K,
      ∑ l ∈ Finset.range L, a (m' : ℤ) (l : ℤ) * tfShift L (rectPulse L K) m' l (n + m * L) =
        if m' = m.toNat then
          (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
            a m l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))
        else 0 := by
    intro m' hm'
    have hm'_lt : m' < K := Finset.mem_range.mp hm'
    by_cases hmeq : m' = m.toNat
    · have hm'Z : (m' : ℤ) = m := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmeq h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tfShift_apply, hm'Z, show n + m * (L : ℤ) - m * (L : ℤ) = n by ring,
        rectPulse_of_lt hn0 hnL]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * ((l : ℤ) : ℂ) * ((n + m * (L : ℤ) : ℤ) : ℂ) /
              (L : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) := by
        have hadd := expPhase_add_mul_period L ((l : ℤ) * n) ((l : ℤ) * m)
        rw [expPhase_def, expPhase_def] at hadd
        convert hadd using 2 <;> (push_cast; ring)
      rw [hexp, mul_left_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmeq)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
      set q := (m - (m' : ℤ)) % (K : ℤ)
      have hq_pos : 1 ≤ q := by
        by_contra hle
        have hq0 : q = 0 := by have := Int.emod_nonneg (m - (m' : ℤ)) hKpos.ne'; omega
        have hd := (dvd_sub_nat_iff_eq_emod m hm'_lt).mp (Int.dvd_of_emod_eq_zero hq0)
        rw [Int.emod_eq_of_lt hm0 hmK] at hd
        exact hmeq (by omega)
      have hdiv : q + ((m - (m' : ℤ)) / (K : ℤ)) * (K : ℤ) = m - (m' : ℤ) := by
        linarith [Int.emod_add_mul_ediv (m - (m' : ℤ)) K]
      have hlo : 0 ≤ n + q * (L : ℤ) := by nlinarith [NeZero.pos L]
      have hhi : n + q * (L : ℤ) < (K * L : ℤ) := by
        have : q + 1 ≤ (K : ℤ) := by have := Int.emod_lt_of_pos (m - (m' : ℤ)) hKpos; omega
        nlinarith
      have hmod : (n + m * (L : ℤ) - (m' : ℤ) * (L : ℤ)) % (K * L : ℤ) = n + q * (L : ℤ) := by
        rw [show n + m * (L : ℤ) - (m' : ℤ) * (L : ℤ) =
            (n + q * (L : ℤ)) + ((m - (m' : ℤ)) / (K : ℤ)) * (K * L : ℤ) by
            linear_combination -(L : ℤ) * hdiv,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo hhi]
      have hgeL : (L : ℤ) ≤ (n + m * (L : ℤ) - (m' : ℤ) * (L : ℤ)) % (K * L : ℤ) := by
        rw [hmod]; nlinarith
      rw [tfShift_apply, rectPulse_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgeL)), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hm_nat]

/-- Rectangular pulse OFDM synthesis of an ISFFT frame yields the IDZT
(`overlay.tex:54`, `eq:OFDM_IDZT`). -/
theorem ofdmMod_rectPulse_isfft_eq_idzt {L K : ℕ} [NeZero L] [NeZero K] (Z : ℤ → ℤ → ℂ)
    {n m : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (hm0 : 0 ≤ m) (hmK : m < K) :
    ofdmMod L K (rectPulse L K) (isfft L K Z) (n + m * L) =
      (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
        Z n k * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsqrt : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ =
      (Real.sqrt K : ℂ)⁻¹ * (L : ℂ)⁻¹ := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg K), Complex.ofReal_mul, mul_inv,
      mul_left_comm, inv_sqrt_mul_inv_sqrt, mul_comm]
  rw [ofdmMod_rectPulse_eq_idft (isfft L K Z) hn0 hnL hm0 hmK]
  have hpull :
      ∑ l ∈ Finset.range L,
        isfft L K Z m l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) =
      (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
        ∑ n' ∈ Finset.range L, ∑ k ∈ Finset.range K,
          Z (n' : ℤ) (k : ℤ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) *
            ∑ l ∈ Finset.range L,
              Complex.exp (2 * Real.pi * Complex.I * ((n - (n' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                (L : ℂ)) := by
    have hstep : ∀ l ∈ Finset.range L,
        isfft L K Z m l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) =
          (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ∑ n' ∈ Finset.range L, ∑ k ∈ Finset.range K,
            Z (n' : ℤ) (k : ℤ) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((n - (n' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
                (L : ℂ)) := by
      intro l _
      rw [isfft_apply, mul_assoc]
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc (Z (n' : ℤ) (k : ℤ)), ← Complex.exp_add,
        mul_assoc (Z (n' : ℤ) (k : ℤ)), ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hpull, ← mul_assoc, hsqrt, mul_assoc]
  congr 1
  simp_rw [sum_exp_pos_two_pi_I_mul_div L]
  have hcol : ∀ n' ∈ Finset.range L,
      ∑ k ∈ Finset.range K,
        Z (n' : ℤ) (k : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) *
          ((L : ℂ) * periodicDelta L (n - (n' : ℤ))) =
      (∑ k ∈ Finset.range K,
        Z (n' : ℤ) (k : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ))) *
        ((L : ℂ) * periodicDelta L (n - (n' : ℤ))) :=
    fun n' _ ↦ (Finset.sum_mul _ _ _).symm
  rw [Finset.sum_congr rfl hcol,
    sum_range_mul_periodicDelta (M := L) (fun n' ↦ ∑ k ∈ Finset.range K,
      Z (n' : ℤ) (k : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ))) n,
    ← mul_assoc, inv_mul_cancel₀ hL, one_mul, Int.emod_eq_of_lt hn0 hnL, Int.toNat_of_nonneg hn0]

/-- Combined rectangular pulse overlay-to-IDZT theorem (`overlay.tex:53-54`, `eq:OFDM_rect`
repaired and `eq:OFDM_IDZT`). -/
theorem ofdmMod_rectPulse_eq_idzt {L K : ℕ} [NeZero L] [NeZero K] (a Z : ℤ → ℤ → ℂ)
    {n m : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (hm0 : 0 ≤ m) (hmK : m < K) :
    ofdmMod L K (rectPulse L K) a (n + m * L) =
      (Real.sqrt L : ℂ)⁻¹ * ∑ l ∈ Finset.range L,
        a m l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) ∧
    ofdmMod L K (rectPulse L K) (isfft L K Z) (n + m * L) =
      (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
        Z n k * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) :=
  ⟨ofdmMod_rectPulse_eq_idft a hn0 hnL hm0 hmK,
   ofdmMod_rectPulse_isfft_eq_idzt Z hn0 hnL hm0 hmK⟩

/-- Rectangular pulse OFDM demodulation followed by SFFT equals the DZT on `[0, L)`
(`overlay.tex:62, 67`, `eq:SFFT_derivation`). -/
theorem sfft_ofdmDemod_rectPulse_eq_dzt {L K : ℕ} [NeZero L] [NeZero K] (y : ℤ → ℂ)
    {n : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (k : ℤ) :
    sfft L K (ofdmDemod L K (rectPulse L K) y) n k = dzt L K y n k := by
  let y' : ℤ → ℂ := fun t ↦ y (t % ((K * L : ℕ) : ℤ))
  have hy'_per : Function.Periodic y' (K * L : ℤ) := by
    intro t
    simp only [y', show t + (K : ℤ) * (L : ℤ) = t + ((K * L : ℕ) : ℤ) by push_cast; ring,
      Int.add_emod_right]
  have hy'_eq : ∀ t : ℤ, 0 ≤ t → t < ((K * L : ℕ) : ℤ) → y' t = y t :=
    fun t ht0 htKL ↦ by simp only [y', Int.emod_eq_of_lt ht0 htKL]
  have hdzt_eq : dzt L K y' n k = dzt L K y n k := by
    rw [dzt_apply, dzt_apply]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_lt : l < K := Finset.mem_range.mp hl
    have hlo : 0 ≤ n + (l : ℤ) * (L : ℤ) := by nlinarith [Int.natCast_nonneg l]
    have hhi : n + (l : ℤ) * (L : ℤ) < ((K * L : ℕ) : ℤ) := by
      have : (l : ℤ) + 1 ≤ (K : ℤ) := by omega
      push_cast; nlinarith
    rw [hy'_eq _ hlo hhi]
  have hdemod_eq : ∀ m l : ℤ,
      ofdmDemod L K (rectPulse L K) y m l = ofdmDemod L K (rectPulse L K) y' m l := by
    intro m l
    simp only [ofdmDemod_apply, seqInner_apply]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hy'_eq (t : ℤ) (Int.natCast_nonneg t) (Int.ofNat_lt.mpr (Finset.mem_range.mp ht))]
  have hprod := dzt_mul_conj_eq_sum_seqInner hy'_per (rectPulse_periodic L K) n k
  have hdzt_rect : star (dzt L K (rectPulse L K) n k) = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ := by
    rw [dzt_rectPulse_of_lt L K hn0 hnL k, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hsqrt_ne : (Real.sqrt (K * L : ℕ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos K) (NeZero.pos L)))).ne'
  have hmul : (Real.sqrt (K * L : ℕ) : ℂ) * ((K * L : ℕ) : ℂ)⁻¹ =
      (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ := by
    rw [← inv_sqrt_mul_inv_sqrt, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [hdzt_rect] at hprod
  have hscaled := congrArg ((Real.sqrt (K * L : ℕ) : ℂ) * ·) hprod
  have hleft :
      (Real.sqrt (K * L : ℕ) : ℂ) * (dzt L K y' n k * (Real.sqrt (K * L : ℕ) : ℂ)⁻¹) =
        dzt L K y n k := by
    rw [mul_left_comm, mul_inv_cancel₀ hsqrt_ne, mul_one, hdzt_eq]
  rw [hleft, ← mul_assoc, hmul] at hscaled
  rw [sfft_apply, Finset.sum_comm]
  convert hscaled.symm using 2
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hdemod_eq m l, ofdmDemod_apply]

end RectangularPulses

section NonrectangularPulses

private lemma sum_pulse_mul_exp_eq_sqrt_mul_dzt {L K : ℕ} [NeZero K] {g : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (n k : ℤ) :
    ∑ m ∈ Finset.range K,
      g (n - (m : ℤ) * (L : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) =
      (Real.sqrt K : ℂ) * dzt L K g n k := by
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hsK0 : (Real.sqrt K : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne'
  rw [dzt_apply, ← mul_assoc, mul_inv_cancel₀ hsK0, one_mul]
  refine Finset.sum_bij (fun m _ ↦ ((- (m : ℤ)) % (K : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_range]
    have h0 := Int.emod_nonneg (-(m : ℤ)) hKpos.ne'
    have hlt := Int.emod_lt_of_pos (-(m : ℤ)) hKpos
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_range] at hm₁ hm₂
    have h01 := Int.emod_nonneg (-(m₁ : ℤ)) hKpos.ne'
    have h02 := Int.emod_nonneg (-(m₂ : ℤ)) hKpos.ne'
    have hmod : (-(m₁ : ℤ)) % (K : ℤ) = (-(m₂ : ℤ)) % (K : ℤ) := by omega
    have hz : ((-(m₁ : ℤ) : ℤ) : ZMod K) = ((-(m₂ : ℤ) : ℤ) : ZMod K) :=
      (ZMod.intCast_eq_intCast_iff _ _ K).mpr hmod
    have hz' : (m₁ : ZMod K) = (m₂ : ZMod K) := by simpa using hz
    have hval := congrArg ZMod.val hz'
    rwa [ZMod.val_natCast_of_lt hm₁, ZMod.val_natCast_of_lt hm₂] at hval
  · intro l hl
    rw [Finset.mem_range] at hl
    have h0 := Int.emod_nonneg (-(l : ℤ)) hKpos.ne'
    have hlt := Int.emod_lt_of_pos (-(l : ℤ)) hKpos
    refine ⟨((-(l : ℤ)) % (K : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg h0, ← Int.zero_sub, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
      zero_sub, neg_neg, Int.emod_eq_of_lt (Int.natCast_nonneg l) (Int.ofNat_lt.mpr hl),
      Int.toNat_natCast]
  · intro m _
    have h0 := Int.emod_nonneg (-(m : ℤ)) hKpos.ne'
    set l' : ℤ := (-(m : ℤ)) % (K : ℤ)
    set q : ℤ := (-(m : ℤ)) / (K : ℤ)
    have hl' : (l'.toNat : ℤ) = l' := Int.toNat_of_nonneg h0
    have hdiv : l' + q * (K : ℤ) = -(m : ℤ) := by linarith [Int.emod_add_mul_ediv (-(m : ℤ)) K]
    have hg_eq : g (n - (m : ℤ) * (L : ℤ)) = g (n + (l'.toNat : ℤ) * (L : ℤ)) := by
      rw [hl', show n + l' * (L : ℤ) = (n - (m : ℤ) * (L : ℤ)) + (-q) * (K * L : ℤ) by
        linear_combination (L : ℤ) * hdiv]
      simpa only [Int.cast_id] using (hg.int_mul (-q) (n - (m : ℤ) * (L : ℤ))).symm
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l'.toNat : ℂ) / (K : ℂ))) := by
      have hadd := expPhase_add_mul_period K (-(k * l')) (-k * q)
      rw [expPhase_def, expPhase_def] at hadd
      rw [show -(k * l') + -k * q * (K : ℤ) = k * (m : ℤ) by linear_combination -k * hdiv] at hadd
      calc Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ))
          = Complex.exp (2 * Real.pi * Complex.I * ((k * (m : ℤ) : ℤ) : ℂ) / (K : ℂ)) := by
            congr 1; push_cast; ring
        _ = Complex.exp (2 * Real.pi * Complex.I * ((-(k * l') : ℤ) : ℂ) / (K : ℂ)) := hadd
        _ = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l'.toNat : ℂ) / (K : ℂ))) := by
            congr 1; rw [show (l'.toNat : ℂ) = (l' : ℂ) by exact_mod_cast hl']; push_cast; ring
    rw [hg_eq, hexp_eq]

/-- Pulse-shaping OFDM synthesis of an ISFFT frame expressed via the pulse DZT
(`overlay.tex:74, 79`, `eq:OFDM_DZT` repaired with `j` in the exponentials of `eq:OFDM_DZT` and
modular index `(n)_L` in `Z_x[(n)_L, k]`). -/
theorem ofdmMod_isfft_eq {L K : ℕ} [NeZero L] [NeZero K] {g : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (Z : ℤ → ℤ → ℂ) (n : ℤ) :
    ofdmMod L K g (isfft L K Z) n =
      (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
        (Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) k * dzt L K g n k := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hsK0 : (Real.sqrt K : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne'
  have hsKL0 : (Real.sqrt (K * L : ℕ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos K) (NeZero.pos L)))).ne'
  have hconst : (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ((L : ℂ) * (Real.sqrt K : ℂ)) =
      (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt (K * L : ℕ) : ℂ) := by
    have hsqKL : (Real.sqrt (K * L : ℕ) : ℂ) * (Real.sqrt (K * L : ℕ) : ℂ) =
        (K : ℂ) * (L : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
        Nat.cast_mul]
    have hsqK : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
    calc (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ((L : ℂ) * (Real.sqrt K : ℂ))
        = (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ((Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)) *
            ((L : ℂ) * (Real.sqrt K : ℂ)) := by rw [inv_mul_cancel₀ hsK0, mul_one]
      _ = (Real.sqrt K : ℂ)⁻¹ * ((Real.sqrt (K * L : ℕ) : ℂ)⁻¹ * ((K : ℂ) * (L : ℂ))) := by
          rw [← hsqK]; ring
      _ = (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt (K * L : ℕ) : ℂ) := by
          rw [← hsqKL]
          congr 1
          rw [← mul_assoc, inv_mul_cancel₀ hsKL0, one_mul]
  rw [ofdmMod_apply]
  have hexpand :
      ∑ m ∈ Finset.range K, ∑ l ∈ Finset.range L, isfft L K Z m l * tfShift L g m l n =
      (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ *
        ∑ l ∈ Finset.range L, ∑ m ∈ Finset.range K, ∑ n' ∈ Finset.range L,
          ∑ k ∈ Finset.range K,
            Z (n' : ℤ) (k : ℤ) *
              ((g (n - (m : ℤ) * (L : ℤ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ))) *
                Complex.exp (-(2 * Real.pi * Complex.I * (((n' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) /
                  (L : ℂ)))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [isfft_apply, tfShift_apply, mul_assoc]
    congr 1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc (Z (n' : ℤ) (k : ℤ) * Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * (k : ℂ) / (K : ℂ) - ((l : ℤ) : ℂ) * (n' : ℂ) / (L : ℂ)))) *
          (g (n - (m : ℤ) * (L : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((l : ℤ) : ℂ) * (n : ℂ) / (L : ℂ)))
        = Z (n' : ℤ) (k : ℤ) * (g (n - (m : ℤ) * (L : ℤ)) *
            (Complex.exp (2 * Real.pi * Complex.I *
                ((m : ℂ) * (k : ℂ) / (K : ℂ) - ((l : ℤ) : ℂ) * (n' : ℂ) / (L : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((l : ℤ) : ℂ) * (n : ℂ) / (L : ℂ)))) := by
            ring
      _ = Z (n' : ℤ) (k : ℤ) * (g (n - (m : ℤ) * (L : ℤ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (((n' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) /
                (L : ℂ))))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 3; push_cast; ring
      _ = _ := by ring
  rw [hexpand, sum_four_factor, Finset.sum_comm]
  have hcol : ∀ k ∈ Finset.range K,
      ∑ n' ∈ Finset.range L, Z (n' : ℤ) (k : ℤ) *
        ((∑ m ∈ Finset.range K,
            g (n - (m : ℤ) * (L : ℤ)) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ))) *
         (∑ l ∈ Finset.range L,
            Complex.exp (-(2 * Real.pi * Complex.I * (((n' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) /
              (L : ℂ))))) =
      (L : ℂ) * (Real.sqrt K : ℂ) * (Z (n % (L : ℤ)) k * dzt L K g n k) := by
    intro k _
    have hsum_k :
        ∑ m ∈ Finset.range K,
          g (n - (m : ℤ) * (L : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) =
          (Real.sqrt K : ℂ) * dzt L K g n (k : ℤ) := by
      simpa using sum_pulse_mul_exp_eq_sqrt_mul_dzt hg n (k : ℤ)
    have hpd : ∀ n' : ℕ,
        ∑ l ∈ Finset.range L,
          Complex.exp (-(2 * Real.pi * Complex.I * (((n' : ℤ) - n : ℤ) : ℂ) * (l : ℂ) /
            (L : ℂ))) =
          (L : ℂ) * periodicDelta L (n - (n' : ℤ)) := by
      intro n'
      rw [sum_exp_neg_two_pi_I_mul_div L ((n' : ℤ) - n)]
      simp only [periodicDelta_apply, show (n' : ℤ) - n = -(n - (n' : ℤ)) by ring, dvd_neg]
    simp_rw [hsum_k, hpd]
    have hpull :
        ∑ n' ∈ Finset.range L,
          Z (n' : ℤ) (k : ℤ) * ((Real.sqrt K : ℂ) * dzt L K g n k *
            ((L : ℂ) * periodicDelta L (n - (n' : ℤ)))) =
        ((Real.sqrt K : ℂ) * dzt L K g n k) *
          ∑ n' ∈ Finset.range L,
            Z (n' : ℤ) (k : ℤ) * ((L : ℂ) * periodicDelta L (n - (n' : ℤ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n' _ ↦ by ring
    rw [hpull, sum_range_mul_periodicDelta (M := L) (fun n' ↦ Z (n' : ℤ) (k : ℤ)) n,
      Int.toNat_of_nonneg (Int.emod_nonneg n hLpos.ne')]
    ring
  rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum, ← mul_assoc, hconst, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- DZT of pulse-shaping OFDM synthesis of an ISFFT frame (`overlay.tex:83`, `eq:Zs` repaired
with modular indices `(n)_L`, `(k)_K` in `Z_x`):
`Z_s[n,k] = √(KL) Z_x[(n)_L, (k)_K] Z_g[n,k]`. -/
theorem dzt_ofdmMod_isfft {L K : ℕ} [NeZero L] [NeZero K] {g : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (Z : ℤ → ℤ → ℂ) (n k : ℤ) :
    dzt L K (ofdmMod L K g (isfft L K Z)) n k =
      (Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k % (K : ℤ)) * dzt L K g n k := by
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [dzt_apply]
  have hterm : ∀ l ∈ Finset.range K,
      ofdmMod L K g (isfft L K Z) (n + (l : ℤ) * (L : ℤ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) =
      (Real.sqrt K : ℂ)⁻¹ * ∑ k' ∈ Finset.range K,
        ((Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k' : ℤ) * dzt L K g n k') *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
            (K : ℂ))) := by
    intro l _
    rw [ofdmMod_isfft_eq hg Z (n + (l : ℤ) * (L : ℤ)), Int.add_mul_emod_self_right, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [dzt_quasiPeriodic_left hg n k' l]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (l : ℂ) / (K : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
          (K : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k' : ℤ) *
          (Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (l : ℂ) / (K : ℂ)) *
            dzt L K g n k') *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))
        = ((Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k' : ℤ) * dzt L K g n k') *
          (Complex.exp (2 * Real.pi * Complex.I * (k' : ℂ) * (l : ℂ) / (K : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))) := by ring
      _ = _ := by rw [hexp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, inv_sqrt_mul_inv_sqrt,
    Finset.sum_comm]
  have hcol : ∀ k' ∈ Finset.range K,
      ∑ l ∈ Finset.range K,
        ((Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k' : ℤ) * dzt L K g n k') *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k - (k' : ℤ) : ℤ) : ℂ) * (l : ℂ) /
            (K : ℂ))) =
      ((Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k' : ℤ) * dzt L K g n k') *
        ((K : ℂ) * periodicDelta K (k - (k' : ℤ))) := by
    intro k' _; rw [← Finset.mul_sum, sum_exp_neg_two_pi_I_mul_div K (k - (k' : ℤ))]
  rw [Finset.sum_congr rfl hcol,
    sum_range_mul_periodicDelta
      (fun k' ↦ (Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k' : ℤ) * dzt L K g n k') k,
    ← mul_assoc, inv_mul_cancel₀ hK, one_mul,
    Int.toNat_of_nonneg (Int.emod_nonneg k hKpos.ne')]
  have hdzt_mod : dzt L K g n (k % (K : ℤ)) = dzt L K g n k := by
    have hk_eq : k % (K : ℤ) + (k / (K : ℤ)) * (K : ℤ) = k := by
      linarith [Int.emod_add_mul_ediv k K]
    conv_rhs => rw [← hk_eq, dzt_periodic_right]
  rw [hdzt_mod]

/-- Composition of pulse-shaping OFDM demodulation and SFFT (`overlay.tex:89`):
`sfft L K (ofdmDemod L K γ s) n k = √(KL) Z_s[n,k] Z_γ*[n,k]`. -/
theorem sfft_ofdmDemod_eq_mul_dzt_conj {L K : ℕ} [NeZero L] [NeZero K] {s γ : ℤ → ℂ}
    (hs : Function.Periodic s (K * L : ℤ)) (hγ : Function.Periodic γ (K * L : ℤ)) (n k : ℤ) :
    sfft L K (ofdmDemod L K γ s) n k =
      (Real.sqrt (K * L : ℕ) : ℂ) * dzt L K s n k * star (dzt L K γ n k) := by
  have hsqrt_ne : (Real.sqrt (K * L : ℕ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos K) (NeZero.pos L)))).ne'
  have hmul : (Real.sqrt (K * L : ℕ) : ℂ) * ((K * L : ℕ) : ℂ)⁻¹ =
      (Real.sqrt (K * L : ℕ) : ℂ)⁻¹ := by
    rw [← inv_sqrt_mul_inv_sqrt, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hprod := congrArg ((Real.sqrt (K * L : ℕ) : ℂ) * ·)
    (dzt_mul_conj_eq_sum_seqInner hs hγ n k)
  rw [← mul_assoc (Real.sqrt (K * L : ℕ) : ℂ) ((K * L : ℕ) : ℂ)⁻¹, hmul,
    ← mul_assoc (Real.sqrt (K * L : ℕ) : ℂ) (dzt L K s n k)] at hprod
  rw [sfft_apply, Finset.sum_comm]
  simp_rw [ofdmDemod_apply]
  exact hprod.symm

/-- End-to-end DD-domain overlay chain (`overlay.tex:93`, `eq:overlay_chain` repaired with
modular indices `(n)_L`, `(k)_K` in `Z_x`):
`sfft L K (ofdmDemod L K γ (ofdmMod L K g (isfft L K Z))) n k =`
`KL * Z[(n)_L, (k)_K] * Z_g[n,k] * Z_γ*[n,k]`. -/
theorem sfft_ofdmDemod_ofdmMod_isfft {L K : ℕ} [NeZero L] [NeZero K] {g γ : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (hγ : Function.Periodic γ (K * L : ℤ))
    (Z : ℤ → ℤ → ℂ) (n k : ℤ) :
    sfft L K (ofdmDemod L K γ (ofdmMod L K g (isfft L K Z))) n k =
      ((K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k % (K : ℤ)) *
        dzt L K g n k * star (dzt L K γ n k) := by
  have hsq : (Real.sqrt (K * L : ℕ) : ℂ) * (Real.sqrt (K * L : ℕ) : ℂ) = ((K * L : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg (K * L)),
      Complex.ofReal_natCast]
  rw [sfft_ofdmDemod_eq_mul_dzt_conj (ofdmMod_periodic hg (isfft L K Z)) hγ n k,
    dzt_ofdmMod_isfft hg Z n k]
  calc (Real.sqrt (K * L : ℕ) : ℂ) *
        ((Real.sqrt (K * L : ℕ) : ℂ) * Z (n % (L : ℤ)) (k % (K : ℤ)) * dzt L K g n k) *
        star (dzt L K γ n k)
      = ((Real.sqrt (K * L : ℕ) : ℂ) * (Real.sqrt (K * L : ℕ) : ℂ)) *
          Z (n % (L : ℤ)) (k % (K : ℤ)) * dzt L K g n k * star (dzt L K γ n k) := by ring
    _ = _ := by rw [hsq]

/-- Zak-domain characterization of pulse biorthogonality (`overlay.tex:96`):
`g` and `γ` are biorthogonal iff `Z_g[n,k] Z_γ*[n,k] = 1/(KL)` on `[0, L) × [0, K)`. -/
theorem isBiorthogonalPulses_iff_dzt_mul_conj {L K : ℕ} [NeZero L] [NeZero K] {g γ : ℤ → ℂ}
    (hg : Function.Periodic g (K * L : ℤ)) (hγ : Function.Periodic γ (K * L : ℤ)) :
    IsBiorthogonalPulses L K g γ ↔
      ∀ n k : ℤ, 0 ≤ n → n < L → 0 ≤ k → k < K →
        dzt L K g n k * star (dzt L K γ n k) = ((K * L : ℕ) : ℂ)⁻¹ := by
  have hKL : ((K * L : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne L))
  constructor
  · intro hb n k _ _ _ _
    rw [dzt_mul_conj_eq_sum_seqInner hg hγ n k]
    have hterm : ∀ m ∈ Finset.range K,
        ∑ l ∈ Finset.range L,
          seqInner (K * L) g (tfShift L γ m l) *
            Complex.exp (-(2 * Real.pi * Complex.I *
              ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) =
        if m = 0 then 1 else 0 := by
      intro m hm
      have hmK : (m : ℤ) < K := Int.ofNat_lt.mpr (Finset.mem_range.mp hm)
      have hinner : ∀ l ∈ Finset.range L,
          seqInner (K * L) g (tfShift L γ m l) *
            Complex.exp (-(2 * Real.pi * Complex.I *
              ((k : ℂ) * (m : ℂ) / (K : ℂ) - (n : ℂ) * (l : ℂ) / (L : ℂ)))) =
          if m = 0 ∧ l = 0 then 1 else 0 := by
        intro l hl
        have hlL : (l : ℤ) < L := Int.ofNat_lt.mpr (Finset.mem_range.mp hl)
        rw [hb m l (Int.natCast_nonneg m) hmK (Int.natCast_nonneg l) hlL]
        by_cases hm0 : m = 0 <;> by_cases hl0 : l = 0 <;>
          simp [hm0, hl0, kroneckerDelta_apply]
      rw [Finset.sum_congr rfl hinner]
      by_cases hm0 : m = 0 <;> simp [hm0, Finset.mem_range.mpr (NeZero.pos L)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (NeZero.pos K)]
  · intro hdz m l hm0 hmK hl0 hlL
    rw [← sum_dzt_mul_conj_exp_eq_seqInner g hγ m l]
    have hterm : ∀ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
        dzt L K g n k * star (dzt L K γ n k) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
        ((K * L : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) := by
      intro n hn
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hdz n k (Int.natCast_nonneg n) (Int.ofNat_lt.mpr (Finset.mem_range.mp hn))
        (Int.natCast_nonneg k) (Int.ofNat_lt.mpr (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsplit :
        ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) * (k : ℂ) / (K : ℂ) - (l : ℂ) * (n : ℂ) / (L : ℂ))) =
        (∑ k ∈ Finset.range K,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ))) *
         (∑ n ∈ Finset.range L,
            Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)))) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit, sum_exp_pos_two_pi_I_mul_div K m, sum_exp_neg_two_pi_I_mul_div L l]
    have hKL_cancel : ((K * L : ℕ) : ℂ)⁻¹ *
        ((K : ℂ) * periodicDelta K m * ((L : ℂ) * periodicDelta L l)) =
        periodicDelta K m * periodicDelta L l := by
      calc ((K * L : ℕ) : ℂ)⁻¹ *
            ((K : ℂ) * periodicDelta K m * ((L : ℂ) * periodicDelta L l))
          = ((K * L : ℕ) : ℂ)⁻¹ * ((K * L : ℕ) : ℂ) *
              (periodicDelta K m * periodicDelta L l) := by rw [Nat.cast_mul]; ring
        _ = _ := by rw [inv_mul_cancel₀ hKL, one_mul]
    rw [hKL_cancel]
    have hdm : (K : ℤ) ∣ m ↔ m = 0 := by
      constructor
      · intro hd; by_contra hne; have := Int.le_of_dvd (by omega) hd; omega
      · intro h0; subst h0; exact dvd_zero _
    have hdl : (L : ℤ) ∣ l ↔ l = 0 := by
      constructor
      · intro hd; by_contra hne; have := Int.le_of_dvd (by omega) hd; omega
      · intro h0; subst h0; exact dvd_zero _
    simp only [periodicDelta_apply, kroneckerDelta_apply, hdm, hdl]

/-- End-to-end DD-domain symbol recovery under biorthogonal pulse shaping (`overlay.tex:96`):
`sfft L K (ofdmDemod L K γ (ofdmMod L K g (isfft L K Z))) n k = Z n k` on `[0, L) × [0, K)`. -/
theorem sfft_ofdmDemod_ofdmMod_isfft_eq_of_isBiorthogonal {L K : ℕ} [NeZero L] [NeZero K]
    {g γ : ℤ → ℂ} (hg : Function.Periodic g (K * L : ℤ)) (hγ : Function.Periodic γ (K * L : ℤ))
    (hb : IsBiorthogonalPulses L K g γ) (Z : ℤ → ℤ → ℂ)
    {n k : ℤ} (hn0 : 0 ≤ n) (hnL : n < L) (hk0 : 0 ≤ k) (hkK : k < K) :
    sfft L K (ofdmDemod L K γ (ofdmMod L K g (isfft L K Z))) n k = Z n k := by
  have hKL : ((K * L : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne L))
  have hdz := (isBiorthogonalPulses_iff_dzt_mul_conj hg hγ).mp hb n k hn0 hnL hk0 hkK
  rw [sfft_ofdmDemod_ofdmMod_isfft hg hγ Z n k, Int.emod_eq_of_lt hn0 hnL,
    Int.emod_eq_of_lt hk0 hkK, mul_assoc (((K * L : ℕ) : ℂ) * Z n k), hdz]
  calc ((K * L : ℕ) : ℂ) * Z n k * ((K * L : ℕ) : ℂ)⁻¹
      = Z n k * (((K * L : ℕ) : ℂ) * ((K * L : ℕ) : ℂ)⁻¹) := by ring
    _ = Z n k := by rw [mul_inv_cancel₀ hKL, mul_one]

end NonrectangularPulses

section NonrectPulseWitness

/-- Concrete `4`-periodic nonrectangular transmit pulse for `L = 2, K = 2`, taking values
`1, 2⁻¹, 2⁻¹, 0` modulo `4`. -/
noncomputable def exNonrectPulse (n : ℤ) : ℂ :=
  if n % 4 = 0 then 1 else if n % 4 = 1 then 2⁻¹ else if n % 4 = 2 then 2⁻¹ else 0

theorem exNonrectPulse_def :
    exNonrectPulse = fun n ↦
      if n % 4 = 0 then 1 else if n % 4 = 1 then 2⁻¹ else if n % 4 = 2 then 2⁻¹ else 0 := by rfl

@[simp]
theorem exNonrectPulse_apply (n : ℤ) :
    exNonrectPulse n =
      if n % 4 = 0 then 1 else if n % 4 = 1 then 2⁻¹ else if n % 4 = 2 then 2⁻¹ else 0 := by rfl

/-- Concrete `4`-periodic dual receive pulse for `L = 2, K = 2`, taking values
`2 * 3⁻¹, 1, -3⁻¹, 0` modulo `4`. -/
noncomputable def exNonrectDual (n : ℤ) : ℂ :=
  if n % 4 = 0 then (2 : ℂ) * 3⁻¹ else if n % 4 = 1 then 1
  else if n % 4 = 2 then -(3⁻¹ : ℂ) else 0

theorem exNonrectDual_def :
    exNonrectDual = fun n ↦
      if n % 4 = 0 then (2 : ℂ) * 3⁻¹ else if n % 4 = 1 then 1
      else if n % 4 = 2 then -(3⁻¹ : ℂ) else 0 := by rfl

@[simp]
theorem exNonrectDual_apply (n : ℤ) :
    exNonrectDual n =
      if n % 4 = 0 then (2 : ℂ) * 3⁻¹ else if n % 4 = 1 then 1
      else if n % 4 = 2 then -(3⁻¹ : ℂ) else 0 := by rfl

theorem exNonrectPulse_periodic : Function.Periodic exNonrectPulse ((2 : ℕ) * (2 : ℕ) : ℤ) := by
  intro n
  simp only [exNonrectPulse_apply, show ((2 : ℕ) * (2 : ℕ) : ℤ) = 4 by norm_num, Int.add_emod_right]

theorem exNonrectDual_periodic : Function.Periodic exNonrectDual ((2 : ℕ) * (2 : ℕ) : ℤ) := by
  intro n
  simp only [exNonrectDual_apply, show ((2 : ℕ) * (2 : ℕ) : ℤ) = 4 by norm_num, Int.add_emod_right]

/-- The witness pulse `exNonrectPulse` is genuinely nonrectangular
(`exNonrectPulse ≠ rectPulse 2 2`). -/
theorem exNonrectPulse_ne_rectPulse : exNonrectPulse ≠ rectPulse 2 2 := by
  intro h
  have h2 := congrFun h 2
  norm_num [exNonrectPulse_apply, rectPulse_apply] at h2

/-- The concrete nonrectangular pulse pair `(exNonrectPulse, exNonrectDual)` satisfies
`IsBiorthogonalPulses 2 2` (`overlay.tex:39, 96`). -/
theorem isBiorthogonal_exNonrect : IsBiorthogonalPulses 2 2 exNonrectPulse exNonrectDual := by
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * 2 / 2) = 1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 2 / 2 = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have hexp3 : Complex.exp (2 * Real.pi * Complex.I * 3 / 2) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 3 / 2 =
        Real.pi * Complex.I + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
    norm_num
  intro m l hm0 hm2 hl0 hl2
  have hm : m = 0 ∨ m = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hm with rfl | rfl <;> rcases hl with rfl | rfl <;>
  · simp only [seqInner_apply, tfShift_apply, kroneckerDelta_apply, Nat.reduceMul,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [exNonrectPulse_apply, exNonrectDual_apply, Complex.exp_zero,
      hexp1, hexp2, hexp3]

/-- End-to-end DD-symbol recovery instantiated on the nonrectangular biorthogonal pulse pair
`(exNonrectPulse, exNonrectDual)` (`overlay.tex:96`). -/
theorem sfft_ofdmDemod_ofdmMod_isfft_exNonrect (Z : ℤ → ℤ → ℂ)
    {n k : ℤ} (hn0 : 0 ≤ n) (hn2 : n < 2) (hk0 : 0 ≤ k) (hk2 : k < 2) :
    sfft 2 2 (ofdmDemod 2 2 exNonrectDual (ofdmMod 2 2 exNonrectPulse (isfft 2 2 Z))) n k =
      Z n k :=
  sfft_ofdmDemod_ofdmMod_isfft_eq_of_isBiorthogonal
    exNonrectPulse_periodic exNonrectDual_periodic isBiorthogonal_exNonrect Z hn0 hn2 hk0 hk2

end NonrectPulseWitness

end Papers.arxiv_2106_12828
