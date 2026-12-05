module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Zorzi, "Optimal Transport between
   Gaussian random fields", arXiv:2104.13707, https://arxiv.org/abs/2104.13707. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13707.AperiodicOTP

/-!
# Optimal Transport between Periodic Gaussian Random Fields

This module formalizes Section II of `arXiv:2104.13707` (*Optimal Transport between Gaussian
random fields* by Mattia Zorzi), covering multidimensional discrete Fourier transforms on the
discretized $d$-torus $\mathbb{Z}_{\mathbf{N}}^d$, character orthogonality and lag-zero
covariance inversion, circular discrete convolution spectral identities, and the unweighted and
$\Omega$-weighted Hellinger distance solutions for periodic Gaussian stationary random fields.

## Main declarations

* `Papers.arxiv_2104_13707.sum_dftChar_eq`:
  orthogonality of multidimensional discrete Fourier characters on $\mathbb{Z}_{\mathbf{N}}^d$:
  $\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d} \zeta_\ell^{-t} = |\mathbf{N}| \delta_{t, 0}$.
* `Papers.arxiv_2104_13707.sum_periodicPSD_eq_gridVolume_smul_zero` and
  `Papers.arxiv_2104_13707.periodicAverage_trace_periodicPSD_eq`:
  lag-zero Fourier inversion
  $\frac{1}{|\mathbf{N}|} \sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d} \Phi(\zeta_\ell) = R_0$.
* `Papers.arxiv_2104_13707.periodic_discrepancy_variance_eq_periodicOtpCost`:
  Parseval identity for the discrepancy variance of periodic random fields (`optMEDF.tex:264-265`).
* `Papers.arxiv_2104_13707.prop_3_periodic_hellinger` and
  `Papers.arxiv_2104_13707.isLeast_periodicOtpCost`:
  Hellinger distance solution of the optimal transport problem between periodic Gaussian random
  fields on $\mathbb{Z}_{\mathbf{N}}^d$.
* `Papers.arxiv_2104_13707.circularFilteredCov`,
  `Papers.arxiv_2104_13707.periodicPSD_circularFilteredCov`, and
  `Papers.arxiv_2104_13707.periodic_filtered_variance_eq_periodicWeightedOtpCost`:
  circular-convolution covariance spectral theorem and filtered variance trace identity on
  $\mathbb{Z}_{\mathbf{N}}^d$ (`optMEDF.tex:283-286`).
* `Papers.arxiv_2104_13707.prop_4_periodic_hellinger_weighted` and
  `Papers.arxiv_2104_13707.isLeast_periodicWeightedOtpCost`:
  weighted Hellinger distance solution of the filtered optimal transport problem between
  periodic Gaussian random fields on $\mathbb{Z}_{\mathbf{N}}^d$.

## Source correspondence

* Section II (``, `optMEDF.tex:238-292`):
  - Equations (12)–(14) (``, ``,
    `optMEDF.tex:250-262`): `periodicPSD`, `sum_dftChar_eq`, and
    `periodicAverage_trace_periodicPSD_eq`.
  - Equations (15)–(16) (``, `optMEDF.tex:264-268`):
    `periodic_discrepancy_variance_eq_periodicOtpCost`,
    `isAdmissiblePeriodicCrossPSD_iff_schur`, and `periodicOtpCost_sInf_eq_schur_sInf`.
  - Proposition 3 (``, `optMEDF.tex:269-273`):
    `prop_3_periodic_hellinger` and `isLeast_periodicOtpCost`.
  - Equations (17)–(18) (``, `optMEDF.tex:275-286`):
    `circularFilteredCov`, `periodicPSD_circularFilteredCov`, and
    `periodic_filtered_variance_eq_periodicWeightedOtpCost`.
  - Proposition 4 (``, `optMEDF.tex:287-291`):
    `prop_4_periodic_hellinger_weighted` and `isLeast_periodicWeightedOtpCost`.

## Formalization Notes

See `README.md#formalization-notes` for the matrix-order discrepancy $\Omega = H H^*$ versus
$\Omega = H^* H$ in `optMEDF.tex:226, 286`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_13707

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Orthogonality of Multidimensional DFT Characters and Lag-Zero Inversion -/

section DftOrthogonality

/-- One-dimensional discrete Fourier root of unity
$\omega_M(t) = \exp(-j \frac{2\pi t}{M})$ for $t \in \mathbb{Z}/M\mathbb{Z}$. -/
private def dftRoot1D (M : ℕ) (t : ZMod M) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (t.val : ℝ) / (M : ℝ)))

private theorem dftRoot1D_pow (M : ℕ) (ℓ t : ZMod M) :
    (dftRoot1D M t) ^ ℓ.val =
      Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * (t.val : ℝ) / (M : ℝ))) := by
  rw [dftRoot1D, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem dftRoot1D_pow_period {M : ℕ} [NeZero M] (t : ZMod M) :
    (dftRoot1D M t) ^ M = 1 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [dftRoot1D, ← Complex.exp_nat_mul]
  have hexp :
      (M : ℂ) * (-Complex.I * (2 * ↑Real.pi * ((t.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))) =
        ((-(t.val : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    field_simp [hM]
  rw [hexp, Complex.exp_eq_one_iff]
  exact ⟨-(t.val : ℤ), by push_cast; ring⟩

private theorem dftRoot1D_ne_one_of_ne_zero {M : ℕ} [NeZero M] {t : ZMod M} (ht : t ≠ 0) :
    dftRoot1D M t ≠ 1 := by
  rw [dftRoot1D, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hpi_ne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 :
      (-((t.val : ℂ) / (M : ℂ))) * (2 * ↑Real.pi * Complex.I) =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    calc
      (-((t.val : ℂ) / (M : ℂ))) * (2 * ↑Real.pi * Complex.I)
        = -Complex.I * (2 * ↑Real.pi * ((t.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) := by
          push_cast; ring
      _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
  have h2 : -((t.val : ℂ) / (M : ℂ)) = (n : ℂ) := mul_right_cancel₀ hpi_ne h1
  have h2_re : -((t.val : ℝ) / (M : ℝ)) = (n : ℝ) := by
    rw [← Complex.ofReal_inj]
    push_cast
    exact h2
  have hval_pos : 0 < t.val :=
    Nat.pos_of_ne_zero (fun h0 ↦ ht ((ZMod.val_eq_zero t).mp h0))
  have hval_lt : t.val < M := t.val_lt
  have hdiv_pos : (0 : ℝ) < (t.val : ℝ) / (M : ℝ) :=
    div_pos (Nat.cast_pos.mpr hval_pos) hM_pos
  have hdiv_lt : (t.val : ℝ) / (M : ℝ) < 1 :=
    (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr hval_lt)
  have hn_lt_zero : (n : ℝ) < 0 := by linarith
  have hn_gt_neg_one : (-1 : ℝ) < (n : ℝ) := by linarith
  have hn_int_lt : n < 0 := Int.cast_lt_zero.mp hn_lt_zero
  have hn_int_gt : -1 < n := by exact_mod_cast hn_gt_neg_one
  omega

private theorem sum_dftRoot1D_eq {M : ℕ} [NeZero M] (t : ZMod M) :
    (∑ ℓ : ZMod M,
      Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * (t.val : ℝ) / (M : ℝ)))) =
      if t = 0 then (M : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp [ZMod.card]
  · simp_rw [← dftRoot1D_pow M _ t]
    have hbij :
        (∑ ℓ : ZMod M, (dftRoot1D M t) ^ ℓ.val) =
          ∑ k ∈ Finset.range M, (dftRoot1D M t) ^ k := by
      cases M with
      | zero => exact False.elim (NeZero.ne 0 rfl)
      | succ M' =>
        change (∑ ℓ : Fin (M' + 1), (dftRoot1D (M' + 1) t) ^ (ℓ : ℕ)) =
          ∑ k ∈ Finset.range (M' + 1), (dftRoot1D (M' + 1) t) ^ k
        exact Fin.sum_univ_eq_sum_range (fun k ↦ (dftRoot1D (M' + 1) t) ^ k) (M' + 1)
    rw [hbij, geom_sum_eq (dftRoot1D_ne_one_of_ne_zero ht), dftRoot1D_pow_period t,
      sub_self, zero_div]

/-- **Multidimensional DFT character orthogonality on $\mathbb{Z}_{\mathbf{N}}^d$.**
For any lag $t \in \mathbb{Z}_{\mathbf{N}}^d$,
$\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d} \zeta_\ell^{-t} = |\mathbf{N}|$ if $t = 0$ and $0$
otherwise. -/
theorem sum_dftChar_eq {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (t : PeriodicGrid N) :
    (∑ ℓ : PeriodicGrid N, dftChar N ℓ t) =
      if t = 0 then (gridVolume N : ℂ) else 0 := by
  simp_rw [dftChar_def]
  rw [← Fintype.prod_sum (fun (i : Fin d) (ℓi : ZMod (N i)) ↦
    Complex.exp (-Complex.I * (2 * Real.pi * (ℓi.val : ℝ) * ((t i).val : ℝ) / (N i : ℝ))))]
  simp_rw [sum_dftRoot1D_eq]
  split_ifs with ht
  · subst ht
    rw [gridVolume_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  · have hex : ∃ i : Fin d, t i ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (funext h)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

/-- **Lag-zero inverse DFT on $\mathbb{Z}_{\mathbf{N}}^d$.**
For any periodic covariance field $R : \mathbb{Z}_{\mathbf{N}}^d \to \mathbb{C}^{n \times k}$ with
power spectral density $\Phi = \mathrm{periodicPSD}\,N\,R$,
$\frac{1}{|\mathbf{N}|} \sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d} \Phi(\zeta_\ell) = R_0$. -/
theorem sum_periodicPSD_eq_gridVolume_smul_zero {d : ℕ} {n k : Type*}
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (R : PeriodicGrid N → Matrix n k ℂ) :
    (∑ ℓ : PeriodicGrid N, periodicPSD N R ℓ) = (gridVolume N : ℂ) • R 0 := by
  simp_rw [periodicPSD_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_dftChar_eq]
  simp

/-- Normalized average of the periodic power spectral density $\Phi(\zeta_\ell)$ over
$\ell \in \mathbb{Z}_{\mathbf{N}}^d$ recovers the zero-lag covariance matrix $R_0$. -/
theorem periodicAverage_trace_periodicPSD_eq {d : ℕ} {m : Type*} [Fintype m]
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (R : PeriodicGrid N → Matrix m m ℂ) :
    periodicAverage N (fun ℓ ↦ (periodicPSD N R ℓ).trace.re) = (R 0).trace.re := by
  have hpos : (gridVolume N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gridVolume_pos N).ne'
  rw [periodicAverage_def]
  have hsum :
      (∑ ℓ : PeriodicGrid N, (periodicPSD N R ℓ).trace.re) =
        (gridVolume N : ℝ) * (R 0).trace.re := by
    have hmat := congrArg (fun M : Matrix m m ℂ ↦ M.trace.re)
      (sum_periodicPSD_eq_gridVolume_smul_zero N R)
    simpa [Matrix.trace_sum] using hmat
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private theorem dftChar1D_add {M : ℕ} [NeZero M] (ℓ a b : ZMod M) :
    Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * ((a + b).val : ℝ) / (M : ℝ))) =
      Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * (a.val : ℝ) / (M : ℝ))) *
        Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * (b.val : ℝ) / (M : ℝ))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let q : ℕ := (a.val + b.val) / M
  rw [← Complex.exp_add]
  have hdiv : ((a + b).val : ℕ) + M * q = a.val + b.val := by
    dsimp [q]
    rw [ZMod.val_add, add_comm, Nat.div_add_mod]
  have hcast : (((a + b).val : ℝ) : ℂ) =
      ((a.val : ℝ) : ℂ) + ((b.val : ℝ) : ℂ) - ((M : ℝ) : ℂ) * ((q : ℝ) : ℂ) := by
    have h1 : (((a + b).val : ℂ)) + (M : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hdiv
    push_cast
    linear_combination h1
  have hdiff :
      -Complex.I * (2 * ↑Real.pi * ((ℓ.val : ℝ) : ℂ) * (((a + b).val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) =
        (-Complex.I * (2 * ↑Real.pi * ((ℓ.val : ℝ) : ℂ) * ((a.val : ℝ) : ℂ) / ((M : ℝ) : ℂ)) +
          -Complex.I * (2 * ↑Real.pi * ((ℓ.val : ℝ) : ℂ) * ((b.val : ℝ) : ℂ) / ((M : ℝ) : ℂ))) +
          (((ℓ.val * q : ℕ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hM]
    ring
  rw [hdiff, Complex.exp_add,
    Complex.exp_eq_one_iff.mpr ⟨((ℓ.val * q : ℕ) : ℤ), rfl⟩, mul_one]

/-- Multiplicativity of multidimensional DFT characters:
$\zeta_\ell^{-(a+b)} = \zeta_\ell^{-a} \zeta_\ell^{-b}$. -/
theorem dftChar_add {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (ℓ a b : PeriodicGrid N) :
    dftChar N ℓ (a + b) = dftChar N ℓ a * dftChar N ℓ b := by
  rw [dftChar_def, dftChar_def, dftChar_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ dftChar1D_add (ℓ i) (a i) (b i)

/-- Conjugate-inverse property of multidimensional DFT characters:
$\zeta_\ell^{-(-a)} = \overline{\zeta_\ell^{-a}}$. -/
theorem dftChar_neg {d : ℕ} (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (ℓ a : PeriodicGrid N) :
    dftChar N ℓ (-a) = star (dftChar N ℓ a) := by
  have hmul : dftChar N ℓ a * dftChar N ℓ (-a) = 1 := by
    rw [← dftChar_add, add_neg_cancel, dftChar_zero_right]
  have hnorm : ‖dftChar N ℓ a‖ = 1 := by
    rw [dftChar_def, norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have harg :
        -Complex.I * (2 * ↑Real.pi * ((ℓ i).val : ℝ) * ((a i).val : ℝ) / (N i : ℝ)) =
          ((-(2 * Real.pi * ((ℓ i).val : ℝ) * ((a i).val : ℝ) / (N i : ℝ)) : ℝ) : ℂ) *
            Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hstar : dftChar N ℓ a * star (dftChar N ℓ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : dftChar N ℓ a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hstar.symm)

/-- Covariance field of the circularly filtered periodic random field $(h \ast e)_t =
\sum_{u \in \mathbb{Z}_{\mathbf{N}}^d} H_u e_{t-u}$:
$R_{\mathrm{filt}}(\tau) = \sum_{u, v \in \mathbb{Z}_{\mathbf{N}}^d} H_u R(\tau - u + v) H_v^*$.
-/
def circularFilteredCov {d : ℕ} {m : Type*} [Fintype m]
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (H R : PeriodicGrid N → Matrix m m ℂ) (τ : PeriodicGrid N) : Matrix m m ℂ :=
  ∑ u : PeriodicGrid N, ∑ v : PeriodicGrid N, H u * R (τ - u + v) * (H v)ᴴ

/-- Definitional expansion of `circularFilteredCov`. -/
theorem circularFilteredCov_def {d : ℕ} {m : Type*} [Fintype m]
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (H R : PeriodicGrid N → Matrix m m ℂ) (τ : PeriodicGrid N) :
    circularFilteredCov N H R τ =
      ∑ u : PeriodicGrid N, ∑ v : PeriodicGrid N, H u * R (τ - u + v) * (H v)ᴴ := by rfl

/-- **Circular convolution spectral theorem** (`optMEDF.tex:283-286`):
the multidimensional DFT of the circularly filtered covariance field `circularFilteredCov N H R`
equals $H(\zeta_\ell) \Phi(\zeta_\ell) H(\zeta_\ell)^*$. -/
theorem periodicPSD_circularFilteredCov {d : ℕ} {m : Type*} [Fintype m]
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (H R : PeriodicGrid N → Matrix m m ℂ) (ℓ : PeriodicGrid N) :
    periodicPSD N (circularFilteredCov N H R) ℓ =
      periodicPSD N H ℓ * periodicPSD N R ℓ * (periodicPSD N H ℓ)ᴴ := by
  rw [periodicPSD_def]
  simp_rw [circularFilteredCov_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext u
    rw [Finset.sum_comm]
  have hinner : ∀ u v : PeriodicGrid N,
      (∑ τ : PeriodicGrid N, dftChar N ℓ τ • (H u * R (τ - u + v) * (H v)ᴴ)) =
        (dftChar N ℓ u • H u) * periodicPSD N R ℓ * (dftChar N ℓ v • H v)ᴴ := by
    intro u v
    refine (Equiv.sum_comp (Equiv.addRight (u - v))
      (fun τ ↦ dftChar N ℓ τ • (H u * R (τ - u + v) * (H v)ᴴ))).symm.trans ?_
    rw [periodicPSD_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hidx : w + (u - v) - u + v = w := by abel
    change dftChar N ℓ (w + (u - v)) • (H u * R (w + (u - v) - u + v) * (H v)ᴴ) = _
    rw [hidx, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    rw [dftChar_add, sub_eq_add_neg, dftChar_add, dftChar_neg]
    ring
  simp_rw [hinner]
  rw [periodicPSD_def, periodicPSD_def, Matrix.conjTranspose_sum,
    Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Matrix.mul_sum]

/-- **Lag-zero variance of a circularly filtered periodic field** (`optMEDF.tex:283-286`):
the lag-zero covariance trace $\mathrm{Re}\,\mathrm{tr}(R_{\mathrm{filt}, 0})$ equals the
normalized spectral average of $\mathrm{Re}\,\mathrm{tr}((H(\zeta_\ell)^* H(\zeta_\ell))
\Phi(\zeta_\ell))$, establishing $\Omega(\zeta_\ell) = H(\zeta_\ell)^* H(\zeta_\ell)$
(`filterWeightMatrix`). -/
theorem periodic_circularFilteredCov_zero_trace_eq {d : ℕ} {m : Type*} [Fintype m]
    (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]
    (H R : PeriodicGrid N → Matrix m m ℂ) :
    (circularFilteredCov N H R 0).trace.re =
      periodicAverage N
        (fun ℓ ↦ (filterWeightMatrix (periodicPSD N H ℓ) * periodicPSD N R ℓ).trace.re) := by
  rw [← periodicAverage_trace_periodicPSD_eq N (circularFilteredCov N H R)]
  congr 1
  ext ℓ
  rw [periodicPSD_circularFilteredCov, filterWeightMatrix_def,
    Matrix.trace_mul_cycle (periodicPSD N H ℓ) (periodicPSD N R ℓ) (periodicPSD N H ℓ)ᴴ]

end DftOrthogonality

/-! ### 2. Section II: Unweighted and Weighted Optimal Transport for Periodic Random Fields -/

section PeriodicRandomFields

variable {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
  (N : Fin d → ℕ) [∀ l : Fin d, NeZero (N l)]

/-- Admissibility of a periodic cross-power-spectral-density field
$\Phi_{xy} : \mathbb{Z}_{\mathbf{N}}^d \to \mathbb{C}^{m \times m}$ with respect to marginal
spectral densities $\Phi_x, \Phi_y$ on the discretized $d$-torus $\mathbb{Z}_{\mathbf{N}}^d$. -/
def IsAdmissiblePeriodicCrossPSD
    (Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) : Prop :=
  ∀ ℓ : PeriodicGrid N, IsAdmissibleCrossPSD (Φx ℓ) (Φy ℓ) (Φxy ℓ)

omit [Fintype m] [DecidableEq m] [∀ l : Fin d, NeZero (N l)] in
/-- Definitional expansion of `IsAdmissiblePeriodicCrossPSD`. -/
theorem isAdmissiblePeriodicCrossPSD_def
    (Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) :
    IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy =
      (∀ ℓ : PeriodicGrid N, IsAdmissibleCrossPSD (Φx ℓ) (Φy ℓ) (Φxy ℓ)) := by rfl

omit [∀ l : Fin d, NeZero (N l)] in
/-- Schur-complement characterization of `IsAdmissiblePeriodicCrossPSD`:
when $\Phi_y(\zeta_\ell) > 0$ for all $\ell \in \mathbb{Z}_{\mathbf{N}}^d$, block
positive-semidefiniteness holds if and only if
$\Phi_x(\zeta_\ell) - \Phi_{xy}(\zeta_\ell)\Phi_y(\zeta_\ell)^{-1}\Phi_{xy}(\zeta_\ell)^* \ge 0$
for all $\ell \in \mathbb{Z}_{\mathbf{N}}^d$. -/
theorem isAdmissiblePeriodicCrossPSD_iff_schur
    (Φx : PeriodicGrid N → Matrix m m ℂ)
    {Φy : PeriodicGrid N → Matrix m m ℂ} (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef)
    (Φxy : PeriodicGrid N → Matrix m m ℂ) :
    IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy ↔
      ∀ ℓ : PeriodicGrid N, (Φx ℓ - Φxy ℓ * (Φy ℓ)⁻¹ * (Φxy ℓ)ᴴ).PosSemidef := by
  rw [isAdmissiblePeriodicCrossPSD_def]
  exact ⟨fun h ℓ ↦ (isAdmissibleCrossPSD_iff_schur (Φx ℓ) (hΦy ℓ) (Φxy ℓ)).mp (h ℓ),
    fun h ℓ ↦ (isAdmissibleCrossPSD_iff_schur (Φx ℓ) (hΦy ℓ) (Φxy ℓ)).mpr (h ℓ)⟩

/-- Periodic unweighted spectral transport objective on $\mathbb{Z}_{\mathbf{N}}^d$:
$\frac{1}{|\mathbf{N}|}\mathrm{tr}\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d}
(\Phi_x(\zeta_\ell) + \Phi_y(\zeta_\ell) - \Phi_{xy}(\zeta_\ell) - \Phi_{xy}(\zeta_\ell)^*)$. -/
def periodicOtpCost (Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) : ℝ :=
  periodicAverage N (fun ℓ ↦ matrixOtpCost (Φx ℓ) (Φy ℓ) (Φxy ℓ))

omit [DecidableEq m] in
/-- Definitional expansion of `periodicOtpCost`. -/
theorem periodicOtpCost_def (Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) :
    periodicOtpCost N Φx Φy Φxy =
      periodicAverage N (fun ℓ ↦ matrixOtpCost (Φx ℓ) (Φy ℓ) (Φxy ℓ)) := by rfl

/-- Periodic $\Omega$-weighted spectral transport objective on $\mathbb{Z}_{\mathbf{N}}^d$:
$\frac{1}{|\mathbf{N}|}\mathrm{tr}\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d}
\Omega(\zeta_\ell)(\Phi_x(\zeta_\ell) + \Phi_y(\zeta_\ell) - \Phi_{xy}(\zeta_\ell) -
\Phi_{xy}(\zeta_\ell)^*)$. -/
def periodicWeightedOtpCost
    (Ω Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) : ℝ :=
  periodicAverage N (fun ℓ ↦ matrixWeightedOtpCost (Ω ℓ) (Φx ℓ) (Φy ℓ) (Φxy ℓ))

omit [DecidableEq m] in
/-- Definitional expansion of `periodicWeightedOtpCost`. -/
theorem periodicWeightedOtpCost_def
    (Ω Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) :
    periodicWeightedOtpCost N Ω Φx Φy Φxy =
      periodicAverage N (fun ℓ ↦ matrixWeightedOtpCost (Ω ℓ) (Φx ℓ) (Φy ℓ) (Φxy ℓ)) := by rfl

/-- With constant unit weight $\Omega(\zeta_\ell) = I$, `periodicWeightedOtpCost` reduces to
`periodicOtpCost`. -/
@[simp, grind =]
theorem periodicWeightedOtpCost_one
    (Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) :
    periodicWeightedOtpCost N (fun _ ↦ 1) Φx Φy Φxy = periodicOtpCost N Φx Φy Φxy := by
  simp [periodicWeightedOtpCost_def, periodicOtpCost_def]

/-- Squared Hellinger distance between periodic power spectral densities on
$\mathbb{Z}_{\mathbf{N}}^d$:
$\frac{1}{|\mathbf{N}|}\mathrm{tr}\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d}
(\Phi_x(\zeta_\ell) + \Phi_y(\zeta_\ell) -
2(\Phi_y(\zeta_\ell)^{1/2}\Phi_x(\zeta_\ell)\Phi_y(\zeta_\ell)^{1/2})^{1/2})$. -/
def periodicHellingerDistSq (Φx Φy : PeriodicGrid N → Matrix m m ℂ) : ℝ :=
  periodicAverage N (fun ℓ ↦ matrixHellingerDistSq (Φx ℓ) (Φy ℓ))

/-- Definitional expansion of `periodicHellingerDistSq`. -/
theorem periodicHellingerDistSq_def (Φx Φy : PeriodicGrid N → Matrix m m ℂ) :
    periodicHellingerDistSq N Φx Φy =
      periodicAverage N (fun ℓ ↦ matrixHellingerDistSq (Φx ℓ) (Φy ℓ)) := by rfl

/-- Squared $\Omega$-weighted Hellinger distance between periodic power spectral densities on
$\mathbb{Z}_{\mathbf{N}}^d$:
$\frac{1}{|\mathbf{N}|}\mathrm{tr}\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d}
(\Omega(\zeta_\ell)\Phi_x(\zeta_\ell) + \Omega(\zeta_\ell)\Phi_y(\zeta_\ell) -
2(\Phi_y(\zeta_\ell)^{1/2}\Omega(\zeta_\ell)\Phi_x(\zeta_\ell)\Omega(\zeta_\ell)
\Phi_y(\zeta_\ell)^{1/2})^{1/2})$. -/
def periodicWeightedHellingerDistSq
    (Ω Φx Φy : PeriodicGrid N → Matrix m m ℂ) : ℝ :=
  periodicAverage N (fun ℓ ↦ matrixWeightedHellingerDistSq (Ω ℓ) (Φx ℓ) (Φy ℓ))

/-- Definitional expansion of `periodicWeightedHellingerDistSq`. -/
theorem periodicWeightedHellingerDistSq_def
    (Ω Φx Φy : PeriodicGrid N → Matrix m m ℂ) :
    periodicWeightedHellingerDistSq N Ω Φx Φy =
      periodicAverage N (fun ℓ ↦ matrixWeightedHellingerDistSq (Ω ℓ) (Φx ℓ) (Φy ℓ)) := by rfl

/-- With constant unit weight $\Omega(\zeta_\ell) = I$, `periodicWeightedHellingerDistSq` reduces
to `periodicHellingerDistSq`. -/
@[simp, grind =]
theorem periodicWeightedHellingerDistSq_one
    (Φx Φy : PeriodicGrid N → Matrix m m ℂ) :
    periodicWeightedHellingerDistSq N (fun _ ↦ 1) Φx Φy =
      periodicHellingerDistSq N Φx Φy := by
  simp [periodicWeightedHellingerDistSq_def, periodicHellingerDistSq_def]

omit [DecidableEq m] in
/-- Parseval discrepancy variance identity for periodic random fields:
if $\Phi_x, \Phi_y, \Phi_{xy}$ are the multidimensional discrete Fourier transforms of the periodic
covariance fields $R_x, R_y, R_{xy}$ (with $R_{yx,0} = R_{xy,0}^* = \frac{1}{|\mathbf{N}|}
\sum_\ell \Phi_{xy}(\zeta_\ell)^*$), then
$\mathrm{Re}\,\mathrm{tr}(R_{x,0} + R_{y,0} - R_{xy,0} - R_{xy,0}^*) =
\mathrm{periodicOtpCost}\,N\,(\mathrm{periodicPSD}\,N\,R_x)\,(\mathrm{periodicPSD}\,N\,R_y)\,
(\mathrm{periodicPSD}\,N\,R_{xy})$. -/
theorem periodic_discrepancy_variance_eq_periodicOtpCost
    (Rx Ry Rxy : PeriodicGrid N → Matrix m m ℂ) :
    (Rx 0 + Ry 0 - Rxy 0 - (Rxy 0)ᴴ).trace.re =
      periodicOtpCost N (periodicPSD N Rx) (periodicPSD N Ry) (periodicPSD N Rxy) := by
  have h0 : (Rxy 0)ᴴ.trace.re = (Rxy 0).trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have h1 :
      (Rx 0 + Ry 0 - Rxy 0 - (Rxy 0)ᴴ).trace.re =
        (Rx 0 + Ry 0 - Rxy 0).trace.re - (Rxy 0).trace.re := by
    rw [Matrix.trace_sub, Complex.sub_re, h0]
  rw [h1, ← periodicAverage_trace_periodicPSD_eq N (fun t ↦ Rx t + Ry t - Rxy t),
    ← periodicAverage_trace_periodicPSD_eq N Rxy, periodicOtpCost_def,
    periodicAverage_def, periodicAverage_def, periodicAverage_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hlin :
      periodicPSD N (fun t ↦ Rx t + Ry t - Rxy t) ℓ =
        periodicPSD N Rx ℓ + periodicPSD N Ry ℓ - periodicPSD N Rxy ℓ := by
    simp [periodicPSD_def, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hconj : ((periodicPSD N Rxy ℓ)ᴴ).trace.re = (periodicPSD N Rxy ℓ).trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  simp only [hlin, matrixOtpCost_def, RCLike.re_eq_complex_re, Matrix.trace_sub, Complex.sub_re,
    hconj]

omit [DecidableEq m] in
/-- Repaired spectral trace identity for circularly filtered periodic random fields:
for any left-acting frequency-domain filter transfer function $H : \mathbb{Z}_{\mathbf{N}}^d \to
\mathbb{C}^{m \times m}$ and true spectral weight $\Omega(\zeta_\ell) = H(\zeta_\ell)^*
H(\zeta_\ell)$ (`filterWeightMatrix (H ℓ)`), the normalized spectral average of
$\mathrm{Re}\,\mathrm{tr}(H(\zeta_\ell)(\Phi_x(\zeta_\ell) + \Phi_y(\zeta_\ell) -
\Phi_{xy}(\zeta_\ell) - \Phi_{xy}(\zeta_\ell)^*)H(\zeta_\ell)^*)$ equals
`periodicWeightedOtpCost N (fun ℓ ↦ filterWeightMatrix (H ℓ)) Φx Φy Φxy`. -/
theorem periodic_filtered_variance_eq_periodicWeightedOtpCost
    (H Φx Φy Φxy : PeriodicGrid N → Matrix m m ℂ) :
    periodicAverage N
        (fun ℓ ↦ (H ℓ * (Φx ℓ + Φy ℓ - Φxy ℓ - (Φxy ℓ)ᴴ) * (H ℓ)ᴴ).trace.re) =
      periodicWeightedOtpCost N (fun ℓ ↦ filterWeightMatrix (H ℓ)) Φx Φy Φxy := by
  rw [periodicWeightedOtpCost_def]
  congr 1
  ext ℓ
  exact filtered_discrepancy_trace_eq_matrixWeightedOtpCost (H ℓ) (Φx ℓ) (Φy ℓ) (Φxy ℓ)

/-- Schur-complement reformulation of the periodic optimal transport problem:
replacing block positive-semidefiniteness with the pointwise Schur-complement constraint preserves
the periodic optimal transport infimum. -/
theorem periodicOtpCost_sInf_eq_schur_sInf
    (Φx : PeriodicGrid N → Matrix m m ℂ)
    {Φy : PeriodicGrid N → Matrix m m ℂ} (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : PeriodicGrid N → Matrix m m ℂ,
        IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy ∧
          r = periodicOtpCost N Φx Φy Φxy} =
    sInf
      {r : ℝ | ∃ Φxy : PeriodicGrid N → Matrix m m ℂ,
        (∀ ℓ : PeriodicGrid N, (Φx ℓ - Φxy ℓ * (Φy ℓ)⁻¹ * (Φxy ℓ)ᴴ).PosSemidef) ∧
          r = periodicOtpCost N Φx Φy Φxy} := by
  congr 1
  ext r
  constructor <;> rintro ⟨Φxy, h, rfl⟩
  · exact ⟨Φxy, (isAdmissiblePeriodicCrossPSD_iff_schur N Φx hΦy Φxy).mp h, rfl⟩
  · exact ⟨Φxy, (isAdmissiblePeriodicCrossPSD_iff_schur N Φx hΦy Φxy).mpr h, rfl⟩

/-- Variational `IsLeast` characterization for the periodic $\Omega$-weighted optimal transport
problem on $\mathbb{Z}_{\mathbf{N}}^d$. -/
theorem isLeast_periodicWeightedOtpCost
    {Ω Φx Φy : PeriodicGrid N → Matrix m m ℂ}
    (hΩ : ∀ ℓ : PeriodicGrid N, (Ω ℓ).PosDef)
    (hΦx : ∀ ℓ : PeriodicGrid N, (Φx ℓ).PosDef)
    (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    IsLeast
      {r : ℝ | ∃ Φxy : PeriodicGrid N → Matrix m m ℂ,
        IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy ∧
          r = periodicWeightedOtpCost N Ω Φx Φy Φxy}
      (periodicWeightedHellingerDistSq N Ω Φx Φy) := by
  let Φxy_star : PeriodicGrid N → Matrix m m ℂ :=
    fun ℓ ↦ optimalCrossMatrix (Ω ℓ) (Φx ℓ) (Φy ℓ)
  have hAdm_star : IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy_star :=
    fun ℓ ↦ isAdmissibleCrossPSD_optimalCrossMatrix (hΩ ℓ) (hΦx ℓ) (hΦy ℓ)
  have hCost_star :
      periodicWeightedOtpCost N Ω Φx Φy Φxy_star =
        periodicWeightedHellingerDistSq N Ω Φx Φy := by
    rw [periodicWeightedOtpCost_def, periodicWeightedHellingerDistSq_def]
    congr 1
    ext ℓ
    exact matrixWeightedOtpCost_optimalCrossMatrix (hΩ ℓ) (hΦy ℓ)
  refine ⟨⟨Φxy_star, hAdm_star, hCost_star.symm⟩, ?_⟩
  rintro r ⟨Φxy, hAdm, rfl⟩
  rw [periodicWeightedHellingerDistSq_def, periodicWeightedOtpCost_def,
    periodicAverage_def, periodicAverage_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by positivity)
  exact matrixWeightedHellingerDistSq_le_matrixWeightedOtpCost (hΩ ℓ) (hΦx ℓ) (hΦy ℓ) (hAdm ℓ)

/-- Weighted Hellinger distance solution for periodic Gaussian random fields:
the optimal transport distance $d_\Omega(p_x, p_y)^2$ between zero-mean periodic Gaussian
stationary random fields with period $\mathbf{N}$ and weight function $\Omega$ equals
$\frac{1}{|\mathbf{N}|}\mathrm{tr}\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d}
(\Omega(\zeta_\ell)\Phi_x(\zeta_\ell) + \Omega(\zeta_\ell)\Phi_y(\zeta_\ell) -
2(\Phi_y(\zeta_\ell)^{1/2}\Omega(\zeta_\ell)\Phi_x(\zeta_\ell)\Omega(\zeta_\ell)
\Phi_y(\zeta_\ell)^{1/2})^{1/2})$. -/
theorem prop_4_periodic_hellinger_weighted
    {Ω Φx Φy : PeriodicGrid N → Matrix m m ℂ}
    (hΩ : ∀ ℓ : PeriodicGrid N, (Ω ℓ).PosDef)
    (hΦx : ∀ ℓ : PeriodicGrid N, (Φx ℓ).PosDef)
    (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : PeriodicGrid N → Matrix m m ℂ,
        IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy ∧
          r = periodicWeightedOtpCost N Ω Φx Φy Φxy} =
      periodicWeightedHellingerDistSq N Ω Φx Φy :=
  (isLeast_periodicWeightedOtpCost N hΩ hΦx hΦy).csInf_eq

/-- Variational `IsLeast` characterization for the unweighted periodic optimal transport
problem on $\mathbb{Z}_{\mathbf{N}}^d$. -/
theorem isLeast_periodicOtpCost
    {Φx Φy : PeriodicGrid N → Matrix m m ℂ}
    (hΦx : ∀ ℓ : PeriodicGrid N, (Φx ℓ).PosDef)
    (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    IsLeast
      {r : ℝ | ∃ Φxy : PeriodicGrid N → Matrix m m ℂ,
        IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy ∧
          r = periodicOtpCost N Φx Φy Φxy}
      (periodicHellingerDistSq N Φx Φy) := by
  simpa only [periodicWeightedOtpCost_one, periodicWeightedHellingerDistSq_one] using
    isLeast_periodicWeightedOtpCost N (fun _ ↦ Matrix.PosDef.one) hΦx hΦy

/-- Classical Hellinger distance solution for periodic Gaussian random fields:
the optimal transport distance $d(p_x, p_y)^2$ between zero-mean periodic Gaussian stationary
random fields with period $\mathbf{N}$ equals
$\frac{1}{|\mathbf{N}|}\mathrm{tr}\sum_{\ell \in \mathbb{Z}_{\mathbf{N}}^d}
(\Phi_x(\zeta_\ell) + \Phi_y(\zeta_\ell) -
2(\Phi_y(\zeta_\ell)^{1/2}\Phi_x(\zeta_\ell)\Phi_y(\zeta_\ell)^{1/2})^{1/2})$. -/
theorem prop_3_periodic_hellinger
    {Φx Φy : PeriodicGrid N → Matrix m m ℂ}
    (hΦx : ∀ ℓ : PeriodicGrid N, (Φx ℓ).PosDef)
    (hΦy : ∀ ℓ : PeriodicGrid N, (Φy ℓ).PosDef) :
    sInf
      {r : ℝ | ∃ Φxy : PeriodicGrid N → Matrix m m ℂ,
        IsAdmissiblePeriodicCrossPSD N Φx Φy Φxy ∧
          r = periodicOtpCost N Φx Φy Φxy} =
      periodicHellingerDistSq N Φx Φy :=
  (isLeast_periodicOtpCost N hΦx hΦy).csInf_eq

end PeriodicRandomFields

end Papers.arxiv_2104_13707
