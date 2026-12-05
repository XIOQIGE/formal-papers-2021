module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musa Furkan Keskin, Henk Wymeersch, Visa
   Koivunen, "MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?", arXiv:2103.15694
   (v1), https://arxiv.org/abs/2103.15694. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15694.MusicIdentifiability
public import Papers.arxiv_2103_15694.OmpCancellation

/-!
# Conventional 2-D FFT Benchmark, Algorithm 1 Pipeline, and Table 1 / Fig. 3 Scenarios

This module formalizes Section V and the end-to-end Algorithm 1 composition
of Keskin, Wymeersch, and Koivunen (`arXiv:2103.15694v1`):

1. **Standard 2-D FFT benchmark**: exact receive-beamformed fast-time/slow-time signal
   `Y_{θ̂}` and frequency/slow-time spectrum `Y^{FS} = F_N Y_{θ̂}`, together with the unitary
   frequency-domain ICI leakage kernel `C(ν) = F_N D(ν) F_N^H`. We prove that ICI-free
   observations experience zero subcarrier mixing, that ICI introduces strictly positive
   subcarrier distortion whenever `D(ν) ≠ I`, and that slow-time Doppler-aliased co-located
   targets collapse into a single indistinguishable target under the ICI-free model.
2. **End-to-end Algorithm 1 (APES-UML) pipeline**: wires Step 1 (MUSIC subspace identifiability),
   Step 2 (APES spatial zero-forcing & unstructured channel recovery), and Step 3 (2-D FFT
   delay-Doppler recovery & CFO-assisted Doppler ambiguity resolution).
3. **Table 1 & Fig. 3**: exact
   OFDM parameter consistency (including `v_max = 24.4140625 m/s` vs `v_max^{cfo} = 62500 m/s`)
   and a 5-target joint witness proving CP compliance, half-wavelength MUSIC identifiability,
   slow-time Doppler aliasing of Targets 1–3, fast-time ICI resolvability of Targets 1–3, and
   delay resolvability of Targets 4–5.
-/

public section

namespace Papers.arxiv_2103_15694

open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
open Matrix

/-! ### Standard 2-D FFT Benchmark and Frequency-Domain ICI Leakage Kernel -/

/-- Receive-beamformed fast-time/slow-time observation matrix `Y_{θ̂} = ∑_i Y_i [a_R*(θ̂)]_i`
in Eq. (62). -/
noncomputable def conventionalBeamformedObs {N M N_R : ℕ} (wavelength spacing θ_hat : ℝ)
    (Y : Fin N_R → Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  ∑ i : Fin N_R, star (ulaSteering N_R wavelength spacing θ_hat i) • Y i

lemma conventionalBeamformedObs_def {N M N_R : ℕ} (wavelength spacing θ_hat : ℝ)
    (Y : Fin N_R → Matrix (Fin N) (Fin M) ℂ) :
    conventionalBeamformedObs wavelength spacing θ_hat Y =
      ∑ i : Fin N_R, star (ulaSteering N_R wavelength spacing θ_hat i) • Y i := by rfl

/-- Frequency/slow-time observation matrix `Y^{FS} = F_N Y_{θ̂}` in Eq. (63). -/
noncomputable def conventionalFreqSlowTime {N M N_R : ℕ} (wavelength spacing θ_hat : ℝ)
    (Y : Fin N_R → Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.dftMatrix N * conventionalBeamformedObs wavelength spacing θ_hat Y

lemma conventionalFreqSlowTime_def {N M N_R : ℕ} (wavelength spacing θ_hat : ℝ)
    (Y : Fin N_R → Matrix (Fin N) (Fin M) ℂ) :
    conventionalFreqSlowTime wavelength spacing θ_hat Y =
      Matrix.dftMatrix N * conventionalBeamformedObs wavelength spacing θ_hat Y := by rfl

/-- Frequency-domain ICI subcarrier-coupling matrix `C(ν) = F_N D(ν) F_N^H`. -/
noncomputable def iciLeakageMatrix (N : ℕ) (f_c T ν : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.dftMatrix N * iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ

lemma iciLeakageMatrix_def (N : ℕ) (f_c T ν : ℝ) :
    iciLeakageMatrix N f_c T ν =
      Matrix.dftMatrix N * iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ := by rfl

/-- Receive array spatial beamforming gain `a_R(θ̂)^H a_R(θ)`. -/
noncomputable def rxBeamGain (N_R : ℕ) (wavelength spacing θ_hat θ : ℝ) : ℂ :=
  star (ulaSteering N_R wavelength spacing θ_hat) ⬝ᵥ ulaSteering N_R wavelength spacing θ

lemma rxBeamGain_def (N_R : ℕ) (wavelength spacing θ_hat θ : ℝ) :
    rxBeamGain N_R wavelength spacing θ_hat θ =
      star (ulaSteering N_R wavelength spacing θ_hat) ⬝ᵥ ulaSteering N_R wavelength spacing θ := by
  rfl

/-- At matched steering `θ̂ = θ`, the receive array gain equals `N_R`. -/
theorem rxBeamGain_self (N_R : ℕ) (wavelength spacing θ : ℝ) :
    rxBeamGain N_R wavelength spacing θ θ = (N_R : ℂ) := by
  rw [rxBeamGain_def, star_dotProduct_self_eq_vecNormSq, vecNormSq_ulaSteering]
  simp

/-- At zero Doppler `ν = 0`, the ICI leakage matrix reduces to the identity. -/
theorem iciLeakageMatrix_zero (N : ℕ) [NeZero N] (f_c T : ℝ) :
    iciLeakageMatrix N f_c T 0 = 1 := by
  rw [iciLeakageMatrix_def, iciMatrix_zero, Matrix.mul_one, dftMatrix_mul_conjTranspose_self]

/-- Left unitarity `C(ν)^H C(ν) = I` of the frequency-domain ICI leakage matrix. -/
theorem conjTranspose_iciLeakageMatrix_mul_self (N : ℕ) [NeZero N] (f_c T ν : ℝ) :
    (iciLeakageMatrix N f_c T ν)ᴴ * iciLeakageMatrix N f_c T ν = 1 := by
  have hF1 : (Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N = 1 := by
    simpa using Matrix.dftMatrix_conjTranspose_mul_self N
  have hF2 : Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := dftMatrix_mul_conjTranspose_self N
  rw [iciLeakageMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  calc
    Matrix.dftMatrix N * ((iciMatrix N f_c T ν)ᴴ * ((Matrix.dftMatrix N)ᴴ *
        (Matrix.dftMatrix N * (iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ))))
      = Matrix.dftMatrix N * ((iciMatrix N f_c T ν)ᴴ *
          (((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) *
            (iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.dftMatrix N * (((iciMatrix N f_c T ν)ᴴ * iciMatrix N f_c T ν) *
          (Matrix.dftMatrix N)ᴴ) := by rw [hF1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [conjTranspose_iciMatrix_mul_self, Matrix.one_mul, hF2]

/-- Right unitarity `C(ν) C(ν)^H = I` of the frequency-domain ICI leakage matrix. -/
theorem iciLeakageMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] (f_c T ν : ℝ) :
    iciLeakageMatrix N f_c T ν * (iciLeakageMatrix N f_c T ν)ᴴ = 1 := by
  have hF1 : (Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N = 1 := by
    simpa using Matrix.dftMatrix_conjTranspose_mul_self N
  have hF2 : Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := dftMatrix_mul_conjTranspose_self N
  rw [iciLeakageMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  calc
    Matrix.dftMatrix N * (iciMatrix N f_c T ν * ((Matrix.dftMatrix N)ᴴ *
        (Matrix.dftMatrix N * ((iciMatrix N f_c T ν)ᴴ * (Matrix.dftMatrix N)ᴴ))))
      = Matrix.dftMatrix N * (iciMatrix N f_c T ν *
          (((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) *
            ((iciMatrix N f_c T ν)ᴴ * (Matrix.dftMatrix N)ᴴ))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.dftMatrix N * ((iciMatrix N f_c T ν * (iciMatrix N f_c T ν)ᴴ) *
          (Matrix.dftMatrix N)ᴴ) := by rw [hF1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [iciMatrix_mul_conjTranspose_self, Matrix.one_mul, hF2]

/-- Frequency-domain ICI vanishes (`C(ν) = I`) iff fast-time ICI vanishes (`D(ν) = I`). -/
theorem iciLeakageMatrix_eq_one_iff (N : ℕ) [NeZero N] (f_c T ν : ℝ) :
    iciLeakageMatrix N f_c T ν = 1 ↔ iciMatrix N f_c T ν = 1 := by
  have hF1 : (Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N = 1 := by
    simpa using Matrix.dftMatrix_conjTranspose_mul_self N
  have hF2 : Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := dftMatrix_mul_conjTranspose_self N
  constructor
  · intro h
    have h1 := congr_arg (fun A ↦ (Matrix.dftMatrix N)ᴴ * A * Matrix.dftMatrix N) h
    simp only [iciLeakageMatrix_def, Matrix.mul_one] at h1
    calc
      iciMatrix N f_c T ν
        = ((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) * iciMatrix N f_c T ν *
            ((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) := by rw [hF1, Matrix.one_mul,
              Matrix.mul_one]
      _ = (Matrix.dftMatrix N)ᴴ *
            (Matrix.dftMatrix N * iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ) *
            Matrix.dftMatrix N := by simp only [Matrix.mul_assoc]
      _ = (Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N := h1
      _ = 1 := hF1
  · intro h
    rw [iciLeakageMatrix_def, h, Matrix.mul_one, hF2]

/-- Diagonal entries of `C(ν)` equal the subcarrier-independent average `(1/N) ∑_ℓ [D(ν)]_{ℓ,ℓ}`. -/
theorem iciLeakageMatrix_diag_apply (N : ℕ) (f_c T ν : ℝ) (r : Fin N) :
    iciLeakageMatrix N f_c T ν r r =
      (N : ℂ)⁻¹ * ∑ ℓ : Fin N, iciMatrix N f_c T ν ℓ ℓ := by
  rw [iciLeakageMatrix_def]
  have hsum : (Matrix.dftMatrix N * iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ) r r =
      ∑ ℓ : Fin N, Matrix.dftMatrix N r ℓ * iciMatrix N f_c T ν ℓ ℓ *
        star (Matrix.dftMatrix N r ℓ) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, iciMatrix_def, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq']
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hdft : Matrix.dftMatrix N r ℓ * star (Matrix.dftMatrix N r ℓ) = (N : ℂ)⁻¹ := by
    rw [Matrix.dftMatrix_apply, star_mul]
    have hs : (Real.sqrt N : ℂ)⁻¹ * star ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      change (Real.sqrt N : ℂ)⁻¹ * (starRingEnd ℂ) ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hnorm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ℓ : ℂ) / (N : ℂ))‖ =
        1 := by
      rw [show (-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ℓ : ℂ) / (N : ℂ) =
        ((-2 * Real.pi * (r : ℝ) * (ℓ : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ℓ : ℂ) / (N : ℂ)) *
        star (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ℓ : ℂ) / (N : ℂ))) = 1 := by
      change _ * (starRingEnd ℂ) _ = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    calc
      (_ * _) * (_ * _)
        = ((Real.sqrt N : ℂ)⁻¹ * star ((Real.sqrt N : ℂ)⁻¹)) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ℓ : ℂ) / (N : ℂ)) *
              star (Complex.exp
                (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (ℓ : ℂ) / (N : ℂ)))) := by ring
      _ = (N : ℂ)⁻¹ := by rw [hs, hexp, mul_one]
  rw [mul_right_comm, hdft]

/-- Exact frequency/slow-time expansion of the standard 2-D FFT benchmark on the ICI-free
observation model (Eqs. (62)–(64)): zero subcarrier mixing occurs. -/
theorem conventionalFreqSlowTime_iciFree_eq {N M N_T N_R K : ℕ} [NeZero N]
    (wavelength spacing f_c Δf T_sym θ_hat : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) :
    conventionalFreqSlowTime wavelength spacing θ_hat
        (iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X α τ ν θ Z) =
      (∑ k : Fin K,
        (α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
          rxBeamGain N_R wavelength spacing θ_hat (θ k)) •
          (X ⊙ outerProd (delaySteering N Δf (τ k)) (dopplerSteering M f_c T_sym (ν k)))) +
        conventionalFreqSlowTime wavelength spacing θ_hat Z := by
  have hF2 : Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := dftMatrix_mul_conjTranspose_self N
  rw [conventionalFreqSlowTime_def, conventionalFreqSlowTime_def, conventionalBeamformedObs_def,
    conventionalBeamformedObs_def]
  simp_rw [iciFreeAntennaFrameObs_def, smul_add, Finset.sum_add_distrib, Matrix.mul_add]
  congr 1
  simp_rw [Finset.smul_sum, smul_smul, effectiveAntennaGain_def]
  rw [Finset.sum_comm, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hF2, Matrix.one_mul]
  have hsc : (∑ i : Fin N_R, star (ulaSteering N_R wavelength spacing θ_hat i) *
      (α k * ulaSteering N_R wavelength spacing (θ k) i *
        (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T))) =
      α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
        rxBeamGain N_R wavelength spacing θ_hat (θ k) := by
    rw [rxBeamGain_def]
    change _ = _ * ∑ i : Fin N_R, star (ulaSteering N_R wavelength spacing θ_hat i) *
      ulaSteering N_R wavelength spacing (θ k) i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsc]

/-- Exact frequency/slow-time expansion of the standard 2-D FFT benchmark on the true ICI
observation model (Eqs. (10), (62)–(63)): each target passes through `C(ν_k) = F_N D(ν_k) F_N^H`. -/
theorem conventionalFreqSlowTime_eq {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym θ_hat : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) :
    conventionalFreqSlowTime wavelength spacing θ_hat
        (antennaFrameObs wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Z) =
      (∑ k : Fin K,
        (α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
          rxBeamGain N_R wavelength spacing θ_hat (θ k)) •
          (iciLeakageMatrix N f_c T (ν k) *
            (X ⊙ outerProd (delaySteering N Δf (τ k)) (dopplerSteering M f_c T_sym (ν k))))) +
        conventionalFreqSlowTime wavelength spacing θ_hat Z := by
  rw [conventionalFreqSlowTime_def, conventionalFreqSlowTime_def, conventionalBeamformedObs_def,
    conventionalBeamformedObs_def]
  simp_rw [antennaFrameObs_def, smul_add, Finset.sum_add_distrib, Matrix.mul_add]
  congr 1
  simp_rw [Finset.smul_sum, smul_smul, effectiveAntennaGain_def]
  rw [Finset.sum_comm, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_smul, iciLeakageMatrix_def]
  simp only [Matrix.mul_assoc]
  have hsc : (∑ i : Fin N_R, star (ulaSteering N_R wavelength spacing θ_hat i) *
      (α k * ulaSteering N_R wavelength spacing (θ k) i *
        (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T))) =
      α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
        rxBeamGain N_R wavelength spacing θ_hat (θ k) := by
    rw [rxBeamGain_def]
    change _ = _ * ∑ i : Fin N_R, star (ulaSteering N_R wavelength spacing θ_hat i) *
      ulaSteering N_R wavelength spacing (θ k) i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsc]

/-- Exact ICI-induced distortion in the 2-D FFT frequency/slow-time spectrum for a single target:
`Y^{FS} - Y^{FS, ICI-free}` equals the scaled action of `C(ν) - I` on `X ⊙ b(τ) c(ν)^H`. -/
theorem conventionalFreqSlowTime_sub_iciFree_singleTarget {N M N_T N_R : ℕ} [NeZero N]
    (wavelength spacing f_c Δf T T_sym θ_hat : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) :
    conventionalFreqSlowTime wavelength spacing θ_hat
        (antennaFrameObs wavelength spacing f_c Δf T T_sym f_T X
          (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν) (fun _ ↦ θ) Z) -
      conventionalFreqSlowTime wavelength spacing θ_hat
        (iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X
          (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν) (fun _ ↦ θ) Z) =
      (α * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
        rxBeamGain N_R wavelength spacing θ_hat θ) •
        ((iciLeakageMatrix N f_c T ν - 1) *
          (X ⊙ outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν))) := by
  rw [conventionalFreqSlowTime_eq, conventionalFreqSlowTime_iciFree_eq]
  simp only [Fin.sum_univ_one, add_sub_add_right_eq_sub, ← smul_sub, Matrix.sub_mul, Matrix.one_mul]

/-- Strict ICI distortion in the 2-D FFT spectrum: if `N ≥ 2`, `ν ∈ (-ν_max^{cfo}, ν_max^{cfo}]`
is nonzero, the target gain and beam gains are nonzero, and some symbol `m` has nonzero fast-time
tap `1` after IDFT of `X_m ⊙ b(τ)`, then the ICI distortion energy is strictly positive. -/
theorem conventionalFreqSlowTime_iciDistortion_pos {N M N_T N_R : ℕ} [NeZero N]
    (hN : 2 ≤ N) {wavelength spacing f_c Δf T T_sym θ_hat : ℝ} (hfc : 0 < f_c) (hT : 0 < T)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    {α : ℂ} (hα : α ≠ 0) (τ θ : ℝ)
    (htx : ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T ≠ 0)
    (hrx : rxBeamGain N_R wavelength spacing θ_hat θ ≠ 0)
    {ν : ℝ} (hν_mem : ν ∈ Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T))
    (hν_ne : ν ≠ 0) (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) {m : Fin M}
    (hv1 : (Matrix.dftMatrix N)ᴴ.mulVec (fun n ↦ X n m * delaySteering N Δf τ n)
      ⟨1, by omega⟩ ≠ 0) :
    0 < frobNormSq
      (conventionalFreqSlowTime wavelength spacing θ_hat
          (antennaFrameObs wavelength spacing f_c Δf T T_sym f_T X
            (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν) (fun _ ↦ θ) Z) -
        conventionalFreqSlowTime wavelength spacing θ_hat
          (iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X
            (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν) (fun _ ↦ θ) Z)) := by
  rw [conventionalFreqSlowTime_sub_iciFree_singleTarget]
  refine lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm fun h0 ↦ ?_)
  rw [frobNormSq_eq_zero_iff] at h0
  have hscalar : α * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
      rxBeamGain N_R wavelength spacing θ_hat θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα htx) hrx
  have hmat : (iciLeakageMatrix N f_c T ν - 1) *
      (X ⊙ outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν)) = 0 :=
    (smul_eq_zero.mp h0).resolve_left hscalar
  have hF1 : (Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N = 1 := by
    simpa using Matrix.dftMatrix_conjTranspose_mul_self N
  have hleft : (Matrix.dftMatrix N)ᴴ * (iciLeakageMatrix N f_c T ν - 1) =
      (iciMatrix N f_c T ν - 1) * (Matrix.dftMatrix N)ᴴ := by
    rw [iciLeakageMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF1, Matrix.one_mul]
  have hzero : (Matrix.dftMatrix N)ᴴ * ((iciLeakageMatrix N f_c T ν - 1) *
      (X ⊙ outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν))) = 0 := by
    rw [hmat, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, hleft] at hzero
  have hentry := congr_fun (congr_fun hzero ⟨1, by omega⟩) m
  have hcol : ((((iciMatrix N f_c T ν - 1) * (Matrix.dftMatrix N)ᴴ) *
      (X ⊙ outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν))) :
        Matrix (Fin N) (Fin M) ℂ) ⟨1, by omega⟩ m =
      star (dopplerSteering M f_c T_sym ν m) *
        (iciMatrix N f_c T ν ⟨1, by omega⟩ ⟨1, by omega⟩ - 1) *
        (Matrix.dftMatrix N)ᴴ.mulVec (fun n ↦ X n m * delaySteering N Δf τ n) ⟨1, by omega⟩ := by
    have hdiag_sub : ∀ r s : Fin N,
        (iciMatrix N f_c T ν - 1) r s =
          if r = s then iciMatrix N f_c T ν r r - 1 else 0 := fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs, iciMatrix_apply_ne _ _ _ _ hrs]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hdiag_sub, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.hadamard_apply, outerProd_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  rw [hcol, Matrix.zero_apply] at hentry
  have hdop_ne : star (dopplerSteering M f_c T_sym ν m) ≠ 0 := by
    intro hd; have hn := norm_dopplerSteering_apply M f_c T_sym ν m
    rw [← norm_star, hd, norm_zero] at hn; exact zero_ne_one hn
  have hD1_ne : iciMatrix N f_c T ν ⟨1, by omega⟩ ⟨1, by omega⟩ - 1 ≠ 0 := by
    intro hsub
    have hD1 : iciMatrix N f_c T ν ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := sub_eq_zero.mp hsub
    have hD_eq : iciMatrix N f_c T ν = iciMatrix N f_c T 0 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [iciMatrix_apply_same, iciMatrix_apply_same]
        have hp : Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (a : ℝ) / (N : ℝ)) *
              ν : ℝ) : ℂ)) =
            (iciMatrix N f_c T ν ⟨1, by omega⟩ ⟨1, by omega⟩) ^ (a : ℕ) := by
          rw [iciMatrix_apply_same, ← Complex.exp_nat_mul]
          congr 1; simp only [Nat.cast_one]; push_cast; ring
        rw [hp, hD1, one_pow]
        simp
      · rw [iciMatrix_apply_ne _ _ _ _ hab, iciMatrix_apply_ne _ _ _ _ hab]
    have h0_mem : (0 : ℝ) ∈ Set.Ioc (-maxUnambiguousCfo N f_c T) (maxUnambiguousCfo N f_c T) := by
      have hpos : 0 < maxUnambiguousCfo N f_c T := by
        rw [maxUnambiguousCfo_def]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        positivity
      exact ⟨neg_lt_zero.mpr hpos, hpos.le⟩
    exact hν_ne (injOn_iciMatrix_Ioc hN hfc hT hν_mem h0_mem hD_eq)
  exact mul_ne_zero (mul_ne_zero hdop_ne hD1_ne) hv1 hentry

/-- Indistinguishability of slow-time Doppler-aliased co-located targets under the ICI-free model:
two targets sharing `(τ, θ)` with `c(ν₀) = c(ν₁)` produce the exact same ICI-free data cube (and
hence identical ICI-free 2-D FFT spectrum) as a single combined target with gain `α₀ + α₁`. -/
theorem iciFree_aliased_pair_eq_singleTarget {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α₀ α₁ : ℂ) (τ ν₀ ν₁ θ : ℝ)
    (halias : dopplerSteering M f_c T_sym ν₀ = dopplerSteering M f_c T_sym ν₁)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) (i : Fin N_R) :
    iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X
        ![α₀, α₁] ![τ, τ] ![ν₀, ν₁] ![θ, θ] Z i =
      iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X
        (fun _ : Fin 1 ↦ α₀ + α₁) (fun _ ↦ τ) (fun _ ↦ ν₀) (fun _ ↦ θ) Z i := by
  simp only [iciFreeAntennaFrameObs_def, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, effectiveAntennaGain_def, ← halias, ← add_smul]
  congr 2; ring

/-! ### End-to-End Algorithm 1 (APES-UML) Pipeline Composition -/

/-- End-to-end noiseless recovery guarantee for Algorithm 1:
- **Step 1 (MUSIC)**: under Lemma 1's delay/Doppler separation and half-wavelength ULA spacing
  (`K < N_R`, distinct angles in `(-π/2, π/2)`), the expected spatial covariance matrix equals the
  low-rank MUSIC model and the MUSIC denominator vanishes on `(-π/2, π/2)` precisely at the `K`
  true target angles.
- **Step 2 (APES spatial zero-forcing)**: for any target `k₀`, there exists a unit-gain
  zero-forcing beamformer `w ∈ W(θ_{k₀})` achieving zero APES objective at `ν_{k₀}` and exact
  recovery of the `L`-tap channel `H₀`.
- **Step 3 (Delay-Doppler & CFO disambiguation)**: given `F_{N,L} H₀ = ᾱ b(τ_{k₀}) c(ν_{k₀})^H`
  with folded Doppler `ν_fold ∈ [-ν_max, ν_max)`, the 2-D FFT correlation peaks at `(τ_{k₀},
  ν_fold)` with exact gain `ᾱ` and Eq. (36) recovers the true unambiguous Doppler `ν_{k₀}`. -/
theorem apesUml_endToEnd_recovery {N M L N_T N_R K : ℕ} [NeZero N] [NeZero M]
    (hL : L ≤ N) (hK : K < N_R)
    {wavelength f_c Δf T T_sym σ_x σ : ℝ} (hwl : 0 < wavelength) (hfc : 0 < f_c)
    (hTsym : 0 < T_sym) (hσx : 0 < σ_x)
    (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (hα : ∀ k, α k ≠ 0)
    (htx : ∀ k, ulaSteering N_T wavelength (wavelength / 2) (θ k) ⬝ᵥ f_T ≠ 0)
    (hθ_range : ∀ k, θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_inj : Function.Injective θ)
    (hsep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂) = 0 ∨
      star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ
        dopplerSteering M f_c T_sym (ν k₁) = 0)
    (X : Matrix (Fin N) (Fin M) ℂ) (hx : ∀ n m, X n m ≠ 0)
    (k₀ : Fin K) (H₀ : Matrix (Fin L) (Fin M) ℂ)
    (hH₀ : dftSubmatrix N L hL * H₀ =
      (α k₀ * (ulaSteering N_T wavelength (wavelength / 2) (θ k₀) ⬝ᵥ f_T)) •
        outerProd (delaySteering N Δf (τ k₀)) (dopplerSteering M f_c T_sym (ν k₀)))
    {ν_fold : ℝ} {foldIdx : ℤ}
    (hν_fold : ν_fold ∈ Set.Ico (-maxUnambiguousDoppler f_c T_sym)
      (maxUnambiguousDoppler f_c T_sym))
    (hfold : ν k₀ = ν_fold + 2 * maxUnambiguousDoppler f_c T_sym * (foldIdx : ℝ)) :
    let spacing := wavelength / 2
    let R_model := modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ
    let hR_herm := isHermitian_modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ
    let Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ :=
      fun m ↦ spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ 0 m
    let Xbar : Fin M → Matrix (Fin N) (Fin L) ℂ :=
      fun m ↦ transformedPilotMatrix N L hL (fun n : Fin N ↦ X n m)
    -- Step 1: exact stochastic SCM expectation and MUSIC zero-locus angle identifiability
    (∫ ω, spatialCovMatrix (fun m ↦ spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T
        (scmJointX ω) α τ ν θ (scmJointZbar ω) m) ∂scmJointMeasure N M N_R σ_x σ = R_model) ∧
    (∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      musicDenominator wavelength spacing hR_herm K θ' = 0 ↔ ∃ k : Fin K, θ' = θ k) ∧
    -- Step 2: APES zero-forcing beamformer & exact L-tap channel recovery
    (∃ w ∈ steeringConstraintSet N_R wavelength spacing (θ k₀),
      apesObjective f_c T Ybar Xbar w H₀ (ν k₀) = 0 ∧
      ∀ m : Fin M, apesChannelEstVec f_c T Ybar Xbar m w (ν k₀) = fun ℓ : Fin L ↦ H₀ ℓ m) ∧
    -- Step 3: 2-D FFT delay-Doppler recovery & exact CFO ambiguity resolution
    (delayDopplerGainEst Δf f_c T_sym (dftSubmatrix N L hL * H₀) (τ k₀) ν_fold =
        α k₀ * (ulaSteering N_T wavelength spacing (θ k₀) ⬝ᵥ f_T) ∧
      resolveDopplerAmbiguity f_c T_sym ν_fold (ν k₀) = ν k₀) := by
  intro spacing R_model hR_herm Ybar Xbar
  have hli : LinearIndependent ℂ (fun k : Fin K ↦ ulaSteering N_R wavelength spacing (θ k)) :=
    linearIndependent_ulaSteering_halfWavelength hK.le hwl hθ_range hθ_inj
  have hstep1_exp := integral_spatialCovMatrix_scmJointMeasure_eq_model_of_separated
    (N := N) (M := M) (N_R := N_R) wavelength spacing f_c Δf T T_sym σ_x σ f_T α τ ν θ hsep
  have hstep1_music : ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      musicDenominator wavelength spacing hR_herm K θ' = 0 ↔ ∃ k : Fin K, θ' = θ k := by
    intro θ' hθ'
    constructor
    · intro hzero
      by_contra hnot
      have hpos := (musicSpectrum_pos_of_nonTarget_halfWavelength hK hwl.ne' σ_x σ
        (NeZero.pos N) (NeZero.pos M) hσx.ne' f_T hα hθ_inj hθ_range htx hR_herm hθ'
        (fun k h ↦ hnot ⟨k, h⟩)).1
      exact hpos.ne' hzero
    · rintro ⟨k, rfl⟩
      exact musicDenominator_eq_zero_of_target hK.le wavelength spacing σ_x σ (NeZero.pos N)
        (NeZero.pos M) hσx.ne' f_T hα θ htx
        (linearIndependent_ulaSteering_star_halfWavelength hK.le hwl.ne' hθ_inj hθ_range)
        hR_herm k
  obtain ⟨w, hw_mem, _, hw_obj, hw_ch⟩ := exists_zeroForcing_beamformer_apesRecovery hL wavelength
    spacing f_c Δf T T_sym f_T X hx α τ ν θ hli k₀ H₀ hH₀
  have hdop_eq : dopplerSteering M f_c T_sym (ν k₀) = dopplerSteering M f_c T_sym ν_fold := by
    rw [hfold, show 2 * maxUnambiguousDoppler f_c T_sym * (foldIdx : ℝ) =
      2 * (foldIdx : ℝ) * maxUnambiguousDoppler f_c T_sym by ring]
    exact dopplerSteering_add_int_period M hfc.ne' hTsym.ne' ν_fold foldIdx
  have hH₀_fold : dftSubmatrix N L hL * H₀ =
      (α k₀ * (ulaSteering N_T wavelength spacing (θ k₀) ⬝ᵥ f_T)) •
        outerProd (delaySteering N Δf (τ k₀)) (dopplerSteering M f_c T_sym ν_fold) := by
    rw [hH₀, hdop_eq]
  have hstep3 := singleTarget_delayDoppler_recovery (N := N) (M := M) Δf f_c T_sym
    (α k₀ * (ulaSteering N_T wavelength spacing (θ k₀) ⬝ᵥ f_T)) (τ k₀) ν_fold
  refine ⟨hstep1_exp, hstep1_music, ⟨w, hw_mem, hw_obj, hw_ch⟩, ?_,
    resolveDopplerAmbiguity_exact hfc hTsym hν_fold hfold⟩
  rw [hH₀_fold]
  exact hstep3.2.2.1

/-! ### Table 1 Exact OFDM Parameters and Fig. 3 Five-Target ICI Resolvability Scenario -/

/-- Speed of light `c = 3 × 10^8 m/s`. -/
def table1SpeedOfLight : ℝ := 3e8

/-- Carrier frequency `f_c = 60 GHz` (Table 1). -/
def table1Fc : ℝ := 60e9

/-- Total bandwidth `B = 50 MHz` (Table 1). -/
def table1Bandwidth : ℝ := 50e6

/-- Number of subcarriers `N = 2048` (Table 1). -/
def table1N : ℕ := 2048

/-- Number of OFDM symbols `M = 64` (Table 1). -/
def table1M : ℕ := 64

/-- Number of TX antennas `N_T = 8` (Table 1). -/
def table1NT : ℕ := 8

/-- Number of RX antennas `N_R = 8` (Table 1). -/
def table1NR : ℕ := 8

/-- Exact subcarrier spacing `Δf = B / N = 50 MHz / 2048 = 24414.0625 Hz` (Table 1: `24.41 kHz`). -/
noncomputable def table1DeltaF : ℝ := table1Bandwidth / (table1N : ℝ)

/-- Elementary OFDM symbol duration `T = 1 / Δf = 40.96 μs` (Table 1). -/
noncomputable def table1T : ℝ := 1 / table1DeltaF

/-- Cyclic prefix duration `T_cp = T / 4 = 10.24 μs` (Table 1). -/
noncomputable def table1Tcp : ℝ := table1T / 4

/-- Total OFDM symbol duration `T_sym = T + T_cp = 51.2 μs` (Table 1). -/
noncomputable def table1Tsym : ℝ := table1T + table1Tcp

/-- Carrier wavelength `λ = c / f_c = 5 mm` (Table 1). -/
noncomputable def table1Wavelength : ℝ := table1SpeedOfLight / table1Fc

/-- Exact Table 1 OFDM radar parameter consistency:
- `T = 40.96 μs`, `T_cp = 10.24 μs`, `T_sym = 51.2 μs`, `M T_sym = 3.2768 ms`;
- `ΔR = c / (2 B) = 3 m`, `R_max = c / (2 Δf) = 6144 m`, `R_max T_cp / T = 1536 m`;
- standard unambiguous velocity `v_max = (c/2) ν_max = 24.4140625 m/s` (`24.41 m/s`);
- ICI-exploitation unambiguous velocity `v_max^{cfo} = (c/2) ν_max^{cfo} = 62500 m/s`,
  with exact ratio `ν_max^{cfo} / ν_max = (T_sym / T) * N = 2560`. -/
theorem table1_parameters_consistent :
    table1T = 40.96e-6 ∧
    table1Tcp = 10.24e-6 ∧
    table1Tsym = 51.2e-6 ∧
    (table1M : ℝ) * table1Tsym = 3.2768e-3 ∧
    table1SpeedOfLight / (2 * table1Bandwidth) = 3 ∧
    table1SpeedOfLight / (2 * table1DeltaF) = 6144 ∧
    (table1SpeedOfLight / (2 * table1DeltaF)) * (table1Tcp / table1T) = 1536 ∧
    (table1SpeedOfLight / 2) * maxUnambiguousDoppler table1Fc table1Tsym = 24.4140625 ∧
    (table1SpeedOfLight / 2) * maxUnambiguousCfo table1N table1Fc table1T = 62500 ∧
    maxUnambiguousCfo table1N table1Fc table1T /
      maxUnambiguousDoppler table1Fc table1Tsym = 2560 := by
  simp only [table1SpeedOfLight, table1Fc, table1Bandwidth, table1N, table1M, table1DeltaF,
    table1T, table1Tcp, table1Tsym, maxUnambiguousDoppler_def, maxUnambiguousCfo_def]
  norm_num

/-- Concrete 5-target Fig. 3 scenario under Table 1 parameters:
- Targets 0, 1, 2 share range `60 m` (`τ = 0.4 μs`), angle `-35°`, and slow-time Doppler steering
  vector `c(ν₀) = c(ν₁) = c(ν₂)` (velocities `40 m/s`, `40 + 4 v_max ≈ 137.66 m/s`,
  `40 - 6 v_max ≈ -106.48 m/s`, all folding to `-8.828125 m/s ∈ [-v_max, v_max)`), so ICI-free
  2-D FFT cannot separate them, yet their fast-time ICI matrices `D(ν₀), D(ν₁), D(ν₂)` are
  pairwise distinct and Eq. (36) recovers every true velocity.
- Targets 3, 4 share angle `-25°` and velocity `100 m/s` (`D(ν₃) = D(ν₄)`), with distinct ranges
  `20 m` and `85 m` yielding distinct delay steering vectors `b(τ₃) ≠ b(τ₄)`.
- All 5 targets satisfy the CP bound `0 ≤ τ_k ≤ T_cp`, and the two target angles `{-35°, -25°}`
  give linearly independent half-wavelength RX steering vectors (`2 < N_R = 8`). -/
theorem fig3_fiveTarget_scenario_resolvable :
    let c := table1SpeedOfLight
    let f_c := table1Fc
    let Δf := table1DeltaF
    let T := table1T
    let T_cp := table1Tcp
    let T_sym := table1Tsym
    let wl := table1Wavelength
    let d := wl / 2
    let νmax := maxUnambiguousDoppler f_c T_sym
    let νmax_cfo := maxUnambiguousCfo table1N f_c T
    let θ_deg : Fin 2 → ℝ := ![-35 * Real.pi / 180, -25 * Real.pi / 180]
    let R_m : Fin 5 → ℝ := ![60, 60, 60, 20, 85]
    let τ : Fin 5 → ℝ := fun k ↦ 2 * R_m k / c
    let ν_fold : ℝ := 2 * 40 / c - 2 * νmax
    let ν : Fin 5 → ℝ :=
      ![ν_fold + 2 * νmax * (1 : ℤ), ν_fold + 2 * νmax * (3 : ℤ),
        ν_fold + 2 * νmax * (-2 : ℤ), 2 * 100 / c, 2 * 100 / c]
    -- (1) All 5 delays satisfy the cyclic prefix bound `0 ≤ τ_k ≤ T_cp`
    (∀ k : Fin 5, 0 ≤ τ k ∧ τ k ≤ T_cp) ∧
    -- (2) All 5 Dopplers lie in the fast-time unambiguous ICI band `(-ν_max^{cfo}, ν_max^{cfo}]`
    (∀ k : Fin 5, ν k ∈ Set.Ioc (-νmax_cfo) νmax_cfo) ∧
    -- (3) Targets 0, 1, 2 are slow-time aliased (`c(ν_i) = c(ν_j)`) yet resolved by fast-time ICI
    (dopplerSteering table1M f_c T_sym (ν 0) = dopplerSteering table1M f_c T_sym (ν 1) ∧
      dopplerSteering table1M f_c T_sym (ν 0) = dopplerSteering table1M f_c T_sym (ν 2) ∧
      iciMatrix table1N f_c T (ν 0) ≠ iciMatrix table1N f_c T (ν 1) ∧
      iciMatrix table1N f_c T (ν 0) ≠ iciMatrix table1N f_c T (ν 2) ∧
      iciMatrix table1N f_c T (ν 1) ≠ iciMatrix table1N f_c T (ν 2)) ∧
    -- (4) Eq. (36) recovers true velocities of Targets 0, 1, 2 from `ν_fold` and `ν_k`
    (resolveDopplerAmbiguity f_c T_sym ν_fold (ν 0) = ν 0 ∧
      resolveDopplerAmbiguity f_c T_sym ν_fold (ν 1) = ν 1 ∧
      resolveDopplerAmbiguity f_c T_sym ν_fold (ν 2) = ν 2) ∧
    -- (5) Targets 3 and 4 share velocity (`ν 3 = ν 4`) but have distinct delay steering vectors
    (ν 3 = ν 4 ∧ delaySteering table1N Δf (τ 3) ≠ delaySteering table1N Δf (τ 4)) ∧
    -- (6) Half-wavelength RX steering vectors at `{-35°, -25°}` are linearly independent (`2 < 8`)
    LinearIndependent ℂ (fun j : Fin 2 ↦ ulaSteering table1NR wl d (θ_deg j)) := by
  intro c f_c Δf T T_cp T_sym wl d νmax νmax_cfo θ_deg R_m τ ν_fold ν
  have hfc : 0 < f_c := by simp [f_c, table1Fc]; norm_num
  have hT : 0 < T := by
    simp [T, table1T, table1DeltaF, table1Bandwidth, table1N]; norm_num
  have hTsym : 0 < T_sym := by
    simp [T_sym, table1Tsym, table1Tcp, table1T, table1DeltaF, table1Bandwidth, table1N]; norm_num
  have hwl : 0 < wl := by simp [wl, table1Wavelength, table1SpeedOfLight, table1Fc]; norm_num
  have hcp : ∀ k : Fin 5, 0 ≤ τ k ∧ τ k ≤ T_cp := by
    intro k
    fin_cases k <;>
      simp [τ, R_m, c, T_cp, table1SpeedOfLight, table1Tcp, table1T, table1DeltaF,
        table1Bandwidth, table1N] <;> norm_num
  have hband : ∀ k : Fin 5, ν k ∈ Set.Ioc (-νmax_cfo) νmax_cfo := by
    intro k
    fin_cases k <;>
      simp [ν, ν_fold, νmax, νmax_cfo, c, f_c, T, T_sym, table1SpeedOfLight, table1Fc, table1N,
        table1DeltaF, table1Bandwidth, table1T, table1Tcp, table1Tsym,
        maxUnambiguousDoppler_def, maxUnambiguousCfo_def] <;> norm_num
  have hfold_mem : ν_fold ∈ Set.Ico (-νmax) νmax := by
    simp [ν_fold, νmax, c, f_c, T_sym, table1SpeedOfLight, table1Fc, table1N, table1DeltaF,
      table1Bandwidth, table1T, table1Tcp, table1Tsym, maxUnambiguousDoppler_def]
    norm_num
  have halias_k : ∀ k : ℤ,
      dopplerSteering table1M f_c T_sym (ν_fold + 2 * νmax * (k : ℝ)) =
        dopplerSteering table1M f_c T_sym ν_fold := fun k ↦ by
    rw [show 2 * νmax * (k : ℝ) = 2 * (k : ℝ) * maxUnambiguousDoppler f_c T_sym by ring]
    exact dopplerSteering_add_int_period table1M hfc.ne' hTsym.ne' ν_fold k
  have hc01 : dopplerSteering table1M f_c T_sym (ν 0) =
      dopplerSteering table1M f_c T_sym (ν 1) := by
    simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [halias_k 1, halias_k 3]
  have hc02 : dopplerSteering table1M f_c T_sym (ν 0) =
      dopplerSteering table1M f_c T_sym (ν 2) := by
    simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [halias_k 1, halias_k (-2)]
  have hne01 : ν 0 ≠ ν 1 := by
    simp [ν, ν_fold, νmax, c, f_c, T_sym, table1SpeedOfLight, table1Fc, table1N, table1DeltaF,
      table1Bandwidth, table1T, table1Tcp, table1Tsym, maxUnambiguousDoppler_def]; norm_num
  have hne02 : ν 0 ≠ ν 2 := by
    simp [ν, ν_fold, νmax, c, f_c, T_sym, table1SpeedOfLight, table1Fc, table1N, table1DeltaF,
      table1Bandwidth, table1T, table1Tcp, table1Tsym, maxUnambiguousDoppler_def]; norm_num
  have hne12 : ν 1 ≠ ν 2 := by
    simp [ν, ν_fold, νmax, c, f_c, T_sym, table1SpeedOfLight, table1Fc, table1N, table1DeltaF,
      table1Bandwidth, table1T, table1Tcp, table1Tsym, maxUnambiguousDoppler_def]; norm_num
  have hN2 : 2 ≤ table1N := by decide
  have hD01 : iciMatrix table1N f_c T (ν 0) ≠ iciMatrix table1N f_c T (ν 1) := fun h ↦
    hne01 (injOn_iciMatrix_Ioc hN2 hfc hT (hband 0) (hband 1) h)
  have hD02 : iciMatrix table1N f_c T (ν 0) ≠ iciMatrix table1N f_c T (ν 2) := fun h ↦
    hne02 (injOn_iciMatrix_Ioc hN2 hfc hT (hband 0) (hband 2) h)
  have hD12 : iciMatrix table1N f_c T (ν 1) ≠ iciMatrix table1N f_c T (ν 2) := fun h ↦
    hne12 (injOn_iciMatrix_Ioc hN2 hfc hT (hband 1) (hband 2) h)
  have hres0 : resolveDopplerAmbiguity f_c T_sym ν_fold (ν 0) = ν 0 :=
    resolveDopplerAmbiguity_exact hfc hTsym hfold_mem rfl
  have hres1 : resolveDopplerAmbiguity f_c T_sym ν_fold (ν 1) = ν 1 :=
    resolveDopplerAmbiguity_exact hfc hTsym hfold_mem rfl
  have hres2 : resolveDopplerAmbiguity f_c T_sym ν_fold (ν 2) = ν 2 :=
    resolveDopplerAmbiguity_exact hfc hTsym hfold_mem rfl
  have hb34 : delaySteering table1N Δf (τ 3) ≠ delaySteering table1N Δf (τ 4) := by
    intro heq
    have h1 := congr_fun heq ⟨1, by decide⟩
    simp only [delaySteering_apply, Nat.cast_one, mul_one] at h1
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨m, hm⟩ := h1
    have hreal : (-2 * Real.pi * Δf * τ 3 : ℝ) = (-2 * Real.pi * Δf * τ 4 : ℝ) + (m : ℝ) *
        (2 * Real.pi) := by
      have him := congr_arg Complex.im hm
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, zero_mul, add_zero, zero_add,
        sub_zero, Complex.neg_im, Complex.neg_re] at him
      linarith
    have hdiff : Δf * (τ 4 - τ 3) = (m : ℝ) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpi
      linarith
    have hval : Δf * (τ 4 - τ 3) = 65 / 6144 := by
      simp only [Δf, τ, R_m, c, table1DeltaF, table1Bandwidth, table1N, table1SpeedOfLight,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
      norm_num
    rw [hval] at hdiff
    have hgt : (0 : ℝ) < (m : ℝ) := by linarith
    have hlt : (m : ℝ) < (1 : ℝ) := by linarith
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hgt
    have hm_lt : m < (1 : ℤ) := by exact_mod_cast hlt
    omega
  have hθ_range : ∀ j : Fin 2, θ_deg j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro j
    have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases j <;> simp [θ_deg, Set.mem_Ioo] <;> constructor <;> linarith
  have hθ_inj : Function.Injective θ_deg := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [θ_deg] at hij ⊢
  refine ⟨hcp, hband, ⟨hc01, hc02, hD01, hD02, hD12⟩, ⟨hres0, hres1, hres2⟩, ⟨rfl, hb34⟩,
    linearIndependent_ulaSteering_halfWavelength (by decide) hwl hθ_range hθ_inj⟩

end Papers.arxiv_2103_15694

end
