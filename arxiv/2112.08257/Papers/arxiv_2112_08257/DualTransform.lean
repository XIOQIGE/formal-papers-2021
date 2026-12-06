module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08257.DeltaTransform

/-!
# Dual Nonlinear Fourier Transforms, Similarity Conjugation, and Reduced Dual Transform

Dual nonlinear Fourier transforms $\mathcal{G}[x, v]$, $\mathcal{G}_d[x, v]$,
$\mathcal{F}^D_d[\xi, u]$, similarity conjugation $\widetilde{\mathcal{F}^D_d}$, and reduced dual
transform $\widehat{\mathcal{F}^D_d}$ in Section 6 of Pavle Saksida, *Discrete nonlinear Fourier
transforms and their inverses*, `arXiv:2112.08257` (`main.tex`),
proved under standard Lean axioms.

## Main declarations

- **Spectral rotations, unit phases & pair transforms**: `spectralRotMatrix`, `unitPhaseMatrix`,
  `adSpectralRot`, `cumulPole`, `cumulMass`, `primalPairTransform`, `dualPairTransform`,
  `rotMatrix_inv_mul_primalPairTransform_mul_inv`, `dualDeltaTransform`,
  `dualDeltaTransform_eq_adSpectralRot_prod`, `memLSU2_dualDeltaTransform`.
- **Similarity conjugation & reduced dual transform**: `dualConjMatrix`, `dualConjMatrixInv`,
  `dualLMatrix`, `dualRHat`, `dualConjMatrix_inv_mul_spectralRotMatrix`,
  `dualConjMatrix_inv_mul_unitPhaseMatrix`, `conjDualDeltaTransform`,
  `reducedDualDeltaTransform`, `conjDualDeltaTransform_eq`,
  `reducedDualDeltaTransform_eq_qsuMatrix_prod`,
  `reducedDualDeltaTransform_eq_reducedDeltaTransform`, `memLSU2_reducedDualDeltaTransform`.

## Source correspondence

- Section 6 (lines 1080--1175): cumulative pole/mass sequences and pair
  transforms (lines 1090--1130), Definition 2 and adjoint product
  (lines 1131--1140), and conjugation by $A$ and reduced dual transform (, lines 1141--1170).
- Minor display typographical notes: in line 1108, the trailing factor $R(v_0)$ omits $, z$
  relative to the adjoint factorization in line 1138 ($R(v_0, z)$, which agrees with $R(v_0)$ at
  $v_0 = 0$); and line 1117 writes $\frac{1}{\pi z}$ for the constant specialization
  $z = \frac{1}{\pi}$ giving $R(v) = R(v, \frac{1}{\pi})$ and $E(x) = E(x, \frac{1}{\pi})$.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

/-! ### 1. Spectral Rotations, Cumulative Sequences, Pair Transforms, and Dual Transform -/

section DualForward

/-- Spectral rotation matrix
$R(v, z) = \begin{pmatrix} \cos(\pi v z) & \sin(\pi v z) \\ -\sin(\pi v z) & \cos(\pi v z)
\end{pmatrix}$. -/
noncomputable def spectralRotMatrix (v z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qsuMatrix (Real.cos (Real.pi * v * z)) (Real.sin (Real.pi * v * z))

/-- Definitional unfolding of `spectralRotMatrix`. -/
theorem spectralRotMatrix_def (v z : ℝ) : spectralRotMatrix v z =
    qsuMatrix (Real.cos (Real.pi * v * z)) (Real.sin (Real.pi * v * z)) := by rfl
@[simp, grind =] theorem spectralRotMatrix_apply_zero_zero (v z : ℝ) :
    spectralRotMatrix v z 0 0 = Real.cos (Real.pi * v * z) := by
  rw [spectralRotMatrix_def, qsuMatrix_zero_zero]
@[simp, grind =] theorem spectralRotMatrix_apply_zero_one (v z : ℝ) :
    spectralRotMatrix v z 0 1 = Real.sin (Real.pi * v * z) := by
  rw [spectralRotMatrix_def, qsuMatrix_zero_one]
@[simp, grind =] theorem spectralRotMatrix_apply_one_zero (v z : ℝ) :
    spectralRotMatrix v z 1 0 = -(Real.sin (Real.pi * v * z) : ℂ) := by
  simp [spectralRotMatrix_def, -Complex.ofReal_sin, RCLike.star_def, Complex.conj_ofReal]
@[simp, grind =] theorem spectralRotMatrix_apply_one_one (v z : ℝ) :
    spectralRotMatrix v z 1 1 = Real.cos (Real.pi * v * z) := by
  simp [spectralRotMatrix_def, -Complex.ofReal_cos, RCLike.star_def, Complex.conj_ofReal]

/-- Bridge identifying `spectralRotMatrix v z` with `rotMatrix ((π * v * z : ℝ) : ℂ)`. -/
theorem spectralRotMatrix_eq_rotMatrix (v z : ℝ) :
    spectralRotMatrix v z = rotMatrix ((Real.pi * v * z : ℝ) : ℂ) :=
  (rotMatrix_ofReal (Real.pi * v * z)).symm

/-- Specialization $R(v, 1 / \pi) = R(v)$ recovering the real spike rotation matrix. -/
theorem spectralRotMatrix_one_div_pi (v : ℝ) :
    spectralRotMatrix v (1 / Real.pi) = rotMatrix (v : ℂ) := by
  rw [spectralRotMatrix_eq_rotMatrix]; congr 2; field_simp [Real.pi_ne_zero]

@[simp] theorem spectralRotMatrix_zero_left (z : ℝ) : spectralRotMatrix 0 z = 1 := by
  simp [spectralRotMatrix_def]
@[simp] theorem spectralRotMatrix_zero_right (v : ℝ) : spectralRotMatrix v 0 = 1 := by
  simp [spectralRotMatrix_def]
@[simp] theorem spectralRotMatrix_mul_spectralRotMatrix (v₁ v₂ z : ℝ) :
    spectralRotMatrix v₁ z * spectralRotMatrix v₂ z = spectralRotMatrix (v₁ + v₂) z := by
  rw [spectralRotMatrix_def, spectralRotMatrix_def, spectralRotMatrix_def, qsuMatrix_mul,
    show Real.pi * (v₁ + v₂) * z = Real.pi * v₁ * z + Real.pi * v₂ * z by ring,
    Real.cos_add, Real.sin_add]
  congr 1
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, RCLike.star_def, Complex.conj_ofReal]
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, RCLike.star_def, Complex.conj_ofReal]; ring

/-- Addition law $R(v_1 + v_2, z) = R(v_1, z) R(v_2, z)$ in the mass variable. -/
theorem spectralRotMatrix_add_left (v₁ v₂ z : ℝ) :
    spectralRotMatrix (v₁ + v₂) z = spectralRotMatrix v₁ z * spectralRotMatrix v₂ z :=
  (spectralRotMatrix_mul_spectralRotMatrix v₁ v₂ z).symm

/-- Subtraction law $R(v_1 - v_2, z) = R(v_1, z) R(-v_2, z)$ in the mass variable. -/
theorem spectralRotMatrix_sub_left (v₁ v₂ z : ℝ) :
    spectralRotMatrix (v₁ - v₂) z = spectralRotMatrix v₁ z * spectralRotMatrix (-v₂) z := by
  rw [sub_eq_add_neg, spectralRotMatrix_add_left]

@[simp] theorem conjTranspose_spectralRotMatrix (v z : ℝ) :
    (spectralRotMatrix v z)ᴴ = spectralRotMatrix (-v) z := by
  rw [spectralRotMatrix_eq_rotMatrix, spectralRotMatrix_eq_rotMatrix, conjTranspose_rotMatrix]
  congr 1; push_cast; ring
@[simp] theorem inv_spectralRotMatrix (v z : ℝ) :
    (spectralRotMatrix v z)⁻¹ = spectralRotMatrix (-v) z :=
  Matrix.inv_eq_left_inv <| by
    rw [spectralRotMatrix_mul_spectralRotMatrix, neg_add_cancel, spectralRotMatrix_zero_left]
@[simp] theorem spectralRotMatrix_mem_specialUnitaryGroup (v z : ℝ) :
    spectralRotMatrix v z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [spectralRotMatrix_eq_rotMatrix]; exact rotMatrix_mem_specialUnitaryGroup _

/-- Unit-frequency diagonal phase matrix $E(\xi) = \mathrm{diag}(e^{i \xi}, e^{-i \xi})$. -/
noncomputable def unitPhaseMatrix (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qsuMatrix (Complex.exp (Complex.I * ξ)) 0

/-- Definitional unfolding of `unitPhaseMatrix`. -/
theorem unitPhaseMatrix_def (ξ : ℝ) :
    unitPhaseMatrix ξ = qsuMatrix (Complex.exp (Complex.I * ξ)) 0 := by rfl
@[simp, grind =] theorem unitPhaseMatrix_apply_zero_zero (ξ : ℝ) :
    unitPhaseMatrix ξ 0 0 = Complex.exp (Complex.I * ξ) := by
  rw [unitPhaseMatrix_def, qsuMatrix_zero_zero]
@[simp, grind =] theorem unitPhaseMatrix_apply_zero_one (ξ : ℝ) :
    unitPhaseMatrix ξ 0 1 = 0 := by rw [unitPhaseMatrix_def, qsuMatrix_zero_one]
@[simp, grind =] theorem unitPhaseMatrix_apply_one_zero (ξ : ℝ) :
    unitPhaseMatrix ξ 1 0 = 0 := by simp [unitPhaseMatrix_def]
@[simp, grind =] theorem unitPhaseMatrix_apply_one_one (ξ : ℝ) :
    unitPhaseMatrix ξ 1 1 = Complex.exp (-Complex.I * ξ) := by
  simp only [unitPhaseMatrix_def, qsuMatrix_one_one, RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp

/-- Specialization $E(\xi) = E(\xi, 1 / \pi)$ relating `unitPhaseMatrix` to `phaseMatrix`. -/
theorem unitPhaseMatrix_eq_phaseMatrix_one_div_pi (ξ : ℝ) :
    unitPhaseMatrix ξ = phaseMatrix ξ (1 / Real.pi) := by
  rw [unitPhaseMatrix_def, phaseMatrix_def]; congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

@[simp] theorem unitPhaseMatrix_zero : unitPhaseMatrix 0 = 1 := by
  rw [unitPhaseMatrix_eq_phaseMatrix_one_div_pi, phaseMatrix_zero_left]
@[simp] theorem unitPhaseMatrix_mul_unitPhaseMatrix (ξ₁ ξ₂ : ℝ) :
    unitPhaseMatrix ξ₁ * unitPhaseMatrix ξ₂ = unitPhaseMatrix (ξ₁ + ξ₂) := by
  simp only [unitPhaseMatrix_eq_phaseMatrix_one_div_pi, phaseMatrix_mul_phaseMatrix]
@[simp] theorem inv_unitPhaseMatrix (ξ : ℝ) :
    (unitPhaseMatrix ξ)⁻¹ = unitPhaseMatrix (-ξ) := by
  simp only [unitPhaseMatrix_eq_phaseMatrix_one_div_pi, inv_phaseMatrix]
@[simp] theorem conjTranspose_unitPhaseMatrix (ξ : ℝ) :
    (unitPhaseMatrix ξ)ᴴ = unitPhaseMatrix (-ξ) := by
  simp only [unitPhaseMatrix_eq_phaseMatrix_one_div_pi, conjTranspose_phaseMatrix]
@[simp] theorem unitPhaseMatrix_mem_specialUnitaryGroup (ξ : ℝ) :
    unitPhaseMatrix ξ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [unitPhaseMatrix_eq_phaseMatrix_one_div_pi]; exact phaseMatrix_mem_specialUnitaryGroup _ _

/-- Adjoint conjugation $\mathrm{Ad}_{R(v, z)} M = R(v, z) M R(-v, z)$ by the spectral rotation
matrix. -/
noncomputable def adSpectralRot (v z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  spectralRotMatrix v z * M * spectralRotMatrix (-v) z

/-- Definitional unfolding of `adSpectralRot`. -/
theorem adSpectralRot_def (v z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adSpectralRot v z M = spectralRotMatrix v z * M * spectralRotMatrix (-v) z := by rfl
@[simp, grind =] theorem adSpectralRot_apply (v z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    adSpectralRot v z M i j = (spectralRotMatrix v z * M * spectralRotMatrix (-v) z) i j := by rfl
@[simp] theorem adSpectralRot_zero_left (z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adSpectralRot 0 z M = M := by simp [adSpectralRot_def]
@[simp] theorem adSpectralRot_one (v z : ℝ) : adSpectralRot v z 1 = 1 := by
  rw [adSpectralRot_def, mul_one, spectralRotMatrix_mul_spectralRotMatrix, add_neg_cancel,
    spectralRotMatrix_zero_left]

/-- Adjoint spectral rotation preserves $\mathrm{SU}(2)$. -/
theorem adSpectralRot_mem_specialUnitaryGroup (v z : ℝ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    adSpectralRot v z M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (spectralRotMatrix_mem_specialUnitaryGroup v z) hM)
    (spectralRotMatrix_mem_specialUnitaryGroup (-v) z)

/-- Cumulative pole sequence $x_k = \sum_{j < k} \xi_j$ on `Fin (N + 2)` associated to a gap
vector `ξ : Fin (N + 1) → ℝ`. -/
def cumulPole {N : ℕ} (ξ : Fin (N + 1) → ℝ) (k : Fin (N + 2)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ (j : ℕ) < (k : ℕ)), ξ j

/-- Definitional unfolding of `cumulPole`. -/
theorem cumulPole_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (k : Fin (N + 2)) : cumulPole ξ k =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ (j : ℕ) < (k : ℕ)), ξ j := by rfl
@[simp, grind =] theorem cumulPole_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    cumulPole ξ 0 = 0 := by simp [cumulPole_def]
@[simp, grind =] theorem cumulPole_last {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    cumulPole ξ (Fin.last (N + 1)) = ∑ j : Fin (N + 1), ξ j := by
  rw [cumulPole_def, Finset.filter_true_of_mem fun j _ ↦ by rw [Fin.val_last]; exact j.isLt]

/-- Terminal boundary condition $x_{N+1} = 1$ when $\sum_{j=0}^N \xi_j = 1$. -/
theorem cumulPole_last_of_sum_eq_one {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : (∑ j : Fin (N + 1), ξ j) = 1) : cumulPole ξ (Fin.last (N + 1)) = 1 := by
  rw [cumulPole_last, hξ]

/-- Consecutive difference $x_{n+1} - x_n = \xi_n$ for every `n : Fin (N + 1)`. -/
@[simp, grind =] theorem cumulPole_succ_sub_castSucc {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (n : Fin (N + 1)) : cumulPole ξ n.succ - cumulPole ξ n.castSucc = ξ n := by
  rw [cumulPole_def, cumulPole_def]
  have hfilt : Finset.univ.filter (fun j : Fin (N + 1) ↦ (j : ℕ) < (n.succ : ℕ)) =
      insert n (Finset.univ.filter (fun j : Fin (N + 1) ↦ (j : ℕ) < (n.castSucc : ℕ))) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- Compatibility `cumulPole (deltaGap x) = deltaExtPole x` on all of `Fin (N + 2)`. -/
@[simp] theorem cumulPole_deltaGap {N : ℕ} (x : Fin N → ℝ) :
    cumulPole (deltaGap x) = deltaExtPole x := by
  ext k; rw [cumulPole_def, ← sum_fin_deltaGap x k]
  exact Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨(j : ℕ), by have := j.isLt; have := k.isLt; omega⟩, by simp [j.isLt], rfl⟩)
    fun _ _ ↦ rfl

/-- Cumulative mass sequence $v_k = u_0 + \sum_{j < k} u_j$ for $0 \le k \le N$ and
$v_{N+1} = 1$ on `Fin (N + 2)`. -/
def cumulMass {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) (k : Fin (N + 2)) : ℝ :=
  if (k : ℕ) = N + 1 then 1
  else u₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (k : ℕ)), u j

/-- Definitional unfolding of `cumulMass`. -/
theorem cumulMass_def {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) (k : Fin (N + 2)) :
    cumulMass u₀ u k = if (k : ℕ) = N + 1 then 1
      else u₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (k : ℕ)), u j := by rfl
@[simp, grind =] theorem cumulMass_zero {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) :
    cumulMass u₀ u 0 = u₀ := by simp [cumulMass_def]
@[simp, grind =] theorem cumulMass_last {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) :
    cumulMass u₀ u (Fin.last (N + 1)) = 1 := by simp [cumulMass_def, Fin.val_last]

/-- Explicit partial-sum formula for `cumulMass u₀ u n.castSucc` (`n : Fin (N + 1)`). -/
@[simp, grind =] theorem cumulMass_castSucc {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) (n : Fin (N + 1)) :
    cumulMass u₀ u n.castSucc =
      u₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (n : ℕ)), u j := by
  rw [cumulMass_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by
    simp only [Fin.val_castSucc]; have := n.isLt; omega))]; rfl

/-- At `n = Fin.last N`, `cumulMass u₀ u (Fin.last N).castSucc = u₀ + ∑ j, u j`. -/
theorem cumulMass_castSucc_last {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) :
    cumulMass u₀ u (Fin.last N).castSucc = u₀ + ∑ j : Fin N, u j := by
  rw [cumulMass_castSucc, Finset.filter_true_of_mem fun j _ ↦ by rw [Fin.val_last]; exact j.isLt]

/-- Interior mass jump $v_{m+1} - v_m = u_m$ for `m : Fin N`. -/
@[grind =] theorem cumulMass_succ_sub_castSucc {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ)
    (m : Fin N) : cumulMass u₀ u m.castSucc.succ - cumulMass u₀ u m.castSucc.castSucc = u m := by
  have hs : (m.castSucc.succ : Fin (N + 2)) = m.succ.castSucc := by ext; simp
  rw [hs, cumulMass_castSucc, cumulMass_castSucc]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (m.succ : ℕ)) =
      insert m (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (m.castSucc : ℕ))) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp)]; ring

/-- Terminal mass jump $v_{N+1} - v_N = 1 - v_N$. -/
theorem cumulMass_last_sub {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) :
    cumulMass u₀ u (Fin.last N).succ - cumulMass u₀ u (Fin.last N).castSucc =
      1 - cumulMass u₀ u (Fin.last N).castSucc := by rw [Fin.succ_last, cumulMass_last]

/-- Constant-mass cumulative sum $v_n = u_0 + n u_c$ for `n : Fin (N + 1)`. -/
theorem cumulMass_const_castSucc {N : ℕ} (u₀ uc : ℝ) (n : Fin (N + 1)) :
    cumulMass u₀ (fun _ : Fin N ↦ uc) n.castSucc = u₀ + (n : ℝ) * uc := by
  rw [cumulMass_castSucc, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ (j : ℕ) < (n : ℕ))).card =
      (n : ℕ) :=
    (Finset.card_bij (s := (Finset.univ : Finset (Fin N)).filter
        (fun j : Fin N ↦ (j : ℕ) < (n : ℕ))) (t := (Finset.univ : Finset (Fin (n : ℕ))))
      (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨(i : ℕ), by have := i.isLt; have := n.isLt; omega⟩,
        by simp [i.isLt], rfl⟩)).trans (Finset.card_fin (n : ℕ))
  rw [hcard]

/-- Canonical constant-mass grid $v_k = k / (N + 1)$ when $u_0 = 0$ and $u_c = 1 / (N + 1)$. -/
theorem cumulMass_zero_const_inv {N : ℕ} (k : Fin (N + 2)) :
    cumulMass 0 (fun _ : Fin N ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) k =
      (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨n, rfl⟩ | rfl
  · rw [cumulMass_const_castSucc]; simp [div_eq_mul_inv]
  · rw [cumulMass_last, Fin.val_last, div_self (by positivity)]

/-- Strict monotonicity of $n \mapsto v_n$ on `Fin (N + 1)` when all Dirac masses $u_m > 0$. -/
theorem strictMono_cumulMass_castSucc {N : ℕ} (u₀ : ℝ) {u : Fin N → ℝ} (hu : ∀ m, 0 < u m) :
    StrictMono (fun n : Fin (N + 1) ↦ cumulMass u₀ u n.castSucc) := by
  rw [Fin.strictMono_iff_lt_succ]; intro m
  have hsub := cumulMass_succ_sub_castSucc u₀ u m
  rw [show (m.castSucc.succ : Fin (N + 2)) = m.succ.castSucc by ext; simp] at hsub; linarith [hu m]

/-- Primal pair transform
$\mathcal{G}[x, v](z) = \bigl(\prod_{n=N+1}^1 R(v_n - v_{n-1}) E(x_n - x_{n-1}, z)\bigr)
R(v_0)$. -/
noncomputable def primalPairTransform {N : ℕ} (xPole vMass : Fin (N + 2) → ℝ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange (N + 1)).reverse.map fun n ↦
    rotMatrix ((vMass n.succ - vMass n.castSucc : ℝ) : ℂ) *
      phaseMatrix (xPole n.succ - xPole n.castSucc) z).prod * rotMatrix (vMass 0 : ℂ)

/-- Definitional unfolding of `primalPairTransform`. -/
theorem primalPairTransform_def {N : ℕ} (xPole vMass : Fin (N + 2) → ℝ) (z : ℝ) :
    primalPairTransform xPole vMass z = ((List.finRange (N + 1)).reverse.map fun n ↦
      rotMatrix ((vMass n.succ - vMass n.castSucc : ℝ) : ℂ) *
        phaseMatrix (xPole n.succ - xPole n.castSucc) z).prod * rotMatrix (vMass 0 : ℂ) := by rfl
@[simp, grind =] theorem primalPairTransform_apply {N : ℕ} (xPole vMass : Fin (N + 2) → ℝ)
    (z : ℝ) (i j : Fin 2) : primalPairTransform xPole vMass z i j =
      (((List.finRange (N + 1)).reverse.map fun n ↦
        rotMatrix ((vMass n.succ - vMass n.castSucc : ℝ) : ℂ) *
          phaseMatrix (xPole n.succ - xPole n.castSucc) z).prod * rotMatrix (vMass 0 : ℂ)) i j := by
  rfl

/-- Dual pair transform
$\mathcal{G}_d[x, v](z) = \bigl(\prod_{n=N+1}^1 R(v_n - v_{n-1}, z) E(x_n - x_{n-1})\bigr)
R(v_0, z)$. -/
noncomputable def dualPairTransform {N : ℕ} (xPole vMass : Fin (N + 2) → ℝ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange (N + 1)).reverse.map fun n ↦
    spectralRotMatrix (vMass n.succ - vMass n.castSucc) z *
      unitPhaseMatrix (xPole n.succ - xPole n.castSucc)).prod * spectralRotMatrix (vMass 0) z

/-- Definitional unfolding of `dualPairTransform`. -/
theorem dualPairTransform_def {N : ℕ} (xPole vMass : Fin (N + 2) → ℝ) (z : ℝ) :
    dualPairTransform xPole vMass z = ((List.finRange (N + 1)).reverse.map fun n ↦
      spectralRotMatrix (vMass n.succ - vMass n.castSucc) z *
        unitPhaseMatrix (xPole n.succ - xPole n.castSucc)).prod *
      spectralRotMatrix (vMass 0) z := by rfl
@[simp, grind =] theorem dualPairTransform_apply {N : ℕ} (xPole vMass : Fin (N + 2) → ℝ)
    (z : ℝ) (i j : Fin 2) : dualPairTransform xPole vMass z i j =
      (((List.finRange (N + 1)).reverse.map fun n ↦
        spectralRotMatrix (vMass n.succ - vMass n.castSucc) z *
          unitPhaseMatrix (xPole n.succ - xPole n.castSucc)).prod *
        spectralRotMatrix (vMass 0) z) i j := by rfl

private lemma finRange_succ_reverse_local (m : ℕ) :
    (List.finRange (m + 1)).reverse =
      Fin.last m :: ((List.finRange m).reverse.map Fin.castSucc) := by
  suffices List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] by
    rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_reverse]
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using h₁)) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]; simp
  · rw [List.getElem_append_right (by simp)]; simp [Fin.last]

private lemma reassociate_gap_prod {M : Type*} [Monoid M] :
    ∀ (N : ℕ) (E : Fin (N + 1) → M) (R : Fin N → M),
      E (Fin.last N) * (((List.finRange N).reverse.map fun m : Fin N ↦ R m * E m.castSucc).prod) =
        (((List.finRange N).reverse.map fun m : Fin N ↦ E m.succ * R m).prod) * E 0
  | 0, E, _ => by simp
  | N + 1, E, R => by
    rw [finRange_succ_reverse_local, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_map, List.map_map]
    let E' : Fin (N + 1) → M := fun j ↦ E j.castSucc
    let R' : Fin N → M := fun m ↦ R m.castSucc
    calc E (Fin.last (N + 1)) * ((R (Fin.last N) * E (Fin.last N).castSucc) *
            ((List.finRange N).reverse.map fun m : Fin N ↦ R' m * E' m.castSucc).prod)
      _ = (E (Fin.last N).succ * R (Fin.last N)) * (E' (Fin.last N) *
            ((List.finRange N).reverse.map fun m : Fin N ↦ R' m * E' m.castSucc).prod) := by
          rw [Fin.succ_last N]; simp only [mul_assoc, E']
      _ = (E (Fin.last N).succ * R (Fin.last N)) *
            (((List.finRange N).reverse.map fun m : Fin N ↦ E' m.succ * R' m).prod * E' 0) := by
          rw [reassociate_gap_prod N E' R']
      _ = ((E (Fin.last N).succ * R (Fin.last N)) *
            ((List.finRange N).reverse.map fun m : Fin N ↦ E m.castSucc.succ * R m.castSucc).prod) *
            E 0 := by dsimp [E', R']; rw [← mul_assoc]

/-- Stripping the boundary rotations $R(1 - v_N)$ and $R(v_0)$ from `primalPairTransform`
recovers `deltaTransform x (fun n ↦ (u n : ℂ)) z`. -/
theorem rotMatrix_inv_mul_primalPairTransform_mul_inv {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1)
    (u₀ : ℝ) (u : Fin N → ℝ) (z : ℝ) :
    (rotMatrix ((1 - cumulMass u₀ u (Fin.last N).castSucc : ℝ) : ℂ))⁻¹ *
      primalPairTransform (deltaExtPole x) (cumulMass u₀ u) z * (rotMatrix (u₀ : ℂ))⁻¹ =
      deltaTransform x (fun n ↦ (u n : ℂ)) z := by
  rw [primalPairTransform_def, deltaTransform_eq_gap_prod hx_mono hx_mem _ z, cumulMass_zero]
  simp only [mul_assoc, mul_rotMatrix_inv, mul_one]
  rw [finRange_succ_reverse_local, List.map_cons, List.prod_cons, List.map_map, cumulMass_last_sub,
    ← deltaGap_def]
  simp only [← mul_assoc, rotMatrix_inv_mul, one_mul]
  have htail : (List.map ((fun n : Fin (N + 1) ↦
          rotMatrix ((cumulMass u₀ u n.succ - cumulMass u₀ u n.castSucc : ℝ) : ℂ) *
            phaseMatrix (deltaExtPole x n.succ - deltaExtPole x n.castSucc) z) ∘ Fin.castSucc)
        (List.finRange N).reverse) =
      ((List.finRange N).reverse.map fun m : Fin N ↦
        rotMatrix (u m : ℂ) * phaseMatrix (deltaGap x m.castSucc) z) :=
    List.map_congr_left fun m _ ↦ by
      simp only [Function.comp_apply, cumulMass_succ_sub_castSucc, deltaGap_def]
  rw [htail, reassociate_gap_prod N (fun k ↦ phaseMatrix (deltaGap x k) z)
    (fun m ↦ rotMatrix (u m : ℂ))]

private lemma spectralRot_diff_prod_eq_adSpectralRot :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ) (E : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ),
      (((List.finRange m).reverse.map fun n ↦
        spectralRotMatrix (v n.succ - v n.castSucc) z * E n).prod) * spectralRotMatrix (v 0) z =
      spectralRotMatrix (v (Fin.last m)) z *
        (((List.finRange m).reverse.map fun n ↦ adSpectralRot (-v n.castSucc) z (E n)).prod)
  | 0, v, _, z => by simp [Fin.last]
  | m + 1, v, E, z => by
    rw [finRange_succ_reverse_local, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_map, List.map_map]
    let v' : Fin (m + 1) → ℝ := fun j ↦ v j.castSucc
    let E' : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦ E n.castSucc
    have htail : (List.map ((fun n : Fin (m + 1) ↦
          spectralRotMatrix (v n.succ - v n.castSucc) z * E n) ∘ Fin.castSucc)
        (List.finRange m).reverse) = ((List.finRange m).reverse.map fun n : Fin m ↦
          spectralRotMatrix (v' n.succ - v' n.castSucc) z * E' n) :=
      List.map_congr_left fun _ _ ↦ rfl
    rw [htail, mul_assoc _ _ (spectralRotMatrix (v 0) z),
      show v 0 = v' 0 from rfl, spectralRot_diff_prod_eq_adSpectralRot m v' E' z]
    have hhead : spectralRotMatrix (v (Fin.last m).succ - v (Fin.last m).castSucc) z =
        spectralRotMatrix (v (Fin.last (m + 1))) z *
          spectralRotMatrix (-v (Fin.last m).castSucc) z := by
      rw [Fin.succ_last, spectralRotMatrix_sub_left]
    rw [show v' (Fin.last m) = v (Fin.last m).castSucc from rfl, hhead, adSpectralRot_def, neg_neg]
    simp only [mul_assoc, v', E']; rfl

/-- The dual nonlinear Fourier transform $\mathcal{F}^D_d[\xi, u](z) = \mathcal{G}_d[x, v](z)$
associated to gap sequence `ξ : Fin (N + 1) → ℝ`, initial mass `u₀ : ℝ`, and Dirac masses
`u : Fin N → ℝ`. -/
noncomputable def dualDeltaTransform {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ)
    (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dualPairTransform (cumulPole ξ) (cumulMass u₀ u) z

/-- Definitional unfolding of `dualDeltaTransform`. -/
theorem dualDeltaTransform_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ) (z : ℝ) :
    dualDeltaTransform ξ u₀ u z = dualPairTransform (cumulPole ξ) (cumulMass u₀ u) z := by rfl
@[simp, grind =] theorem dualDeltaTransform_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ)
    (u : Fin N → ℝ) (z : ℝ) (i j : Fin 2) : dualDeltaTransform ξ u₀ u z i j =
      dualPairTransform (cumulPole ξ) (cumulMass u₀ u) z i j := by rfl

/-- Explicit adjoint spectral-rotation product representation
$\mathcal{F}^D_d[\xi, u](z) = R(1, z) \prod_{n=N}^0 \mathrm{Ad}_{R(-v_n, z)} E(\xi_n)$. -/
theorem dualDeltaTransform_eq_adSpectralRot_prod {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ)
    (u : Fin N → ℝ) (z : ℝ) :
    dualDeltaTransform ξ u₀ u z = spectralRotMatrix 1 z *
      ((List.finRange (N + 1)).reverse.map fun n ↦
        adSpectralRot (-cumulMass u₀ u n.castSucc) z (unitPhaseMatrix (ξ n))).prod := by
  rw [dualDeltaTransform_def, dualPairTransform_def]
  have hmap : ((List.finRange (N + 1)).reverse.map fun n ↦
        spectralRotMatrix (cumulMass u₀ u n.succ - cumulMass u₀ u n.castSucc) z *
          unitPhaseMatrix (cumulPole ξ n.succ - cumulPole ξ n.castSucc)) =
      ((List.finRange (N + 1)).reverse.map fun n ↦
        spectralRotMatrix (cumulMass u₀ u n.succ - cumulMass u₀ u n.castSucc) z *
          unitPhaseMatrix (ξ n)) :=
    List.map_congr_left fun n _ ↦ by rw [cumulPole_succ_sub_castSucc]
  rw [hmap, spectralRot_diff_prod_eq_adSpectralRot (N + 1) (cumulMass u₀ u)
    (fun n ↦ unitPhaseMatrix (ξ n)) z, cumulMass_last]

/-- Pointwise $\mathrm{SU}(2)$ membership of `dualDeltaTransform ξ u₀ u z`. -/
@[simp] theorem dualDeltaTransform_mem_specialUnitaryGroup {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (u₀ : ℝ) (u : Fin N → ℝ) (z : ℝ) :
    dualDeltaTransform ξ u₀ u z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [dualDeltaTransform_eq_adSpectralRot_prod]
  refine Submonoid.mul_mem _ (spectralRotMatrix_mem_specialUnitaryGroup 1 z)
    (Submonoid.list_prod_mem _ fun _ h ↦ ?_)
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
  exact adSpectralRot_mem_specialUnitaryGroup _ z (unitPhaseMatrix_mem_specialUnitaryGroup (ξ n))

private lemma continuous_qsuMatrix_uncurry_local :
    Continuous (fun p : ℂ × ℂ ↦ qsuMatrix p.1 p.2) := by
  simp_rw [qsuMatrix_def]; refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [Matrix.of_apply] <;> fun_prop

private lemma continuous_spectralRotMatrix_right (v : ℝ) : Continuous (spectralRotMatrix v) := by
  rw [show spectralRotMatrix v = fun z : ℝ ↦
      qsuMatrix (Real.cos (Real.pi * v * z)) (Real.sin (Real.pi * v * z)) from
    funext (spectralRotMatrix_def v)]
  exact continuous_qsuMatrix_uncurry_local.comp
    (f := fun z : ℝ ↦ ((Real.cos (Real.pi * v * z) : ℂ), (Real.sin (Real.pi * v * z) : ℂ)))
    (by fun_prop)

/-- Continuity of `dualDeltaTransform ξ u₀ u` in the spectral variable `z : ℝ`. -/
theorem continuous_dualDeltaTransform {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ) :
    Continuous (dualDeltaTransform ξ u₀ u) := by
  rw [funext (dualDeltaTransform_eq_adSpectralRot_prod ξ u₀ u)]
  refine (continuous_spectralRotMatrix_right 1).mul ?_
  suffices ∀ L : List (Fin (N + 1)),
      Continuous (fun z : ℝ ↦
        (L.map fun n ↦ adSpectralRot (-cumulMass u₀ u n.castSucc) z (unitPhaseMatrix (ξ n))).prod)
    from this (List.finRange (N + 1)).reverse
  intro L; induction L with
  | nil => exact continuous_const
  | cons n L ih =>
    have hcons : (fun z : ℝ ↦ ((n :: L).map fun m ↦
          adSpectralRot (-cumulMass u₀ u m.castSucc) z (unitPhaseMatrix (ξ m))).prod) =
      fun z : ℝ ↦ (spectralRotMatrix (-cumulMass u₀ u n.castSucc) z * unitPhaseMatrix (ξ n) *
          spectralRotMatrix (cumulMass u₀ u n.castSucc) z) *
        (L.map fun m ↦
          adSpectralRot (-cumulMass u₀ u m.castSucc) z (unitPhaseMatrix (ξ m))).prod := by
      ext z; simp [adSpectralRot_def]
    rw [hcons]
    exact (((continuous_spectralRotMatrix_right _).mul continuous_const).mul
      (continuous_spectralRotMatrix_right _)).mul ih

/-- Loop-group membership `MemLSU2 (dualDeltaTransform ξ u₀ u)`. -/
theorem memLSU2_dualDeltaTransform {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ) :
    MemLSU2 (dualDeltaTransform ξ u₀ u) := by
  have hcont := continuous_dualDeltaTransform ξ u₀ u
  have hsu := dualDeltaTransform_mem_specialUnitaryGroup ξ u₀ u
  rw [memLSU2_iff]; refine ⟨hsu, ?_, ?_⟩
  · refine MemLp.of_bound
      (((continuous_apply 0).comp ((continuous_apply 0).comp hcont)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    nlinarith [norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup (hsu z),
      norm_nonneg (dualDeltaTransform ξ u₀ u z 0 0), sq_nonneg ‖dualDeltaTransform ξ u₀ u z 0 1‖]
  · refine MemLp.of_bound
      (((continuous_apply 1).comp ((continuous_apply 0).comp hcont)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    nlinarith [norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup (hsu z),
      norm_nonneg (dualDeltaTransform ξ u₀ u z 0 1), sq_nonneg ‖dualDeltaTransform ξ u₀ u z 0 0‖]

end DualForward

/-! ### 2. Similarity Conjugation by `A` and Reduced Dual Transform -/

section SimilarityAndReduced

private lemma matrix_fin2_ext {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Similarity matrix $A = \begin{pmatrix} i & -i \\ 1 & 1 \end{pmatrix}$ diagonalizing
`spectralRotMatrix`. -/
def dualConjMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Complex.I | 0, 1 => -Complex.I | 1, 0 => 1 | 1, 1 => 1

/-- Definitional unfolding of `dualConjMatrix`. -/
theorem dualConjMatrix_def : dualConjMatrix = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Complex.I | 0, 1 => -Complex.I | 1, 0 => (1 : ℂ) | 1, 1 => 1 := by rfl
@[simp, grind =] theorem dualConjMatrix_apply_zero_zero : dualConjMatrix 0 0 = Complex.I := by rfl
@[simp, grind =] theorem dualConjMatrix_apply_zero_one : dualConjMatrix 0 1 = -Complex.I := by rfl
@[simp, grind =] theorem dualConjMatrix_apply_one_zero : dualConjMatrix 1 0 = 1 := by rfl
@[simp, grind =] theorem dualConjMatrix_apply_one_one : dualConjMatrix 1 1 = 1 := by rfl

/-- Explicit inverse $A^{-1} = \frac{1}{2} \begin{pmatrix} -i & 1 \\ i & 1 \end{pmatrix}$ of
`dualConjMatrix`. -/
noncomputable def dualConjMatrixInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(2 : ℂ)⁻¹ * Complex.I | 0, 1 => (2 : ℂ)⁻¹
    | 1, 0 => (2 : ℂ)⁻¹ * Complex.I | 1, 1 => (2 : ℂ)⁻¹

/-- Definitional unfolding of `dualConjMatrixInv`. -/
theorem dualConjMatrixInv_def : dualConjMatrixInv = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(2 : ℂ)⁻¹ * Complex.I | 0, 1 => (2 : ℂ)⁻¹
    | 1, 0 => (2 : ℂ)⁻¹ * Complex.I | 1, 1 => (2 : ℂ)⁻¹ := by rfl
@[simp, grind =] theorem dualConjMatrixInv_apply_zero_zero :
    dualConjMatrixInv 0 0 = -(2 : ℂ)⁻¹ * Complex.I := by rfl
@[simp, grind =] theorem dualConjMatrixInv_apply_zero_one :
    dualConjMatrixInv 0 1 = (2 : ℂ)⁻¹ := by rfl
@[simp, grind =] theorem dualConjMatrixInv_apply_one_zero :
    dualConjMatrixInv 1 0 = (2 : ℂ)⁻¹ * Complex.I := by rfl
@[simp, grind =] theorem dualConjMatrixInv_apply_one_one :
    dualConjMatrixInv 1 1 = (2 : ℂ)⁻¹ := by rfl

/-- Determinant $\det A = 2 i$. -/
@[simp] theorem det_dualConjMatrix : dualConjMatrix.det = 2 * Complex.I := by
  rw [Matrix.det_fin_two]; simp; ring
@[simp] theorem dualConjMatrixInv_mul_dualConjMatrix :
    dualConjMatrixInv * dualConjMatrix = 1 := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq
@[simp] theorem dualConjMatrix_mul_dualConjMatrixInv :
    dualConjMatrix * dualConjMatrixInv = 1 := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- `dualConjMatrix` is invertible in $M_2(\mathbb{C})$. -/
theorem isUnit_dualConjMatrix : IsUnit dualConjMatrix :=
  ⟨⟨dualConjMatrix, dualConjMatrixInv, dualConjMatrix_mul_dualConjMatrixInv,
    dualConjMatrixInv_mul_dualConjMatrix⟩, rfl⟩

/-- Inverse identity `dualConjMatrix⁻¹ = dualConjMatrixInv`. -/
@[simp] theorem inv_dualConjMatrix : dualConjMatrix⁻¹ = dualConjMatrixInv :=
  Matrix.inv_eq_left_inv dualConjMatrixInv_mul_dualConjMatrix

/-- Skew-Hermitian off-diagonal generator
$L = \begin{pmatrix} 0 & -i \\ -i & 0 \end{pmatrix} = \mathrm{offDiagMatrix}(-i)$. -/
def dualLMatrix : Matrix (Fin 2) (Fin 2) ℂ := offDiagMatrix (-Complex.I)

/-- Definitional unfolding of `dualLMatrix`. -/
theorem dualLMatrix_def : dualLMatrix = offDiagMatrix (-Complex.I) := by rfl
@[simp, grind =] theorem dualLMatrix_apply_zero_zero : dualLMatrix 0 0 = 0 := by
  simp [dualLMatrix_def]
@[simp, grind =] theorem dualLMatrix_apply_zero_one : dualLMatrix 0 1 = -Complex.I := by
  simp [dualLMatrix_def]
@[simp, grind =] theorem dualLMatrix_apply_one_zero : dualLMatrix 1 0 = -Complex.I := by
  simp [dualLMatrix_def]
@[simp, grind =] theorem dualLMatrix_apply_one_one : dualLMatrix 1 1 = 0 := by
  simp [dualLMatrix_def]

/-- Square identity $L^2 = -I$. -/
@[simp] theorem dualLMatrix_sq : dualLMatrix ^ 2 = -1 := by
  rw [dualLMatrix_def, offDiagMatrix_sq]; simp

/-- Even power identity $L^{2k} = (-1)^k I$. -/
theorem dualLMatrix_pow_even (k : ℕ) :
    dualLMatrix ^ (2 * k) = (-1 : ℂ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pow_mul, dualLMatrix_sq]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, smul_mul_assoc, one_mul, smul_neg, mul_neg, mul_one,
      neg_smul]

/-- Odd power identity $L^{2k - 1} = (-1)^{k - 1} L$ for `1 ≤ k`. -/
theorem dualLMatrix_pow_odd {k : ℕ} (hk : 1 ≤ k) :
    dualLMatrix ^ (2 * k - 1) = (-1 : ℂ) ^ (k - 1) • dualLMatrix := by
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, dualLMatrix_pow_even, smul_mul_assoc,
    one_mul]

/-- Sign-flipping commutation $E(v, \zeta) L = L E(-v, \zeta)$. -/
theorem phaseMatrix_mul_dualLMatrix (v ζ : ℝ) :
    phaseMatrix v ζ * dualLMatrix = dualLMatrix * phaseMatrix (-v) ζ := by
  rw [dualLMatrix_def, phaseMatrix_mul_offDiagMatrix_eq_mul_neg]

/-- Conjugated gap rotation matrix
$\widehat{R}(\xi) = \begin{pmatrix} \cos \xi & -i \sin \xi \\ -i \sin \xi & \cos \xi
\end{pmatrix}$. -/
noncomputable def dualRHat (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qsuMatrix (Real.cos ξ) (-Complex.I * Real.sin ξ)

/-- Definitional unfolding of `dualRHat`. -/
theorem dualRHat_def (ξ : ℝ) :
    dualRHat ξ = qsuMatrix (Real.cos ξ) (-Complex.I * Real.sin ξ) := by rfl
@[simp, grind =] theorem dualRHat_apply_zero_zero (ξ : ℝ) :
    dualRHat ξ 0 0 = Real.cos ξ := by simp [dualRHat_def]
@[simp, grind =] theorem dualRHat_apply_zero_one (ξ : ℝ) :
    dualRHat ξ 0 1 = -Complex.I * Real.sin ξ := by simp [dualRHat_def]
@[simp, grind =] theorem dualRHat_apply_one_zero (ξ : ℝ) :
    dualRHat ξ 1 0 = -Complex.I * Real.sin ξ := by
  simp [dualRHat_def, -Complex.ofReal_sin, RCLike.star_def, Complex.conj_ofReal]
@[simp, grind =] theorem dualRHat_apply_one_one (ξ : ℝ) :
    dualRHat ξ 1 1 = Real.cos ξ := by
  simp [dualRHat_def, -Complex.ofReal_cos, RCLike.star_def, Complex.conj_ofReal]
@[simp] theorem dualRHat_zero : dualRHat 0 = 1 := by simp [dualRHat_def]

/-- Decomposition $\widehat{R}(\xi) = \cos \xi \cdot I + \sin \xi \cdot L$. -/
theorem dualRHat_eq_cos_add_sin_dualLMatrix (ξ : ℝ) :
    dualRHat ξ = (Real.cos ξ : ℂ) • 1 + (Real.sin ξ : ℂ) • dualLMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

private lemma mul_sinc_self_local (r : ℝ) : r * Real.sinc r = Real.sin r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [Real.sinc_of_ne_zero hr, mul_div_cancel₀ _ hr]

/-- Exact bridge $\widehat{R}(\xi) = R(-i \xi)$ valid for all real $\xi \in \mathbb{R}$. -/
theorem dualRHat_eq_rotMatrix (ξ : ℝ) :
    dualRHat ξ = rotMatrix (-Complex.I * (ξ : ℂ)) := by
  have hnorm : ‖-Complex.I * (ξ : ℂ)‖ = |ξ| := by simp [Complex.norm_real]
  have hsinc : Real.sinc |ξ| = Real.sinc ξ := by
    rcases abs_cases ξ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rw [dualRHat_def, rotMatrix_def, hnorm, Real.cos_abs, hsinc]
  congr 1; rw [← mul_sinc_self_local ξ]; push_cast; ring

@[simp] theorem dualRHat_mem_specialUnitaryGroup (ξ : ℝ) :
    dualRHat ξ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [dualRHat_eq_rotMatrix]; exact rotMatrix_mem_specialUnitaryGroup _
@[simp] theorem inv_dualRHat (ξ : ℝ) : (dualRHat ξ)⁻¹ = dualRHat (-ξ) := by
  rw [dualRHat_eq_rotMatrix, dualRHat_eq_rotMatrix, inv_rotMatrix]; congr 1; push_cast; ring

/-- Conjugating $R(v, -\zeta)$ by $A$ yields the diagonal phase matrix $E(v, \zeta)$. -/
theorem dualConjMatrix_inv_mul_spectralRotMatrix (v ζ : ℝ) :
    dualConjMatrix⁻¹ * spectralRotMatrix v (-ζ) * dualConjMatrix = phaseMatrix v ζ := by
  rw [inv_dualConjMatrix]
  have hexp₁ : Complex.exp (Real.pi * Complex.I * v * ζ) =
      Real.cos (Real.pi * v * ζ) + Complex.I * Real.sin (Real.pi * v * ζ) := by
    rw [show Real.pi * Complex.I * (v : ℂ) * ζ = ((Real.pi * v * ζ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]; ring
  have hexp₂ : Complex.exp (-(Real.pi * Complex.I * v * ζ)) =
      Real.cos (Real.pi * v * ζ) - Complex.I * Real.sin (Real.pi * v * ζ) := by
    rw [show -(Real.pi * Complex.I * (v : ℂ) * ζ) = ((-(Real.pi * v * ζ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have harg : Real.pi * v * -ζ = -(Real.pi * v * ζ) := by ring
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two, harg, hexp₁, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination -(2 : ℂ)⁻¹ * (Real.cos (Real.pi * v * ζ) : ℂ) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, harg, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (2 : ℂ)⁻¹ * (Real.cos (Real.pi * v * ζ) : ℂ) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, harg, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (2 : ℂ)⁻¹ * (Real.cos (Real.pi * v * ζ) : ℂ) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, harg, hexp₂, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination -(2 : ℂ)⁻¹ * (Real.cos (Real.pi * v * ζ) : ℂ) * Complex.I_sq

/-- Conjugating $E(\xi)$ by $A$ yields $\widehat{R}(\xi)$. -/
theorem dualConjMatrix_inv_mul_unitPhaseMatrix (ξ : ℝ) :
    dualConjMatrix⁻¹ * unitPhaseMatrix ξ * dualConjMatrix = dualRHat ξ := by
  rw [inv_dualConjMatrix]
  have hp : Complex.exp (Complex.I * (ξ : ℂ)) = Real.cos ξ + Complex.I * Real.sin ξ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]; ring
  have hm : Complex.exp (-(Complex.I * (ξ : ℂ))) = Real.cos ξ - Complex.I * Real.sin ξ := by
    rw [show -(Complex.I * (ξ : ℂ)) = ((-ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hm, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination -(2 : ℂ)⁻¹ * ((Real.cos ξ : ℂ) + Complex.I * (Real.sin ξ : ℂ)) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hm, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (2 : ℂ)⁻¹ * ((Real.cos ξ : ℂ) + Complex.I * (Real.sin ξ : ℂ)) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hm, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (2 : ℂ)⁻¹ * ((Real.cos ξ : ℂ) + Complex.I * (Real.sin ξ : ℂ)) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hm, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination -(2 : ℂ)⁻¹ * ((Real.cos ξ : ℂ) + Complex.I * (Real.sin ξ : ℂ)) * Complex.I_sq

private lemma conj_dualConjMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    dualConjMatrix⁻¹ * (M * N) * dualConjMatrix =
      (dualConjMatrix⁻¹ * M * dualConjMatrix) * (dualConjMatrix⁻¹ * N * dualConjMatrix) := by
  rw [inv_dualConjMatrix]; simp only [mul_assoc]; congr 2
  rw [← mul_assoc dualConjMatrix, dualConjMatrix_mul_dualConjMatrixInv, one_mul]

private lemma conj_dualConjMatrix_list_prod (L : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    dualConjMatrix⁻¹ * L.prod * dualConjMatrix =
      (L.map fun M ↦ dualConjMatrix⁻¹ * M * dualConjMatrix).prod := by
  induction L with
  | nil =>
    rw [List.prod_nil, mul_one, inv_dualConjMatrix, dualConjMatrixInv_mul_dualConjMatrix]; rfl
  | cons M L ih => rw [List.prod_cons, conj_dualConjMatrix_mul, ih, List.map_cons, List.prod_cons]

/-- Conjugating $\mathrm{Ad}_{R(-v, -\zeta)} E(\xi)$ by $A$ yields
$\mathrm{Ad}_{E(-v, \zeta)} \widehat{R}(\xi)$. -/
theorem dualConjMatrix_inv_mul_adSpectralRot (v ζ ξ : ℝ) :
    dualConjMatrix⁻¹ * adSpectralRot (-v) (-ζ) (unitPhaseMatrix ξ) * dualConjMatrix =
      adPhase (-v) ζ (dualRHat ξ) := by
  rw [adSpectralRot_def, adPhase_def, neg_neg, conj_dualConjMatrix_mul, conj_dualConjMatrix_mul,
    dualConjMatrix_inv_mul_spectralRotMatrix, dualConjMatrix_inv_mul_unitPhaseMatrix,
    dualConjMatrix_inv_mul_spectralRotMatrix]

/-- Similarity-conjugated dual transform
$\widetilde{\mathcal{F}^D_d}[\xi, u](\zeta) = A^{-1} \mathcal{F}^D_d[\xi, u](-\zeta) A$. -/
noncomputable def conjDualDeltaTransform {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ)
    (ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dualConjMatrix⁻¹ * dualDeltaTransform ξ u₀ u (-ζ) * dualConjMatrix

/-- Definitional unfolding of `conjDualDeltaTransform`. -/
theorem conjDualDeltaTransform_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ)
    (ζ : ℝ) : conjDualDeltaTransform ξ u₀ u ζ =
      dualConjMatrix⁻¹ * dualDeltaTransform ξ u₀ u (-ζ) * dualConjMatrix := by rfl
@[simp, grind =] theorem conjDualDeltaTransform_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ)
    (u : Fin N → ℝ) (ζ : ℝ) (i j : Fin 2) : conjDualDeltaTransform ξ u₀ u ζ i j =
      (dualConjMatrix⁻¹ * dualDeltaTransform ξ u₀ u (-ζ) * dualConjMatrix) i j := by rfl

/-- Reduced dual nonlinear Fourier transform
$\widehat{\mathcal{F}^D_d}[\xi, v](\zeta) = \prod_{n=N}^0 \mathrm{Ad}_{E(-v_n, \zeta)}
\widehat{R}(\xi_n)$. -/
noncomputable def reducedDualDeltaTransform {N : ℕ} (ξ v : Fin (N + 1) → ℝ) (ζ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange (N + 1)).reverse.map fun n ↦ adPhase (-v n) ζ (dualRHat (ξ n))).prod

/-- Definitional unfolding of `reducedDualDeltaTransform`. -/
theorem reducedDualDeltaTransform_def {N : ℕ} (ξ v : Fin (N + 1) → ℝ) (ζ : ℝ) :
    reducedDualDeltaTransform ξ v ζ =
      ((List.finRange (N + 1)).reverse.map fun n ↦ adPhase (-v n) ζ (dualRHat (ξ n))).prod := by rfl
@[simp, grind =] theorem reducedDualDeltaTransform_apply {N : ℕ} (ξ v : Fin (N + 1) → ℝ) (ζ : ℝ)
    (i j : Fin 2) : reducedDualDeltaTransform ξ v ζ i j =
      (((List.finRange (N + 1)).reverse.map fun n ↦
        adPhase (-v n) ζ (dualRHat (ξ n))).prod) i j := by rfl

/-- Factorization $\widetilde{\mathcal{F}^D_d}[\xi, u](\zeta) = E(1, \zeta)
\widehat{\mathcal{F}^D_d}[\xi, v](\zeta)$ under similarity conjugation by $A$. -/
theorem conjDualDeltaTransform_eq {N : ℕ} (ξ : Fin (N + 1) → ℝ) (u₀ : ℝ) (u : Fin N → ℝ)
    (ζ : ℝ) : conjDualDeltaTransform ξ u₀ u ζ =
      phaseMatrix 1 ζ * reducedDualDeltaTransform ξ (fun n ↦ cumulMass u₀ u n.castSucc) ζ := by
  rw [conjDualDeltaTransform_def, dualDeltaTransform_eq_adSpectralRot_prod,
    conj_dualConjMatrix_mul, dualConjMatrix_inv_mul_spectralRotMatrix,
    conj_dualConjMatrix_list_prod, List.map_map, reducedDualDeltaTransform_def]
  congr 2
  exact List.map_congr_left fun n _ ↦
    dualConjMatrix_inv_mul_adSpectralRot (cumulMass u₀ u n.castSucc) ζ (ξ n)

/-- Explicit `qsuMatrix` product representation of `reducedDualDeltaTransform ξ v ζ`. -/
theorem reducedDualDeltaTransform_eq_qsuMatrix_prod {N : ℕ} (ξ v : Fin (N + 1) → ℝ) (ζ : ℝ) :
    reducedDualDeltaTransform ξ v ζ =
      ((List.finRange (N + 1)).reverse.map fun n ↦
        qsuMatrix (Real.cos (ξ n))
          (-Complex.exp (-2 * Real.pi * Complex.I * v n * ζ) *
            Complex.I * Real.sin (ξ n))).prod := by
  rw [reducedDualDeltaTransform_def]; congr 1
  refine List.map_congr_left fun n _ ↦ ?_
  rw [dualRHat_def, adPhase_qsuMatrix]; congr 1
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((-v n : ℝ) : ℂ) * ζ) =
      Complex.exp (-2 * Real.pi * Complex.I * v n * ζ) by congr 1; push_cast; ring]
  ring

/-- Structural duality identity $\widehat{\mathcal{F}^D_d}[\xi, v](\zeta) =
\mathcal{F}^D_r[v, -i \xi](\zeta)$ relating the reduced dual transform to `reducedDeltaTransform`
with purely imaginary weights $-i \xi_n$. -/
theorem reducedDualDeltaTransform_eq_reducedDeltaTransform {N : ℕ} (ξ v : Fin (N + 1) → ℝ)
    (ζ : ℝ) : reducedDualDeltaTransform ξ v ζ =
      reducedDeltaTransform v (fun n ↦ -Complex.I * (ξ n : ℂ)) ζ := by
  rw [reducedDualDeltaTransform_def, reducedDeltaTransform_def]; congr 1
  exact List.map_congr_left fun n _ ↦ by rw [dualRHat_eq_rotMatrix]

@[simp] theorem reducedDualDeltaTransform_mem_specialUnitaryGroup {N : ℕ} (ξ v : Fin (N + 1) → ℝ)
    (ζ : ℝ) : reducedDualDeltaTransform ξ v ζ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [reducedDualDeltaTransform_eq_reducedDeltaTransform]
  exact reducedDeltaTransform_mem_specialUnitaryGroup _ _ ζ

/-- Continuity of `reducedDualDeltaTransform ξ v` in the spectral variable `ζ : ℝ`. -/
theorem continuous_reducedDualDeltaTransform {N : ℕ} (ξ v : Fin (N + 1) → ℝ) :
    Continuous (reducedDualDeltaTransform ξ v) := by
  rw [funext (reducedDualDeltaTransform_eq_reducedDeltaTransform ξ v)]
  exact continuous_reducedDeltaTransform _ _

/-- Loop-group membership `MemLSU2 (reducedDualDeltaTransform ξ v)`. -/
theorem memLSU2_reducedDualDeltaTransform {N : ℕ} (ξ v : Fin (N + 1) → ℝ) :
    MemLSU2 (reducedDualDeltaTransform ξ v) := by
  rw [funext (reducedDualDeltaTransform_eq_reducedDeltaTransform ξ v)]
  exact memLSU2_reducedDeltaTransform _ _

end SimilarityAndReduced

end Papers.arxiv_2112_08257

end
