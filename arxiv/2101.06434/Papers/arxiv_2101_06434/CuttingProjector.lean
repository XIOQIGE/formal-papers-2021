module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.BlockCirculant

/-!
# Downsampling Matrices, Cutting Projectors, and Coarse Galerkin Symbol (`\label{f2t}`)

Formalization of Section 3.2 (`\label{sect:project_circ}`, `\label{eqn:def_Pnkd}`) and the
coarse-grid Galerkin symbol formula (`\label{f2t}`, Section 4.2 lines 1121–1128) of Bolten,
Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `downsamplingOdd`, `downsamplingEven`, `transpose_downsamplingOdd_mul_unitaryDFT1D_apply`,
  `conjTranspose_unitaryDFT1D_mul_downsamplingOdd_mul_unitaryDFT1D_apply`: odd/even row-cutting
  matrices $K^{\mathrm{Odd}}_{2k, k}, K^{\mathrm{Even}}_{n, k}$ and Fourier frequency
  packaging $(K^{\mathrm{Odd}}_{2k, k})^\top F_{2k} = \frac{1}{\sqrt{2}} [F_k \mid F_k]$.
* `circulantProjector`, `toeplitzProjector`, `coarseSymbol`, `fourier_conj_circulantProjector`,
  `conjTranspose_circulantProjector_mul_blockCirculant`, `injective_circulantProjector_mulVec_iff`:
  cutting projectors $P^d_{n, k}$, coarse symbol $\hat{\mathbf{f}}$, exact Galerkin identity
  $(P^d_{2k, k})^{\mathrm{H}} \mathcal{A}_{2k}(\mathbf{f}) P^d_{2k, k} =
  \mathcal{A}_k(\hat{\mathbf{f}})$, and full-column-rank criterion.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`):
* `\label{sect:project_circ}` & `\label{eqn:def_Pnkd}` (lines 347–419): `downsamplingOdd`,
  `downsamplingEven`, `transpose_downsamplingOdd_mul_unitaryDFT1D_apply`,
  `conjTranspose_unitaryDFT1D_mul_downsamplingOdd_mul_unitaryDFT1D_apply`, `circulantProjector`,
  `toeplitzProjector`, `fourier_conj_circulantProjector`,
  `injective_circulantProjector_mulVec_iff`.
* `\label{f2t}` (lines 1121–1128): `coarseSymbol`,
  `conjTranspose_circulantProjector_mul_blockCirculant`,
  `conjTranspose_circulantProjector_mul_self`.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### Downsampling Matrices, Cutting Projectors, and Coarse Galerkin Identity -/

section ProjectorsAndCoarseSymbol

/-- Odd-row (0-indexed even-entry) downsampling matrix $K^{\mathrm{Odd}}_{2k, k}$. -/
def downsamplingOdd (k : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin (2 * k)) (Fin k) R :=
  of fun i j ↦ if i.val = 2 * j.val then 1 else 0

/-- Unfolded definition of `downsamplingOdd`. -/
theorem downsamplingOdd_def (k : ℕ) (R : Type*) [Zero R] [One R] :
    downsamplingOdd k R = of fun i j ↦ if i.val = 2 * j.val then 1 else 0 := by rfl

/-- Entrywise formula for `downsamplingOdd`. -/
@[simp, grind =]
theorem downsamplingOdd_apply (k : ℕ) (R : Type*) [Zero R] [One R] (i : Fin (2 * k)) (j : Fin k) :
    downsamplingOdd k R i j = if i.val = 2 * j.val then 1 else 0 := by rfl

/-- Conjugate transpose of `downsamplingOdd` equals its transpose. -/
@[simp]
theorem downsamplingOdd_conjTranspose (k : ℕ) (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (downsamplingOdd k R)ᴴ = (downsamplingOdd k R)ᵀ := by
  ext j i; by_cases h : i.val = 2 * j.val <;> simp [conjTranspose_apply, h]

/-- Column-orthonormality $(K^{\mathrm{Odd}}_{2k, k})^\top K^{\mathrm{Odd}}_{2k, k} = I_k$. -/
@[simp]
theorem transpose_downsamplingOdd_mul_self (k : ℕ) (R : Type*) [NonAssocSemiring R] :
    (downsamplingOdd k R)ᵀ * downsamplingOdd k R = 1 := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single (⟨2 * j₁.val, by omega⟩ : Fin (2 * k))]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, show 2 * j₁.val ≠ 2 * j₂.val from fun heq ↦ h (Fin.ext (by omega))]
  · intro i _ hi; simp [show i.val ≠ 2 * j₁.val from fun heq ↦ hi (Fin.ext heq)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Hermitian column-orthonormality $(K^{\mathrm{Odd}}_{2k, k})^{\mathrm{H}}
K^{\mathrm{Odd}}_{2k, k} = I_k$. -/
theorem conjTranspose_downsamplingOdd_mul_self (k : ℕ) (R : Type*)
    [NonAssocSemiring R] [StarRing R] : (downsamplingOdd k R)ᴴ * downsamplingOdd k R = 1 := by
  rw [downsamplingOdd_conjTranspose, transpose_downsamplingOdd_mul_self]

/-- Bridge between `downsamplingOdd k R` and `(decimation1D 2 k R)ᵀ` via `finCongr`. -/
theorem downsamplingOdd_eq_reindex_transpose_decimation1D (k : ℕ) (R : Type*) [Zero R] [One R] :
    downsamplingOdd k R =
      reindex (finCongr (Nat.mul_comm k 2)) (Equiv.refl (Fin k)) (decimation1D 2 k R)ᵀ := by
  ext i j; simp only [downsamplingOdd_apply, reindex_apply, submatrix_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, transpose_apply,
    decimation1D_apply, Nat.mul_comm j.val 2]

/-- Even-row (0-indexed odd-entry) downsampling matrix $K^{\mathrm{Even}}_{n, k}$. -/
def downsamplingEven (n k : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin k) R :=
  of fun i j ↦ if i.val = 2 * j.val + 1 then 1 else 0

/-- Unfolded definition of `downsamplingEven`. -/
theorem downsamplingEven_def (n k : ℕ) (R : Type*) [Zero R] [One R] :
    downsamplingEven n k R = of fun i j ↦ if i.val = 2 * j.val + 1 then 1 else 0 := by rfl

/-- Entrywise formula for `downsamplingEven`. -/
@[simp, grind =]
theorem downsamplingEven_apply (n k : ℕ) (R : Type*) [Zero R] [One R] (i : Fin n) (j : Fin k) :
    downsamplingEven n k R i j = if i.val = 2 * j.val + 1 then 1 else 0 := by rfl

/-- Conjugate transpose of `downsamplingEven` equals its transpose. -/
@[simp]
theorem downsamplingEven_conjTranspose (n k : ℕ) (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (downsamplingEven n k R)ᴴ = (downsamplingEven n k R)ᵀ := by
  ext j i; by_cases h : i.val = 2 * j.val + 1 <;> simp [conjTranspose_apply, h]

/-- Column-orthonormality $(K^{\mathrm{Even}}_{n, k})^\top K^{\mathrm{Even}}_{n, k} = I_k$ whenever
`2 * k ≤ n`. -/
theorem transpose_downsamplingEven_mul_self {n k : ℕ} (hn : 2 * k ≤ n) (R : Type*)
    [NonAssocSemiring R] : (downsamplingEven n k R)ᵀ * downsamplingEven n k R = 1 := by
  ext j₁ j₂; have hj₁ : 2 * j₁.val + 1 < n := by have := j₁.isLt; omega
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (⟨2 * j₁.val + 1, hj₁⟩ : Fin n)]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, Fin.val_ne_of_ne h]
  · intro i _ hi; simp [show i.val ≠ 2 * j₁.val + 1 from fun heq ↦ hi (Fin.ext heq)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Hermitian column-orthonormality $(K^{\mathrm{Even}}_{n, k})^{\mathrm{H}}
K^{\mathrm{Even}}_{n, k} = I_k$ whenever `2 * k ≤ n`. -/
theorem conjTranspose_downsamplingEven_mul_self {n k : ℕ} (hn : 2 * k ≤ n) (R : Type*)
    [NonAssocSemiring R] [StarRing R] :
    (downsamplingEven n k R)ᴴ * downsamplingEven n k R = 1 := by
  rw [downsamplingEven_conjTranspose, transpose_downsamplingEven_mul_self hn]

/-- Fourier frequency-packaging identity
$(K^{\mathrm{Odd}}_{2k, k})^\top F_{2k} = \frac{1}{\sqrt{2}} [F_k \mid F_k]$. -/
theorem transpose_downsamplingOdd_mul_unitaryDFT1D_apply (k : ℕ) [NeZero k]
    (r : Fin k) (j : Fin (2 * k)) :
    ((downsamplingOdd k ℂ)ᵀ * unitaryDFT1D (2 * k)) r j =
      (Real.sqrt 2 : ℂ)⁻¹ * unitaryDFT1D k r ⟨j.val % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨2 * r.val, by omega⟩ : Fin (2 * k))]
  · simp only [transpose_apply, downsamplingOdd_apply, ↓reduceIte, one_mul, unitaryDFT1D_apply]
    have hsqrt : (Real.sqrt ((2 * k : ℕ) : ℝ) : ℂ)⁻¹ =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt k : ℂ)⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
    set q : ℕ := j.val / k; set rem : ℕ := j.val % k
    have hmod : j.val = k * q + rem := (Nat.div_add_mod j.val k).symm
    have hexp : Complex.exp
        (-(2 * ↑Real.pi * Complex.I * ((2 * r.val : ℕ) : ℂ) * (j.val : ℂ) / ((2 * k : ℕ) : ℂ))) =
        Complex.exp (-(2 * ↑Real.pi * Complex.I * (r.val : ℂ) * (rem : ℂ) / (k : ℂ))) := by
      conv_lhs => rw [hmod]
      rw [show -(2 * ↑Real.pi * Complex.I * ((2 * r.val : ℕ) : ℂ) *
            ((k * q + rem : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ)) =
          (-(r.val * q : ℕ) : ℤ) * (2 * ↑Real.pi * Complex.I) +
            -(2 * ↑Real.pi * Complex.I * (r.val : ℂ) * (rem : ℂ) / (k : ℂ)) by
        push_cast; field_simp [hk]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [hsqrt, hexp, mul_assoc]
  · intro m _ hm; simp [show m.val ≠ 2 * r.val from fun heq ↦ hm (Fin.ext heq)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Two-to-one aliasing-pair identity for $F_{2k}^{\mathrm{H}} K^{\mathrm{Odd}}_{2k, k} F_k$. -/
theorem conjTranspose_unitaryDFT1D_mul_downsamplingOdd_mul_unitaryDFT1D_apply (k : ℕ) [NeZero k]
    (j : Fin (2 * k)) (i : Fin k) :
    ((unitaryDFT1D (2 * k))ᴴ * downsamplingOdd k ℂ * unitaryDFT1D k) j i =
      if j.val % k = i.val then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  have hadj : (unitaryDFT1D (2 * k))ᴴ * downsamplingOdd k ℂ =
      ((downsamplingOdd k ℂ)ᵀ * unitaryDFT1D (2 * k))ᴴ := by
    rw [conjTranspose_mul, ← downsamplingOdd_conjTranspose, conjTranspose_conjTranspose]
  rw [hadj, Matrix.mul_apply]
  set jmod : Fin k := ⟨j.val % k, Nat.mod_lt _ (NeZero.pos k)⟩
  have hterm : ∀ r : Fin k,
      ((downsamplingOdd k ℂ)ᵀ * unitaryDFT1D (2 * k))ᴴ j r * unitaryDFT1D k r i =
        (Real.sqrt 2 : ℂ)⁻¹ * ((unitaryDFT1D k)ᴴ jmod r * unitaryDFT1D k r i) := fun r ↦ by
    rw [conjTranspose_apply, transpose_downsamplingOdd_mul_unitaryDFT1D_apply, star_mul',
      star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, conjTranspose_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Matrix.mul_apply, conjTranspose_mul_unitaryDFT1D,
    Matrix.one_apply]
  by_cases hji : j.val % k = i.val
  · simp [hji, show jmod = i from Fin.ext hji]
  · simp [hji, show jmod ≠ i from fun heq ↦ hji (congrArg Fin.val heq)]

private lemma mod_eq_val_iff_of_two_mul {k : ℕ} (j : Fin (2 * k)) (i : Fin k) :
    j.val % k = i.val ↔ j = ⟨i.val, by omega⟩ ∨ j = ⟨i.val + k, by omega⟩ := by
  have hj := j.isLt; have hi := i.isLt; refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_or_ge j.val k with hlt | hge
    · left; rw [Nat.mod_eq_of_lt hlt] at h; exact Fin.ext h
    · right; have hsub : j.val - k < k := by omega
      have h1 : j.val = (j.val - k) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at h; exact Fin.ext (by simp only; omega)
  · rintro (rfl | rfl)
    · exact Nat.mod_eq_of_lt hi
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma sum_mod_eq_val_two_mul {k : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin k) (g : Fin (2 * k) → M) :
    (∑ j : Fin (2 * k), if j.val % k = i.val then g j else 0) =
      g ⟨i.val, by omega⟩ + g ⟨i.val + k, by omega⟩ := by
  set j₀ : Fin (2 * k) := ⟨i.val, by omega⟩; set j₁ : Fin (2 * k) := ⟨i.val + k, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [j₀, j₁] at hv; have := i.isLt; omega
  have hm₀ : j₀.val % k = i.val := (mod_eq_val_iff_of_two_mul j₀ i).mpr (Or.inl rfl)
  have hm₁ : j₁.val % k = i.val := (mod_eq_val_iff_of_two_mul j₁ i).mpr (Or.inr rfl)
  rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁} : Finset (Fin (2 * k))))]
  · simp only [Finset.sum_pair hj₀₁, hm₀, hm₁, ↓reduceIte]
  · intro j _ hj; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hnm : j.val % k ≠ i.val := fun hm ↦
      (mod_eq_val_iff_of_two_mul j i).mp hm |>.elim hj.1 hj.2
    simp only [hnm, ↓reduceIte]

/-- Block-circulant projector $P^d_{2k, k} =
\mathcal{A}_{2k}(\mathbf{p})(K^{\mathrm{Odd}}_{2k, k} \otimes I_d)$. -/
noncomputable def circulantProjector (k : ℕ) {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * k) × Fin d) (Fin k × Fin d) ℂ :=
  blockCirculant (2 * k) p * (downsamplingOdd k ℂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))

/-- Unfolded definition of `circulantProjector`. -/
theorem circulantProjector_def (k : ℕ) {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    circulantProjector k p =
      blockCirculant (2 * k) p * (downsamplingOdd k ℂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by rfl

/-- Block-Toeplitz projector
$P^d_{n, k} = T_n(\mathbf{p})(K^{\mathrm{Even}}_{n, k} \otimes I_d)$. -/
noncomputable def toeplitzProjector (n k : ℕ) {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n × Fin d) (Fin k × Fin d) ℂ :=
  blockToeplitz n p * (downsamplingEven n k ℂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))

/-- Unfolded definition of `toeplitzProjector`. -/
theorem toeplitzProjector_def (n k : ℕ) {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    toeplitzProjector n k p =
      blockToeplitz n p * (downsamplingEven n k ℂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by rfl

/-- Coarse-level Galerkin generating symbol $\hat{\mathbf{f}}(\theta) =
\frac{1}{2}\big(\mathbf{p}(\theta/2)^{\mathrm{H}}\mathbf{f}(\theta/2)\mathbf{p}(\theta/2) +
\mathbf{p}(\theta/2 + \pi)^{\mathrm{H}}\mathbf{f}(\theta/2 + \pi)
\mathbf{p}(\theta/2 + \pi)\big)$. -/
noncomputable def coarseSymbol {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (2⁻¹ : ℂ) • ((p (θ / 2))ᴴ * f (θ / 2) * p (θ / 2) +
    (p (θ / 2 + Real.pi))ᴴ * f (θ / 2 + Real.pi) * p (θ / 2 + Real.pi))

/-- Unfolded definition of `coarseSymbol`. -/
theorem coarseSymbol_def {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    coarseSymbol f p θ = (2⁻¹ : ℂ) • ((p (θ / 2))ᴴ * f (θ / 2) * p (θ / 2) +
      (p (θ / 2 + Real.pi))ᴴ * f (θ / 2 + Real.pi) * p (θ / 2 + Real.pi)) := by rfl

/-- Entrywise formula for `coarseSymbol`. -/
@[simp, grind =]
theorem coarseSymbol_apply {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) (α β : Fin d) :
    coarseSymbol f p θ α β = 2⁻¹ * (((p (θ / 2))ᴴ * f (θ / 2) * p (θ / 2)) α β +
      ((p (θ / 2 + Real.pi))ᴴ * f (θ / 2 + Real.pi) * p (θ / 2 + Real.pi)) α β) := by
  simp [coarseSymbol]

/-- Evaluation of `coarseSymbol f p` at a coarse Fourier grid point $\theta_i^{(k)}$. -/
theorem coarseSymbol_fourierGridPoint {k d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (i : Fin k) :
    coarseSymbol f p (fourierGridPoint k i) =
      (2⁻¹ : ℂ) • ((p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩))ᴴ *
          f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) *
          p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) +
        (p (fourierGridPoint (2 * k) ⟨i.val + k, by omega⟩))ᴴ *
          f (fourierGridPoint (2 * k) ⟨i.val + k, by omega⟩) *
          p (fourierGridPoint (2 * k) ⟨i.val + k, by omega⟩)) := by
  rw [coarseSymbol_def, fourierGridPoint_div_two i, ← fourierGridPoint_add_half i]

/-- Pointwise Hermitian symmetry is preserved by `coarseSymbol`. -/
theorem isHermitian_coarseSymbol {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ θ, (f θ).IsHermitian) (θ : ℝ) :
    (coarseSymbol f p θ).IsHermitian := by
  have h1 := isHermitian_conjTranspose_mul_mul (p (θ / 2)) (hH (θ / 2))
  have h2 := isHermitian_conjTranspose_mul_mul (p (θ / 2 + Real.pi)) (hH (θ / 2 + Real.pi))
  rw [coarseSymbol_def, IsHermitian, conjTranspose_smul, show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by simp,
    conjTranspose_add, h1.eq, h2.eq]

/-- Pointwise positive semidefiniteness is preserved by `coarseSymbol`. -/
theorem posSemidef_coarseSymbol {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (hpsd : ∀ θ, (f θ).PosSemidef) (θ : ℝ) :
    (coarseSymbol f p θ).PosSemidef := by
  rw [coarseSymbol_def, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  exact (((hpsd (θ / 2)).conjTranspose_mul_mul_same (p (θ / 2))).add
    ((hpsd (θ / 2 + Real.pi)).conjTranspose_mul_mul_same (p (θ / 2 + Real.pi)))).smul
      (RCLike.nonneg_iff.mpr ⟨by norm_num, by simp⟩)

/-- Fourier-transformed representation of the cutting projector
$(F_{2k}^{\mathrm{H}} \otimes I_d) P^d_{2k, k} (F_k \otimes I_d)$. -/
theorem fourier_conj_circulantProjector (k : ℕ) [NeZero k] {d : ℕ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    ((unitaryDFT1D (2 * k))ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * circulantProjector k p *
        (unitaryDFT1D k ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      of fun (j, α) (i, β) ↦ if j.val % k = i.val then
        ((Real.sqrt 2 : ℂ)⁻¹ • p (fourierGridPoint (2 * k) j)) α β else 0 := by
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩
  let U₂ : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ := unitaryDFT1D (2 * k) ⊗ₖ 1
  let U₂' : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ := (unitaryDFT1D (2 * k))ᴴ ⊗ₖ 1
  let U₁ : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ := unitaryDFT1D k ⊗ₖ 1
  let K : Matrix (Fin (2 * k) × Fin d) (Fin k × Fin d) ℂ := downsamplingOdd k ℂ ⊗ₖ 1
  have hL : U₂' * U₂ = 1 := by
    dsimp only [U₂, U₂']; rw [← mul_kronecker_mul, conjTranspose_mul_unitaryDFT1D,
      Matrix.mul_one, one_kronecker_one]
  have hR : U₂' * (K * U₁) = ((unitaryDFT1D (2 * k))ᴴ * downsamplingOdd k ℂ * unitaryDFT1D k) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
    dsimp only [U₂', K, U₁]
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_one]
  have hprod : U₂' * circulantProjector k p * U₁ = blockDiagGrid (2 * k) p *
      (((unitaryDFT1D (2 * k))ᴴ * downsamplingOdd k ℂ * unitaryDFT1D k) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [circulantProjector_def, blockCirculant_def]
    have hassoc : U₂' * (U₂ * blockDiagGrid (2 * k) p * U₂' * K) * U₁ =
        (U₂' * U₂) * blockDiagGrid (2 * k) p * (U₂' * (K * U₁)) := by simp only [Matrix.mul_assoc]
    change U₂' * (U₂ * blockDiagGrid (2 * k) p * U₂' * K) * U₁ = _
    rw [hassoc, hL, Matrix.one_mul, hR]
  rw [show ((unitaryDFT1D (2 * k))ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        circulantProjector k p * (unitaryDFT1D k ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      U₂' * circulantProjector k p * U₁ from rfl, hprod]
  ext ⟨j, α⟩ ⟨i, β⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single β]
    · simp only [blockDiagGrid_apply, ↓reduceIte, kroneckerMap_apply,
        conjTranspose_unitaryDFT1D_mul_downsamplingOdd_mul_unitaryDFT1D_apply, Matrix.one_apply,
        mul_one, of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hji : j.val % k = i.val <;> simp [hji, mul_comm]
    · intro γ _ hγ; simp [kroneckerMap_apply, hγ]
    · intro habs; exact absurd (Finset.mem_univ β) habs
  · intro m _ hm; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hm.symm]
  · intro habs; exact absurd (Finset.mem_univ j) habs

/-- Entrywise evaluation of `fourier_conj_circulantProjector`. -/
@[simp]
theorem fourier_conj_circulantProjector_apply (k : ℕ) [NeZero k] {d : ℕ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (j : Fin (2 * k)) (α : Fin d) (i : Fin k) (β : Fin d) :
    (((unitaryDFT1D (2 * k))ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * circulantProjector k p *
        (unitaryDFT1D k ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) (j, α) (i, β) =
      if j.val % k = i.val then
        (Real.sqrt 2 : ℂ)⁻¹ * p (fourierGridPoint (2 * k) j) α β
      else 0 := by
  rw [fourier_conj_circulantProjector]; simp [Matrix.smul_apply, smul_eq_mul]

/-- Coarse Galerkin symbol identity:
$(P^d_{2k, k})^{\mathrm{H}} \mathcal{A}_{2k}(\mathbf{f}) P^d_{2k, k} =
\mathcal{A}_k(\hat{\mathbf{f}})$, where $\hat{\mathbf{f}} = \mathrm{coarseSymbol}\,f\,p$. -/
theorem conjTranspose_circulantProjector_mul_blockCirculant (k : ℕ) [NeZero k] {d : ℕ}
    (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (circulantProjector k p)ᴴ * blockCirculant (2 * k) f * circulantProjector k p =
      blockCirculant k (coarseSymbol f p) := by
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩
  let U₂ : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ := unitaryDFT1D (2 * k) ⊗ₖ 1
  let U₁ : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ := unitaryDFT1D k ⊗ₖ 1
  let B : Matrix (Fin (2 * k) × Fin d) (Fin k × Fin d) ℂ :=
    ((unitaryDFT1D (2 * k))ᴴ ⊗ₖ 1) * circulantProjector k p * U₁
  have hB_apply := fourier_conj_circulantProjector_apply k p
  have hU₂_adj : U₂ᴴ = (unitaryDFT1D (2 * k))ᴴ ⊗ₖ 1 := by
    simp only [U₂, conjTranspose_kronecker, conjTranspose_one]
  have hU₁_adj : U₁ᴴ = (unitaryDFT1D k)ᴴ ⊗ₖ 1 := by
    simp only [U₁, conjTranspose_kronecker, conjTranspose_one]
  have hP : circulantProjector k p = U₂ * B * U₁ᴴ := by
    have h1 : circulantProjector k p = (U₂ * U₂ᴴ) * circulantProjector k p * (U₁ * U₁ᴴ) := by
      rw [unitaryDFT1D_kronecker_one_mul_conjTranspose,
        unitaryDFT1D_kronecker_one_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
    have h2 : U₂ * B * U₁ᴴ = U₂ * (U₂ᴴ * circulantProjector k p * U₁) * U₁ᴴ := by
      simp only [B, hU₂_adj]
    rw [h2]; conv_lhs => rw [h1]
    simp only [Matrix.mul_assoc]
  have hred : (circulantProjector k p)ᴴ * blockCirculant (2 * k) f * circulantProjector k p =
      U₁ * (Bᴴ * blockDiagGrid (2 * k) f * B) * U₁ᴴ := by
    have hP_adj : (circulantProjector k p)ᴴ = U₁ * Bᴴ * U₂ᴴ := by
      rw [hP, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hassoc : (U₁ * Bᴴ * U₂ᴴ) * (U₂ * blockDiagGrid (2 * k) f * U₂ᴴ) * (U₂ * B * U₁ᴴ) =
        U₁ * (Bᴴ * (U₂ᴴ * U₂) * blockDiagGrid (2 * k) f * (U₂ᴴ * U₂) * B) * U₁ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hP_adj, blockCirculant_def, ← hU₂_adj, hP, hassoc,
      conjTranspose_mul_unitaryDFT1D_kronecker_one, Matrix.mul_one, Matrix.mul_one]
  rw [hred, blockCirculant_def, ← hU₁_adj]; congr 2
  have hsq2 : star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
  ext ⟨i₁, α⟩ ⟨i₂, β⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ (j₂ : Fin (2 * k)) (γ₂ : Fin d), (Bᴴ * blockDiagGrid (2 * k) f) (i₁, α) (j₂, γ₂) =
      ∑ γ₁ : Fin d, star (B (j₂, γ₁) (i₁, α)) * f (fourierGridPoint (2 * k) j₂) γ₁ γ₂ :=
    fun j₂ γ₂ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j₂]
      · simp only [conjTranspose_apply, blockDiagGrid_apply, ↓reduceIte]
      · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj₁]
      · intro habs; exact absurd (Finset.mem_univ j₂) habs
  simp_rw [hinner]
  by_cases hi : i₁ = i₂
  · subst hi
    have hblock : ∀ j : Fin (2 * k),
        (∑ γ₂ : Fin d, (∑ γ₁ : Fin d, star (B (j, γ₁) (i₁, α)) *
            f (fourierGridPoint (2 * k) j) γ₁ γ₂) * B (j, γ₂) (i₁, β)) =
          if j.val % k = i₁.val then 2⁻¹ * ((p (fourierGridPoint (2 * k) j))ᴴ *
              f (fourierGridPoint (2 * k) j) * p (fourierGridPoint (2 * k) j)) α β
          else 0 := fun j ↦ by
      by_cases hj : j.val % k = i₁.val
      · simp_rw [B, U₁, hB_apply]
        simp only [hj, ↓reduceIte, star_mul, Matrix.mul_apply, conjTranspose_apply,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        linear_combination (star (p (fourierGridPoint (2 * k) j) γ₁ α) *
          f (fourierGridPoint (2 * k) j) γ₁ γ₂ * p (fourierGridPoint (2 * k) j) γ₂ β) * hsq2
      · simp_rw [B, U₁, hB_apply]; simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hblock]; rw [sum_mod_eq_val_two_mul, blockDiagGrid_apply]
    simp only [↓reduceIte, coarseSymbol_fourierGridPoint, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, mul_add]
  · rw [blockDiagGrid_apply]; simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun γ₂ _ ↦ ?_
    by_cases hj₂ : j.val % k = i₂.val
    · have hj₁ : j.val % k ≠ i₁.val := fun h1 ↦ hi (Fin.ext (h1.symm.trans hj₂))
      simp_rw [B, U₁, hB_apply]; simp only [hj₁, ↓reduceIte, star_zero, zero_mul,
        Finset.sum_const_zero]
    · rw [show B (j, γ₂) (i₂, β) = _ from hB_apply j γ₂ i₂ β]; simp only [hj₂, ↓reduceIte, mul_zero]

/-- Gram matrix of `circulantProjector k p` as a coarse block-circulant matrix. -/
theorem conjTranspose_circulantProjector_mul_self (k : ℕ) [NeZero k] {d : ℕ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (circulantProjector k p)ᴴ * circulantProjector k p = blockCirculant k (coarseSymbol 1 p) := by
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩
  simpa only [blockCirculant_one, Matrix.mul_one] using
    conjTranspose_circulantProjector_mul_blockCirculant k (1 : ℝ → Matrix (Fin d) (Fin d) ℂ) p

/-- Full column rank characterization of $P^d_{2k, k}$: `mulVec` is injective iff
$\mathbf{p}(\theta_i^{(2k)})^{\mathrm{H}}\mathbf{p}(\theta_i^{(2k)}) +
\mathbf{p}(\theta_i^{(2k)} + \pi)^{\mathrm{H}}\mathbf{p}(\theta_i^{(2k)} + \pi)$ is positive
definite for every `i : Fin k`. -/
theorem injective_circulantProjector_mulVec_iff (k : ℕ) [NeZero k] {d : ℕ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Function.Injective (circulantProjector k p).mulVec ↔
      ∀ i : Fin k, PosDef ((p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩))ᴴ *
          p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) +
        (p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi))ᴴ *
          p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi)) := by
  have hgram : Function.Injective (circulantProjector k p).mulVec ↔
      ((circulantProjector k p)ᴴ * circulantProjector k p).PosDef :=
    ⟨PosDef.conjTranspose_mul_self _, fun hpd _ _ hxy ↦
      hpd.mulVec_injective (by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy])⟩
  rw [hgram, conjTranspose_circulantProjector_mul_self, posDef_blockCirculant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [coarseSymbol_fourierGridPoint, fourierGridPoint_add_half i]
  simp only [Pi.one_apply, Matrix.mul_one]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (a := (2⁻¹ : ℂ)) (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)⟩
  simpa only [smul_smul, mul_inv_cancel₀ (two_ne_zero' ℂ), one_smul] using
    h.smul (a := (2 : ℂ)) (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)

end ProjectorsAndCoarseSymbol

section ProjectorWitnesses

/-- Positive `Fin 2` witness: `circulantProjector 2 (fun _ ↦ 1)` has injective `mulVec`. -/
theorem exists_injective_circulantProjector_fin_two :
    ∃ p : ℝ → Matrix (Fin 2) (Fin 2) ℂ, Function.Injective (circulantProjector 2 p).mulVec := by
  refine ⟨fun _ ↦ 1, (injective_circulantProjector_mulVec_iff 2 _).mpr fun _ ↦ ?_⟩
  simp only [conjTranspose_one, Matrix.mul_one]; exact PosDef.one.add PosDef.one

/-- Negative `Fin 2` witness: `circulantProjector 2 (fun θ ↦ (Real.sin θ : ℂ) • 1)` fails full
column rank. -/
theorem exists_not_injective_circulantProjector_fin_two :
    ∃ p : ℝ → Matrix (Fin 2) (Fin 2) ℂ, ¬ Function.Injective (circulantProjector 2 p).mulVec := by
  refine ⟨fun θ ↦ (Real.sin θ : ℂ) • 1, fun hinj ↦ ?_⟩
  have h0 := (injective_circulantProjector_mulVec_iff 2 _).mp hinj 0
  have hfg : fourierGridPoint 4 ⟨(0 : Fin 2).val, by omega⟩ = 0 := fourierGridPoint_zero 4
  rw [hfg, zero_add, Real.sin_zero, Real.sin_pi] at h0
  simp only [Complex.ofReal_zero, zero_smul, conjTranspose_zero, Matrix.zero_mul, add_zero] at h0
  have hpos := h0.dotProduct_mulVec_pos (x := fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
  simp at hpos


end ProjectorWitnesses

end Papers.arxiv_2101_06434
