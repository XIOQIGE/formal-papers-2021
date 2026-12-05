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

public import Papers.arxiv_2101_06434.CirculantSymbolDefs

import TauCeti.Topology.Instances.Matrix

/-!
# $2d \times 2d$ Fourier Aliasing Residual Block and Exact Loewner Reduction

Formalization of the $2d \times 2d$ Fourier aliasing-pair orthogonal residual projection
$L(\theta)$, the exact Fourier Loewner equivalence between `\eqref{rela}` and
`\eqref{eqn:after_commutativity}`, the density extension away from
$\Omega(\theta_0) + 2\pi\mathbb{Z}$, and the least-squares implication `\eqref{condW}` $\leftarrow$
`\eqref{rela}` from Section 4.1 (lines 520–625) of Bolten, Donatelli, Ferrari, and Furci
(`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `aliasingBlockCol`: stacked $2d \times d$ aliasing column block
  $[\mathbf{p}(\theta); \mathbf{p}(\theta + \pi)]$ on `Fin 2 × Fin d`.
* `aliasingProjectorResidual`: $2d \times 2d$ orthogonal residual projection $L(\theta)$ in
  `\eqref{eqn:after_commutativity}`, with Hermiticity, idempotence, positive semidefiniteness,
  diagonal block formulas, and $2 \times 2$ block-diagonal upper bound
  `aliasingProjectorResidual_le_two_smul_aliasingBlockDiag`.
* `aliasingBlockDiag`: $2d \times 2d$ block-diagonal symbol matrix
  $\mathrm{diag}(\mathbf{f}(\theta), \mathbf{f}(\theta + \pi))$.
* `loewner_circulantProjector_iff_aliasingProjectorResidual`: exact equivalence between
  $I_{2kd} - P (P^H P)^{-1} P^H \le \gamma \mathcal{A}_{2k}(\mathbf{f})$ (`\eqref{rela}`) and the
  gridwise $2d \times 2d$ aliasing inequality (`\eqref{eqn:after_commutativity}`).
* `satisfiesApproxProperty_circulantProjector_of_aliasing_away`: density extension across
  $\theta_0 + \pi\mathbb{Z}$ and least-squares approximation property (`\eqref{condW}`) for all
  `k ≥ 1`.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), Section 4.1, lines 520–625.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

section AliasingBlockReduction

/-- Stacked $2d \times d$ aliasing column block $[\mathbf{p}(\theta); \mathbf{p}(\theta + \pi)]$
indexed by `Fin 2 × Fin d`. -/
noncomputable def aliasingBlockCol {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
  of fun (b, α) β ↦ if b = 0 then p θ α β else p (θ + Real.pi) α β

/-- Entrywise formula for `aliasingBlockCol`. -/
@[simp] theorem aliasingBlockCol_apply {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ)
    (b : Fin 2) (α β : Fin d) :
    aliasingBlockCol p θ (b, α) β = if b = 0 then p θ α β else p (θ + Real.pi) α β := by
  rfl

/-- Gram identity `(aliasingBlockCol p θ)ᴴ * aliasingBlockCol p θ = symbolGram p θ`. -/
theorem conjTranspose_aliasingBlockCol_mul_self {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (θ : ℝ) : (aliasingBlockCol p θ)ᴴ * aliasingBlockCol p θ = symbolGram p θ := by
  ext α β
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, symbolGram_def]
  simp [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]

/-- $2d \times 2d$ aliasing residual projection
$L(\theta) = I_{2d} - [\mathbf{p}(\theta); \mathbf{p}(\theta + \pi)]
(\mathrm{symbolGram}\,p\,\theta)^{-1} [\mathbf{p}(\theta)^H, \mathbf{p}(\theta + \pi)^H]$
from `\eqref{eqn:after_commutativity}`. -/
noncomputable def aliasingProjectorResidual {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  1 - aliasingBlockCol p θ * (symbolGram p θ)⁻¹ * (aliasingBlockCol p θ)ᴴ

/-- Unfolded definition of `aliasingProjectorResidual`. -/
theorem aliasingProjectorResidual_def {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    aliasingProjectorResidual p θ =
      1 - aliasingBlockCol p θ * (symbolGram p θ)⁻¹ * (aliasingBlockCol p θ)ᴴ := by
  rfl

/-- `aliasingProjectorResidual p θ` is Hermitian for every `θ`. -/
theorem isHermitian_aliasingProjectorResidual {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (θ : ℝ) : (aliasingProjectorResidual p θ).IsHermitian := by
  rw [IsHermitian, aliasingProjectorResidual_def, conjTranspose_sub, conjTranspose_one,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    (isHermitian_symbolGram p θ).eq, Matrix.mul_assoc]

/-- Under Condition `(i)`, `aliasingProjectorResidual p θ` is idempotent
($L(\theta)^2 = L(\theta)$). -/
theorem aliasingProjectorResidual_mul_self {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : SatisfiesSymbolConditionI p) (θ : ℝ) :
    aliasingProjectorResidual p θ * aliasingProjectorResidual p θ =
      aliasingProjectorResidual p θ := by
  have hpθ := satisfiesSymbolConditionI_iff p |>.mp hp θ
  have hdet := (symbolGram p θ).isUnit_iff_isUnit_det.mp hpθ.isUnit
  set V := aliasingBlockCol p θ
  set G := symbolGram p θ
  have hVG : Vᴴ * V = G := conjTranspose_aliasingBlockCol_mul_self p θ
  have hmid : (V * G⁻¹ * Vᴴ) * (V * G⁻¹ * Vᴴ) = V * G⁻¹ * Vᴴ := by
    calc (V * G⁻¹ * Vᴴ) * (V * G⁻¹ * Vᴴ)
        = V * G⁻¹ * (Vᴴ * V) * G⁻¹ * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (G⁻¹ * G) * G⁻¹ * Vᴴ := by rw [hVG]; simp only [Matrix.mul_assoc]
      _ = V * G⁻¹ * Vᴴ := by rw [nonsing_inv_mul G hdet, Matrix.mul_one]
  rw [aliasingProjectorResidual_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    hmid, sub_self, sub_zero]

/-- Under Condition `(i)`, `aliasingProjectorResidual p θ` is positive semidefinite. -/
theorem posSemidef_aliasingProjectorResidual {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : SatisfiesSymbolConditionI p) (θ : ℝ) :
    (aliasingProjectorResidual p θ).PosSemidef := by
  rw [← aliasingProjectorResidual_mul_self hp θ,
    show aliasingProjectorResidual p θ * aliasingProjectorResidual p θ =
      (aliasingProjectorResidual p θ)ᴴ * aliasingProjectorResidual p θ by
      rw [(isHermitian_aliasingProjectorResidual p θ).eq]]
  exact posSemidef_conjTranspose_mul_self _

/-- Top-left $d \times d$ block of `aliasingProjectorResidual p θ` equals
`1 - symbolProjector p θ`. -/
theorem aliasingProjectorResidual_zero_zero {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ)
    (α β : Fin d) :
    aliasingProjectorResidual p θ (0, α) (0, β) = (1 - symbolProjector p θ) α β := by
  simp only [aliasingProjectorResidual_def, symbolProjector_def, Matrix.sub_apply, Matrix.one_apply,
    Prod.mk.injEq, true_and, Matrix.mul_apply, conjTranspose_apply, aliasingBlockCol_apply,
    ↓reduceIte]

/-- Bottom-right $d \times d$ block of `aliasingProjectorResidual p θ` equals
`1 - symbolProjector p (θ + Real.pi)` when `p` is $2\pi$-periodic. -/
theorem aliasingProjectorResidual_one_one {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : Function.Periodic p (2 * Real.pi)) (θ : ℝ) (α β : Fin d) :
    aliasingProjectorResidual p θ (1, α) (1, β) =
      (1 - symbolProjector p (θ + Real.pi)) α β := by
  simp only [aliasingProjectorResidual_def, symbolProjector_def, symbolGram_add_pi hp θ,
    Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, true_and, Matrix.mul_apply,
    conjTranspose_apply, aliasingBlockCol_apply, one_ne_zero, ↓reduceIte]

/-- Under Condition `(i)`, `1 - symbolProjector p θ` is positive semidefinite
($0 \le \mathbf{s}(\theta) \le I_d$). -/
theorem posSemidef_one_sub_symbolProjector {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : SatisfiesSymbolConditionI p) (θ : ℝ) :
    (1 - symbolProjector p θ).PosSemidef := by
  let E : Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
    of fun (b, α) β ↦ if b = 0 ∧ α = β then 1 else 0
  have hsub : Eᴴ * aliasingProjectorResidual p θ * E = 1 - symbolProjector p θ := by
    ext α β
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single β]
      · simp only [E, of_apply, and_self, ↓reduceIte, mul_one, Matrix.mul_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : Fin 2)]
        · rw [Finset.sum_eq_single α]
          · simp [conjTranspose_apply, aliasingProjectorResidual_zero_zero]
          · intro γ _ hγ; simp [conjTranspose_apply, hγ]
          · intro habs; exact absurd (Finset.mem_univ α) habs
        · intro b _ hb; exact Finset.sum_eq_zero fun γ _ ↦ by simp [conjTranspose_apply, hb]
        · intro habs; exact absurd (Finset.mem_univ 0) habs
      · intro γ _ hγ; simp [E, hγ]
      · intro habs; exact absurd (Finset.mem_univ β) habs
    · intro b _ hb; exact Finset.sum_eq_zero fun γ _ ↦ by simp [E, hb]
    · intro habs; exact absurd (Finset.mem_univ 0) habs
  rw [← hsub]
  exact (posSemidef_aliasingProjectorResidual hp θ).conjTranspose_mul_mul_same E

/-- Under Condition `(i)`, every eigenvalue of `symbolProjector p θ` lies in `[0, 1]`. -/
theorem maxHermitianEigenvalue_symbolProjector_le_one {d : ℕ} [NeZero d]
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) (θ : ℝ) :
    maxHermitianEigenvalue (symbolProjector p θ) ≤ 1 := by
  obtain ⟨v, hv1, _, hvq⟩ :=
    exists_unit_eigenvector_maxHermitianEigenvalue (isHermitian_symbolProjector p θ)
  have hnn := (posSemidef_one_sub_symbolProjector hp θ).re_dotProduct_nonneg v
  have hv_self : RCLike.re (star v ⬝ᵥ v) = 1 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) v
    rw [hermitianNormSq_def, one_mulVec, hv1, one_pow] at h1; exact h1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hv_self, hvq] at hnn
  linarith

/-- $2d \times 2d$ block-diagonal symbol matrix $\mathrm{diag}(\mathbf{f}(\theta),
\mathbf{f}(\theta + \pi))$ on `Fin 2 × Fin d`. -/
noncomputable def aliasingBlockDiag {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  of fun (b₁, α) (b₂, β) ↦
    if b₁ = b₂ then (if b₁ = 0 then f θ α β else f (θ + Real.pi) α β) else 0

/-- Entrywise formula for `aliasingBlockDiag`. -/
@[simp] theorem aliasingBlockDiag_apply {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ)
    (b₁ b₂ : Fin 2) (α β : Fin d) :
    aliasingBlockDiag f θ (b₁, α) (b₂, β) =
      if b₁ = b₂ then (if b₁ = 0 then f θ α β else f (θ + Real.pi) α β) else 0 := by
  rfl

/-- **$2 \times 2$ block-diagonal domination**: for $2\pi$-periodic `p` satisfying Condition `(i)`,
conjugating $L(\theta)$ by $S = \mathrm{diag}(I_d, -I_d)$ cancels the off-diagonal blocks and gives
`aliasingProjectorResidual p θ ≤ (2 : ℂ) • aliasingBlockDiag (fun t ↦ 1 - symbolProjector p t) θ`.
-/
theorem aliasingProjectorResidual_le_two_smul_aliasingBlockDiag {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp_per : Function.Periodic p (2 * Real.pi))
    (hp : SatisfiesSymbolConditionI p) (θ : ℝ) :
    aliasingProjectorResidual p θ ≤
      (2 : ℂ) • aliasingBlockDiag (fun t ↦ 1 - symbolProjector p t) θ := by
  let S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    of fun (b₁, α) (b₂, β) ↦ if b₁ = b₂ ∧ α = β then (if b₁ = 0 then 1 else -1) else 0
  have hsum : aliasingProjectorResidual p θ + Sᴴ * aliasingProjectorResidual p θ * S =
      (2 : ℂ) • aliasingBlockDiag (fun t ↦ 1 - symbolProjector p t) θ := by
    ext ⟨b₁, α⟩ ⟨b₂, β⟩
    have hconj : (Sᴴ * aliasingProjectorResidual p θ * S) (b₁, α) (b₂, β) =
        (if b₁ = 0 then (1 : ℂ) else -1) * aliasingProjectorResidual p θ (b₁, α) (b₂, β) *
          (if b₂ = 0 then (1 : ℂ) else -1) := by
      have hS_apply : ∀ u₁ u₂ : Fin 2 × Fin d,
          S u₁ u₂ = if u₁.1 = u₂.1 ∧ u₁.2 = u₂.2 then (if u₁.1 = 0 then 1 else -1) else 0 :=
        fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single β]
        · simp only [hS_apply, and_self, ↓reduceIte, Matrix.mul_apply, Fintype.sum_prod_type]
          congr 1
          rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single α]
            · fin_cases b₁ <;> simp [conjTranspose_apply, hS_apply]
            · intro γ _ hγ; simp [conjTranspose_apply, hS_apply, hγ]
            · intro habs; exact absurd (Finset.mem_univ α) habs
          · intro c _ hc
            exact Finset.sum_eq_zero fun γ _ ↦ by simp [conjTranspose_apply, hS_apply, hc]
          · intro habs; exact absurd (Finset.mem_univ b₁) habs
        · intro γ _ hγ; simp [hS_apply, hγ]
        · intro habs; exact absurd (Finset.mem_univ β) habs
      · intro c _ hc; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hS_apply, hc]
      · intro habs; exact absurd (Finset.mem_univ b₂) habs
    rw [Matrix.add_apply, hconj, Matrix.smul_apply, aliasingBlockDiag_apply, smul_eq_mul]
    fin_cases b₁ <;> fin_cases b₂
    · change aliasingProjectorResidual p θ (0, α) (0, β) +
          (if (0 : Fin 2) = 0 then (1 : ℂ) else -1) *
            aliasingProjectorResidual p θ (0, α) (0, β) *
            (if (0 : Fin 2) = 0 then (1 : ℂ) else -1) =
          2 * (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 - symbolProjector p θ) α β
            else (1 - symbolProjector p (θ + Real.pi)) α β) else 0)
      simp only [↓reduceIte, one_mul, mul_one, aliasingProjectorResidual_zero_zero]; ring
    · simp [one_ne_zero]
    · simp [one_ne_zero]
    · change aliasingProjectorResidual p θ (1, α) (1, β) +
          (if (1 : Fin 2) = 0 then (1 : ℂ) else -1) *
            aliasingProjectorResidual p θ (1, α) (1, β) *
            (if (1 : Fin 2) = 0 then (1 : ℂ) else -1) =
          2 * (if (1 : Fin 2) = 1 then (if (1 : Fin 2) = 0 then (1 - symbolProjector p θ) α β
            else (1 - symbolProjector p (θ + Real.pi)) α β) else 0)
      simp only [↓reduceIte, one_ne_zero, neg_one_mul, mul_neg, mul_one, neg_neg,
        aliasingProjectorResidual_one_one hp_per]; ring
  rw [Matrix.le_iff, ← hsum, add_sub_cancel_left]
  exact (posSemidef_aliasingProjectorResidual hp θ).conjTranspose_mul_mul_same S

private def aliasingPermEquiv (k d : ℕ) : (Fin (2 * k) × Fin d) ≃ (Fin k × (Fin 2 × Fin d)) where
  toFun := fun ⟨j, α⟩ ↦
    have hk : 0 < k := by have := j.isLt; omega
    (⟨j.val % k, Nat.mod_lt _ hk⟩, (⟨j.val / k, by
      have hj := j.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩, α))
  invFun := fun ⟨i, ⟨b, α⟩⟩ ↦ (⟨b.val * k + i.val, by have := b.isLt; have := i.isLt; nlinarith⟩, α)
  left_inv := fun ⟨j, α⟩ ↦ by
    ext
    · dsimp only
      have hdiv := Nat.div_add_mod j.val k
      nlinarith
    · rfl
  right_inv := fun ⟨i, ⟨b, α⟩⟩ ↦ by
    have hi := i.isLt; have hb := b.isLt
    have hmod : (b.val * k + i.val) % k = i.val := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hi]
    have hdiv : (b.val * k + i.val) / k = b.val := by
      have hk : 0 < k := by omega
      rw [mul_comm b.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero]
    ext <;> simp [hmod, hdiv]

/-- **Exact Fourier $2d \times 2d$ aliasing Loewner equivalence (`\eqref{rela}` $\leftrightarrow$
`\eqref{eqn:after_commutativity}`, lines 540–591)**: for `k ≥ 1` and `p` satisfying Condition `(i)`,
$I_{2kd} - P (P^H P)^{-1} P^H \le \gamma \mathcal{A}_{2k}(\mathbf{f})$ (where
$P = \mathrm{circulantProjector}\,k\,p$) holds if and only if for every $i \in \{0, \dots, k-1\}$,
`aliasingProjectorResidual p (fourierGridPoint (2 * k) ⟨i.val, _⟩) ≤
(γ : ℂ) • aliasingBlockDiag f (fourierGridPoint (2 * k) ⟨i.val, _⟩)`. -/
theorem loewner_circulantProjector_iff_aliasingProjectorResidual (k : ℕ) [NeZero k] {d : ℕ}
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : SatisfiesSymbolConditionI p) (γ : ℝ) :
    let P := circulantProjector k p
    1 - P * (Pᴴ * P)⁻¹ * Pᴴ ≤ ((γ : ℝ) : ℂ) • blockCirculant (2 * k) f ↔
      ∀ i : Fin k, aliasingProjectorResidual p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) ≤
        ((γ : ℝ) : ℂ) • aliasingBlockDiag f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) := by
  intro P
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne k)⟩
  let U₂ : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ := unitaryDFT1D (2 * k) ⊗ₖ 1
  let U₁ : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ := unitaryDFT1D k ⊗ₖ 1
  let B : Matrix (Fin (2 * k) × Fin d) (Fin k × Fin d) ℂ := U₂ᴴ * P * U₁
  have hU₂_mul : U₂ * U₂ᴴ = 1 := unitaryDFT1D_kronecker_one_mul_conjTranspose (2 * k) d
  have hU₂_adj_mul : U₂ᴴ * U₂ = 1 := conjTranspose_mul_unitaryDFT1D_kronecker_one (2 * k) d
  have hU₁_mul : U₁ * U₁ᴴ = 1 := unitaryDFT1D_kronecker_one_mul_conjTranspose k d
  have hU₁_adj_mul : U₁ᴴ * U₁ = 1 := conjTranspose_mul_unitaryDFT1D_kronecker_one k d
  have hB_eq : B = of fun (j, α) (i, β) ↦ if j.val % k = i.val then
      ((Real.sqrt 2 : ℂ)⁻¹ • p (fourierGridPoint (2 * k) j)) α β else 0 := by
    dsimp only [B, U₂, U₁, P]
    rw [conjTranspose_kronecker, conjTranspose_one]
    exact fourier_conj_circulantProjector k p
  have hGram_diag : U₁ᴴ * (Pᴴ * P) * U₁ =
      blockDiagGrid k (fun θ ↦ (2⁻¹ : ℂ) • symbolGram p (θ / 2)) := by
    rw [conjTranspose_circulantProjector_mul_self, blockCirculant_def]
    have hassoc : U₁ᴴ * ((unitaryDFT1D k ⊗ₖ 1) * blockDiagGrid k (coarseSymbol 1 p) *
          ((unitaryDFT1D k)ᴴ ⊗ₖ 1)) * U₁ =
        (U₁ᴴ * U₁) * blockDiagGrid k (coarseSymbol 1 p) * (U₁ᴴ * U₁) := by
      simp only [U₁, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    rw [hassoc, hU₁_adj_mul, Matrix.one_mul, Matrix.mul_one]
    ext ⟨i₁, α⟩ ⟨i₂, β⟩
    by_cases hi : i₁ = i₂
    · subst hi; simp [coarseSymbol_apply, symbolGram_def]; ring
    · simp [hi]
  have hGram_inv : U₁ᴴ * (Pᴴ * P)⁻¹ * U₁ =
      blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹) := by
    have hp_all := (satisfiesSymbolConditionI_iff p).mp hp
    have hdet_gram : ∀ i : Fin k, IsUnit (symbolGram p (fourierGridPoint k i / 2)).det := fun i ↦
      (symbolGram p _).isUnit_iff_isUnit_det.mp (hp_all _).isUnit
    have hdet_P : IsUnit (Pᴴ * P).det :=
      (Pᴴ * P).isUnit_iff_isUnit_det.mp
        (PosDef.conjTranspose_mul_self P (hp.injective_circulantProjector k)).isUnit
    refine (Matrix.inv_eq_right_inv (A := U₁ᴴ * (Pᴴ * P) * U₁) ?_).symm.trans ?_
    · calc (U₁ᴴ * (Pᴴ * P) * U₁) * (U₁ᴴ * (Pᴴ * P)⁻¹ * U₁)
          = U₁ᴴ * ((Pᴴ * P) * (U₁ * U₁ᴴ) * (Pᴴ * P)⁻¹) * U₁ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hU₁_mul, Matrix.mul_one, mul_nonsing_inv _ hdet_P, Matrix.mul_one, hU₁_adj_mul]
    · refine Matrix.inv_eq_right_inv ?_
      rw [hGram_diag]
      ext ⟨i₁, α⟩ ⟨i₂, β⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hi : i₁ = i₂
      · subst hi; rw [Finset.sum_eq_single i₁]
        · have hprod : ((2⁻¹ : ℂ) • symbolGram p (fourierGridPoint k i₁ / 2)) *
              ((2 : ℂ) • (symbolGram p (fourierGridPoint k i₁ / 2))⁻¹) = 1 := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ),
              one_smul, mul_nonsing_inv _ (hdet_gram i₁)]
          have h1 := congr_fun (congr_fun hprod α) β
          simpa [Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using h1
        · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm.symm]
        · intro habs; exact absurd (Finset.mem_univ i₁) habs
      · simp only [Matrix.one_apply, Prod.mk.injEq, hi, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        by_cases hm : i₁ = m
        · subst hm; simp [hi]
        · simp [hm]
  have hFourier_proj : U₂ᴴ * (1 - P * (Pᴴ * P)⁻¹ * Pᴴ) * U₂ =
      1 - B * blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹) * Bᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU₂_adj_mul]
    congr 1
    have hP_B : U₂ᴴ * P = B * U₁ᴴ := by
      dsimp only [B]; simp only [Matrix.mul_assoc, hU₁_mul, Matrix.mul_one]
    have hPH_B : Pᴴ * U₂ = U₁ * Bᴴ := by
      have := congrArg Matrix.conjTranspose hP_B
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using this
    calc U₂ᴴ * (P * (Pᴴ * P)⁻¹ * Pᴴ) * U₂
        = (U₂ᴴ * P) * (Pᴴ * P)⁻¹ * (Pᴴ * U₂) := by simp only [Matrix.mul_assoc]
      _ = B * (U₁ᴴ * (Pᴴ * P)⁻¹ * U₁) * Bᴴ := by rw [hP_B, hPH_B]; simp only [Matrix.mul_assoc]
      _ = B * blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹) * Bᴴ := by
            rw [hGram_inv]
  have hFourier_A : U₂ᴴ * (((γ : ℝ) : ℂ) • blockCirculant (2 * k) f) * U₂ =
      ((γ : ℝ) : ℂ) • blockDiagGrid (2 * k) f := by
    rw [Matrix.mul_smul, Matrix.smul_mul, blockCirculant_def]
    have hassoc : U₂ᴴ * ((unitaryDFT1D (2 * k) ⊗ₖ 1) * blockDiagGrid (2 * k) f *
          ((unitaryDFT1D (2 * k))ᴴ ⊗ₖ 1)) * U₂ =
        (U₂ᴴ * U₂) * blockDiagGrid (2 * k) f * (U₂ᴴ * U₂) := by
      simp only [U₂, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    rw [hassoc, hU₂_adj_mul, Matrix.one_mul, Matrix.mul_one]
  have hU₂_loewner : ∀ X Y : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ,
      X ≤ Y ↔ U₂ᴴ * X * U₂ ≤ U₂ᴴ * Y * U₂ := fun X Y ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [Matrix.le_iff] at h ⊢
      rw [show U₂ᴴ * Y * U₂ - U₂ᴴ * X * U₂ = U₂ᴴ * (Y - X) * U₂ by
        rw [Matrix.mul_sub, Matrix.sub_mul]]
      exact h.conjTranspose_mul_mul_same U₂
    · rw [Matrix.le_iff] at h ⊢
      have h2 := h.conjTranspose_mul_mul_same U₂ᴴ
      rw [conjTranspose_conjTranspose, show U₂ * (U₂ᴴ * Y * U₂ - U₂ᴴ * X * U₂) * U₂ᴴ =
        (U₂ * U₂ᴴ) * (Y - X) * (U₂ * U₂ᴴ) by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
        hU₂_mul, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2
  rw [hU₂_loewner, hFourier_proj, hFourier_A]
  let σ := aliasingPermEquiv k d
  let Lmat := 1 - B * blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹) * Bᴴ
  let Rmat := ((γ : ℝ) : ℂ) • blockDiagGrid (2 * k) f
  have hL_perm : ∀ i₁ i₂ : Fin k, ∀ u₁ u₂ : Fin 2 × Fin d,
      Lmat (σ.symm (i₁, u₁)) (σ.symm (i₂, u₂)) =
        if i₁ = i₂ then
          aliasingProjectorResidual p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) u₁ u₂
        else 0 := by
    intro i₁ i₂ ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
    have hσ_mod : ∀ (i : Fin k) (b : Fin 2) (α : Fin d), (σ.symm (i, (b, α))).1.val % k = i.val :=
      fun i b _ ↦ by dsimp [σ, aliasingPermEquiv]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt i.isLt]
    have hσ_snd : ∀ (i : Fin k) (b : Fin 2) (α : Fin d), (σ.symm (i, (b, α))).2 = α :=
      fun _ _ _ ↦ rfl
    have hσ_grid : ∀ (i : Fin k) (b : Fin 2) (α : Fin d),
        fourierGridPoint (2 * k) (σ.symm (i, (b, α))).1 =
          if b = 0 then fourierGridPoint (2 * k) ⟨i.val, by omega⟩
          else fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi := by
      intro i b α
      fin_cases b
      · simp [σ, aliasingPermEquiv]
      · change fourierGridPoint (2 * k) (σ.symm (i, (1, α))).1 =
          fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi
        have h1 : (1 : Fin 2).val * k + i.val = i.val + k := by simp; ring
        have hpi : fourierGridPoint (2 * k) (σ.symm (i, (1, α))).1 =
            fourierGridPoint (2 * k) ⟨i.val + k, by have := i.isLt; omega⟩ := by
          congr 1; exact Fin.ext (by dsimp [σ, aliasingPermEquiv]; exact h1)
        exact hpi.trans (fourierGridPoint_add_half i)
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ) * star ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
      rw [← h2, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_inv_cancel₀ hne]
    dsimp only [Lmat]
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte]
      have h1_eq : (if σ.symm (i₁, (b₁, α₁)) = σ.symm (i₁, (b₂, α₂)) then (1 : ℂ) else 0) =
          if (b₁, α₁) = (b₂, α₂) then 1 else 0 := by simp [σ.symm.injective.eq_iff]
      rw [h1_eq, aliasingProjectorResidual_def, Matrix.sub_apply, Matrix.one_apply]
      congr 1
      rw [Finset.sum_eq_single i₁]
      · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
        have hcol : ∀ γ₂ : Fin d,
            (∑ m : Fin k, ∑ γ₁ : Fin d,
              B (σ.symm (i₁, (b₁, α₁))) (m, γ₁) *
                blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹) (m, γ₁) (i₁, γ₂)) =
            ∑ γ₁ : Fin d,
              B (σ.symm (i₁, (b₁, α₁))) (i₁, γ₁) *
                blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹)
                  (i₁, γ₁) (i₁, γ₂) := fun γ₂ ↦ by
          rw [Finset.sum_eq_single i₁]
          · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagGrid_apply, hm]
          · intro habs; exact absurd (Finset.mem_univ i₁) habs
        simp_rw [hcol]
        simp only [hB_eq, of_apply, hσ_mod, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
          blockDiagGrid_apply, fourierGridPoint_div_two i₁, conjTranspose_apply, star_mul,
          hσ_grid, hσ_snd, aliasingBlockCol_apply]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        by_cases hb₁ : b₁ = 0 <;> by_cases hb₂ : b₂ = 0 <;> simp only [hb₁, hb₂, ↓reduceIte]
        · linear_combination p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) α₁ γ₁ *
            (symbolGram p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩))⁻¹ γ₁ γ₂ *
            star (p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) α₂ γ₂) * hsq2
        · linear_combination p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) α₁ γ₁ *
            (symbolGram p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩))⁻¹ γ₁ γ₂ *
            star (p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩ + Real.pi) α₂ γ₂) * hsq2
        · linear_combination p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩ + Real.pi) α₁ γ₁ *
            (symbolGram p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩))⁻¹ γ₁ γ₂ *
            star (p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩) α₂ γ₂) * hsq2
        · linear_combination p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩ + Real.pi) α₁ γ₁ *
            (symbolGram p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩))⁻¹ γ₁ γ₂ *
            star (p (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩ + Real.pi) α₂ γ₂) * hsq2
      · intro m _ hm
        refine Finset.sum_eq_zero fun γ₂ _ ↦ ?_
        have hm' : i₁.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
        have hBm : Bᴴ (m, γ₂) (σ.symm (i₁, (b₂, α₂))) = 0 := by
          simp [conjTranspose_apply, hB_eq, hσ_mod, hm']
        rw [hBm, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ i₁) habs
    · have hne : σ.symm (i₁, (b₁, α₁)) ≠ σ.symm (i₂, (b₂, α₂)) :=
        fun h ↦ hi (Prod.mk.inj (σ.symm.injective h)).1
      simp only [hi, hne, ↓reduceIte, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun γ₂ _ ↦ ?_
      by_cases hm : m = i₂
      · subst hm
        have hleft : (B * blockDiagGrid k (fun θ ↦ (2 : ℂ) • (symbolGram p (θ / 2))⁻¹))
            (σ.symm (i₁, (b₁, α₁))) (m, γ₂) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun γ₁ _ ↦ ?_
          by_cases hm' : m' = m
          · subst hm'
            have hi' : i₁.val ≠ m'.val := fun h ↦ hi (Fin.ext h)
            simp [hB_eq, hσ_mod, hi']
          · simp [blockDiagGrid_apply, hm']
        rw [hleft, zero_mul]
      · have hm' : i₂.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
        have hright : Bᴴ (m, γ₂) (σ.symm (i₂, (b₂, α₂))) = 0 := by
          simp [conjTranspose_apply, hB_eq, hσ_mod, hm']
        rw [hright, mul_zero]
  have hR_perm : ∀ i₁ i₂ : Fin k, ∀ u₁ u₂ : Fin 2 × Fin d,
      Rmat (σ.symm (i₁, u₁)) (σ.symm (i₂, u₂)) =
        if i₁ = i₂ then
          (((γ : ℝ) : ℂ) • aliasingBlockDiag f (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩)) u₁ u₂
        else 0 := by
    intro i₁ i₂ ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
    dsimp only [Rmat]
    simp only [Matrix.smul_apply, blockDiagGrid_apply, aliasingBlockDiag_apply, smul_eq_mul]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte]
      by_cases hb : b₁ = b₂
      · subst hb
        have heq1 : (σ.symm (i₁, (b₁, α₁))).1 = (σ.symm (i₁, (b₁, α₂))).1 := rfl
        simp only [heq1, ↓reduceIte]
        fin_cases b₁
        · simp [σ, aliasingPermEquiv]
        · have h1 : (1 : Fin 2).val * k + i₁.val = i₁.val + k := by simp; ring
          have hpi : fourierGridPoint (2 * k) (σ.symm (i₁, (1, α₂))).1 =
              fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩ + Real.pi := by
            have hpi' : fourierGridPoint (2 * k) (σ.symm (i₁, (1, α₂))).1 =
                fourierGridPoint (2 * k) ⟨i₁.val + k, by have := i₁.isLt; omega⟩ := by
              congr 1; exact Fin.ext (by dsimp [σ, aliasingPermEquiv]; exact h1)
            exact hpi'.trans (fourierGridPoint_add_half i₁)
          change (γ : ℂ) * f (fourierGridPoint (2 * k) (σ.symm (i₁, (1, α₂))).1) α₁ α₂ =
            (γ : ℂ) * f (fourierGridPoint (2 * k) ⟨i₁.val, by omega⟩ + Real.pi) α₁ α₂
          rw [hpi]
      · have hne1 : (σ.symm (i₁, (b₁, α₁))).1 ≠ (σ.symm (i₁, (b₂, α₂))).1 := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [σ, aliasingPermEquiv] at hv
          have := i₁.isLt; have := b₁.isLt; have := b₂.isLt
          exact hb (Fin.ext (by nlinarith))
        simp [hb, hne1]
    · have hne1 : (σ.symm (i₁, (b₁, α₁))).1 ≠ (σ.symm (i₂, (b₂, α₂))).1 := fun h ↦ hi <| by
        have hv := congrArg Fin.val h
        dsimp [σ, aliasingPermEquiv] at hv
        have hmod := congrArg (· % k) hv
        rw [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt i₁.isLt,
          Nat.mod_eq_of_lt i₂.isLt] at hmod
        exact Fin.ext hmod
      simp [hi, hne1]
  change Lmat ≤ Rmat ↔ _
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hDiff_herm : (Rmat - Lmat).IsHermitian ↔
      ∀ i : Fin k, (((γ : ℝ) : ℂ) • aliasingBlockDiag f
        (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) -
        aliasingProjectorResidual p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)).IsHermitian := by
    refine ⟨fun hH i ↦ ?_, fun hH ↦ ?_⟩
    · ext u₁ u₂
      have h1 := congr_fun (congr_fun hH.eq (σ.symm (i, u₁))) (σ.symm (i, u₂))
      simpa [conjTranspose_apply, Matrix.sub_apply, hL_perm, hR_perm] using h1
    · ext p₁ p₂
      obtain ⟨⟨i₁, u₁⟩, rfl⟩ := σ.symm.surjective p₁
      obtain ⟨⟨i₂, u₂⟩, rfl⟩ := σ.symm.surjective p₂
      simp only [conjTranspose_apply, Matrix.sub_apply, hL_perm, hR_perm]
      by_cases hi : i₁ = i₂
      · subst hi; simp only [↓reduceIte]
        have h1 := congr_fun (congr_fun (hH i₁).eq u₁) u₂
        simpa [conjTranspose_apply, Matrix.sub_apply] using h1
      · simp [hi, Ne.symm hi]
  have hquad_decomp : ∀ x : Fin (2 * k) × Fin d → ℂ,
      star x ⬝ᵥ ((Rmat - Lmat) *ᵥ x) =
        ∑ i : Fin k, star (fun u ↦ x (σ.symm (i, u))) ⬝ᵥ
          ((((γ : ℝ) : ℂ) • aliasingBlockDiag f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) -
            aliasingProjectorResidual p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)) *ᵥ
            fun u ↦ x (σ.symm (i, u))) := fun x ↦ by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [← Equiv.sum_comp σ.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp σ.symm, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      simp [Matrix.sub_apply, hL_perm, hR_perm]
    · intro i₂ _ hi₂
      exact Finset.sum_eq_zero fun u₂ _ ↦ by simp [Matrix.sub_apply, hL_perm, hR_perm, hi₂.symm]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  refine ⟨fun ⟨hH, hnn⟩ i ↦ ?_, fun hall ↦ ?_⟩
  · rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨hDiff_herm.mp hH i, fun w ↦ ?_⟩
    let x : Fin (2 * k) × Fin d → ℂ := fun q ↦ if (σ q).1 = i then w (σ q).2 else 0
    have hx := hnn x
    rw [hquad_decomp, Finset.sum_eq_single i] at hx
    · simpa [x] using hx
    · intro j _ hj
      have hxj : (fun u ↦ x (σ.symm (j, u))) = 0 := by ext u; simp [x, hj]
      rw [hxj, star_zero, zero_dotProduct]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  · refine ⟨hDiff_herm.mpr fun i ↦ (Matrix.le_iff.mp (hall i)).isHermitian, fun x ↦ ?_⟩
    rw [hquad_decomp]
    exact Finset.sum_nonneg fun i _ ↦
      (posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp (hall i))).2 _

/-- **Least-squares implication `\eqref{condW}` $\leftarrow$ `\eqref{rela}` (lines 520–543) &
density away from $\Omega(\theta_0) + 2\pi\mathbb{Z}$ (lines 592–611)**: if `f` is continuous and
pointwise PSD, `p` is continuous and satisfies Condition `(i)`, and
`aliasingProjectorResidual p θ ≤ (γ : ℂ) • aliasingBlockDiag f θ` holds for all `θ` with
`∀ m : ℤ, θ ≠ θ₀ + m * π`, then it holds for **all** `θ ∈ ℝ`, and consequently
`SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ` holds for **all**
`k ≥ 1` (even when $\theta_0$ coincides with a grid point!). -/
theorem satisfiesApproxProperty_circulantProjector_of_aliasing_away {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hf_cont : Continuous f)
    (hf_psd : ∀ θ, (f θ).PosSemidef) (hp_cont : Continuous p)
    (hp : SatisfiesSymbolConditionI p) {θ₀ γ : ℝ} (hγ : 0 < γ)
    (haway : ∀ θ : ℝ, (∀ m : ℤ, θ ≠ θ₀ + (m : ℝ) * Real.pi) →
      aliasingProjectorResidual p θ ≤ ((γ : ℝ) : ℂ) • aliasingBlockDiag f θ) :
    (∀ θ : ℝ, aliasingProjectorResidual p θ ≤ ((γ : ℝ) : ℂ) • aliasingBlockDiag f θ) ∧
      ∀ k : ℕ, [NeZero k] →
        SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ := by
  have hall_θ : ∀ θ : ℝ,
      aliasingProjectorResidual p θ ≤ ((γ : ℝ) : ℂ) • aliasingBlockDiag f θ := fun θ ↦ by
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    have hD_herm : (((γ : ℝ) : ℂ) • aliasingBlockDiag f θ -
        aliasingProjectorResidual p θ).IsHermitian := by
      have hf_diag_herm : (aliasingBlockDiag f θ).IsHermitian := by
        ext ⟨b₁, α⟩ ⟨b₂, β⟩
        by_cases hb : b₁ = b₂
        · subst hb
          fin_cases b₁ <;>
            simpa [conjTranspose_apply] using congr_fun (congr_fun (hf_psd _).isHermitian.eq α) β
        · simp [conjTranspose_apply, hb, Ne.symm hb]
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hf_diag_herm.eq, (isHermitian_aliasingProjectorResidual p θ).eq]
    refine ⟨hD_herm, fun w ↦ RCLike.nonneg_iff.mpr ⟨?_, hD_herm.im_star_dotProduct_mulVec_self w⟩⟩
    by_cases hhit : ∃ m₀ : ℤ, θ = θ₀ + (m₀ : ℝ) * Real.pi
    · rcases hhit with ⟨m₀, rfl⟩
      let seq : ℕ → ℝ := fun n ↦ θ₀ + (m₀ : ℝ) * Real.pi + Real.pi / ((n : ℝ) + 2)
      have hseq_avoid : ∀ n : ℕ, ∀ m : ℤ, seq n ≠ θ₀ + (m : ℝ) * Real.pi := fun n m heq ↦ by
        have hpi_pos := Real.pi_pos
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv : ((m - m₀ : ℤ) : ℝ) = 1 / ((n : ℝ) + 2) := by
          have h1 : ((m : ℝ) - (m₀ : ℝ)) * Real.pi = Real.pi / ((n : ℝ) + 2) := by
            dsimp only [seq] at heq; linarith
          push_cast; field_simp [hpi_pos.ne'] at h1 ⊢; linarith
        have hgt0 : (0 : ℝ) < ((m - m₀ : ℤ) : ℝ) := by rw [hdiv]; positivity
        have hlt1 : ((m - m₀ : ℤ) : ℝ) < 1 := by
          rw [hdiv, div_lt_one hn_pos]; linarith
        have hm_pos : 0 < m - m₀ := Int.cast_pos.mp hgt0
        have hm_ge1 : (1 : ℝ) ≤ ((m - m₀ : ℤ) : ℝ) := by exact_mod_cast hm_pos
        linarith
      have hseq_tend : Tendsto seq atTop (𝓝 (θ₀ + (m₀ : ℝ) * Real.pi)) := by
        have h0 : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0
      have hcol_cont : Continuous (aliasingBlockCol p) := by
        refine continuous_matrix fun ⟨b, α⟩ β ↦ ?_
        fin_cases b
        · simpa using hp_cont.matrix_elem α β
        · simpa using (hp_cont.comp (continuous_id.add continuous_const)).matrix_elem α β
      have hp_all := (satisfiesSymbolConditionI_iff p).mp hp
      have hgram_cont : Continuous (symbolGram p) := by
        rw [show symbolGram p = fun t ↦ (p t)ᴴ * p t + (p (t + Real.pi))ᴴ * p (t + Real.pi) from
          funext (symbolGram_def p)]
        exact (hp_cont.matrix_conjTranspose.matrix_mul hp_cont).add
          ((hp_cont.comp (continuous_id.add continuous_const)).matrix_conjTranspose.matrix_mul
            (hp_cont.comp (continuous_id.add continuous_const)))
      have hinv_cont : Continuous fun t ↦ (symbolGram p t)⁻¹ := by
        rw [continuous_iff_continuousAt]; intro t
        exact hgram_cont.continuousAt.matrix_inv
          (isUnit_iff_ne_zero.mp ((symbolGram p t).isUnit_iff_isUnit_det.mp (hp_all t).isUnit))
      have hL_cont : Continuous (aliasingProjectorResidual p) := by
        rw [show aliasingProjectorResidual p =
          fun t ↦ 1 - aliasingBlockCol p t * (symbolGram p t)⁻¹ * (aliasingBlockCol p t)ᴴ from
          funext (aliasingProjectorResidual_def p)]
        exact continuous_const.sub
          ((hcol_cont.matrix_mul hinv_cont).matrix_mul hcol_cont.matrix_conjTranspose)
      have hF_cont : Continuous (aliasingBlockDiag f) := by
        refine continuous_matrix fun ⟨b₁, α⟩ ⟨b₂, β⟩ ↦ ?_
        by_cases hb : b₁ = b₂
        · subst hb; fin_cases b₁
          · simpa using hf_cont.matrix_elem α β
          · simpa using (hf_cont.comp (continuous_id.add continuous_const)).matrix_elem α β
        · simp only [aliasingBlockDiag_apply, hb, ↓reduceIte]; exact continuous_const
      let D : ℝ → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
        fun t ↦ ((γ : ℝ) : ℂ) • aliasingBlockDiag f t - aliasingProjectorResidual p t
      have hD_cont : Continuous fun t ↦ RCLike.re (star w ⬝ᵥ (D t *ᵥ w)) := by
        have hmat_cont : Continuous D :=
          (hF_cont.const_smul ((γ : ℝ) : ℂ)).sub hL_cont
        refine Complex.continuous_re.comp ?_
        simp only [dotProduct, mulVec]
        exact continuous_finsetSum _ fun u₁ _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun u₂ _ ↦
            (hmat_cont.matrix_elem u₁ u₂).mul continuous_const)
      exact ge_of_tendsto (hD_cont.continuousAt.tendsto.comp hseq_tend)
        (Eventually.of_forall fun n ↦
          (Matrix.le_iff.mp (haway (seq n) (hseq_avoid n))).re_dotProduct_nonneg w)
    · push Not at hhit
      exact (Matrix.le_iff.mp (haway θ hhit)).re_dotProduct_nonneg w
  refine ⟨hall_θ, fun k _ ↦ ⟨hγ, fun x ↦ ?_⟩⟩
  let P := circulantProjector k p
  have hlo : 1 - P * (Pᴴ * P)⁻¹ * Pᴴ ≤ ((γ : ℝ) : ℂ) • blockCirculant (2 * k) f :=
    (loewner_circulantProjector_iff_aliasingProjectorResidual k f hp γ).mpr fun i ↦ hall_θ _
  let y : Fin k × Fin d → ℂ := (Pᴴ * P)⁻¹ *ᵥ (Pᴴ *ᵥ x)
  refine ⟨y, ?_⟩
  set G : Matrix (Fin (2 * k) × Fin d) (Fin (2 * k) × Fin d) ℂ := 1 - P * (Pᴴ * P)⁻¹ * Pᴴ
  have hGx : x - P *ᵥ y = G *ᵥ x := by
    dsimp only [G, y]; simp only [sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hG_herm : G.IsHermitian := by
    have hGP_pd := PosDef.conjTranspose_mul_self P (hp.injective_circulantProjector k)
    rw [IsHermitian]; dsimp only [G]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hGP_pd.isHermitian.eq,
      Matrix.mul_assoc]
  have hG_idem : G * G = G := by
    have hGP_det := (Pᴴ * P).isUnit_iff_isUnit_det.mp
      (PosDef.conjTranspose_mul_self P (hp.injective_circulantProjector k)).isUnit
    have hmid : (P * (Pᴴ * P)⁻¹ * Pᴴ) * (P * (Pᴴ * P)⁻¹ * Pᴴ) = P * (Pᴴ * P)⁻¹ * Pᴴ := by
      calc (P * (Pᴴ * P)⁻¹ * Pᴴ) * (P * (Pᴴ * P)⁻¹ * Pᴴ)
          = P * ((Pᴴ * P)⁻¹ * (Pᴴ * P)) * (Pᴴ * P)⁻¹ * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = P * (Pᴴ * P)⁻¹ * Pᴴ := by rw [nonsing_inv_mul _ hGP_det, Matrix.mul_one]
    dsimp only [G]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hmid, sub_self, sub_zero]
  have hnorm_G : ‖WithLp.toLp 2 (G *ᵥ x)‖ ^ 2 = RCLike.re (star x ⬝ᵥ (G *ᵥ x)) := by
    have h1 := hermitianNormSq_one (I := Fin (2 * k) × Fin d) (𝕜 := ℂ) (G *ᵥ x)
    rw [hermitianNormSq_def, one_mulVec, star_mulVec, hG_herm.eq, ← dotProduct_mulVec,
      mulVec_mulVec, hG_idem] at h1
    exact h1.symm
  have hquad := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg x
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, map_sub] at hquad
  change 0 ≤ (((γ : ℝ) : ℂ) * (star x ⬝ᵥ (blockCirculant (2 * k) f *ᵥ x))).re -
    RCLike.re (star x ⬝ᵥ (G *ᵥ x)) at hquad
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hquad
  rw [hGx, hnorm_G, hermitianNormSq_def]
  exact sub_nonneg.mp hquad

end AliasingBlockReduction

end Papers.arxiv_2101_06434
