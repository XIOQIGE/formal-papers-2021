module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Budroni, Igor Semaev, "New
   Public-Key Crypto-System EHT", arXiv:2103.01147, https://arxiv.org/abs/2103.01147. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Core Definitions and Algebraic Decryption for EHT (`arXiv:2103.01147`)

This module formalizes the foundational definitions and algebraic decryption identities of the
EHT public-key cryptosystem from Alessandro Budroni and Igor Semaev, *New Public-Key
Crypto-System EHT* (`arXiv:2103.01147`, Sections 2, 4.1–4.7, and 4.10).

## Main definitions

* `discreteGaussianPMF`, `discreteGaussianLaw`: the discrete normal distribution `p_σ[a]` on `ℤ`
  from Section 2 (`main.tex:52`, eq. `(2)`), reusing `TauCeti.Probability.discreteGaussianMeasure`.
* `truncatedDiscreteGaussian`: the modular distribution `P_σ` on `ZMod q` supported on centered
  residues `|a| ≤ (q - 1) / 2` (`main.tex:55`).
* `blockDiagT`: the `kn × n` block-column matrix `T` of Section 4.2 (`main.tex:77-90`).
* `EHTPrivateKey`: the private-key triple `(B, T, C)` with invertibility, row-norm, and
  dot-product bounds (`main.tex:71-101`).
* `EHTPrivateKey.publicKey`, `encrypt`, `EHTPrivateKey.decryptPreprocess`: public key
  `A ≡ C⁻¹ T B (mod q)`, encryption `y ≡ A x - e (mod q)`, and preprocessing `z = C y`
  (`main.tex:172-188`).
* `logLikelihoodStat`, `contNormalLogTerm`, `contLogLikelihoodStat`, `ballRadiusSq`: the
  statistical decryption test `S_i(a) > 0` and its continuous normal ball radius `δ²`
  (`main.tex:191-207`, eqs. `(3)`–`(5)`).
* `variantT`: the lower-block-triangular variant of `T` from Section 4.10 (`main.tex:238-254`).

## Main results

* `discreteGaussianPMF_eq`: exact agreement of `discreteGaussianPMF` with eq. `(2)`.
* `EHTPrivateKey.decryptPreprocess_eq`, `EHTPrivateKey.decrypt_coord_eq`,
  `EHTPrivateKey.decrypt_candidate_residual`: algebraic decryption and residual identities.
* `EHTPrivateKey.zero_noise_exact_recovery`: exact plaintext recovery in the noiseless regime.
* `contNormalLogTerm_eq`, `contLogLikelihoodStat_pos_iff_ball`: exact equivalence between the
  continuous normal log-likelihood test `S_i(a) > 0` and the `k`-dimensional ball test
  `∑ x_j² < δ²` (`main.tex:201-207`).
* `variant_decrypt_coord_eq`: sequential peeling identity for the lower-block-triangular variant.
* `ehtPrivateKey_nonvacuous`: concrete non-degenerate private key witness (`n = 2, k = 2, q = 17`).
-/

public section

namespace Papers.arxiv_2103_01147

open scoped BigOperators Matrix NNReal
open Matrix MeasureTheory ProbabilityTheory

/-! ### Section 2: Discrete Normal Distribution -/

/-- Discrete normal (Gaussian) probability mass function `p_σ[a]` on `ℤ` with mean `0` and
parameter `σ` (`main.tex:51-53`, eq. `(2)`), reusing `TauCeti`'s discrete Gaussian weight. -/
noncomputable abbrev discreteGaussianPMF (σ : ℝ) (a : ℤ) : ℝ :=
  TauCeti.Probability.discreteGaussianWeightReal 0 σ a

/-- Discrete normal probability measure on `ℤ` (`main.tex:51-53`), reusing
`TauCeti.Probability.discreteGaussianMeasure`. -/
noncomputable abbrev discreteGaussianLaw (σ : ℝ) : Measure ℤ :=
  TauCeti.Probability.discreteGaussianMeasure 0 σ

/-- Equation `(2)` (`main.tex:52`): `p_σ[a] = exp(-a² / (2 σ²)) / ∑_{b ∈ ℤ} exp(-b² / (2 σ²))`. -/
theorem discreteGaussianPMF_eq (σ : ℝ) (a : ℤ) :
    discreteGaussianPMF σ a =
      Real.exp (-(a : ℝ) ^ 2 / (2 * σ ^ 2)) /
        ∑' b : ℤ, Real.exp (-(b : ℝ) ^ 2 / (2 * σ ^ 2)) := by
  rw [discreteGaussianPMF, TauCeti.Probability.discreteGaussianWeightReal_def,
    Real.gaussianLatticeSum_def]
  simp

/-- Positivity of the discrete normal probability mass function for `σ ≠ 0`. -/
theorem discreteGaussianPMF_pos {σ : ℝ} (hσ : σ ≠ 0) (a : ℤ) :
    0 < discreteGaussianPMF σ a :=
  TauCeti.Probability.discreteGaussianWeightReal_pos 0 hσ a

/-- The discrete normal weights over `ℤ` sum to `1` for `σ ≠ 0`. -/
theorem hasSum_discreteGaussianPMF {σ : ℝ} (hσ : σ ≠ 0) :
    HasSum (discreteGaussianPMF σ) 1 :=
  TauCeti.Probability.hasSum_discreteGaussianWeightReal 0 hσ

/-- The truncated modular discrete Gaussian distribution `P_σ` on `ZMod q` (`main.tex:55`),
defined by restricting `p_σ` to centered residues `ZMod.valMinAbs` (which lie in
`[-(q - 1)/2, (q - 1)/2]` for odd `q`) and normalizing over `ZMod q`. -/
noncomputable def truncatedDiscreteGaussian (q : ℕ) [NeZero q] (σ : ℝ) (a : ZMod q) : ℝ :=
  discreteGaussianPMF σ a.valMinAbs / ∑ b : ZMod q, discreteGaussianPMF σ b.valMinAbs

/-- Positivity of `truncatedDiscreteGaussian` for `σ ≠ 0`. -/
theorem truncatedDiscreteGaussian_pos {q : ℕ} [NeZero q] {σ : ℝ} (hσ : σ ≠ 0) (a : ZMod q) :
    0 < truncatedDiscreteGaussian q σ a := by
  unfold truncatedDiscreteGaussian
  apply div_pos (discreteGaussianPMF_pos hσ a.valMinAbs)
  exact Finset.sum_pos (fun b _ ↦ discreteGaussianPMF_pos hσ b.valMinAbs) Finset.univ_nonempty

/-- Normalization: `truncatedDiscreteGaussian q σ` sums to `1` over `ZMod q` for `σ ≠ 0`. -/
theorem sum_truncatedDiscreteGaussian {q : ℕ} [NeZero q] {σ : ℝ} (hσ : σ ≠ 0) :
    ∑ a : ZMod q, truncatedDiscreteGaussian q σ a = 1 := by
  unfold truncatedDiscreteGaussian
  rw [← Finset.sum_div]
  have hpos : 0 < ∑ b : ZMod q, discreteGaussianPMF σ b.valMinAbs :=
    Finset.sum_pos (fun b _ ↦ discreteGaussianPMF_pos hσ b.valMinAbs) Finset.univ_nonempty
  exact div_self hpos.ne'

/-! ### Section 4.2: Block-Column Matrix `T` and EHT Private Key -/

/-- The `kn × n` block-column matrix `T` from Section 4.2 (`main.tex:77-90`), indexed on rows by
`Fin n × Fin k` (where `(i, j)` corresponds to row `j + k (i - 1)` in 1-based notation). Entry
`((i, j), i')` is `t i j` when `i = i'` and `0` otherwise. -/
def blockDiagT {n k : ℕ} {R : Type*} [Zero R] (t : Fin n → Fin k → R) :
    Matrix (Fin n × Fin k) (Fin n) R :=
  Matrix.of fun p i' ↦ if p.1 = i' then t p.1 p.2 else 0

@[simp]
theorem blockDiagT_apply_same {n k : ℕ} {R : Type*} [Zero R]
    (t : Fin n → Fin k → R) (i : Fin n) (j : Fin k) :
    blockDiagT t (i, j) i = t i j := by
  simp [blockDiagT]

@[simp]
theorem blockDiagT_apply_ne {n k : ℕ} {R : Type*} [Zero R]
    (t : Fin n → Fin k → R) {i i' : Fin n} (h : i ≠ i') (j : Fin k) :
    blockDiagT t (i, j) i' = 0 := by
  simp [blockDiagT, h]

/-- Mapping a ring homomorphism over `blockDiagT` commutes with construction. -/
theorem blockDiagT_map {n k : ℕ} {R S : Type*} [Zero R] [Zero S]
    (f : R → S) (hf : f 0 = 0) (t : Fin n → Fin k → R) :
    (blockDiagT t).map f = blockDiagT (fun i j ↦ f (t i j)) := by
  ext ⟨i, j⟩ i'
  by_cases h : i = i' <;> simp [blockDiagT, h, hf]

/-- Matrix-vector multiplication `(blockDiagT t) *ᵥ b` scales `b i` by `t i j` at `(i, j)`. -/
@[simp]
theorem blockDiagT_mulVec {n k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (t : Fin n → Fin k → R) (b : Fin n → R) (i : Fin n) (j : Fin k) :
    (blockDiagT t *ᵥ b) (i, j) = t i j * b i := by
  simp [Matrix.mulVec, dotProduct, blockDiagT]

/-- Matrix-matrix multiplication `(blockDiagT t) * B` has row `(i, j)` equal to `t i j • B i`. -/
@[simp]
theorem blockDiagT_mul {n k m : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (t : Fin n → Fin k → R) (B : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin k) (c : Fin m) :
    (blockDiagT t * B) (i, j) c = t i j * B i c := by
  simp [Matrix.mul_apply, blockDiagT]

/-- Private key `(B, T, C)` of the EHT cryptosystem (`main.tex:71-101`, Section 4.2):
* `B` is an `n × n` integer matrix invertible modulo `q`,
* `t i j` defines the `kn × n` block-column matrix `T` with entries nonzero modulo `q`,
* `C` is a `kn × kn` integer matrix invertible modulo `q` whose rows have Euclidean norm at most
  `lam` and distinct-row dot products bounded in absolute value by `gam`. -/
@[ext]
structure EHTPrivateKey (n k q : ℕ) [NeZero q] where
  /-- Integer `n × n` matrix `B` invertible modulo `q`. -/
  B : Matrix (Fin n) (Fin n) ℤ
  /-- Nonzero (mod `q`) entries `t_{ji}` (indexed `(i, j)` for chunk `i`, slot `j`) of `T`. -/
  t : Fin n → Fin k → ℤ
  /-- Integer `kn × kn` trapdoor matrix `C` invertible modulo `q`. -/
  C : Matrix (Fin n × Fin k) (Fin n × Fin k) ℤ
  /-- Upper bound `λ > 0` on the Euclidean norm of every row of `C`. -/
  lam : ℝ
  /-- Upper bound `γ ≥ 0` on `|C_u · C_v|` for distinct rows `u ≠ v`. -/
  gam : ℝ
  /-- `B` has full rank `n` (is invertible) modulo `q`. -/
  B_invertible : IsUnit (B.map (Int.castRingHom (ZMod q))).det
  /-- Every entry `t_{ji}` of `T` is nonzero modulo `q`. -/
  t_nonzero : ∀ i j, (t i j : ZMod q) ≠ 0
  /-- `C` is invertible modulo `q`. -/
  C_invertible : IsUnit (C.map (Int.castRingHom (ZMod q))).det
  /-- Positivity of the row-norm parameter `λ`. -/
  lam_pos : 0 < lam
  /-- Nonnegativity of the off-diagonal dot-product bound `γ`. -/
  gam_nonneg : 0 ≤ gam
  /-- Every row of `C` has squared Euclidean norm at most `λ²`. -/
  row_norm_le : ∀ u, ((C u ⬝ᵥ C u : ℤ) : ℝ) ≤ lam ^ 2
  /-- Distinct rows of `C` have dot product at most `γ` in absolute value. -/
  dot_abs_le : ∀ u v, u ≠ v → |((C u ⬝ᵥ C v : ℤ) : ℝ)| ≤ gam

namespace EHTPrivateKey

variable {n k q : ℕ} [NeZero q]

/-- The integer `kn × n` matrix `T` associated with an `EHTPrivateKey`. -/
def T (sk : EHTPrivateKey n k q) : Matrix (Fin n × Fin k) (Fin n) ℤ :=
  blockDiagT sk.t

/-- The reduction of `B` modulo `q`. -/
def BMod (sk : EHTPrivateKey n k q) : Matrix (Fin n) (Fin n) (ZMod q) :=
  sk.B.map (Int.castRingHom (ZMod q))

/-- The reduction of `T` modulo `q`. -/
def TMod (sk : EHTPrivateKey n k q) : Matrix (Fin n × Fin k) (Fin n) (ZMod q) :=
  sk.T.map (Int.castRingHom (ZMod q))

/-- The reduction of `C` modulo `q`. -/
def CMod (sk : EHTPrivateKey n k q) : Matrix (Fin n × Fin k) (Fin n × Fin k) (ZMod q) :=
  sk.C.map (Int.castRingHom (ZMod q))

/-- `TMod` coincides with `blockDiagT` applied to the reduced entries `(t i j : ZMod q)`. -/
theorem TMod_eq_blockDiagT (sk : EHTPrivateKey n k q) :
    sk.TMod = blockDiagT (fun i j ↦ (sk.t i j : ZMod q)) :=
  blockDiagT_map (Int.castRingHom (ZMod q)) (map_zero _) sk.t

/-- `CMod * CMod⁻¹ = 1` over `ZMod q`. -/
theorem CMod_mul_inv (sk : EHTPrivateKey n k q) : sk.CMod * sk.CMod⁻¹ = 1 :=
  Matrix.mul_nonsing_inv sk.CMod sk.C_invertible

/-- `BMod⁻¹ * BMod = 1` over `ZMod q`. -/
theorem BMod_inv_mul (sk : EHTPrivateKey n k q) : sk.BMod⁻¹ * sk.BMod = 1 :=
  Matrix.nonsing_inv_mul sk.BMod sk.B_invertible

/-! ### Sections 4.5–4.7: Public Key, Encryption, and Algebraic Decryption -/

/-- The public key matrix `A ≡ C⁻¹ T B (mod q)` of size `kn × n` (`main.tex:172`). -/
noncomputable def publicKey (sk : EHTPrivateKey n k q) :
    Matrix (Fin n × Fin k) (Fin n) (ZMod q) :=
  sk.CMod⁻¹ * sk.TMod * sk.BMod

/-- Fundamental trapdoor relation `C A ≡ T B (mod q)` (`main.tex:172`, `main.tex:290`). -/
theorem CMod_mul_publicKey (sk : EHTPrivateKey n k q) :
    sk.CMod * sk.publicKey = sk.TMod * sk.BMod := by
  unfold publicKey
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sk.CMod_mul_inv, Matrix.one_mul]

/-- Decryption preprocessing `z = C y (mod q)` (`main.tex:180-182`). -/
def decryptPreprocess (sk : EHTPrivateKey n k q) (y : Fin n × Fin k → ZMod q) :
    Fin n × Fin k → ZMod q :=
  sk.CMod *ᵥ y

end EHTPrivateKey

/-- EHT encryption `y ≡ A x - e (mod q)` (`main.tex:178`). -/
def encrypt {n k q : ℕ} (A : Matrix (Fin n × Fin k) (Fin n) (ZMod q))
    (x : Fin n → ZMod q) (e : Fin n × Fin k → ZMod q) : Fin n × Fin k → ZMod q :=
  A *ᵥ x - e

namespace EHTPrivateKey

variable {n k q : ℕ} [NeZero q]

/-- Decryption preprocessing identity (`main.tex:180`):
for `y = A x - e` and `b = B x`, `z = C y = T b - C e` over `ZMod q`. -/
theorem decryptPreprocess_eq (sk : EHTPrivateKey n k q)
    (x : Fin n → ZMod q) (e : Fin n × Fin k → ZMod q) :
    sk.decryptPreprocess (encrypt sk.publicKey x e) =
      sk.TMod *ᵥ (sk.BMod *ᵥ x) - sk.CMod *ᵥ e := by
  unfold decryptPreprocess encrypt
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sk.CMod_mul_publicKey, ← Matrix.mulVec_mulVec]

/-- Coordinate decryption identity (`main.tex:185-187`):
for `z = C(A x - e)` and `b = B x`, each row `(i, j)` satisfies
`(C e)_{i,j} = t_{ji} b_i - z_{i,j}` modulo `q`. -/
theorem decrypt_coord_eq (sk : EHTPrivateKey n k q)
    (x : Fin n → ZMod q) (e : Fin n × Fin k → ZMod q) (i : Fin n) (j : Fin k) :
    (sk.CMod *ᵥ e) (i, j) =
      (sk.t i j : ZMod q) * (sk.BMod *ᵥ x) i -
        sk.decryptPreprocess (encrypt sk.publicKey x e) (i, j) := by
  rw [sk.decryptPreprocess_eq x e, Pi.sub_apply, sk.TMod_eq_blockDiagT, blockDiagT_mulVec]
  ring

/-- Candidate residual identity (`main.tex:212-213`):
for any candidate residue `a : ZMod q` and `z = C(A x - e)`,
`t_{ji} a - z_{i,j} = t_{ji} (a - b_i) + (C e)_{i,j}` over `ZMod q`. -/
theorem decrypt_candidate_residual (sk : EHTPrivateKey n k q)
    (x : Fin n → ZMod q) (e : Fin n × Fin k → ZMod q)
    (i : Fin n) (j : Fin k) (a : ZMod q) :
    (sk.t i j : ZMod q) * a - sk.decryptPreprocess (encrypt sk.publicKey x e) (i, j) =
      (sk.t i j : ZMod q) * (a - (sk.BMod *ᵥ x) i) + (sk.CMod *ᵥ e) (i, j) := by
  rw [sk.decrypt_coord_eq x e i j]
  ring

/-- Noiseless exact decryption over prime modulus `q`: when `e = 0`, a residue `a` satisfies
`t_{ji} a - z_{i,j} = 0` for all `j` if and only if `a = (B x)_i`, and `B⁻¹ b = x`. -/
theorem zero_noise_exact_recovery [Fact (Nat.Prime q)] [Nonempty (Fin k)]
    (sk : EHTPrivateKey n k q) (x : Fin n → ZMod q) :
    (∀ i a, (∀ j, (sk.t i j : ZMod q) * a -
        sk.decryptPreprocess (encrypt sk.publicKey x 0) (i, j) = 0) ↔
        a = (sk.BMod *ᵥ x) i) ∧
      sk.BMod⁻¹ *ᵥ (sk.BMod *ᵥ x) = x := by
  constructor
  · intro i a
    constructor
    · intro h
      obtain ⟨j⟩ := ‹Nonempty (Fin k)›
      have hj := h j
      rw [sk.decrypt_candidate_residual x 0 i j a, Matrix.mulVec_zero, Pi.zero_apply,
        add_zero] at hj
      have hsub : a - (sk.BMod *ᵥ x) i = 0 :=
        (mul_eq_zero.mp hj).resolve_left (sk.t_nonzero i j)
      exact sub_eq_zero.mp hsub
    · intro ha j
      rw [ha, sk.decrypt_candidate_residual x 0 i j, sub_self, mul_zero,
        Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  · rw [Matrix.mulVec_mulVec, sk.BMod_inv_mul, Matrix.one_mulVec]

end EHTPrivateKey

/-! ### Sections 4.7–4.8: Log-Likelihood Statistic and Ball-Test Equivalence -/

/-- General log-likelihood decryption statistic `S_i(a) = ∑_{j=1}^k ln(q · p[t_{ji} a - z_{i,j}])`
from Section 4.7 (`main.tex:192`, eq. `(3)`). -/
noncomputable def logLikelihoodStat {n k q : ℕ}
    (p : ZMod q → ℝ) (t : Fin n → Fin k → ZMod q)
    (z : Fin n × Fin k → ZMod q) (i : Fin n) (a : ZMod q) : ℝ :=
  ∑ j : Fin k, Real.log ((q : ℝ) * p (t i j * a - z (i, j)))

/-- Single-coordinate continuous normal log-likelihood term
`ln(q · p^{cont}_{σλ}(x))` using `ProbabilityTheory.gaussianPDFReal 0 (σ λ)²`
(`main.tex:201`, eq. `(4)`). -/
noncomputable def contNormalLogTerm (q : ℕ) (σ lam x : ℝ) : ℝ :=
  Real.log ((q : ℝ) * gaussianPDFReal 0 ((σ * lam) ^ 2).toNNReal x)

/-- Exact evaluation of eq. `(4)` (`main.tex:201`): for `q > 0`, `σ > 0`, `λ > 0`,
`ln(q · f_{σλ}(x)) = ln(q / (σ λ √(2π))) - x² / (2 (σ λ)²)`. -/
theorem contNormalLogTerm_eq {q : ℕ} (hq : 0 < q) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (x : ℝ) :
    contNormalLogTerm q σ lam x =
      Real.log ((q : ℝ) / (σ * lam * Real.sqrt (2 * Real.pi))) -
        x ^ 2 / (2 * (σ * lam) ^ 2) := by
  have hsl : 0 < σ * lam := mul_pos hσ hlam
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsqrt : Real.sqrt (2 * Real.pi * (σ * lam) ^ 2) =
      σ * lam * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hsl.le, mul_comm]
  have hden_pos : 0 < σ * lam * Real.sqrt (2 * Real.pi) := by positivity
  unfold contNormalLogTerm
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [hsqrt, ← mul_assoc, ← div_eq_mul_inv,
    Real.log_mul (div_pos hqR hden_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Continuous normal approximation to the decryption statistic `S_i(a)` (`main.tex:203`),
evaluating `contNormalLogTerm` at the centered integer representatives `ZMod.valMinAbs`. -/
noncomputable def contLogLikelihoodStat {n k : ℕ} (q : ℕ) (σ lam : ℝ)
    (t : Fin n → Fin k → ZMod q) (z : Fin n × Fin k → ZMod q) (i : Fin n) (a : ZMod q) : ℝ :=
  ∑ j : Fin k, contNormalLogTerm q σ lam ((t i j * a - z (i, j)).valMinAbs : ℝ)

/-- Squared ball radius `δ² = 2 k (σ λ)² ln(q / (σ λ √(2π)))` (`main.tex:204`). -/
noncomputable def ballRadiusSq (k q : ℕ) (σ lam : ℝ) : ℝ :=
  2 * (k : ℝ) * (σ * lam) ^ 2 * Real.log ((q : ℝ) / (σ * lam * Real.sqrt (2 * Real.pi)))

/-- Exact equivalence between the continuous normal test `S_i(a) > 0` and the `k`-dimensional
Euclidean ball test `∑_{j=1}^k x_j² < δ²` (`main.tex:204-207`, eq. `(5)`). -/
theorem contLogLikelihoodStat_pos_iff_ball {n k q : ℕ} (hq : 0 < q)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (t : Fin n → Fin k → ZMod q) (z : Fin n × Fin k → ZMod q) (i : Fin n) (a : ZMod q) :
    0 < contLogLikelihoodStat q σ lam t z i a ↔
      ∑ j : Fin k, ((t i j * a - z (i, j)).valMinAbs : ℝ) ^ 2 < ballRadiusSq k q σ lam := by
  have hsl : 0 < σ * lam := mul_pos hσ hlam
  have h2sl : 0 < 2 * (σ * lam) ^ 2 := by positivity
  unfold contLogLikelihoodStat ballRadiusSq
  have hsum :
      ∑ j : Fin k, contNormalLogTerm q σ lam ((t i j * a - z (i, j)).valMinAbs : ℝ) =
        (k : ℝ) * Real.log ((q : ℝ) / (σ * lam * Real.sqrt (2 * Real.pi))) -
          (∑ j : Fin k, ((t i j * a - z (i, j)).valMinAbs : ℝ) ^ 2) /
            (2 * (σ * lam) ^ 2) := by
    simp_rw [contNormalLogTerm_eq hq hσ hlam]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
  rw [hsum, sub_pos, div_lt_iff₀ h2sl]
  constructor <;> intro h <;> linarith

/-! ### Section 4.10: Lower-Block-Triangular Variant of `T` -/

/-- The lower-block-triangular `kn × n` variant matrix `T` from Section 4.10 (`main.tex:238-254`),
where block row `i` depends on columns `u ≤ i` via entries `t i j u`. -/
def variantT {n k : ℕ} {R : Type*} [Zero R] (t : Fin n → Fin k → Fin n → R) :
    Matrix (Fin n × Fin k) (Fin n) R :=
  Matrix.of fun p u ↦ if u ≤ p.1 then t p.1 p.2 u else 0

/-- Row `(i, j)` of `variantT t *ᵥ b` splits into the diagonal term `t i j i * b i` plus the
strictly lower-triangular sum over `u < i`. -/
theorem variantT_mulVec_apply {n k : ℕ} {R : Type*} [CommRing R]
    (t : Fin n → Fin k → Fin n → R) (b : Fin n → R) (i : Fin n) (j : Fin k) :
    (variantT t *ᵥ b) (i, j) =
      t i j i * b i + ∑ u ∈ Finset.univ.filter (· < i), t i j u * b u := by
  have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext u
    simp [le_iff_eq_or_lt]
  have hnotin : i ∉ Finset.univ.filter (· < i) := by simp
  calc
    (variantT t *ᵥ b) (i, j)
        = ∑ u : Fin n, (if u ≤ i then t i j u else 0) * b u := by
          simp [Matrix.mulVec, dotProduct, variantT]
    _ = ∑ u : Fin n, if u ≤ i then t i j u * b u else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ u ∈ Finset.univ.filter (· ≤ i), t i j u * b u := by
          rw [Finset.sum_filter]
    _ = t i j i * b i + ∑ u ∈ Finset.univ.filter (· < i), t i j u * b u := by
          rw [hsplit, Finset.sum_insert hnotin]

/-- Sequential peeling decryption identity for the Section 4.10 variant (`main.tex:238-254`):
if `C A = variantT t * B` and `y = A x - e`, then `z = C y` satisfies
`(C e)_{i,j} = t_{i,j,i} b_i - (z_{i,j} - ∑_{u < i} t_{i,j,u} b_u)` over `ZMod q`. -/
theorem variant_decrypt_coord_eq {n k q : ℕ}
    (A : Matrix (Fin n × Fin k) (Fin n) (ZMod q))
    (B : Matrix (Fin n) (Fin n) (ZMod q))
    (C : Matrix (Fin n × Fin k) (Fin n × Fin k) (ZMod q))
    (t : Fin n → Fin k → Fin n → ZMod q)
    (hCA : C * A = variantT t * B)
    (x : Fin n → ZMod q) (e : Fin n × Fin k → ZMod q) (i : Fin n) (j : Fin k) :
    (C *ᵥ e) (i, j) =
      t i j i * (B *ᵥ x) i -
        ((C *ᵥ encrypt A x e) (i, j) -
          ∑ u ∈ Finset.univ.filter (· < i), t i j u * (B *ᵥ x) u) := by
  have hz : C *ᵥ encrypt A x e = variantT t *ᵥ (B *ᵥ x) - C *ᵥ e := by
    unfold encrypt
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hCA, ← Matrix.mulVec_mulVec]
  rw [hz, Pi.sub_apply, variantT_mulVec_apply]
  ring

/-! ### Non-Vacuity Witness for `EHTPrivateKey` -/

private def witnessB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | _, _ => 1

private def witnessT : Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 5

private def witnessC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun p r ↦
    (-1 : ℤ) ^ (p.1.1 * r.1.1 + p.2.1 * r.2.1)

/-- Concrete non-degenerate `EHTPrivateKey` witness with `n = 2`, `k = 2`, prime `q = 17`,
upper-triangular non-diagonal `B`, distinct nonzero `t`, and `4 × 4` Walsh–Hadamard `C`
(`λ = 2`, `γ = 0`), verifying joint satisfiability of all private-key conditions. -/
theorem ehtPrivateKey_nonvacuous :
    ∃ sk : EHTPrivateKey 2 2 17, sk.lam = 2 ∧ sk.gam = 0 ∧ sk.B ≠ 1 := by
  have hBdet : IsUnit (witnessB.map (Int.castRingHom (ZMod 17))).det := by
    have hdet : (witnessB.map (Int.castRingHom (ZMod 17))).det = 1 := by decide
    rw [hdet]
    exact isUnit_one
  have hCdet : IsUnit (witnessC.map (Int.castRingHom (ZMod 17))).det := by
    have hsq : witnessC * witnessC = (4 : ℤ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
      decide
    have hmul : witnessC.map (Int.castRingHom (ZMod 17)) *
        ((13 : ZMod 17) • witnessC.map (Int.castRingHom (ZMod 17))) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.map_mul, hsq]
      ext u v
      by_cases h : u = v
      · subst h
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul,
          map_ofNat, mul_one]
        decide
      · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne h, smul_eq_mul,
          mul_zero, map_zero]
    exact Matrix.isUnit_det_of_right_inverse hmul
  refine ⟨⟨witnessB, witnessT, witnessC, 2, 0, hBdet, ?_, hCdet, by norm_num, le_rfl,
    ?_, ?_⟩, rfl, rfl, ?_⟩
  · decide
  · intro u
    have hnorm : witnessC u ⬝ᵥ witnessC u = 4 := by
      revert u; decide
    rw [hnorm]
    norm_num
  · intro u v huv
    have hdot : witnessC u ⬝ᵥ witnessC v = 0 := by
      revert u v huv; decide
    rw [hdot]
    norm_num
  · intro h
    have h01 : witnessB 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := congrFun (congrFun h 0) 1
    simp [witnessB] at h01

end Papers.arxiv_2103_01147
