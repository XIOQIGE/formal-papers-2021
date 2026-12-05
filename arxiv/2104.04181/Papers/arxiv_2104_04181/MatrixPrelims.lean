module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Spectral Radius, Trace, and Primitive-Power Preliminaries

Foundational finite-dimensional matrix spectral radius (`Matrix.perronRoot`), block-triangular
spectral radius, positive-definite trace quadratic-growth bounds, primitive matrix power positivity,
entrywise power decay (`lem:rho`), and layer-cake summation identities used in the formalization of
`arXiv:2104.04181v1`.

## Main declarations

- `Papers.arxiv_2104_04181.perronRoot_mul_comm`: $\rho(AB) = \rho(BA)$ for square matrices.
- `Papers.arxiv_2104_04181.perronRoot_pow`: $\rho(A^k) = \rho(A)^k$ for $k \ge 1$.
- `perronRoot_list_prod_append_comm`: cyclic shift invariance of `perronRoot` for list products.
- `Papers.arxiv_2104_04181.perronRoot_fromBlocks_zero₁₂`: spectral radius of block lower
  triangular matrices equals the maximum of the diagonal block spectral radii.
- `Papers.arxiv_2104_04181.perronRoot_eq_of_constant_rowSum`: constant row-sum nonnegative
  matrices have spectral radius equal to the common row sum.
- `Papers.arxiv_2104_04181.trace_pow_mul_posDef_ge`: quadratic trace lower bound
  $\mathrm{Tr}(A^k P (A^k)^\top) \ge c\,\rho(A)^{2k}$ for $P \succ 0$.
- `Papers.arxiv_2104_04181.trace_pow_mul_posSemidef_le`: upper bound
  $\mathrm{Tr}(A^k P (A^k)^\top) \le \kappa\,(\rho(A)^2 + \varepsilon)^k$ when $\rho(A) \ge 0$.
- `Papers.arxiv_2104_04181.lemma_rho`: entrywise upper bound $|(M^k)_{i,j}| <
  \kappa(\rho(M)+\varepsilon)^k$ corresponding to Lemma 6.
- `Papers.arxiv_2104_04181.primitive_exists_pow_pos`: uniform positivity of a matrix power for
  irreducible aperiodic matrices.

## Source correspondence

- Lemma 6: `lemma_rho` (and `Matrix.exists_norm_pow_le_of_perronRoot_lt`).
- Corollary 1 (block-triangular spectral radius & Perron root of constant row sums):
  `perronRoot_fromBlocks_zero₁₂`, `perronRoot_eq_of_constant_rowSum`.
- Lemma 1 (matrix trace upper/lower primitives): `trace_pow_mul_posDef_ge`,
  `trace_pow_mul_posSemidef_le`.

## Source notes

None in this module (see `README.md#formalization-notes` for paper-level notes).
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix Finset

section SpectralRadiusAlgebra

private lemma map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_pow' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, map_ofReal_mul, ih]

private lemma perronRoot_mul_le_comm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : perronRoot (A * B) ≤ perronRoot (B * A) := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r : ℝ := gelfandRadius ((B * A).map Complex.ofReal) + ε
  have hr_gt : gelfandRadius ((B * A).map Complex.ofReal) < r := by linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (gelfandRadius_nonneg _) hr_gt
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt
    ((B * A).map Complex.ofReal) hr_gt
  set Aℂ : Matrix ι ι ℂ := A.map Complex.ofReal
  set Bℂ : Matrix ι ι ℂ := B.map Complex.ofReal
  set C' : ℝ := max ‖(1 : Matrix ι ι ℂ)‖ (‖Aℂ‖ * C * ‖Bℂ‖ / r)
  have hbound : ∀ k : ℕ, ‖((A * B).map Complex.ofReal) ^ k‖ ≤ C' * r ^ k := by
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact le_max_left _ _
    | succ m =>
      have hpow_eq : ((A * B).map Complex.ofReal) ^ (m + 1) =
          Aℂ * ((B * A).map Complex.ofReal) ^ m * Bℂ := by
        rw [← map_ofReal_pow', ← map_ofReal_pow']
        have hmat : (A * B) ^ (m + 1) = A * (B * A) ^ m * B := by
          clear hC hr_gt hr_pos hε
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, ihm, pow_succ]
            simp only [Matrix.mul_assoc]
        rw [hmat, map_ofReal_mul, map_ofReal_mul]
      rw [hpow_eq]
      calc ‖Aℂ * ((B * A).map Complex.ofReal) ^ m * Bℂ‖
          ≤ ‖Aℂ * ((B * A).map Complex.ofReal) ^ m‖ * ‖Bℂ‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ (‖Aℂ‖ * ‖((B * A).map Complex.ofReal) ^ m‖) * ‖Bℂ‖ := by
            gcongr
            exact Matrix.linfty_opNorm_mul _ _
        _ ≤ (‖Aℂ‖ * (C * r ^ m)) * ‖Bℂ‖ := by gcongr; exact hC m
        _ = (‖Aℂ‖ * C * ‖Bℂ‖ / r) * r ^ (m + 1) := by
            rw [pow_succ]
            field_simp [hr_pos.ne']
        _ ≤ C' * r ^ (m + 1) := by
            gcongr
            exact le_max_right _ _
  exact gelfandRadius_le_of_bound hr_pos.le hbound

/-- Commutativity of the real spectral radius (`perronRoot`) for products of square matrices:
$\rho(AB) = \rho(BA)$. -/
theorem perronRoot_mul_comm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : perronRoot (A * B) = perronRoot (B * A) :=
  le_antisymm (perronRoot_mul_le_comm A B) (perronRoot_mul_le_comm B A)

/-- Power invariance of `perronRoot` for positive exponents: $\rho(A^k) = \rho(A)^k$. -/
theorem perronRoot_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {k : ℕ} (hk : 0 < k) :
    perronRoot (A ^ k) = perronRoot A ^ k := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, map_ofReal_pow']
  exact gelfandRadius_pow_of_ne_zero _ hk.ne'

/-- Perron root of the identity matrix on a nonempty index type is `1`. -/
theorem perronRoot_one' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    perronRoot (1 : Matrix ι ι ℝ) = 1 := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have h1 : ((1 : Matrix ι ι ℝ).map Complex.ofReal) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  have hnorm1 : ‖(1 : Matrix ι ι ℂ)‖ = 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hrow : ∀ i : ι, ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊ = 1 := fun i ↦ by
      have hite : ∀ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊ = if i = j then 1 else 0 := fun j ↦ by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      simp_rw [hite]
      simp
    have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊) = 1 := by
      simp_rw [hrow]
      exact Finset.sup_const Finset.univ_nonempty 1
    simp [hsup]
  let _ : NormOneClass (Matrix ι ι ℂ) := ⟨hnorm1⟩
  exact gelfandRadius_one

/-- Power invariance of `perronRoot` for any natural exponent on a nonempty index type. -/
theorem perronRoot_pow_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (k : ℕ) : perronRoot (A ^ k) = perronRoot A ^ k := by
  cases k with
  | zero => simp [perronRoot_one']
  | succ k => exact perronRoot_pow A (Nat.succ_pos k)

/-- Cyclic shift invariance of `perronRoot` for a list product of square matrices. -/
theorem perronRoot_list_prod_append_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l₁ l₂ : List (Matrix ι ι ℝ)) :
    perronRoot (l₁ ++ l₂).prod = perronRoot (l₂ ++ l₁).prod := by
  rw [List.prod_append, List.prod_append, perronRoot_mul_comm]

/-- A real nonnegative matrix whose row sums all equal `c ≥ 0` has Perron root `c`. -/
theorem perronRoot_eq_of_constant_rowSum {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i, ∑ j, A i j = c) : perronRoot A = c := by
  classical
  refine le_antisymm ?_ (le_perronRoot_of_le_rowSum hA hc fun i ↦ (hrow i).ge)
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  refine (gelfandRadius_le_norm (A.map Complex.ofReal)).trans ?_
  rw [Matrix.linfty_opNorm_def]
  have hrow_nn : ∀ i ∈ Finset.univ,
      ∑ j : ι, ‖(A.map Complex.ofReal) i j‖₊ ≤ c.toNNReal := by
    intro i _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal c hc]
    have heq : ∑ j : ι, (‖(A.map Complex.ofReal) i j‖₊ : ℝ) = c := calc
      ∑ j : ι, (‖(A.map Complex.ofReal) i j‖₊ : ℝ)
        = ∑ j : ι, A i j := Finset.sum_congr rfl fun j _ ↦ by
            rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
      _ = c := hrow i
    exact heq.le
  have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(A.map Complex.ofReal) i j‖₊) ≤
      c.toNNReal := Finset.sup_le hrow_nn
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal c hc)

/-- Spectral radius of a block lower triangular matrix `fromBlocks A 0 C D` equals
`max (perronRoot A) (perronRoot D)`. -/
theorem perronRoot_fromBlocks_zero₁₂ {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    perronRoot (fromBlocks A 0 C D) = max (perronRoot A) (perronRoot D) := by
  classical
  have hchar : ((fromBlocks A 0 C D).map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly * (D.map Complex.ofReal).charpoly := by
    have hmap : (fromBlocks A 0 C D).map Complex.ofReal =
        fromBlocks (A.map Complex.ofReal) 0 (C.map Complex.ofReal) (D.map Complex.ofReal) := by
      ext i j
      cases i <;> cases j <;> simp
    rw [hmap, charpoly_fromBlocks_zero₁₂]
  have hspec : spectrum ℂ ((fromBlocks A 0 C D).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) ∪ spectrum ℂ (D.map Complex.ofReal) := by
    ext μ
    simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar,
      Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  have hsr : spectralRadius ℂ ((fromBlocks A 0 C D).map Complex.ofReal) =
      spectralRadius ℂ (A.map Complex.ofReal) ⊔ spectralRadius ℂ (D.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      hspec, _root_.iSup_union]
  have hneA : spectralRadius ℂ (A.map Complex.ofReal) ≠ ⊤ := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot]; exact ENNReal.ofReal_ne_top
  have hneD : spectralRadius ℂ (D.map Complex.ofReal) ≠ ⊤ := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot]; exact ENNReal.ofReal_ne_top
  rw [perronRoot_def, perronRoot_def, perronRoot_def, hsr]
  exact ENNReal.toReal_max hneA hneD

end SpectralRadiusAlgebra

section TraceAndMatrixPowers

/-- Entrywise upper bound on powers of a square real matrix (`\label{lem:rho}`): for any `ε > 0`,
there exists `κ > 0` such that `|(M ^ k) i j| < κ * (perronRoot M + ε) ^ k` for all `k ≥ 1`. -/
theorem lemma_rho {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (k : ℕ) (_ : 0 < k) (i j : ι),
      |(M ^ k) i j| < κ * (perronRoot M + ε) ^ k := by
  have hlt : perronRoot M < perronRoot M + ε := lt_add_of_pos_right _ hε
  obtain ⟨C, hC_pos, ρ, hρ_mem, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hlt
  refine ⟨C + 1, by positivity, fun k _ i j ↦ ?_⟩
  have h1 : |(M ^ k) i j| ≤ C * ρ ^ k := hbound k i j
  have hρ_le : ρ ^ k ≤ (perronRoot M + ε) ^ k :=
    pow_le_pow_left₀ hρ_mem.1.le hρ_mem.2.le k
  have hpos_pow : 0 < (perronRoot M + ε) ^ k :=
    pow_pos (add_pos_of_nonneg_of_pos (perronRoot_nonneg M) hε) k
  calc |(M ^ k) i j| ≤ C * ρ ^ k := h1
    _ ≤ C * (perronRoot M + ε) ^ k := by gcongr
    _ < (C + 1) * (perronRoot M + ε) ^ k := by linarith

/-- Trace upper bound for `A ^ k * P * (A ^ k)ᵀ` in terms of `perronRoot A ^ 2 + ε`. -/
theorem trace_pow_mul_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ,
      (A ^ k * P * (A ^ k)ᵀ).trace ≤ κ * (perronRoot A ^ 2 + ε) ^ k := by
  have hδ_pos : 0 < Real.sqrt (perronRoot A ^ 2 + ε) - perronRoot A := by
    rw [sub_pos]
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith
  obtain ⟨C, hC_pos, ρ, hρ_mem, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt
    (lt_add_of_pos_right (perronRoot A) hδ_pos)
  by_cases hn : IsEmpty n
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    have htr : (A ^ k * P * (A ^ k)ᵀ).trace = 0 := by simp [Matrix.trace]
    rw [htr]
    positivity
  · have hne : Nonempty n := not_isEmpty_iff.mp hn
    have hne_prod : (Finset.univ : Finset (n × n)).Nonempty := by
      obtain ⟨i₀⟩ := hne
      exact ⟨(i₀, i₀), Finset.mem_univ _⟩
    set Psup : ℝ := Finset.univ.sup' hne_prod (fun p : n × n ↦ |P p.1 p.2|)
    have hPsup_nonneg : 0 ≤ Psup := by
      obtain ⟨i₀⟩ := hne
      exact le_trans (abs_nonneg (P i₀ i₀))
        (Finset.le_sup' (fun p : n × n ↦ |P p.1 p.2|) (Finset.mem_univ (i₀, i₀)))
    set d : ℝ := (Fintype.card n : ℝ)
    set κ : ℝ := d ^ 3 * C ^ 2 * (Psup + 1)
    have hκ_pos : 0 < κ := by
      have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    refine ⟨κ, hκ_pos, fun k ↦ ?_⟩
    have hρ_sq : perronRoot A + (Real.sqrt (perronRoot A ^ 2 + ε) - perronRoot A) =
        Real.sqrt (perronRoot A ^ 2 + ε) := by ring
    have hbound' : ∀ i j, |(A ^ k) i j| ≤ C * (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k := by
      intro i j
      calc |(A ^ k) i j| ≤ C * ρ ^ k := hbound k i j
        _ ≤ C * (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k := by
            gcongr
            · exact hρ_mem.1.le
            · rw [← hρ_sq]; exact hρ_mem.2.le
    rw [Matrix.trace]
    calc ∑ i : n, (A ^ k * P * (A ^ k)ᵀ).diag i
        = ∑ i : n, ∑ a : n, ∑ b : n, (A ^ k) i a * P a b * (A ^ k) i b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
      _ ≤ ∑ i : n, ∑ a : n, ∑ b : n,
            |(A ^ k) i a| * |P a b| * |(A ^ k) i b| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun b _ ↦ ?_
          calc (A ^ k) i a * P a b * (A ^ k) i b
              ≤ |(A ^ k) i a * P a b * (A ^ k) i b| := le_abs_self _
            _ = |(A ^ k) i a| * |P a b| * |(A ^ k) i b| := by
                rw [abs_mul, abs_mul]
      _ ≤ ∑ _i : n, ∑ _a : n, ∑ _b : n,
            (C * (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k) * (Psup + 1) *
            (C * (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun b _ ↦ ?_
          have hPab : |P a b| ≤ Psup + 1 :=
            (Finset.le_sup' (fun p : n × n ↦ |P p.1 p.2|) (Finset.mem_univ (a, b))).trans
              (le_add_of_nonneg_right zero_le_one)
          gcongr
          · exact hbound' i a
          · exact hbound' i b
      _ = κ * (perronRoot A ^ 2 + ε) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hsq : (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k *
              (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k = (perronRoot A ^ 2 + ε) ^ k := by
            rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
          calc (d : ℝ) * (d * (d * ((C * (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k) * (Psup + 1) *
                  (C * (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k))))
              = d ^ 3 * C ^ 2 * (Psup + 1) *
                  ((Real.sqrt (perronRoot A ^ 2 + ε)) ^ k *
                  (Real.sqrt (perronRoot A ^ 2 + ε)) ^ k) := by ring
            _ = κ * (perronRoot A ^ 2 + ε) ^ k := by rw [hsq]

/-- For a positive definite matrix `P`, `λ_min(P) > 0` satisfies
`(B * P * Bᵀ).trace ≥ λ_min(P) * (B * Bᵀ).trace`. -/
theorem trace_mul_posDef_ge_minEig_mul_trace_mul_transpose {n : Type*} [Fintype n]
    [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Matrix n n ℝ, c * (B * Bᵀ).trace ≤ (B * P * Bᵀ).trace := by
  classical
  set lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hP.1.eigenvalues
  have hlam_pos : 0 < lamMin := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hP.eigenvalues_pos i
  have hlam_le : ∀ i, lamMin ≤ hP.1.eigenvalues i := fun i ↦
    Finset.inf'_le hP.1.eigenvalues (Finset.mem_univ i)
  refine ⟨lamMin, hlam_pos, fun B ↦ ?_⟩
  set U : Matrix n n ℝ := (hP.1.eigenvectorUnitary : Matrix n n ℝ)
  set X : Matrix n n ℝ := B * U
  have hP_spec : P = U * diagonal hP.1.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hP.1.spectral_theorem
  have hstarU : star U = Uᵀ := rfl
  have hUU : U * Uᵀ = 1 := by
    simpa [U, hstarU] using Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hBPB : B * P * Bᵀ = X * diagonal hP.1.eigenvalues * Xᵀ := by
    conv_lhs => rw [hP_spec, hstarU]
    simp only [X, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBB : B * Bᵀ = X * Xᵀ := by
    calc B * Bᵀ = B * 1 * Bᵀ := by rw [Matrix.mul_one]
      _ = B * (U * Uᵀ) * Bᵀ := by rw [hUU]
      _ = X * Xᵀ := by simp only [X, Matrix.transpose_mul, Matrix.mul_assoc]
  have htr_diag : (X * diagonal hP.1.eigenvalues * Xᵀ).trace =
      ∑ i : n, ∑ j : n, X i j ^ 2 * hP.1.eigenvalues j := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htr_XX : (X * Xᵀ).trace = ∑ i : n, ∑ j : n, X i j ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hBPB, htr_diag, hBB, htr_XX, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc lamMin * X i j ^ 2 = X i j ^ 2 * lamMin := mul_comm _ _
    _ ≤ X i j ^ 2 * hP.1.eigenvalues j := by gcongr; exact hlam_le j

/-- Trace lower bound for `A ^ k * P * (A ^ k)ᵀ` in terms of `(perronRoot A) ^ (2 * k)` when
`P` is positive definite and `n` is nonempty. -/
theorem trace_pow_mul_posDef_ge {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, η * perronRoot A ^ (2 * k) ≤ (A ^ k * P * (A ^ k)ᵀ).trace := by
  obtain ⟨c, hc_pos, htr⟩ := trace_mul_posDef_ge_minEig_mul_trace_mul_transpose hP
  refine ⟨c, hc_pos, fun k ↦ ?_⟩
  refine le_trans ?_ (htr (A ^ k))
  gcongr
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hsp : perronRoot A = perronRoot Aᵀ := (perronRoot_transpose A).symm
  rw [hsp, perronRoot_def]
  obtain ⟨μ, hμ_mem, hμ_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius (Aᵀ.map Complex.ofReal)
  have hperron_eq : (spectralRadius ℂ (Aᵀ.map Complex.ofReal)).toReal = ‖μ‖ := by
    rw [← hμ_norm]
    rfl
  rw [hperron_eq]
  have hnotUnit : ¬ IsUnit ((Aᵀ.map Complex.ofReal) - μ • 1) := by
    rw [spectrum, Set.mem_compl_iff, resolventSet, Set.mem_ofPred_eq,
      Algebra.algebraMap_eq_smul_one] at hμ_mem
    intro hu
    exact hμ_mem ((IsUnit.neg_iff _).mp (by simpa [neg_sub] using hu))
  have hdet : ((Aᵀ.map Complex.ofReal) - μ • 1).det = 0 := by
    by_contra hne
    exact hnotUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨z, hz_ne, hz_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hz_mulVec : (Aᵀ.map Complex.ofReal) *ᵥ z = μ • z := by
    have h0 : (Aᵀ.map Complex.ofReal - μ • 1) *ᵥ z = 0 := hz_eq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    exact h0
  have hz_pow : ((Aᵀ.map Complex.ofReal) ^ k) *ᵥ z = μ ^ k • z := by
    clear hdet hnotUnit hμ_mem hμ_norm hperron_eq hsp htr hc_pos c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hz_mulVec, Matrix.mulVec_smul, ih, smul_smul,
        mul_comm, ← pow_succ]
  set S : ℝ := ∑ i : n, ‖z i‖ ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  have hCS : ∀ j : n, ‖μ ^ k * z j‖ ^ 2 ≤
      (∑ i : n, ((A ^ k) i j) ^ 2) * S := by
    intro j
    have hrow : ((Aᵀ.map Complex.ofReal) ^ k *ᵥ z) j = μ ^ k * z j := by
      rw [hz_pow]; simp
    have hsum_eq : ∑ i : n, ((A ^ k) i j : ℂ) * z i = μ ^ k * z j := by
      rw [← hrow, ← map_ofReal_pow', Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.map_apply, ← Matrix.transpose_pow, Matrix.transpose_apply]
    rw [← hsum_eq]
    calc ‖∑ i : n, ((A ^ k) i j : ℂ) * z i‖ ^ 2
        ≤ (∑ i : n, ‖((A ^ k) i j : ℂ) * z i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ i : n, |(A ^ k) i j| * ‖z i‖) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ i : n, |(A ^ k) i j| ^ 2) * (∑ i : n, ‖z i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |(A ^ k) i j|) (fun i ↦ ‖z i‖)
      _ = (∑ i : n, ((A ^ k) i j) ^ 2) * S := by
          simp only [sq_abs, S]
  have hsum_CS : ‖μ‖ ^ (2 * k) * S ≤ (∑ j : n, ∑ i : n, ((A ^ k) i j) ^ 2) * S := by
    calc ‖μ‖ ^ (2 * k) * S
        = ∑ j : n, ‖μ ^ k‖ ^ 2 * ‖z j‖ ^ 2 := by
            rw [norm_pow, ← pow_mul, mul_comm k 2, Finset.mul_sum]
      _ = ∑ j : n, ‖μ ^ k * z j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, mul_pow]
      _ ≤ ∑ j : n, (∑ i : n, ((A ^ k) i j) ^ 2) * S :=
            Finset.sum_le_sum fun j _ ↦ hCS j
      _ = (∑ j : n, ∑ i : n, ((A ^ k) i j) ^ 2) * S := (Finset.sum_mul _ _ _).symm
  have hmain : ‖μ‖ ^ (2 * k) ≤ ∑ j : n, ∑ i : n, ((A ^ k) i j) ^ 2 :=
    le_of_mul_le_mul_right hsum_CS hS_pos
  have htr_eq : (A ^ k * (A ^ k)ᵀ).trace = ∑ j : n, ∑ i : n, ((A ^ k) i j) ^ 2 := by
    rw [Matrix.trace]
    have hrow : ∀ i : n, (A ^ k * (A ^ k)ᵀ).diag i = ∑ j : n, ((A ^ k) i j) ^ 2 := fun i ↦ by
      simp [Matrix.diag, Matrix.mul_apply, sq, -Matrix.transpose_pow]
    simp_rw [hrow]
    exact Finset.sum_comm
  rw [htr_eq]
  exact hmain

/-- For an irreducible and aperiodic nonnegative real matrix `M`, there exists `K₀ > 0` such that
every entry of `M ^ K₀` is strictly positive. -/
theorem primitive_exists_pow_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hIrr : M.IsIrreducible) (hAp : M.IsAperiodic) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ i j : ι, 0 < (M ^ K₀) i j :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic M).mpr ⟨hIrr, hAp⟩).exists_pos_pow

/-- Layer-cake tail representation for powers `r ^ X` of an integer `X ≥ 1`. -/
theorem rpow_nat_eq_sum_indicator {r : ℝ} {X : ℕ} (hX : 1 ≤ X) :
    r ^ X = r + (r - 1) * ∑ L ∈ Finset.Ico 1 X, r ^ L := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, X = m + 1 := ⟨X - 1, by omega⟩
  subst hm
  clear hX
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), mul_add, pow_succ, ih]
    ring

end TraceAndMatrixPowers

end Papers.arxiv_2104_04181
