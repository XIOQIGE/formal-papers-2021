module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Core Matrix Ensembles, Haar Orthonormal Rows, and Matrix-Product Operators

Canonical definitions and basic structural properties for Yi Li and David P. Woodruff,
*The Product of Gaussian Matrices is Close to Gaussian* (`arXiv:2108.09887`):

1. **Gaussian and Haar-orthonormal matrix distributions**:
   - `scaledStdGaussianMatrix p q s`: scaled $p \times q$ Gaussian matrix law of i.i.d.
     $N(0, s^2)$ entries, built on `TauCeti.Probability.scaledGaussianMatrix`.
   - `haarOrthonormalRowsMeasure m n`: the pushforward of
     `MeasureTheory.orthogonalHaarProbMeasure n` under row restriction along `Fin.castLE hm`
     (when $m \le n$), modeling $\mathcal{O}_{m,n}$ with orthonormal rows $U U^\top = I_m$.
   - `normalizedGaussianProduct`: the normalized $r$-fold matrix product
     $A_r = \left(\prod_{i=1}^{r-1} \frac{1}{\sqrt{d_i}} G_i\right)
     \left(\frac{1}{\sqrt{d_1}} G_r\right)$ and its prefix `normalizedPrefixProd`.
2. **Distributional distances (`tvDistHalf` and base-$2$ KL)**:
   - `tvDistHalf μ ν`: the paper's total variation distance
     $d_{TV}(\mu, \nu) = \frac{1}{2} \mathrm{etvDist}(\mu, \nu) = \sup_A |\mu(A) - \nu(A)|$.
   - `klDivBits μ ν`: base-$2$ Kullback--Leibler divergence
     $(\log 2)^{-1} D_{\mathrm{KL}}(\mu \| \nu)$.
3. **Schatten-$4$ and quadratic trace functionals**:
   - `schattenFourPow X`: $\mathrm{tr}((X^\top X)^2) = \|X^\top X\|_F^2$.
   - `gramTraceSq X`: $(\mathrm{tr}(X^\top X))^2$.
   - `gaussianProductS3`, `gaussianProductS6`: exact recursive fourth-moment quantities
     $S_3 = S_4$ and $S_6$ from Section 4.1 (`lowerbound.tex`).

## Main declarations

- `scaledStdGaussianMatrix`, `haarOrthonormalRowsMeasure`, `haarSubmatrixMeasure`
- `normalizedGaussianProduct`, `normalizedGaussianProductLaw`, `normalizedPrefixProd`
- `tvDistHalf`, `klDivBits`, `schattenFourPow`, `gramTraceSq`
- `gaussianProductS3`, `gaussianProductS6`

## Source correspondence

- `main.tex` (intro, `A_r`, `A_1`).
- `prelim.tex` (notation `G_{m,n}`, `O_{m,n}`, `d_{TV}`, `D_{KL}`).
- `upperbound.tex` (`A_r`, `A_1`, `W_i`).
- `lowerbound.tex` (`h(X) = \tr((X^T X)^2)`, `S_1`–`S_6`).

## Formalization Notes

None in definitions (see `README.md#formalization-notes` for statement discrepancies).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped BigOperators ENNReal Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Gaussian and Haar-Orthonormal Matrix Ensembles -/

section Ensembles

/-- The $p \times q$ Gaussian matrix ensemble of i.i.d. $N(0, s^2)$ entries (i.e. $s \cdot G$
with $G \sim \mathcal{G}_{p, q}$). When $s = 1$, this is `stdGaussianMatrix p q`
($\mathcal{G}_{p, q}$). -/
def scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) : Measure (Matrix (Fin p) (Fin q) ℝ) :=
  TauCeti.Probability.scaledGaussianMatrix p q s

/-- Definitional unfolding of `scaledStdGaussianMatrix`. -/
theorem scaledStdGaussianMatrix_def (p q : ℕ) (s : ℝ) :
    scaledStdGaussianMatrix p q s = TauCeti.Probability.scaledGaussianMatrix p q s := rfl

instance instIsProbabilityMeasure_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    IsProbabilityMeasure (scaledStdGaussianMatrix p q s) := by
  rw [scaledStdGaussianMatrix_def]
  infer_instance

/-- Scaling by $1$ recovers `TauCeti.Probability.stdGaussianMatrix`. -/
@[simp]
theorem scaledStdGaussianMatrix_one (p q : ℕ) :
    scaledStdGaussianMatrix p q 1 = TauCeti.Probability.stdGaussianMatrix p q := by
  simp [scaledStdGaussianMatrix_def]

/-- Map extracting the top $m$ rows of an $n \times n$ matrix ($m \le n$). -/
def topRows {m n : ℕ} (hm : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Q.submatrix (Fin.castLE hm) id

/-- Definitional unfolding of `topRows`. -/
theorem topRows_def {m n : ℕ} (hm : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    topRows hm Q = Q.submatrix (Fin.castLE hm) id := rfl

@[simp, grind =]
theorem topRows_apply {m n : ℕ} (hm : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    topRows hm Q i j = Q (Fin.castLE hm i) j := rfl

@[continuity, fun_prop]
theorem continuous_topRows {m n : ℕ} (hm : m ≤ n) :
    Continuous (topRows hm) :=
  continuous_id.matrix_submatrix (Fin.castLE hm) id

@[fun_prop]
theorem measurable_topRows {m n : ℕ} (hm : m ≤ n) :
    Measurable (topRows hm) :=
  (continuous_topRows hm).measurable

/-- Any orthogonal matrix $Q \in O(n)$ has orthonormal top $m$ rows: $U U^\top = I_m$. -/
theorem topRows_mul_transpose {m n : ℕ} (hm : m ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    topRows hm (Q : Matrix (Fin n) (Fin n) ℝ) *
      (topRows hm (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
  have hQ : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
  ext i j
  simp only [topRows, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
    Matrix.one_apply]
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
    M (Fin.castLE hm i) (Fin.castLE hm j)) hQ
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    (Fin.castLE_injective hm).eq_iff] using hij

/-- Map extracting the top-left $p \times q$ submatrix of an $m \times n$ matrix
($p \le m, q \le n$). -/
def topLeftBlock {p q m n : ℕ} (hp : p ≤ m) (hq : q ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  M.submatrix (Fin.castLE hp) (Fin.castLE hq)

/-- Definitional unfolding of `topLeftBlock`. -/
theorem topLeftBlock_def {p q m n : ℕ} (hp : p ≤ m) (hq : q ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    topLeftBlock hp hq M = M.submatrix (Fin.castLE hp) (Fin.castLE hq) := rfl

@[simp, grind =]
theorem topLeftBlock_apply {p q m n : ℕ} (hp : p ≤ m) (hq : q ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin p) (j : Fin q) :
    topLeftBlock hp hq M i j = M (Fin.castLE hp i) (Fin.castLE hq j) := rfl

@[continuity, fun_prop]
theorem continuous_topLeftBlock {p q m n : ℕ} (hp : p ≤ m) (hq : q ≤ n) :
    Continuous (topLeftBlock (p := p) (q := q) (m := m) (n := n) hp hq) :=
  continuous_id.matrix_submatrix (Fin.castLE hp) (Fin.castLE hq)

@[fun_prop]
theorem measurable_topLeftBlock {p q m n : ℕ} (hp : p ≤ m) (hq : q ≤ n) :
    Measurable (topLeftBlock (p := p) (q := q) (m := m) (n := n) hp hq) :=
  (continuous_topLeftBlock hp hq).measurable

/-- **Haar-distributed $m \times n$ matrix with orthonormal rows** ($\mathcal{O}_{m,n}$ for
$m \le n$), defined as the pushforward of `MeasureTheory.orthogonalHaarProbMeasure n` under
`topRows hm`. -/
def haarOrthonormalRowsMeasure {m n : ℕ} (hm : m ≤ n) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (MeasureTheory.orthogonalHaarProbMeasure n).map
    (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ topRows hm (Q : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `haarOrthonormalRowsMeasure`. -/
theorem haarOrthonormalRowsMeasure_def {m n : ℕ} (hm : m ≤ n) :
    haarOrthonormalRowsMeasure hm =
      (MeasureTheory.orthogonalHaarProbMeasure n).map
        (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ topRows hm (Q : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

instance instIsProbabilityMeasure_haarOrthonormalRowsMeasure {m n : ℕ} (hm : m ≤ n) :
    IsProbabilityMeasure (haarOrthonormalRowsMeasure hm) := by
  rw [haarOrthonormalRowsMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_topRows hm).comp measurable_subtype_coe).aemeasurable).mpr inferInstance

/-- `haarOrthonormalRowsMeasure hm` is supported on matrices satisfying $U U^\top = I_m$. -/
theorem ae_mul_transpose_eq_one_haarOrthonormalRowsMeasure {m n : ℕ} (hm : m ≤ n) :
    ∀ᵐ U ∂haarOrthonormalRowsMeasure hm, U * Uᵀ = 1 := by
  rw [haarOrthonormalRowsMeasure_def]
  have hmeas : Measurable
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ topRows hm (Q : Matrix (Fin n) (Fin n) ℝ)) :=
    (measurable_topRows hm).comp measurable_subtype_coe
  have hset : MeasurableSet {U : Matrix (Fin m) (Fin n) ℝ | U * Uᵀ = 1} :=
    (isClosed_singleton.preimage
      (continuous_id.matrix_mul continuous_id.matrix_transpose)).measurableSet
  rw [ae_map_iff hmeas.aemeasurable hset]
  exact Filter.Eventually.of_forall fun Q ↦ topRows_mul_transpose hm Q

/-- **Law of the top-left $p \times q$ block of a Haar orthogonal $d \times d$ matrix.** -/
def haarSubmatrixMeasure {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    Measure (Matrix (Fin p) (Fin q) ℝ) :=
  (MeasureTheory.orthogonalHaarProbMeasure d).map
    (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `haarSubmatrixMeasure`. -/
theorem haarSubmatrixMeasure_def {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    haarSubmatrixMeasure hp hq =
      (MeasureTheory.orthogonalHaarProbMeasure d).map
        (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

instance instIsProbabilityMeasure_haarSubmatrixMeasure {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    IsProbabilityMeasure (haarSubmatrixMeasure hp hq) := by
  rw [haarSubmatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_topLeftBlock hp hq).comp measurable_subtype_coe).aemeasurable).mpr inferInstance

/-- Pushing `haarOrthonormalRowsMeasure hp` forward by extracting the first $q$ columns gives
`haarSubmatrixMeasure hp hq`. -/
theorem map_topLeftBlock_haarOrthonormalRowsMeasure {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    (haarOrthonormalRowsMeasure hp).map (topLeftBlock le_rfl hq) =
      haarSubmatrixMeasure hp hq := by
  have hm1 : Measurable (topLeftBlock (p := p) (q := q) (m := p) (n := d) le_rfl hq) :=
    measurable_topLeftBlock le_rfl hq
  have hm2 : Measurable
      (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ topRows hp (Q : Matrix (Fin d) (Fin d) ℝ)) :=
    (measurable_topRows hp).comp measurable_subtype_coe
  rw [haarOrthonormalRowsMeasure_def, haarSubmatrixMeasure_def, Measure.map_map hm1 hm2]
  rfl

/-- Right multiplication by a fixed orthogonal matrix $R \in O(n)$ preserves
`haarOrthonormalRowsMeasure hm`. -/
theorem measurePreserving_mul_right_haarOrthonormalRowsMeasure {m n : ℕ} (hm : m ≤ n)
    (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun U : Matrix (Fin m) (Fin n) ℝ ↦ U * (R : Matrix (Fin n) (Fin n) ℝ))
      (haarOrthonormalRowsMeasure hm) (haarOrthonormalRowsMeasure hm) := by
  have hm1 : Measurable
      (fun U : Matrix (Fin m) (Fin n) ℝ ↦ U * (R : Matrix (Fin n) (Fin n) ℝ)) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hm2 : Measurable
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ topRows hm (Q : Matrix (Fin n) (Fin n) ℝ)) :=
    (measurable_topRows hm).comp measurable_subtype_coe
  refine ⟨hm1, ?_⟩
  rw [haarOrthonormalRowsMeasure_def, Measure.map_map hm1 hm2]
  have hcomp : (fun U : Matrix (Fin m) (Fin n) ℝ ↦ U * (R : Matrix (Fin n) (Fin n) ℝ)) ∘
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ topRows hm (Q : Matrix (Fin n) (Fin n) ℝ)) =
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        topRows hm (Q : Matrix (Fin n) (Fin n) ℝ)) ∘ (· * R) := by
    funext Q
    ext i j
    simp [topRows, Matrix.mul_apply]
  have hright : (MeasureTheory.orthogonalHaarProbMeasure n).map (· * R) =
      MeasureTheory.orthogonalHaarProbMeasure n :=
    MeasureTheory.map_mul_right_eq_self (MeasureTheory.orthogonalHaarProbMeasure n) R
  rw [hcomp, ← Measure.map_map hm2 (measurable_mul_const R), hright]

end Ensembles

/-! ### 2. Normalized Gaussian Matrix Products `A_r` and Prefix Products -/

section ProductChain

/-- The $r$-step dimension sequence `(d 0, d 1, ..., d r)` with $d_0 = p$, $d_r = q$.
We define `gaussChainSpace r d` as the dependent product of real matrices
`∀ i : Fin r, Matrix (Fin (d i.castSucc)) (Fin (d i.succ)) ℝ`. -/
abbrev gaussChainSpace (r : ℕ) (d : Fin (r + 1) → ℕ) : Type :=
  ∀ i : Fin r, Matrix (Fin (d i.castSucc)) (Fin (d i.succ)) ℝ

/-- The product measure of $r$ independent standard Gaussian matrices with dimensions `d`. -/
def stdGaussianChainMeasure (r : ℕ) (d : Fin (r + 1) → ℕ) :
    Measure (gaussChainSpace r d) :=
  Measure.pi fun i : Fin r ↦ TauCeti.Probability.stdGaussianMatrix (d i.castSucc) (d i.succ)

/-- Definitional unfolding of `stdGaussianChainMeasure`. -/
theorem stdGaussianChainMeasure_def (r : ℕ) (d : Fin (r + 1) → ℕ) :
    stdGaussianChainMeasure r d =
      Measure.pi fun i : Fin r ↦
        TauCeti.Probability.stdGaussianMatrix (d i.castSucc) (d i.succ) := rfl

instance instIsProbabilityMeasure_stdGaussianChainMeasure (r : ℕ) (d : Fin (r + 1) → ℕ) :
    IsProbabilityMeasure (stdGaussianChainMeasure r d) := by
  rw [stdGaussianChainMeasure_def]
  infer_instance

/-- Unnormalized prefix product $\prod_{j < k} G_j$ of dimensions $d_0 \times d_k$ for $k \le r$.
Following the standard convention `Fin.castLE` and `Fin.last`:
we use `Fin.castSucc` / `Fin.succ` directly by recursion on `r`. -/
def chainPrefixProd :
    ∀ {r : ℕ} (d : Fin (r + 1) → ℕ),
      gaussChainSpace r d → Matrix (Fin (d 0)) (Fin (d (Fin.last r))) ℝ
  | 0, d, _ => (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
  | r + 1, d, G =>
      chainPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
        G (Fin.last r)

@[simp]
theorem chainPrefixProd_zero (d : Fin 1 → ℕ) (G : gaussChainSpace 0 d) :
    chainPrefixProd d G = (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) := rfl

@[simp]
theorem chainPrefixProd_succ {r : ℕ} (d : Fin (r + 2) → ℕ) (G : gaussChainSpace (r + 1) d) :
    chainPrefixProd d G =
      chainPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
        G (Fin.last r) := rfl

/-- Normalized prefix product $\tilde{A}_r = \prod_{i=1}^r \frac{1}{\sqrt{d_i}} G_i$
of dimensions $d_0 \times d_r$ (each factor $G_i$ normalized by $1/\sqrt{d_i}$). -/
def normalizedPrefixProd :
    ∀ {r : ℕ} (d : Fin (r + 1) → ℕ),
      gaussChainSpace r d → Matrix (Fin (d 0)) (Fin (d (Fin.last r))) ℝ
  | 0, d, _ => (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
  | r + 1, d, G =>
      normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
        (((Real.sqrt (d (Fin.last r).succ : ℝ))⁻¹) • G (Fin.last r))

@[simp]
theorem normalizedPrefixProd_zero (d : Fin 1 → ℕ) (G : gaussChainSpace 0 d) :
    normalizedPrefixProd d G = (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) := rfl

@[simp]
theorem normalizedPrefixProd_succ {r : ℕ} (d : Fin (r + 2) → ℕ) (G : gaussChainSpace (r + 1) d) :
    normalizedPrefixProd d G =
      normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
        (((Real.sqrt (d (Fin.last r).succ : ℝ))⁻¹) • G (Fin.last r)) := rfl

/-- Full normalized $r$-fold Gaussian product $A_r$: for $r \ge 1$, the first $r - 1$ factors
$G_1, \dots, G_{r-1}$ are normalized by $1/\sqrt{d_1}, \dots, 1/\sqrt{d_{r-1}}$ and the final factor
$G_r$ is normalized by $1/\sqrt{d_1}$. -/
def normalizedGaussianProduct :
    ∀ {r : ℕ} (d : Fin (r + 2) → ℕ),
      gaussChainSpace (r + 1) d → Matrix (Fin (d 0)) (Fin (d (Fin.last (r + 1)))) ℝ
  | r, d, G =>
      normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
        (((Real.sqrt (d 1 : ℝ))⁻¹) • G (Fin.last r))

/-- Definitional unfolding of `normalizedGaussianProduct`. -/
theorem normalizedGaussianProduct_def {r : ℕ} (d : Fin (r + 2) → ℕ)
    (G : gaussChainSpace (r + 1) d) :
    normalizedGaussianProduct d G =
      normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
        (((Real.sqrt (d 1 : ℝ))⁻¹) • G (Fin.last r)) := rfl

/-- When $d_1 = d_{r+1}$, `normalizedGaussianProduct` coincides with `normalizedPrefixProd`. -/
theorem normalizedGaussianProduct_eq_normalizedPrefixProd {r : ℕ} {d : Fin (r + 2) → ℕ}
    (hd : d 1 = d (Fin.last (r + 1))) (G : gaussChainSpace (r + 1) d) :
    normalizedGaussianProduct d G = normalizedPrefixProd d G := by
  rw [normalizedGaussianProduct_def, normalizedPrefixProd_succ]
  congr 2
  have hlast : (Fin.last r).succ = Fin.last (r + 1) := rfl
  rw [hlast, hd]

private lemma measurable_matrixMul_fin {a b c : ℕ} :
    Measurable (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) := by
  change Measurable (Matrix.ofMeasurableEquiv (Fin a) (Fin c) ℝ ∘
    fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦
      fun i j ↦ ∑ k : Fin b, p.1 i k * p.2 k j)
  exact (Matrix.ofMeasurableEquiv (Fin a) (Fin c) ℝ).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum Finset.univ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd))

@[fun_prop]
theorem measurable_chainPrefixProd :
    ∀ {r : ℕ} (d : Fin (r + 1) → ℕ), Measurable (chainPrefixProd d)
  | 0, _ => measurable_const
  | r + 1, d => by
      have hm1 : Measurable (fun G : gaussChainSpace (r + 1) d ↦
          chainPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc)) :=
        (measurable_chainPrefixProd _).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
      have hm2 : Measurable (fun G : gaussChainSpace (r + 1) d ↦ G (Fin.last r)) :=
        measurable_pi_apply (Fin.last r)
      exact measurable_matrixMul_fin.comp (hm1.prodMk hm2)

@[fun_prop]
theorem measurable_normalizedPrefixProd :
    ∀ {r : ℕ} (d : Fin (r + 1) → ℕ), Measurable (normalizedPrefixProd d)
  | 0, _ => measurable_const
  | r + 1, d => by
      have hm1 : Measurable (fun G : gaussChainSpace (r + 1) d ↦
          normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc)) :=
        (measurable_normalizedPrefixProd _).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
      have hm2 : Measurable (fun G : gaussChainSpace (r + 1) d ↦
          ((Real.sqrt (d (Fin.last r).succ : ℝ))⁻¹) • G (Fin.last r)) :=
        (continuous_const_smul _).measurable.comp (measurable_pi_apply (Fin.last r))
      exact measurable_matrixMul_fin.comp (hm1.prodMk hm2)

@[fun_prop]
theorem measurable_normalizedGaussianProduct {r : ℕ} (d : Fin (r + 2) → ℕ) :
    Measurable (normalizedGaussianProduct d) := by
  have hm1 : Measurable (fun G : gaussChainSpace (r + 1) d ↦
      normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc)) :=
    (measurable_normalizedPrefixProd _).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
  have hm2 : Measurable (fun G : gaussChainSpace (r + 1) d ↦
      ((Real.sqrt (d 1 : ℝ))⁻¹) • G (Fin.last r)) :=
    (continuous_const_smul _).measurable.comp (measurable_pi_apply (Fin.last r))
  exact measurable_matrixMul_fin.comp (hm1.prodMk hm2)

/-- The law of the normalized $(r + 1)$-fold Gaussian matrix product $A_{r+1}$. -/
def normalizedGaussianProductLaw {r : ℕ} (d : Fin (r + 2) → ℕ) :
    Measure (Matrix (Fin (d 0)) (Fin (d (Fin.last (r + 1)))) ℝ) :=
  (stdGaussianChainMeasure (r + 1) d).map (normalizedGaussianProduct d)

/-- Definitional unfolding of `normalizedGaussianProductLaw`. -/
theorem normalizedGaussianProductLaw_def {r : ℕ} (d : Fin (r + 2) → ℕ) :
    normalizedGaussianProductLaw d =
      (stdGaussianChainMeasure (r + 1) d).map (normalizedGaussianProduct d) := rfl

/-- The law of the normalized prefix product $\tilde{A}_r$. -/
def normalizedPrefixProdLaw {r : ℕ} (d : Fin (r + 1) → ℕ) :
    Measure (Matrix (Fin (d 0)) (Fin (d (Fin.last r))) ℝ) :=
  (stdGaussianChainMeasure r d).map (normalizedPrefixProd d)

/-- Definitional unfolding of `normalizedPrefixProdLaw`. -/
theorem normalizedPrefixProdLaw_def {r : ℕ} (d : Fin (r + 1) → ℕ) :
    normalizedPrefixProdLaw d =
      (stdGaussianChainMeasure r d).map (normalizedPrefixProd d) := rfl

/-- The law of the single normalized comparison matrix $A_1 = \frac{1}{\sqrt{d_1}} G'_1$
of dimensions $p \times q$ ($p = d_0$, $q = d_r$). -/
def singleNormalizedGaussianLaw (p q d1 : ℕ) : Measure (Matrix (Fin p) (Fin q) ℝ) :=
  scaledStdGaussianMatrix p q ((Real.sqrt (d1 : ℝ))⁻¹)

/-- Definitional unfolding of `singleNormalizedGaussianLaw`. -/
theorem singleNormalizedGaussianLaw_def (p q d1 : ℕ) :
    singleNormalizedGaussianLaw p q d1 =
      scaledStdGaussianMatrix p q ((Real.sqrt (d1 : ℝ))⁻¹) := rfl

instance instIsProbabilityMeasure_normalizedGaussianProductLaw {r : ℕ} (d : Fin (r + 2) → ℕ) :
    IsProbabilityMeasure (normalizedGaussianProductLaw d) := by
  rw [normalizedGaussianProductLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_normalizedGaussianProduct d).aemeasurable).mpr inferInstance

instance instIsProbabilityMeasure_normalizedPrefixProdLaw {r : ℕ} (d : Fin (r + 1) → ℕ) :
    IsProbabilityMeasure (normalizedPrefixProdLaw d) := by
  rw [normalizedPrefixProdLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_normalizedPrefixProd d).aemeasurable).mpr inferInstance

instance instIsProbabilityMeasure_singleNormalizedGaussianLaw (p q d1 : ℕ) :
    IsProbabilityMeasure (singleNormalizedGaussianLaw p q d1) := by
  rw [singleNormalizedGaussianLaw]
  infer_instance

end ProductChain

/-! ### 3. Total Variation Distance, Base-2 KL Divergence, and Schatten-4 Functional -/

section DistancesAndTrace

/-- Total variation distance in the paper's $[0, 1]$ normalization:
$d_{TV}(\mu, \nu) = \sup_{A \in \mathcal{F}} |\mu(A) - \nu(A)|
= \frac{1}{2} \mathrm{tvDist}(\mu, \nu)$. -/
def tvDistHalf {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

/-- Definitional unfolding of `tvDistHalf`. -/
theorem tvDistHalf_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDistHalf μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := rfl

theorem tvDistHalf_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ tvDistHalf μ ν := by
  rw [tvDistHalf_def]
  exact mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

theorem tvDistHalf_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDistHalf μ ν = tvDistHalf ν μ := by
  simp only [tvDistHalf_def, MeasureTheory.tvDist_comm]

theorem tvDistHalf_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    tvDistHalf μ μ = 0 := by
  simp [tvDistHalf_def]

theorem tvDistHalf_triangle {α : Type*} [MeasurableSpace α] (μ ν ξ : Measure α)
    [IsFiniteMeasure ν] :
    tvDistHalf μ ξ ≤ tvDistHalf μ ν + tvDistHalf ν ξ := by
  simp only [tvDistHalf_def]
  have h := MeasureTheory.tvDist_triangle μ ν ξ
  linarith

/-- Total variation distance between two probability measures is at most $1$. -/
theorem tvDistHalf_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistHalf μ ν ≤ 1 := by
  have h : MeasureTheory.etvDist μ ν ≤ μ Set.univ + ν Set.univ := MeasureTheory.etvDist_le_add
  have h1 : MeasureTheory.tvDist μ ν ≤ 2 := by
    rw [MeasureTheory.tvDist]
    have hm : MeasureTheory.etvDist μ ν ≤ 2 := by
      calc MeasureTheory.etvDist μ ν ≤ μ Set.univ + ν Set.univ := h
        _ = 1 + 1 := by simp
        _ = 2 := by norm_num
    simpa using ENNReal.toReal_mono (by norm_num) hm
  rw [tvDistHalf_def]
  linarith

/-- Base-$2$ Kullback--Leibler divergence
$D_{\mathrm{KL}}(\mu \| \nu) = (\log 2)^{-1} \mathrm{klDiv}(\mu, \nu)$
(with value $\top$ when $\mu \not\ll \nu$). -/
def klDivBits {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.log 2)⁻¹) * InformationTheory.klDiv μ ν

/-- Definitional unfolding of `klDivBits`. -/
theorem klDivBits_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    klDivBits μ ν = ENNReal.ofReal ((Real.log 2)⁻¹) * InformationTheory.klDiv μ ν := rfl

/-- The fourth power of the Schatten-$4$ norm of a rectangular matrix:
$h(X) = \mathrm{tr}((X^\top X)^2) = \sum_{i,j} (X^\top X)_{ij}^2$. -/
def schattenFourPow {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ((Xᵀ * X) ^ 2).trace

/-- Definitional unfolding of `schattenFourPow`. -/
theorem schattenFourPow_def {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    schattenFourPow X = ((Xᵀ * X) ^ 2).trace := rfl

/-- Squared trace of the Gram matrix: $g(X) = (\mathrm{tr}(X^\top X))^2$. -/
def gramTraceSq {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ((Xᵀ * X).trace) ^ 2

/-- Definitional unfolding of `gramTraceSq`. -/
theorem gramTraceSq_def {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    gramTraceSq X = ((Xᵀ * X).trace) ^ 2 := rfl

theorem schattenFourPow_eq_sum_sq {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    schattenFourPow X = ∑ i : Fin q, ∑ j : Fin q, ((Xᵀ * X) i j) ^ 2 := by
  rw [schattenFourPow_def, pow_two]
  have hsym : (Xᵀ * X)ᵀ = Xᵀ * X := by simp
  have hmul : ((Xᵀ * X) * (Xᵀ * X)).trace =
      ∑ i : Fin q, ∑ j : Fin q, (Xᵀ * X) i j * (Xᵀ * X) j i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hmul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : (Xᵀ * X) j i = (Xᵀ * X) i j := by
    have := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦ M i j) hsym
    simpa [Matrix.transpose_apply] using this
  rw [hji, sq]

theorem schattenFourPow_nonneg {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ schattenFourPow X := by
  rw [schattenFourPow_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem schattenFourPow_transpose {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    schattenFourPow Xᵀ = schattenFourPow X := by
  simp only [schattenFourPow_def, pow_two, Matrix.transpose_transpose]
  calc ((X * Xᵀ) * (X * Xᵀ)).trace
      = (X * (Xᵀ * X * Xᵀ)).trace := by simp [Matrix.mul_assoc]
    _ = ((Xᵀ * X * Xᵀ) * X).trace := Matrix.trace_mul_comm _ _
    _ = ((Xᵀ * X) * (Xᵀ * X)).trace := by simp [Matrix.mul_assoc]

theorem schattenFourPow_smul {p q : ℕ} (c : ℝ) (X : Matrix (Fin p) (Fin q) ℝ) :
    schattenFourPow (c • X) = c ^ 4 * schattenFourPow X := by
  simp only [schattenFourPow_def, pow_two, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem gramTraceSq_smul {p q : ℕ} (c : ℝ) (X : Matrix (Fin p) (Fin q) ℝ) :
    gramTraceSq (c • X) = c ^ 4 * gramTraceSq X := by
  simp only [gramTraceSq_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem continuous_schattenFourPow {p q : ℕ} :
    Continuous (schattenFourPow (p := p) (q := q)) := by
  have h : (schattenFourPow (p := p) (q := q)) =
      fun X ↦ ∑ i : Fin q, ∑ j : Fin q, ((Xᵀ * X) i j) ^ 2 :=
    funext schattenFourPow_eq_sum_sq
  rw [h]
  fun_prop

theorem continuous_gramTraceSq {p q : ℕ} :
    Continuous (gramTraceSq (p := p) (q := q)) := by
  have h : (gramTraceSq (p := p) (q := q)) = fun X ↦ ((Xᵀ * X).trace) ^ 2 :=
    funext gramTraceSq_def
  rw [h]
  fun_prop

/-- Exact recursive $S_3 = S_4$ moment factor $\prod_{i=1}^{r-1} d_i(d_i + 2)$ for an
unnormalized $r$-fold Gaussian product $G_1 \cdots G_r$ with intermediate dimensions
$d_1, \dots, d_{r-1}$. -/
def gaussianProductS3 (r : ℕ) (d : Fin (r + 1) → ℕ) : ℝ :=
  ∏ i : Fin (r - 1), ((d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2))

/-- Definitional unfolding of `gaussianProductS3`. -/
theorem gaussianProductS3_def (r : ℕ) (d : Fin (r + 1) → ℕ) :
    gaussianProductS3 r d =
      ∏ i : Fin (r - 1), ((d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2)) := rfl

/-- Exact recursive $S_6$ moment factor
$\sum_{j=1}^{r-1} \left(\prod_{i=1}^{j-1} d_i(d_i + 2)\right) d_j
\left(\prod_{i=j+1}^{r-1} d_i(d_i - 1)\right)$ for an unnormalized $r$-fold Gaussian product
$G_1 \cdots G_r$ with intermediate dimensions $d_1, \dots, d_{r-1}$. -/
def gaussianProductS6 (r : ℕ) (d : Fin (r + 1) → ℕ) : ℝ :=
  ∑ j : Fin (r - 1),
    (∏ i : Fin (r - 1), if i < j then
        (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2)
      else 1) *
    (d ⟨j.1 + 1, by omega⟩ : ℝ) *
    (∏ i : Fin (r - 1), if j < i then
        (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) - 1)
      else 1)

/-- Definitional unfolding of `gaussianProductS6`. -/
theorem gaussianProductS6_def (r : ℕ) (d : Fin (r + 1) → ℕ) :
    gaussianProductS6 r d =
      ∑ j : Fin (r - 1),
        (∏ i : Fin (r - 1), if i < j then
            (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2)
          else 1) *
        (d ⟨j.1 + 1, by omega⟩ : ℝ) *
        (∏ i : Fin (r - 1), if j < i then
            (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) - 1)
          else 1) := rfl

end DistancesAndTrace

end Papers.arxiv_2108_09887

end
