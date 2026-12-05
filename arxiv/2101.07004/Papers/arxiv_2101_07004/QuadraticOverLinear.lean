module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang X. Vu, Symeon Chatzinotas, Van-Dinh
   Nguyen, Dinh Thai Hoang, Diep N. Nguyen, Marco Di Renzo, Bjorn Ottersten, "Machine
   Learning-Enabled Joint Antenna Selection and Precoding Design: From Offline Complexity to
   Online Performance", arXiv:2101.07004 (v1), https://arxiv.org/abs/2101.07004. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Block

/-!
# Convexity of the Quadratic-over-Linear Function (Appendix B)

This module formalizes Appendix B of Vu et al. (`arXiv:2101.07004v1`) as well as its Hermitian
complex counterpart used in Section III-A2:

- Real quadratic-over-linear function $F(\mathbf{x}, y) = \frac{\mathbf{x}^T \mathbf{A}
  \mathbf{x}}{y}$ for a positive semidefinite matrix $\mathbf{A} \in \mathbb{R}^{n \times n}$
  and $y > 0$.
- Explicit block Hessian matrix $\mathbf{H}_F$ (Appendix B), verified via exact second
  directional derivatives along arbitrary lines $t \mapsto (\mathbf{x} + t\mathbf{a}, y + tb)$.
- Exact quadratic form identity (eq:HF)
  $\mathbf{c}^T \mathbf{H}_F \mathbf{c} = \frac{(\mathbf{a} - \tilde{\mathbf{x}})^T
  \tilde{\mathbf{A}} (\mathbf{a} - \tilde{\mathbf{x}})}{y}$ and positive semidefiniteness
  `hessianQuadOverLin_posSemidef`.
- Joint convexity `convexOn_quadOverLinReal` on $\mathbb{R}^n \times (0, \infty)$ and its
  first-order Taylor lower bound.
- Complex Hermitian quadratic-over-linear convexity `convexOn_quadOverLinComplex`, specialization
  to $\frac{|\mathbf{h}\mathbf{w}|^2}{u}$ (Section III-A2), and the exact real-Fréchet
  first-order Taylor lower bound used in the repaired DC inner approximation.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07004

open Matrix
open scoped ComplexOrder

/-! ### Real Quadratic-over-Linear Function and Appendix B Hessian -/

/-- The real quadratic-over-linear function $F(\mathbf{x}, y) = \frac{\mathbf{x}^T \mathbf{A}
\mathbf{x}}{y}$ (Appendix B). -/
def quadOverLinReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  dotProduct x (A.mulVec x) / y

lemma quadOverLinReal_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (y : ℝ) :
    quadOverLinReal A x y = dotProduct x (A.mulVec x) / y := by rfl

/-- The symmetrized matrix $\tilde{\mathbf{A}} = \mathbf{A} + \mathbf{A}^T$ from Appendix B. -/
def symmDouble {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + Aᵀ

lemma symmDouble_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmDouble A)ᵀ = symmDouble A := by
  simp [symmDouble, add_comm]

lemma symmDouble_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmDouble A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact symmDouble_transpose A

lemma dotProduct_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    dotProduct u (Aᵀ.mulVec v) = dotProduct v (A.mulVec u) := by
  calc dotProduct u (Aᵀ.mulVec v)
      = dotProduct u (vecMul v A) := by rw [mulVec_transpose]
    _ = dotProduct (vecMul v A) u := dotProduct_comm _ _
    _ = dotProduct v (A.mulVec u) := (dotProduct_mulVec v A u).symm

lemma dotProduct_symmDouble_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct x ((symmDouble A).mulVec x) = 2 * dotProduct x (A.mulVec x) := by
  have hT : dotProduct x (Aᵀ.mulVec x) = dotProduct x (A.mulVec x) :=
    dotProduct_transpose_mulVec A x x
  simp only [symmDouble, add_mulVec, dotProduct_add, hT]
  ring

lemma dotProduct_symmDouble_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    dotProduct u ((symmDouble A).mulVec v) = dotProduct v ((symmDouble A).mulVec u) := by
  calc dotProduct u ((symmDouble A).mulVec v)
      = dotProduct u ((symmDouble A)ᵀ.mulVec v) := by rw [symmDouble_transpose]
    _ = dotProduct v ((symmDouble A).mulVec u) := dotProduct_transpose_mulVec (symmDouble A) u v

/-- The Hessian matrix $\mathbf{H}_F \in \mathbb{R}^{(n+1) \times (n+1)}$ of
$F(\mathbf{x}, y) = \frac{\mathbf{x}^T \mathbf{A} \mathbf{x}}{y}$ indexed by `Fin n ⊕ Unit`
(Appendix B):
$$\mathbf{H}_F = \begin{pmatrix}
  \frac{\mathbf{A} + \mathbf{A}^T}{y} & -\frac{(\mathbf{A} + \mathbf{A}^T)\mathbf{x}}{y^2} \\
  -\frac{\mathbf{x}^T (\mathbf{A} + \mathbf{A}^T)}{y^2} & \frac{2\mathbf{x}^T \mathbf{A}
  \mathbf{x}}{y^3}
\end{pmatrix}.$$ -/
def hessianQuadOverLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (y : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    ((1 / y) • symmDouble A)
    (Matrix.of fun i _ => -((symmDouble A).mulVec x i) / y ^ 2)
    (Matrix.of fun _ j => -((symmDouble A).mulVec x j) / y ^ 2)
    (Matrix.of fun _ _ => 2 * dotProduct x (A.mulVec x) / y ^ 3)

lemma hessianQuadOverLin_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : ℝ) : (hessianQuadOverLin A x y).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext (i | ⟨⟩) (j | ⟨⟩) <;>
    simp [hessianQuadOverLin, symmDouble, add_comm]

/-- **Appendix B, eq. (eq:HF)**: For any $\mathbf{c} = [\mathbf{a}^T, b]^T$ and $y \neq 0$,
$$\mathbf{c}^T \mathbf{H}_F \mathbf{c} =
  \frac{(\mathbf{a} - \tilde{\mathbf{x}})^T \tilde{\mathbf{A}} (\mathbf{a} - \tilde{\mathbf{x}})}
  {y},$$
where $\tilde{\mathbf{A}} = \mathbf{A} + \mathbf{A}^T$ and
$\tilde{\mathbf{x}} = (b/y)\mathbf{x}$. -/
theorem quadForm_hessianQuadOverLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x a : Fin n → ℝ) (y b : ℝ) (hy : y ≠ 0) :
    let c : Fin n ⊕ Unit → ℝ := Sum.elim a (fun _ => b)
    let xTilde : Fin n → ℝ := (b / y) • x
    dotProduct c ((hessianQuadOverLin A x y).mulVec c) =
      dotProduct (a - xTilde) ((symmDouble A).mulVec (a - xTilde)) / y := by
  intro c xTilde
  have hLHS : dotProduct c ((hessianQuadOverLin A x y).mulVec c) =
      dotProduct a ((symmDouble A).mulVec a) / y
      - 2 * b * dotProduct a ((symmDouble A).mulVec x) / y ^ 2
      + b ^ 2 * dotProduct x ((symmDouble A).mulVec x) / y ^ 3 := by
    have h1 : dotProduct c ((hessianQuadOverLin A x y).mulVec c) =
        ∑ i : Fin n, a i *
          ((∑ j : Fin n, (1 / y * symmDouble A i j) * a j) +
            (-((symmDouble A).mulVec x i) / y ^ 2) * b) +
        b * ((∑ j : Fin n, (-((symmDouble A).mulVec x j) / y ^ 2) * a j) +
          (2 * dotProduct x (A.mulVec x) / y ^ 3) * b) := by
      simp [c, dotProduct, mulVec, hessianQuadOverLin, Fintype.sum_sum_type]
    rw [h1]
    have hA1 : ∑ i : Fin n, a i * (∑ j : Fin n, (1 / y * symmDouble A i j) * a j) =
        dotProduct a ((symmDouble A).mulVec a) / y := by
      simp only [dotProduct, mulVec, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hA2 : ∑ i : Fin n, a i * (-((symmDouble A).mulVec x i) / y ^ 2 * b) =
        -(b * dotProduct a ((symmDouble A).mulVec x) / y ^ 2) := by
      simp only [dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hA3 : b * ∑ j : Fin n, (-((symmDouble A).mulVec x j) / y ^ 2) * a j =
        -(b * dotProduct a ((symmDouble A).mulVec x) / y ^ 2) := by
      simp only [dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum_split : ∑ i : Fin n, a i *
          ((∑ j : Fin n, (1 / y * symmDouble A i j) * a j) +
            (-((symmDouble A).mulVec x i) / y ^ 2) * b) =
        (∑ i : Fin n, a i * (∑ j : Fin n, (1 / y * symmDouble A i j) * a j)) +
          ∑ i : Fin n, a i * (-((symmDouble A).mulVec x i) / y ^ 2 * b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_split, hA1, hA2, mul_add, hA3, ← dotProduct_symmDouble_self A x]
    ring
  have hRHS : dotProduct (a - xTilde) ((symmDouble A).mulVec (a - xTilde)) / y =
      dotProduct a ((symmDouble A).mulVec a) / y
      - 2 * b * dotProduct a ((symmDouble A).mulVec x) / y ^ 2
      + b ^ 2 * dotProduct x ((symmDouble A).mulVec x) / y ^ 3 := by
    have hexp : dotProduct (a - xTilde) ((symmDouble A).mulVec (a - xTilde)) =
        dotProduct a ((symmDouble A).mulVec a)
        - 2 * (b / y) * dotProduct a ((symmDouble A).mulVec x)
        + (b / y) ^ 2 * dotProduct x ((symmDouble A).mulVec x) := by
      simp only [xTilde, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_symmDouble_comm A x a]
      ring
    rw [hexp]
    field_simp [hy]
  rw [hLHS, hRHS]

/-- Verification that `hessianQuadOverLin A x y` is the genuine Hessian of `quadOverLinReal A`:
for every direction $\mathbf{c} = (\mathbf{a}, b)$ and $y \neq 0$, the second directional
derivative of $t \mapsto F(\mathbf{x} + t\mathbf{a}, y + tb)$ at $t = 0$ equals
$\mathbf{c}^T \mathbf{H}_F \mathbf{c}$. -/
theorem hasDerivAt_second_directional_quadOverLinReal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x a : Fin n → ℝ) {y : ℝ} (b : ℝ) (hy : y ≠ 0) :
    let g : ℝ → ℝ := fun t => quadOverLinReal A (x + t • a) (y + t * b)
    let g' : ℝ → ℝ := fun t =>
      ((dotProduct a ((symmDouble A).mulVec x) + t * dotProduct a ((symmDouble A).mulVec a)) *
        (y + t * b) -
        (dotProduct x (A.mulVec x) + t * dotProduct a ((symmDouble A).mulVec x) +
          t ^ 2 * dotProduct a (A.mulVec a)) * b) / (y + t * b) ^ 2
    (∀ t, y + t * b ≠ 0 → HasDerivAt g (g' t) t) ∧
      HasDerivAt g'
        (dotProduct (Sum.elim a (fun _ => b))
          ((hessianQuadOverLin A x y).mulVec (Sum.elim a (fun _ => b)))) 0 := by
  intro g g'
  have hpoly : ∀ t : ℝ, dotProduct (x + t • a) (A.mulVec (x + t • a)) =
      dotProduct x (A.mulVec x) + t * dotProduct a ((symmDouble A).mulVec x) +
        t ^ 2 * dotProduct a (A.mulVec a) := by
    intro t
    have hcross : dotProduct x (A.mulVec a) + dotProduct a (A.mulVec x) =
        dotProduct a ((symmDouble A).mulVec x) := by
      have hT : dotProduct x (A.mulVec a) = dotProduct a (Aᵀ.mulVec x) :=
        (dotProduct_transpose_mulVec A a x).symm
      simp only [symmDouble, add_mulVec, dotProduct_add]
      linarith
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    calc dotProduct x (A.mulVec x) + t * dotProduct a (A.mulVec x) +
          t * (dotProduct x (A.mulVec a) + t * dotProduct a (A.mulVec a))
        = dotProduct x (A.mulVec x) +
            t * (dotProduct x (A.mulVec a) + dotProduct a (A.mulVec x)) +
            t ^ 2 * dotProduct a (A.mulVec a) := by ring
      _ = dotProduct x (A.mulVec x) + t * dotProduct a ((symmDouble A).mulVec x) +
            t ^ 2 * dotProduct a (A.mulVec a) := by rw [hcross]
  have hnum_deriv : ∀ t : ℝ,
      HasDerivAt
        (fun s => dotProduct x (A.mulVec x) + s * dotProduct a ((symmDouble A).mulVec x) +
          s ^ 2 * dotProduct a (A.mulVec a))
        (dotProduct a ((symmDouble A).mulVec x) +
          t * dotProduct a ((symmDouble A).mulVec a)) t := by
    intro t
    have h1 : HasDerivAt (fun s => dotProduct x (A.mulVec x) +
        s * dotProduct a ((symmDouble A).mulVec x))
        (dotProduct a ((symmDouble A).mulVec x)) t := by
      simpa using ((hasDerivAt_id t).mul_const (dotProduct a ((symmDouble A).mulVec x))).const_add
        (dotProduct x (A.mulVec x))
    have h2 : HasDerivAt (fun s => s ^ 2 * dotProduct a (A.mulVec a))
        (2 * t * dotProduct a (A.mulVec a)) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t :=
        hasDerivAt_pow 2 t
      convert hpow.mul_const (dotProduct a (A.mulVec a)) using 1
      norm_num
    convert h1.add h2 using 1
    rw [dotProduct_symmDouble_self A a]
    ring
  have hden_deriv : ∀ t : ℝ, HasDerivAt (fun s => y + s * b) b t := by
    intro t
    simpa using ((hasDerivAt_id t).mul_const b).const_add y
  constructor
  · intro t ht
    have hg_eq : g = fun s =>
        (dotProduct x (A.mulVec x) + s * dotProduct a ((symmDouble A).mulVec x) +
          s ^ 2 * dotProduct a (A.mulVec a)) / (y + s * b) := by
      ext s
      simp only [g, quadOverLinReal, hpoly s]
    rw [hg_eq]
    exact (hnum_deriv t).div (hden_deriv t) ht
  · have hN0 : HasDerivAt
        (fun s =>
          (dotProduct a ((symmDouble A).mulVec x) + s * dotProduct a ((symmDouble A).mulVec a)) *
            (y + s * b) -
          (dotProduct x (A.mulVec x) + s * dotProduct a ((symmDouble A).mulVec x) +
            s ^ 2 * dotProduct a (A.mulVec a)) * b)
        (dotProduct a ((symmDouble A).mulVec a) * y) 0 := by
      have ha : HasDerivAt
          (fun s => dotProduct a ((symmDouble A).mulVec x) +
            s * dotProduct a ((symmDouble A).mulVec a))
          (dotProduct a ((symmDouble A).mulVec a)) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (dotProduct a ((symmDouble A).mulVec a))).const_add
          (dotProduct a ((symmDouble A).mulVec x))
      have hp1 := ha.mul (hden_deriv 0)
      have hp2 := (hnum_deriv 0).mul_const b
      convert hp1.sub hp2 using 1
      ring
    have hD0 : HasDerivAt (fun s => (y + s * b) ^ 2) (2 * y * b) 0 := by
      have := (hden_deriv 0).pow 2
      convert this using 1
      ring
    have hD0_ne : (y + 0 * b) ^ 2 ≠ 0 := by
      simp [hy]
    have hq := hN0.div hD0 hD0_ne
    convert hq using 1
    rw [quadForm_hessianQuadOverLin A x a y b hy]
    have hexp : dotProduct (a - (b / y) • x) ((symmDouble A).mulVec (a - (b / y) • x)) =
        dotProduct a ((symmDouble A).mulVec a)
        - 2 * (b / y) * dotProduct a ((symmDouble A).mulVec x)
        + (b / y) ^ 2 * dotProduct x ((symmDouble A).mulVec x) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_symmDouble_comm A x a]
      ring
    rw [hexp, dotProduct_symmDouble_self A x]
    field_simp [hy]
    ring

/-- **Appendix B (Positive Semidefiniteness of $\mathbf{H}_F$)**: For any positive semidefinite
matrix $\mathbf{A} \in \mathbb{R}^{n \times n}$ and $y > 0$, the Hessian matrix $\mathbf{H}_F$
of $F(\mathbf{x}, y) = \frac{\mathbf{x}^T \mathbf{A} \mathbf{x}}{y}$ is positive semidefinite. -/
theorem hessianQuadOverLin_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : Fin n → ℝ) {y : ℝ} (hy : 0 < y) :
    (hessianQuadOverLin A x y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hessianQuadOverLin_isHermitian A x y, ?_⟩
  intro c
  let a : Fin n → ℝ := fun i => c (Sum.inl i)
  let b : ℝ := c (Sum.inr ())
  have hc : c = Sum.elim a (fun _ => b) := by
    ext (i | ⟨⟩) <;> rfl
  rw [hc, star_trivial, quadForm_hessianQuadOverLin A x a y b (ne_of_gt hy)]
  apply div_nonneg _ (le_of_lt hy)
  rw [dotProduct_symmDouble_self]
  have hnn : 0 ≤ dotProduct (star (a - (b / y) • x)) (A.mulVec (a - (b / y) • x)) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (a - (b / y) • x)
  rw [star_trivial] at hnn
  linarith

/-- **Appendix B (Convexity of $F(\mathbf{x}, y) = \frac{\mathbf{x}^T \mathbf{A} \mathbf{x}}{y}$)**:
For any positive semidefinite matrix $\mathbf{A} \in \mathbb{R}^{n \times n}$, the function
$(\mathbf{x}, y) \mapsto \frac{\mathbf{x}^T \mathbf{A} \mathbf{x}}{y}$ is jointly convex on
$\mathbb{R}^n \times (0, \infty)$. -/
theorem convexOn_quadOverLinReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ConvexOn ℝ {p : (Fin n → ℝ) × ℝ | 0 < p.2} (fun p => quadOverLinReal A p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    have hp2 : 0 < p.2 := hp
    have hq2 : 0 < q.2 := hq
    change 0 < a * p.2 + b * q.2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [hq2]
    · nlinarith
  · intro p hp q hq a b ha hb hab
    change quadOverLinReal A (a • p.1 + b • q.1) (a * p.2 + b * q.2) ≤
      a * quadOverLinReal A p.1 p.2 + b * quadOverLinReal A q.1 q.2
    have hp2 : 0 < p.2 := hp
    have hq2 : 0 < q.2 := hq
    have hden : 0 < a * p.2 + b * q.2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hq2]
      · nlinarith
    have hSymm : Aᵀ = A := by
      have := hA.isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hcross : dotProduct q.1 (A.mulVec p.1) = dotProduct p.1 (A.mulVec q.1) := by
      calc dotProduct q.1 (A.mulVec p.1)
          = dotProduct q.1 (Aᵀ.mulVec p.1) := by rw [hSymm]
        _ = dotProduct p.1 (A.mulVec q.1) := dotProduct_transpose_mulVec A q.1 p.1
    have hv : 0 ≤ dotProduct (q.2 • p.1 - p.2 • q.1) (A.mulVec (q.2 • p.1 - p.2 • q.1)) := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (q.2 • p.1 - p.2 • q.1)
      rwa [star_trivial] at this
    have hv_exp : dotProduct (q.2 • p.1 - p.2 • q.1) (A.mulVec (q.2 • p.1 - p.2 • q.1)) =
        q.2 ^ 2 * dotProduct p.1 (A.mulVec p.1)
        - 2 * p.2 * q.2 * dotProduct p.1 (A.mulVec q.1)
        + p.2 ^ 2 * dotProduct q.1 (A.mulVec q.1) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
      ring
    have hcomb_exp : dotProduct (a • p.1 + b • q.1) (A.mulVec (a • p.1 + b • q.1)) =
        a ^ 2 * dotProduct p.1 (A.mulVec p.1)
        + 2 * a * b * dotProduct p.1 (A.mulVec q.1)
        + b ^ 2 * dotProduct q.1 (A.mulVec q.1) := by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
      ring
    unfold quadOverLinReal
    rw [div_le_iff₀ hden]
    have hdiff :
        (a * (dotProduct p.1 (A.mulVec p.1) / p.2) + b * (dotProduct q.1 (A.mulVec q.1) / q.2)) *
          (a * p.2 + b * q.2) - dotProduct (a • p.1 + b • q.1) (A.mulVec (a • p.1 + b • q.1)) =
        a * b / (p.2 * q.2) *
          dotProduct (q.2 • p.1 - p.2 • q.1) (A.mulVec (q.2 • p.1 - p.2 • q.1)) := by
      rw [hv_exp, hcomb_exp]
      field_simp [ne_of_gt hp2, ne_of_gt hq2]
      ring
    have hprod_nonneg : 0 ≤ a * b / (p.2 * q.2) *
        dotProduct (q.2 • p.1 - p.2 • q.1) (A.mulVec (q.2 • p.1 - p.2 • q.1)) :=
      mul_nonneg (div_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hp2) (le_of_lt hq2))) hv
    linarith

/-- First-order Taylor lower bound for real $F(\mathbf{x}, y) = \frac{\mathbf{x}^T \mathbf{A}
\mathbf{x}}{y}$ at $(\hat{\mathbf{x}}, \hat{y})$:
$$\frac{\mathbf{x}^T (\mathbf{A} + \mathbf{A}^T) \hat{\mathbf{x}}}{\hat{y}} -
  y \frac{\hat{\mathbf{x}}^T \mathbf{A} \hat{\mathbf{x}}}{\hat{y}^2} \le
  \frac{\mathbf{x}^T \mathbf{A} \mathbf{x}}{y}.$$ -/
theorem quadOverLinReal_firstOrder_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x xHat : Fin n → ℝ) {y yHat : ℝ} (hy : 0 < y) (hyHat : 0 < yHat) :
    dotProduct x ((symmDouble A).mulVec xHat) / yHat -
      y * dotProduct xHat (A.mulVec xHat) / yHat ^ 2 ≤
      quadOverLinReal A x y := by
  have hSymm : Aᵀ = A := by
    have := hA.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hcross : dotProduct xHat (A.mulVec x) = dotProduct x (A.mulVec xHat) := by
    calc dotProduct xHat (A.mulVec x)
        = dotProduct xHat (Aᵀ.mulVec x) := by rw [hSymm]
      _ = dotProduct x (A.mulVec xHat) := dotProduct_transpose_mulVec A xHat x
  have hsymm_eq : dotProduct x ((symmDouble A).mulVec xHat) = 2 * dotProduct x (A.mulVec xHat) := by
    simp only [symmDouble, add_mulVec, dotProduct_add, hSymm]
    ring
  have hv : 0 ≤ dotProduct (x - (y / yHat) • xHat) (A.mulVec (x - (y / yHat) • xHat)) := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x - (y / yHat) • xHat)
    rwa [star_trivial] at this
  have hv_exp : dotProduct (x - (y / yHat) • xHat) (A.mulVec (x - (y / yHat) • xHat)) =
      dotProduct x (A.mulVec x) - 2 * (y / yHat) * dotProduct x (A.mulVec xHat) +
        (y / yHat) ^ 2 * dotProduct xHat (A.mulVec xHat) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    ring
  unfold quadOverLinReal
  have hdiv : 0 ≤ dotProduct (x - (y / yHat) • xHat) (A.mulVec (x - (y / yHat) • xHat)) / y :=
    div_nonneg hv (le_of_lt hy)
  have hEq : dotProduct x (A.mulVec x) / y -
      (dotProduct x ((symmDouble A).mulVec xHat) / yHat -
        y * dotProduct xHat (A.mulVec xHat) / yHat ^ 2) =
      dotProduct (x - (y / yHat) • xHat) (A.mulVec (x - (y / yHat) • xHat)) / y := by
    rw [hv_exp, hsymm_eq]
    field_simp [ne_of_gt hy, ne_of_gt hyHat]
    ring
  linarith

/-! ### Complex Hermitian Quadratic-over-Linear Function (Section III-A2) -/

/-- The complex Hermitian quadratic-over-linear function
$G(\mathbf{w}, u) = \frac{\mathrm{Re}(\mathbf{w}^H \mathbf{H} \mathbf{w})}{u}$ for a
positive semidefinite Hermitian matrix $\mathbf{H} \in \mathbb{C}^{M \times M}$ and $u > 0$. -/
def quadOverLinComplex {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) (w : Fin M → ℂ) (u : ℝ) : ℝ :=
  (dotProduct (star w) (H.mulVec w)).re / u

lemma quadOverLinComplex_def {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) (w : Fin M → ℂ) (u : ℝ) :
    quadOverLinComplex H w u = (dotProduct (star w) (H.mulVec w)).re / u := by rfl

lemma quadForm_hermitian_re_symm {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.IsHermitian) (w₁ w₂ : Fin M → ℂ) :
    (dotProduct (star w₂) (H.mulVec w₁)).re = (dotProduct (star w₁) (H.mulVec w₂)).re := by
  have hstar : star (dotProduct (star w₁) (H.mulVec w₂)) =
      dotProduct (star w₂) (H.mulVec w₁) := by
    calc star (dotProduct (star w₁) (H.mulVec w₂))
        = dotProduct (star (H.mulVec w₂)) w₁ := (star_dotProduct (H.mulVec w₂) w₁).symm
      _ = dotProduct (vecMul (star w₂) Hᴴ) w₁ := by rw [star_mulVec]
      _ = dotProduct (vecMul (star w₂) H) w₁ := by rw [hH.eq]
      _ = dotProduct (star w₂) (H.mulVec w₁) := (dotProduct_mulVec (star w₂) H w₁).symm
  rw [← hstar]
  exact Complex.conj_re _

lemma quadForm_posSemidef_re_nonneg {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.PosSemidef) (w : Fin M → ℂ) :
    0 ≤ (dotProduct (star w) (H.mulVec w)).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 w
  exact (Complex.le_def.mp h).1

/-- Joint convexity of $(\mathbf{w}, u) \mapsto \frac{\mathrm{Re}(\mathbf{w}^H \mathbf{H}
\mathbf{w})}{u}$ on $\mathbb{C}^M \times (0, \infty)$ for any Hermitian positive semidefinite
$\mathbf{H} \in \mathbb{C}^{M \times M}$. -/
theorem convexOn_quadOverLinComplex {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.PosSemidef) :
    ConvexOn ℝ {p : (Fin M → ℂ) × ℝ | 0 < p.2} (fun p => quadOverLinComplex H p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    have hp2 : 0 < p.2 := hp
    have hq2 : 0 < q.2 := hq
    change 0 < a * p.2 + b * q.2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [hq2]
    · nlinarith
  · intro p hp q hq a b ha hb hab
    change quadOverLinComplex H (a • p.1 + b • q.1) (a * p.2 + b * q.2) ≤
      a * quadOverLinComplex H p.1 p.2 + b * quadOverLinComplex H q.1 q.2
    have hp2 : 0 < p.2 := hp
    have hq2 : 0 < q.2 := hq
    have hden : 0 < a * p.2 + b * q.2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hq2]
      · nlinarith
    have hcross := quadForm_hermitian_re_symm hH.isHermitian p.1 q.1
    have hstar_real : ∀ (r : ℝ) (v : Fin M → ℂ), star (r • v) = (r : ℂ) • star v := by
      intro r v
      ext i
      simp [Complex.real_smul]
    have hmul_real : ∀ (r : ℝ) (v : Fin M → ℂ), H.mulVec (r • v) = (r : ℂ) • H.mulVec v := by
      intro r v
      have : r • v = (r : ℂ) • v := by ext i; simp [Complex.real_smul]
      rw [this, mulVec_smul]
    have hv : 0 ≤ (dotProduct (star (q.2 • p.1 - p.2 • q.1))
        (H.mulVec (q.2 • p.1 - p.2 • q.1))).re :=
      quadForm_posSemidef_re_nonneg hH _
    have hv_exp : (dotProduct (star (q.2 • p.1 - p.2 • q.1))
        (H.mulVec (q.2 • p.1 - p.2 • q.1))).re =
        q.2 ^ 2 * (dotProduct (star p.1) (H.mulVec p.1)).re
        - 2 * p.2 * q.2 * (dotProduct (star p.1) (H.mulVec q.1)).re
        + p.2 ^ 2 * (dotProduct (star q.1) (H.mulVec q.1)).re := by
      simp only [star_sub, hstar_real, mulVec_sub, hmul_real, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcross]
      ring
    have hcomb_exp : (dotProduct (star (a • p.1 + b • q.1))
        (H.mulVec (a • p.1 + b • q.1))).re =
        a ^ 2 * (dotProduct (star p.1) (H.mulVec p.1)).re
        + 2 * a * b * (dotProduct (star p.1) (H.mulVec q.1)).re
        + b ^ 2 * (dotProduct (star q.1) (H.mulVec q.1)).re := by
      simp only [star_add, hstar_real, mulVec_add, hmul_real, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcross]
      ring
    unfold quadOverLinComplex
    rw [div_le_iff₀ hden]
    have hdiff :
        (a * ((dotProduct (star p.1) (H.mulVec p.1)).re / p.2) +
          b * ((dotProduct (star q.1) (H.mulVec q.1)).re / q.2)) * (a * p.2 + b * q.2) -
          (dotProduct (star (a • p.1 + b • q.1)) (H.mulVec (a • p.1 + b • q.1))).re =
        a * b / (p.2 * q.2) *
          (dotProduct (star (q.2 • p.1 - p.2 • q.1))
            (H.mulVec (q.2 • p.1 - p.2 • q.1))).re := by
      rw [hv_exp, hcomb_exp]
      field_simp [ne_of_gt hp2, ne_of_gt hq2]
      ring
    have hprod_nonneg : 0 ≤ a * b / (p.2 * q.2) *
        (dotProduct (star (q.2 • p.1 - p.2 • q.1))
          (H.mulVec (q.2 • p.1 - p.2 • q.1))).re :=
      mul_nonneg (div_nonneg (mul_nonneg ha hb) (mul_nonneg (le_of_lt hp2) (le_of_lt hq2))) hv
    linarith

/-- Exact complex first-order Taylor lower bound for $G(\mathbf{w}, u) =
\frac{\mathrm{Re}(\mathbf{w}^H \mathbf{H} \mathbf{w})}{u}$ at $(\hat{\mathbf{w}}, \hat{u})$:
$$\frac{2\,\mathrm{Re}(\mathbf{w}^H \mathbf{H} \hat{\mathbf{w}})}{\hat{u}} -
  u \frac{\mathrm{Re}(\hat{\mathbf{w}}^H \mathbf{H} \hat{\mathbf{w}})}{\hat{u}^2} \le
  \frac{\mathrm{Re}(\mathbf{w}^H \mathbf{H} \mathbf{w})}{u}.$$ -/
theorem quadOverLinComplex_firstOrder_le {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.PosSemidef) (w wHat : Fin M → ℂ) {u uHat : ℝ} (hu : 0 < u) (huHat : 0 < uHat) :
    2 * (dotProduct (star w) (H.mulVec wHat)).re / uHat -
      u * (dotProduct (star wHat) (H.mulVec wHat)).re / uHat ^ 2 ≤
      quadOverLinComplex H w u := by
  have hcross := quadForm_hermitian_re_symm hH.isHermitian w wHat
  have hstar_real : ∀ (r : ℝ) (v : Fin M → ℂ), star (r • v) = (r : ℂ) • star v := by
    intro r v; ext i; simp [Complex.real_smul]
  have hmul_real : ∀ (r : ℝ) (v : Fin M → ℂ), H.mulVec (r • v) = (r : ℂ) • H.mulVec v := by
    intro r v
    have : r • v = (r : ℂ) • v := by ext i; simp [Complex.real_smul]
    rw [this, mulVec_smul]
  have hv : 0 ≤ (dotProduct (star (w - (u / uHat) • wHat))
      (H.mulVec (w - (u / uHat) • wHat))).re :=
    quadForm_posSemidef_re_nonneg hH _
  have hv_exp : (dotProduct (star (w - (u / uHat) • wHat))
      (H.mulVec (w - (u / uHat) • wHat))).re =
      (dotProduct (star w) (H.mulVec w)).re
      - 2 * (u / uHat) * (dotProduct (star w) (H.mulVec wHat)).re
      + (u / uHat) ^ 2 * (dotProduct (star wHat) (H.mulVec wHat)).re := by
    simp only [star_sub, hstar_real, mulVec_sub, hmul_real, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcross]
    ring
  unfold quadOverLinComplex
  have hdiv : 0 ≤ (dotProduct (star (w - (u / uHat) • wHat))
      (H.mulVec (w - (u / uHat) • wHat))).re / u :=
    div_nonneg hv (le_of_lt hu)
  have hEq : (dotProduct (star w) (H.mulVec w)).re / u -
      (2 * (dotProduct (star w) (H.mulVec wHat)).re / uHat -
        u * (dotProduct (star wHat) (H.mulVec wHat)).re / uHat ^ 2) =
      (dotProduct (star (w - (u / uHat) • wHat))
        (H.mulVec (w - (u / uHat) • wHat))).re / u := by
    rw [hv_exp]
    field_simp [ne_of_gt hu, ne_of_gt huHat]
    ring
  linarith

/-- Equality holds in `quadOverLinComplex_firstOrder_le` at the expansion point
$(\mathbf{w}, u) = (\hat{\mathbf{w}}, \hat{u})$. -/
theorem quadOverLinComplex_firstOrder_self {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ)
    (wHat : Fin M → ℂ) {uHat : ℝ} (huHat : uHat ≠ 0) :
    2 * (dotProduct (star wHat) (H.mulVec wHat)).re / uHat -
      uHat * (dotProduct (star wHat) (H.mulVec wHat)).re / uHat ^ 2 =
      quadOverLinComplex H wHat uHat := by
  unfold quadOverLinComplex
  field_simp [huHat]
  ring

/-- Verification that the complex first-order Taylor lower bound is the genuine real directional
first-order Taylor expansion $G(\hat{\mathbf{w}}, \hat{u}) + \left.\frac{d}{dt}\right|_{t=0}
G(\hat{\mathbf{w}} + t(\mathbf{w} - \hat{\mathbf{w}}), \hat{u} + t(u - \hat{u}))$. -/
theorem hasDerivAt_directional_quadOverLinComplex {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.IsHermitian) (w wHat : Fin M → ℂ) {u uHat : ℝ} (huHat : uHat ≠ 0) :
    HasDerivAt
      (fun t : ℝ => quadOverLinComplex H (wHat + t • (w - wHat)) (uHat + t * (u - uHat)))
      ((2 * (dotProduct (star w) (H.mulVec wHat)).re / uHat -
        u * (dotProduct (star wHat) (H.mulVec wHat)).re / uHat ^ 2) -
        quadOverLinComplex H wHat uHat) 0 := by
  let d : Fin M → ℂ := w - wHat
  have hcross := quadForm_hermitian_re_symm hH wHat d
  have hstar_real : ∀ (r : ℝ) (v : Fin M → ℂ), star (r • v) = (r : ℂ) • star v := by
    intro r v; ext i; simp [Complex.real_smul]
  have hmul_real : ∀ (r : ℝ) (v : Fin M → ℂ), H.mulVec (r • v) = (r : ℂ) • H.mulVec v := by
    intro r v
    have : r • v = (r : ℂ) • v := by ext i; simp [Complex.real_smul]
    rw [this, mulVec_smul]
  have hpoly : ∀ t : ℝ,
      (dotProduct (star (wHat + t • d)) (H.mulVec (wHat + t • d))).re =
      (dotProduct (star wHat) (H.mulVec wHat)).re +
        t * (2 * (dotProduct (star d) (H.mulVec wHat)).re) +
        t ^ 2 * (dotProduct (star d) (H.mulVec d)).re := by
    intro t
    simp only [star_add, hstar_real, mulVec_add, hmul_real, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcross]
    ring
  have hnum : HasDerivAt
      (fun t : ℝ => (dotProduct (star (wHat + t • d)) (H.mulVec (wHat + t • d))).re)
      (2 * (dotProduct (star d) (H.mulVec wHat)).re) 0 := by
    have hfun : (fun t : ℝ => (dotProduct (star (wHat + t • d)) (H.mulVec (wHat + t • d))).re) =
        fun t => (dotProduct (star wHat) (H.mulVec wHat)).re +
          t * (2 * (dotProduct (star d) (H.mulVec wHat)).re) +
          t ^ 2 * (dotProduct (star d) (H.mulVec d)).re := by
      ext t; exact hpoly t
    rw [hfun]
    have h1 : HasDerivAt
        (fun t => (dotProduct (star wHat) (H.mulVec wHat)).re +
          t * (2 * (dotProduct (star d) (H.mulVec wHat)).re))
        (2 * (dotProduct (star d) (H.mulVec wHat)).re) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const
        (2 * (dotProduct (star d) (H.mulVec wHat)).re)).const_add
        (dotProduct (star wHat) (H.mulVec wHat)).re
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (dotProduct (star d) (H.mulVec d)).re) 0 0 := by
      have hpow : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
        hasDerivAt_pow 2 (0 : ℝ)
      convert hpow.mul_const (dotProduct (star d) (H.mulVec d)).re using 1
      norm_num
    convert h1.add h2 using 1
    ring
  have hden : HasDerivAt (fun t : ℝ => uHat + t * (u - uHat)) (u - uHat) 0 := by
    simpa using ((hasDerivAt_id 0).mul_const (u - uHat)).const_add uHat
  have hq := hnum.div hden (by simpa using huHat)
  have hfun_eq : (fun t : ℝ =>
      quadOverLinComplex H (wHat + t • (w - wHat)) (uHat + t * (u - uHat))) =
      ((fun t : ℝ => (dotProduct (star (wHat + t • d)) (H.mulVec (wHat + t • d))).re) /
        fun t : ℝ => uHat + t * (u - uHat)) := by
    ext t
    rfl
  rw [hfun_eq]
  convert hq using 1
  have hd : (dotProduct (star d) (H.mulVec wHat)).re =
      (dotProduct (star w) (H.mulVec wHat)).re -
      (dotProduct (star wHat) (H.mulVec wHat)).re := by
    simp [d, star_sub, sub_dotProduct]
  unfold quadOverLinComplex
  rw [hd]
  simp only [zero_smul, add_zero, zero_mul]
  field_simp [huHat]
  ring

end Papers.arxiv_2101_07004

end
