module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Invertibility properties
   of operator matrices on Hilbert spaces", arXiv:2112.02350, https://arxiv.org/abs/2112.02350,
   DOI: https://doi.org/10.1007/s43036-023-00268-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Partial Upper Triangular Operator Matrices $T_n^d(A)$ and $T_2^d(A_{12})$

Core definitions and basic evaluation/shift API for partial upper triangular operator matrices
$T_n^d(A)$ on finite $L^2$ direct sums $\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n$
(`PiLp 2 H`) and their $2 \times 2$ specialization $T_2^d(A_{12})$ on `WithLp 2 (H₁ × H₂)`
(Equation `(1.1)`, `\label{OSNOVNI}` of Nikola Sarajlija, *Invertibility properties of operator
matrices on Hilbert spaces*, `arXiv:2112.02350`).

## Main declarations

- `Papers.arxiv_2112_02350.UpperTriangularEntries`
- `Papers.arxiv_2112_02350.zeroEntries`, `Papers.arxiv_2112_02350.zeroEntries_apply`
- `Papers.arxiv_2112_02350.upperTriangularOp`,
  `Papers.arxiv_2112_02350.upperTriangularOp_def`,
  `Papers.arxiv_2112_02350.upperTriangularOp_apply`,
  `Papers.arxiv_2112_02350.upperTriangularOp_sub_smul_one`,
  `Papers.arxiv_2112_02350.eq_upperTriangularOp`
- `Papers.arxiv_2112_02350.upperTriangularOp2`,
  `Papers.arxiv_2112_02350.upperTriangularOp2_def`,
  `Papers.arxiv_2112_02350.upperTriangularOp2_fst_apply`,
  `Papers.arxiv_2112_02350.upperTriangularOp2_snd_apply`,
  `Papers.arxiv_2112_02350.upperTriangularOp2_sub_smul_one`
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap

universe u

/-! ### 1. General $n \times n$ Partial Upper Triangular Operator Matrices $T_n^d(A)$ -/

section OperatorMatrixDefs

/-- The space $\mathcal{B}_n$ of strictly upper-triangular bounded operator entries
$A = (A_{ij})_{i < j}$ for a family of complex Banach/Hilbert spaces `H : Fin n → Type u`. -/
abbrev UpperTriangularEntries {n : ℕ} (H : Fin n → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] :=
  ∀ i j : Fin n, i < j → (H j →L[ℂ] H i)

/-- The zero tuple $\mathbf{0} \in \mathcal{B}_n$ of strictly upper-triangular entries. -/
def zeroEntries {n : ℕ} (H : Fin n → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] :
    UpperTriangularEntries H :=
  fun _ _ _ ↦ 0

/-- Evaluation of `zeroEntries` at any strictly upper-triangular index pair yields `0`. -/
@[simp, grind =]
theorem zeroEntries_apply {n : ℕ} (H : Fin n → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (i j : Fin n) (hij : i < j) :
    zeroEntries H i j hij = 0 := by
  unfold zeroEntries
  rfl

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]

/-- The partial upper triangular operator matrix $T_n^d(A)$ on `PiLp 2 H` with diagonal entries
`D : ∀ i, H i →L[ℂ] H i` and strictly upper-triangular entries `A : UpperTriangularEntries H`. -/
noncomputable def upperTriangularOp (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (A : UpperTriangularEntries H) : PiLp 2 H →L[ℂ] PiLp 2 H :=
  (PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (D i).comp (PiLp.proj (p := 2) (β := H) i) +
        ∑ j : Fin n, if hij : i < j then
          (A i j hij).comp (PiLp.proj (p := 2) (β := H) j)
        else 0)

/-- Definitional unfolding of `upperTriangularOp`. -/
theorem upperTriangularOp_def (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (A : UpperTriangularEntries H) :
    upperTriangularOp D A =
      (PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          (D i).comp (PiLp.proj (p := 2) (β := H) i) +
            ∑ j : Fin n, if hij : i < j then
              (A i j hij).comp (PiLp.proj (p := 2) (β := H) j)
            else 0) := by
  unfold upperTriangularOp
  rfl

@[simp, grind =]
theorem upperTriangularOp_apply (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (A : UpperTriangularEntries H) (x : PiLp 2 H) (i : Fin n) :
    upperTriangularOp D A x i =
      D i (x i) + ∑ j : Fin n, if hij : i < j then A i j hij (x j) else 0 := by
  rw [upperTriangularOp_def]
  change D i (x i) +
      (∑ j : Fin n, if hij : i < j then
        (A i j hij).comp (PiLp.proj (p := 2) (β := H) j)
      else 0) x = _
  rw [sum_apply]
  refine congrArg (D i (x i) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs <;> rfl

/-- Shifting $T_n^d(A)$ by $-\lambda I$ shifts each diagonal entry $D_i$ to $D_i - \lambda I$
while keeping the strictly upper-triangular entries $A$ unchanged. -/
theorem upperTriangularOp_sub_smul_one (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (A : UpperTriangularEntries H) (μ : ℂ) :
    upperTriangularOp D A - μ • (1 : PiLp 2 H →L[ℂ] PiLp 2 H) =
      upperTriangularOp (fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)) A := by
  refine DFunLike.ext _ _ fun x ↦ PiLp.ext fun i ↦ ?_
  simp only [sub_apply, smul_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.smul_apply,
    upperTriangularOp_apply]
  abel

/-- Extensionality characterization: any bounded operator `T` acting coordinatewise via `D` and `A`
equals `upperTriangularOp D A`. -/
theorem eq_upperTriangularOp {D : ∀ i : Fin n, H i →L[ℂ] H i}
    {A : UpperTriangularEntries H} {T : PiLp 2 H →L[ℂ] PiLp 2 H}
    (hT : ∀ (x : PiLp 2 H) (i : Fin n),
      T x i = D i (x i) + ∑ j : Fin n, if hij : i < j then A i j hij (x j) else 0) :
    T = upperTriangularOp D A :=
  DFunLike.ext _ _ fun x ↦ PiLp.ext fun i ↦
    (hT x i).trans (upperTriangularOp_apply D A x i).symm

end OperatorMatrixDefs

/-! ### 2. Binary $2 \times 2$ Partial Upper Triangular Operator Matrices $T_2^d(A_{12})$ -/

section OperatorMatrixTwoDefs

variable {H₁ H₂ : Type u}
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]

/-- The $2 \times 2$ partial upper triangular operator matrix $T_2^d(A_{12})$ on
`WithLp 2 (H₁ × H₂)` acting by `(x₁, x₂) ↦ (D₁ x₁ + A₁₂ x₂, D₂ x₂)`. -/
noncomputable def upperTriangularOp2 (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂)
    (A₁₂ : H₂ →L[ℂ] H₁) : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap.comp
    ((D₁.comp (WithLp.fstL 2 ℂ H₁ H₂) + A₁₂.comp (WithLp.sndL 2 ℂ H₁ H₂)).prod
      (D₂.comp (WithLp.sndL 2 ℂ H₁ H₂)))

/-- Definitional unfolding of `upperTriangularOp2`. -/
theorem upperTriangularOp2_def (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂)
    (A₁₂ : H₂ →L[ℂ] H₁) :
    upperTriangularOp2 D₁ D₂ A₁₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap.comp
        ((D₁.comp (WithLp.fstL 2 ℂ H₁ H₂) + A₁₂.comp (WithLp.sndL 2 ℂ H₁ H₂)).prod
          (D₂.comp (WithLp.sndL 2 ℂ H₁ H₂))) := by
  unfold upperTriangularOp2
  rfl

@[simp, grind =]
theorem upperTriangularOp2_fst_apply (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂)
    (A₁₂ : H₂ →L[ℂ] H₁) (x : WithLp 2 (H₁ × H₂)) :
    (upperTriangularOp2 D₁ D₂ A₁₂ x).fst = D₁ x.fst + A₁₂ x.snd := by
  unfold upperTriangularOp2
  rfl

@[simp, grind =]
theorem upperTriangularOp2_snd_apply (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂)
    (A₁₂ : H₂ →L[ℂ] H₁) (x : WithLp 2 (H₁ × H₂)) :
    (upperTriangularOp2 D₁ D₂ A₁₂ x).snd = D₂ x.snd := by
  unfold upperTriangularOp2
  rfl

/-- Shifting $T_2^d(A_{12})$ by $-\lambda I$ shifts $D_1$ and $D_2$ by $-\lambda I$. -/
theorem upperTriangularOp2_sub_smul_one (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂)
    (A₁₂ : H₂ →L[ℂ] H₁) (μ : ℂ) :
    upperTriangularOp2 D₁ D₂ A₁₂ - μ • (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) =
      upperTriangularOp2 (D₁ - μ • (1 : H₁ →L[ℂ] H₁)) (D₂ - μ • (1 : H₂ →L[ℂ] H₂)) A₁₂ := by
  refine ContinuousLinearMap.ext fun x ↦ (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [sub_eq_add_neg]; abel
  · simp [sub_eq_add_neg]

end OperatorMatrixTwoDefs

end Papers.arxiv_2112_02350
