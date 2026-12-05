module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Basic

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix Norms and Continuous Lohe Matrix Model Definitions

Defines the Frobenius and `L²` operator matrix norms, ensemble diameters and relative-position
functionals, and the continuous Lohe matrix model from the Gallery of Notation and Section 2.1 of
`arXiv:2110.12366v3`, proved under standard Lean axioms.

## Main declarations

- Matrix norms and ensemble functionals: `frobNorm`, `opNorm`, `ensembleDiam`, `ensembleBall`,
  `closedEnsembleBall`, `relPosDist`, `matrixMean`, `skewCoupling`, `matrixOrderParamSq`,
  `matrixPotential`, `unitaryTangentProj`.
- Continuous Lohe matrix model: `IsContinuousLoheMatrixSol`, `IsContinuousLoheRightInvSol`,
  `IsLockedState`, `ExhibitsAsymptoticStateLocking`, `ExhibitsDiscreteStateLocking`.

## Source correspondence

Corresponds to the Gallery of Notation and Section 2.1 of `main.tex`
(`arXiv:2110.12366v3`):
- Continuous Lohe matrix model `(B-1)`, `(B-4)`, Definition 2.2, and potential
  `\mathcal{V}_m`.

## Formalization notes

None in the definitions (see `Papers/arxiv_2110_12366/README.md` under `## Formalization Notes`
for theorem-level notes).
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix ComplexOrder

/-! ### Matrix Norms and Ensemble Functionals -/

section MatrixNormDefs

variable {N d : ℕ}

/-- Frobenius norm `‖A‖_F` of a complex `d × d` matrix via `Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable def frobNorm (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A

theorem frobNorm_def (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by rfl

theorem frobNorm_eq_norm (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A = (open scoped Matrix.Norms.Frobenius in ‖A‖) := by rfl

/-- Euclidean `L²` operator norm `‖A‖_op` of a complex `d × d` matrix via
`Matrix.instL2OpNormedAddCommGroup`. -/
noncomputable def opNorm (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A

theorem opNorm_def (A : Matrix (Fin d) (Fin d) ℂ) :
    opNorm A = @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A := by rfl

theorem opNorm_eq_norm (A : Matrix (Fin d) (Fin d) ℂ) :
    opNorm A = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by rfl

@[simp]
theorem frobNorm_nonneg (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNorm A := by
  rw [frobNorm_eq_norm]; open scoped Matrix.Norms.Frobenius in exact norm_nonneg A

@[simp]
theorem opNorm_nonneg (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ opNorm A := by
  rw [opNorm_eq_norm]; open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

@[simp]
theorem frobNorm_zero : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  rw [frobNorm_eq_norm]; open scoped Matrix.Norms.Frobenius in exact norm_zero

@[simp]
theorem opNorm_zero : opNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  rw [opNorm_eq_norm]; open scoped Matrix.Norms.L2Operator in exact norm_zero

@[simp]
theorem frobNorm_neg (A : Matrix (Fin d) (Fin d) ℂ) : frobNorm (-A) = frobNorm A := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact norm_neg A

@[simp]
theorem opNorm_neg (A : Matrix (Fin d) (Fin d) ℂ) : opNorm (-A) = opNorm A := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact norm_neg A

theorem frobNorm_sub_rev (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact norm_sub_rev A B

theorem opNorm_sub_rev (A B : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (A - B) = opNorm (B - A) := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact norm_sub_rev A B

theorem frobNorm_add_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact norm_add_le A B

theorem opNorm_add_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  rw [opNorm_eq_norm, opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact norm_add_le A B

theorem frobNorm_sub_le (A B C : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact norm_sub_le_norm_sub_add_norm_sub A B C

@[simp]
theorem frobNorm_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact norm_smul c A

@[simp]
theorem frobNorm_real_smul (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (r • A) = |r| * frobNorm A := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in simpa [Real.norm_eq_abs] using norm_smul r A

@[simp]
theorem opNorm_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact norm_smul c A

@[simp]
theorem frobNorm_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact Matrix.frobenius_norm_conjTranspose A

@[simp]
theorem opNorm_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    opNorm Aᴴ = opNorm A := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose A

@[simp]
theorem frobNorm_eq_zero {A : Matrix (Fin d) (Fin d) ℂ} : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_eq_norm]; open scoped Matrix.Norms.Frobenius in exact norm_eq_zero

@[simp]
theorem opNorm_eq_zero {A : Matrix (Fin d) (Fin d) ℂ} : opNorm A = 0 ↔ A = 0 := by
  rw [opNorm_eq_norm]; open scoped Matrix.Norms.L2Operator in exact norm_eq_zero

/-- Squared Frobenius norm as the real part of `\mathrm{tr}(Aᴴ A)`. -/
theorem frobNorm_sq_eq_re_trace_conjTranspose_mul (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A ^ 2 = (Aᴴ * A).trace.re := by
  rw [frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Squared Frobenius norm as the real part of `\mathrm{tr}(A Aᴴ)`. -/
theorem frobNorm_sq_eq_re_trace_mul_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A ^ 2 = (A * Aᴴ).trace.re := by
  rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.trace_mul_comm]

theorem frobNorm_mul_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in exact Matrix.frobenius_norm_mul A B

theorem opNorm_mul_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm_eq_norm, opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mul A B

theorem frobNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  simp_rw [frobNorm_eq_norm]; open scoped Matrix.Norms.Frobenius in exact norm_sum_le s f

theorem opNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  simp_rw [opNorm_eq_norm]; open scoped Matrix.Norms.L2Operator in exact norm_sum_le s f

/-- Ensemble diameter `\mathcal{D}(\mathcal{X}) := \max_{i,j} ‖X_i - X_j‖_F`. -/
noncomputable def ensembleDiam (X : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    (Finset.univ : Finset (Fin N × Fin N)).sup' h (fun p ↦ frobNorm (X p.1 - X p.2))
  else 0

theorem ensembleDiam_def (X : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ensembleDiam X =
      if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
        (Finset.univ : Finset (Fin N × Fin N)).sup' h (fun p ↦ frobNorm (X p.1 - X p.2))
      else 0 := by rfl

@[simp]
theorem ensembleDiam_nonneg (X : Fin N → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ ensembleDiam X := by
  rw [ensembleDiam_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (frobNorm_nonneg _).trans
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ frobNorm (X q.1 - X q.2)) hp)
  · exact le_rfl

theorem frobNorm_sub_le_ensembleDiam (X : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    frobNorm (X i - X j) ≤ ensembleDiam X := by
  rw [ensembleDiam_def]
  split_ifs with h
  · exact Finset.le_sup' (fun p : Fin N × Fin N ↦ frobNorm (X p.1 - X p.2))
      (Finset.mem_univ (i, j))
  · exact False.elim (h ⟨(i, j), Finset.mem_univ _⟩)

theorem ensembleDiam_le_iff [NeZero N] {X : Fin N → Matrix (Fin d) (Fin d) ℂ} {c : ℝ} :
    ensembleDiam X ≤ c ↔ ∀ i j, frobNorm (X i - X j) ≤ c := by
  rw [ensembleDiam_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_univ _), fun H p _ ↦ H p.1 p.2⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

theorem ensembleDiam_lt_iff [NeZero N] {X : Fin N → Matrix (Fin d) (Fin d) ℂ} {c : ℝ} :
    ensembleDiam X < c ↔ ∀ i j, frobNorm (X i - X j) < c := by
  rw [ensembleDiam_def]
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_univ _), fun H p _ ↦ H p.1 p.2⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

theorem exists_frobNorm_sub_eq_ensembleDiam [NeZero N] (X : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ∃ i j : Fin N, frobNorm (X i - X j) = ensembleDiam X := by
  rw [ensembleDiam_def]
  split_ifs with h
  · obtain ⟨p, _, hp⟩ :=
      Finset.exists_mem_eq_sup' h (fun q : Fin N × Fin N ↦ frobNorm (X q.1 - X q.2))
    exact ⟨p.1, p.2, hp.symm⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

/-- Open ensemble ball
`\mathcal{B}(\alpha) := \{\mathcal{X} \mid \mathcal{D}(\mathcal{X}) < \alpha\}`. -/
def ensembleBall (α : ℝ) : Set (Fin N → Matrix (Fin d) (Fin d) ℂ) :=
  {X | ensembleDiam X < α}

theorem ensembleBall_def (α : ℝ) :
    (ensembleBall α : Set (Fin N → Matrix (Fin d) (Fin d) ℂ)) = {X | ensembleDiam X < α} := by rfl

@[simp, grind =]
theorem mem_ensembleBall_iff {α : ℝ} {X : Fin N → Matrix (Fin d) (Fin d) ℂ} :
    X ∈ ensembleBall α ↔ ensembleDiam X < α := by rfl

/-- Closed ensemble ball
`\overline{\mathcal{B}(\alpha)} := \{\mathcal{X} \mid \mathcal{D}(\mathcal{X}) \le \alpha\}`. -/
def closedEnsembleBall (α : ℝ) : Set (Fin N → Matrix (Fin d) (Fin d) ℂ) :=
  {X | ensembleDiam X ≤ α}

theorem closedEnsembleBall_def (α : ℝ) :
    (closedEnsembleBall α : Set (Fin N → Matrix (Fin d) (Fin d) ℂ)) =
      {X | ensembleDiam X ≤ α} := by rfl

@[simp, grind =]
theorem mem_closedEnsembleBall_iff {α : ℝ} {X : Fin N → Matrix (Fin d) (Fin d) ℂ} :
    X ∈ closedEnsembleBall α ↔ ensembleDiam X ≤ α := by rfl

/-- Relative position distance
`d(\mathcal{U}, \tilde{\mathcal{U}}) := \max_{i,j} ‖U_i U_jᴴ - \tilde{U}_i \tilde{U}_jᴴ‖_F`. -/
noncomputable def relPosDist (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    (Finset.univ : Finset (Fin N × Fin N)).sup' h
      (fun p ↦ frobNorm (U p.1 * (U p.2)ᴴ - V p.1 * (V p.2)ᴴ))
  else 0

theorem relPosDist_def (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    relPosDist U V =
      if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
        (Finset.univ : Finset (Fin N × Fin N)).sup' h
          (fun p ↦ frobNorm (U p.1 * (U p.2)ᴴ - V p.1 * (V p.2)ᴴ))
      else 0 := by rfl

@[simp]
theorem relPosDist_nonneg (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ relPosDist U V := by
  rw [relPosDist_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (frobNorm_nonneg _).trans
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ frobNorm (U q.1 * (U q.2)ᴴ - V q.1 * (V q.2)ᴴ)) hp)
  · exact le_rfl

@[simp]
theorem relPosDist_self (U : Fin N → Matrix (Fin d) (Fin d) ℂ) : relPosDist U U = 0 := by
  rw [relPosDist_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro p _; simp
    · obtain ⟨p, hp⟩ := h
      exact le_trans (by simp)
        (Finset.le_sup' (fun q : Fin N × Fin N ↦ frobNorm (U q.1 * (U q.2)ᴴ - U q.1 * (U q.2)ᴴ)) hp)
  · rfl

theorem relPosDist_comm (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    relPosDist U V = relPosDist V U := by
  rw [relPosDist_def, relPosDist_def]
  split_ifs with h
  · exact Finset.sup'_congr h rfl fun p _ ↦ frobNorm_sub_rev _ _
  · rfl

theorem frobNorm_relPos_le_relPosDist (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    frobNorm (U i * (U j)ᴴ - V i * (V j)ᴴ) ≤ relPosDist U V := by
  rw [relPosDist_def]
  split_ifs with h
  · exact Finset.le_sup'
      (fun p : Fin N × Fin N ↦ frobNorm (U p.1 * (U p.2)ᴴ - V p.1 * (V p.2)ᴴ))
      (Finset.mem_univ (i, j))
  · exact False.elim (h ⟨(i, j), Finset.mem_univ _⟩)

theorem relPosDist_le_iff [NeZero N] {U V : Fin N → Matrix (Fin d) (Fin d) ℂ} {c : ℝ} :
    relPosDist U V ≤ c ↔ ∀ i j, frobNorm (U i * (U j)ᴴ - V i * (V j)ᴴ) ≤ c := by
  rw [relPosDist_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_univ _), fun H p _ ↦ H p.1 p.2⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

theorem relPosDist_triangle [NeZero N] (U V W : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    relPosDist U W ≤ relPosDist U V + relPosDist V W := by
  rw [relPosDist_le_iff]
  intro i j
  exact (frobNorm_sub_le _ (V i * (V j)ᴴ) _).trans
    (add_le_add (frobNorm_relPos_le_relPosDist U V i j) (frobNorm_relPos_le_relPosDist V W i j))

theorem exists_frobNorm_relPos_eq_relPosDist [NeZero N]
    (U V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ∃ i j : Fin N, frobNorm (U i * (U j)ᴴ - V i * (V j)ᴴ) = relPosDist U V := by
  rw [relPosDist_def]
  split_ifs with h
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' h
      (fun q : Fin N × Fin N ↦ frobNorm (U q.1 * (U q.2)ᴴ - V q.1 * (V q.2)ᴴ))
    exact ⟨p.1, p.2, hp.symm⟩
  · exact False.elim (h ⟨(0, 0), Finset.mem_univ _⟩)

/-- Ensemble centroid `U_c := \frac{1}{N} \sum_{j=1}^N U_j`. -/
noncomputable def matrixMean (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((N : ℂ)⁻¹) • ∑ j : Fin N, U j

theorem matrixMean_def (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matrixMean U = ((N : ℂ)⁻¹) • ∑ j : Fin N, U j := by rfl

/-- Skew-Hermitian coupling matrix `\Delta_i := \frac{1}{2}(U_c U_iᴴ - U_i U_cᴴ)`. -/
noncomputable def skewCoupling (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((2 : ℂ)⁻¹) • (matrixMean U * (U i)ᴴ - U i * (matrixMean U)ᴴ)

theorem skewCoupling_def (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    skewCoupling U i = ((2 : ℂ)⁻¹) • (matrixMean U * (U i)ᴴ - U i * (matrixMean U)ᴴ) := by rfl

/-- `skewCoupling U i` is skew-Hermitian: `(skewCoupling U i)ᴴ = -skewCoupling U i`. -/
theorem conjTranspose_skewCoupling (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    (skewCoupling U i)ᴴ = -skewCoupling U i := by
  rw [skewCoupling_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  rw [h2, ← smul_neg, neg_sub]

/-- Summation formula `\Delta_i = \frac{1}{2N} \sum_j (U_j U_iᴴ - U_i U_jᴴ)`. -/
theorem skewCoupling_eq_sum (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    skewCoupling U i =
      ((2 * (N : ℂ))⁻¹) • ∑ j : Fin N, (U j * (U i)ᴴ - U i * (U j)ᴴ) := by
  rw [skewCoupling_def, matrixMean_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hN : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
  rw [hN, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, mul_inv_rev, mul_comm ((N : ℂ)⁻¹)]

/-- `skewCoupling` is invariant under right-translation by a unitary matrix. -/
theorem skewCoupling_mul_unitary (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    {L : Matrix (Fin d) (Fin d) ℂ} (hL : L ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    skewCoupling (fun k ↦ U k * L) i = skewCoupling U i := by
  rw [skewCoupling_eq_sum, skewCoupling_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hLL : L * Lᴴ = 1 := hL.2
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L Lᴴ, hLL, Matrix.one_mul, ← Matrix.mul_assoc L Lᴴ, hLL, Matrix.one_mul]

/-- The matrix exponential of a skew-Hermitian matrix is unitary. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp A * (NormedSpace.exp A)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- `(-(i * r) • H)` is skew-Hermitian when `H` is Hermitian. -/
theorem conjTranspose_neg_I_smul_of_isHermitian {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    (-(Complex.I * (r : ℂ)) • H)ᴴ = -(-(Complex.I * (r : ℂ)) • H) := by
  rw [Matrix.conjTranspose_smul, hH.eq]
  have hc : star (-(Complex.I * (r : ℂ))) = Complex.I * (r : ℂ) := by simp
  rw [hc, neg_smul, neg_neg]

/-- `\exp(-i r H)` is unitary when `H` is Hermitian. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  exp_mem_unitaryGroup_of_skewHermitian (conjTranspose_neg_I_smul_of_isHermitian hH r)

end MatrixNormDefs

/-! ### Continuous Lohe Matrix Model (Section 2.1) -/

section ContinuousLoheMatrixDefs

variable {N d : ℕ}

/-- A family `U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ` solves the continuous Lohe matrix ODE
`U_i'(t) = (-i H_i + \kappa \Delta_i(U(t))) U_i(t)` on `[0, \infty)` (`(B-1)` / `(B-3-0)`). -/
def IsContinuousLoheMatrixSol (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ : ℝ)
    (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  open scoped Matrix.Norms.Frobenius in
  (∀ i : Fin N, ContinuousOn (U i) (Set.Ici 0)) ∧
    ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      HasDerivAt (U i)
        ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t) t

theorem isContinuousLoheMatrixSol_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ : ℝ)
    (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) :
    IsContinuousLoheMatrixSol H κ U =
      (open scoped Matrix.Norms.Frobenius in
        (∀ i : Fin N, ContinuousOn (U i) (Set.Ici 0)) ∧
          ∀ i : Fin N, ∀ t : ℝ, 0 < t →
            HasDerivAt (U i)
              ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t) t) := by
  rfl

@[simp]
theorem isContinuousLoheMatrixSol_iff {H : Fin N → Matrix (Fin d) (Fin d) ℂ} {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} :
    IsContinuousLoheMatrixSol H κ U ↔
      (open scoped Matrix.Norms.Frobenius in
        (∀ i : Fin N, ContinuousOn (U i) (Set.Ici 0)) ∧
          ∀ i : Fin N, ∀ t : ℝ, 0 < t →
            HasDerivAt (U i)
              ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t) t) := by
  rfl

/-- Right-invariant form `\dot{U}_i U_iᴴ = -i H_i + \kappa \Delta_i(U)` of `(B-1)`. -/
def IsContinuousLoheRightInvSol (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ : ℝ)
    (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  open scoped Matrix.Norms.Frobenius in
  (∀ i : Fin N, ContinuousOn (U i) (Set.Ici 0)) ∧
    ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      ∃ V : Matrix (Fin d) (Fin d) ℂ,
        HasDerivAt (U i) V t ∧
          V * (U i t)ᴴ = -(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i

theorem isContinuousLoheRightInvSol_def (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (κ : ℝ)
    (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) :
    IsContinuousLoheRightInvSol H κ U =
      (open scoped Matrix.Norms.Frobenius in
        (∀ i : Fin N, ContinuousOn (U i) (Set.Ici 0)) ∧
          ∀ i : Fin N, ∀ t : ℝ, 0 < t →
            ∃ V : Matrix (Fin d) (Fin d) ℂ,
              HasDerivAt (U i) V t ∧
                V * (U i t)ᴴ =
                  -(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) := by
  rfl

@[simp]
theorem isContinuousLoheRightInvSol_iff {H : Fin N → Matrix (Fin d) (Fin d) ℂ} {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} :
    IsContinuousLoheRightInvSol H κ U ↔
      (open scoped Matrix.Norms.Frobenius in
        (∀ i : Fin N, ContinuousOn (U i) (Set.Ici 0)) ∧
          ∀ i : Fin N, ∀ t : ℝ, 0 < t →
            ∃ V : Matrix (Fin d) (Fin d) ℂ,
              HasDerivAt (U i) V t ∧
                V * (U i t)ᴴ =
                  -(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) := by
  rfl

/-- Continuous-time locked state (Definition 2.2(i)):
`U_i(t) U_j(t)ᴴ = U_i(0) U_j(0)ᴴ` for all `t > 0` and `i, j`. -/
def IsLockedState (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin N, ∀ t : ℝ, 0 < t → U i t * (U j t)ᴴ = U i 0 * (U j 0)ᴴ

theorem isLockedState_def (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) :
    IsLockedState U =
      (∀ i j : Fin N, ∀ t : ℝ, 0 < t → U i t * (U j t)ᴴ = U i 0 * (U j 0)ᴴ) := by rfl

@[simp, grind =]
theorem isLockedState_iff {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} :
    IsLockedState U ↔ ∀ i j : Fin N, ∀ t : ℝ, 0 < t → U i t * (U j t)ᴴ = U i 0 * (U j 0)ᴴ := by
  rfl

/-- Continuous-time asymptotic state-locking (Definition 2.2(ii)):
`\lim_{t \to \infty} U_i(t) U_j(t)ᴴ` exists (with respect to the Frobenius norm topology) for all
`i, j`. -/
def ExhibitsAsymptoticStateLocking (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  open scoped Matrix.Norms.Frobenius in
  ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
    Tendsto (fun t ↦ U i t * (U j t)ᴴ) atTop (𝓝 L)

theorem exhibitsAsymptoticStateLocking_def (U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ) :
    ExhibitsAsymptoticStateLocking U =
      (open scoped Matrix.Norms.Frobenius in
        ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
          Tendsto (fun t ↦ U i t * (U j t)ᴴ) atTop (𝓝 L)) := by rfl

@[simp, grind =]
theorem exhibitsAsymptoticStateLocking_iff {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} :
    ExhibitsAsymptoticStateLocking U ↔
      (open scoped Matrix.Norms.Frobenius in
        ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
          Tendsto (fun t ↦ U i t * (U j t)ᴴ) atTop (𝓝 L)) := by rfl

/-- Discrete-time asymptotic state-locking: `\lim_{n \to \infty} U_i(n) U_j(n)ᴴ` exists for all
`i, j`. -/
def ExhibitsDiscreteStateLocking (U : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  open scoped Matrix.Norms.Frobenius in
  ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
    Tendsto (fun n ↦ U n i * (U n j)ᴴ) atTop (𝓝 L)

theorem exhibitsDiscreteStateLocking_def (U : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ExhibitsDiscreteStateLocking U =
      (open scoped Matrix.Norms.Frobenius in
        ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
          Tendsto (fun n ↦ U n i * (U n j)ᴴ) atTop (𝓝 L)) := by rfl

@[simp, grind =]
theorem exhibitsDiscreteStateLocking_iff {U : ℕ → Fin N → Matrix (Fin d) (Fin d) ℂ} :
    ExhibitsDiscreteStateLocking U ↔
      (open scoped Matrix.Norms.Frobenius in
        ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
          Tendsto (fun n ↦ U n i * (U n j)ᴴ) atTop (𝓝 L)) := by rfl

/-- Squared order parameter
`R_m^2 := \frac{1}{N^2} \sum_{i,j} \mathrm{Re}\,\mathrm{tr}(U_iᴴ U_j)` for the homogeneous Lohe
matrix model. -/
noncomputable def matrixOrderParamSq (U : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ((U i)ᴴ * U j).trace.re

theorem matrixOrderParamSq_def (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matrixOrderParamSq U =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ((U i)ᴴ * U j).trace.re := by rfl

/-- Potential `\mathcal{V}_m(\mathcal{U}) := -\frac{\kappa}{2} N R_m^2` for `(B-4)`. -/
noncomputable def matrixPotential (κ : ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  -(κ / 2) * (N : ℝ) * matrixOrderParamSq U

theorem matrixPotential_def (κ : ℝ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    matrixPotential κ U = -(κ / 2) * (N : ℝ) * matrixOrderParamSq U := by rfl

/-- Orthogonal projection `\Pi_{T_U \mathbf{U}(d)}(Y) = \frac{1}{2}(Y - U Yᴴ U)` onto the real
tangent space `T_U \mathbf{U}(d)`. -/
noncomputable def unitaryTangentProj (U Y : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((2 : ℂ)⁻¹) • (Y - U * Yᴴ * U)

theorem unitaryTangentProj_def (U Y : Matrix (Fin d) (Fin d) ℂ) :
    unitaryTangentProj U Y = ((2 : ℂ)⁻¹) • (Y - U * Yᴴ * U) := by rfl

end ContinuousLoheMatrixDefs

end Papers.arxiv_2110_12366
