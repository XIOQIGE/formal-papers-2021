module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Whongius, "Geometric Hamiltonian
   matrix on the analogy between geodesic equation and Schr\"{o}dinger equation",
   arXiv:2107.07288 (v1), https://arxiv.org/abs/2107.07288. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Geospin Variables and Geometric Hamiltonian Matrix: Definitions

Definitions and evaluation API for geospin variables `W_i^j` and `W_{ik}`, the geospin matrix
`W`, its diagonal/off-diagonal decomposition `W = W^(r) + W^(a)`, the geospin function `w^(r)`,
the geometric Hamiltonian matrix `\hat{H} = -i \hbar W`, its diagonal part `H^(r)`, the
geometric Hamiltonian function `H = \mathrm{tr}\,\hat{H}`, and the complex frequency/energy
eigenvalue parameters.

## Main declarations

* `Papers.arxiv_2107_07288.geospinVar`: `(1,1)` geospin variable `W_i^j = \Gamma^j_{ik} v^k`.
* `Papers.arxiv_2107_07288.geospinLower`: lowered geospin variable `W_{ik} = \Gamma^j_{ik} v_j`.
* `Papers.arxiv_2107_07288.geospinMatrix`: geospin matrix `W` with `(i, j)`-entry `W_j^i`.
* `Papers.arxiv_2107_07288.geospinDiag`, `Papers.arxiv_2107_07288.geospinOffDiag`: diagonal
  `W^(r)` and off-diagonal `W^(a)` parts of `W`.
* `Papers.arxiv_2107_07288.geospinFunction`: geospin function `w^(r) = \mathrm{tr}\,W`.
* `Papers.arxiv_2107_07288.geomHamiltonianMatrix`: `\hat{H} = -i \hbar W`.
* `Papers.arxiv_2107_07288.geomHamiltonianDiag`,
  `Papers.arxiv_2107_07288.geomHamiltonianDiag_eq_diagonal`: diagonal Hamiltonian
  `H^(r) = -i \hbar W^(r)`.
* `Papers.arxiv_2107_07288.geomHamiltonianFunction`,
  `Papers.arxiv_2107_07288.geomHamiltonianFunction_eq_sum`: geometric Hamiltonian function
  `H = \mathrm{tr}\,\hat{H} = \sum_i \hat{H}_i^i`.
* `Papers.arxiv_2107_07288.geospinEigenFreq`, `Papers.arxiv_2107_07288.geomHamiltonianEigen`:
  spectral parameters `\lambda^{(s)} + i \lambda^{(im)}` and `\lambda^{(re)}`.

## Source correspondence

* `main.tex` (`arXiv:2107.07288v1`):
  - Definition (L89-92), Theorem 1.1 (`\label{t1}`, L95-99).
  - Definition 2.1 (`\label{d1}` / `\label{eq3}`, L131-137), Definition 2.2 (`\label{d2}`,
    L142-146).
  - Section 3 Definition (L166-170), matrix convention (L171-182), spectral shift (L184-193),
    and diagonal/off-diagonal decomposition (L198-218).

## Formalization notes

See `Papers/arxiv_2107_07288/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
and `Papers/arxiv_2107_07288/Refutations.lean`.
-/

public noncomputable section

namespace Papers.arxiv_2107_07288

open Bundle CovariantDerivative Manifold Riemannian.Tensor TauCeti.Manifold
open scoped Manifold Matrix

section MatrixDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The `(1,1)` geospin variable `W_i^j = ∑ k, Γ^j_{ik} v^k` in the chart frame centred at `α`,
with upper index `j`, lower index `i`, and contravariant coordinate vector `v : Fin d → ℝ`
(`Fin (Module.finrank ℝ E) → ℝ`). Outside `(trivializationAt E (TangentSpace I) α).baseSet`,
`TauCeti.Manifold.christoffelSymbol` carries its standard junk value. -/
def geospinVar (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  ∑ k, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
    (leviCivitaConnection I M) i k j x * v k

theorem geospinVar_def (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    geospinVar (I := I) α x v i j =
      ∑ k, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
        (leviCivitaConnection I M) i k j x * v k := by
  rw [geospinVar]

/-- The `(0,2)` lowered geospin variable `W_{ik} = ∑ j, Γ^j_{ik} v_j` in the chart frame at `α`,
where `v_j = ∑ m, g_{jm} v^m` lowers `v` by `chartGramMatrix`. -/
def geospinLower (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i k : Fin (Module.finrank ℝ E)) : ℝ :=
  ∑ j, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
    (leviCivitaConnection I M) i k j x *
    (∑ m, chartGramMatrix (I := I) α x j m * v m)

theorem geospinLower_def (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    geospinLower (I := I) α x v i k =
      ∑ j, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
        (leviCivitaConnection I M) i k j x *
        (∑ m, chartGramMatrix (I := I) α x j m * v m) := by
  rw [geospinLower]

/-- The geospin matrix `W(x, v)` with row `i`, column `j` given by `W_j^i = geospinVar α x v j i`,
matching the index layout `(W v)^i = ∑ j, W_j^i v^j` of the paper's geodesic ODE `dv/dt = -W v`
and explicit matrix display. -/
def geospinMatrix (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ geospinVar (I := I) α x v j i

theorem geospinMatrix_def (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinMatrix (I := I) α x v =
      Matrix.of fun i j ↦ geospinVar (I := I) α x v j i := by
  rw [geospinMatrix]

@[simp]
theorem geospinMatrix_apply (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    geospinMatrix (I := I) α x v i j = geospinVar (I := I) α x v j i := by
  rw [geospinMatrix_def, Matrix.of_apply]

/-- The diagonal part `W^(r)` of the geospin matrix `W`. -/
def geospinDiag (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.diagonal fun i ↦ geospinMatrix (I := I) α x v i i

theorem geospinDiag_def (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinDiag (I := I) α x v =
      Matrix.diagonal fun i ↦ geospinMatrix (I := I) α x v i i := by
  rw [geospinDiag]

@[simp]
theorem geospinDiag_apply (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    geospinDiag (I := I) α x v i j =
      if i = j then geospinVar (I := I) α x v i i else 0 := by
  simp [geospinDiag_def, Matrix.diagonal_apply]

/-- The off-diagonal part `W^(a)` of the geospin matrix `W`. -/
def geospinOffDiag (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else geospinMatrix (I := I) α x v i j

theorem geospinOffDiag_def (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinOffDiag (I := I) α x v =
      Matrix.of fun i j ↦ if i = j then 0 else geospinMatrix (I := I) α x v i j := by
  rw [geospinOffDiag]

@[simp]
theorem geospinOffDiag_apply (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    geospinOffDiag (I := I) α x v i j =
      if i = j then 0 else geospinVar (I := I) α x v j i := by
  rw [geospinOffDiag_def, Matrix.of_apply, geospinMatrix_apply]

/-- The geospin function `w^(r) = ∑ i, W_i^i = tr W` in the chart at `α`. -/
def geospinFunction (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) : ℝ :=
  (geospinMatrix (I := I) α x v).trace

theorem geospinFunction_def (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinFunction (I := I) α x v = (geospinMatrix (I := I) α x v).trace := by
  rw [geospinFunction]

@[simp]
theorem geospinFunction_eq_sum (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinFunction (I := I) α x v = ∑ i, geospinVar (I := I) α x v i i := by
  rw [geospinFunction_def, Matrix.trace]
  simp

/-- The geometric Hamiltonian matrix `\hat{H} = -i \hbar W` over `ℂ`. -/
def geomHamiltonianMatrix (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℂ :=
  (-(Complex.I * (ħ : ℂ))) • (geospinMatrix (I := I) α x v).map Complex.ofReal

theorem geomHamiltonianMatrix_def (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianMatrix (I := I) ħ α x v =
      (-(Complex.I * (ħ : ℂ))) • (geospinMatrix (I := I) α x v).map Complex.ofReal := by
  rw [geomHamiltonianMatrix]

@[simp]
theorem geomHamiltonianMatrix_apply (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    geomHamiltonianMatrix (I := I) ħ α x v i j =
      -(Complex.I * (ħ : ℂ)) * (geospinVar (I := I) α x v j i : ℂ) := by
  simp [geomHamiltonianMatrix_def]

/-- The diagonal part `H^(r) = -i \hbar W^(r)` of the geometric Hamiltonian matrix. -/
def geomHamiltonianDiag (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℂ :=
  (-(Complex.I * (ħ : ℂ))) • (geospinDiag (I := I) α x v).map Complex.ofReal

theorem geomHamiltonianDiag_def (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianDiag (I := I) ħ α x v =
      (-(Complex.I * (ħ : ℂ))) • (geospinDiag (I := I) α x v).map Complex.ofReal := by
  rw [geomHamiltonianDiag]

@[simp]
theorem geomHamiltonianDiag_apply (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    geomHamiltonianDiag (I := I) ħ α x v i j =
      if i = j then -(Complex.I * (ħ : ℂ)) * (geospinVar (I := I) α x v i i : ℂ) else 0 := by
  simp only [geomHamiltonianDiag_def, Matrix.smul_apply, Matrix.map_apply, geospinDiag_apply,
    smul_eq_mul]
  split_ifs <;> simp

theorem geomHamiltonianDiag_eq_diagonal (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianDiag (I := I) ħ α x v =
      Matrix.diagonal fun i ↦ -(Complex.I * (ħ : ℂ)) * (geospinVar (I := I) α x v i i : ℂ) := by
  ext i j
  simp [geomHamiltonianDiag_apply, Matrix.diagonal_apply]

/-- The geometric Hamiltonian function `H = \mathrm{tr}\,\hat{H}`. -/
def geomHamiltonianFunction (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) : ℂ :=
  (geomHamiltonianMatrix (I := I) ħ α x v).trace

theorem geomHamiltonianFunction_def (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianFunction (I := I) ħ α x v =
      (geomHamiltonianMatrix (I := I) ħ α x v).trace := by
  rw [geomHamiltonianFunction]

@[simp]
theorem geomHamiltonianFunction_eq_sum (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianFunction (I := I) ħ α x v =
      ∑ i, geomHamiltonianMatrix (I := I) ħ α x v i i := by
  rw [geomHamiltonianFunction_def, Matrix.trace]
  rfl

end MatrixDefs

/-- Complex geometric frequency parameter `\lambda = \lambda^{(s)} + i \lambda^{(im)}`. -/
def geospinEigenFreq (lamS lamIm : ℝ) : ℂ :=
  (lamS : ℂ) + Complex.I * (lamIm : ℂ)

theorem geospinEigenFreq_def (lamS lamIm : ℝ) :
    geospinEigenFreq lamS lamIm = (lamS : ℂ) + Complex.I * (lamIm : ℂ) := by
  rw [geospinEigenFreq]

/-- Complex energy eigenvalue parameter
`\lambda^{(re)} = \hbar \lambda^{(im)} - i \hbar \lambda^{(s)}`. -/
def geomHamiltonianEigen (ħ lamS lamIm : ℝ) : ℂ :=
  (ħ : ℂ) * (lamIm : ℂ) - Complex.I * (ħ : ℂ) * (lamS : ℂ)

theorem geomHamiltonianEigen_def (ħ lamS lamIm : ℝ) :
    geomHamiltonianEigen ħ lamS lamIm =
      (ħ : ℂ) * (lamIm : ℂ) - Complex.I * (ħ : ℂ) * (lamS : ℂ) := by
  rw [geomHamiltonianEigen]

end Papers.arxiv_2107_07288

end
