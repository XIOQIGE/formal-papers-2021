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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2101_06434.CirculantConditionII
public import Papers.arxiv_2101_06434.LagrangeStiffness

/-!
# Finite-Element Geometric Projector, Dilation Determinant, and Condition `(i)`–`(ii)`

Formalization of Section 5.3 (`\label{sec:geometric_projector}`, lines 1555–1701) and Section
5.4(2) (lines 1731–1735) of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under
standard Lean axioms.

## Main declarations

* `femSpaceV_mono_two_mul`, `femSpaceW_mono_two_mul`, `geomProlongationMatrix`,
  `femInteriorBasis_eq_sum_geomProlongationMatrix`,
  `galerkin_femStiffnessMatrix_geomProlongationMatrix`: dyadic FEM subspace nesting
  $W_m^{(r)} \subseteq W_{2m}^{(r)}$ (`\label{eq:inclusion_spaces}`), canonical nodal prolongation
  matrix `geomProlongationMatrix` built via `Matrix.nodalProlongationMatrix`
  (`\label{eq:jcolumn_P}`), two-scale refinement of `femInteriorBasis`, and exact variational
  Galerkin identity $P^\top K_{2m}^{(r)} P = K_m^{(r)}$.
* `geomProjectorCoeff`, `geomProjectorSymbol`, `isTrigPolySymbol_geomProjectorSymbol`,
  `symbolFourierCoeff_geomProjectorSymbol`,
  `geomProlongationMatrix_eq_toeplitzProjector_submatrix`: Fourier coefficient blocks
  $\hat{b}_{-2}, \hat{b}_{-1}, \hat{b}_0, \hat{b}_1, \hat{b}_2$, symbol $\mathbf{p}_{G_r}(\theta)$
  (`\label{eq:pol_cristina}`), and exact block-Toeplitz cut factorization
  $P = [T_{2m}(\mathbf{p}_{G_r})(K^{\mathrm{Even}}_{2m, m} \otimes I_r)]_-$
  (`\label{eqn:form_project}`).
* `geomProjectorSymbol_zero_mulVec_one`, `geomProjectorSymbol_pi_mulVec_one`,
  `det_geomProjectorSymbol`, `det_geomProjectorSymbol_ne_zero`, `isUnit_geomProjectorSymbol_zero`:
  complete proof of Lemma 5.3 (`\label{lemma:verify_p_cristina}`) and the exact determinant formula
  $\det(\mathbf{p}_{G_r}(\theta)) = e^{-ir\theta}(e^{i\theta} + 1)^{r + 1} / 2^{r(r + 1) / 2}$ for
  all $r \ge 1$.
* `det_conjTranspose_mul_geomProjectorSymbol`,
  `det_geomProjectorSymbol_add_pi_mul_conjTranspose`,
  `exists_geomProjectorSymbol_det_gram_discrepancy`,
  `satisfiesSymbolConditionI_geomProjectorSymbol`,
  `satisfiesSymbolConditionII_geomProjectorSymbol`, `geomProjectorSymbol_two`: exact Gram-block
  determinants, $r = 2, \theta = \pi / 2$ witness for the line-1691 $\det(P^{\mathrm{H}} P)$ vs.
  $(\det P)^2$ discrepancy, uniform Condition `(i)` and Condition `(ii)` for all $r \ge 1$, and
  closed-form $r = 2$ matrix formula.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`):
* `\label{sec:geometric_projector}`, `\label{eq:inclusion_spaces}`–`\label{eq:pol_cristina}`
  (lines 1555–1648): `femSpaceV_mono_two_mul`, `femSpaceW_mono_two_mul`, `geomProlongationMatrix`,
  `femInteriorBasis_eq_sum_geomProlongationMatrix`, `geomProjectorCoeff`, `geomProjectorSymbol`,
  `geomProlongationMatrix_eq_toeplitzProjector_submatrix`.
* `\label{lemma:verify_p_cristina}` & lines 1687–1701: `geomProjectorSymbol_zero_mulVec_one`,
  `geomProjectorSymbol_pi_mulVec_one`, `det_geomProjectorSymbol`, `isUnit_geomProjectorSymbol_zero`,
  `det_conjTranspose_mul_geomProjectorSymbol`, `exists_geomProjectorSymbol_det_gram_discrepancy`,
  `satisfiesSymbolConditionI_geomProjectorSymbol`, `satisfiesSymbolConditionII_geomProjectorSymbol`.
* Section 5.4(2) (lines 1731–1735): `det_geomProjectorSymbol_add_pi_mul_conjTranspose`.

## Formalization notes

* On lines 1691 and 1697 of `arXiv:2101.06434v2`, the Gram-block determinants are written as
  $\det(\mathbf{p}_{G_r}(\theta)^{\mathrm{H}} \mathbf{p}_{G_r}(\theta)) =
  \det(\mathbf{p}_{G_r}(\theta))^2 = e^{-2ri\theta}(e^{i\theta} + 1)^{2(r + 1)} / 2^{r(r + 1)}$
  instead of $|\det(\mathbf{p}_{G_r}(\theta))|^2 = (2 + 2\cos\theta)^{r + 1} / 2^{r(r + 1)}$. At
  $r = 2, \theta = \pi / 2$, $\det(\mathbf{p}_{G_2}(\pi / 2)^{\mathrm{H}}
  \mathbf{p}_{G_2}(\pi / 2)) = 1 / 8$ whereas $(\det \mathbf{p}_{G_2}(\pi / 2))^2 = -i / 8 \ne
  1 / 8$ (`exists_geomProjectorSymbol_det_gram_discrepancy`); the nonnegativity and distinct-zero
  conclusions used to deduce Condition `(i)` remain valid via
  `det_conjTranspose_mul_geomProjectorSymbol`.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Dyadic Mesh Nesting $W_m^{(r)} \subseteq W_{2m}^{(r)}$ and Nodal Prolongation -/

section MeshNestingAndProlongation

/-- Dyadic refinement inclusion $V_n^{(r)} \subseteq V_{2n}^{(r)}$ for all $n, r \in \mathbb{N}$. -/
theorem femSpaceV_mono_two_mul (n r : ℕ) : femSpaceV n r ≤ femSpaceV (2 * n) r := by
  intro σ hσ
  rw [mem_femSpaceV_iff] at hσ ⊢
  intro m'
  have hn_pos : 0 < n := by have := m'.isLt; omega
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2n : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos two_pos hn_pos
  let m : Fin n := ⟨m'.val / 2, Nat.div_lt_of_lt_mul (by linarith [m'.isLt])⟩
  rcases hσ m with ⟨p, hp_deg, hp_eq⟩
  refine ⟨p, hp_deg, fun x hx ↦ hp_eq x ⟨?_, ?_⟩⟩
  · refine le_trans ?_ hx.1
    rw [div_le_div_iff₀ hn h2n]
    have hdiv : 2 * (m'.val / 2) ≤ m'.val := Nat.mul_div_le m'.val 2
    have hdiv_r : (2 : ℝ) * (m.val : ℝ) ≤ (m'.val : ℝ) := by exact_mod_cast hdiv
    push_cast; nlinarith
  · refine hx.2.trans ?_
    rw [div_le_div_iff₀ h2n hn]
    have hdiv : m'.val + 1 ≤ 2 * (m'.val / 2 + 1) := by omega
    have hdiv_r : (m'.val : ℝ) + 1 ≤ 2 * ((m.val : ℝ) + 1) := by exact_mod_cast hdiv
    push_cast; nlinarith

/-- Dyadic refinement inclusion $W_n^{(r)} \subseteq W_{2n}^{(r)}$
(`\label{eq:inclusion_spaces}`). -/
theorem femSpaceW_mono_two_mul (n r : ℕ) : femSpaceW n r ≤ femSpaceW (2 * n) r := fun _ hσ ↦ by
  rw [mem_femSpaceW_iff] at hσ ⊢
  exact ⟨femSpaceV_mono_two_mul n r hσ.1, hσ.2⟩

/-- Canonical geometric finite-element prolongation matrix
$P : \mathbb{R}^{mr - 1} \to \mathbb{R}^{2mr - 1}$ representing the natural inclusion
$\mathcal{P} : W_m^{(r)} \hookrightarrow W_{2m}^{(r)}$ in the interior Lagrangian nodal bases,
defined directly via `Matrix.nodalProlongationMatrix` (`\label{eq:jcolumn_P}`). -/
noncomputable def geomProlongationMatrix (m r : ℕ) [NeZero m] [NeZero r] :
    Matrix (Fin (2 * m * r - 1)) (Fin (m * r - 1)) ℝ :=
  Matrix.nodalProlongationMatrix
    (fun i : Fin (2 * m * r - 1) ↦
      (⟨femKnot (2 * m) r (femInteriorIndex i),
        femKnot_mem_Icc (2 * m) r (femInteriorIndex i)⟩ : Set.Icc (0 : ℝ) 1))
    (fun i x ↦ femInteriorBasis (2 * m) r i x)
    (fun j x ↦ femInteriorBasis m r j x)

/-- Unfolded definition of `geomProlongationMatrix`. -/
theorem geomProlongationMatrix_def (m r : ℕ) [NeZero m] [NeZero r] :
    geomProlongationMatrix m r = Matrix.nodalProlongationMatrix
      (fun i : Fin (2 * m * r - 1) ↦
        (⟨femKnot (2 * m) r (femInteriorIndex i),
          femKnot_mem_Icc (2 * m) r (femInteriorIndex i)⟩ : Set.Icc (0 : ℝ) 1))
      (fun i x ↦ femInteriorBasis (2 * m) r i x)
      (fun j x ↦ femInteriorBasis m r j x) := by rfl

/-- Column evaluation formula `(P)_{i, j} = \phi_{j + 1}^{m, r}(\xi_{i + 1}^{2m, r})`
(`\label{eq:jcolumn_P}`). -/
theorem geomProlongationMatrix_apply (m r : ℕ) [NeZero m] [NeZero r]
    (i : Fin (2 * m * r - 1)) (j : Fin (m * r - 1)) :
    geomProlongationMatrix m r i j =
      femInteriorBasis m r j
        ⟨femKnot (2 * m) r (femInteriorIndex i),
          femKnot_mem_Icc (2 * m) r (femInteriorIndex i)⟩ := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  rw [geomProlongationMatrix_def, Matrix.nodalProlongationMatrix_apply_of_diag_one]
  intro k
  simp [femInteriorBasis_apply, femNodalBasis_femKnot]

/-- Two-scale refinement relation (`lines 1582–1587`): every coarse interior basis function
$\phi_j^{m, r}$ expands in the fine interior basis $\{\phi_i^{2m, r}\}_i$ with coefficients given by
column $j$ of `geomProlongationMatrix m r`. -/
theorem femInteriorBasis_eq_sum_geomProlongationMatrix (m r : ℕ) [NeZero m] [NeZero r]
    (j : Fin (m * r - 1)) :
    femInteriorBasis m r j = ∑ i : Fin (2 * m * r - 1),
      geomProlongationMatrix m r i j • femInteriorBasis (2 * m) r i := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hmem : femInteriorBasis m r j ∈ femSpaceW (2 * m) r :=
    femSpaceW_mono_two_mul m r (femInteriorBasis_mem_femSpaceW m r j)
  conv_lhs => rw [eq_sum_femInteriorBasis (2 * m) r hmem]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [geomProlongationMatrix_apply]

/-- Prolongation identity $\mathcal{P} v = v$ (`lines 1576–1580`): for any coarse coefficient vector
`c`, the coarse FEM function $\sum_j c_j \phi_j^{m, r}$ equals the fine FEM function with nodal
coefficient vector `geomProlongationMatrix m r *ᵥ c`. -/
theorem sum_geomProlongationMatrix_mulVec_smul (m r : ℕ) [NeZero m] [NeZero r]
    (c : Fin (m * r - 1) → ℝ) :
    ∑ i : Fin (2 * m * r - 1), (geomProlongationMatrix m r *ᵥ c) i • femInteriorBasis (2 * m) r i =
      ∑ j : Fin (m * r - 1), c j • femInteriorBasis m r j := by
  simp_rw [mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [femInteriorBasis_eq_sum_geomProlongationMatrix m r j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Exact variational Galerkin coarse-grid stiffness identity
$(P_m^{(r)})^\top K_{2m}^{(r)} P_m^{(r)} = K_m^{(r)}$ induced by
$W_m^{(r)} \subseteq W_{2m}^{(r)}$. -/
theorem galerkin_femStiffnessMatrix_geomProlongationMatrix (m r : ℕ) [NeZero m] [NeZero r] :
    (geomProlongationMatrix m r)ᵀ * femStiffnessMatrix (2 * m) r * geomProlongationMatrix m r =
      femStiffnessMatrix m r := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  ext j₁ j₂
  have h1 := femInteriorBasis_eq_sum_geomProlongationMatrix m r j₁
  have h2 := femInteriorBasis_eq_sum_geomProlongationMatrix m r j₂
  have hb1 : (⟨femInteriorBasis m r j₁,
      femSpaceV_mono_two_mul m r (femInteriorBasis_mem_femSpaceV m r j₁)⟩ :
        femSpaceV (2 * m) r) =
      ∑ i₁ : Fin (2 * m * r - 1), geomProlongationMatrix m r i₁ j₁ •
        ⟨femInteriorBasis (2 * m) r i₁, femInteriorBasis_mem_femSpaceV (2 * m) r i₁⟩ := by
    apply Subtype.ext
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
  have hb2 : (⟨femInteriorBasis m r j₂,
      femSpaceV_mono_two_mul m r (femInteriorBasis_mem_femSpaceV m r j₂)⟩ :
        femSpaceV (2 * m) r) =
      ∑ i₂ : Fin (2 * m * r - 1), geomProlongationMatrix m r i₂ j₂ •
        ⟨femInteriorBasis (2 * m) r i₂, femInteriorBasis_mem_femSpaceV (2 * m) r i₂⟩ := by
    apply Subtype.ext
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h2
  have hint_coarse_fine :
      femEnergyForm m r ⟨femInteriorBasis m r j₂, femInteriorBasis_mem_femSpaceV m r j₂⟩
        ⟨femInteriorBasis m r j₁, femInteriorBasis_mem_femSpaceV m r j₁⟩ =
      femEnergyForm (2 * m) r
        ⟨femInteriorBasis m r j₂,
          femSpaceV_mono_two_mul m r (femInteriorBasis_mem_femSpaceV m r j₂)⟩
        ⟨femInteriorBasis m r j₁,
          femSpaceV_mono_two_mul m r (femInteriorBasis_mem_femSpaceV m r j₁)⟩ := by
    rw [femEnergyForm_eq_integral_deriv, femEnergyForm_eq_integral_deriv]
  symm
  conv_lhs =>
    rw [femStiffnessMatrix_apply, hint_coarse_fine, hb2, hb1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [transpose_apply, femStiffnessMatrix_apply]
  ring

end MeshNestingAndProlongation

/-! ### 2. Fourier Blocks $\hat{b}_s$ and Block-Toeplitz Cut Factorization -/

section SymbolAndToeplitzFactorization

/-- Matrix Fourier coefficient blocks $\hat{b}_s \in \mathbb{C}^{r \times r}$ ($s \in \mathbb{Z}$)
of the geometric projector symbol $\mathbf{p}_{G_r}(\theta)$ (`\label{eq:pol_cristina}`,
lines 1594–1648). -/
noncomputable def geomProjectorCoeff (s : ℤ) (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun α β ↦
    if s = -1 then
      (((refLagrangePoly r β.succ).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
    else if s = 0 then
      (((refLagrangePoly r β.succ).eval (((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
    else if s = 1 then
      if β.val + 1 = r then
        (((refLagrangePoly r 0).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
      else 0
    else if s = 2 then
      if β.val + 1 = r then
        (((refLagrangePoly r 0).eval (((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
      else 0
    else 0

/-- Unfolded definition of `geomProjectorCoeff`. -/
theorem geomProjectorCoeff_def (s : ℤ) (r : ℕ) :
    geomProjectorCoeff s r = of fun α β ↦
      if s = -1 then
        (((refLagrangePoly r β.succ).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
      else if s = 0 then
        (((refLagrangePoly r β.succ).eval (((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
      else if s = 1 then
        if β.val + 1 = r then
          (((refLagrangePoly r 0).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
        else 0
      else if s = 2 then
        if β.val + 1 = r then
          (((refLagrangePoly r 0).eval (((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
        else 0
      else 0 := by rfl

/-- Entrywise evaluation of `geomProjectorCoeff`. -/
@[simp, grind =] theorem geomProjectorCoeff_apply (s : ℤ) (r : ℕ) (α β : Fin r) :
    geomProjectorCoeff s r α β =
      if s = -1 then
        (((refLagrangePoly r β.succ).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
      else if s = 0 then
        (((refLagrangePoly r β.succ).eval (((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
      else if s = 1 then
        if β.val + 1 = r then
          (((refLagrangePoly r 0).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
        else 0
      else if s = 2 then
        if β.val + 1 = r then
          (((refLagrangePoly r 0).eval (((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)
        else 0
      else 0 := by rfl

/-- In `\eqref{eq:pol_cristina}` (line 1599), $\hat{b}_{-2} = 0_{r \times r}$. -/
@[simp] theorem geomProjectorCoeff_neg_two (r : ℕ) : geomProjectorCoeff (-2) r = 0 := by
  ext α β; simp [geomProjectorCoeff_apply]

/-- `geomProjectorCoeff s r` vanishes outside `s ∈ {-1, 0, 1, 2}`. -/
theorem geomProjectorCoeff_eq_zero_of_not_mem {s : ℤ}
    (hs : s ∉ ({-1, 0, 1, 2} : Finset ℤ)) (r : ℕ) :
    geomProjectorCoeff s r = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  ext α β; simp [geomProjectorCoeff_apply, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

/-- Matrix-valued trigonometric polynomial symbol $\mathbf{p}_{G_r}(\theta)$ of the finite-element
geometric prolongation operator (`\label{eq:pol_cristina}`, line 1595). -/
noncomputable def geomProjectorSymbol (r : ℕ) (θ : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  geomProjectorCoeff 0 r +
    Complex.exp (Complex.I * (θ : ℂ)) • geomProjectorCoeff 1 r +
    Complex.exp (-Complex.I * (θ : ℂ)) • geomProjectorCoeff (-1) r +
    Complex.exp (2 * Complex.I * (θ : ℂ)) • geomProjectorCoeff 2 r

/-- Unfolded definition of `geomProjectorSymbol`. -/
theorem geomProjectorSymbol_def (r : ℕ) (θ : ℝ) :
    geomProjectorSymbol r θ = geomProjectorCoeff 0 r +
      Complex.exp (Complex.I * (θ : ℂ)) • geomProjectorCoeff 1 r +
      Complex.exp (-Complex.I * (θ : ℂ)) • geomProjectorCoeff (-1) r +
      Complex.exp (2 * Complex.I * (θ : ℂ)) • geomProjectorCoeff 2 r := by rfl

/-- Five-mode expansion of `geomProjectorSymbol` matching `\eqref{eq:pol_cristina}` verbatim
including $\hat{b}_{-2} e^{-2i\theta}$ ($\hat{b}_{-2} = 0$). -/
theorem geomProjectorSymbol_eq_five_modes (r : ℕ) (θ : ℝ) :
    geomProjectorSymbol r θ = geomProjectorCoeff 0 r +
      Complex.exp (Complex.I * (θ : ℂ)) • geomProjectorCoeff 1 r +
      Complex.exp (-Complex.I * (θ : ℂ)) • geomProjectorCoeff (-1) r +
      Complex.exp (2 * Complex.I * (θ : ℂ)) • geomProjectorCoeff 2 r +
      Complex.exp (-2 * Complex.I * (θ : ℂ)) • geomProjectorCoeff (-2) r := by
  simp [geomProjectorSymbol_def]

/-- Finite Fourier sum representation of `geomProjectorSymbol`. -/
theorem geomProjectorSymbol_eq_sum (r : ℕ) (θ : ℝ) :
    geomProjectorSymbol r θ = ∑ s ∈ ({-1, 0, 1, 2} : Finset ℤ),
      Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) • geomProjectorCoeff s r := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, geomProjectorSymbol_def]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Int.cast_zero, mul_zero,
    zero_mul, Complex.exp_zero, one_smul, Int.cast_ofNat]
  rw [show Complex.I * (2 : ℂ) * (θ : ℂ) = 2 * Complex.I * (θ : ℂ) by ring]
  abel

/-- `geomProjectorSymbol r` is a matrix-valued trigonometric polynomial symbol. -/
theorem isTrigPolySymbol_geomProjectorSymbol (r : ℕ) :
    IsTrigPolySymbol (geomProjectorSymbol r) :=
  (isTrigPolySymbol_iff _).mpr
    ⟨{-1, 0, 1, 2}, fun s ↦ geomProjectorCoeff s r, geomProjectorSymbol_eq_sum r⟩

/-- Continuity of `geomProjectorSymbol r`. -/
theorem continuous_geomProjectorSymbol (r : ℕ) : Continuous (geomProjectorSymbol r) :=
  (isTrigPolySymbol_geomProjectorSymbol r).continuous

/-- `2π`-periodicity of `geomProjectorSymbol r`. -/
theorem periodic_geomProjectorSymbol (r : ℕ) :
    Function.Periodic (geomProjectorSymbol r) (2 * Real.pi) :=
  (isTrigPolySymbol_geomProjectorSymbol r).periodic

/-- Exact recovery of `geomProjectorCoeff j r` as the `j`-th Fourier coefficient of
`geomProjectorSymbol r`. -/
theorem symbolFourierCoeff_geomProjectorSymbol (r : ℕ) (j : ℤ) :
    symbolFourierCoeff (geomProjectorSymbol r) j = geomProjectorCoeff j r := by
  rw [funext (geomProjectorSymbol_eq_sum r), symbolFourierCoeff_trigPoly]
  by_cases hj : j ∈ ({-1, 0, 1, 2} : Finset ℤ)
  · simp [hj]
  · simp [hj, geomProjectorCoeff_eq_zero_of_not_mem hj r]

/-- **Block-Toeplitz cut factorization (`\label{eqn:form_project}`, lines 1558–1648)**: for all
`m, r ≥ 1`, the geometric FEM prolongation matrix `geomProlongationMatrix m r` on
$W_m^{(r)} \hookrightarrow W_{2m}^{(r)}$ equals the top-left $(2mr - 1) \times (mr - 1)$ submatrix
of $T_{2m}(\mathbf{p}_{G_r}) (K^{\mathrm{Even}}_{2m, m} \otimes I_r)$ under `finProdFinEquiv`
(matching the principal submatrix cut of `femStiffnessMatrix` in `LagrangeStiffness`). -/
theorem geomProlongationMatrix_eq_toeplitzProjector_submatrix (m r : ℕ) [NeZero m] [NeZero r] :
    (geomProlongationMatrix m r).map Complex.ofReal =
      (reindex finProdFinEquiv finProdFinEquiv
        (toeplitzProjector (2 * m) m (geomProjectorSymbol r))).submatrix
        (fun i : Fin (2 * m * r - 1) ↦ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
        (fun j : Fin (m * r - 1) ↦ ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩) := by
  have : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  ext i j
  let i' : Fin (2 * m * r) := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let j' : Fin (m * r) := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let f : Fin (2 * m) := (finProdFinEquiv.symm i').1
  let α : Fin r := (finProdFinEquiv.symm i').2
  let c : Fin m := (finProdFinEquiv.symm j').1
  let β : Fin r := (finProdFinEquiv.symm j').2
  have hi_eq : finProdFinEquiv (f, α) = i' := finProdFinEquiv.apply_symm_apply i'
  have hj_eq : finProdFinEquiv (c, β) = j' := finProdFinEquiv.apply_symm_apply j'
  let I := femInteriorIndex i
  let J := femInteriorIndex j
  have hI_val : I.val = f.val * r + α.val + 1 := by
    have hv : α.val + r * f.val = i.val := by
      simpa [finProdFinEquiv, i'] using congrArg Fin.val hi_eq
    rw [femInteriorIndex_val, ← hv]; ring
  have hJ_val : J.val = c.val * r + β.val + 1 := by
    have hv : β.val + r * c.val = j.val := by
      simpa [finProdFinEquiv, j'] using congrArg Fin.val hj_eq
    rw [femInteriorIndex_val, ← hv]; ring
  -- Evaluate the RHS `(toeplitzProjector (2 * m) m (geomProjectorSymbol r)) (f, α) (c, β)`
  have hRHS : (reindex finProdFinEquiv finProdFinEquiv
        (toeplitzProjector (2 * m) m (geomProjectorSymbol r))).submatrix
        (fun k : Fin (2 * m * r - 1) ↦ ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩)
        (fun l : Fin (m * r - 1) ↦ ⟨l.val, Nat.lt_of_lt_pred l.isLt⟩) i j =
      geomProjectorCoeff ((f.val : ℤ) - (2 * (c.val : ℤ) + 1)) r α β := by
    change toeplitzProjector (2 * m) m (geomProjectorSymbol r) (f, α) (c, β) = _
    rw [toeplitzProjector_def, Matrix.mul_apply, Fintype.sum_prod_type]
    have hc_lt : 2 * c.val + 1 < 2 * m := by have := c.isLt; omega
    rw [Finset.sum_eq_single (⟨2 * c.val + 1, hc_lt⟩ : Fin (2 * m))]
    · rw [Finset.sum_eq_single β]
      · rw [blockToeplitz_apply, symbolFourierCoeff_geomProjectorSymbol]
        simp only [kroneckerMap_apply, downsamplingEven_apply, ↓reduceIte, Matrix.one_apply,
          mul_one]
        push_cast; rfl
      · intro γ _ hγ; simp [kroneckerMap_apply, hγ]
      · intro habs; exact absurd (Finset.mem_univ β) habs
    · intro l _ hl
      exact Finset.sum_eq_zero fun γ _ ↦ by
        simp [kroneckerMap_apply, downsamplingEven_apply,
          show l.val ≠ 2 * c.val + 1 from fun h ↦ hl (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  -- Evaluate the LHS on the coarse element `e = ⟨f.val / 2, ...⟩` containing `femKnot (2 * m) r I`
  let e : Fin m := ⟨f.val / 2, Nat.div_lt_of_lt_mul (by linarith [f.isLt])⟩
  have hx_elem : femKnot (2 * m) r I ∈
      Set.Icc ((e.val : ℝ) / (m : ℝ)) (((e.val : ℝ) + 1) / (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have h2mr_pos : (0 : ℝ) < ((2 * m * r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos two_pos (NeZero.pos m)) (NeZero.pos r))
    rw [femKnot_apply, Set.mem_Icc]
    have he_le : 2 * e.val ≤ f.val := Nat.mul_div_le f.val 2
    have he_ge : f.val + 1 ≤ 2 * (e.val + 1) := by dsimp [e]; omega
    have hα_lt := α.isLt
    refine ⟨(div_le_div_iff₀ hm_pos h2mr_pos).mpr ?_, (div_le_div_iff₀ h2mr_pos hm_pos).mpr ?_⟩
    · have : 2 * e.val * r ≤ I.val := by rw [hI_val]; nlinarith
      exact_mod_cast (by nlinarith : e.val * (2 * m * r) ≤ I.val * m)
    · have : I.val ≤ 2 * (e.val + 1) * r := by rw [hI_val]; nlinarith
      exact_mod_cast (by nlinarith : I.val * m ≤ (e.val + 1) * (2 * m * r))
  rw [hRHS, Matrix.map_apply, geomProlongationMatrix_apply, femInteriorBasis_apply,
    femNodalBasis_apply_of_mem_elem m r J e _ hx_elem]
  have hloc_arg : (m : ℝ) * femKnot (2 * m) r I - (e.val : ℝ) =
      (((f.val - 2 * e.val) * r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ)) := by
    have he_le : 2 * e.val ≤ f.val := Nat.mul_div_le f.val 2
    have hsub : ((f.val - 2 * e.val : ℕ) : ℝ) = (f.val : ℝ) - 2 * (e.val : ℝ) := by
      rw [Nat.cast_sub he_le, Nat.cast_mul, Nat.cast_ofNat]
    rw [femKnot_apply, hI_val]
    push_cast
    rw [hsub]
    field_simp [hm_ne, hr_ne]
    ring
  rw [hloc_arg]
  -- Split by `f.val = 2 * e.val` vs `f.val = 2 * e.val + 1` and compare `e.val` against `c.val`
  have hf_div : f.val = 2 * e.val ∨ f.val = 2 * e.val + 1 := by dsimp [e]; omega
  have hβ_lt := β.isLt
  rcases hf_div with hf_even | hf_odd
  · by_cases hec : e.val = c.val
    · have hs : (f.val : ℤ) - (2 * (c.val : ℤ) + 1) = -1 := by omega
      have hcond : e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r := by rw [hJ_val, hec]; omega
      simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, hs, geomProjectorCoeff_apply, ↓reduceIte]
      have hidx : (⟨J.val - e.val * r, by omega⟩ : Fin (r + 1)) = β.succ :=
        Fin.ext (by dsimp; rw [hJ_val, hec]; omega)
      rw [hidx, hf_even, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    · by_cases hec1 : e.val = c.val + 1
      · have hs : (f.val : ℤ) - (2 * (c.val : ℤ) + 1) = 1 := by omega
        by_cases hβr : β.val + 1 = r
        · have hcond : e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r := by
            rw [hJ_val, hec1, Nat.add_mul, one_mul]; omega
          simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, hs, geomProjectorCoeff_apply,
            show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, hβr]
          have hidx : (⟨J.val - e.val * r, by omega⟩ : Fin (r + 1)) = 0 :=
            Fin.ext (by dsimp; rw [hJ_val, hec1, Nat.add_mul, one_mul]; omega)
          rw [hidx, hf_even, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
        · have hnot : ¬ (e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r) := by
            rw [hJ_val, hec1, Nat.add_mul, one_mul]; omega
          simp [hnot, hs, geomProjectorCoeff_apply, hβr]
      · have hnot : ¬ (e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r) := by
          rw [hJ_val]
          intro h
          rcases lt_or_gt_of_ne hec with hlt | hgt
          · have : e.val + 1 ≤ c.val := hlt; nlinarith
          · have : c.val + 2 ≤ e.val := by omega
            nlinarith
        have hs_not : (f.val : ℤ) - (2 * (c.val : ℤ) + 1) ∉ ({-1, 0, 1, 2} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
        rw [geomProjectorCoeff_eq_zero_of_not_mem hs_not r]
        simp [hnot]
  · by_cases hec : e.val = c.val
    · have hs : (f.val : ℤ) - (2 * (c.val : ℤ) + 1) = 0 := by omega
      have hcond : e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r := by rw [hJ_val, hec]; omega
      simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, hs, geomProjectorCoeff_apply,
        show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
      have hidx : (⟨J.val - e.val * r, by omega⟩ : Fin (r + 1)) = β.succ :=
        Fin.ext (by dsimp; rw [hJ_val, hec]; omega)
      rw [hidx, hf_odd, show 2 * e.val + 1 - 2 * e.val = 1 by omega, one_mul]
    · by_cases hec1 : e.val = c.val + 1
      · have hs : (f.val : ℤ) - (2 * (c.val : ℤ) + 1) = 2 := by omega
        by_cases hβr : β.val + 1 = r
        · have hcond : e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r := by
            rw [hJ_val, hec1, Nat.add_mul, one_mul]; omega
          simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, hs, geomProjectorCoeff_apply,
            show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
            ↓reduceIte, hβr]
          have hidx : (⟨J.val - e.val * r, by omega⟩ : Fin (r + 1)) = 0 :=
            Fin.ext (by dsimp; rw [hJ_val, hec1, Nat.add_mul, one_mul]; omega)
          rw [hidx, hf_odd, show 2 * e.val + 1 - 2 * e.val = 1 by omega, one_mul]
        · have hnot : ¬ (e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r) := by
            rw [hJ_val, hec1, Nat.add_mul, one_mul]; omega
          simp [hnot, hs, geomProjectorCoeff_apply, hβr]
      · have hnot : ¬ (e.val * r ≤ J.val ∧ J.val ≤ e.val * r + r) := by
          rw [hJ_val]
          intro h
          rcases lt_or_gt_of_ne hec with hlt | hgt
          · have : e.val + 1 ≤ c.val := hlt; nlinarith
          · have : c.val + 2 ≤ e.val := by omega
            nlinarith
        have hs_not : (f.val : ℤ) - (2 * (c.val : ℤ) + 1) ∉ ({-1, 0, 1, 2} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
        rw [geomProjectorCoeff_eq_zero_of_not_mem hs_not r]
        simp [hnot]

end SymbolAndToeplitzFactorization

/-! ### 3. Lemma 5.3 (`\label{lemma:verify_p_cristina}`) and Exact Dilation Determinant -/

section LemmaVerifyAndDeterminant

private lemma eval_zero_add_sum_succ_refLagrangePoly (r : ℕ) (t : ℝ) :
    (((refLagrangePoly r 0).eval t : ℝ) : ℂ) +
      ∑ β : Fin r, (((refLagrangePoly r β.succ).eval t : ℝ) : ℂ) = 1 := by
  have h1 : ∑ k : Fin (r + 1), (refLagrangePoly r k).eval t = 1 := by
    rw [← Polynomial.eval_finsetSum, sum_refLagrangePoly, Polynomial.eval_one]
  rw [Fin.sum_univ_succ] at h1
  exact_mod_cast h1

private lemma sum_ite_last_col {r : ℕ} [NeZero r] (v : ℂ) :
    (∑ β : Fin r, if β.val + 1 = r then v else 0) = v := by
  have hr : 0 < r := NeZero.pos r
  have hcan : r - 1 + 1 = r := by omega
  rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr one_pos⟩]
  · simp [hcan]
  · intro β _ hne
    have hval : β.val + 1 ≠ r := fun h ↦ hne (Fin.ext (by dsimp; omega))
    simp [hval]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- **Lemma 5.3, Item 1 (`\label{lemma:verify_p_cristina}`, line 1654)**: for every $r \ge 1$,
$\mathbf{p}_{G_r}(0) \mathbf{1}_r = 2 \mathbf{1}_r$. -/
theorem geomProjectorSymbol_zero_mulVec_one (r : ℕ) [NeZero r] :
    geomProjectorSymbol r 0 *ᵥ (1 : Fin r → ℂ) = (2 : ℂ) • (1 : Fin r → ℂ) := by
  ext α
  simp only [geomProjectorSymbol_def, mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
    smul_eq_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul,
    Matrix.add_apply, Finset.sum_add_distrib, geomProjectorCoeff_apply, ↓reduceIte,
    show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
    show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide]
  rw [sum_ite_last_col, sum_ite_last_col]
  set t₁ : ℝ := ((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))
  set t₂ : ℝ := ((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))
  have h1 := eval_zero_add_sum_succ_refLagrangePoly r t₁
  have h2 := eval_zero_add_sum_succ_refLagrangePoly r t₂
  linear_combination h1 + h2

/-- **Lemma 5.3, Item 2 (`\label{lemma:verify_p_cristina}`, line 1655)**: for every $r \ge 1$,
$\mathbf{p}_{G_r}(\pi) \mathbf{1}_r = 0$. -/
theorem geomProjectorSymbol_pi_mulVec_one (r : ℕ) [NeZero r] :
    geomProjectorSymbol r Real.pi *ᵥ (1 : Fin r → ℂ) = 0 := by
  ext α
  have he1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hem1 : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -(Complex.I * (Real.pi : ℂ)) by ring,
      Complex.exp_neg, he1, inv_neg, inv_one]
  have he2 : Complex.exp (2 * Complex.I * (Real.pi : ℂ)) = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I 1
  simp only [geomProjectorSymbol_def, he1, hem1, he2, mulVec, dotProduct, Pi.one_apply, mul_one,
    Pi.zero_apply, neg_one_smul, one_smul, Matrix.add_apply, Matrix.neg_apply,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, geomProjectorCoeff_apply, ↓reduceIte,
    show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
    show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide]
  rw [sum_ite_last_col, sum_ite_last_col]
  set t₁ : ℝ := ((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))
  set t₂ : ℝ := ((r + α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))
  have h1 := eval_zero_add_sum_succ_refLagrangePoly r t₁
  have h2 := eval_zero_add_sum_succ_refLagrangePoly r t₂
  linear_combination h2 - h1

private lemma det_of_upper_tri {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (hM : ∀ i j : Fin m, j < i → M i j = 0) :
    M.det = ∏ i : Fin m, M i i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      rw [ih (M.submatrix Fin.succ Fin.succ)
        (fun i j hij ↦ hM i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)), Fin.prod_univ_succ]
      rfl
    · intro i _ hi0
      rw [hM i 0 (Fin.pos_iff_ne_zero.mpr hi0), mul_zero, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ 0) habs

private lemma sum_fin_val (r : ℕ) :
    ∑ d : Fin (r + 1), d.val = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have ih' : (∑ i : Fin (r + 1), (i.castSucc).val) = r * (r + 1) / 2 := ih
    rw [ih']
    rcases Nat.even_mul_succ_self r with ⟨k, hk⟩
    have hk2 : r * (r + 1) = 2 * k := by linarith
    have hnext : (r + 1) * (r + 1 + 1) = 2 * (k + r + 1) := by linarith
    rw [hk2, hnext, Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
    omega

/-- Auxiliary $(r + 1) \times (r + 1)$ two-scale dilation matrix in the reference Lagrange basis:
$H(w)_{i, k} = w \ell_k^{(r)}(i / (2r)) + \ell_k^{(r)}((r + i) / (2r))$. -/
private noncomputable def dilationLagrangeMatrix (r : ℕ) (w : ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  of fun i k ↦
    w * (((refLagrangePoly r k).eval ((i.val : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ) +
      (((refLagrangePoly r k).eval (((r + i.val : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ)

private lemma det_dilationLagrangeMatrix (r : ℕ) [NeZero r] (w : ℂ) :
    (dilationLagrangeMatrix r w).det =
      (w + 1) ^ (r + 1) / (2 : ℂ) ^ (r * (r + 1) / 2) := by
  have hr_ne_real : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  -- Vandermonde change-of-basis matrix `V_{k, d} = (k / r) ^ d`
  let nodes : Fin (r + 1) → ℂ := fun k ↦ (k.val : ℂ) / (r : ℂ)
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.vandermonde nodes
  have hinj_nodes : Function.Injective nodes := fun k₁ k₂ h ↦ by
    have hmul : (k₁.val : ℂ) = (k₂.val : ℂ) := (div_left_inj₀ hr_ne).mp h
    exact Fin.ext (Nat.cast_inj.mp hmul)
  have hdetV_ne : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff).mpr hinj_nodes
  -- Upper-triangular monomial-basis matrix `U_{m, d}` of `(Q P)(t) = w P(t / 2) + P((t + 1) / 2)`
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := of fun m d ↦
    if m.val ≤ d.val then
      ((2 : ℂ)⁻¹) ^ d.val * ((if m = d then w else 0) + (Nat.choose d.val m.val : ℂ))
    else 0
  -- Prove `dilationLagrangeMatrix r w * V = V * U`
  have hcomm : dilationLagrangeMatrix r w * V = V * U := by
    ext i d
    -- Monomial expansion `∑ k, (k / r)^d * ℓ_k(x) = x^d` from `eq_sum_eval_mul_refLagrangePoly`
    have hmono_eval : ∀ x : ℝ,
        ∑ k : Fin (r + 1), (((refLagrangePoly r k).eval x : ℝ) : ℂ) * (nodes k) ^ d.val =
          ((x : ℂ)) ^ d.val := fun x ↦ by
      have hp_deg : (Polynomial.X ^ d.val : Polynomial ℝ).natDegree ≤ r := by
        rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp d.isLt
      have hexp := congrArg (Polynomial.eval x) (eq_sum_eval_mul_refLagrangePoly (r := r) hp_deg)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C] at hexp
      have hexp_c : ((x ^ d.val : ℝ) : ℂ) = ∑ k : Fin (r + 1),
          ((((k.val : ℝ) / (r : ℝ)) ^ d.val : ℝ) : ℂ) * (((refLagrangePoly r k).eval x : ℝ) : ℂ) :=
        by exact_mod_cast hexp
      rw [Complex.ofReal_pow] at hexp_c
      rw [hexp_c]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [nodes]
      push_cast
      exact mul_comm _ _
    -- Compute LHS `(dilationLagrangeMatrix r w * V) i d`
    have hLHS : (dilationLagrangeMatrix r w * V) i d =
        w * ((i.val : ℂ) / (2 * (r : ℂ))) ^ d.val +
          (((r + i.val : ℕ) : ℂ) / (2 * (r : ℂ))) ^ d.val := by
      rw [Matrix.mul_apply]
      have hsplit : ∀ k : Fin (r + 1),
          dilationLagrangeMatrix r w i k * V k d =
            w * ((((refLagrangePoly r k).eval ((i.val : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ) *
              (nodes k) ^ d.val) +
            ((((refLagrangePoly r k).eval (((r + i.val : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) : ℂ) *
              (nodes k) ^ d.val) := fun k ↦ by
        simp only [dilationLagrangeMatrix, of_apply, V, Matrix.vandermonde_apply]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hmono_eval]
      push_cast; rfl
    -- Compute RHS `(V * U) i d` via the binomial theorem `(nodes i + 1) ^ d.val`
    have hRHS : (V * U) i d =
        ((2 : ℂ)⁻¹) ^ d.val * (w * (nodes i) ^ d.val + (nodes i + 1) ^ d.val) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ m : Fin (r + 1), V i m * U m d =
          ((2 : ℂ)⁻¹) ^ d.val * ((if m = d then w * (nodes i) ^ d.val else 0) +
            if m.val ≤ d.val then (Nat.choose d.val m.val : ℂ) * (nodes i) ^ m.val else 0) :=
        fun m ↦ by
          simp only [V, Matrix.vandermonde_apply, U, of_apply]
          by_cases hmd : m = d
          · subst hmd; simp; ring
          · by_cases hle : m.val ≤ d.val
            · simp [hmd, hle]; ring
            · simp [hmd, hle]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      have h1 : (∑ m : Fin (r + 1), if m = d then w * (nodes i) ^ d.val else 0) =
          w * (nodes i) ^ d.val := by simp
      have h2 : (∑ m : Fin (r + 1),
            if m.val ≤ d.val then (Nat.choose d.val m.val : ℂ) * (nodes i) ^ m.val else 0) =
          (nodes i + 1) ^ d.val := by
        rw [add_pow]
        simp only [one_pow, mul_one]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun m _ ↦ m.val) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter] at hm
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2)
        · intro m₁ _ m₂ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          have hle : m ≤ d.val := Nat.lt_succ_iff.mp hm
          have hlt : m < r + 1 := lt_of_le_of_lt hle d.isLt
          exact ⟨⟨m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
        · intro m _; exact mul_comm _ _
      rw [h1, h2]
    rw [hLHS, hRHS]
    dsimp only [nodes]
    have h_half1 : ((2 : ℂ)⁻¹) ^ d.val * ((i.val : ℂ) / (r : ℂ)) ^ d.val =
        ((i.val : ℂ) / (2 * (r : ℂ))) ^ d.val := by
      rw [← mul_pow]; congr 1; field_simp [hr_ne]
    have h_half2 : ((2 : ℂ)⁻¹) ^ d.val * ((i.val : ℂ) / (r : ℂ) + 1) ^ d.val =
        (((r + i.val : ℕ) : ℂ) / (2 * (r : ℂ))) ^ d.val := by
      rw [← mul_pow]; congr 1; push_cast; field_simp [hr_ne]; ring
    linear_combination w * h_half1.symm + h_half2.symm
  -- Take determinants: `det(dilationLagrangeMatrix r w) * det V = det V * det U`
  have hdet_eq : (dilationLagrangeMatrix r w).det = U.det := by
    have hmul_det := congrArg Matrix.det hcomm
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm V.det U.det] at hmul_det
    exact mul_right_cancel₀ hdetV_ne hmul_det
  rw [hdet_eq, det_of_upper_tri U]
  · have hdiag : ∀ d : Fin (r + 1), U d d = ((2 : ℂ)⁻¹) ^ d.val * (w + 1) := fun d ↦ by
      simp [U]
    simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, sum_fin_val, inv_pow, div_eq_mul_inv, mul_comm]
  · intro i j hij
    have hnot : ¬ i.val ≤ j.val := not_le.mpr hij
    dsimp only [U]
    rw [of_apply]
    simp [hnot]

/-- **Exact Determinant Formula (`det_geomProjectorSymbol`, line 1682)**: for every $r \ge 1$ and
$\theta \in \mathbb{R}$,
$$\det(\mathbf{p}_{G_r}(\theta)) =
  \frac{e^{-ir\theta} (e^{i\theta} + 1)^{r + 1}}{2^{r(r + 1) / 2}}.$$ -/
theorem det_geomProjectorSymbol (r : ℕ) [NeZero r] (θ : ℝ) :
    (geomProjectorSymbol r θ).det =
      Complex.exp (-Complex.I * (r : ℂ) * (θ : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) + 1) ^ (r + 1) /
          (2 : ℂ) ^ (r * (r + 1) / 2) := by
  have hr_pos : 0 < r := NeZero.pos r
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : Complex.exp (-Complex.I * (θ : ℂ)) = z⁻¹ := by
    dsimp only [z]
    rw [show -Complex.I * (θ : ℂ) = -(Complex.I * (θ : ℂ)) by ring, Complex.exp_neg]
  have hz_sq : Complex.exp (2 * Complex.I * (θ : ℂ)) = z ^ 2 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let l : Fin (r + 1) := Fin.last r
  have h0l : (0 : Fin (r + 1)) < l := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]; exact hr_pos
  have h0l_ne : (0 : Fin (r + 1)) ≠ l := h0l.ne
  -- Unit upper-triangular row/column elimination matrices `E_row` and `E_col` (`det = 1`)
  let E_row : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := 1 - single 0 l z
  let E_col : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := 1 + single 0 l (z ^ 2)
  have hdet_row : E_row.det = 1 := by
    rw [det_of_upper_tri E_row]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      have hne : ¬ (0 = i ∧ l = i) := fun ⟨h1, h2⟩ ↦ h0l_ne (h1.trans h2.symm)
      simp [E_row, hne]
    · intro i j hij
      have hij_ne : i ≠ j := hij.ne'
      have hi0 : (0 : Fin (r + 1)) ≠ i := ((Fin.zero_le j).trans_lt hij).ne
      simp [E_row, one_apply_ne hij_ne, hi0]
  have hdet_col : E_col.det = 1 := by
    rw [det_of_upper_tri E_col]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      have hne : ¬ (0 = i ∧ l = i) := fun ⟨h1, h2⟩ ↦ h0l_ne (h1.trans h2.symm)
      simp [E_col, hne]
    · intro i j hij
      have hij_ne : i ≠ j := hij.ne'
      have hi0 : (0 : Fin (r + 1)) ≠ i := ((Fin.zero_le j).trans_lt hij).ne
      simp [E_col, one_apply_ne hij_ne, hi0]
  -- Evaluate `B := E_row * dilationLagrangeMatrix r z⁻¹ * E_col`
  let H := dilationLagrangeMatrix r z⁻¹
  let B := E_row * H * E_col
  -- Row `0` of `E_row * H` is `z⁻¹ • δ_{k, 0} - z • δ_{k, l}`
  have hEH_row0 : ∀ k : Fin (r + 1), (E_row * H) 0 k =
      (if k = 0 then z⁻¹ else 0) - (if k = l then z else 0) := fun k ↦ by
    have hmul : (E_row * H) 0 k = H 0 k - z * H l k := by
      rw [Matrix.mul_apply]
      have hsub : ∀ m : Fin (r + 1), E_row 0 m * H m k =
          (if m = 0 then H 0 k else 0) - (if m = l then z * H l k else 0) := fun m ↦ by
        simp only [E_row, Matrix.sub_apply, Matrix.one_apply, single_apply, true_and]
        by_cases hm0 : m = 0
        · subst hm0; simp [h0l_ne, h0l_ne.symm]
        · by_cases hml : m = l
          · subst hml; simp [h0l_ne, h0l_ne.symm]
          · simp [hm0, hml, Ne.symm hm0, Ne.symm hml]
      simp_rw [hsub]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul]
    dsimp only [H, dilationLagrangeMatrix, l]
    simp only [of_apply, Fin.val_zero, Nat.cast_zero, zero_div, add_zero, Fin.val_last]
    have hhalf : (r : ℝ) / (2 * (r : ℝ)) = 1 / 2 := by field_simp [hr_ne]
    have hone : ((r + r : ℕ) : ℝ) / (2 * (r : ℝ)) = 1 := by push_cast; field_simp [hr_ne]; ring
    rw [hhalf, hone, refLagrangePoly_eval_zero, refLagrangePoly_eval_one]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
    by_cases hk0 : k = 0
    · subst hk0
      have h0_ne_last : (0 : Fin (r + 1)) ≠ Fin.last r := h0l_ne
      simp only [↓reduceIte, h0_ne_last, Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination -(((refLagrangePoly r 0).eval (1 / 2) : ℝ) : ℂ) * hzz
    · by_cases hkl : k = l
      · subst hkl
        have hkl' : l = Fin.last r := rfl
        have hlast0 : Fin.last r ≠ 0 := h0l_ne.symm
        simp only [hkl', hlast0, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]
        linear_combination -(((refLagrangePoly r (Fin.last r)).eval (1 / 2) : ℝ) : ℂ) * hzz
      · have hkl' : k ≠ Fin.last r := hkl
        simp only [hk0, hkl', ↓reduceIte, Complex.ofReal_zero]
        linear_combination -(((refLagrangePoly r k).eval (1 / 2) : ℝ) : ℂ) * hzz
  -- Rows `α.succ` of `E_row * H` equal `H α.succ k`
  have hEH_succ : ∀ (α : Fin r) (k : Fin (r + 1)), (E_row * H) α.succ k = H α.succ k :=
    fun α k ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single α.succ]
      · simp [E_row, (Fin.succ_ne_zero α).symm]
      · intro m _ hm
        simp [E_row, one_apply_ne (Ne.symm hm), (Fin.succ_ne_zero α).symm]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  -- Right multiplication by `E_col` adds `z ^ 2` times column `0` to column `l`
  have hB_col : ∀ (i k : Fin (r + 1)),
      B i k = (E_row * H) i k + if k = l then (E_row * H) i 0 * z ^ 2 else 0 := fun i k ↦ by
    dsimp only [B]
    rw [Matrix.mul_apply]
    have hterm : ∀ m : Fin (r + 1), (E_row * H) i m * E_col m k =
        (if m = k then (E_row * H) i k else 0) +
          (if m = 0 ∧ k = l then (E_row * H) i 0 * z ^ 2 else 0) := fun m ↦ by
      simp only [E_col, Matrix.add_apply, Matrix.one_apply, single_apply]
      by_cases hmk : m = k
      · subst hmk
        by_cases hm0 : m = 0
        · subst hm0; simp [h0l_ne, h0l_ne.symm]
        · simp [hm0, Ne.symm hm0]
      · by_cases hm0 : m = 0
        · subst hm0
          by_cases hkl : k = l
          · subst hkl; simp [h0l_ne]
          · simp [hmk, hkl, Ne.symm hkl]
        · simp [hmk, hm0, Ne.symm hm0]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  -- Row `0` of `B` is `[z⁻¹, 0, ..., 0]`
  have hB_row0 : ∀ k : Fin (r + 1), B 0 k = if k = 0 then z⁻¹ else 0 := fun k ↦ by
    rw [hB_col 0 k, hEH_row0 k, hEH_row0 0]
    by_cases hk0 : k = 0
    · subst hk0; simp [h0l_ne]
    · by_cases hkl : k = l
      · subst hkl
        simp only [hk0, h0l_ne, ↓reduceIte, zero_sub, sub_zero]
        calc -z + z⁻¹ * z ^ 2 = -z + (z⁻¹ * z) * z := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hz_ne, one_mul, neg_add_cancel]
      · simp [hk0, hkl]
  -- Lower-right `r × r` block `B.submatrix Fin.succ Fin.succ` equals `geomProjectorSymbol r θ`
  have hB_sub : B.submatrix Fin.succ Fin.succ = geomProjectorSymbol r θ := by
    ext α β
    rw [submatrix_apply, hB_col α.succ β.succ, hEH_succ, hEH_succ, geomProjectorSymbol_def,
      hz_inv, hz_sq]
    dsimp only [H, dilationLagrangeMatrix]
    have hsucc_l : (β.succ = l) ↔ (β.val + 1 = r) := by
      rw [Fin.ext_iff, Fin.val_succ, Fin.val_last]
    by_cases hβr : β.val + 1 = r
    · have hβl : β.succ = l := hsucc_l.mpr hβr
      simp only [hβl, ↓reduceIte, of_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, geomProjectorCoeff_apply, hβr,
        show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
        show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide]
      rw [← hβl]
      simp only [Fin.val_succ, ← Nat.add_assoc]
      have hz2_inv : z⁻¹ * z ^ 2 = z := by
        calc z⁻¹ * z ^ 2 = (z⁻¹ * z) * z := by ring
          _ = z := by rw [inv_mul_cancel₀ hz_ne, one_mul]
      linear_combination (((refLagrangePoly r 0).eval (((α.val + 1 : ℕ) : ℝ) / (2 * (r : ℝ))) : ℝ) :
        ℂ) * hz2_inv
    · have hβl : β.succ ≠ l := fun h ↦ hβr (hsucc_l.mp h)
      simp only [hβl, ↓reduceIte, add_zero, of_apply, Fin.val_succ, ← Nat.add_assoc,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, geomProjectorCoeff_apply, hβr, mul_zero,
        show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
        show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide]
      ring
  -- Laplace expansion along row `0` gives `B.det = z⁻¹ * (geomProjectorSymbol r θ).det`
  have hdet_B1 : B.det = z⁻¹ * (geomProjectorSymbol r θ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp [hB_row0 0, Fin.succAbove_zero, hB_sub]
    · intro k _ hk0; simp [hB_row0 k, hk0]
    · intro habs; exact absurd (Finset.mem_univ 0) habs
  have hdet_B2 : B.det = H.det := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_mul, hdet_row, hdet_col, one_mul, mul_one]
  -- Solve for `(geomProjectorSymbol r θ).det = z * H.det`
  have hdet_p : (geomProjectorSymbol r θ).det = z * H.det := by
    calc (geomProjectorSymbol r θ).det
        = z * (z⁻¹ * (geomProjectorSymbol r θ).det) := by
            rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
      _ = z * H.det := by rw [← hdet_B1, hdet_B2]
  rw [hdet_p, det_dilationLagrangeMatrix r z⁻¹]
  have hz_factor : z⁻¹ + 1 = z⁻¹ * (z + 1) := by
    rw [mul_add, mul_one, inv_mul_cancel₀ hz_ne, add_comm]
  have hz_pow : z * (z⁻¹) ^ (r + 1) = Complex.exp (-Complex.I * (r : ℂ) * (θ : ℂ)) := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
    dsimp only [z]
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  rw [hz_factor, mul_pow, ← mul_div_assoc, ← mul_assoc, hz_pow]

private lemma norm_sq_exp_add_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
  have hmul : ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 =
      ((Complex.exp (Complex.I * (θ : ℂ)) + 1) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ)) + 1)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hmul, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I]
  simp only [map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im]
  linarith [Real.sin_sq_add_cos_sq θ]

/-- For every $r \ge 1$ and $\theta \notin \pi + 2\pi\mathbb{Z}$,
$\det(\mathbf{p}_{G_r}(\theta)) \ne 0$ (Lemma 5.3 proof, line 1683). -/
theorem det_geomProjectorSymbol_ne_zero (r : ℕ) [NeZero r] {θ : ℝ}
    (hθ : ∀ m : ℤ, θ ≠ Real.pi + (m : ℝ) * (2 * Real.pi)) :
    (geomProjectorSymbol r θ).det ≠ 0 := by
  rw [det_geomProjectorSymbol]
  refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero (r + 1) ?_))
    (pow_ne_zero _ two_ne_zero)
  intro hsum
  have hexp_eq : Complex.exp (Complex.I * (θ : ℂ)) = -1 := eq_neg_of_add_eq_zero_left hsum
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 = 0 := by
    rw [hexp_eq, neg_add_cancel, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_exp_add_one] at hnorm
  have hcos : Real.cos (θ - Real.pi) = 1 := by
    rw [Real.cos_sub_pi]; linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hcos
  exact hθ m (by linarith)

/-- **Lemma 5.3, Item 3 (`\label{lemma:verify_p_cristina}`, line 1656)**: for every $r \ge 1$,
$\mathbf{p}_{G_r}(0)$ is invertible (`IsUnit`). -/
theorem isUnit_geomProjectorSymbol_zero (r : ℕ) [NeZero r] :
    IsUnit (geomProjectorSymbol r 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine det_geomProjectorSymbol_ne_zero r fun m h0 ↦ ?_
  have hodd : (2 * m + 1 : ℝ) * Real.pi = 0 := by linarith
  have h2m1 : (2 * m + 1 : ℝ) = 0 := (mul_eq_zero.mp hodd).resolve_right Real.pi_ne_zero
  have hint : 2 * m + 1 = 0 := by exact_mod_cast h2m1
  omega

end LemmaVerifyAndDeterminant

/-! ### 4. Gram-Block Determinants, Discrepancy Witness, Condition `(i)` & `(ii)`, and $r = 2$ -/

section GramAndConditions

/-- Exact real determinant formula for the Hermitian Gram block
$\mathbf{p}_{G_r}(\theta)^{\mathrm{H}} \mathbf{p}_{G_r}(\theta)$ (repaired line 1691):
$$\det(\mathbf{p}_{G_r}(\theta)^{\mathrm{H}} \mathbf{p}_{G_r}(\theta)) =
  \frac{(2 + 2\cos\theta)^{r + 1}}{2^{r(r + 1)}}.$$ -/
theorem det_conjTranspose_mul_geomProjectorSymbol (r : ℕ) [NeZero r] (θ : ℝ) :
    ((geomProjectorSymbol r θ)ᴴ * geomProjectorSymbol r θ).det =
      (((2 + 2 * Real.cos θ) ^ (r + 1) / (2 : ℝ) ^ (r * (r + 1)) : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj',
    det_geomProjectorSymbol]
  have hnorm_phase : ‖Complex.exp (-Complex.I * (r : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (r : ℂ) * (θ : ℂ) = ((-((r : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_num : ‖(Complex.exp (Complex.I * (θ : ℂ)) + 1) ^ (r + 1)‖ ^ 2 =
      (2 + 2 * Real.cos θ) ^ (r + 1) := by
    rw [norm_pow, pow_right_comm _ (r + 1) 2, norm_sq_exp_add_one]
  have h2_pow : (‖(2 : ℂ) ^ (r * (r + 1) / 2)‖) ^ 2 = (2 : ℝ) ^ (r * (r + 1)) := by
    rw [norm_pow, RCLike.norm_ofNat, ← pow_mul]
    congr 1
    rcases Nat.even_mul_succ_self r with ⟨k, hk⟩
    have hk2 : r * (r + 1) = 2 * k := by linarith
    rw [hk2, Nat.mul_div_right _ two_pos]
    omega
  rw [← Complex.ofReal_pow, norm_div, norm_mul, hnorm_phase, one_mul, div_pow, hnorm_num, h2_pow]

/-- Exact real determinant formula for the shifted Gram block
$\mathbf{p}_{G_r}(\theta + \pi) \mathbf{p}_{G_r}(\theta + \pi)^{\mathrm{H}}$
(Section 5.4(2), line 1733):
$$\det(\mathbf{p}_{G_r}(\theta + \pi) \mathbf{p}_{G_r}(\theta + \pi)^{\mathrm{H}}) =
  \frac{(2 - 2\cos\theta)^{r + 1}}{2^{r(r + 1)}}.$$ -/
theorem det_geomProjectorSymbol_add_pi_mul_conjTranspose (r : ℕ) [NeZero r] (θ : ℝ) :
    (geomProjectorSymbol r (θ + Real.pi) * (geomProjectorSymbol r (θ + Real.pi))ᴴ).det =
      (((2 - 2 * Real.cos θ) ^ (r + 1) / (2 : ℝ) ^ (r * (r + 1)) : ℝ) : ℂ) := by
  rw [Matrix.det_mul, mul_comm, ← Matrix.det_mul,
    det_conjTranspose_mul_geomProjectorSymbol r (θ + Real.pi), Real.cos_add_pi]
  congr 1
  ring

/-- **Witness for line 1691 discrepancy (`exists_geomProjectorSymbol_det_gram_discrepancy`)**:
at $r = 2, \theta = \pi / 2$, $\det(\mathbf{p}_{G_2}(\pi / 2)^{\mathrm{H}}
\mathbf{p}_{G_2}(\pi / 2)) = 1 / 8$, whereas $(\det \mathbf{p}_{G_2}(\pi / 2))^2 = -i / 8 \ne
1 / 8$. -/
theorem exists_geomProjectorSymbol_det_gram_discrepancy :
    ((geomProjectorSymbol 2 (Real.pi / 2))ᴴ * geomProjectorSymbol 2 (Real.pi / 2)).det = 1 / 8 ∧
      ((geomProjectorSymbol 2 (Real.pi / 2)).det) ^ 2 = -Complex.I / 8 ∧
      ((geomProjectorSymbol 2 (Real.pi / 2))ᴴ * geomProjectorSymbol 2 (Real.pi / 2)).det ≠
        ((geomProjectorSymbol 2 (Real.pi / 2)).det) ^ 2 := by
  have hgram :
      ((geomProjectorSymbol 2 (Real.pi / 2))ᴴ * geomProjectorSymbol 2 (Real.pi / 2)).det =
        1 / 8 := by
    rw [det_conjTranspose_mul_geomProjectorSymbol, Real.cos_pi_div_two]
    push_cast; norm_num
  have hsq : ((geomProjectorSymbol 2 (Real.pi / 2)).det) ^ 2 = -Complex.I / 8 := by
    rw [det_geomProjectorSymbol]
    have hexp_neg : Complex.exp (-Complex.I * ((2 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      have harg : -Complex.I * ((2 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
          -(Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hexp_half : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp_neg, hexp_half]
    have hdiv : (2 : ℕ) * (2 + 1) / 2 = 3 := by decide
    rw [hdiv]
    calc (-1 * (Complex.I + 1) ^ 3 / (2 : ℂ) ^ 3) ^ 2
        = ((Complex.I + 1) ^ 2) ^ 3 / 64 := by ring
      _ = (2 * Complex.I) ^ 3 / 64 := by
          have hi2 : (Complex.I + 1) ^ 2 = 2 * Complex.I := by
            calc (Complex.I + 1) ^ 2 = Complex.I ^ 2 + 2 * Complex.I + 1 := by ring
              _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
          rw [hi2]
      _ = -Complex.I / 8 := by
          calc (2 * Complex.I) ^ 3 / 64 = 8 * (Complex.I ^ 2 * Complex.I) / 64 := by ring
            _ = -Complex.I / 8 := by rw [Complex.I_sq]; ring
  refine ⟨hgram, hsq, ?_⟩
  rw [hgram, hsq]
  intro heq
  have him := congrArg Complex.im heq
  simp at him
  norm_num at him

private lemma re_star_dotProduct_symbolGram {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (θ : ℝ) (x : Fin d → ℂ) :
    RCLike.re (star x ⬝ᵥ symbolGram p θ *ᵥ x) =
      ‖WithLp.toLp 2 (p θ *ᵥ x)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ x)‖ ^ 2 := by
  have hquad : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (star x ⬝ᵥ (Mᴴ * M) *ᵥ x).re = ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 := fun M ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
      EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  change (star x ⬝ᵥ symbolGram p θ *ᵥ x).re = _
  rw [symbolGram_def, add_mulVec, dotProduct_add, Complex.add_re, hquad, hquad]

/-- **Condition `(i)` for `geomProjectorSymbol r` (lines 1688–1700)**: for every $r \ge 1$ and
$\theta \in \mathbb{R}$, $\mathbf{p}_{G_r}(\theta)^{\mathrm{H}} \mathbf{p}_{G_r}(\theta) +
\mathbf{p}_{G_r}(\theta + \pi)^{\mathrm{H}} \mathbf{p}_{G_r}(\theta + \pi) > 0$. -/
theorem satisfiesSymbolConditionI_geomProjectorSymbol (r : ℕ) [NeZero r] :
    SatisfiesSymbolConditionI (geomProjectorSymbol r) := by
  rw [satisfiesSymbolConditionI_iff]
  intro θ
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_symbolGram _ _, fun x hx ↦ ?_⟩
  rw [RCLike.pos_iff]
  refine ⟨?_, (isHermitian_symbolGram _ _).im_star_dotProduct_mulVec_self x⟩
  rw [re_star_dotProduct_symbolGram]
  have h1 : 0 ≤ ‖WithLp.toLp 2 (geomProjectorSymbol r θ *ᵥ x)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖WithLp.toLp 2 (geomProjectorSymbol r (θ + Real.pi) *ᵥ x)‖ ^ 2 := sq_nonneg _
  by_cases hdet : (geomProjectorSymbol r θ).det ≠ 0
  · have hdet_u : IsUnit (geomProjectorSymbol r θ).det := isUnit_iff_ne_zero.mpr hdet
    have hmv_ne : geomProjectorSymbol r θ *ᵥ x ≠ 0 := fun h0 ↦
      hx (by
        have hinv := congrArg ((geomProjectorSymbol r θ)⁻¹ *ᵥ ·) h0
        rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u, one_mulVec, mulVec_zero] at hinv)
    have hpos : 0 < ‖WithLp.toLp 2 (geomProjectorSymbol r θ *ᵥ x)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hmv_ne (congrArg WithLp.ofLp h))
    linarith
  · push Not at hdet
    have hdet_pi : (geomProjectorSymbol r (θ + Real.pi)).det ≠ 0 := by
      have hg0 : ((geomProjectorSymbol r θ)ᴴ * geomProjectorSymbol r θ).det = 0 := by
        rw [Matrix.det_mul, hdet, mul_zero]
      rw [det_conjTranspose_mul_geomProjectorSymbol] at hg0
      have hg0_r : (2 + 2 * Real.cos θ) ^ (r + 1) / (2 : ℝ) ^ (r * (r + 1)) = 0 :=
        Complex.ofReal_eq_zero.mp hg0
      have hpow0 : (2 + 2 * Real.cos θ) ^ (r + 1) = 0 :=
        (div_eq_zero_iff.mp hg0_r).resolve_right (by positivity)
      have hcos : Real.cos θ = -1 := by linarith [eq_zero_of_pow_eq_zero hpow0]
      have hg_pi := det_geomProjectorSymbol_add_pi_mul_conjTranspose r θ
      rw [hcos] at hg_pi
      intro h0_pi
      rw [Matrix.det_mul, h0_pi, zero_mul] at hg_pi
      have hpos : (0 : ℝ) < (2 - 2 * (-1 : ℝ)) ^ (r + 1) / (2 : ℝ) ^ (r * (r + 1)) := by
        positivity
      exact hpos.ne' (Complex.ofReal_eq_zero.mp hg_pi.symm)
    have hdet_u : IsUnit (geomProjectorSymbol r (θ + Real.pi)).det :=
      isUnit_iff_ne_zero.mpr hdet_pi
    have hmv_ne : geomProjectorSymbol r (θ + Real.pi) *ᵥ x ≠ 0 := fun h0 ↦
      hx (by
        have hinv := congrArg ((geomProjectorSymbol r (θ + Real.pi))⁻¹ *ᵥ ·) h0
        rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u, one_mulVec, mulVec_zero] at hinv)
    have hpos : 0 < ‖WithLp.toLp 2 (geomProjectorSymbol r (θ + Real.pi) *ᵥ x)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hmv_ne (congrArg WithLp.ofLp h))
    linarith

/-- Full-column-rank injectivity of `circulantProjector k (geomProjectorSymbol r)` for all
`k, r ≥ 1`. -/
theorem injective_circulantProjector_geomProjectorSymbol (k r : ℕ) [NeZero k] [NeZero r] :
    Function.Injective (circulantProjector k (geomProjectorSymbol r)).mulVec :=
  (satisfiesSymbolConditionI_geomProjectorSymbol r).injective_circulantProjector k

/-- **Condition `(ii)` for `geomProjectorSymbol r` (line 1687)**: for every $r \ge 1$ and any
nonzero multiple $q_0 = c \cdot \mathbf{1}_r$ ($c \in \mathbb{C}$),
$\mathbf{s}_{G_r}(0) q_0 = q_0$ and $\mathbf{s}_{G_r}(\pi) q_0 = 0$. -/
theorem satisfiesSymbolConditionII_geomProjectorSymbol (r : ℕ) [NeZero r] (c : ℂ) :
    SatisfiesSymbolConditionII (geomProjectorSymbol r) 0 (c • (1 : Fin r → ℂ)) := by
  refine satisfiesSymbolConditionII_of_mulVec
    (satisfiesSymbolConditionI_geomProjectorSymbol r) ⟨2, ?_⟩ ?_
  · rw [mulVec_smul, geomProjectorSymbol_zero_mulVec_one, smul_comm]
  · rw [zero_add, mulVec_smul, geomProjectorSymbol_pi_mulVec_one, smul_zero]

/-- **Closed-form $2 \times 2$ matrix formula for $\mathbf{p}_{G_2}(\theta)$**:
$$\mathbf{p}_{G_2}(\theta) = \begin{bmatrix}
  \frac{3}{4}(1 + e^{-i\theta}) &
  \frac{3}{8} - \frac{1}{8} e^{-i\theta} + \frac{3}{8} e^{i\theta} - \frac{1}{8} e^{2i\theta} \\
  e^{-i\theta} & 1
\end{bmatrix}.$$ -/
theorem geomProjectorSymbol_two (θ : ℝ) :
    geomProjectorSymbol 2 θ = of
      ![![(3 / 4 : ℂ) * (1 + Complex.exp (-Complex.I * (θ : ℂ))),
          (3 / 8 : ℂ) - (1 / 8 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) +
            (3 / 8 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
            (1 / 8 : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ))],
        ![Complex.exp (-Complex.I * (θ : ℂ)), 1]] := by
  -- Identify `refLagrangePoly 2 k` via unique degree-`≤ 2` nodal interpolation
  have hL0 : refLagrangePoly 2 0 =
      Polynomial.C 2 * (Polynomial.X - Polynomial.C (1 / 2)) * (Polynomial.X - 1) := by
    let P : Polynomial ℝ :=
      Polynomial.C 2 * (Polynomial.X - Polynomial.C (1 / 2)) * (Polynomial.X - 1)
    have hdeg : P.natDegree ≤ 2 := by
      dsimp only [P]
      calc (Polynomial.C (2 : ℝ) * (Polynomial.X - Polynomial.C (1 / 2)) *
              (Polynomial.X - 1)).natDegree
          ≤ (Polynomial.C (2 : ℝ) * (Polynomial.X - Polynomial.C (1 / 2))).natDegree +
              (Polynomial.X - (1 : Polynomial ℝ)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (2 : ℝ)).natDegree +
              (Polynomial.X - Polynomial.C (1 / 2 : ℝ)).natDegree) +
              (Polynomial.X - Polynomial.C (1 : ℝ)).natDegree := by
              gcongr
              · exact Polynomial.natDegree_mul_le
              · rw [map_one]
        _ ≤ (0 + 1) + 1 := by
            gcongr
            · exact Polynomial.natDegree_C _ |>.le
            · exact Polynomial.natDegree_X_sub_C_le _
            · exact Polynomial.natDegree_X_sub_C_le _
        _ = 2 := by omega
    have hexp := eq_sum_eval_mul_refLagrangePoly (r := 2) hdeg
    rw [Fin.sum_univ_three] at hexp
    have hev0 : P.eval ((0 : ℝ) / 2) = 1 := by dsimp [P]; norm_num
    have hev1 : P.eval ((1 : ℝ) / 2) = 0 := by dsimp [P]; norm_num
    have hev2 : P.eval ((2 : ℝ) / 2) = 0 := by dsimp [P]; norm_num
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two, Nat.cast_ofNat,
      hev0, hev1, hev2, map_one, map_zero, one_mul, zero_mul, add_zero] at hexp
    exact hexp.symm
  have hL1 : refLagrangePoly 2 1 =
      Polynomial.C 4 * Polynomial.X * (1 - Polynomial.X) := by
    let P : Polynomial ℝ := Polynomial.C 4 * Polynomial.X * (1 - Polynomial.X)
    have h1X : (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) := by
      rw [map_one]; ring
    have hdeg : P.natDegree ≤ 2 := by
      dsimp only [P]
      calc (Polynomial.C (4 : ℝ) * Polynomial.X * (1 - Polynomial.X)).natDegree
          ≤ (Polynomial.C (4 : ℝ) * Polynomial.X).natDegree +
              (1 - Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (4 : ℝ)).natDegree + (Polynomial.X : Polynomial ℝ).natDegree) + 1 := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · rw [h1X, Polynomial.natDegree_neg]; exact Polynomial.natDegree_X_sub_C_le _
        _ ≤ (0 + 1) + 1 := by
            gcongr
            · exact (Polynomial.natDegree_C _).le
            · exact Polynomial.natDegree_X_le
        _ = 2 := by omega
    have hexp := eq_sum_eval_mul_refLagrangePoly (r := 2) hdeg
    rw [Fin.sum_univ_three] at hexp
    have hev0 : P.eval ((0 : ℝ) / 2) = 0 := by dsimp [P]; norm_num
    have hev1 : P.eval ((1 : ℝ) / 2) = 1 := by dsimp [P]; norm_num
    have hev2 : P.eval ((2 : ℝ) / 2) = 0 := by dsimp [P]; norm_num
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two, Nat.cast_ofNat,
      hev0, hev1, hev2, map_one, map_zero, one_mul, zero_mul, zero_add, add_zero] at hexp
    exact hexp.symm
  have hL2 : refLagrangePoly 2 2 =
      Polynomial.C 2 * Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2)) := by
    let P : Polynomial ℝ := Polynomial.C 2 * Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2))
    have hdeg : P.natDegree ≤ 2 := by
      dsimp only [P]
      calc (Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2))).natDegree
          ≤ (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree +
              (Polynomial.X - Polynomial.C (1 / 2 : ℝ)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (2 : ℝ)).natDegree + (Polynomial.X : Polynomial ℝ).natDegree) + 1 := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · exact Polynomial.natDegree_X_sub_C_le _
        _ ≤ (0 + 1) + 1 := by
            gcongr
            · exact (Polynomial.natDegree_C _).le
            · exact Polynomial.natDegree_X_le
        _ = 2 := by omega
    have hexp := eq_sum_eval_mul_refLagrangePoly (r := 2) hdeg
    rw [Fin.sum_univ_three] at hexp
    have hev0 : P.eval ((0 : ℝ) / 2) = 0 := by dsimp [P]; norm_num
    have hev1 : P.eval ((1 : ℝ) / 2) = 0 := by dsimp [P]; norm_num
    have hev2 : P.eval ((2 : ℝ) / 2) = 1 := by dsimp [P]; norm_num
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two, Nat.cast_ofNat,
      hev0, hev1, hev2, map_one, map_zero, one_mul, zero_mul, zero_add] at hexp
    exact hexp.symm
  ext α β
  fin_cases α <;> fin_cases β
  · simp only [geomProjectorSymbol_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      geomProjectorCoeff_apply, Fin.zero_eta, Fin.succ_zero_eq_one, Fin.val_zero,
      show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
      show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      show 0 + 1 ≠ 2 by decide, ↓reduceIte, hL1, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, of_apply, Matrix.cons_val_zero]
    push_cast; ring
  · simp only [geomProjectorSymbol_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      geomProjectorCoeff_apply, Fin.zero_eta, Fin.mk_one, Fin.succ_one_eq_two, Fin.val_zero,
      Fin.val_one,
      show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
      show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      ↓reduceIte, hL0, hL2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  · simp only [geomProjectorSymbol_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      geomProjectorCoeff_apply, Fin.mk_one, Fin.zero_eta, Fin.succ_zero_eq_one, Fin.val_one,
      Fin.val_zero,
      show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
      show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      show 0 + 1 ≠ 2 by decide, ↓reduceIte, hL1, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    push_cast; ring
  · simp only [geomProjectorSymbol_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      geomProjectorCoeff_apply, Fin.mk_one, Fin.succ_one_eq_two, Fin.val_one,
      show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
      show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      ↓reduceIte, hL0, hL2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast; ring

/-- At $r = 2$, $\mathbf{p}_{G_2}(0)^{\mathrm{H}} \mathbf{1}_2 = [5 / 2, 3 / 2]^\top$, which is
not proportional to $\mathbf{1}_2$ (illustrating why Lemma 4.4 /
`satisfiesSymbolConditionII_of_isUnit` replaces Lemma 4.3's adjoint-eigenvector hypothesis `(3)`
with non-singularity `3 bis.`). -/
theorem conjTranspose_geomProjectorSymbol_two_zero_mulVec_one :
    (geomProjectorSymbol 2 0)ᴴ *ᵥ (1 : Fin 2 → ℂ) = ![5 / 2, 3 / 2] := by
  have hzero : geomProjectorSymbol 2 0 = of ![![(3 / 2 : ℂ), 1 / 2], ![1, 1]] := by
    rw [geomProjectorSymbol_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hzero]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, map_ofNat] <;> norm_num

end GramAndConditions

end Papers.arxiv_2101_06434
