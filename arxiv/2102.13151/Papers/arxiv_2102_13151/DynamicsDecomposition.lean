module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13151.ApproximateClustering
public import Papers.arxiv_2102_13151.EndemicEquilibrium
public import Papers.arxiv_2102_13151.SpectralInvariance

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Orthogonal Dynamics Decomposition of NIMFA on Block-Constant Equitable Partitions

This module formalizes Section 3.1 (through the steady-state affine LTI invariance) and
Appendix E of Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on
networks: a geometric approach"* (`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Block-constant matrices and mode-subspace representation**:
   - Block-constant infection rate matrices (`NodePartition.IsBlockConstantMatrix`), equitability,
     mode-subspace representation $B = Y M Y^T$ (`eq_modeSubspaceMatrix`), range containment
     $B(\mathbb{R}^N) \subseteq \mathcal{V}_\pi$, and kernel inclusion
     $\mathcal{V}_\pi^\perp \subseteq \ker B$.
2. **Orthogonal decomposition of NIMFA (`\label{theorem:decompose_dynamics}`)**:
   - Lemma 6 (`nimfaField_mem_partitionSubspace_of_mem`) and Lemma 7
     (`curing_add_diagVecMul_mem_orthogonal`).
   - Theorem 3 (`decompose_nimfa_dynamics`): orthogonal splitting $v(t) = \tilde{v}(t) +
     v_{\mathrm{ker}}(t)$ into an autonomous $r$-dimensional NIMFA system on $\mathcal{V}_\pi$
     (equivalently cell averages on $(S^\pi, B^\pi)$) and a linear time-varying system on
     $\mathcal{V}_\pi^\perp \subseteq \ker B$, exact kernel equality criterion
     `orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot`, singular-$B^\pi$ counterexample
     `theorem3_singular_quotient_counterexample`, kernel-zero invariance
     `ker_eq_zero_of_ker_zero_init`, endemic-equilibrium membership
     `endemicEquilibrium_mem_partitionSubspace_of_isEquitable`, asymptotic vanishing
     $v_{\mathrm{ker}}(t) \to 0$ (`tendsto_ker_zero_of_isEquitable`), and steady-state affine LTI
     invariance (`steadyState_affine_lti_invariance`,
     `steadyState_affine_lti_curve_isNimfaSolution`).

## Main declarations

* `Papers.«arxiv-2102.13151».NodePartition.IsBlockConstantMatrix`,
  `Papers.«arxiv-2102.13151».NodePartition.nimfaField_mem_partitionSubspace_of_mem`,
  `Papers.«arxiv-2102.13151».NodePartition.curing_add_diagVecMul_mem_orthogonal`
* `Papers.«arxiv-2102.13151».decompose_nimfa_dynamics`,
  `Papers.«arxiv-2102.13151».orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot`,
  `Papers.«arxiv-2102.13151».theorem3_singular_quotient_counterexample`,
  `Papers.«arxiv-2102.13151».ker_eq_zero_of_ker_zero_init`,
  `Papers.«arxiv-2102.13151».endemicEquilibrium_mem_partitionSubspace_of_isEquitable`,
  `Papers.«arxiv-2102.13151».tendsto_ker_zero_of_isEquitable`,
  `Papers.«arxiv-2102.13151».steadyState_affine_lti_invariance`,
  `Papers.«arxiv-2102.13151».steadyState_affine_lti_curve_isNimfaSolution`

## Source correspondence

* `\label{lemma:first_addend_orth}`, `\label{lemma:second_addend_orth}` (`main.tex:1748-1833`):
  `NodePartition.nimfaField_mem_partitionSubspace_of_mem`,
  `NodePartition.curing_add_diagVecMul_mem_orthogonal`
* `\label{theorem:decompose_dynamics}`, `\label{ljnkrgdergrgerreg}` (`main.tex:498-536`,
  `main.tex:1726-1851`): `decompose_nimfa_dynamics`,
  `orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot`,
  `theorem3_singular_quotient_counterexample`, `ker_eq_zero_of_ker_zero_init`,
  `endemicEquilibrium_mem_partitionSubspace_of_isEquitable`, `tendsto_ker_zero_of_isEquitable`,
  `steadyState_affine_lti_invariance`, `steadyState_affine_lti_curve_isNimfaSolution`

## Formalization notes

* In `\label{theorem:decompose_dynamics}` (`main.tex:499-518`, `main.tex:1737`), the paper
  identifies $\ker B$ with $\mathcal{V}_\pi^\perp$. Under block-constancy one always has
  $\mathcal{V}_\pi^\perp \subseteq \ker B$, whereas equality holds if and only if $B^\pi$ is
  nonsingular (`orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot`), failing even for
  strictly positive symmetric irreducible matrices (`theorem3_singular_quotient_counterexample`).
  The orthogonal decomposition into $\mathcal{V}_\pi$ and $\mathcal{V}_\pi^\perp$ holds
  unconditionally (`decompose_nimfa_dynamics`), as do `ker_eq_zero_of_ker_zero_init`,
  `endemicEquilibrium_mem_partitionSubspace_of_isEquitable`, and
  `tendsto_ker_zero_of_isEquitable`.
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix Filter
open scoped RealInnerProductSpace Topology

/-! ### Section 3.1 & Appendix E: Block-constant matrices, Lemmas 6–7, and Theorem 3 -/

namespace NodePartition

variable {N r : ℕ}

/-- A matrix $B \in \mathbb{R}^{N \times N}$ is block-constant with respect to a partition
$\pi = \{\mathcal{N}_1, \dots, \mathcal{N}_r\}$ if $\beta_{ij} = \beta_{i'j'}$ whenever
$i, i' \in \mathcal{N}_p$ and $j, j' \in \mathcal{N}_l$. -/
def IsBlockConstantMatrix (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ i' ∈ π.cell p, ∀ j ∈ π.cell l, ∀ j' ∈ π.cell l,
    B i j = B i' j'

theorem isBlockConstantMatrix_def (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.IsBlockConstantMatrix B =
      ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ i' ∈ π.cell p, ∀ j ∈ π.cell l, ∀ j' ∈ π.cell l,
        B i j = B i' j' := by
  rfl

@[simp, grind =]
theorem isBlockConstantMatrix_iff (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.IsBlockConstantMatrix B ↔
      ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ i' ∈ π.cell p, ∀ j ∈ π.cell l, ∀ j' ∈ π.cell l,
        B i j = B i' j' := by
  rfl

/-- Every block-constant matrix with respect to $\pi$ induces an equitable partition. -/
theorem IsBlockConstantMatrix.isEquitable {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsBlockConstantMatrix B) : π.IsEquitable B := by
  rw [isEquitable_iff]
  intro p l i hi j hj
  exact Finset.sum_congr rfl fun k hk ↦
    (isBlockConstantMatrix_iff π B).mp hB p l i hi j hj k hk k hk

/-- Entry of the quotient matrix $B^\pi$ for a block-constant matrix $B$:
$(B^\pi)_{pl} = |\mathcal{N}_l| \beta_{i_p i_l}$. -/
theorem IsBlockConstantMatrix.quotientMatrix_apply {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B) (p l : Fin r) :
    π.quotientMatrix B p l = ((π.cell l).card : ℝ) * B (π.rep p) (π.rep l) := by
  rw [NodePartition.quotientMatrix_apply]
  have hsum : ∑ k ∈ π.cell l, B (π.rep p) k = ∑ _k ∈ π.cell l, B (π.rep p) (π.rep l) :=
    Finset.sum_congr rfl fun k hk ↦
      (isBlockConstantMatrix_iff π B).mp hB p l
        (π.rep p) (π.rep_mem_cell p) (π.rep p) (π.rep_mem_cell p)
        k hk (π.rep l) (π.rep_mem_cell l)
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Mode-subspace representation of a block-constant matrix $B$:
$B = Y \tilde{B}_{\mathcal{V}_\pi} Y^T$ with
$(\tilde{B}_{\mathcal{V}_\pi})_{pl} = \sqrt{|\mathcal{N}_p||\mathcal{N}_l|} \beta_{i_p i_l}$. -/
theorem IsBlockConstantMatrix.eq_modeSubspaceMatrix {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B) :
    B = modeSubspaceMatrix π.agitationMode
      (Matrix.of fun p l ↦
        Real.sqrt ((π.cell p).card : ℝ) * Real.sqrt ((π.cell l).card : ℝ) *
          B (π.rep p) (π.rep l)) := by
  ext i j
  rw [modeSubspaceMatrix_apply]
  have h1 : ∀ k : Fin r, k ≠ π.cellOf i →
      ∑ l : Fin r, π.agitationMode k i *
        (Matrix.of fun p l ↦
          Real.sqrt ((π.cell p).card : ℝ) * Real.sqrt ((π.cell l).card : ℝ) *
            B (π.rep p) (π.rep l)) k l *
        π.agitationMode l j = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [agitationMode_apply, mem_cell_iff_cellOf_eq, hk.symm]
  rw [Finset.sum_eq_single (π.cellOf i) (fun k _ hk ↦ h1 k hk) (by simp)]
  have h2 : ∀ l : Fin r, l ≠ π.cellOf j →
      π.agitationMode (π.cellOf i) i *
        (Matrix.of fun p l ↦
          Real.sqrt ((π.cell p).card : ℝ) * Real.sqrt ((π.cell l).card : ℝ) *
            B (π.rep p) (π.rep l)) (π.cellOf i) l *
        π.agitationMode l j = 0 := by
    intro l hl
    simp [agitationMode_apply, mem_cell_iff_cellOf_eq, hl.symm]
  rw [Finset.sum_eq_single (π.cellOf j) (fun l _ hl ↦ h2 l hl) (by simp)]
  have hpi : (0 : ℝ) < (π.cell (π.cellOf i)).card :=
    Nat.cast_pos.mpr (π.card_cell_pos (π.cellOf i))
  have hpj : (0 : ℝ) < (π.cell (π.cellOf j)).card :=
    Nat.cast_pos.mpr (π.card_cell_pos (π.cellOf j))
  have hsi : Real.sqrt ((π.cell (π.cellOf i)).card : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
  have hsj : Real.sqrt ((π.cell (π.cellOf j)).card : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpj
  have hBij : B i j = B (π.rep (π.cellOf i)) (π.rep (π.cellOf j)) :=
    (isBlockConstantMatrix_iff π B).mp hB (π.cellOf i) (π.cellOf j)
      i (π.cellOf_mem i) (π.rep (π.cellOf i)) (π.rep_mem_cell (π.cellOf i))
      j (π.cellOf_mem j) (π.rep (π.cellOf j)) (π.rep_mem_cell (π.cellOf j))
  simp only [agitationMode_apply, mem_cell_iff_cellOf_eq, ↓reduceIte, Matrix.of_apply]
  rw [hBij]
  field_simp [hsi, hsj]

/-- Symmetry of the $r \times r$ mode-coefficient matrix when $B$ is symmetric and
block-constant. -/
theorem IsBlockConstantMatrix.isSymm_modeCoeffMatrix {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hSymm : B.IsSymm) :
    (Matrix.of fun p l ↦
      Real.sqrt ((π.cell p).card : ℝ) * Real.sqrt ((π.cell l).card : ℝ) *
        B (π.rep p) (π.rep l)).IsSymm := by
  ext p l
  have hqp : B (π.rep l) (π.rep p) = B (π.rep p) (π.rep l) :=
    congr_fun (congr_fun hSymm (π.rep p)) (π.rep l)
  simp only [Matrix.transpose_apply, Matrix.of_apply, hqp]
  ring

/-- For a block-constant matrix $B$, $B x \in \mathcal{V}_\pi$ for every $x \in \mathbb{R}^N$. -/
theorem IsBlockConstantMatrix.toEuclideanLin_mem_partitionSubspace {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B)
    (x : EuclideanSpace ℝ (Fin N)) :
    B.toEuclideanLin x ∈ π.partitionSubspace := by
  rw [hB.eq_modeSubspaceMatrix, partitionSubspace_def]
  exact toEuclideanLin_modeSubspaceMatrix_mem_podSubspace π.agitationMode _ x

/-- For a block-constant matrix $B$, $B w = 0$ for every $w \in \mathcal{V}_\pi^\perp$. -/
theorem IsBlockConstantMatrix.toEuclideanLin_eq_zero_of_mem_orthogonal {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ π.partitionSubspaceᗮ) :
    B.toEuclideanLin w = 0 := by
  rw [hB.eq_modeSubspaceMatrix]
  rw [partitionSubspace_def] at hw
  exact toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal π.agitationMode _ hw

/-- For a block-constant matrix $B$, $\mathcal{V}_\pi^\perp \subseteq \ker B$. -/
theorem IsBlockConstantMatrix.orthogonal_le_ker {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B) :
    π.partitionSubspaceᗮ ≤ LinearMap.ker B.toEuclideanLin :=
  fun _ hw ↦ hB.toEuclideanLin_eq_zero_of_mem_orthogonal hw

/-- Action of a cell-constant curing rate matrix $S = \mathrm{diag}(\delta)$ on the agitation mode
$y_l$: $S y_l = \delta_{i_l} y_l$. -/
theorem toEuclideanLin_curingMatrix_agitationMode {π : NodePartition N r} {δ : Fin N → ℝ}
    (hδ : π.IsCellConstantVec δ) (l : Fin r) :
    (curingMatrix δ).toEuclideanLin (π.agitationMode l) = δ (π.rep l) • π.agitationMode l := by
  ext i
  rw [toEuclideanLin_curingMatrix_apply, PiLp.smul_apply, smul_eq_mul, agitationMode_apply]
  split_ifs with hi
  · rw [(π.isCellConstantVec_iff δ).mp hδ l i hi (π.rep l) (π.rep_mem_cell l)]
  · simp

/-- Cell-constant curing rates satisfy `NimfaAssumption1 δ π.partitionSubspace`. -/
theorem nimfaAssumption1_partitionSubspace {π : NodePartition N r} {δ : Fin N → ℝ}
    (hδ : π.IsCellConstantVec δ) :
    NimfaAssumption1 δ π.partitionSubspace := by
  rw [nimfaAssumption1_iff]
  intro v hv
  rw [partitionSubspace_def] at hv ⊢
  obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon π.agitationMode v).mp hv
  rw [podRecon_def, map_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  rw [map_smul, toEuclideanLin_curingMatrix_agitationMode hδ l]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_podSubspace_self π.agitationMode l))

/-- For a block-constant matrix $B$ and $\tilde{v} \in \mathcal{V}_\pi$,
$\mathrm{diag}(\tilde{v}) B \tilde{v} =
\sum_{l=1}^r \frac{\langle y_l, \tilde{v} \rangle \langle y_l, B \tilde{v} \rangle}
{\sqrt{|\mathcal{N}_l|}} y_l \in \mathcal{V}_\pi$. -/
theorem diagVecMul_toEuclideanLin_eq_sum_agitationMode {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B)
    {v_tilde : EuclideanSpace ℝ (Fin N)} (hv : v_tilde ∈ π.partitionSubspace) :
    diagVecMul v_tilde (B.toEuclideanLin v_tilde) =
      ∑ l : Fin r,
        ((⟪π.agitationMode l, v_tilde⟫ * ⟪π.agitationMode l, B.toEuclideanLin v_tilde⟫) /
          Real.sqrt (π.cell l).card) • π.agitationMode l := by
  have hv_rec : v_tilde =
      ∑ l : Fin r, ⟪π.agitationMode l, v_tilde⟫ • π.agitationMode l := by
    rw [partitionSubspace_def] at hv
    simpa only [podRecon_def, podCoeff_def] using
      (podRecon_podCoeff_of_mem π.orthonormal_agitationMode hv).symm
  have hBv_mem : B.toEuclideanLin v_tilde ∈ π.partitionSubspace :=
    hB.toEuclideanLin_mem_partitionSubspace v_tilde
  have hBv_rec : B.toEuclideanLin v_tilde =
      ∑ p : Fin r, ⟪π.agitationMode p, B.toEuclideanLin v_tilde⟫ • π.agitationMode p := by
    rw [partitionSubspace_def] at hBv_mem
    simpa only [podRecon_def, podCoeff_def] using
      (podRecon_podCoeff_of_mem π.orthonormal_agitationMode hBv_mem).symm
  conv_lhs => arg 2; rw [hBv_rec]
  conv_lhs => arg 1; rw [hv_rec]
  have hadd_left : ∀ (s : Finset (Fin r)) (f : Fin r → EuclideanSpace ℝ (Fin N))
      (u : EuclideanSpace ℝ (Fin N)),
      diagVecMul (∑ l ∈ s, f l) u = ∑ l ∈ s, diagVecMul (f l) u := by
    intro s f u
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, add_diagVecMul, Finset.sum_cons, ih]
  have hadd_right : ∀ (s : Finset (Fin r)) (u : EuclideanSpace ℝ (Fin N))
      (f : Fin r → EuclideanSpace ℝ (Fin N)),
      diagVecMul u (∑ p ∈ s, f p) = ∑ p ∈ s, diagVecMul u (f p) := by
    intro s u f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, diagVecMul_add, Finset.sum_cons, ih]
  rw [hadd_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_diagVecMul, hadd_right, Finset.smul_sum]
  rw [Finset.sum_eq_single l]
  · rw [diagVecMul_smul, π.diagVecMul_agitationMode l l, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      smul_smul, smul_smul]
    congr 1
    ring
  · intro p _ hpl
    rw [diagVecMul_smul, π.diagVecMul_agitationMode l p,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hpl), smul_zero, smul_zero]
  · simp

/-- **Lemma 6** (`\label{lemma:first_addend_orth}`): For a block-constant infection rate matrix
$B$, cell-constant curing rates $\delta$, and $\tilde{v} \in \mathcal{V}_\pi$, the vector
$f_{\mathrm{NIMFA}}(\tilde{v}) = B \tilde{v} - S \tilde{v} - \mathrm{diag}(\tilde{v}) B \tilde{v}$
lies in $\mathcal{V}_\pi$. -/
theorem nimfaField_mem_partitionSubspace_of_mem {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} {δ : Fin N → ℝ}
    (hB : π.IsBlockConstantMatrix B) (hδ : π.IsCellConstantVec δ)
    {v_tilde : EuclideanSpace ℝ (Fin N)} (hv : v_tilde ∈ π.partitionSubspace) :
    nimfaField δ B v_tilde ∈ π.partitionSubspace := by
  rw [nimfaField_eq_sub_diagVecMul]
  have hBv : B.toEuclideanLin v_tilde ∈ π.partitionSubspace :=
    hB.toEuclideanLin_mem_partitionSubspace v_tilde
  have hSv : (curingMatrix δ).toEuclideanLin v_tilde ∈ π.partitionSubspace :=
    (nimfaAssumption1_iff δ π.partitionSubspace).mp (nimfaAssumption1_partitionSubspace hδ)
      v_tilde hv
  have hdiag : diagVecMul v_tilde (B.toEuclideanLin v_tilde) ∈ π.partitionSubspace := by
    rw [diagVecMul_toEuclideanLin_eq_sum_agitationMode hB hv]
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
    rw [partitionSubspace_def]
    exact mem_podSubspace_self π.agitationMode l
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hBv hSv) hdiag

/-- For cell-constant curing rates $\delta$, $S v_{\mathrm{ker}} \in \mathcal{V}_\pi^\perp$
whenever $v_{\mathrm{ker}} \in \mathcal{V}_\pi^\perp$. -/
theorem toEuclideanLin_curingMatrix_mem_orthogonal {π : NodePartition N r} {δ : Fin N → ℝ}
    (hδ : π.IsCellConstantVec δ) {v_ker : EuclideanSpace ℝ (Fin N)}
    (hv_ker : v_ker ∈ π.partitionSubspaceᗮ) :
    (curingMatrix δ).toEuclideanLin v_ker ∈ π.partitionSubspaceᗮ := by
  refine (Submodule.mem_orthogonal' π.partitionSubspace _).mpr fun v hv ↦ ?_
  rw [inner_toEuclideanLin_left_of_isSymm (isSymm_curingMatrix δ)]
  have hSv : (curingMatrix δ).toEuclideanLin v ∈ π.partitionSubspace :=
    (nimfaAssumption1_iff δ π.partitionSubspace).mp (nimfaAssumption1_partitionSubspace hδ) v hv
  exact (Submodule.mem_orthogonal' π.partitionSubspace v_ker).mp hv_ker _ hSv

/-- **Lemma 7** (`\label{lemma:second_addend_orth}`): For a block-constant matrix $B$,
cell-constant curing rates $\delta$, $\tilde{v} \in \mathcal{V}_\pi$, and
$v_{\mathrm{ker}} \in \mathcal{V}_\pi^\perp$, the vector
$S v_{\mathrm{ker}} + \mathrm{diag}(v_{\mathrm{ker}}) B \tilde{v}$ lies in
$\mathcal{V}_\pi^\perp$. -/
theorem curing_add_diagVecMul_mem_orthogonal {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} {δ : Fin N → ℝ}
    (hB : π.IsBlockConstantMatrix B) (hδ : π.IsCellConstantVec δ)
    {v_tilde v_ker : EuclideanSpace ℝ (Fin N)}
    (_hv_tilde : v_tilde ∈ π.partitionSubspace) (hv_ker : v_ker ∈ π.partitionSubspaceᗮ) :
    (curingMatrix δ).toEuclideanLin v_ker + diagVecMul v_ker (B.toEuclideanLin v_tilde) ∈
      π.partitionSubspaceᗮ := by
  refine Submodule.add_mem _ (toEuclideanLin_curingMatrix_mem_orthogonal hδ hv_ker) ?_
  have hBv_mem : B.toEuclideanLin v_tilde ∈ π.partitionSubspace :=
    hB.toEuclideanLin_mem_partitionSubspace v_tilde
  have hBv_rec : B.toEuclideanLin v_tilde =
      ∑ q : Fin r, ⟪π.agitationMode q, B.toEuclideanLin v_tilde⟫ • π.agitationMode q := by
    rw [partitionSubspace_def] at hBv_mem
    simpa only [podRecon_def, podCoeff_def] using
      (podRecon_podCoeff_of_mem π.orthonormal_agitationMode hBv_mem).symm
  have hadd_right : ∀ (s : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin N))
      (f : Fin r → EuclideanSpace ℝ (Fin N)),
      diagVecMul x (∑ q ∈ s, f q) = ∑ q ∈ s, diagVecMul x (f q) := by
    intro s x f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, diagVecMul_add, Finset.sum_cons, ih]
  have hmode (l : Fin r) :
      ⟪π.agitationMode l, diagVecMul v_ker (B.toEuclideanLin v_tilde)⟫ = 0 := by
    rw [inner_diagVecMul_right, diagVecMul_comm, inner_diagVecMul_left, hBv_rec, hadd_right,
      inner_sum, Finset.sum_eq_single l]
    · rw [diagVecMul_smul, π.diagVecMul_agitationMode l l,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_smul, real_inner_smul_right]
      have horth : ⟪v_ker, π.agitationMode l⟫ = 0 :=
        (Submodule.mem_orthogonal' π.partitionSubspace v_ker).mp hv_ker _
          (by rw [partitionSubspace_def]; exact mem_podSubspace_self π.agitationMode l)
      rw [horth, mul_zero]
    · intro q _ hql
      rw [diagVecMul_smul, π.diagVecMul_agitationMode l q,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hql), smul_zero, inner_zero_right]
    · simp
  refine (Submodule.mem_orthogonal' π.partitionSubspace _).mpr fun u hu ↦ ?_
  rw [partitionSubspace_def] at hu
  obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon π.agitationMode u).mp hu
  rw [podRecon_def, real_inner_comm, sum_inner]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [real_inner_smul_left, hmode l, mul_zero]

/-- Algebraic splitting of $f_{\mathrm{NIMFA}}(\tilde{v} + v_{\mathrm{ker}})$ when
$B v_{\mathrm{ker}} = 0$. -/
theorem nimfaField_add_of_toEuclideanLin_eq_zero {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {v_tilde v_ker : EuclideanSpace ℝ (Fin N)}
    (hker : B.toEuclideanLin v_ker = 0) :
    nimfaField δ B (v_tilde + v_ker) =
      nimfaField δ B v_tilde +
        (-(curingMatrix δ).toEuclideanLin v_ker -
          diagVecMul (B.toEuclideanLin v_tilde) v_ker) := by
  rw [nimfaField_eq_sub_diagVecMul, nimfaField_eq_sub_diagVecMul, map_add, hker, add_zero,
    map_add, add_diagVecMul, diagVecMul_comm v_ker (B.toEuclideanLin v_tilde)]
  abel

/-- Cell-average projection identity:
$\frac{1}{|\mathcal{N}_l|} \sum_{i \in \mathcal{N}_l} v_i =
\frac{1}{\sqrt{|\mathcal{N}_l|}} \langle y_l, v \rangle$. -/
theorem cellAvgVec_eq_inv_sqrt_card_mul_inner_agitationMode (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) (l : Fin r) :
    π.cellAvgVec v l = (Real.sqrt (π.cell l).card)⁻¹ * ⟪π.agitationMode l, v⟫ := by
  have hpos : (0 : ℝ) < (π.cell l).card := Nat.cast_pos.mpr (π.card_cell_pos l)
  have hne : Real.sqrt (π.cell l).card ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  rw [cellAvgVec_apply, PiLp.inner_apply, ← π.sum_biUnion_cell, Finset.sum_eq_single l]
  · have hterm :
        (∑ i ∈ π.cell l, inner ℝ (π.agitationMode l i) (v i)) =
          (1 / Real.sqrt (π.cell l).card) * ∑ i ∈ π.cell l, v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [RCLike.inner_apply, agitationMode_apply, hi, mul_comm]
    rw [hterm]
    field_simp [hne, hpos.ne']
    rw [Real.sq_sqrt hpos.le, mul_comm]
  · intro q _ hql
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : i ∉ π.cell l := fun hil ↦ hql (π.eq_of_mem_cell_of_mem_cell hi hil)
    simp [RCLike.inner_apply, agitationMode_apply, hnot]
  · simp

/-- Explicit expansion of the orthogonal projection onto $\mathcal{V}_\pi$:
$\tilde{v} = \sum_{l=1}^r \langle y_l, v \rangle y_l$. -/
theorem starProjection_partitionSubspace_eq_sum_agitationMode (π : NodePartition N r)
    (v : EuclideanSpace ℝ (Fin N)) :
    π.partitionSubspace.starProjection v =
      ∑ l : Fin r, ⟪π.agitationMode l, v⟫ • π.agitationMode l := by
  rw [π.starProjection_partitionSubspace_eq_liftVec_cellAvgVec, π.liftVec_eq_sum_agitationMode]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpos : (0 : ℝ) < (π.cell l).card := Nat.cast_pos.mpr (π.card_cell_pos l)
  have hne : Real.sqrt (π.cell l).card ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  rw [π.cellAvgVec_eq_inv_sqrt_card_mul_inner_agitationMode v l, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]

end NodePartition

/-- **Theorem 3** (`\label{theorem:decompose_dynamics}`): Unconditional orthogonal decomposition
of NIMFA dynamics for any block-constant matrix $B$ and cell-constant curing rates $\delta$.
Writing $\tilde{v}(t) = P_{\mathcal{V}_\pi}(v(t)) = \mathrm{lift}(v_{\mathrm{avg}}(t))$ and
$v_{\mathrm{ker}}(t) = v(t) - \tilde{v}(t) \in \mathcal{V}_\pi^\perp \subseteq \ker B$:
1. $v(t) = \tilde{v}(t) + v_{\mathrm{ker}}(t)$ with $\tilde{v}(t) \in \mathcal{V}_\pi$ and
   $v_{\mathrm{ker}}(t) \in \mathcal{V}_\pi^\perp \subseteq \ker B$;
2. $\tilde{v}(t)$ solves the $N$-dimensional NIMFA ODE on $s$ and $\tilde{v}^\pi(t) =
   v_{\mathrm{avg}}(t)$ solves the autonomous $r$-dimensional NIMFA ODE on $(S^\pi, B^\pi)$;
3. $v_{\mathrm{ker}}(t)$ obeys the linear time-varying ODE
   $\frac{dv_{\mathrm{ker}}(t)}{dt} = -(S + \mathrm{diag}(B \tilde{v}(t))) v_{\mathrm{ker}}(t)$;
4. The cell averages satisfy
   $\frac{1}{|\mathcal{N}_l|} \sum_{i \in \mathcal{N}_l} v_i(t) =
   \frac{1}{\sqrt{|\mathcal{N}_l|}} \langle y_l, v(t) \rangle$. -/
theorem decompose_nimfa_dynamics {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsBlockConstantMatrix B) (hδ : π.IsCellConstantVec δ)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ} (hv : IsNimfaSolutionOn δ B v s) :
    let v_tilde : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ π.partitionSubspace.starProjection (v t)
    let v_ker : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ v t - v_tilde t
    let v_tilde_red : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ π.cellAvgVec (v t)
    π.partitionSubspaceᗮ ≤ LinearMap.ker B.toEuclideanLin ∧
      (∀ t, v t = v_tilde t + v_ker t ∧
        v_tilde t ∈ π.partitionSubspace ∧
        v_ker t ∈ π.partitionSubspaceᗮ ∧
        v_tilde t = π.liftVec (v_tilde_red t) ∧
        v_tilde_red t = reducedVec π.rep (v_tilde t)) ∧
      IsNimfaSolutionOn δ B v_tilde s ∧
      IsNimfaSolutionOn (reducedCuringRates π.rep δ) (π.quotientMatrix B) v_tilde_red s ∧
      (∀ t ∈ s, HasDerivWithinAt v_ker
        (-(curingMatrix δ).toEuclideanLin (v_ker t) -
          diagVecMul (B.toEuclideanLin (v_tilde t)) (v_ker t)) s t) ∧
      (∀ t (l : Fin r),
        ((π.cell l).card : ℝ)⁻¹ * ∑ i ∈ π.cell l, v t i =
          (Real.sqrt (π.cell l).card)⁻¹ * ⟪π.agitationMode l, v t⟫) := by
  intro v_tilde v_ker v_tilde_red
  have hker_le : π.partitionSubspaceᗮ ≤ LinearMap.ker B.toEuclideanLin := hB.orthogonal_le_ker
  have hpoint : ∀ t, v t = v_tilde t + v_ker t ∧
      v_tilde t ∈ π.partitionSubspace ∧
      v_ker t ∈ π.partitionSubspaceᗮ ∧
      v_tilde t = π.liftVec (v_tilde_red t) ∧
      v_tilde_red t = reducedVec π.rep (v_tilde t) := by
    intro t
    have hproj := π.starProjection_partitionSubspace_eq_liftVec_cellAvgVec (v t)
    refine ⟨(add_sub_cancel (v_tilde t) (v t)).symm,
      Submodule.starProjection_apply_mem π.partitionSubspace (v t),
      Submodule.sub_starProjection_mem_orthogonal (v t), hproj, ?_⟩
    rw [show v_tilde t = π.liftVec (v_tilde_red t) from hproj,
      π.reducedVec_liftVec π.rep_mem_cell]
  have hred_sol :
      IsNimfaSolutionOn (reducedCuringRates π.rep δ) (π.quotientMatrix B) v_tilde_red s := by
    have havg := π.cellAvgVec_isNimfaSolutionOn_of_blockConstant
      ((π.isBlockConstantMatrix_iff B).mp hB) hδ hv
    rwa [π.avgCuringRates_eq_reducedCuringRates_of_isCellConstantVec hδ π.rep_mem_cell,
      π.avgDegreeMatrix_eq_quotientMatrix_of_isEquitable hB.isEquitable] at havg
  have htilde_sol : IsNimfaSolutionOn δ B v_tilde s := by
    have hlift := π.liftVec_isNimfaSolutionOn_of_reduced hB.isEquitable hδ π.rep_mem_cell hred_sol
    rw [isNimfaSolutionOn_iff] at hlift ⊢
    intro t ht
    have heq : (fun τ ↦ π.liftVec (v_tilde_red τ)) = v_tilde := by
      ext τ i
      exact congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) (hpoint τ).2.2.2.1.symm
    rw [← heq]
    exact hlift t ht
  refine ⟨hker_le, hpoint, htilde_sol, hred_sol, fun t ht ↦ ?_, fun t l ↦ ?_⟩
  · have hdt_v := (isNimfaSolutionOn_iff δ B v s).mp hv t ht
    have hdt_tilde := (isNimfaSolutionOn_iff δ B v_tilde s).mp htilde_sol t ht
    have hsplit := hdt_v.sub hdt_tilde
    have hker_zero : B.toEuclideanLin (v_ker t) = 0 :=
      hB.toEuclideanLin_eq_zero_of_mem_orthogonal (hpoint t).2.2.1
    have hfield : nimfaField δ B (v t) - nimfaField δ B (v_tilde t) =
        -(curingMatrix δ).toEuclideanLin (v_ker t) -
          diagVecMul (B.toEuclideanLin (v_tilde t)) (v_ker t) := by
      conv_lhs => rw [(hpoint t).1]
      rw [NodePartition.nimfaField_add_of_toEuclideanLin_eq_zero hker_zero, add_sub_cancel_left]
    exact hfield ▸ hsplit
  · rw [← π.cellAvgVec_apply]
    exact π.cellAvgVec_eq_inv_sqrt_card_mul_inner_agitationMode (v t) l

/-- Exact characterization of when $\mathcal{V}_\pi^\perp = \ker B$ for a block-constant matrix
$B$: it holds if and only if $\mathcal{V}_\pi \cap \ker B = \{0\}$, equivalently if and only if
the quotient matrix $B^\pi$ has trivial kernel. -/
theorem orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot {N r : ℕ}
    (π : NodePartition N r) {B : Matrix (Fin N) (Fin N) ℝ} (hB : π.IsBlockConstantMatrix B) :
    π.partitionSubspaceᗮ = LinearMap.ker B.toEuclideanLin ↔
      LinearMap.ker (π.quotientMatrix B).mulVecLin = ⊥ := by
  have hker_le : π.partitionSubspaceᗮ ≤ LinearMap.ker B.toEuclideanLin := hB.orthogonal_le_ker
  have hlift_mulVec (w : EuclideanSpace ℝ (Fin r)) :
      B.toEuclideanLin (π.liftVec w) =
        π.liftVec (WithLp.toLp 2 ((π.quotientMatrix B).mulVec (WithLp.ofLp w))) := by
    ext i
    have hmul := congr_fun
      (((π.isEquitable_iff_matrix B).mp hB.isEquitable).mulVec_comp (WithLp.ofLp w)) i
    simpa [Matrix.toLpLin_apply, π.liftVec_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      using hmul
  constructor
  · intro heq
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    let w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
    have hBw : B.toEuclideanLin (π.liftVec w) = 0 := by
      rw [hlift_mulVec, hx]
      ext i
      simp
    have hmem_ker : π.liftVec w ∈ LinearMap.ker B.toEuclideanLin := hBw
    rw [← heq] at hmem_ker
    have hmem_V : π.liftVec w ∈ π.partitionSubspace :=
      (π.mem_partitionSubspace_iff _).mpr (π.isCellConstantVec_liftVec w)
    have h0 : π.liftVec w = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal' π.partitionSubspace _).mp hmem_ker _
        hmem_V)
    have hw0 : w = 0 := by
      rw [← π.reducedVec_liftVec π.rep_mem_cell w, h0]
      ext l
      simp
    ext l
    exact congr_arg (fun y : EuclideanSpace ℝ (Fin r) ↦ y l) hw0
  · intro hbot
    apply le_antisymm hker_le
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let xV := π.partitionSubspace.starProjection x
    let xBot := x - xV
    have hxV_mem : xV ∈ π.partitionSubspace :=
      Submodule.starProjection_apply_mem π.partitionSubspace x
    have hxBot_orth : xBot ∈ π.partitionSubspaceᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hBxBot : B.toEuclideanLin xBot = 0 :=
      hB.toEuclideanLin_eq_zero_of_mem_orthogonal hxBot_orth
    have hBxV : B.toEuclideanLin xV = 0 := by
      have hsum : x = xV + xBot := (add_sub_cancel xV x).symm
      rw [hsum, map_add, hBxBot, add_zero] at hx
      exact hx
    have hxV_const : π.IsCellConstantVec xV := (π.mem_partitionSubspace_iff xV).mp hxV_mem
    let w := reducedVec π.rep xV
    have hw_lift : π.liftVec w = xV :=
      π.liftVec_reducedVec_of_isCellConstantVec π.rep_mem_cell hxV_const
    have hmul_lift :
        π.liftVec (WithLp.toLp 2 ((π.quotientMatrix B).mulVec (WithLp.ofLp w))) = 0 := by
      rw [← hlift_mulVec, hw_lift, hBxV]
    have hmul : (π.quotientMatrix B).mulVec (WithLp.ofLp w) = 0 := by
      have hred := congr_arg (reducedVec π.rep) hmul_lift
      rw [π.reducedVec_liftVec π.rep_mem_cell] at hred
      ext l
      simpa using congr_arg (fun y : EuclideanSpace ℝ (Fin r) ↦ y l) hred
    have hw_ker : WithLp.ofLp w ∈ LinearMap.ker (π.quotientMatrix B).mulVecLin := hmul
    rw [hbot, Submodule.mem_bot] at hw_ker
    have hxV_zero : xV = 0 := by
      rw [← hw_lift]
      ext i
      have hwi : w (π.cellOf i) = 0 := congr_fun hw_ker (π.cellOf i)
      simp [hwi]
    simpa [xBot, hxV_zero] using hxBot_orth

/-- Four-node balanced partition $\pi = \{\{0, 1\}, \{2, 3\}\}$ witnessing a singular quotient
matrix $B^\pi$ for the complete all-ones matrix. -/
def singularQuotientPartition : NodePartition 4 2 where
  cell := ![{0, 1}, {2, 3}]
  isNodePartition :=
    ⟨by decide, fun l p hne ↦ by fin_cases l <;> fin_cases p <;> first | contradiction | decide,
      by decide⟩

/-- **Singular-$B^\pi$ Counterexample for Theorem 3**: on $N = 4$ with
$\pi = \{\{0, 1\}, \{2, 3\}\}$, all-ones symmetric strictly positive matrix
$B = \mathbf{1}_{4 \times 4}$, and $\delta = \mathbf{1}$, all assumptions (`NimfaAssumption3`,
`NimfaAssumption4`, equitability, block-constancy, cell-constancy) hold, yet
$\mathcal{V}_\pi^\perp \ne \ker B$ ($\dim \mathcal{V}_\pi^\perp = 2 < 3 = \dim \ker B$), with
$y_1 - y_2 \in \ker B \setminus \mathcal{V}_\pi^\perp$. -/
theorem theorem3_singular_quotient_counterexample :
    let π := singularQuotientPartition
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun _ _ ↦ 1)
    let δ : Fin 4 → ℝ := fun _ ↦ 1
    NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
      π.IsBlockConstantMatrix B ∧ π.IsEquitable B ∧ π.IsCellConstantVec δ ∧
      (π.agitationMode 0 - π.agitationMode 1) ∈ LinearMap.ker B.toEuclideanLin ∧
      (π.agitationMode 0 - π.agitationMode 1) ∉ π.partitionSubspaceᗮ ∧
      π.partitionSubspaceᗮ ≠ LinearMap.ker B.toEuclideanLin ∧
      LinearMap.ker (π.quotientMatrix B).mulVecLin ≠ ⊥ ∧
      Module.finrank ℝ (π.partitionSubspaceᗮ) = 2 ∧
      Module.finrank ℝ (LinearMap.ker B.toEuclideanLin) = 3 := by
  intro π B δ
  have hB_block : π.IsBlockConstantMatrix B := by
    rw [NodePartition.isBlockConstantMatrix_iff]
    intro p l i _ i' _ j _ j' _
    rfl
  have h3 : NimfaAssumption3 δ B :=
    (nimfaAssumption3_iff δ B).mpr ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ zero_le_one⟩
  have h4 : NimfaAssumption4 B := by
    rw [nimfaAssumption4_iff]
    refine ⟨by ext i j; rfl, ?_⟩
    have hnonneg : ∀ i j : Fin 4, 0 ≤ B i j := fun _ _ ↦ zero_le_one
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
    intro i j
    exact ⟨1, Nat.one_pos, by rw [pow_one]; norm_num [B]⟩
  have hδ : π.IsCellConstantVec δ := by
    rw [NodePartition.isCellConstantVec_iff]
    intro _ _ _ _ _; rfl
  have hdiff_ker : π.agitationMode 0 - π.agitationMode 1 ∈ LinearMap.ker B.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    ext i
    have hc0 : (π.cell 0).card = 2 := by decide
    have hc1 : (π.cell 1).card = 2 := by decide
    simp only [map_sub, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, NodePartition.agitationMode_def, hc0, hc1, Nat.cast_ofNat, B,
      Matrix.of_apply, PiLp.zero_apply, one_mul]
    have hm00 : (0 : Fin 4) ∈ π.cell 0 := by decide
    have hm01 : (1 : Fin 4) ∈ π.cell 0 := by decide
    have hm02 : (2 : Fin 4) ∉ π.cell 0 := by decide
    have hm03 : (3 : Fin 4) ∉ π.cell 0 := by decide
    have hm10 : (0 : Fin 4) ∉ π.cell 1 := by decide
    have hm11 : (1 : Fin 4) ∉ π.cell 1 := by decide
    have hm12 : (2 : Fin 4) ∈ π.cell 1 := by decide
    have hm13 : (3 : Fin 4) ∈ π.cell 1 := by decide
    simp only [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, ↓reduceIte]
    ring
  have hdiff_not_orth : π.agitationMode 0 - π.agitationMode 1 ∉ π.partitionSubspaceᗮ := by
    intro hmem
    have hy0_mem : π.agitationMode 0 ∈ π.partitionSubspace := by
      rw [NodePartition.partitionSubspace_def]
      exact mem_podSubspace_self π.agitationMode 0
    have h0 := (Submodule.mem_orthogonal' π.partitionSubspace _).mp hmem _ hy0_mem
    have horth := orthonormal_iff_ite.mp π.orthonormal_agitationMode
    rw [inner_sub_left, horth 0 0, horth 1 0] at h0
    norm_num at h0
  have hne_sub : π.partitionSubspaceᗮ ≠ LinearMap.ker B.toEuclideanLin := by
    intro heq
    exact hdiff_not_orth (heq ▸ hdiff_ker)
  have hne_qker : LinearMap.ker (π.quotientMatrix B).mulVecLin ≠ ⊥ := by
    intro hbot
    exact hne_sub ((orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot π hB_block).mpr
      hbot)
  have hfin_bot : Module.finrank ℝ (π.partitionSubspaceᗮ) = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal π.partitionSubspace
    rw [π.finrank_partitionSubspace, finrank_euclideanSpace_fin] at hsum
    omega
  have hfin_ker : Module.finrank ℝ (LinearMap.ker B.toEuclideanLin) = 3 := by
    have hrange : LinearMap.range B.toEuclideanLin = Submodule.span ℝ {allOnesVec 4} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨∑ j : Fin 4, x j, ?_⟩
        ext i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B]
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 / 4 : ℝ)), ?_⟩
        ext i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B]
    have hfin_range : Module.finrank ℝ (LinearMap.range B.toEuclideanLin) = 1 := by
      rw [hrange, finrank_span_singleton]
      intro h0
      have h00 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) h0
      simp at h00
    have hnk := B.toEuclideanLin.finrank_range_add_finrank_ker
    rw [hfin_range, finrank_euclideanSpace_fin] at hnk
    omega
  exact ⟨h3, h4, hB_block, hB_block.isEquitable, hδ, hdiff_ker, hdiff_not_orth,
    hne_sub, hne_qker, hfin_bot, hfin_ker⟩

/-- Linear operator $S + \mathrm{diag}(B v_*)$ governing the steady-state affine kernel
dynamics. -/
noncomputable def steadyStateKernelOp {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v_star : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (curingMatrix (fun i ↦ δ i + B.toEuclideanLin v_star i)).toEuclideanLin.toContinuousLinearMap

theorem steadyStateKernelOp_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v_star : EuclideanSpace ℝ (Fin N)) :
    steadyStateKernelOp δ B v_star =
      (curingMatrix (fun i ↦ δ i + B.toEuclideanLin v_star i)).toEuclideanLin.toContinuousLinearMap
    := by
  rfl

@[simp, grind =]
theorem steadyStateKernelOp_apply {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (v_star w : EuclideanSpace ℝ (Fin N)) :
    steadyStateKernelOp δ B v_star w =
      (curingMatrix δ).toEuclideanLin w + diagVecMul (B.toEuclideanLin v_star) w := by
  ext i
  rw [steadyStateKernelOp_def, LinearMap.coe_toContinuousLinearMap',
    toEuclideanLin_curingMatrix_apply, PiLp.add_apply, toEuclideanLin_curingMatrix_apply,
    diagVecMul_apply]
  ring

private theorem steadyStateKernelOp_mem_orthogonal {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ} {v_star : EuclideanSpace ℝ (Fin N)}
    (hB : π.IsBlockConstantMatrix B) (hδ : π.IsCellConstantVec δ)
    (hv_star_mem : v_star ∈ π.partitionSubspace)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ π.partitionSubspaceᗮ) :
    steadyStateKernelOp δ B v_star w ∈ π.partitionSubspaceᗮ := by
  rw [steadyStateKernelOp_apply, diagVecMul_comm]
  exact π.curing_add_diagVecMul_mem_orthogonal hB hδ hv_star_mem hw

private theorem hasDerivAt_exp_neg_smul_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (w₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) w₀)
      (-A (NormedSpace.exp ((-t) • A) w₀)) t := by
  have hexp_op : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      (-(A * NormedSpace.exp ((-t) • A))) t := by
    have h1 := (hasDerivAt_exp_smul_const' A (-t)).scomp t (hasDerivAt_id' t).neg
    simpa [Function.comp_def, neg_one_smul] using h1
  have h2 := ((ContinuousLinearMap.apply ℝ E w₀).hasFDerivAt
    (x := NormedSpace.exp ((-t) • A))).comp_hasDerivAt t hexp_op
  simpa [Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_def] using h2

private theorem norm_le_zero_on_Ici_of_linear_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {A : E →L[ℝ] E}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-A (f t)) (Ici 0) t)
    (hf0 : f 0 = 0) :
    EqOn f (fun _ ↦ 0) (Ici 0) := by
  intro T (hT : 0 ≤ T)
  have hcont : ContinuousOn f (Icc 0 T) :=
    fun t ht ↦ (hf t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (-A (f t)) t := fun t ht ↦
    (hf t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := f) (f' := fun t ↦ -A (f t)) (a := 0) (b := T) (t₀ := 0) (δ := 0) (K := ‖A‖) (ε := 0)
    ⟨le_rfl, hT⟩ hcont hderiv (by simp [hf0])
    (fun t _ ↦ by rw [add_zero, norm_neg]; exact A.le_opNorm (f t))
  rw [← norm_le_zero_iff]
  simpa only [gronwallBound_ε0_δ0] using hgron T ⟨hT, le_rfl⟩

/-- **Steady-state affine LTI invariance (`main.tex:532-536`)**: if $v_* \in \mathcal{V}_\pi$
is a NIMFA equilibrium ($f_{\mathrm{NIMFA}}(v_*) = 0$) and $v$ solves NIMFA on $[0, \infty)$ with
$v(0) - v_* \in \mathcal{V}_\pi^\perp$, then $\tilde{v}(t) = v_*$ identically,
$v_{\mathrm{ker}}(t) = v(t) - v_* \in \mathcal{V}_\pi^\perp$ obeys the LTI equation
$\frac{dv_{\mathrm{ker}}(t)}{dt} = -(S + \mathrm{diag}(B v_*)) v_{\mathrm{ker}}(t)$, and
$v(t) = v_* + \exp(-t (S + \mathrm{diag}(B v_*))) (v(0) - v_*)$ for all $t \ge 0$. -/
theorem steadyState_affine_lti_invariance {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsBlockConstantMatrix B) (hδ : π.IsCellConstantVec δ)
    {v_star : EuclideanSpace ℝ (Fin N)} (hv_star_mem : v_star ∈ π.partitionSubspace)
    (hv_star_eq : nimfaField δ B v_star = 0)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv0 : v 0 - v_star ∈ π.partitionSubspaceᗮ) :
    let v_tilde : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ π.partitionSubspace.starProjection (v t)
    let v_ker : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ v t - v_tilde t
    ∀ t ∈ Ici (0 : ℝ),
      v_tilde t = v_star ∧
      v_ker t = v t - v_star ∧
      v_ker t ∈ π.partitionSubspaceᗮ ∧
      HasDerivWithinAt v_ker (-(steadyStateKernelOp δ B v_star) (v_ker t)) (Ici 0) t ∧
      v_ker t = NormedSpace.exp ((-t) • steadyStateKernelOp δ B v_star) (v_ker 0) := by
  intro v_tilde v_ker
  obtain ⟨-, hpoint, htilde_sol, -, hker_deriv, -⟩ := decompose_nimfa_dynamics π hB hδ hv
  have hv_tilde0 : v_tilde 0 = v_star := by
    have hsplit : v 0 = v_star + (v 0 - v_star) := (add_sub_cancel v_star (v 0)).symm
    dsimp only [v_tilde]
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hv_star_mem,
      (Submodule.starProjection_apply_eq_zero_iff π.partitionSubspace).mpr hv0, add_zero]
  have hconst_sol : IsNimfaSolutionOn δ B (fun _ ↦ v_star) (Ici 0) := by
    rw [isNimfaSolutionOn_iff]
    intro t _
    simpa [hv_star_eq] using hasDerivWithinAt_const t (Ici (0 : ℝ)) v_star
  have hv_tilde_eq : EqOn v_tilde (fun _ ↦ v_star) (Ici 0) :=
    eqOn_of_isNimfaSolutionOn_Ici htilde_sol hconst_sol hv_tilde0
  let A := steadyStateKernelOp δ B v_star
  let w_exp : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ NormedSpace.exp ((-t) • A) (v_ker 0)
  have hker_deriv_op : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v_ker (-A (v_ker t)) (Ici 0) t := by
    intro t ht
    have h1 := hker_deriv t ht
    have heq : -(curingMatrix δ).toEuclideanLin (v_ker t) -
        diagVecMul (B.toEuclideanLin (v_tilde t)) (v_ker t) = -A (v_ker t) := by
      rw [hv_tilde_eq ht, steadyStateKernelOp_apply]
      abel
    exact heq ▸ h1
  have hdiff_zero : EqOn (fun t ↦ v_ker t - w_exp t) (fun _ ↦ 0) (Ici 0) := by
    refine norm_le_zero_on_Ici_of_linear_deriv (A := A) (fun t ht ↦ ?_) ?_
    · have hsub := (hker_deriv_op t ht).fun_sub
        (hasDerivAt_exp_neg_smul_apply A (v_ker 0) t).hasDerivWithinAt
      have hrw : -A (v_ker t) - -A (w_exp t) = -A (v_ker t - w_exp t) := by
        rw [map_sub A (v_ker t) (w_exp t)]; abel
      exact hrw ▸ hsub
    · simp [w_exp]
  intro t ht
  have ht_eq := hv_tilde_eq ht
  have hw_eq : v_ker t = w_exp t := sub_eq_zero.mp (hdiff_zero ht)
  exact ⟨ht_eq, by simp [v_ker, ht_eq], (hpoint t).2.2.1, hker_deriv_op t ht, hw_eq⟩

/-- Converse affine LTI invariance: for any $w_0 \in \mathcal{V}_\pi^\perp$ and any equilibrium
$v_* \in \mathcal{V}_\pi$, the curve $t \mapsto v_* + \exp(-t (S + \mathrm{diag}(B v_*))) w_0$
stays in the affine subspace $v_* + \mathcal{V}_\pi^\perp$ and solves NIMFA globally on
$\mathbb{R}$. -/
theorem steadyState_affine_lti_curve_isNimfaSolution {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsBlockConstantMatrix B) (hδ : π.IsCellConstantVec δ)
    {v_star w₀ : EuclideanSpace ℝ (Fin N)} (hv_star_mem : v_star ∈ π.partitionSubspace)
    (hv_star_eq : nimfaField δ B v_star = 0) (hw₀ : w₀ ∈ π.partitionSubspaceᗮ) :
    let v : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun t ↦ v_star + NormedSpace.exp ((-t) • steadyStateKernelOp δ B v_star) w₀
    (∀ t, v t - v_star ∈ π.partitionSubspaceᗮ) ∧ IsNimfaSolution δ B v := by
  intro v
  let A := steadyStateKernelOp δ B v_star
  let w : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ NormedSpace.exp ((-t) • A) w₀
  have hw_mem : ∀ t, w t ∈ π.partitionSubspaceᗮ := by
    intro t
    have hpow : ∀ n : ℕ, (((-t) • A) ^ n) w₀ ∈ π.partitionSubspaceᗮ := by
      intro n
      induction n with
      | zero => simpa using hw₀
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          FunLike.coe_smul, Pi.smul_apply]
        exact π.partitionSubspaceᗮ.smul_mem (-t)
          (steadyStateKernelOp_mem_orthogonal π hB hδ hv_star_mem ih)
    have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n) w₀) (w t) := by
      have hs : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n :=
        NormedSpace.expSeries_summable' ((-t) • A)
      have hexp_eq : NormedSpace.exp ((-t) • A) =
          ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n :=
        congr_fun (NormedSpace.exp_eq_tsum ℝ) ((-t) • A)
      have hev := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) w₀).continuous
      have hhas := hs.hasSum.map (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) w₀) hev
      rw [← hexp_eq] at hhas
      exact hhas
    have hmem_term : ∀ n : ℕ,
        ((n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n) w₀ ∈ π.partitionSubspaceᗮ := by
      intro n
      rw [FunLike.coe_smul, Pi.smul_apply]
      exact π.partitionSubspaceᗮ.smul_mem _ (hpow n)
    have hclosed : IsClosed (π.partitionSubspaceᗮ : Set (EuclideanSpace ℝ (Fin N))) :=
      Submodule.isClosed_orthogonal π.partitionSubspace
    exact hclosed.mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ hmem_term n)
  refine ⟨fun t ↦ by simpa [v, w] using hw_mem t, ?_⟩
  rw [isNimfaSolution_iff]
  intro t
  have hdv : HasDerivAt v (-A (w t)) t := by
    simpa [v, w] using (hasDerivAt_exp_neg_smul_apply A w₀ t).const_add v_star
  have hker_zero : B.toEuclideanLin (w t) = 0 :=
    hB.toEuclideanLin_eq_zero_of_mem_orthogonal (hw_mem t)
  have hfield : nimfaField δ B (v t) = -A (w t) := by
    change nimfaField δ B (v_star + w t) = -A (w t)
    rw [NodePartition.nimfaField_add_of_toEuclideanLin_eq_zero hker_zero, hv_star_eq, zero_add,
      steadyStateKernelOp_apply, diagVecMul_comm]
    abel
  exact hfield ▸ hdv

/-- If a NIMFA solution on $[a, \infty)$ for an equitable partition $\pi$ and cell-constant
curing rates $\delta$ has $v_{\mathrm{ker}}(a) = 0$ (equivalently $v(a) \in \mathcal{V}_\pi$),
then $v(t) \in \mathcal{V}_\pi$ and $v_{\mathrm{ker}}(t) = 0$ for all $t \ge a$ (`main.tex:530`).
-/
theorem ker_eq_zero_of_ker_zero_init {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ} (hv : IsNimfaSolutionOn δ B v (Ici a))
    (hv_ker0 : v a - π.partitionSubspace.starProjection (v a) = 0) :
    ∀ t ∈ Ici a,
      v t ∈ π.partitionSubspace ∧ v t - π.partitionSubspace.starProjection (v t) = 0 := by
  have hva_mem : v a ∈ π.partitionSubspace := by
    have heq : π.partitionSubspace.starProjection (v a) = v a := (sub_eq_zero.mp hv_ker0).symm
    exact heq ▸ Submodule.starProjection_apply_mem π.partitionSubspace (v a)
  have hva_const : π.IsCellConstantVec (v a) := (π.mem_partitionSubspace_iff (v a)).mp hva_mem
  obtain ⟨hconst, -, -, -⟩ :=
    π.equitable_nimfa_reduction_Ici hB hδ hv hva_const π.rep_mem_cell
  intro t ht
  have ht_mem : v t ∈ π.partitionSubspace := (hconst t ht).2
  refine ⟨ht_mem, ?_⟩
  rw [Submodule.starProjection_eq_self_iff.mpr ht_mem, sub_self]

/-- Under an equitable partition $\pi$ of an irreducible matrix $B$ with positive cell-constant
curing rates $\delta$ and $R_0 > 1$, the positive endemic equilibrium $v_\infty$ lies in
$\mathcal{V}_\pi$ (and hence is constant on each cell of $\pi$, `main.tex:530`). -/
theorem endemicEquilibrium_mem_partitionSubspace_of_isEquitable {N r : ℕ}
    (π : NodePartition N r) {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB_eq : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    (hδ_pos : ∀ i, 0 < δ i) (hB_irr : B.IsIrreducible)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    endemicEquilibrium δ B ∈ π.partitionSubspace ∧
      π.IsCellConstantVec (endemicEquilibrium δ B) := by
  have hNpos : 0 < N := pos_of_one_lt_nimfaBasicReproductionNumber hR0
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  let v₀ : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • allOnesVec N
  have hv₀_Icc : ∀ i : Fin N, v₀ i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    simp only [v₀, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one, mem_Icc]
    norm_num
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hNpos⟩) h0
    simp only [v₀, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      PiLp.zero_apply] at hi
    norm_num at hi
  have hv₀_mem : v₀ ∈ π.partitionSubspace := by
    rw [π.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
    intro l i _ j _
    simp [v₀]
  obtain ⟨v, hv_init, hv_sol, _⟩ :=
    exists_nimfa_trajectory_Ici (fun i ↦ (hδ_pos i).le) hB_irr.nonneg 0 hv₀_Icc
  have hv_mem : ∀ t ∈ Ici (0 : ℝ), v t ∈ π.partitionSubspace :=
    mem_Ici_of_isNimfaInvariantSubspace
      (π.isNimfaInvariantSubspace_partitionSubspace hB_eq hδ) (hv_init ▸ hv₀_mem) hv_sol
  have htend : Tendsto v atTop (𝓝 (endemicEquilibrium δ B)) :=
    tendsto_nimfa_endemicEquilibrium hδ_pos hB_irr hR0 hv_sol
      (hv_init ▸ hv₀_Icc) (hv_init ▸ hv₀_ne)
  have hlim_mem : endemicEquilibrium δ B ∈ π.partitionSubspace :=
    (Submodule.isClosed_of_finiteDimensional π.partitionSubspace).mem_of_tendsto htend
      (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦ hv_mem t ht)
  exact ⟨hlim_mem, (π.mem_partitionSubspace_iff _).mp hlim_mem⟩

/-- Asymptotic convergence $v_{\mathrm{ker}}(t) = v(t) - P_{\mathcal{V}_\pi}(v(t)) \to 0$ as
$t \to \infty$ (`main.tex:530`): for an equitable partition $\pi$ of an irreducible matrix $B$
with positive cell-constant curing rates $\delta$ and any NIMFA trajectory $v$ starting in
$[0, 1]^N$, the orthogonal component $v_{\mathrm{ker}}(t)$ converges to $0$ (covering both the
subcritical/threshold regime $R_0 \le 1$ and the supercritical regime $R_0 > 1$). -/
theorem tendsto_ker_zero_of_isEquitable {N r : ℕ} (π : NodePartition N r)
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB_eq : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    (hδ_pos : ∀ i, 0 < δ i) (hB_irr : B.IsIrreducible)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv : IsNimfaSolutionOn δ B v (Ici 0))
    (hv0 : ∀ i, v 0 i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ v t - π.partitionSubspace.starProjection (v t)) atTop (𝓝 0) := by
  let P : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    π.partitionSubspace.starProjection
  have hlim_of_tendsto {v_lim : EuclideanSpace ℝ (Fin N)}
      (htend : Tendsto v atTop (𝓝 v_lim)) (hv_lim : v_lim ∈ π.partitionSubspace) :
      Tendsto (fun t ↦ v t - P (v t)) atTop (𝓝 0) := by
    have hPtend : Tendsto (fun t ↦ P (v t)) atTop (𝓝 (P v_lim)) :=
      P.continuous.continuousAt.tendsto.comp htend
    rw [Submodule.starProjection_eq_self_iff.mpr hv_lim] at hPtend
    simpa only [sub_self] using htend.sub hPtend
  rcases le_or_gt (nimfaBasicReproductionNumber δ B) 1 with hR0_le | hR0_gt
  · exact hlim_of_tendsto
      ((nimfa_eq_zero_and_tendsto_zero_of_R0_le_one hδ_pos hB_irr hR0_le).2 v hv hv0)
      π.partitionSubspace.zero_mem
  · by_cases hv0_eq : v 0 = 0
    · have hconst : IsNimfaSolutionOn δ B (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N))) (Ici 0) := by
        rw [isNimfaSolutionOn_iff]
        intro t _
        simpa [nimfaField_zero] using
          hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin N))
      have heq0 : EqOn v (fun _ ↦ 0) (Ici 0) :=
        eqOn_of_isNimfaSolutionOn_Ici hv hconst hv0_eq
      have htend0 : Tendsto v atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦
          (heq0 ht).symm)
      exact hlim_of_tendsto htend0 π.partitionSubspace.zero_mem
    · exact hlim_of_tendsto
        (tendsto_nimfa_endemicEquilibrium hδ_pos hB_irr hR0_gt hv hv0 hv0_eq)
        (endemicEquilibrium_mem_partitionSubspace_of_isEquitable π hB_eq hδ hδ_pos hB_irr
          hR0_gt).1

end Papers.arxiv_2102_13151
