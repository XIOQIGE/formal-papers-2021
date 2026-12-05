module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, Joseph M. Coale,
   "Implicit Methods with Reduced Memory for Thermal Radiative Transfer", arXiv:2103.02726 (v1),
   https://arxiv.org/abs/2103.02726. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02726.AngularQuadrature
public import Papers.arxiv_2103_02726.PODIntensity

/-!
# POD of the Remainder Term

Formalization of Section 3.2 (POD of the Remainder Term) and the corresponding Section 4 rank,
singular-value, and memory-storage properties of Dmitriy Y. Anistratov and Joseph M. Coale,
*Implicit Methods with Reduced Memory for Thermal Radiative Transfer*, `arXiv:2103.02726v1`:

1. **$P_2$ Matrix Decomposition of Discrete Intensity**: decomposing a 2D discrete group intensity
   `I : Fin M → Fin J → ℝ` into its cellwise $P_2$ angular expansion `p2ApproxGrid` /
   `p2ApproxMatrix` and remainder `p2RemainderGrid` / `p2RemainderMatrix` ($\Delta A_I$), together
   with the exact matrix identity
   `intensityMatrix I = p2ApproxMatrix μ w I + p2RemainderMatrix μ w I`.
2. **POD-RT Approximation, Exact Residual Identity, and Affine Eckart–Young Optimality**:
   combining the $P_2$ matrix with a rank-`r` POD truncation `podRankTrunc D' r` of
   `p2RemainderMatrix μ w I` into `podRemainderApproxMatrix` (and its canonical constructor
   `podRemainderCanonicalApprox`). The approximation error on `intensityMatrix I` equals
   `p2RemainderMatrix μ w I - podRankTrunc D' r` identically, yielding exact spectral 2-norm and
   Frobenius errors, affine Eckart–Young–Mirsky optimality over all approximations
   `p2ApproxMatrix μ w I + B` with `B.rank ≤ r`, rank monotonicity, entrywise `ℓ^∞` bounds,
   pure-$P_2$ recovery at `r = 0`, and full-rank exact recovery.
3. **Three-Moment Rank Reduction Theorem**: under a degree-4 exact angular quadrature with at least
   `3` distinct nodes and strictly positive weights, every spatial row of `p2RemainderMatrix μ w I`
   is orthogonal to the three linearly independent weighted monomial vectors `w`, `μ * w`, and
   `μ ^ 2 * w`. Hence `(p2RemainderMatrix μ w I).rank ≤ M - 3`, all singular values at index
   `ℓ ≥ M - 3` vanish, and `podRemainderApproxMatrix` recovers `intensityMatrix I` identically for
   every `r ≥ M - 3`. Specializing to the 8-point double-$S_4$ Gauss–Legendre rule proves
   `rank ≤ 5` and exact recovery for all `r ≥ 5` (`r = 5, 6, 7, 8`).
4. **Per-Group POD-RT Storage Size and Concrete Double-$S_4$ Witness**: the element count
   `podRemainderGroupStorage J M r = r * (J + M + 1) + 2 * J`, strict monotonicity in `r`, strict
   memory reduction on the Fleck–Cummings grid (`J = 100, M = 8`) precisely for `r ≤ 5`, and a
   concrete positive non-quadratic double-$S_4$ intensity witness showing nonzero remainder at
   `r = 0`, rank at most `5`, and exact recovery at `r = 5`.

## Main declarations

- `Papers.«arxiv-2103.02726».p2ApproxGrid`, `Papers.«arxiv-2103.02726».p2RemainderGrid`,
  `Papers.«arxiv-2103.02726».p2ApproxMatrix`, `Papers.«arxiv-2103.02726».p2RemainderMatrix`,
  `Papers.«arxiv-2103.02726».intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix`: 2D discrete
  $P_2$
  plus remainder matrix decomposition.
- `Papers.«arxiv-2103.02726».podRemainderApproxMatrix`,
  `Papers.«arxiv-2103.02726».podRemainderCanonicalApprox`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_apply`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_zero`,
  `Papers.«arxiv-2103.02726».intensityMatrix_sub_podRemainderApproxMatrix`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRemainderApproxMatrix`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRemainderApproxMatrix_of_lt`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRemainderApproxMatrix_le`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRemainderApproxMatrix_antitone`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRemainderApproxMatrix_sq`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRemainderApproxMatrix_norm_sq`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRemainderApproxMatrix_le`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRemainderApproxMatrix_antitone`,
  `Papers.«arxiv-2103.02726».abs_sub_podRemainderApproxMatrix_le_l2_opNorm`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_eq_self_of_ge`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_eq_self_of_rank_le`: POD-RT reconstruction,
  exact
  residual identity, affine Eckart–Young–Mirsky optimality, and exact recovery.
- `Papers.«arxiv-2103.02726».rank_p2RemainderMatrix_le_sub_three`,
  `Papers.«arxiv-2103.02726».singularValues_p2RemainderMatrix_eq_zero_of_ge`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_eq_self_of_sub_three_le`,
  `Papers.«arxiv-2103.02726».rank_p2RemainderMatrix_doubleS4_le_five`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_doubleS4_eq_self_of_five_le`: three-moment
  rank
  reduction (`rank ≤ M - 3`) and exact recovery on double-$S_4$ for `r ≥ 5`.
- `Papers.«arxiv-2103.02726».podRemainderGroupStorage`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_eq_podIntensity_add`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_strictMono`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_lt_full_iff`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_lt_full_fleckCummings_iff`,
  `Papers.«arxiv-2103.02726».witnessDoubleS4Intensity`,
  `Papers.«arxiv-2103.02726».witnessDoubleS4_podRemainder_summary`: per-group POD-RT storage
  analysis and
  concrete non-quadratic double-$S_4$ non-vacuity witness.

## Source correspondence

In `IMRM-for-TRT-preprint-arXiv.tex` (Section 3.2, lines 469–515;
Section 4, lines 568–576 and 590–615):
- $P_2$ plus remainder decomposition (Eqs. (19)–(20), lines 471–489):
  `Papers.«arxiv-2103.02726».p2ApproxGrid`, `Papers.«arxiv-2103.02726».p2RemainderGrid`,
  `Papers.«arxiv-2103.02726».p2ApproxMatrix`, `Papers.«arxiv-2103.02726».p2RemainderMatrix`,
  `Papers.«arxiv-2103.02726».intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix`.
- Remainder SVD `\label{delta-A-svd}` (Eq. (21)), rank-`r` POD truncation (Eq. (22)), and POD-RT
  reconstruction `\label{POD-delta-I}` (Eq. (23), lines 490–512):
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix`,
  `Papers.«arxiv-2103.02726».podRemainderCanonicalApprox`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_apply`,
  `Papers.«arxiv-2103.02726».intensityMatrix_sub_podRemainderApproxMatrix`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRemainderApproxMatrix`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRemainderApproxMatrix_le`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRemainderApproxMatrix_le`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_eq_self_of_ge`.
- Three-moment vanishing of trailing singular values for $r = 5, 6, 7$ on double-$S_4$ (Section 4,
  lines 572–574): `Papers.«arxiv-2103.02726».rank_p2RemainderMatrix_le_sub_three`,
  `Papers.«arxiv-2103.02726».singularValues_p2RemainderMatrix_eq_zero_of_ge`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_eq_self_of_sub_three_le`,
  `Papers.«arxiv-2103.02726».rank_p2RemainderMatrix_doubleS4_le_five`,
  `Papers.«arxiv-2103.02726».podRemainderApproxMatrix_doubleS4_eq_self_of_five_le`.
- Per-group POD-RT storage $r(J + M + 1) + 2J$ (line 514) and Fleck–Cummings memory-reduction
  range $r = 1, \dots, 5$ (lines 602–603, `\label{data-POD}`):
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_eq_podIntensity_add`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_strictMono`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_lt_full_iff`,
  `Papers.«arxiv-2103.02726».podRemainderGroupStorage_lt_full_fleckCummings_iff`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_02726

/-! ### 1. $P_2$ Matrix Decomposition of Discrete Intensity (Eqs. (19)–(20)) -/

section P2Decomposition

/-- Cellwise $P_2$ angular approximation of a 2D discrete group intensity `I : Fin M → Fin J → ℝ`
under angular quadrature `(μ, w)`, evaluated at direction `m` and spatial cell `j`. -/
def p2ApproxGrid {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (m : Fin M) (j : Fin J) : ℝ :=
  p2Expansion μ w (fun m' ↦ I m' j) m

/-- Definitional expansion of `Papers.«arxiv-2103.02726».p2ApproxGrid`. -/
theorem p2ApproxGrid_def {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (m : Fin M) (j : Fin J) :
    p2ApproxGrid μ w I m j = p2Expansion μ w (fun m' ↦ I m' j) m := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».p2ApproxGrid`. -/
@[simp, grind =]
theorem p2ApproxGrid_apply {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (m : Fin M) (j : Fin J) :
    p2ApproxGrid μ w I m j =
      p2ExpansionTerm (μ m) (discreteScalarFlux w (fun m' ↦ I m' j))
        (discreteCurrent μ w (fun m' ↦ I m' j))
        (discreteEddingtonFactor μ w (fun m' ↦ I m' j)) := rfl

/-- Cellwise $P_2$ remainder grid $\Delta I_{m,j} = I_{m,j} - I_{P_2, m, j}$ of a 2D discrete
group intensity `I : Fin M → Fin J → ℝ` under angular quadrature `(μ, w)`. -/
def p2RemainderGrid {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (m : Fin M) (j : Fin J) : ℝ :=
  p2Remainder μ w (fun m' ↦ I m' j) m

/-- Definitional expansion of `Papers.«arxiv-2103.02726».p2RemainderGrid`. -/
theorem p2RemainderGrid_def {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (m : Fin M) (j : Fin J) :
    p2RemainderGrid μ w I m j = p2Remainder μ w (fun m' ↦ I m' j) m := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».p2RemainderGrid`. -/
@[simp, grind =]
theorem p2RemainderGrid_apply {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (m : Fin M) (j : Fin J) :
    p2RemainderGrid μ w I m j = I m j - p2ApproxGrid μ w I m j := rfl

/-- The `J × M` matrix of cellwise $P_2$ angular approximations of `I`. -/
def p2ApproxMatrix {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    Matrix (Fin J) (Fin M) ℝ :=
  intensityMatrix (p2ApproxGrid μ w I)

/-- Definitional expansion of `Papers.«arxiv-2103.02726».p2ApproxMatrix`. -/
theorem p2ApproxMatrix_def {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    p2ApproxMatrix μ w I = intensityMatrix (p2ApproxGrid μ w I) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».p2ApproxMatrix`. -/
@[simp, grind =]
theorem p2ApproxMatrix_apply {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (j : Fin J) (m : Fin M) :
    p2ApproxMatrix μ w I j m = p2ApproxGrid μ w I m j := rfl

/-- The `J × M` remainder matrix $\Delta A_I = [\Delta \mathbf{I}_1 \dots \Delta \mathbf{I}_M]$
whose entries are the cellwise $P_2$ remainders `p2RemainderGrid μ w I m j`. -/
def p2RemainderMatrix {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    Matrix (Fin J) (Fin M) ℝ :=
  intensityMatrix (p2RemainderGrid μ w I)

/-- Definitional expansion of `Papers.«arxiv-2103.02726».p2RemainderMatrix`. -/
theorem p2RemainderMatrix_def {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    p2RemainderMatrix μ w I = intensityMatrix (p2RemainderGrid μ w I) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».p2RemainderMatrix`. -/
@[simp, grind =]
theorem p2RemainderMatrix_apply {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (j : Fin J) (m : Fin M) :
    p2RemainderMatrix μ w I j m = p2RemainderGrid μ w I m j := rfl

/-- Exact matrix splitting of the discrete intensity matrix into its $P_2$ approximation and $P_2$
remainder: `intensityMatrix I = p2ApproxMatrix μ w I + p2RemainderMatrix μ w I`. -/
theorem intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix {J M : ℕ}
    (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    intensityMatrix I = p2ApproxMatrix μ w I + p2RemainderMatrix μ w I := by
  ext j m
  simp only [Matrix.add_apply, intensityMatrix_apply, p2ApproxMatrix_apply,
    p2RemainderMatrix_apply, p2RemainderGrid_apply]
  ring

/-- Rearranged splitting: `p2RemainderMatrix μ w I = intensityMatrix I - p2ApproxMatrix μ w I`. -/
theorem p2RemainderMatrix_eq_sub {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    p2RemainderMatrix μ w I = intensityMatrix I - p2ApproxMatrix μ w I := by
  ext j m
  simp only [Matrix.sub_apply, intensityMatrix_apply, p2ApproxMatrix_apply,
    p2RemainderMatrix_apply, p2RemainderGrid_apply]

end P2Decomposition

/-! ### 2. POD-RT Reconstruction, Exact Residual Identity, and Affine Optimality -/

section PODRemainderApprox

/-- Rank-`r` POD-RT (POD of the remainder term) approximation matrix built from an ordered thin
SVD `D'` of `p2RemainderMatrix μ w I`:
`p2ApproxMatrix μ w I + podRankTrunc D' r`. -/
def podRemainderApproxMatrix {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (D' : Matrix.CompactSVD J M (min J M)) (r : ℕ) : Matrix (Fin J) (Fin M) ℝ :=
  p2ApproxMatrix μ w I + podRankTrunc D' r

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podRemainderApproxMatrix`. -/
theorem podRemainderApproxMatrix_def {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (D' : Matrix.CompactSVD J M (min J M)) (r : ℕ) :
    podRemainderApproxMatrix μ w I D' r = p2ApproxMatrix μ w I + podRankTrunc D' r := rfl

/-- Explicit entrywise formula for `Papers.«arxiv-2103.02726».podRemainderApproxMatrix` combining
the
$P_2$ angular expansion with the rank-`r` remainder POD truncation. -/
theorem podRemainderApproxMatrix_apply {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (D' : Matrix.CompactSVD J M (min J M)) (r : ℕ) (j : Fin J) (m : Fin M) :
    podRemainderApproxMatrix μ w I D' r j m =
      (1 / 2) * (discreteScalarFlux w (fun m' ↦ I m' j) +
        3 * μ m * discreteCurrent μ w (fun m' ↦ I m' j) +
        (5 / 4) * (3 * (μ m) ^ 2 - 1) *
          (3 * discreteEddingtonFactor μ w (fun m' ↦ I m' j) - 1) *
          discreteScalarFlux w (fun m' ↦ I m' j)) +
        podRankTrunc D' r j m := by
  rw [podRemainderApproxMatrix_def, Matrix.add_apply, p2ApproxMatrix_apply, p2ApproxGrid_apply,
    p2ExpansionTerm_def]

/-- At rank `r = 0`, `podRemainderApproxMatrix` reduces to the pure $P_2$ approximation matrix
`p2ApproxMatrix μ w I`. -/
@[simp, grind =]
theorem podRemainderApproxMatrix_zero {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (D' : Matrix.CompactSVD J M (min J M)) :
    podRemainderApproxMatrix μ w I D' 0 = p2ApproxMatrix μ w I := by
  rw [podRemainderApproxMatrix_def, podRankTrunc_zero, add_zero]

/-- **Exact residual identity for POD-RT**: the approximation error of `podRemainderApproxMatrix`
against `intensityMatrix I` equals the rank-`r` POD truncation error of the remainder matrix
`p2RemainderMatrix μ w I` identically. -/
theorem intensityMatrix_sub_podRemainderApproxMatrix {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) (D' : Matrix.CompactSVD J M (min J M)) (r : ℕ) :
    intensityMatrix I - podRemainderApproxMatrix μ w I D' r =
      p2RemainderMatrix μ w I - podRankTrunc D' r := by
  rw [podRemainderApproxMatrix_def, intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix μ w I]
  abel

/-- Canonical rank-`r` POD-RT approximation built from `podIntensityApprox` of the remainder
matrix: `p2ApproxMatrix μ w I + podIntensityApprox (p2RemainderMatrix μ w I) r`. -/
def podRemainderCanonicalApprox {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (r : ℕ) : Matrix (Fin J) (Fin M) ℝ :=
  p2ApproxMatrix μ w I + podIntensityApprox (p2RemainderMatrix μ w I) r

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podRemainderCanonicalApprox`. -/
theorem podRemainderCanonicalApprox_def {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ)
    (r : ℕ) :
    podRemainderCanonicalApprox μ w I r =
      p2ApproxMatrix μ w I + podIntensityApprox (p2RemainderMatrix μ w I) r := rfl

/-- `podRemainderCanonicalApprox` agrees with `podRemainderApproxMatrix` evaluated at the
canonical thin SVD of `p2RemainderMatrix μ w I`. -/
theorem podRemainderCanonicalApprox_eq_podRemainderApproxMatrix {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) (r : ℕ) :
    podRemainderCanonicalApprox μ w I r =
      podRemainderApproxMatrix μ w I
        (Matrix.canonicalThinSVD (p2RemainderMatrix μ w I)) r := by
  rw [podRemainderCanonicalApprox_def, podRemainderApproxMatrix_def, podIntensityApprox_def]

/-- At rank `r = 0`, `podRemainderCanonicalApprox` reduces to `p2ApproxMatrix μ w I`. -/
@[simp, grind =]
theorem podRemainderCanonicalApprox_zero {J M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → Fin J → ℝ) :
    podRemainderCanonicalApprox μ w I 0 = p2ApproxMatrix μ w I := by
  rw [podRemainderCanonicalApprox_def, podIntensityApprox_zero, add_zero]

/-- Exact residual identity for the canonical POD-RT approximation. -/
theorem intensityMatrix_sub_podRemainderCanonicalApprox {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) (r : ℕ) :
    intensityMatrix I - podRemainderCanonicalApprox μ w I r =
      p2RemainderMatrix μ w I - podIntensityApprox (p2RemainderMatrix μ w I) r := by
  rw [podRemainderCanonicalApprox_def,
    intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix μ w I]
  abel

/-- Full-rank exact recovery of POD-RT: when `min J M ≤ r`, `podRemainderApproxMatrix` recovers
`intensityMatrix I` identically. -/
theorem podRemainderApproxMatrix_eq_self_of_ge {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r : ℕ} (hr : min J M ≤ r) :
    podRemainderApproxMatrix μ w I D' r = intensityMatrix I := by
  rw [podRemainderApproxMatrix_def, podRankTrunc_eq_self_of_ge hD' hr,
    intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix μ w I]

/-- Exact recovery of POD-RT whenever the truncation rank `r` is at least the matrix rank of
`p2RemainderMatrix μ w I`. -/
theorem podRemainderApproxMatrix_eq_self_of_rank_le {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r : ℕ}
    (hr : (p2RemainderMatrix μ w I).rank ≤ r) :
    podRemainderApproxMatrix μ w I D' r = intensityMatrix I := by
  rw [podRemainderApproxMatrix_def, podRankTrunc_eq_self_of_rank_le hD' hr,
    intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix μ w I]

/-- Exact recovery of `podRemainderCanonicalApprox` whenever
`(p2RemainderMatrix μ w I).rank ≤ r`. -/
theorem podRemainderCanonicalApprox_eq_self_of_rank_le {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) {r : ℕ} (hr : (p2RemainderMatrix μ w I).rank ≤ r) :
    podRemainderCanonicalApprox μ w I r = intensityMatrix I := by
  rw [podRemainderCanonicalApprox_eq_podRemainderApproxMatrix]
  exact podRemainderApproxMatrix_eq_self_of_rank_le
    (Matrix.isOrderedThinSVD_canonicalThinSVD (p2RemainderMatrix μ w I)) hr

open scoped Matrix.Norms.L2Operator in
/-- Exact spectral 2-norm error of POD-RT: for every `r : ℕ`,
`‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖` equals the `r`-th singular value of
`p2RemainderMatrix μ w I`. -/
theorem l2_opNorm_sub_podRemainderApproxMatrix {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) (r : ℕ) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖ =
      ((p2RemainderMatrix μ w I).toEuclideanLin).singularValues r := by
  rw [intensityMatrix_sub_podRemainderApproxMatrix, l2_opNorm_sub_podRankTrunc hD' r]

open scoped Matrix.Norms.L2Operator in
/-- When `r < min J M`, the spectral 2-norm error of POD-RT equals `D'.s ⟨r, hr⟩`. -/
theorem l2_opNorm_sub_podRemainderApproxMatrix_of_lt {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r : ℕ} (hr : r < min J M) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖ = D'.s ⟨r, hr⟩ := by
  rw [intensityMatrix_sub_podRemainderApproxMatrix, l2_opNorm_sub_podRankTrunc_of_lt hD' hr]

open scoped Matrix.Norms.L2Operator in
/-- **Affine Eckart–Young Theorem (spectral 2-norm optimality of POD-RT)**: among all matrices of
the form `p2ApproxMatrix μ w I + B` with `B.rank ≤ r`, `podRemainderApproxMatrix μ w I D' r`
minimizes the spectral 2-norm distance to `intensityMatrix I`. -/
theorem l2_opNorm_sub_podRemainderApproxMatrix_le {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r : ℕ}
    {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖ ≤
      ‖intensityMatrix I - (p2ApproxMatrix μ w I + B)‖ := by
  have hrhs : intensityMatrix I - (p2ApproxMatrix μ w I + B) = p2RemainderMatrix μ w I - B := by
    rw [intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix μ w I]
    abel
  rw [intensityMatrix_sub_podRemainderApproxMatrix, hrhs]
  exact l2_opNorm_sub_podRankTrunc_le hD' hB

open scoped Matrix.Norms.L2Operator in
/-- Monotonicity of the spectral 2-norm POD-RT error in the truncation rank `r`. -/
theorem l2_opNorm_sub_podRemainderApproxMatrix_antitone {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r₂‖ ≤
      ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r₁‖ := by
  rw [intensityMatrix_sub_podRemainderApproxMatrix, intensityMatrix_sub_podRemainderApproxMatrix]
  exact l2_opNorm_sub_podRankTrunc_antitone hD' h

open scoped Matrix.Norms.L2Operator in
/-- Affine Eckart–Young spectral 2-norm optimality for the canonical POD-RT approximation
`podRemainderCanonicalApprox`. -/
theorem l2_opNorm_sub_podRemainderCanonicalApprox_le {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) {r : ℕ} {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖intensityMatrix I - podRemainderCanonicalApprox μ w I r‖ ≤
      ‖intensityMatrix I - (p2ApproxMatrix μ w I + B)‖ := by
  rw [podRemainderCanonicalApprox_eq_podRemainderApproxMatrix]
  exact l2_opNorm_sub_podRemainderApproxMatrix_le
    (Matrix.isOrderedThinSVD_canonicalThinSVD (p2RemainderMatrix μ w I)) hB

/-- Exact squared entrywise (Frobenius) error of POD-RT as the tail sum of squared remainder
singular values. -/
theorem frobenius_norm_sub_podRemainderApproxMatrix_sq {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) (r : ℕ) :
    ∑ j : Fin J, ∑ m : Fin M,
        (intensityMatrix I j m - podRemainderApproxMatrix μ w I D' r j m) ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ)), D'.s ℓ ^ 2 := by
  have hsub : ∀ j m,
      intensityMatrix I j m - podRemainderApproxMatrix μ w I D' r j m =
        p2RemainderMatrix μ w I j m - podRankTrunc D' r j m := fun j m ↦ by
    have h := congrFun (congrFun (intensityMatrix_sub_podRemainderApproxMatrix μ w I D' r) j) m
    simpa only [Matrix.sub_apply] using h
  simp_rw [hsub]
  exact frobenius_norm_sub_podRankTrunc_sq hD' r

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm squared error identity for POD-RT. -/
theorem frobenius_norm_sub_podRemainderApproxMatrix_norm_sq {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) (r : ℕ) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ)), D'.s ℓ ^ 2 := by
  rw [intensityMatrix_sub_podRemainderApproxMatrix,
    frobenius_norm_sub_podRankTrunc_norm_sq hD' r]

open scoped Matrix.Norms.Frobenius in
/-- **Affine Eckart–Young–Mirsky Theorem (Frobenius optimality of POD-RT)**: among all matrices
of the form `p2ApproxMatrix μ w I + B` with `B.rank ≤ r`, `podRemainderApproxMatrix μ w I D' r`
minimizes the Frobenius distance to `intensityMatrix I`. -/
theorem frobenius_norm_sub_podRemainderApproxMatrix_le {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r : ℕ}
    {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖ ≤
      ‖intensityMatrix I - (p2ApproxMatrix μ w I + B)‖ := by
  have hrhs : intensityMatrix I - (p2ApproxMatrix μ w I + B) = p2RemainderMatrix μ w I - B := by
    rw [intensityMatrix_eq_p2ApproxMatrix_add_p2RemainderMatrix μ w I]
    abel
  rw [intensityMatrix_sub_podRemainderApproxMatrix, hrhs]
  exact frobenius_norm_sub_podRankTrunc_le hD' hB

open scoped Matrix.Norms.Frobenius in
/-- Monotonicity of the Frobenius POD-RT error in the truncation rank `r`. -/
theorem frobenius_norm_sub_podRemainderApproxMatrix_antitone {J M : ℕ} {μ w : Fin M → ℝ}
    {I : Fin M → Fin J → ℝ} {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r₂‖ ≤
      ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r₁‖ := by
  rw [intensityMatrix_sub_podRemainderApproxMatrix, intensityMatrix_sub_podRemainderApproxMatrix]
  exact frobenius_norm_sub_podRankTrunc_antitone hD' h

open scoped Matrix.Norms.Frobenius in
/-- Affine Eckart–Young–Mirsky Frobenius optimality for `podRemainderCanonicalApprox`. -/
theorem frobenius_norm_sub_podRemainderCanonicalApprox_le {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) {r : ℕ} {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖intensityMatrix I - podRemainderCanonicalApprox μ w I r‖ ≤
      ‖intensityMatrix I - (p2ApproxMatrix μ w I + B)‖ := by
  rw [podRemainderCanonicalApprox_eq_podRemainderApproxMatrix]
  exact frobenius_norm_sub_podRemainderApproxMatrix_le
    (Matrix.isOrderedThinSVD_canonicalThinSVD (p2RemainderMatrix μ w I)) hB

open scoped Matrix.Norms.L2Operator in
/-- Entrywise `ℓ^∞` error bound for POD-RT by its spectral 2-norm error. -/
theorem abs_sub_podRemainderApproxMatrix_le_l2_opNorm {J M : ℕ} (μ w : Fin M → ℝ)
    (I : Fin M → Fin J → ℝ) (D' : Matrix.CompactSVD J M (min J M)) (r : ℕ)
    (j : Fin J) (m : Fin M) :
    |intensityMatrix I j m - podRemainderApproxMatrix μ w I D' r j m| ≤
      ‖intensityMatrix I - podRemainderApproxMatrix μ w I D' r‖ := by
  have hsub :
      intensityMatrix I j m - podRemainderApproxMatrix μ w I D' r j m =
        p2RemainderMatrix μ w I j m - podRankTrunc D' r j m := by
    have h := congrFun (congrFun (intensityMatrix_sub_podRemainderApproxMatrix μ w I D' r) j) m
    simpa only [Matrix.sub_apply] using h
  rw [hsub, intensityMatrix_sub_podRemainderApproxMatrix]
  exact abs_sub_podRankTrunc_le_l2_opNorm D' (p2RemainderMatrix μ w I) r j m

end PODRemainderApprox

/-! ### 3. Three-Moment Rank Reduction Theorem (`rank ≤ M - 3` and Double-$S_4$ Exactness) -/

section ThreeMomentRankReduction

/-- Every spatial row `j` of `p2RemainderMatrix μ w I` has zero discrete zeroth moment (scalar
flux) under degree-4 exact angular quadrature. -/
theorem sum_p2RemainderMatrix_mul_weights_eq_zero {J M : ℕ} {μ w : Fin M → ℝ}
    (hquad : IsExactAngularQuadrature μ w 4) (I : Fin M → Fin J → ℝ) (j : Fin J) :
    ∑ m : Fin M, p2RemainderMatrix μ w I j m * w m = 0 := by
  simpa only [p2RemainderMatrix_apply, p2RemainderGrid_def, ← discreteScalarFlux_def] using
    discreteScalarFlux_p2Remainder hquad (fun m ↦ I m j)

/-- Every spatial row `j` of `p2RemainderMatrix μ w I` has zero discrete first moment (current)
under degree-4 exact angular quadrature. -/
theorem sum_nodes_mul_p2RemainderMatrix_mul_weights_eq_zero {J M : ℕ} {μ w : Fin M → ℝ}
    (hquad : IsExactAngularQuadrature μ w 4) (I : Fin M → Fin J → ℝ) (j : Fin J) :
    ∑ m : Fin M, μ m * p2RemainderMatrix μ w I j m * w m = 0 := by
  simpa only [p2RemainderMatrix_apply, p2RemainderGrid_def, ← discreteCurrent_def] using
    discreteCurrent_p2Remainder hquad (fun m ↦ I m j)

/-- Every spatial row `j` of `p2RemainderMatrix μ w I` has zero discrete second moment under
degree-4 exact angular quadrature whenever cell `j` has nonzero scalar flux or identically zero
angular intensity. -/
theorem sum_sq_nodes_mul_p2RemainderMatrix_mul_weights_eq_zero {J M : ℕ} {μ w : Fin M → ℝ}
    (hquad : IsExactAngularQuadrature μ w 4) (I : Fin M → Fin J → ℝ) {j : Fin J}
    (hφ : discreteScalarFlux w (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0) :
    ∑ m : Fin M, (μ m) ^ 2 * p2RemainderMatrix μ w I j m * w m = 0 := by
  rcases hφ with hne | hzero
  · simpa only [p2RemainderMatrix_apply, p2RemainderGrid_def, ← discreteSecondMoment_def] using
      discreteSecondMoment_p2Remainder hquad hne
  · have hI0 : (fun m ↦ I m j) = 0 := funext hzero
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hrem : p2RemainderMatrix μ w I j m = 0 := by
      rw [p2RemainderMatrix_apply, p2RemainderGrid_def, hI0, p2Remainder_zero, Pi.zero_apply]
    rw [hrem, mul_zero, zero_mul]

private lemma weighted_moment_linearMap_surjective {M : ℕ} {μ w : Fin M → ℝ} (hM : 3 ≤ M)
    (hinj : Function.Injective μ) (hw : ∀ m, 0 < w m) :
    Function.Surjective
      (Matrix.of (fun (k : Fin 3) (m : Fin M) ↦ (μ m) ^ (k : ℕ) * w m)).mulVecLin := by
  let i0 : Fin M := ⟨0, by omega⟩
  let i1 : Fin M := ⟨1, by omega⟩
  let i2 : Fin M := ⟨2, by omega⟩
  have h01 : μ i0 ≠ μ i1 := fun h ↦ by
    have hval : (i0 : ℕ) = (i1 : ℕ) := congrArg Fin.val (hinj h)
    dsimp only [i0, i1] at hval
    omega
  have h02 : μ i0 ≠ μ i2 := fun h ↦ by
    have hval : (i0 : ℕ) = (i2 : ℕ) := congrArg Fin.val (hinj h)
    dsimp only [i0, i2] at hval
    omega
  have h12 : μ i1 ≠ μ i2 := fun h ↦ by
    have hval : (i1 : ℕ) = (i2 : ℕ) := congrArg Fin.val (hinj h)
    dsimp only [i1, i2] at hval
    omega
  have hd0 : (μ i0 - μ i1) * (μ i0 - μ i2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  have hd1 : (μ i1 - μ i0) * (μ i1 - μ i2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12)
  have hd2 : (μ i2 - μ i0) * (μ i2 - μ i1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)
  have hw0 : w i0 ≠ 0 := (hw i0).ne'
  have hw1 : w i1 ≠ 0 := (hw i1).ne'
  have hw2 : w i2 ≠ 0 := (hw i2).ne'
  -- Build a right inverse on `Fin 3 → ℝ` supported on `{i0, i1, i2}` via Lagrange basis weights.
  intro y
  let a0 := (y 2 - (μ i1 + μ i2) * y 1 + μ i1 * μ i2 * y 0) /
    ((μ i0 - μ i1) * (μ i0 - μ i2) * w i0)
  let a1 := (y 2 - (μ i0 + μ i2) * y 1 + μ i0 * μ i2 * y 0) /
    ((μ i1 - μ i0) * (μ i1 - μ i2) * w i1)
  let a2 := (y 2 - (μ i0 + μ i1) * y 1 + μ i0 * μ i1 * y 0) /
    ((μ i2 - μ i0) * (μ i2 - μ i1) * w i2)
  let x : Fin M → ℝ := fun m ↦
    if m = i0 then a0 else if m = i1 then a1 else if m = i2 then a2 else 0
  refine ⟨x, ?_⟩
  ext k
  have hsum :
      (Matrix.of (fun (k : Fin 3) (m : Fin M) ↦ (μ m) ^ (k : ℕ) * w m)).mulVecLin x k =
        (μ i0) ^ (k : ℕ) * w i0 * a0 + (μ i1) ^ (k : ℕ) * w i1 * a1 +
          (μ i2) ^ (k : ℕ) * w i2 * a2 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    have hsupp : ∀ m : Fin M,
        (μ m) ^ (k : ℕ) * w m * x m =
          (if m = i0 then (μ i0) ^ (k : ℕ) * w i0 * a0 else 0) +
          (if m = i1 then (μ i1) ^ (k : ℕ) * w i1 * a1 else 0) +
          (if m = i2 then (μ i2) ^ (k : ℕ) * w i2 * a2 else 0) := by
      intro m
      dsimp only [x]
      have h01' : i0 ≠ i1 := fun h ↦ h01 (congrArg μ h)
      have h02' : i0 ≠ i2 := fun h ↦ h02 (congrArg μ h)
      have h12' : i1 ≠ i2 := fun h ↦ h12 (congrArg μ h)
      by_cases hm0 : m = i0
      · subst hm0
        simp [h01', h02']
      · by_cases hm1 : m = i1
        · subst hm1
          simp [hm0, h12']
        · by_cases hm2 : m = i2
          · subst hm2
            simp [hm0, hm1]
          · simp [hm0, hm1, hm2]
    simp_rw [Matrix.of_apply, hsupp, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hsum]
  fin_cases k
  · dsimp only [Fin.zero_eta, Fin.val_zero, pow_zero, one_mul, a0, a1, a2]
    field_simp [hd0, hd1, hd2, hw0, hw1, hw2]
    ring
  · dsimp only [Fin.mk_one, Fin.val_one, pow_one, a0, a1, a2]
    field_simp [hd0, hd1, hd2, hw0, hw1, hw2]
    ring
  · change (μ i0) ^ 2 * w i0 * a0 + (μ i1) ^ 2 * w i1 * a1 + (μ i2) ^ 2 * w i2 * a2 = y 2
    dsimp only [a0, a1, a2]
    field_simp [hd0, hd1, hd2, hw0, hw1, hw2]
    ring

/-- **Three-Moment Rank Reduction Theorem**: under a degree-4 exact angular quadrature with at
least `3` pairwise distinct nodes and strictly positive weights, if every spatial cell has either
nonzero scalar flux or identically zero angular intensity, then the $P_2$ remainder matrix has
rank at most `M - 3`. -/
theorem rank_p2RemainderMatrix_le_sub_three {J M : ℕ} {μ w : Fin M → ℝ}
    (hquad : IsExactAngularQuadrature μ w 4) (hM : 3 ≤ M)
    (hinj : Function.Injective μ) (hw : ∀ m, 0 < w m)
    {I : Fin M → Fin J → ℝ}
    (hφ : ∀ j, discreteScalarFlux w (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0) :
    (p2RemainderMatrix μ w I).rank ≤ M - 3 := by
  let L : Matrix (Fin 3) (Fin M) ℝ :=
    Matrix.of fun k m ↦ (μ m) ^ (k : ℕ) * w m
  have hsurj : Function.Surjective L.mulVecLin :=
    weighted_moment_linearMap_surjective hM hinj hw
  have hrange_top : LinearMap.range L.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hfinrank_range : Module.finrank ℝ (LinearMap.range L.mulVecLin) = 3 := by
    rw [hrange_top, finrank_top, Module.finrank_fin_fun]
  have hrn :
      Module.finrank ℝ (LinearMap.range L.mulVecLin) +
        Module.finrank ℝ (LinearMap.ker L.mulVecLin) = M := by
    have h := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    rwa [Module.finrank_fin_fun] at h
  have hker_dim : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = M - 3 := by
    omega
  have hle_ker :
      LinearMap.range (Matrix.transpose (p2RemainderMatrix μ w I)).mulVecLin ≤
        LinearMap.ker L.mulVecLin := by
    rintro v ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    ext k
    rw [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    have hswap :
        ∑ m : Fin M, L k m * ((Matrix.transpose (p2RemainderMatrix μ w I)).mulVecLin u m) =
          ∑ j : Fin J, u j * ∑ m : Fin M, (μ m) ^ (k : ℕ) * p2RemainderMatrix μ w I j m * w m := by
      simp only [L, Matrix.of_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmom : ∑ m : Fin M, (μ m) ^ (k : ℕ) * p2RemainderMatrix μ w I j m * w m = 0 := by
      fin_cases k
      · simpa only [Fin.val_zero, pow_zero, one_mul] using
          sum_p2RemainderMatrix_mul_weights_eq_zero hquad I j
      · simpa only [Fin.val_one, pow_one] using
          sum_nodes_mul_p2RemainderMatrix_mul_weights_eq_zero hquad I j
      · exact sum_sq_nodes_mul_p2RemainderMatrix_mul_weights_eq_zero hquad I (hφ j)
    rw [hmom, mul_zero]
  rw [← Matrix.rank_transpose, Matrix.rank]
  exact (Submodule.finrank_mono hle_ker).trans_eq hker_dim

/-- Vanishing of all trailing singular values of `p2RemainderMatrix μ w I` at index `ℓ ≥ M - 3`
under the three-moment rank-reduction hypotheses. -/
theorem singularValues_p2RemainderMatrix_eq_zero_of_ge {J M : ℕ} {μ w : Fin M → ℝ}
    (hquad : IsExactAngularQuadrature μ w 4) (hM : 3 ≤ M)
    (hinj : Function.Injective μ) (hw : ∀ m, 0 < w m)
    {I : Fin M → Fin J → ℝ}
    (hφ : ∀ j, discreteScalarFlux w (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0)
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I))
    {ℓ : Fin (min J M)} (hℓ : M - 3 ≤ (ℓ : ℕ)) :
    D'.s ℓ = 0 := by
  have hrank : (p2RemainderMatrix μ w I).rank ≤ M - 3 :=
    rank_p2RemainderMatrix_le_sub_three hquad hM hinj hw hφ
  have hnot : ¬ (ℓ : ℕ) < (p2RemainderMatrix μ w I).rank := not_lt.mpr (hrank.trans hℓ)
  have hnpos : ¬ 0 < D'.s ℓ := mt (hD'.singularValues_pos_iff_lt_rank ℓ).mp hnot
  exact le_antisymm (not_lt.mp hnpos) (hD'.1.2.2.1 ℓ)

/-- **Exact POD-RT recovery at rank `r ≥ M - 3`**: under degree-4 exact quadrature with at least
`3` distinct nodes and strictly positive weights, `podRemainderApproxMatrix` reproduces
`intensityMatrix I` identically whenever `M - 3 ≤ r`. -/
theorem podRemainderApproxMatrix_eq_self_of_sub_three_le {J M : ℕ} {μ w : Fin M → ℝ}
    (hquad : IsExactAngularQuadrature μ w 4) (hM : 3 ≤ M)
    (hinj : Function.Injective μ) (hw : ∀ m, 0 < w m)
    {I : Fin M → Fin J → ℝ}
    (hφ : ∀ j, discreteScalarFlux w (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0)
    {D' : Matrix.CompactSVD J M (min J M)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix μ w I))
    {r : ℕ} (hr : M - 3 ≤ r) :
    podRemainderApproxMatrix μ w I D' r = intensityMatrix I :=
  podRemainderApproxMatrix_eq_self_of_rank_le hD'
    ((rank_p2RemainderMatrix_le_sub_three hquad hM hinj hw hφ).trans hr)

/-- **Double-$S_4$ remainder rank bound**: on the 8-point double-$S_4$ Gauss–Legendre quadrature
set, the $P_2$ remainder matrix of any spatial-angular intensity field `I : Fin 8 → Fin J → ℝ`
(with nonzero scalar flux or zero intensity in each cell) has rank at most `5`. -/
theorem rank_p2RemainderMatrix_doubleS4_le_five {J : ℕ} {I : Fin 8 → Fin J → ℝ}
    (hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0) :
    (p2RemainderMatrix doubleS4Nodes doubleS4Weights I).rank ≤ 5 :=
  rank_p2RemainderMatrix_le_sub_three doubleS4_isExactAngularQuadrature_four (by omega)
    doubleS4Nodes_injective doubleS4Weights_pos hφ

/-- On the 8-point double-$S_4$ Gauss–Legendre quadrature set, every singular value of
`p2RemainderMatrix` with 0-based index `ℓ ≥ 5` (i.e. the 6th, 7th, and 8th singular values)
vanishes identically. -/
theorem singularValues_p2RemainderMatrix_doubleS4_eq_zero_of_five_le {J : ℕ}
    {I : Fin 8 → Fin J → ℝ}
    (hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0)
    {D' : Matrix.CompactSVD J 8 (min J 8)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix doubleS4Nodes doubleS4Weights I))
    {ℓ : Fin (min J 8)} (hℓ : 5 ≤ (ℓ : ℕ)) :
    D'.s ℓ = 0 :=
  singularValues_p2RemainderMatrix_eq_zero_of_ge doubleS4_isExactAngularQuadrature_four
    (by omega) doubleS4Nodes_injective doubleS4Weights_pos hφ hD' hℓ

/-- **Exact double-$S_4$ POD-RT recovery for all `r ≥ 5`**: on the 8-point double-$S_4$
quadrature set, POD-RT reproduces `intensityMatrix I` identically for `r = 5, 6, 7, 8` (and every
`r ≥ 5`). -/
theorem podRemainderApproxMatrix_doubleS4_eq_self_of_five_le {J : ℕ} {I : Fin 8 → Fin J → ℝ}
    (hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ I m j) ≠ 0 ∨ ∀ m, I m j = 0)
    {D' : Matrix.CompactSVD J 8 (min J 8)}
    (hD' : D'.IsOrderedThinSVD (p2RemainderMatrix doubleS4Nodes doubleS4Weights I))
    {r : ℕ} (hr : 5 ≤ r) :
    podRemainderApproxMatrix doubleS4Nodes doubleS4Weights I D' r = intensityMatrix I :=
  podRemainderApproxMatrix_eq_self_of_sub_three_le doubleS4_isExactAngularQuadrature_four
    (by omega) doubleS4Nodes_injective doubleS4Weights_pos hφ hD' hr

end ThreeMomentRankReduction

/-! ### 4. Per-Group Storage Size for POD-RT (Sec. 3.2, line 514; Sec. 4, Table 1) -/

section Storage

/-- Per-group storage element count `r * (J + M + 1) + 2 * J` required by rank-`r` POD of the
remainder term on a mesh of `J` spatial cells and `M` angular directions (`r * (J + M + 1)` for
the remainder POD factors plus `2 * J` for the two angular-moment vectors
$\tilde{\boldsymbol{\phi}}$ and $\tilde{\boldsymbol{F}}$; the Eddington factor is already carried
by the LOQD data). -/
def podRemainderGroupStorage (J M r : ℕ) : ℕ :=
  r * (J + M + 1) + 2 * J

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podRemainderGroupStorage`. -/
theorem podRemainderGroupStorage_def (J M r : ℕ) :
    podRemainderGroupStorage J M r = r * (J + M + 1) + 2 * J := rfl

/-- Relation between POD-RT and POD-I per-group storage:
`podRemainderGroupStorage J M r = podIntensityGroupStorage J M r + 2 * J`. -/
theorem podRemainderGroupStorage_eq_podIntensity_add (J M r : ℕ) :
    podRemainderGroupStorage J M r = podIntensityGroupStorage J M r + 2 * J := by
  rw [podRemainderGroupStorage_def, podIntensityGroupStorage_def]

/-- At rank `r = 0` (pure $P_2$ representation), per-group POD-RT storage is `2 * J`. -/
@[simp, grind =]
theorem podRemainderGroupStorage_zero (J M : ℕ) :
    podRemainderGroupStorage J M 0 = 2 * J := by
  simp [podRemainderGroupStorage_def]

/-- For fixed grid dimensions `J, M`, `podRemainderGroupStorage J M` is strictly monotone in the
POD rank `r`. -/
theorem podRemainderGroupStorage_strictMono (J M : ℕ) :
    StrictMono (podRemainderGroupStorage J M) := fun _ _ h ↦ by
  rw [podRemainderGroupStorage_eq_podIntensity_add, podRemainderGroupStorage_eq_podIntensity_add]
  exact Nat.add_lt_add_right (podIntensityGroupStorage_strictMono J M h) (2 * J)

/-- Characterization of when rank-`r` POD-RT uses strictly fewer storage elements per group than
storing the full `J × M` intensity matrix. -/
theorem podRemainderGroupStorage_lt_full_iff (J M r : ℕ) :
    podRemainderGroupStorage J M r < J * M ↔ r * (J + M + 1) + 2 * J < J * M :=
  Iff.rfl

/-- On the Fleck–Cummings grid (`J = 100` spatial cells, `M = 8` angles), POD-RT achieves
strict per-group storage savings precisely for ranks `r ≤ 5` (whereas `r = 6, 7` exceed the
full `800`-element intensity array). -/
theorem podRemainderGroupStorage_lt_full_fleckCummings_iff (r : ℕ) :
    podRemainderGroupStorage 100 8 r < 100 * 8 ↔ r ≤ 5 := by
  rw [podRemainderGroupStorage_lt_full_iff]
  omega

end Storage

/-! ### 5. Concrete Non-Vacuity Witness on Double-$S_4$ -/

section ConcreteWitness

/-- Concrete positive non-quadratic discrete intensity field `Fin 8 → Fin 2 → ℝ` on the 8-point
double-$S_4$ angular grid: `I m j = 2 + ((j : ℕ) + 1) * (doubleS4Nodes m) ^ 4`. -/
def witnessDoubleS4Intensity (m : Fin 8) (j : Fin 2) : ℝ :=
  2 + ((j : ℕ) + 1 : ℝ) * (doubleS4Nodes m) ^ 4

/-- Definitional expansion of `Papers.«arxiv-2103.02726».witnessDoubleS4Intensity`. -/
theorem witnessDoubleS4Intensity_def (m : Fin 8) (j : Fin 2) :
    witnessDoubleS4Intensity m j = 2 + ((j : ℕ) + 1 : ℝ) * (doubleS4Nodes m) ^ 4 := rfl

/-- Every entry of `witnessDoubleS4Intensity` is strictly positive. -/
theorem witnessDoubleS4Intensity_pos (m : Fin 8) (j : Fin 2) :
    0 < witnessDoubleS4Intensity m j := by
  rw [witnessDoubleS4Intensity_def]
  have hj : (0 : ℝ) < (j : ℕ) + 1 := by positivity
  have hpow : 0 ≤ (doubleS4Nodes m) ^ 4 := by positivity
  linarith [mul_nonneg hj.le hpow]

/-- In each spatial cell `j : Fin 2`, the discrete scalar flux of `witnessDoubleS4Intensity`
under `doubleS4Weights` is strictly positive (`> 4`). -/
theorem discreteScalarFlux_witnessDoubleS4Intensity_pos (j : Fin 2) :
    0 < discreteScalarFlux doubleS4Weights (fun m ↦ witnessDoubleS4Intensity m j) := by
  rw [discreteScalarFlux_def]
  refine Finset.sum_pos (fun m _ ↦ mul_pos (witnessDoubleS4Intensity_pos m j)
    (doubleS4Weights_pos m)) Finset.univ_nonempty

/-- The $P_2$ remainder matrix of `witnessDoubleS4Intensity` is nonzero (so rank-`0` pure $P_2$
approximation has strictly positive error, demonstrating non-degeneracy of the remainder term). -/
theorem p2RemainderMatrix_witnessDoubleS4Intensity_ne_zero :
    p2RemainderMatrix doubleS4Nodes doubleS4Weights witnessDoubleS4Intensity ≠ 0 := by
  intro hzero
  have hrem0 : ∀ m : Fin 8,
      p2Remainder doubleS4Nodes doubleS4Weights (fun m' ↦ witnessDoubleS4Intensity m' 0) m = 0 := by
    intro m
    have hm := congrFun (congrFun hzero 0) m
    simpa only [p2RemainderMatrix_apply, p2RemainderGrid_def, Matrix.zero_apply] using hm
  have hI0 : ∀ m : Fin 8, witnessDoubleS4Intensity m 0 = 2 + (doubleS4Nodes m) ^ 4 := fun m ↦ by
    rw [witnessDoubleS4Intensity_def]
    simp
  -- In cell `0`, `p2Expansion` is an even quadratic `c₀ + c₂ * μ^2` because `I(·, 0)` is even.
  have hF : discreteCurrent doubleS4Nodes doubleS4Weights
      (fun m ↦ witnessDoubleS4Intensity m 0) = 0 := by
    rw [discreteCurrent_def]
    have hrev :
        ∑ m : Fin 8, doubleS4Nodes m * witnessDoubleS4Intensity m 0 * doubleS4Weights m =
          ∑ m : Fin 8,
            doubleS4Nodes (Fin.rev m) * witnessDoubleS4Intensity (Fin.rev m) 0 *
              doubleS4Weights (Fin.rev m) :=
      (Equiv.sum_comp Fin.revPerm _).symm
    have hneg :
        ∑ m : Fin 8,
            doubleS4Nodes (Fin.rev m) * witnessDoubleS4Intensity (Fin.rev m) 0 *
              doubleS4Weights (Fin.rev m) =
          -(∑ m : Fin 8, doubleS4Nodes m * witnessDoubleS4Intensity m 0 * doubleS4Weights m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hI0 (Fin.rev m), hI0 m, doubleS4Nodes_rev, doubleS4Weights_rev]
      ring
    linarith
  set φ := discreteScalarFlux doubleS4Weights (fun m ↦ witnessDoubleS4Intensity m 0)
  set f := discreteEddingtonFactor doubleS4Nodes doubleS4Weights
    (fun m ↦ witnessDoubleS4Intensity m 0)
  let c₀ : ℝ := (1 / 2) * (φ - (5 / 4) * (3 * f - 1) * φ)
  let c₂ : ℝ := (15 / 8) * (3 * f - 1) * φ
  have hquad_u : ∀ m : Fin 8,
      ((doubleS4Nodes m) ^ 2) ^ 2 - c₂ * (doubleS4Nodes m) ^ 2 + (2 - c₀) = 0 := fun m ↦ by
    have hm := hrem0 m
    rw [p2Remainder_apply, hI0 m, p2Expansion_apply, p2ExpansionTerm_def, hF] at hm
    dsimp only [c₀, c₂, φ, f]
    linarith [hm, show (doubleS4Nodes m) ^ 4 = ((doubleS4Nodes m) ^ 2) ^ 2 by ring]
  have h45_lt : doubleS4Nodes 4 < doubleS4Nodes 5 := doubleS4Nodes_strictMono (by decide)
  have h56_lt : doubleS4Nodes 5 < doubleS4Nodes 6 := doubleS4Nodes_strictMono (by decide)
  have h4_pos : 0 < doubleS4Nodes 4 := (doubleS4Nodes_pos_iff 4).mpr (by decide)
  have h5_pos : 0 < doubleS4Nodes 5 := (doubleS4Nodes_pos_iff 5).mpr (by decide)
  have hu45 : (doubleS4Nodes 4) ^ 2 ≠ (doubleS4Nodes 5) ^ 2 := by nlinarith
  have hu56 : (doubleS4Nodes 5) ^ 2 ≠ (doubleS4Nodes 6) ^ 2 := by nlinarith
  have hsum45 : (doubleS4Nodes 4) ^ 2 + (doubleS4Nodes 5) ^ 2 = c₂ := by
    have hsub : ((doubleS4Nodes 4) ^ 2 - (doubleS4Nodes 5) ^ 2) *
        ((doubleS4Nodes 4) ^ 2 + (doubleS4Nodes 5) ^ 2 - c₂) = 0 := by
      linear_combination hquad_u 4 - hquad_u 5
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) hu45
    · linarith
  have hsum56 : (doubleS4Nodes 5) ^ 2 + (doubleS4Nodes 6) ^ 2 = c₂ := by
    have hsub : ((doubleS4Nodes 5) ^ 2 - (doubleS4Nodes 6) ^ 2) *
        ((doubleS4Nodes 5) ^ 2 + (doubleS4Nodes 6) ^ 2 - c₂) = 0 := by
      linear_combination hquad_u 5 - hquad_u 6
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) hu56
    · linarith
  have hu46 : (doubleS4Nodes 4) ^ 2 < (doubleS4Nodes 6) ^ 2 := by nlinarith
  linarith

/-- Joint non-vacuity witness on the 8-point double-$S_4$ quadrature set:
`witnessDoubleS4Intensity` has strictly positive entries and scalar flux, a nonzero $P_2$
remainder matrix (so rank-`0` pure $P_2$ approximation is inexact), remainder rank at most `5`,
and exact canonical POD-RT recovery at rank `r = 5`. -/
theorem witnessDoubleS4_podRemainder_summary :
    (∀ j, 0 < discreteScalarFlux doubleS4Weights (fun m ↦ witnessDoubleS4Intensity m j)) ∧
      p2RemainderMatrix doubleS4Nodes doubleS4Weights witnessDoubleS4Intensity ≠ 0 ∧
      (p2RemainderMatrix doubleS4Nodes doubleS4Weights witnessDoubleS4Intensity).rank ≤ 5 ∧
      podRemainderCanonicalApprox doubleS4Nodes doubleS4Weights witnessDoubleS4Intensity 5 =
        intensityMatrix witnessDoubleS4Intensity := by
  have hφ : ∀ j, discreteScalarFlux doubleS4Weights (fun m ↦ witnessDoubleS4Intensity m j) ≠ 0 ∨
      ∀ m, witnessDoubleS4Intensity m j = 0 :=
    fun j ↦ Or.inl (discreteScalarFlux_witnessDoubleS4Intensity_pos j).ne'
  refine ⟨discreteScalarFlux_witnessDoubleS4Intensity_pos,
    p2RemainderMatrix_witnessDoubleS4Intensity_ne_zero,
    rank_p2RemainderMatrix_doubleS4_le_five hφ, ?_⟩
  rw [podRemainderCanonicalApprox_eq_podRemainderApproxMatrix]
  exact podRemainderApproxMatrix_doubleS4_eq_self_of_five_le hφ
    (Matrix.isOrderedThinSVD_canonicalThinSVD _) le_rfl

end ConcreteWitness

end Papers.arxiv_2103_02726
