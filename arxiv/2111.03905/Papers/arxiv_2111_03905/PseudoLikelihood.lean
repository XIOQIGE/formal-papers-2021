module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_03905.Defs

/-!
# Pairwise Isotropic GMRF Local Conditional Density, Pseudo-Likelihood, and Lattice Neighborhoods

This module proves all mathematical results on the local conditional density, Besag
pseudo-likelihood, curved five-parameter exponential-family factorization, independent Gaussian
degeneration at `β = 0`, and concrete two-dimensional lattice neighborhood systems under standard
Lean axioms:

1. **Normalized Gaussian local conditional density**:
   - Identification of `gmrfLocalDensity` with `ProbabilityTheory.gaussianPDFReal` at the
     conditional mean `μ + β ∑ j, (x_j - μ)` and variance `σ²`, and at `(μ, σ²)` when `β = 0`.
   - Center-variable integrability (`integrable_gmrfLocalDensity_center`) and unit normalization
     (`integral_gmrfLocalDensity_center_eq_one`), plus strict positivity and `β = 0` product
     reduction of `gmrfPseudoLikelihood`.
2. **Besag pseudo-likelihood & curved exponential-family factorization**:
   - Exact algebraic expansion of the squared local residual (`gmrfResidual_sq_expand`).
   - Closed-form product formula (`gmrfPseudoLikelihood_eq_prod_formula`) and exact
     five-parameter logarithmic/exponential factorization (`log_gmrfPseudoLikelihood_eq_dotProduct`,
     `gmrfPseudoLikelihood_eq_exp`) with exact fifth natural parameter `c₅ = -β² / (2 σ²)`.
   - Unconditional `β = 0` reduction (`gmrfNaturalParam_beta_zero_dotProduct`,
     `gmrfLogPartition_beta_zero`, `log_gmrfPseudoLikelihood_beta_zero`,
     `gmrfPseudoLikelihood_beta_zero_eq_exp`).
3. **Concrete 2D lattice neighborhood systems (`Δ = 4, 8, 12`)**:
   - First-, second-, and third-order neighborhood systems on `ℤ × ℤ` (`intLatticeNbr1`,
     `intLatticeNbr2`, `intLatticeNbr3`) and on periodic tori `ZMod M × ZMod N` (`latticeNbr1`,
     `latticeNbr2`, `latticeNbr3`), with symmetry, irreflexivity, exact cardinalities `4, 8, 12`,
     nestedness, and a concrete `ZMod 5 × ZMod 5` instantiation (`Δ = 8`, `n = 25`).

## Main declarations

- `Papers.arxiv_2111_03905.gmrfLocalDensity_eq_gaussianPDFReal`, `gmrfLocalDensity_beta_zero`,
  `integrable_gmrfLocalDensity_center`, `integral_gmrfLocalDensity_center_eq_one`: normalized
  univariate Gaussian conditional density.
- `Papers.arxiv_2111_03905.gmrfPseudoLikelihood_eq_prod_formula`,
  `log_gmrfPseudoLikelihood_eq_dotProduct`, `gmrfPseudoLikelihood_eq_exp`,
  `log_gmrfPseudoLikelihood_beta_zero`, `gmrfPseudoLikelihood_beta_zero_eq_exp`: curved
  five-parameter exponential-family factorization and `β = 0` degeneration.
- `Papers.arxiv_2111_03905.intLatticeNbr1`, `intLatticeNbr2`, `intLatticeNbr3`, `latticeNbr1`,
  `latticeNbr2`, `latticeNbr3`, `gmrfPseudoLikelihood_zmod5_eq_exp`: lattice neighborhood systems
  and `ZMod 5 × ZMod 5` instantiation.

## Source correspondence

- Section 2 (`elsarticle-template.tex:93-152`, ``, Fig. `\ref{fig:neigh}`).

## Formalization Notes

- Compiled `c₅` in `elsarticle-template.tex:126,132` writes `-β / (2 * σ²)` instead of
  `-β² / (2 * σ²)`; `log_gmrfPseudoLikelihood_eq_dotProduct` and `gmrfPseudoLikelihood_eq_exp`
  prove the repaired `-β² / (2 * σ²)` identity, while `ErrataCounterexamples.lean` disproves the
  compiled expression on `ZMod 5 × ZMod 5`.
-/

public section

namespace Papers.arxiv_2111_03905

open Matrix Real MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Local conditional density as a normalized univariate Gaussian -/

section LocalGaussianDensity

/-- The local conditional GMRF density equals the univariate Gaussian density
`gaussianPDFReal` with conditional mean `θ 0 + θ 2 * ∑ j, (xn j - θ 0)` and variance
`(θ 1).toNNReal` whenever `0 < θ 1`. -/
theorem gmrfLocalDensity_eq_gaussianPDFReal {η : Type*} [Fintype η]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (xc : ℝ) (xn : η → ℝ) :
    gmrfLocalDensity θ xc xn =
      gaussianPDFReal (θ 0 + θ 2 * ∑ j : η, (xn j - θ 0)) (θ 1).toNNReal xc := by
  rw [gmrfLocalDensity_def, gmrfLocalResidual_def, gaussianPDFReal_def]
  have hcoe : ((θ 1).toNNReal : ℝ) = θ 1 := Real.coe_toNNReal (θ 1) hvar.le
  rw [hcoe]
  congr 2
  ring

/-- When the inverse temperature vanishes (`θ 2 = 0`) and `0 < θ 1`, the local conditional
GMRF density reduces to the marginal univariate Gaussian density at `(θ 0, (θ 1).toNNReal)`. -/
theorem gmrfLocalDensity_beta_zero {η : Type*} [Fintype η]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (hbeta : θ 2 = 0) (xc : ℝ) (xn : η → ℝ) :
    gmrfLocalDensity θ xc xn = gaussianPDFReal (θ 0) (θ 1).toNNReal xc := by
  rw [gmrfLocalDensity_eq_gaussianPDFReal hvar, hbeta]
  simp

/-- For fixed neighbor values `xn` and positive variance `0 < θ 1`, the local conditional
GMRF density is Lebesgue-integrable in the center variable `xc`. -/
theorem integrable_gmrfLocalDensity_center {η : Type*} [Fintype η]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (xn : η → ℝ) :
    Integrable (fun xc : ℝ ↦ gmrfLocalDensity θ xc xn) := by
  have hfn :
      (fun xc : ℝ ↦ gmrfLocalDensity θ xc xn) =
        gaussianPDFReal (θ 0 + θ 2 * ∑ j : η, (xn j - θ 0)) (θ 1).toNNReal := by
    funext xc
    exact gmrfLocalDensity_eq_gaussianPDFReal hvar xc xn
  rw [hfn]
  exact integrable_gaussianPDFReal _ _

/-- For fixed neighbor values `xn` and positive variance `0 < θ 1`, the local conditional
GMRF density integrates to `1` over the center variable `xc`. -/
theorem integral_gmrfLocalDensity_center_eq_one {η : Type*} [Fintype η]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (xn : η → ℝ) :
    ∫ xc : ℝ, gmrfLocalDensity θ xc xn = 1 := by
  have hfn :
      (fun xc : ℝ ↦ gmrfLocalDensity θ xc xn) =
        gaussianPDFReal (θ 0 + θ 2 * ∑ j : η, (xn j - θ 0)) (θ 1).toNNReal := by
    funext xc
    exact gmrfLocalDensity_eq_gaussianPDFReal hvar xc xn
  have hv : (θ 1).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  rw [hfn]
  exact integral_gaussianPDFReal_eq_one _ hv

/-- The Besag pseudo-likelihood is strictly positive whenever `0 < θ 1`. -/
theorem gmrfPseudoLikelihood_pos {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (nbrs : V → Finset V) (x : V → ℝ) :
    0 < gmrfPseudoLikelihood nbrs θ x := by
  rw [gmrfPseudoLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ gmrfLocalDensity_pos hvar _ _

/-- At `θ 2 = 0` with `0 < θ 1`, the Besag pseudo-likelihood equals the product of the
univariate Gaussian densities `gaussianPDFReal (θ 0) (θ 1).toNNReal (x i)` over all sites. -/
theorem gmrfPseudoLikelihood_beta_zero_eq_prod_gaussianPDFReal {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (hbeta : θ 2 = 0)
    (nbrs : V → Finset V) (x : V → ℝ) :
    gmrfPseudoLikelihood nbrs θ x =
      ∏ i : V, gaussianPDFReal (θ 0) (θ 1).toNNReal (x i) := by
  rw [gmrfPseudoLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact gmrfLocalDensity_beta_zero hvar hbeta _ _

end LocalGaussianDensity

/-! ### 2. Besag pseudo-likelihood & 5-parameter curved exponential-family factorization -/

section ExponentialFamilyFactorization

/-- Exact algebraic expansion of the squared local GMRF residual over a neighborhood `s` of
cardinality `Δ`. -/
theorem gmrfResidual_sq_expand {W : Type*} {s : Finset W} {Δ : ℕ}
    (hs : s.card = Δ) (μ β xc : ℝ) (xn : W → ℝ) :
    ((xc - μ) - β * ∑ j ∈ s, (xn j - μ)) ^ 2 =
      -2 * μ * (1 - β * (Δ : ℝ)) * xc + xc ^ 2 -
        2 * β * ∑ j ∈ s, xc * xn j +
        2 * β * μ * (1 - β * (Δ : ℝ)) * ∑ j ∈ s, xn j +
        β ^ 2 * ∑ j ∈ s, ∑ k ∈ s, xn j * xn k +
        μ ^ 2 * (1 - β * (Δ : ℝ)) ^ 2 := by
  have hsum : ∑ j ∈ s, (xn j - μ) = (∑ j ∈ s, xn j) - (Δ : ℝ) * μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hs, nsmul_eq_mul]
  have hxc : ∑ j ∈ s, xc * xn j = xc * ∑ j ∈ s, xn j := by
    rw [← Finset.mul_sum]
  have hsq : ∑ j ∈ s, ∑ k ∈ s, xn j * xn k = (∑ j ∈ s, xn j) ^ 2 := by
    rw [sq]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, hxc, hsq]
  ring

/-- Closed-form product representation of the Besag pseudo-likelihood for `0 < θ 1`. -/
theorem gmrfPseudoLikelihood_eq_prod_formula {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (nbrs : V → Finset V) (x : V → ℝ) :
    gmrfPseudoLikelihood nbrs θ x =
      (2 * Real.pi * θ 1) ^ (-(Fintype.card V : ℝ) / 2) *
        Real.exp (-(1 / (2 * θ 1)) *
          ∑ i : V, ((x i - θ 0) - θ 2 * ∑ j ∈ nbrs i, (x j - θ 0)) ^ 2) := by
  rw [gmrfPseudoLikelihood_def]
  simp_rw [gmrfLocalDensity_def, gmrfLocalResidual_subtype_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have hpi : 0 < 2 * Real.pi * θ 1 := by positivity
  have hpow :
      ((Real.sqrt (2 * Real.pi * θ 1))⁻¹) ^ Fintype.card V =
        (2 * Real.pi * θ 1) ^ (-(Fintype.card V : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi.le, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
    congr 1
    ring
  rw [hpow]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Five-parameter curved exponential-family decomposition of the log-pseudo-likelihood
on any `Δ`-regular finite neighborhood system with `0 < θ 1` and exact fifth natural
parameter `c₅ = -β² / (2 σ²)`. -/
theorem log_gmrfPseudoLikelihood_eq_dotProduct {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) {nbrs : V → Finset V} {Δ : ℕ}
    (hcard : ∀ i : V, (nbrs i).card = Δ) (x : V → ℝ) :
    Real.log (gmrfPseudoLikelihood nbrs θ x) =
      gmrfNaturalParam Δ θ ⬝ᵥ gmrfSuffStat nbrs x +
        gmrfLogPartition (Fintype.card V) Δ θ := by
  rw [gmrfPseudoLikelihood_eq_prod_formula hvar nbrs x]
  have hpi : 0 < 2 * Real.pi * θ 1 := by positivity
  have h1 : 0 < (2 * Real.pi * θ 1) ^ (-(Fintype.card V : ℝ) / 2) :=
    Real.rpow_pos_of_pos hpi _
  rw [Real.log_mul h1.ne' (Real.exp_ne_zero _), Real.log_rpow hpi, Real.log_exp]
  have hexp :
      ∑ i : V, ((x i - θ 0) - θ 2 * ∑ j ∈ nbrs i, (x j - θ 0)) ^ 2 =
        -2 * θ 0 * (1 - θ 2 * (Δ : ℝ)) * (∑ i : V, x i) +
          (∑ i : V, (x i) ^ 2) -
          2 * θ 2 * (∑ i : V, ∑ j ∈ nbrs i, x i * x j) +
          2 * θ 2 * θ 0 * (1 - θ 2 * (Δ : ℝ)) * (∑ i : V, ∑ j ∈ nbrs i, x j) +
          (θ 2) ^ 2 * (∑ i : V, ∑ j ∈ nbrs i, ∑ k ∈ nbrs i, x j * x k) +
          (Fintype.card V : ℝ) * ((θ 0) ^ 2 * (1 - θ 2 * (Δ : ℝ)) ^ 2) := by
    have hpt :
        ∀ i : V,
          ((x i - θ 0) - θ 2 * ∑ j ∈ nbrs i, (x j - θ 0)) ^ 2 =
            (-2 * θ 0 * (1 - θ 2 * (Δ : ℝ)) * x i + (x i) ^ 2 -
              2 * θ 2 * ∑ j ∈ nbrs i, x i * x j +
              2 * θ 2 * θ 0 * (1 - θ 2 * (Δ : ℝ)) * ∑ j ∈ nbrs i, x j +
              (θ 2) ^ 2 * ∑ j ∈ nbrs i, ∑ k ∈ nbrs i, x j * x k) +
              (θ 0) ^ 2 * (1 - θ 2 * (Δ : ℝ)) ^ 2 := by
      intro i
      simpa [add_assoc] using gmrfResidual_sq_expand (hcard i) (θ 0) (θ 2) (x i) x
    have hmul : ∀ (c : ℝ) (f : V → ℝ), ∑ i : V, c * f i = c * ∑ i : V, f i :=
      fun c f ↦ (Finset.mul_sum Finset.univ f c).symm
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hexp]
  simp only [dotProduct, Fin.sum_univ_five, gmrfNaturalParam_def, gmrfSuffStat_def,
    gmrfLogPartition_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hσ : θ 1 ≠ 0 := hvar.ne'
  field_simp [hσ]
  ring

/-- Exponential form of the five-parameter curved exponential-family factorization of the
Besag pseudo-likelihood on any `Δ`-regular finite neighborhood system with `0 < θ 1`. -/
theorem gmrfPseudoLikelihood_eq_exp {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) {nbrs : V → Finset V} {Δ : ℕ}
    (hcard : ∀ i : V, (nbrs i).card = Δ) (x : V → ℝ) :
    gmrfPseudoLikelihood nbrs θ x =
      Real.exp (gmrfNaturalParam Δ θ ⬝ᵥ gmrfSuffStat nbrs x +
        gmrfLogPartition (Fintype.card V) Δ θ) := by
  rw [← log_gmrfPseudoLikelihood_eq_dotProduct hvar hcard x]
  exact (Real.exp_log (gmrfPseudoLikelihood_pos hvar nbrs x)).symm

/-- At `θ 2 = 0`, the five-parameter natural-parameter inner product collapses to the
two-parameter independent Gaussian inner product `iidGaussianNaturalParam θ ⬝ᵥ
iidGaussianSuffStat x`. -/
theorem gmrfNaturalParam_beta_zero_dotProduct {V : Type*} [Fintype V]
    (Δ : ℕ) (nbrs : V → Finset V) {θ : Fin 3 → ℝ} (hbeta : θ 2 = 0) (x : V → ℝ) :
    gmrfNaturalParam Δ θ ⬝ᵥ gmrfSuffStat nbrs x =
      iidGaussianNaturalParam θ ⬝ᵥ iidGaussianSuffStat x := by
  simp [dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, gmrfNaturalParam_def, gmrfSuffStat_def,
    iidGaussianNaturalParam_def, iidGaussianSuffStat_def, hbeta]

/-- At `θ 2 = 0`, the five-parameter log-partition term `gmrfLogPartition n Δ θ`
collapses to `iidGaussianLogPartition n θ`. -/
theorem gmrfLogPartition_beta_zero (n Δ : ℕ) {θ : Fin 3 → ℝ} (hbeta : θ 2 = 0) :
    gmrfLogPartition n Δ θ = iidGaussianLogPartition n θ := by
  simp [gmrfLogPartition_def, iidGaussianLogPartition_def, hbeta]

/-- When `θ 2 = 0` and `0 < θ 1`, the log-pseudo-likelihood reduces unconditionally (without
requiring uniform neighborhood cardinality) to the two-parameter independent Gaussian form. -/
theorem log_gmrfPseudoLikelihood_beta_zero {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (hbeta : θ 2 = 0)
    (nbrs : V → Finset V) (x : V → ℝ) :
    Real.log (gmrfPseudoLikelihood nbrs θ x) =
      iidGaussianNaturalParam θ ⬝ᵥ iidGaussianSuffStat x +
        iidGaussianLogPartition (Fintype.card V) θ := by
  rw [gmrfPseudoLikelihood_eq_prod_formula hvar nbrs x]
  have hpi : 0 < 2 * Real.pi * θ 1 := by positivity
  have h1 : 0 < (2 * Real.pi * θ 1) ^ (-(Fintype.card V : ℝ) / 2) :=
    Real.rpow_pos_of_pos hpi _
  rw [Real.log_mul h1.ne' (Real.exp_ne_zero _), Real.log_rpow hpi, Real.log_exp]
  simp only [hbeta, zero_mul, sub_zero]
  have hsq :
      ∑ i : V, (x i - θ 0) ^ 2 =
        ∑ i : V, (x i) ^ 2 - 2 * θ 0 * ∑ i : V, x i + (Fintype.card V : ℝ) * (θ 0) ^ 2 := by
    have hpt : ∀ i : V, (x i - θ 0) ^ 2 = ((x i) ^ 2 - 2 * θ 0 * x i) + (θ 0) ^ 2 := by
      intro i
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsq]
  simp only [dotProduct, Fin.sum_univ_two, iidGaussianNaturalParam_def, iidGaussianSuffStat_def,
    iidGaussianLogPartition_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hσ : θ 1 ≠ 0 := hvar.ne'
  field_simp [hσ]
  ring

/-- Exponential form of the `θ 2 = 0` degeneration of the Besag pseudo-likelihood to the
two-parameter independent Gaussian likelihood. -/
theorem gmrfPseudoLikelihood_beta_zero_eq_exp {V : Type*} [Fintype V]
    {θ : Fin 3 → ℝ} (hvar : 0 < θ 1) (hbeta : θ 2 = 0)
    (nbrs : V → Finset V) (x : V → ℝ) :
    gmrfPseudoLikelihood nbrs θ x =
      Real.exp (iidGaussianNaturalParam θ ⬝ᵥ iidGaussianSuffStat x +
        iidGaussianLogPartition (Fintype.card V) θ) := by
  rw [← log_gmrfPseudoLikelihood_beta_zero hvar hbeta nbrs x]
  exact (Real.exp_log (gmrfPseudoLikelihood_pos hvar nbrs x)).symm

end ExponentialFamilyFactorization

/-! ### 3. Concrete 2D lattice neighborhood systems (`Δ = 4, 8, 12`) -/

section LatticeNeighborhoods

/-- Canonical offset set `(±1, 0), (0, ±1)` for the first-order 2D neighborhood system
(`Δ = 4`). -/
def latticeOffsets1 : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Definitional unfolding of `latticeOffsets1`. -/
lemma latticeOffsets1_def :
    latticeOffsets1 = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by rfl

/-- Canonical offset set `(±1, 0), (0, ±1), (±1, ±1)` for the second-order 2D neighborhood
system (`Δ = 8`). -/
def latticeOffsets2 : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)}

/-- Definitional unfolding of `latticeOffsets2`. -/
lemma latticeOffsets2_def :
    latticeOffsets2 =
      {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by rfl

/-- Canonical offset set `0 < |dx| + |dy| ≤ 2` for the third-order 2D neighborhood system
(`Δ = 12`). -/
def latticeOffsets3 : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1),
    (2, 0), (-2, 0), (0, 2), (0, -2)}

/-- Definitional unfolding of `latticeOffsets3`. -/
lemma latticeOffsets3_def :
    latticeOffsets3 =
      {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1),
        (2, 0), (-2, 0), (0, 2), (0, -2)} := by rfl

/-- Exact cardinality `4` of the first-order offset set. -/
lemma latticeOffsets1_card : latticeOffsets1.card = 4 := by
  rw [latticeOffsets1_def]
  decide

/-- Exact cardinality `8` of the second-order offset set. -/
lemma latticeOffsets2_card : latticeOffsets2.card = 8 := by
  rw [latticeOffsets2_def]
  decide

/-- Exact cardinality `12` of the third-order offset set. -/
lemma latticeOffsets3_card : latticeOffsets3.card = 12 := by
  rw [latticeOffsets3_def]
  decide

/-- Inclusion of first-order offsets in second-order offsets. -/
lemma latticeOffsets1_subset_latticeOffsets2 : latticeOffsets1 ⊆ latticeOffsets2 := by
  rw [latticeOffsets1_def, latticeOffsets2_def]
  decide

/-- Inclusion of second-order offsets in third-order offsets. -/
lemma latticeOffsets2_subset_latticeOffsets3 : latticeOffsets2 ⊆ latticeOffsets3 := by
  rw [latticeOffsets2_def, latticeOffsets3_def]
  decide

private lemma mem_latticeOffsets1_iff (d : ℤ × ℤ) :
    d ∈ latticeOffsets1 ↔ d.1.natAbs + d.2.natAbs = 1 := by
  rw [latticeOffsets1_def]
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · rcases d with ⟨a, b⟩
    intro h
    have ha1 : -1 ≤ a := by omega
    have ha2 : a ≤ 1 := by omega
    have hb1 : -1 ≤ b := by omega
    have hb2 : b ≤ 1 := by omega
    interval_cases a <;> interval_cases b <;> simp_all

private lemma mem_latticeOffsets2_iff (d : ℤ × ℤ) :
    d ∈ latticeOffsets2 ↔ max d.1.natAbs d.2.natAbs = 1 := by
  rw [latticeOffsets2_def]
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases d with ⟨a, b⟩
    intro h
    have ha1 : -1 ≤ a := by omega
    have ha2 : a ≤ 1 := by omega
    have hb1 : -1 ≤ b := by omega
    have hb2 : b ≤ 1 := by omega
    interval_cases a <;> interval_cases b <;> simp_all

private lemma mem_latticeOffsets3_iff (d : ℤ × ℤ) :
    d ∈ latticeOffsets3 ↔ 0 < d.1.natAbs + d.2.natAbs ∧ d.1.natAbs + d.2.natAbs ≤ 2 := by
  rw [latticeOffsets3_def]
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · rcases d with ⟨a, b⟩
    intro h
    have ha1 : -2 ≤ a := by omega
    have ha2 : a ≤ 2 := by omega
    have hb1 : -2 ≤ b := by omega
    have hb2 : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> simp_all

private lemma latticeOffsets1_neg {d : ℤ × ℤ} :
    (-d.1, -d.2) ∈ latticeOffsets1 ↔ d ∈ latticeOffsets1 := by
  simp only [mem_latticeOffsets1_iff, Int.natAbs_neg]

private lemma latticeOffsets2_neg {d : ℤ × ℤ} :
    (-d.1, -d.2) ∈ latticeOffsets2 ↔ d ∈ latticeOffsets2 := by
  simp only [mem_latticeOffsets2_iff, Int.natAbs_neg]

private lemma latticeOffsets3_neg {d : ℤ × ℤ} :
    (-d.1, -d.2) ∈ latticeOffsets3 ↔ d ∈ latticeOffsets3 := by
  simp only [mem_latticeOffsets3_iff, Int.natAbs_neg]

private lemma zero_not_mem_latticeOffsets3 : (0, 0) ∉ latticeOffsets3 := by
  rw [latticeOffsets3_def]
  decide

private lemma latticeOffsets3_abs_le_two {d : ℤ × ℤ} (hd : d ∈ latticeOffsets3) :
    (-2 ≤ d.1 ∧ d.1 ≤ 2) ∧ (-2 ≤ d.2 ∧ d.2 ≤ 2) := by
  rw [mem_latticeOffsets3_iff] at hd
  omega

/-- First-order (`Δ = 4`) neighborhood of a site `p` on the infinite integer lattice `ℤ × ℤ`. -/
def intLatticeNbr1 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  latticeOffsets1.image fun d ↦ (p.1 + d.1, p.2 + d.2)

/-- Definitional unfolding of `intLatticeNbr1`. -/
lemma intLatticeNbr1_def (p : ℤ × ℤ) :
    intLatticeNbr1 p = latticeOffsets1.image fun d ↦ (p.1 + d.1, p.2 + d.2) := by rfl

/-- Second-order (`Δ = 8`) neighborhood of a site `p` on `ℤ × ℤ`. -/
def intLatticeNbr2 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  latticeOffsets2.image fun d ↦ (p.1 + d.1, p.2 + d.2)

/-- Definitional unfolding of `intLatticeNbr2`. -/
lemma intLatticeNbr2_def (p : ℤ × ℤ) :
    intLatticeNbr2 p = latticeOffsets2.image fun d ↦ (p.1 + d.1, p.2 + d.2) := by rfl

/-- Third-order (`Δ = 12`) neighborhood of a site `p` on `ℤ × ℤ`. -/
def intLatticeNbr3 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  latticeOffsets3.image fun d ↦ (p.1 + d.1, p.2 + d.2)

/-- Definitional unfolding of `intLatticeNbr3`. -/
lemma intLatticeNbr3_def (p : ℤ × ℤ) :
    intLatticeNbr3 p = latticeOffsets3.image fun d ↦ (p.1 + d.1, p.2 + d.2) := by rfl

/-- Geometric characterization of `intLatticeNbr1` (`|q₁ - p₁| + |q₂ - p₂| = 1`). -/
theorem mem_intLatticeNbr1_iff (p q : ℤ × ℤ) :
    q ∈ intLatticeNbr1 p ↔ (q.1 - p.1).natAbs + (q.2 - p.2).natAbs = 1 := by
  rw [intLatticeNbr1_def, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_latticeOffsets1_iff] at hd
    simpa using hd
  · intro h
    refine ⟨(q.1 - p.1, q.2 - p.2), (mem_latticeOffsets1_iff _).mpr h, ?_⟩
    ext <;> simp

/-- Geometric characterization of `intLatticeNbr2` (`max |q₁ - p₁| |q₂ - p₂| = 1`). -/
theorem mem_intLatticeNbr2_iff (p q : ℤ × ℤ) :
    q ∈ intLatticeNbr2 p ↔ max (q.1 - p.1).natAbs (q.2 - p.2).natAbs = 1 := by
  rw [intLatticeNbr2_def, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_latticeOffsets2_iff] at hd
    simpa using hd
  · intro h
    refine ⟨(q.1 - p.1, q.2 - p.2), (mem_latticeOffsets2_iff _).mpr h, ?_⟩
    ext <;> simp

/-- Geometric characterization of `intLatticeNbr3` (`0 < |q₁ - p₁| + |q₂ - p₂| ≤ 2`). -/
theorem mem_intLatticeNbr3_iff (p q : ℤ × ℤ) :
    q ∈ intLatticeNbr3 p ↔
      0 < (q.1 - p.1).natAbs + (q.2 - p.2).natAbs ∧
        (q.1 - p.1).natAbs + (q.2 - p.2).natAbs ≤ 2 := by
  rw [intLatticeNbr3_def, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_latticeOffsets3_iff] at hd
    simpa using hd
  · intro h
    refine ⟨(q.1 - p.1, q.2 - p.2), (mem_latticeOffsets3_iff _).mpr h, ?_⟩
    ext <;> simp

/-- Symmetry of `intLatticeNbr1` on `ℤ × ℤ`. -/
theorem intLatticeNbr1_symm (p q : ℤ × ℤ) : q ∈ intLatticeNbr1 p ↔ p ∈ intLatticeNbr1 q := by
  simp only [mem_intLatticeNbr1_iff, ← Int.natAbs_neg (p.1 - q.1), ← Int.natAbs_neg (p.2 - q.2),
    neg_sub]

/-- Symmetry of `intLatticeNbr2` on `ℤ × ℤ`. -/
theorem intLatticeNbr2_symm (p q : ℤ × ℤ) : q ∈ intLatticeNbr2 p ↔ p ∈ intLatticeNbr2 q := by
  simp only [mem_intLatticeNbr2_iff, ← Int.natAbs_neg (p.1 - q.1), ← Int.natAbs_neg (p.2 - q.2),
    neg_sub]

/-- Symmetry of `intLatticeNbr3` on `ℤ × ℤ`. -/
theorem intLatticeNbr3_symm (p q : ℤ × ℤ) : q ∈ intLatticeNbr3 p ↔ p ∈ intLatticeNbr3 q := by
  simp only [mem_intLatticeNbr3_iff, ← Int.natAbs_neg (p.1 - q.1), ← Int.natAbs_neg (p.2 - q.2),
    neg_sub]

/-- Irreflexivity of `intLatticeNbr1` on `ℤ × ℤ`. -/
theorem not_mem_intLatticeNbr1_self (p : ℤ × ℤ) : p ∉ intLatticeNbr1 p := by
  simp [mem_intLatticeNbr1_iff]

/-- Irreflexivity of `intLatticeNbr2` on `ℤ × ℤ`. -/
theorem not_mem_intLatticeNbr2_self (p : ℤ × ℤ) : p ∉ intLatticeNbr2 p := by
  simp [mem_intLatticeNbr2_iff]

/-- Irreflexivity of `intLatticeNbr3` on `ℤ × ℤ`. -/
theorem not_mem_intLatticeNbr3_self (p : ℤ × ℤ) : p ∉ intLatticeNbr3 p := by
  simp [mem_intLatticeNbr3_iff]

private lemma int_add_inj (p : ℤ × ℤ) :
    Function.Injective (fun d : ℤ × ℤ ↦ (p.1 + d.1, p.2 + d.2)) := by
  intro d₁ d₂ h
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext h.1 h.2

/-- Exact cardinality `4` of `intLatticeNbr1 p` on `ℤ × ℤ`. -/
theorem intLatticeNbr1_card (p : ℤ × ℤ) : (intLatticeNbr1 p).card = 4 := by
  rw [intLatticeNbr1_def, Finset.card_image_of_injective _ (int_add_inj p), latticeOffsets1_card]

/-- Exact cardinality `8` of `intLatticeNbr2 p` on `ℤ × ℤ`. -/
theorem intLatticeNbr2_card (p : ℤ × ℤ) : (intLatticeNbr2 p).card = 8 := by
  rw [intLatticeNbr2_def, Finset.card_image_of_injective _ (int_add_inj p), latticeOffsets2_card]

/-- Exact cardinality `12` of `intLatticeNbr3 p` on `ℤ × ℤ`. -/
theorem intLatticeNbr3_card (p : ℤ × ℤ) : (intLatticeNbr3 p).card = 12 := by
  rw [intLatticeNbr3_def, Finset.card_image_of_injective _ (int_add_inj p), latticeOffsets3_card]

/-- First-order neighborhoods on `ℤ × ℤ` are contained in second-order neighborhoods. -/
theorem intLatticeNbr1_subset_intLatticeNbr2 (p : ℤ × ℤ) :
    intLatticeNbr1 p ⊆ intLatticeNbr2 p := by
  rw [intLatticeNbr1_def, intLatticeNbr2_def]
  exact Finset.image_subset_image latticeOffsets1_subset_latticeOffsets2

/-- Second-order neighborhoods on `ℤ × ℤ` are contained in third-order neighborhoods. -/
theorem intLatticeNbr2_subset_intLatticeNbr3 (p : ℤ × ℤ) :
    intLatticeNbr2 p ⊆ intLatticeNbr3 p := by
  rw [intLatticeNbr2_def, intLatticeNbr3_def]
  exact Finset.image_subset_image latticeOffsets2_subset_latticeOffsets3

/-- First-order (`Δ = 4`) periodic neighborhood of `p` on the finite torus `ZMod M × ZMod N`. -/
def latticeNbr1 (M N : ℕ) (p : ZMod M × ZMod N) : Finset (ZMod M × ZMod N) :=
  latticeOffsets1.image fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N))

/-- Definitional unfolding of `latticeNbr1`. -/
lemma latticeNbr1_def (M N : ℕ) (p : ZMod M × ZMod N) :
    latticeNbr1 M N p =
      latticeOffsets1.image fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N)) := by rfl

/-- Second-order (`Δ = 8`) periodic neighborhood of `p` on the finite torus `ZMod M × ZMod N`. -/
def latticeNbr2 (M N : ℕ) (p : ZMod M × ZMod N) : Finset (ZMod M × ZMod N) :=
  latticeOffsets2.image fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N))

/-- Definitional unfolding of `latticeNbr2`. -/
lemma latticeNbr2_def (M N : ℕ) (p : ZMod M × ZMod N) :
    latticeNbr2 M N p =
      latticeOffsets2.image fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N)) := by rfl

/-- Third-order (`Δ = 12`) periodic neighborhood of `p` on the finite torus `ZMod M × ZMod N`. -/
def latticeNbr3 (M N : ℕ) (p : ZMod M × ZMod N) : Finset (ZMod M × ZMod N) :=
  latticeOffsets3.image fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N))

/-- Definitional unfolding of `latticeNbr3`. -/
lemma latticeNbr3_def (M N : ℕ) (p : ZMod M × ZMod N) :
    latticeNbr3 M N p =
      latticeOffsets3.image fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N)) := by rfl

private lemma intCast_inj_of_abs_le_two {M : ℕ} (hM : 5 ≤ M) {a b : ℤ}
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) (h : (a : ZMod M) = (b : ZMod M)) :
    a = b := by
  rw [ZMod.intCast_eq_intCast_iff] at h
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hM' : (5 : ℤ) ≤ M := Int.ofNat_le.mpr hM
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hk1 | hk1
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma zmod_offset_injOn {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) :
    Set.InjOn (fun d : ℤ × ℤ ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N)))
      (latticeOffsets3 : Set (ℤ × ℤ)) := by
  intro d₁ hd₁ d₂ hd₂ h
  simp only [Prod.mk.injEq, add_right_inj] at h
  have hb₁ := latticeOffsets3_abs_le_two hd₁
  have hb₂ := latticeOffsets3_abs_le_two hd₂
  exact Prod.ext
    (intCast_inj_of_abs_le_two hM hb₁.1 hb₂.1 h.1)
    (intCast_inj_of_abs_le_two hN hb₁.2 hb₂.2 h.2)

private lemma latticeNbr_symm_aux (offs : Finset (ℤ × ℤ))
    (hoffs : ∀ d : ℤ × ℤ, (-d.1, -d.2) ∈ offs ↔ d ∈ offs)
    (M N : ℕ) (p q : ZMod M × ZMod N) :
    q ∈ offs.image (fun d ↦ (p.1 + (d.1 : ZMod M), p.2 + (d.2 : ZMod N))) ↔
      p ∈ offs.image (fun d ↦ (q.1 + (d.1 : ZMod M), q.2 + (d.2 : ZMod N))) := by
  simp only [Finset.mem_image]
  constructor <;>
    · rintro ⟨d, hd, hEq⟩
      refine ⟨(-d.1, -d.2), (hoffs d).mpr hd, ?_⟩
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      apply Prod.ext <;> simp [← h1, ← h2]

/-- Symmetry of `latticeNbr1` on `ZMod M × ZMod N`. -/
theorem latticeNbr1_symm (M N : ℕ) (p q : ZMod M × ZMod N) :
    q ∈ latticeNbr1 M N p ↔ p ∈ latticeNbr1 M N q := by
  rw [latticeNbr1_def, latticeNbr1_def]
  exact latticeNbr_symm_aux latticeOffsets1 (fun _ ↦ latticeOffsets1_neg) M N p q

/-- Symmetry of `latticeNbr2` on `ZMod M × ZMod N`. -/
theorem latticeNbr2_symm (M N : ℕ) (p q : ZMod M × ZMod N) :
    q ∈ latticeNbr2 M N p ↔ p ∈ latticeNbr2 M N q := by
  rw [latticeNbr2_def, latticeNbr2_def]
  exact latticeNbr_symm_aux latticeOffsets2 (fun _ ↦ latticeOffsets2_neg) M N p q

/-- Symmetry of `latticeNbr3` on `ZMod M × ZMod N`. -/
theorem latticeNbr3_symm (M N : ℕ) (p q : ZMod M × ZMod N) :
    q ∈ latticeNbr3 M N p ↔ p ∈ latticeNbr3 M N q := by
  rw [latticeNbr3_def, latticeNbr3_def]
  exact latticeNbr_symm_aux latticeOffsets3 (fun _ ↦ latticeOffsets3_neg) M N p q

/-- Irreflexivity of `latticeNbr3` on `ZMod M × ZMod N` when `5 ≤ M` and `5 ≤ N`. -/
theorem not_mem_latticeNbr3_self {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) : p ∉ latticeNbr3 M N p := by
  rw [latticeNbr3_def, Finset.mem_image]
  rintro ⟨d, hd, hEq⟩
  rcases Prod.mk.inj hEq with ⟨h1, h2⟩
  have h1' : (d.1 : ZMod M) = ((0 : ℤ) : ZMod M) := by simpa using add_eq_left.mp h1
  have h2' : (d.2 : ZMod N) = ((0 : ℤ) : ZMod N) := by simpa using add_eq_left.mp h2
  have hb := latticeOffsets3_abs_le_two hd
  have h0 : (-2 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 2 := by omega
  have hdz : d = (0, 0) :=
    Prod.ext (intCast_inj_of_abs_le_two hM hb.1 h0 h1')
      (intCast_inj_of_abs_le_two hN hb.2 h0 h2')
  rw [hdz] at hd
  exact zero_not_mem_latticeOffsets3 hd

/-- First-order neighborhoods on `ZMod M × ZMod N` are contained in second-order
neighborhoods. -/
theorem latticeNbr1_subset_latticeNbr2 (M N : ℕ) (p : ZMod M × ZMod N) :
    latticeNbr1 M N p ⊆ latticeNbr2 M N p := by
  rw [latticeNbr1_def, latticeNbr2_def]
  exact Finset.image_subset_image latticeOffsets1_subset_latticeOffsets2

/-- Second-order neighborhoods on `ZMod M × ZMod N` are contained in third-order
neighborhoods. -/
theorem latticeNbr2_subset_latticeNbr3 (M N : ℕ) (p : ZMod M × ZMod N) :
    latticeNbr2 M N p ⊆ latticeNbr3 M N p := by
  rw [latticeNbr2_def, latticeNbr3_def]
  exact Finset.image_subset_image latticeOffsets2_subset_latticeOffsets3

/-- Irreflexivity of `latticeNbr2` on `ZMod M × ZMod N` when `5 ≤ M` and `5 ≤ N`. -/
theorem not_mem_latticeNbr2_self {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) : p ∉ latticeNbr2 M N p :=
  fun hp ↦ not_mem_latticeNbr3_self hM hN p (latticeNbr2_subset_latticeNbr3 M N p hp)

/-- Irreflexivity of `latticeNbr1` on `ZMod M × ZMod N` when `5 ≤ M` and `5 ≤ N`. -/
theorem not_mem_latticeNbr1_self {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) : p ∉ latticeNbr1 M N p :=
  fun hp ↦ not_mem_latticeNbr2_self hM hN p (latticeNbr1_subset_latticeNbr2 M N p hp)

/-- Exact cardinality `4` of `latticeNbr1 M N p` on `ZMod M × ZMod N` when `5 ≤ M` and
`5 ≤ N`. -/
theorem latticeNbr1_card {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) : (latticeNbr1 M N p).card = 4 := by
  rw [latticeNbr1_def, Finset.card_image_of_injOn, latticeOffsets1_card]
  exact (zmod_offset_injOn hM hN p).mono
    (Finset.coe_subset.mpr
      (latticeOffsets1_subset_latticeOffsets2.trans latticeOffsets2_subset_latticeOffsets3))

/-- Exact cardinality `8` of `latticeNbr2 M N p` on `ZMod M × ZMod N` when `5 ≤ M` and
`5 ≤ N`. -/
theorem latticeNbr2_card {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) : (latticeNbr2 M N p).card = 8 := by
  rw [latticeNbr2_def, Finset.card_image_of_injOn, latticeOffsets2_card]
  exact (zmod_offset_injOn hM hN p).mono
    (Finset.coe_subset.mpr latticeOffsets2_subset_latticeOffsets3)

/-- Exact cardinality `12` of `latticeNbr3 M N p` on `ZMod M × ZMod N` when `5 ≤ M` and
`5 ≤ N`. -/
theorem latticeNbr3_card {M N : ℕ} (hM : 5 ≤ M) (hN : 5 ≤ N)
    (p : ZMod M × ZMod N) : (latticeNbr3 M N p).card = 12 := by
  rw [latticeNbr3_def, Finset.card_image_of_injOn (zmod_offset_injOn hM hN p),
    latticeOffsets3_card]

/-- Concrete instantiation of the five-parameter curved exponential-family factorization
of the Besag pseudo-likelihood on the periodic `5 × 5` lattice `ZMod 5 × ZMod 5` with
the second-order (`Δ = 8`) neighborhood system `latticeNbr2` (`n = 25`). -/
theorem gmrfPseudoLikelihood_zmod5_eq_exp {θ : Fin 3 → ℝ} (hvar : 0 < θ 1)
    (x : ZMod 5 × ZMod 5 → ℝ) :
    gmrfPseudoLikelihood (latticeNbr2 5 5) θ x =
      Real.exp (gmrfNaturalParam 8 θ ⬝ᵥ gmrfSuffStat (latticeNbr2 5 5) x +
        gmrfLogPartition 25 8 θ) := by
  have hcard : ∀ p : ZMod 5 × ZMod 5, (latticeNbr2 5 5 p).card = 8 :=
    fun p ↦ latticeNbr2_card (by omega) (by omega) p
  have hdim : Fintype.card (ZMod 5 × ZMod 5) = 25 := by
    rw [Fintype.card_prod, ZMod.card]
  simpa [hdim] using gmrfPseudoLikelihood_eq_exp hvar hcard x

end LatticeNeighborhoods

end Papers.arxiv_2111_03905
