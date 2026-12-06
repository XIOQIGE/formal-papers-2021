module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Kraus, Annika Moucha, and Oliver
    Roth,
   "A sharp Bernstein-type inequality and application to the Carleson embedding theorem with
    matrix
   weights", arXiv:2110.10730 (v1), https://arxiv.org/abs/2110.10730v1. Original paper copyright (c)
   2021 Daniela Kraus, Annika Moucha, and Oliver Roth, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
    authors
   or copyright holders is implied. See README.md. -/
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

import Papers.arxiv_2110_10730.BernsteinInequality
import Papers.arxiv_2110_10730.MatrixBellman
/-!
# Matrix-Weighted Carleson Embedding Theorem with Sharp Constant $4 d^2$
This module formalizes Theorem A and its sharp constant improvement
$C(d) = 4 d^2$ (as well as the scalar $d = 1$ bound $A \le 4 B$) from Kraus, Moucha, and Roth
(`arXiv:2110.10730v1`), building on the Culiuc–Treil Bellman supermartingale method
(`Papers.arxiv_2110_10730.MatrixBellman`) and the sharp positive-ray Bernstein-type inequality
(`Papers.arxiv_2110_10730.BernsteinInequality`):
1. **Dyadic cube averages and the three Carleson conditions** (`namespace MeasureTheory`):
   defines `dyadicCubeAvg` ($\langle W \rangle_I$) and `dyadicCubeVecAvg` ($\langle f
    \rangle_I$) on
   `TauCeti.dyadicCube I.1 I.2`, and states the two weighted embedding conditions
   `HasMatrixCarlesonEmbedI`, `HasMatrixCarlesonEmbedII` and the dyadic testing condition
   `HasMatrixCarlesonTesting`.
2. **Equivalence `(i) ↔ (ii)` and forward testing `(ii) → (iii)`**:
   proves `hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII` with the exact same constant `A`
   via the $W^{1/2}$ substitution and the $\delta \to 0^+$ resolvent approximation
   `tendsto_weighted_resolvent_approx`, and deduces
   `HasMatrixCarlesonEmbedII.hasMatrixCarlesonTesting` with constant `B = A` by testing on cube
   indicators `Q_{I₀}.indicator (fun _ ↦ u)`.
3. **Backward embedding `(iii) → (i)` with sharp constant $4 d^2$**:
   combines the dyadic child partition, the Bellman supermartingale induction
   `Matrix.bellman_supermartingale_step_le`, the leaf Cauchy–Schwarz estimate
   `mul_re_inner_inv_add_smul_le_setIntegral_norm_sq`, the adjugate node polynomials
   `Matrix.bellmanNodePoly`, the sharp positive-ray Bernstein origin bound
   `Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound` at $n = 2 d$, and the $\varepsilon \to
    0^+$
   cube-average range convergence `tendsto_mul_inv_add_smul_cubeAvg` to prove
   `HasMatrixCarlesonTesting.hasMatrixCarlesonEmbedI` with constant `4 * d ^ 2 * B`.
4. **Main Theorem A, scalar $d = 1$ corollary, and `Fin 2` witness**:
   proves `carleson_embedding_matrix_weights` ($B_{\mathrm{best}} \le A_{\mathrm{best}} \le 4 d^2
   B_{\mathrm{best}} \le 4 e^2 d^2 B_{\mathrm{best}}$), `carleson_embedding_scalar_weight`
   ($B_{\mathrm{best}} \le A_{\mathrm{best}} \le 4 B_{\mathrm{best}}$), and the concrete `Fin 2`
   non-vacuity check `carleson_embedding_fin_two_witness`.
## Main declarations
- Dyadic cube averages and Carleson predicates: `MeasureTheory.dyadicCubeAvg`,
  `MeasureTheory.dyadicCubeAvg_def`, `MeasureTheory.dyadicCubeVecAvg`,
  `MeasureTheory.dyadicCubeVecAvg_def`, `MeasureTheory.HasMatrixCarlesonEmbedI`,
  `MeasureTheory.hasMatrixCarlesonEmbedI_iff`, `MeasureTheory.HasMatrixCarlesonEmbedII`,
  `MeasureTheory.hasMatrixCarlesonEmbedII_iff`, `MeasureTheory.HasMatrixCarlesonTesting`,
  `MeasureTheory.hasMatrixCarlesonTesting_iff`.
- Quantitative equivalence and constant transfers:
  `MeasureTheory.hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII`,
  `MeasureTheory.HasMatrixCarlesonEmbedII.hasMatrixCarlesonTesting`,
  `MeasureTheory.HasMatrixCarlesonTesting.hasMatrixCarlesonEmbedI`.
- Main theorems and non-vacuity check:
  `MeasureTheory.carleson_embedding_matrix_weights`,
  `MeasureTheory.carleson_embedding_scalar_weight`,
  `MeasureTheory.carleson_embedding_fin_two_witness`.
## Source correspondence
- `main.tex` (`arXiv:2110.10730v1`):
  - Theorem A (lines 337–348): `MeasureTheory.HasMatrixCarlesonEmbedI`,
    `MeasureTheory.HasMatrixCarlesonEmbedII`, `MeasureTheory.HasMatrixCarlesonTesting`,
    `MeasureTheory.carleson_embedding_matrix_weights`.
  - Sharp constant $C(d) = 4 d^2$ and scalar $d = 1$ optimal bound $A \le 4 B$ (lines 351–355):
    `MeasureTheory.HasMatrixCarlesonTesting.hasMatrixCarlesonEmbedI`,
    `MeasureTheory.carleson_embedding_scalar_weight`.

## Formalization Notes

- **Matrix-weight density (`main.tex:338`)**: Although `main.tex:338` refers to $W$ as a
  "$d \times d$ matrix--valued measure", Theorem A is titled "for matrix weights" and writes
  $\langle W^{1/2} f \rangle_I$ with Lebesgue measure $|I|$; matching Culiuc–Treil, $W$ is
  formalized as a measurable, pointwise positive semidefinite, dyadically locally integrable
  matrix-valued density $W : \mathbb{R}^\kappa \to M_d(\mathbb{C})$ with respect to Lebesgue
  measure.
- **Display typos and conventions (`main.tex:343–345`)**: In `HasMatrixCarlesonEmbedI`, the
  extraneous parenthesis in `\langle( W^{1/2} f \rangle_I` (`main.tex:343`) is read as
  $\langle W^{1/2} g \rangle_I$. In `HasMatrixCarlesonEmbedII`, the right-hand side is
  $A \|f\|_{L^2(W)}^2 = A \int \|W(x)^{1/2} f(x)\|^2\,dx$ (supplying the omitted `(W)` in
  `main.tex:344`). In `HasMatrixCarlesonTesting`, $I \subset I_0$ (`main.tex:345`) is
  formalized as non-strict dyadic containment $I \subseteq I_0$, matching the Bellman proof.
-/
public section
noncomputable section
namespace Papers.arxiv_2110_10730
open _root_.Matrix _root_.MeasureTheory _root_.Polynomial Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology
namespace MeasureTheory
/-! ### Section 1: Dyadic Cube Averages and Matrix Carleson Predicates -/
section Definitions
/-- Average of a complex matrix-valued weight `W` on the dyadic cube `TauCeti.dyadicCube I.1 I.2`
with respect to Lebesgue measure. -/
def dyadicCubeAvg {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ) (I : ℤ × (κ → ℤ)) :
    Matrix (Fin d) (Fin d) ℂ :=
  (volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹ • ∫ x in TauCeti.dyadicCube I.1 I.2, W x
/-- Unfolded formula for `dyadicCubeAvg`. -/
theorem dyadicCubeAvg_def {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ) (I : ℤ × (κ → ℤ)) :
    dyadicCubeAvg W I =
      (volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹ • ∫ x in TauCeti.dyadicCube I.1 I.2, W x := by
  rfl
/-- Average of a complex vector-valued function `f` on the dyadic cube `TauCeti.dyadicCube I.1
    I.2`
with respect to Lebesgue measure. -/
def dyadicCubeVecAvg {κ : Type*} [Fintype κ] {d : ℕ}
    (f : (κ → ℝ) → EuclideanSpace ℂ (Fin d)) (I : ℤ × (κ → ℤ)) :
    EuclideanSpace ℂ (Fin d) :=
  (volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹ • ∫ x in TauCeti.dyadicCube I.1 I.2, f x
/-- Unfolded formula for `dyadicCubeVecAvg`. -/
theorem dyadicCubeVecAvg_def {κ : Type*} [Fintype κ] {d : ℕ}
    (f : (κ → ℝ) → EuclideanSpace ℂ (Fin d)) (I : ℤ × (κ → ℤ)) :
    dyadicCubeVecAvg f I =
      (volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹ • ∫ x in TauCeti.dyadicCube I.1 I.2, f x := by
  rfl
/-- Condition `(i)` of the matrix Carleson embedding theorem (`arXiv:2110.10730v1`, Theorem A):
`0 ≤ A` and for every `g ∈ L²(ℝ^κ; ℂ^d)`, the dyadic Carleson series
`∑' I, |I| * ‖A_I^{1/2} ⟨W^{1/2} g⟩_I‖^2` is summable and bounded by `A * ∫ x, ‖g x‖^2`. -/
def HasMatrixCarlesonEmbedI {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ g : (κ → ℝ) → EuclideanSpace ℂ (Fin d), MemLp g 2 →
    Summable (fun I : ℤ × (κ → ℤ) ↦ volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2) ∧
    (∑' I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2) ≤
      A * ∫ x, ‖g x‖ ^ 2
/-- Characterization of `HasMatrixCarlesonEmbedI`. -/
@[grind =]
theorem hasMatrixCarlesonEmbedI_iff {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (A : ℝ) :
    HasMatrixCarlesonEmbedI W A_seq A ↔ 0 ≤ A ∧ ∀ g : (κ → ℝ) → EuclideanSpace ℂ (Fin d),
      MemLp g 2 → Summable (fun I : ℤ × (κ → ℤ) ↦ volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin
          (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2) ∧
      (∑' I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin
          (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2) ≤
        A * ∫ x, ‖g x‖ ^ 2 := by rfl
/-- Condition `(ii)` of the matrix Carleson embedding theorem (`arXiv:2110.10730v1`, Theorem A):
`0 ≤ A` and for every measurable `f : ℝ^κ → ℂ^d` with `x ↦ ‖W(x)^{1/2} f(x)‖^2` integrable,
the dyadic Carleson series `∑' I, |I| * ‖A_I^{1/2} ⟨W f⟩_I‖^2` is summable and bounded by
`A * ∫ x, ‖W(x)^{1/2} f(x)‖^2`. -/
def HasMatrixCarlesonEmbedII {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ f : (κ → ℝ) → EuclideanSpace ℂ (Fin d), AEStronglyMeasurable f volume →
    Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f x)‖ ^ 2) →
    Summable (fun I : ℤ × (κ → ℤ) ↦ volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f x)) I)‖ ^ 2) ∧
    (∑' I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f x)) I)‖ ^ 2) ≤
      A * ∫ x, ‖(CFC.sqrt (W x)).toEuclideanLin (f x)‖ ^ 2
/-- Characterization of `HasMatrixCarlesonEmbedII`. -/
@[grind =]
theorem hasMatrixCarlesonEmbedII_iff {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (A : ℝ) :
    HasMatrixCarlesonEmbedII W A_seq A ↔ 0 ≤ A ∧ ∀ f : (κ → ℝ) → EuclideanSpace ℂ (Fin d),
      AEStronglyMeasurable f volume →
      Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f x)‖ ^ 2) →
      Summable (fun I : ℤ × (κ → ℤ) ↦ volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin
          (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f x)) I)‖ ^ 2) ∧
      (∑' I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin
          (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f x)) I)‖ ^ 2) ≤
        A * ∫ x, ‖(CFC.sqrt (W x)).toEuclideanLin (f x)‖ ^ 2 := by rfl
/-- Condition `(iii)` (Carleson testing condition) of the matrix Carleson embedding theorem
(`arXiv:2110.10730v1`, Theorem A): `0 ≤ B` and for every dyadic cube `I₀`,
`|I₀|⁻¹ • ∑' I : {I // dyadicCube I.1 I.2 ⊆ dyadicCube I₀.1 I₀.2}, |I| • (⟨W⟩_I A_I ⟨W⟩_I)` is
summable and bounded in the Loewner order by `B • ⟨W⟩_{I₀}`. -/
def HasMatrixCarlesonTesting {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : {I : ℤ × (κ → ℤ) //
        TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube I₀.1 I₀.2} ↦
      (volume.real (TauCeti.dyadicCube I.1.1 I.1.2) : ℂ) •
        (dyadicCubeAvg W I.1 * A_seq I.1 * dyadicCubeAvg W I.1)) ∧
    ((volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℂ) •
      (∑' I : {I : ℤ × (κ → ℤ) // TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube I₀.1 I₀.2},
        (volume.real (TauCeti.dyadicCube I.1.1 I.1.2) : ℂ) •
          (dyadicCubeAvg W I.1 * A_seq I.1 * dyadicCubeAvg W I.1)) ≤
      (B : ℂ) • dyadicCubeAvg W I₀
/-- Characterization of `HasMatrixCarlesonTesting`. -/
@[grind =]
theorem hasMatrixCarlesonTesting_iff {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (B : ℝ) :
    HasMatrixCarlesonTesting W A_seq B ↔ 0 ≤ B ∧ ∀ I₀ : ℤ × (κ → ℤ),
      Summable (fun I : {I : ℤ × (κ → ℤ) //
          TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube I₀.1 I₀.2} ↦
        (volume.real (TauCeti.dyadicCube I.1.1 I.1.2) : ℂ) •
          (dyadicCubeAvg W I.1 * A_seq I.1 * dyadicCubeAvg W I.1)) ∧
      ((volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℂ) •
        (∑' I : {I : ℤ × (κ → ℤ) // TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube I₀.1 I₀.2},
          (volume.real (TauCeti.dyadicCube I.1.1 I.1.2) : ℂ) •
            (dyadicCubeAvg W I.1 * A_seq I.1 * dyadicCubeAvg W I.1)) ≤
        (B : ℂ) • dyadicCubeAvg W I₀ := by rfl
end Definitions
/-! ### Section 2: Equivalence `(i) ↔ (ii)` and Forward Testing `(ii) → (iii)` -/
section EquivalenceAndTesting
private lemma tendsto_finset_sum' {α ι : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter ℝ} (s : Finset ι) {f : ι → ℝ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma aestronglyMeasurable_cfcSqrt_apply {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    {f : α → EuclideanSpace ℂ (Fin d)} (hf_meas : AEStronglyMeasurable f τ) :
    AEStronglyMeasurable (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (f x)) τ := by
  have hcomp := (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
    |>.comp_aestronglyMeasurable
      ((measurable_cfcSqrt_matrix hW_meas).aestronglyMeasurable.prodMk hf_meas)
  exact hcomp
private lemma volume_real_dyadicCube_eq {κ : Type*} [Fintype κ] (I : ℤ × (κ → ℤ)) :
    volume.real (TauCeti.dyadicCube I.1 I.2) = ((2 : ℝ) ^ I.1) ^ Fintype.card κ := by
  rw [Measure.real, TauCeti.volume_dyadicCube, ENNReal.toReal_ofReal (by positivity)]
private lemma volume_real_dyadicCube_pos {κ : Type*} [Fintype κ] (I : ℤ × (κ → ℤ)) :
    0 < volume.real (TauCeti.dyadicCube I.1 I.2) := by rw [volume_real_dyadicCube_eq]; positivity
private lemma inner_hermitian_left {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪M.toEuclideanLin x, y⟫_ℂ = ⟪x, M.toEuclideanLin y⟫_ℂ := by
  conv_lhs =>
    rw [← hM.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
private lemma cfcSqrt_toEuclideanLin_sq_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℂ (Fin d)) :
    (CFC.sqrt M).toEuclideanLin ((CFC.sqrt M).toEuclideanLin v) = M.toEuclideanLin v := by
  conv_rhs => rw [← CFC.sqrt_mul_sqrt_self M hM.nonneg]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private lemma re_inner_cfcSqrt_norm_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (u : EuclideanSpace ℂ (Fin d)) :
    ‖(CFC.sqrt M).toEuclideanLin u‖ ^ 2 = (⟪u, M.toEuclideanLin u⟫_ℂ).re := by
  have hS_herm : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have h1 : ⟪(CFC.sqrt M).toEuclideanLin u, (CFC.sqrt M).toEuclideanLin u⟫_ℂ =
      ⟪u, M.toEuclideanLin u⟫_ℂ := by
    rw [inner_hermitian_left hS_herm u _, cfcSqrt_toEuclideanLin_sq_apply hM u]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ⟪u, M.toEuclideanLin u⟫_ℂ = ((‖(CFC.sqrt M).toEuclideanLin u‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast h1.symm
  rw [h2, Complex.ofReal_re]
private lemma norm_cfcSqrt_hermitian_mul_sq {d : ℕ} {W A : Matrix (Fin d) (Fin d) ℂ}
    (hW : W.IsHermitian) (hA : A.PosSemidef) (u : EuclideanSpace ℂ (Fin d)) :
    ‖(CFC.sqrt A).toEuclideanLin (W.toEuclideanLin u)‖ ^ 2 =
      (⟪u, (W * A * W).toEuclideanLin u⟫_ℂ).re := by
  rw [re_inner_cfcSqrt_norm_sq hA]
  have h1 : A.toEuclideanLin (W.toEuclideanLin u) = (A * W).toEuclideanLin u := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [h1, inner_hermitian_left hW u]; congr 2
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

/-- Quantitative equivalence of conditions `(i)` and `(ii)` in Theorem A (`arXiv:2110.10730v1`)
with the exact same constant `A`. -/
theorem hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (A : ℝ) :
    HasMatrixCarlesonEmbedI W A_seq A ↔ HasMatrixCarlesonEmbedII W A_seq A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hA0, hI⟩; refine ⟨hA0, fun f hf_meas hf_int ↦ ?_⟩
    obtain ⟨hsum_g, htsum_g⟩ := hI (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (f x))
      ((memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_cfcSqrt_apply hW_meas hf_meas)).mpr
        hf_int)
    have havg_eq : ∀ I, dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin
        ((CFC.sqrt (W x)).toEuclideanLin (f x))) I =
        dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f x)) I := fun I ↦ by
      simp only [dyadicCubeVecAvg_def, cfcSqrt_toEuclideanLin_sq_apply (hW_psd _)]
    simp_rw [havg_eq] at hsum_g htsum_g; exact ⟨hsum_g, htsum_g⟩
  · rintro ⟨hA0, hII⟩; refine ⟨hA0, fun g hg ↦ ?_⟩
    let term : ℤ × (κ → ℤ) → ℝ := fun I ↦ volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2
    have hterm_nn : ∀ I, 0 ≤ term I := fun I ↦
      mul_nonneg (volume_real_dyadicCube_pos I).le (sq_nonneg _)
    have hfin : ∀ S : Finset (ℤ × (κ → ℤ)), ∑ I ∈ S, term I ≤ A * ∫ x, ‖g x‖ ^ 2 := by
      intro S; let approx : ℝ → ℝ := fun δ ↦ ∑ I ∈ S, volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin
          ((W x + (δ : ℂ) • 1)⁻¹.toEuclideanLin ((CFC.sqrt (W x)).toEuclideanLin (g x)))) I)‖ ^ 2
      have happrox_le : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), approx δ ≤ A * ∫ x, ‖g x‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ; simp only [Set.mem_Ioi] at hδ
        obtain ⟨hf_int, hf_le⟩ :=
          integrable_norm_cfcSqrt_weightedResolvent_sq hW_meas hW_psd hg hδ
        obtain ⟨hsum_δ, htsum_δ⟩ :=
          hII _ (aestronglyMeasurable_weightedResolvent hW_meas hg δ) hf_int
        exact (hsum_δ.sum_le_tsum S fun I _ ↦
          mul_nonneg (volume_real_dyadicCube_pos I).le (sq_nonneg _)).trans
            (htsum_δ.trans (mul_le_mul_of_nonneg_left hf_le hA0))
      have hlim : Filter.Tendsto approx (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∑ I ∈ S, term I)) := by
        refine tendsto_finset_sum' S fun I _ ↦ ?_; have hlin_lim :=
          ((CFC.sqrt (A_seq I)).toEuclideanLin.toContinuousLinearMap.continuous.tendsto _).comp
            ((tendsto_weighted_resolvent_approx hW_meas hW_psd (hW_locInt I) hg).const_smul
              (volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹)
        exact (hlin_lim.norm.pow 2).const_mul _
      exact le_of_tendsto hlim happrox_le
    exact ⟨summable_of_sum_le hterm_nn hfin, Real.tsum_le_of_sum_le hterm_nn hfin⟩
private noncomputable def quadFormCLM {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (star v ⬝ᵥ M *ᵥ v).re
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun r M ↦ by
        have hsmul : (r • M) *ᵥ v = (r : ℂ) • (M *ᵥ v) := by
          ext i; simp [mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
        rw [RingHom.id_apply, hsmul, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl }
private lemma quadFormCLM_apply {d : ℕ} (v : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    quadFormCLM v M = (star v ⬝ᵥ M *ᵥ v).re := rfl
private lemma quadFormCLM_eq_re_inner {d : ℕ} (v : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    quadFormCLM v M = (⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ).re := by
  have heq : ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ = star v ⬝ᵥ M *ᵥ v := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [quadFormCLM_apply, heq]
private lemma quadFormCLM_coe_smul {d : ℕ} (v : Fin d → ℂ) (r : ℝ)
    (M : Matrix (Fin d) (Fin d) ℂ) : quadFormCLM v ((r : ℂ) • M) = r * quadFormCLM v M := by
  change quadFormCLM v (r • M) = r * quadFormCLM v M; rw [(quadFormCLM v).map_smul, smul_eq_mul]
private noncomputable def evalMatrixCLM {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.toEuclideanLin v, map_add' := fun _ _ ↦ by simp
      map_smul' := fun r M ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec] }
private lemma quadForm_single_add_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) (c : ℂ) :
    star (Pi.single i 1 + c • Pi.single j 1) ⬝ᵥ M *ᵥ (Pi.single i 1 + c • Pi.single j 1) =
      M i i + c * M i j + star c * M j i + star c * c * M j j := by
  have hsingle : ∀ a b : Fin d, star (Pi.single a (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b :=
    fun a b ↦ by simp [mulVec_single]
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsingle]
  ring
private lemma hermitian_entry_polarization {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (i j : Fin d) :
    (M i j).re = (1 / 4 : ℝ) * (quadFormCLM (Pi.single i 1 + Pi.single j 1) M -
        quadFormCLM (Pi.single i 1 - Pi.single j 1) M) ∧
      (M i j).im = (-1 / 4 : ℝ) * (quadFormCLM (Pi.single i 1 + Complex.I • Pi.single j 1) M -
        quadFormCLM (Pi.single i 1 - Complex.I • Pi.single j 1) M) := by
  have hji : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.eq j) i).symm
  refine ⟨?_, ?_⟩
  · have h1 := quadForm_single_add_smul M i j 1; have h2 := quadForm_single_add_smul M i j (-1)
    rw [one_smul] at h1; rw [neg_smul, one_smul, ← sub_eq_add_neg] at h2
    rw [quadFormCLM_apply, quadFormCLM_apply, h1, h2]
    simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, star_one, star_neg, hji, Complex.star_def, Complex.conj_re]; ring_nf
  · have h1 := quadForm_single_add_smul M i j Complex.I
    have h2 := quadForm_single_add_smul M i j (-Complex.I)
    rw [neg_smul, ← sub_eq_add_neg] at h2; rw [quadFormCLM_apply, quadFormCLM_apply, h1, h2]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, star_neg, hji, Complex.star_def, Complex.conj_I, Complex.conj_im]; ring_nf
private lemma summable_matrix_of_re_quadForm {ι : Type*} {d : ℕ}
    {M : ι → Matrix (Fin d) (Fin d) ℂ} (hHerm : ∀ k, (M k).IsHermitian)
    (hquad : ∀ v : Fin d → ℂ, Summable (fun k ↦ quadFormCLM v (M k))) : Summable M := by
  change Summable (fun k (i : Fin d) (j : Fin d) ↦ M k i j)
  rw [Pi.summable]; intro i; rw [Pi.summable]; intro j
  have hre : Summable (fun k ↦ (M k i j).re) := (((hquad (Pi.single i 1 + Pi.single j 1)).sub
      (hquad (Pi.single i 1 - Pi.single j 1))).mul_left (1 / 4 : ℝ)).congr fun k ↦
        (hermitian_entry_polarization (hHerm k) i j).1.symm
  have him : Summable (fun k ↦ (M k i j).im) :=
    (((hquad (Pi.single i 1 + Complex.I • Pi.single j 1)).sub
      (hquad (Pi.single i 1 - Complex.I • Pi.single j 1))).mul_left (-1 / 4 : ℝ)).congr fun k ↦
        (hermitian_entry_polarization (hHerm k) i j).2.symm
  exact ((Complex.ofRealCLM.summable hre).add
    ((Complex.ofRealCLM.summable him).mul_left Complex.I)).congr fun k ↦ by
      simp [mul_comm Complex.I]
private noncomputable def conjTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Aᴴ, map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul, Complex.conj_ofReal] }
private lemma isHermitian_tsum_of_isHermitian {ι : Type*} {d : ℕ}
    {M : ι → Matrix (Fin d) (Fin d) ℂ} (hSum : Summable M)
    (hHerm : ∀ k, (M k).IsHermitian) : (∑' k, M k).IsHermitian := by
  change conjTransposeCLM d (∑' k, M k) = ∑' k, M k
  rw [(conjTransposeCLM d).map_tsum hSum]; exact tsum_congr fun k ↦ (hHerm k).eq
private lemma isHermitian_coe_smul {d : ℕ} (r : ℝ) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) : ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
private lemma posSemidef_of_hermitian_quadForm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hHerm : M.IsHermitian) (hre : ∀ v : Fin d → ℂ, 0 ≤ quadFormCLM v M) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hcomplex : star v ⬝ᵥ M *ᵥ v = (((star v ⬝ᵥ M *ᵥ v).re : ℝ) : ℂ) :=
    Complex.ext rfl (hHerm.im_star_dotProduct_mulVec_self v)
  rw [hcomplex, ← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_nonneg]; exact hre v
private lemma posSemidef_tsum_of_posSemidef {ι : Type*} {d : ℕ}
    {M : ι → Matrix (Fin d) (Fin d) ℂ} (hSum : Summable M)
    (hPsd : ∀ k, (M k).PosSemidef) : (∑' k, M k).PosSemidef := by
  refine posSemidef_of_hermitian_quadForm
    (isHermitian_tsum_of_isHermitian hSum fun k ↦ (hPsd k).isHermitian) fun v ↦ ?_
  rw [(quadFormCLM v).map_tsum hSum]; exact tsum_nonneg fun k ↦ by
    have h := (hPsd k).re_dotProduct_nonneg v; rwa [RCLike.re_eq_complex_re] at h
private lemma posSemidef_coe_smul_matrix {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef :=
  hM.smul (RCLike.ofReal_nonneg.mpr hc)
private lemma posSemidef_hermitian_conj {d : ℕ} {W A : Matrix (Fin d) (Fin d) ℂ}
    (hW : W.IsHermitian) (hA : A.PosSemidef) : (W * A * W).PosSemidef := by
  have heq : W * A * W = Wᴴ * A * W := by rw [hW.eq]
  rw [heq]; exact hA.conjTranspose_mul_mul_same W
private lemma posSemidef_dyadicCubeAvg {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    (I : ℤ × (κ → ℤ)) : (dyadicCubeAvg W I).PosSemidef :=
  posSemidef_coe_smul_matrix (inv_nonneg.mpr (volume_real_dyadicCube_pos I).le)
    (posSemidef_setIntegral_matrix_complex (hW_locInt I) hW_psd)
private lemma posSemidef_dyadicAtom {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (I : ℤ × (κ → ℤ)) :
    ((volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) •
      (dyadicCubeAvg W I * A * dyadicCubeAvg W I)).PosSemidef :=
  posSemidef_coe_smul_matrix (volume_real_dyadicCube_pos I).le
    (posSemidef_hermitian_conj (posSemidef_dyadicCubeAvg hW_psd hW_locInt I).isHermitian hA)
private lemma le_tsum_of_posSemidef {ι : Type*} {d : ℕ}
    {M : ι → Matrix (Fin d) (Fin d) ℂ} (hSum : Summable M)
    (hPsd : ∀ k, (M k).PosSemidef) (k₀ : ι) : M k₀ ≤ ∑' k, M k := by
  rw [Matrix.le_iff]; refine posSemidef_of_hermitian_quadForm
    ((isHermitian_tsum_of_isHermitian hSum fun k ↦ (hPsd k).isHermitian).sub
      (hPsd k₀).isHermitian) fun v ↦ ?_; rw [map_sub, (quadFormCLM v).map_tsum hSum, sub_nonneg]
  exact ((quadFormCLM v).summable hSum).le_tsum k₀ fun k _ ↦ by
    have h := (hPsd k).re_dotProduct_nonneg v; rwa [RCLike.re_eq_complex_re] at h

/-- Forward testing implication `(ii) → (iii)` in Theorem A (`arXiv:2110.10730v1`)
with the exact same constant `B = A`. -/
theorem HasMatrixCarlesonEmbedII.hasMatrixCarlesonTesting {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    {A : ℝ} (hII : HasMatrixCarlesonEmbedII W A_seq A) :
    HasMatrixCarlesonTesting W A_seq A := by
  classical
  obtain ⟨hA0, hEmbed⟩ := hII; refine ⟨hA0, fun I₀ ↦ ?_⟩
  let Q₀ := TauCeti.dyadicCube I₀.1 I₀.2
  have hQ₀ : MeasurableSet Q₀ := TauCeti.measurableSet_dyadicCube I₀.1 I₀.2
  let SubI₀ := {I : ℤ × (κ → ℤ) // TauCeti.dyadicCube I.1 I.2 ⊆ Q₀}
  let M_term : SubI₀ → Matrix (Fin d) (Fin d) ℂ := fun I ↦
    (volume.real (TauCeti.dyadicCube I.1.1 I.1.2) : ℂ) •
      (dyadicCubeAvg W I.1 * A_seq I.1 * dyadicCubeAvg W I.1)
  have hM_psd : ∀ I : SubI₀, (M_term I).PosSemidef := fun I ↦
    posSemidef_dyadicAtom hW_psd hW_locInt (hA_psd I.1) I.1
  have hquad : ∀ v : Fin d → ℂ, Summable (fun I : SubI₀ ↦ quadFormCLM v (M_term I)) ∧
      ∑' I : SubI₀, quadFormCLM v (M_term I) ≤
        A * (volume.real Q₀ * quadFormCLM v (dyadicCubeAvg W I₀)) := by
    intro v; let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
    let f_u : (κ → ℝ) → EuclideanSpace ℂ (Fin d) := Q₀.indicator (fun _ ↦ u)
    have hpt : ∀ x, ‖(CFC.sqrt (W x)).toEuclideanLin (f_u x)‖ ^ 2 =
        Q₀.indicator (fun y ↦ quadFormCLM v (W y)) x := fun x ↦ by
      by_cases hx : x ∈ Q₀
      · simp only [f_u, hx, indicator_of_mem, re_inner_cfcSqrt_norm_sq (hW_psd x) u,
          quadFormCLM_eq_re_inner]; rfl
      · simp [f_u, hx]
    have hf_int : Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f_u x)‖ ^ 2) := by
      simp_rw [hpt]
      exact (integrable_indicator_iff hQ₀).mpr ((quadFormCLM v).integrable_comp (hW_locInt I₀))
    have hf_int_eq : ∫ x, ‖(CFC.sqrt (W x)).toEuclideanLin (f_u x)‖ ^ 2 =
        volume.real Q₀ * quadFormCLM v (dyadicCubeAvg W I₀) := by
      simp_rw [hpt]; rw [integral_indicator hQ₀, dyadicCubeAvg_def, map_smul, smul_eq_mul,
        mul_inv_cancel_left₀ (volume_real_dyadicCube_pos I₀).ne']
      exact (quadFormCLM v).integral_comp_comm (hW_locInt I₀)
    have hsub_term : ∀ I : SubI₀, quadFormCLM v (M_term I) =
        volume.real (TauCeti.dyadicCube I.1.1 I.1.2) * ‖(CFC.sqrt (A_seq I.1)).toEuclideanLin
            (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f_u x)) I.1)‖ ^ 2 := fun I ↦ by
      have havg_I : dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f_u x)) I.1 =
          (dyadicCubeAvg W I.1).toEuclideanLin u := by
        rw [dyadicCubeVecAvg_def, dyadicCubeAvg_def]
        have hint_eq : ∫ x in TauCeti.dyadicCube I.1.1 I.1.2, (W x).toEuclideanLin (f_u x) =
            ∫ x in TauCeti.dyadicCube I.1.1 I.1.2, (W x).toEuclideanLin u :=
          setIntegral_congr_fun (TauCeti.measurableSet_dyadicCube I.1.1 I.1.2) fun x hx ↦ by
            simp [f_u, I.2 hx]
        rw [hint_eq]; change (volume.real (TauCeti.dyadicCube I.1.1 I.1.2))⁻¹ •
          ∫ x in TauCeti.dyadicCube I.1.1 I.1.2, (evalMatrixCLM u) (W x) =
          (evalMatrixCLM u) ((volume.real (TauCeti.dyadicCube I.1.1 I.1.2))⁻¹ •
            ∫ x in TauCeti.dyadicCube I.1.1 I.1.2, W x)
        rw [(evalMatrixCLM u).map_smul]
        exact congrArg _ ((evalMatrixCLM u).integral_comp_comm (hW_locInt I.1))
      rw [havg_I, norm_cfcSqrt_hermitian_mul_sq
        (posSemidef_dyadicCubeAvg hW_psd hW_locInt I.1).isHermitian (hA_psd I.1) u,
        ← quadFormCLM_eq_re_inner, quadFormCLM_coe_smul]
    obtain ⟨hsum_all, htsum_all⟩ :=
      hEmbed f_u (measurable_const.indicator hQ₀).aestronglyMeasurable hf_int
    let g_all : ℤ × (κ → ℤ) → ℝ := fun I ↦ volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (W x).toEuclideanLin (f_u x)) I)‖ ^ 2
    have hle_pt : ∀ I, {I : ℤ × (κ → ℤ) | TauCeti.dyadicCube I.1 I.2 ⊆ Q₀}.indicator g_all I ≤
        g_all I := fun I ↦ by
      by_cases hI : TauCeti.dyadicCube I.1 I.2 ⊆ Q₀ <;>
        simp [hI, g_all, mul_nonneg (volume_real_dyadicCube_pos I).le (sq_nonneg _)]
    refine ⟨by simp_rw [hsub_term]; exact hsum_all.subtype _, ?_⟩
    simp_rw [hsub_term]; rw [← hf_int_eq]
    change (∑' x : ↑{I : ℤ × (κ → ℤ) | TauCeti.dyadicCube I.1 I.2 ⊆ Q₀}, g_all ↑x) ≤ _
    rw [tsum_subtype {I : ℤ × (κ → ℤ) | TauCeti.dyadicCube I.1 I.2 ⊆ Q₀} g_all]
    exact ((hsum_all.indicator _).tsum_le_tsum hle_pt hsum_all).trans htsum_all
  have hSum := summable_matrix_of_re_quadForm (fun I ↦ (hM_psd I).isHermitian) fun v ↦ (hquad v).1
  refine ⟨hSum, ?_⟩; rw [Matrix.le_iff]
  set LHS := ((volume.real Q₀)⁻¹ : ℂ) • ∑' I : SubI₀, M_term I
  set RHS := (A : ℂ) • dyadicCubeAvg W I₀
  have hLHS_herm : LHS.IsHermitian := by
    dsimp only [LHS]; rw [← Complex.ofReal_inv]; exact isHermitian_coe_smul _
      (isHermitian_tsum_of_isHermitian hSum fun I ↦ (hM_psd I).isHermitian)
  have hRHS_herm : RHS.IsHermitian :=
    isHermitian_coe_smul A (posSemidef_dyadicCubeAvg hW_psd hW_locInt I₀).isHermitian
  refine posSemidef_of_hermitian_quadForm (hRHS_herm.sub hLHS_herm) fun v ↦ ?_
  rw [map_sub, sub_nonneg]; have hLHS_q : quadFormCLM v LHS =
      (volume.real Q₀)⁻¹ * ∑' I : SubI₀, quadFormCLM v (M_term I) := by
    dsimp only [LHS]; rw [← Complex.ofReal_inv, quadFormCLM_coe_smul, (quadFormCLM v).map_tsum
    hSum]
  rw [hLHS_q, quadFormCLM_coe_smul v A _]
  have hQ₀_pos : 0 < volume.real Q₀ := volume_real_dyadicCube_pos I₀
  calc (volume.real Q₀)⁻¹ * ∑' I : SubI₀, quadFormCLM v (M_term I)
      ≤ (volume.real Q₀)⁻¹ * (A * (volume.real Q₀ * quadFormCLM v (dyadicCubeAvg W I₀))) :=
        mul_le_mul_of_nonneg_left (hquad v).2 (inv_nonneg.mpr hQ₀_pos.le)
    _ = A * quadFormCLM v (dyadicCubeAvg W I₀) := by
        rw [mul_left_comm (volume.real Q₀)⁻¹ A, ← mul_assoc (volume.real Q₀)⁻¹,
          inv_mul_cancel₀ hQ₀_pos.ne', one_mul]
end EquivalenceAndTesting

/-! ### Section 3: Dyadic Subtree Partition and Bellman Supermartingale Induction -/
section DyadicBellmanInduction

private abbrev Subcube {κ : Type*} (I₀ : ℤ × (κ → ℤ)) :=
  {I : ℤ × (κ → ℤ) // TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube I₀.1 I₀.2}
private noncomputable abbrev AtomTerm {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (I : ℤ × (κ → ℤ)) :
    Matrix (Fin d) (Fin d) ℂ :=
  (volume.real (TauCeti.dyadicCube I.1 I.2) : ℂ) • (dyadicCubeAvg W I * A_seq I * dyadicCubeAvg
    W I)
private def dyadicChildIdx {κ : Type*} (m₀ : κ → ℤ) (r : κ → Fin 2) : κ → ℤ :=
  fun i ↦ 2 * m₀ i + (r i : ℤ)
private lemma dyadicChild_subset {κ : Type*} (k : ℤ) (m₀ : κ → ℤ) (r : κ → Fin 2) :
    TauCeti.dyadicCube k (dyadicChildIdx m₀ r) ⊆ TauCeti.dyadicCube (k + 1) m₀ := by
  intro x hx; rw [TauCeti.mem_dyadicCube] at hx ⊢; ext i
  rw [TauCeti.dyadicIndex_add_one, hx]; simp only [dyadicChildIdx]; have hr := (r i).isLt; omega
private lemma dyadicCube_idx_eq_of_subset {κ : Type*} {k : ℤ} {m m' : κ → ℤ}
    (hsub : TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube k m') : m = m' := by
  by_contra hne; obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty k m; exact Set.disjoint_left.mp
    ((TauCeti.disjoint_dyadicCube (k := k) (m := m) (m' := m')).mpr hne) hy (hsub hy)
private lemma pairwiseDisjoint_dyadicChild {κ : Type*} (k : ℤ) (m₀ : κ → ℤ) :
    Set.PairwiseDisjoint (Set.univ : Set (κ → Fin 2))
      (fun r ↦ TauCeti.dyadicCube k (dyadicChildIdx m₀ r)) := by
  intro r _ r' _ hne; change Disjoint (TauCeti.dyadicCube k (dyadicChildIdx m₀ r))
    (TauCeti.dyadicCube k (dyadicChildIdx m₀ r'))
  rw [TauCeti.disjoint_dyadicCube]; intro heq; apply hne; ext i
  have hi := congrFun heq i; simp only [dyadicChildIdx] at hi
  have h0 := (r i).isLt; have h1 := (r' i).isLt; omega
private lemma biUnion_dyadicChild_eq {κ : Type*} (k : ℤ) (m₀ : κ → ℤ) :
    (⋃ r : κ → Fin 2, TauCeti.dyadicCube k (dyadicChildIdx m₀ r)) =
      TauCeti.dyadicCube (k + 1) m₀ := by
  ext x; simp only [Set.mem_iUnion, TauCeti.mem_dyadicCube]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨r, hr⟩; ext i; rw [TauCeti.dyadicIndex_add_one, hr]; simp only [dyadicChildIdx]
    have hri := (r i).isLt; omega
  · refine ⟨fun i ↦ ⟨(TauCeti.dyadicIndex k x i % 2).toNat, by omega⟩, ?_⟩
    ext i; have hi := congrFun hx i; rw [TauCeti.dyadicIndex_add_one] at hi; dsimp only at hi
    set z := TauCeti.dyadicIndex k x i; change z / 2 = m₀ i at hi
    have hmod0 : 0 ≤ z % 2 := Int.emod_nonneg _ (by omega); have hdiv := Int.mul_ediv_add_emod z 2
    simp only [dyadicChildIdx]; rw [Int.toNat_of_nonneg hmod0]; omega
private noncomputable def dyadicChildWeight {κ : Type*} [Fintype κ] : ℝ :=
  ((2 : ℝ)⁻¹) ^ Fintype.card κ
private lemma dyadicChildWeight_nonneg {κ : Type*} [Fintype κ] :
    0 ≤ dyadicChildWeight (κ := κ) := by dsimp only [dyadicChildWeight]; positivity
private lemma dyadicChildWeight_ne_zero {κ : Type*} [Fintype κ] :
    dyadicChildWeight (κ := κ) ≠ 0 := by dsimp only [dyadicChildWeight]; positivity
private lemma sum_dyadicChildWeight_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ∑ _r : κ → Fin 2, dyadicChildWeight (κ := κ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, dyadicChildWeight, ← mul_pow, mul_inv_cancel₀ two_ne_zero,
    one_pow]
private lemma volume_real_dyadicChild_eq {κ : Type*} [Fintype κ] (k : ℤ) (m₀ : κ → ℤ)
    (r : κ → Fin 2) : volume.real (TauCeti.dyadicCube k (dyadicChildIdx m₀ r)) =
      dyadicChildWeight (κ := κ) * volume.real (TauCeti.dyadicCube (k + 1) m₀) := by
  have hvol := TauCeti.volume_dyadicCube_add_one k (dyadicChildIdx m₀ r) m₀
  have hreal : volume.real (TauCeti.dyadicCube (k + 1) m₀) =
      (2 : ℝ) ^ Fintype.card κ * volume.real (TauCeti.dyadicCube k (dyadicChildIdx m₀ r)) := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, Measure.real]; norm_num
  rw [hreal, dyadicChildWeight, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow,
    one_mul]
private lemma setIntegral_dyadicCube_add_one_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (κ → ℝ) → E}
    (hf : ∀ I : ℤ × (κ → ℤ), IntegrableOn f (TauCeti.dyadicCube I.1 I.2))
    (k : ℤ) (m₀ : κ → ℤ) : ∫ x in TauCeti.dyadicCube (k + 1) m₀, f x =
      ∑ r : κ → Fin 2, ∫ x in TauCeti.dyadicCube k (dyadicChildIdx m₀ r), f x := by
  rw [← biUnion_dyadicChild_eq k m₀]
  simpa using integral_biUnion_finset Finset.univ
    (fun r _ ↦ TauCeti.measurableSet_dyadicCube k (dyadicChildIdx m₀ r))
    (by rw [Finset.coe_univ]; exact pairwiseDisjoint_dyadicChild k m₀)
    (fun r _ ↦ hf (k, dyadicChildIdx m₀ r))
private lemma dyadicCubeAvg_add_smul_eq_sum_children {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : ℕ} {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    (ε : ℝ) (k : ℤ) (m₀ : κ → ℤ) : ∑ r : κ → Fin 2, (dyadicChildWeight (κ := κ) : ℂ) •
        (dyadicCubeAvg W (k, dyadicChildIdx m₀ r) + (ε : ℂ) • 1) =
      dyadicCubeAvg W (k + 1, m₀) + (ε : ℂ) • 1 := by
  simp only [smul_add, Finset.sum_add_distrib]; congr 1
  · rw [dyadicCubeAvg_def, setIntegral_dyadicCube_add_one_eq_sum hW_locInt k m₀, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [dyadicCubeAvg_def]; ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
      volume_real_dyadicChild_eq k m₀ r, mul_inv]
    push_cast; field_simp [dyadicChildWeight_ne_zero (κ := κ)]
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_dyadicChildWeight_eq_one,
      Complex.ofReal_one, one_smul]
private lemma dyadicCubeVecAvg_eq_sum_children {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {F : (κ → ℝ) → EuclideanSpace ℂ (Fin d)}
    (hF_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn F (TauCeti.dyadicCube I.1 I.2))
    (k : ℤ) (m₀ : κ → ℤ) :
    ∑ r : κ → Fin 2, dyadicChildWeight (κ := κ) • dyadicCubeVecAvg F (k, dyadicChildIdx m₀ r) =
      dyadicCubeVecAvg F (k + 1, m₀) := by
  rw [dyadicCubeVecAvg_def, setIntegral_dyadicCube_add_one_eq_sum hF_locInt k m₀, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [dyadicCubeVecAvg_def, smul_smul]; rw [volume_real_dyadicChild_eq k m₀ r, mul_inv]
  congr 1; field_simp [dyadicChildWeight_ne_zero (κ := κ)]
private noncomputable def carlesonSubtreeMat {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ) (I₀ : ℤ × (κ → ℤ)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℂ) • ∑' I : Subcube I₀, AtomTerm W A'_seq I.1
private lemma carlesonSubtreeMat_posSemidef {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA'_psd : ∀ I, (A'_seq I).PosSemidef)
    {I₀ : ℤ × (κ → ℤ)} (hSumI : Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1)) :
    (carlesonSubtreeMat W A'_seq I₀).PosSemidef := by
  rw [carlesonSubtreeMat, ← Complex.ofReal_inv]
  exact posSemidef_coe_smul_matrix (inv_nonneg.mpr (volume_real_dyadicCube_pos I₀).le)
    (posSemidef_tsum_of_posSemidef hSumI fun J ↦
      posSemidef_dyadicAtom hW_psd hW_locInt (hA'_psd J.1) J.1)
private noncomputable def bellmanTerm {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ) (A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ)
    (F_vec : (κ → ℝ) → EuclideanSpace ℂ (Fin d)) (ε t : ℝ) (I : ℤ × (κ → ℤ)) : ℝ :=
  volume.real (TauCeti.dyadicCube I.1 I.2) *
    ‖(CFC.sqrt (A'_seq I)).toEuclideanLin ((dyadicCubeAvg W I).toEuclideanLin
      ((dyadicCubeAvg W I + (ε : ℂ) • 1 +
        (t : ℂ) • carlesonSubtreeMat W A'_seq I)⁻¹.toEuclideanLin
        (dyadicCubeVecAvg F_vec I)))‖ ^ 2
private noncomputable def bellmanLeafPot {κ : Type*} [Fintype κ] {d : ℕ}
    (W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ) (A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ)
    (F_vec : (κ → ℝ) → EuclideanSpace ℂ (Fin d)) (ε t : ℝ) (I : ℤ × (κ → ℤ)) : ℝ :=
  volume.real (TauCeti.dyadicCube I.1 I.2) * (⟪dyadicCubeVecAvg F_vec I,
      (dyadicCubeAvg W I + (ε : ℂ) • 1 + (t : ℂ) • carlesonSubtreeMat W A'_seq I)⁻¹.toEuclideanLin
        (dyadicCubeVecAvg F_vec I)⟫_ℂ).re
private lemma scale_le_of_dyadicCube_subset {κ : Type*} [Finite κ] [Nonempty κ]
    {j k : ℤ} {m m' : κ → ℤ} (hsub : TauCeti.dyadicCube j m ⊆ TauCeti.dyadicCube k m') :
    j ≤ k := by
  let _ := Fintype.ofFinite κ; have hvol := measure_mono (μ := volume) hsub
  rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have hcard : 1 ≤ Fintype.card κ := Fintype.card_pos; have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := by
    by_contra! hlt; have hlt' : ((2 : ℝ) ^ k) ^ Fintype.card κ < ((2 : ℝ) ^ j) ^ Fintype.card κ :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega); linarith
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
private noncomputable def subcubeChildEquiv {κ : Type*} [Fintype κ] [Nonempty κ]
    (k : ℤ) (m₀ : κ → ℤ) :
    Subcube (k + 1, m₀) ≃ Unit ⊕ Σ r : κ → Fin 2, Subcube (k, dyadicChildIdx m₀ r) where
  toFun I :=
    if htop : I.1.1 = k + 1 then Sum.inl ()
    else
      have hle : I.1.1 ≤ k := by have h := scale_le_of_dyadicCube_subset I.2; omega
      let x := (TauCeti.dyadicCube_nonempty I.1.1 I.1.2).some
      have hx := (TauCeti.dyadicCube_nonempty I.1.1 I.1.2).some_mem
      have hex_r : ∃ r : κ → Fin 2, x ∈ TauCeti.dyadicCube k (dyadicChildIdx m₀ r) :=
        Set.mem_iUnion.mp ((biUnion_dyadicChild_eq k m₀).symm ▸ I.2 hx)
      let r := Classical.choose hex_r
      have hsub_r : TauCeti.dyadicCube I.1.1 I.1.2 ⊆
          TauCeti.dyadicCube k (dyadicChildIdx m₀ r) := by
        have h1 := TauCeti.dyadicCube_subset_dyadicCube hle hx
        rwa [TauCeti.mem_dyadicCube.mp (Classical.choose_spec hex_r)] at h1
      Sum.inr ⟨r, ⟨I.1, hsub_r⟩⟩
  invFun s := match s with
    | Sum.inl () => ⟨(k + 1, m₀), Subset.rfl⟩
    | Sum.inr ⟨r, I⟩ => ⟨I.1, I.2.trans (dyadicChild_subset k m₀ r)⟩
  left_inv I := by
    rcases I with ⟨⟨j, m⟩, hI⟩; dsimp only; split_ifs with htop
    · subst htop; have hm := dyadicCube_idx_eq_of_subset hI; subst hm; rfl
    · rfl
  right_inv s := by
    rcases s with ⟨⟩ | ⟨r, ⟨I_val, hI_sub⟩⟩
    · simp
    · dsimp only; have hle : I_val.1 ≤ k := scale_le_of_dyadicCube_subset hI_sub
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      have hx := hI_sub (TauCeti.dyadicCube_nonempty I_val.1 I_val.2).some_mem
      have hex_r : ∃ r' : κ → Fin 2, (TauCeti.dyadicCube_nonempty I_val.1 I_val.2).some ∈
          TauCeti.dyadicCube k (dyadicChildIdx m₀ r') := ⟨r, hx⟩
      have hreq : Classical.choose hex_r = r := by
        by_contra hneq; exact Set.disjoint_left.mp
          (pairwiseDisjoint_dyadicChild k m₀ (Set.mem_univ _) (Set.mem_univ _) hneq)
          (Classical.choose_spec hex_r) hx
      refine congrArg Sum.inr (Sigma.ext hreq ?_); subst hreq; rfl
private lemma carlesonSubtreeMat_step {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {d
    : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} {A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ}
    (hSum : ∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1))
    (k : ℤ) (m₀ : κ → ℤ) :
    carlesonSubtreeMat W A'_seq (k + 1, m₀) - ∑ r : κ → Fin 2, (dyadicChildWeight (κ := κ) : ℂ) •
          carlesonSubtreeMat W A'_seq (k, dyadicChildIdx m₀ r) =
      dyadicCubeAvg W (k + 1, m₀) * A'_seq (k + 1, m₀) * dyadicCubeAvg W (k + 1, m₀) := by
  have hsum_eq : (∑' I : Subcube (k + 1, m₀), AtomTerm W A'_seq I.1) =
      AtomTerm W A'_seq (k + 1, m₀) +
        ∑ r : κ → Fin 2, ∑' I : Subcube (k, dyadicChildIdx m₀ r), AtomTerm W A'_seq I.1 := by
    generalize he : subcubeChildEquiv k m₀ = e
    let g : Subcube (k + 1, m₀) → Matrix (Fin d) (Fin d) ℂ := fun I ↦ AtomTerm W A'_seq I.1
    rw [← e.symm.tsum_eq g]
    have hsum_e : Summable (g ∘ e.symm) := (hSum (k + 1, m₀)).comp_injective e.symm.injective
    have hsum_inr : Summable (fun p : Σ r : κ → Fin 2, Subcube (k, dyadicChildIdx m₀ r) ↦
        AtomTerm W A'_seq (Sigma.snd p).1) :=
      (hsum_e.comp_injective Sum.inr_injective).congr fun p ↦ by simp [g, ← he, subcubeChildEquiv]
    change ∑' c, (g ∘ e.symm) c = _
    rw [Summable.tsum_sum (hsum_e.comp_injective Sum.inl_injective)
      (hsum_e.comp_injective Sum.inr_injective), tsum_fintype, Finset.univ_unique,
      Finset.sum_singleton]
    have h1 : (g ∘ e.symm) (Sum.inl ()) = AtomTerm W A'_seq (k + 1, m₀) := by
      simp [g, ← he, subcubeChildEquiv]
    have h2 : (∑' p : Σ r : κ → Fin 2, Subcube (k, dyadicChildIdx m₀ r),
        (g ∘ e.symm) (Sum.inr p)) = ∑' p : Σ r : κ → Fin 2, Subcube (k, dyadicChildIdx m₀ r),
        AtomTerm W A'_seq (Sigma.snd p).1 :=
      tsum_congr fun p ↦ by simp [g, ← he, subcubeChildEquiv]
    rw [h1, h2, hsum_inr.tsum_sigma' fun r ↦ hSum (k, dyadicChildIdx m₀ r), tsum_fintype]
  rw [carlesonSubtreeMat, hsum_eq, smul_add]
  have htop_term : ((volume.real (TauCeti.dyadicCube (k + 1) m₀))⁻¹ : ℂ) •
      AtomTerm W A'_seq (k + 1, m₀) =
      dyadicCubeAvg W (k + 1, m₀) * A'_seq (k + 1, m₀) * dyadicCubeAvg W (k + 1, m₀) := by
    rw [smul_smul, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (volume_real_dyadicCube_pos (k + 1, m₀)).ne'), one_smul]
  have hchild_sum : ((volume.real (TauCeti.dyadicCube (k + 1) m₀))⁻¹ : ℂ) •
      (∑ r : κ → Fin 2, ∑' I : Subcube (k, dyadicChildIdx m₀ r), AtomTerm W A'_seq I.1) =
      ∑ r : κ → Fin 2, (dyadicChildWeight (κ := κ) : ℂ) •
        carlesonSubtreeMat W A'_seq (k, dyadicChildIdx m₀ r) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [carlesonSubtreeMat, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      volume_real_dyadicChild_eq k m₀ r, mul_inv]; congr 1; congr 1
    field_simp [dyadicChildWeight_ne_zero (κ := κ)]
  rw [htop_term, hchild_sum, add_sub_cancel_right]
private lemma bellman_node_step_bound {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {d : ℕ} {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA'_psd : ∀ I, (A'_seq I).PosSemidef)
    (hSum : ∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1))
    {F_vec : (κ → ℝ) → EuclideanSpace ℂ (Fin d)}
    (hF_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn F_vec (TauCeti.dyadicCube I.1 I.2))
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (k : ℤ) (m₀ : κ → ℤ) :
    t * bellmanTerm W A'_seq F_vec ε t (k + 1, m₀) +
        bellmanLeafPot W A'_seq F_vec ε t (k + 1, m₀) ≤
      ∑ r : κ → Fin 2, bellmanLeafPot W A'_seq F_vec ε t (k, dyadicChildIdx m₀ r) := by
  have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)
  have hM_psd : ∀ I, (carlesonSubtreeMat W A'_seq I).PosSemidef := fun I ↦
    carlesonSubtreeMat_posSemidef hW_psd hW_locInt hA'_psd (hSum I)
  have hstep := Matrix.bellman_supermartingale_step_le
    (s := Finset.univ) (θ := fun _ : κ → Fin 2 ↦ dyadicChildWeight (κ := κ))
    (fun _ _ ↦ dyadicChildWeight_nonneg) sum_dyadicChildWeight_eq_one
    (posSemidef_dyadicCubeAvg hW_psd hW_locInt (k + 1, m₀)) (hA'_psd (k + 1, m₀))
    (hε_pd.posSemidef_add (posSemidef_dyadicCubeAvg hW_psd hW_locInt (k + 1, m₀)))
    (fun r _ ↦ hε_pd.posSemidef_add
      (posSemidef_dyadicCubeAvg hW_psd hW_locInt (k, dyadicChildIdx m₀ r)))
    (dyadicCubeAvg_add_smul_eq_sum_children hW_locInt ε k m₀)
    (hM_psd (k + 1, m₀)) (fun r _ ↦ hM_psd (k, dyadicChildIdx m₀ r))
    (carlesonSubtreeMat_step hSum k m₀)
    (dyadicCubeVecAvg_eq_sum_children hF_locInt k m₀).symm ht
  have hmul := mul_le_mul_of_nonneg_left hstep (volume_real_dyadicCube_pos (k + 1, m₀)).le
  rw [mul_left_comm] at hmul; have hpot_sum : volume.real (TauCeti.dyadicCube (k + 1) m₀) *
      (∑ r : κ → Fin 2, dyadicChildWeight (κ := κ) *
        (⟪dyadicCubeVecAvg F_vec (k, dyadicChildIdx m₀ r),
          (dyadicCubeAvg W (k, dyadicChildIdx m₀ r) + (ε : ℂ) • 1 +
            (t : ℂ) • carlesonSubtreeMat W A'_seq (k, dyadicChildIdx m₀ r))⁻¹.toEuclideanLin
            (dyadicCubeVecAvg F_vec (k, dyadicChildIdx m₀ r))⟫_ℂ).re) =
      ∑ r : κ → Fin 2, bellmanLeafPot W A'_seq F_vec ε t (k, dyadicChildIdx m₀ r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hvol_r := volume_real_dyadicChild_eq k m₀ r; dsimp only [bellmanLeafPot]
    rw [← mul_assoc, mul_comm (volume.real (TauCeti.dyadicCube (k + 1) m₀)), ← hvol_r]
  dsimp only [bellmanTerm, bellmanLeafPot] at hmul hpot_sum ⊢; linarith
private lemma bellman_dyadic_subtree_bound {κ : Type*} [Fintype κ] [Nonempty κ]
    {d : ℕ} {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA'_psd : ∀ I, (A'_seq I).PosSemidef)
    (hSum : ∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1))
    {g : (κ → ℝ) → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2)
    {ε : ℝ} (hε : 0 < ε) (𝒯 : Finset (ℤ × (κ → ℤ))) (k_base : ℤ) (n : ℕ) :
    ∀ (m₀ : κ → ℤ) (sub : Finset (ℤ × (κ → ℤ))),
      (∀ I, I ∈ sub ↔ I ∈ 𝒯 ∧ k_base ≤ I.1 ∧ I.1 ≤ k_base + n ∧
        TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube (k_base + n) m₀) →
      ∀ {t : ℝ}, 0 ≤ t → let J₀ : ℤ × (κ → ℤ) := (k_base + n, m₀)
        let F_vec := fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)
        t * (∑ I ∈ sub, bellmanTerm W A'_seq F_vec ε t I) +
          bellmanLeafPot W A'_seq F_vec ε t J₀ ≤ ∫ x in TauCeti.dyadicCube J₀.1 J₀.2, ‖g x‖ ^ 2 :=
    by
  classical
  have hM_psd : ∀ I, (carlesonSubtreeMat W A'_seq I).PosSemidef := fun I ↦
    carlesonSubtreeMat_posSemidef hW_psd hW_locInt hA'_psd (hSum I)
  have hF_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x))
        (TauCeti.dyadicCube I.1 I.2) := fun I ↦
    integrableOn_cfcSqrt_toEuclideanLin hW_meas hW_psd (hW_locInt I) hg
  have hleaf_bd : ∀ (I : ℤ × (κ → ℤ)) {t : ℝ}, 0 ≤ t →
      bellmanLeafPot W A'_seq (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) ε t I ≤
        ∫ x in TauCeti.dyadicCube I.1 I.2, ‖g x‖ ^ 2 := fun I {t} ht ↦ by
    have h := (mul_re_inner_inv_add_smul_le_setIntegral_norm_sq hW_meas hW_psd
      (TauCeti.measurableSet_dyadicCube I.1 I.2) (volume_real_dyadicCube_pos I)
      (hW_locInt I) hg hε (hM_psd I) ht).2; rwa [← dyadicCubeAvg_def, ← dyadicCubeVecAvg_def] at h
  have hsq_int_split : ∀ (k : ℤ) (m₀ : κ → ℤ), ∫ x in TauCeti.dyadicCube (k + 1) m₀, ‖g x‖ ^ 2 =
        ∑ r : κ → Fin 2, ∫ x in TauCeti.dyadicCube k (dyadicChildIdx m₀ r), ‖g x‖ ^ 2 :=
    fun k m₀ ↦ setIntegral_dyadicCube_add_one_eq_sum
      (fun I ↦ (hg.integrable_norm_pow (by norm_num)).integrableOn) k m₀
  induction n with
  | zero =>
    intro m₀ sub hsub t ht J₀ F_vec; have hJ₀_eq : J₀ = (k_base, m₀) := by simp [J₀]
    have hsub_cases : sub = ∅ ∨ sub = {J₀} := by
      by_cases hmem : J₀ ∈ 𝒯
      · right; ext I; rw [hsub I, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ by subst h; exact ⟨hmem, by simp [J₀], by simp [J₀], by simp [J₀]⟩⟩
        rintro ⟨_, hk1, hk2, hcube⟩; rcases I with ⟨j, m⟩; dsimp only at hk1 hk2 hcube
        have hj : j = k_base := by omega
        subst hj; simp only [Nat.cast_zero, add_zero] at hcube
        have hm := dyadicCube_idx_eq_of_subset hcube; subst hm; exact hJ₀_eq.symm
      · left; ext I; rw [hsub I]; simp only [Finset.notMem_empty, iff_false, not_and]
        intro hI hk1 hk2 hcube; rcases I with ⟨j, m⟩; dsimp only at hk1 hk2 hcube
        have hj : j = k_base := by omega
        subst hj; simp only [Nat.cast_zero, add_zero] at hcube
        have hm := dyadicCube_idx_eq_of_subset hcube; subst hm; exact hmem (by simpa [J₀] using hI)
    rcases hsub_cases with hemp | hsing
    · rw [hemp, Finset.sum_empty, mul_zero, zero_add]; exact hleaf_bd J₀ ht
    · rw [hsing, Finset.sum_singleton, hJ₀_eq]
      have hstep := bellman_node_step_bound hW_psd hW_locInt hA'_psd hSum hF_locInt hε ht
        (k_base - 1) m₀
      rw [sub_add_cancel] at hstep
      have hchild : ∑ r : κ → Fin 2,
          bellmanLeafPot W A'_seq F_vec ε t (k_base - 1, dyadicChildIdx m₀ r) ≤
            ∫ x in TauCeti.dyadicCube k_base m₀, ‖g x‖ ^ 2 := by
        have hint := hsq_int_split (k_base - 1) m₀; rw [sub_add_cancel] at hint; rw [hint]
        exact Finset.sum_le_sum fun r _ ↦ hleaf_bd (k_base - 1, dyadicChildIdx m₀ r) ht
      exact hstep.trans hchild
  | succ n ih =>
    intro m₀ sub hsub t ht J₀ F_vec
    have hk_eq : k_base + ↑(n + 1) = (k_base + n) + 1 := by push_cast; ring
    have hJ₀_eq : J₀ = ((k_base + n) + 1, m₀) := by simp only [J₀, hk_eq]
    have hstep := bellman_node_step_bound hW_psd hW_locInt hA'_psd hSum hF_locInt hε ht
      (k_base + n) m₀
    let sub_child : (κ → Fin 2) → Finset (ℤ × (κ → ℤ)) := fun r ↦
      𝒯.filter (fun I ↦ k_base ≤ I.1 ∧ I.1 ≤ k_base + n ∧
        TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube (k_base + n) (dyadicChildIdx m₀ r))
    have hsub_disj : (↑(Finset.univ : Finset (κ → Fin 2)) : Set (κ → Fin 2)).PairwiseDisjoint
        sub_child := by
      intro r _ r' _ hne; rw [Function.onFun, Finset.disjoint_left]; intro I hIr hIr'
      simp only [sub_child, Finset.mem_filter] at hIr hIr'
      obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty I.1 I.2; exact Set.disjoint_left.mp
        (pairwiseDisjoint_dyadicChild (k_base + n) m₀ (Set.mem_univ _) (Set.mem_univ _) hne)
        (hIr.2.2.2 hy) (hIr'.2.2.2 hy)
    have hsub_erase : sub.erase J₀ = Finset.univ.biUnion sub_child := by
      ext I; rw [Finset.mem_erase, hsub I]
      simp only [sub_child, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and, hJ₀_eq, hk_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨hne, hI, hk1, hk2, hsubI⟩
        have hlt : I.1 ≤ k_base + n := by
          by_contra! hgt; have heq1 : I.1 = (k_base + n) + 1 := by omega
          apply hne; rcases I with ⟨j, m⟩; dsimp only at heq1 hsubI; subst heq1
          congr 1; exact dyadicCube_idx_eq_of_subset hsubI
        obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty I.1 I.2
        have hy_par : y ∈ ⋃ r : κ → Fin 2,
            TauCeti.dyadicCube (k_base + n) (dyadicChildIdx m₀ r) :=
          (biUnion_dyadicChild_eq (k_base + n) m₀).symm ▸ hsubI hy
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy_par; refine ⟨r, hI, hk1, hlt, ?_⟩
        have h1 := TauCeti.dyadicCube_subset_dyadicCube hlt hy
        rwa [TauCeti.mem_dyadicCube.mp hr] at h1
      · rintro ⟨r, hI, hk1, hk2, hsubI⟩
        refine ⟨?_, hI, hk1, by omega, hsubI.trans (dyadicChild_subset (k_base + n) m₀ r)⟩
        intro heq; rw [heq] at hk2; dsimp only at hk2; omega
    have hih_sum : t * (∑ I ∈ sub.erase J₀, bellmanTerm W A'_seq F_vec ε t I) +
          ∑ r : κ → Fin 2, bellmanLeafPot W A'_seq F_vec ε t (k_base + n, dyadicChildIdx m₀ r) ≤
        ∫ x in TauCeti.dyadicCube ((k_base + n) + 1) m₀, ‖g x‖ ^ 2 := by
      rw [hsub_erase, Finset.sum_biUnion hsub_disj, Finset.mul_sum, ← Finset.sum_add_distrib,
        hsq_int_split (k_base + n) m₀]
      exact Finset.sum_le_sum fun r _ ↦
        ih (dyadicChildIdx m₀ r) (sub_child r) (fun I ↦ by simp [sub_child]) ht
    rw [hJ₀_eq]; by_cases hmem : J₀ ∈ sub
    · rw [← Finset.add_sum_erase sub _ hmem, mul_add]; rw [hJ₀_eq] at hmem hih_sum ⊢; linarith
    · rw [Finset.erase_eq_of_notMem hmem] at hih_sum
      have hdrop : 0 ≤ t * bellmanTerm W A'_seq F_vec ε t ((k_base + n) + 1, m₀) := by
        dsimp only [bellmanTerm]; positivity
      linarith
private lemma bellman_finset_dyadic_bound {κ : Type*} [Fintype κ] [Nonempty κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA'_psd : ∀ I, (A'_seq I).PosSemidef)
    (hSum : ∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1))
    {g : (κ → ℝ) → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2)
    {ε : ℝ} (hε : 0 < ε) (𝒯 : Finset (ℤ × (κ → ℤ))) {t : ℝ} (ht : 0 ≤ t) :
    let F_vec := fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)
    t * (∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε t I) ≤ ∫ x, ‖g x‖ ^ 2 := by
  classical
  intro F_vec; by_cases h𝒯 : 𝒯.Nonempty
  · let k_min := 𝒯.inf' h𝒯 (fun I ↦ I.1); let k_max := 𝒯.sup' h𝒯 (fun I ↦ I.1)
    obtain ⟨T_top, hT_sub, hT_disj, hT_cov⟩ :=
      TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset
        (T := (𝒯 : Set (ℤ × (κ → ℤ)))) (N := k_max)
        (fun I hI ↦ Finset.le_sup' (fun J : ℤ × (κ → ℤ) ↦ J.1) hI)
    let topFin := 𝒯.filter (fun I ↦ I ∈ T_top)
    have htop_disj : (topFin : Set (ℤ × (κ → ℤ))).PairwiseDisjoint
        (fun I ↦ TauCeti.dyadicCube I.1 I.2) := fun I hI J hJ hne ↦ by
      simp only [topFin, Finset.coe_filter, Set.mem_ofPred_eq] at hI hJ
      exact hT_disj hI.2 hJ.2 hne
    let bucket := fun I₀ : ℤ × (κ → ℤ) ↦
      𝒯.filter (fun I ↦ TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube I₀.1 I₀.2)
    have hbucket_disj : (topFin : Set (ℤ × (κ → ℤ))).PairwiseDisjoint bucket := by
      intro I₀ hI₀ J₀ hJ₀ hne; rw [Function.onFun, Finset.disjoint_left]; intro I hI1 hI2
      simp only [bucket, Finset.mem_filter] at hI1 hI2
      obtain ⟨y, hy⟩ := TauCeti.dyadicCube_nonempty I.1 I.2
      exact Set.disjoint_left.mp (htop_disj hI₀ hJ₀ hne) (hI1.2 hy) (hI2.2 hy)
    have h𝒯_eq : 𝒯 = topFin.biUnion bucket := by
      ext I; simp only [Finset.mem_biUnion, bucket, topFin, Finset.mem_filter]
      refine ⟨fun hI ↦ ?_, fun ⟨_, _, hI, _⟩ ↦ hI⟩; obtain ⟨I₀, hI₀_mem, hI₀_sub⟩ := hT_cov I hI
      exact ⟨I₀, ⟨hT_sub hI₀_mem, hI₀_mem⟩, hI, hI₀_sub⟩
    have htop_bound : ∀ I₀ ∈ topFin, t * (∑ I ∈ bucket I₀, bellmanTerm W A'_seq F_vec ε t I) ≤
        ∫ x in TauCeti.dyadicCube I₀.1 I₀.2, ‖g x‖ ^ 2 := by
      intro I₀ hI₀; simp only [topFin, Finset.mem_filter] at hI₀
      have hk_lo : k_min ≤ I₀.1 := Finset.inf'_le (fun J : ℤ × (κ → ℤ) ↦ J.1) hI₀.1
      let n : ℕ := (I₀.1 - k_min).toNat; have hn_eq : k_min + (n : ℤ) = I₀.1 := by omega
      have hJ₀_eq : (k_min + (n : ℤ), I₀.2) = I₀ := by ext <;> simp [hn_eq]
      have hbucket_h : ∀ I, I ∈ bucket I₀ ↔ I ∈ 𝒯 ∧ k_min ≤ I.1 ∧ I.1 ≤ k_min + (n : ℤ) ∧
            TauCeti.dyadicCube I.1 I.2 ⊆ TauCeti.dyadicCube (k_min + (n : ℤ)) I₀.2 := by
        intro I; simp only [bucket, hn_eq, Finset.mem_filter]
        exact ⟨fun ⟨hI, hsub⟩ ↦ ⟨hI, Finset.inf'_le (fun J : ℤ × (κ → ℤ) ↦ J.1) hI,
          scale_le_of_dyadicCube_subset hsub, hsub⟩, fun ⟨hI, _, _, hsub⟩ ↦ ⟨hI, hsub⟩⟩
      have htree := bellman_dyadic_subtree_bound hW_meas hW_psd hW_locInt hA'_psd hSum hg hε
        𝒯 k_min n I₀.2 (bucket I₀) hbucket_h ht; dsimp only at htree; rw [hJ₀_eq] at htree
      have hY_pd : (dyadicCubeAvg W I₀ + (ε : ℂ) • 1 +
          (t : ℂ) • carlesonSubtreeMat W A'_seq I₀).PosDef :=
        ((Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)).posSemidef_add
          (posSemidef_dyadicCubeAvg hW_psd hW_locInt I₀)).add_posSemidef
          (posSemidef_coe_smul_matrix ht
            (carlesonSubtreeMat_posSemidef hW_psd hW_locInt hA'_psd (hSum I₀)))
      have hquad_nn : 0 ≤ bellmanLeafPot W A'_seq F_vec ε t I₀ := by
        dsimp only [bellmanLeafPot]; refine mul_nonneg (volume_real_dyadicCube_pos I₀).le ?_
        rw [← quadFormCLM_eq_re_inner, quadFormCLM_apply]
        have h := hY_pd.inv.posSemidef.re_dotProduct_nonneg (dyadicCubeVecAvg F_vec I₀).ofLp
        rwa [RCLike.re_eq_complex_re] at h
      have htree' : t * ∑ I ∈ bucket I₀, bellmanTerm W A'_seq F_vec ε t I +
          bellmanLeafPot W A'_seq F_vec ε t I₀ ≤
          ∫ x in TauCeti.dyadicCube I₀.1 I₀.2, ‖g x‖ ^ 2 := by simpa [hn_eq] using htree
      linarith
    calc t * (∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε t I)
        = ∑ I₀ ∈ topFin, t * (∑ I ∈ bucket I₀, bellmanTerm W A'_seq F_vec ε t I) := by
          rw [h𝒯_eq, Finset.sum_biUnion hbucket_disj, Finset.mul_sum]
      _ ≤ ∑ I₀ ∈ topFin, ∫ x in TauCeti.dyadicCube I₀.1 I₀.2, ‖g x‖ ^ 2 :=
          Finset.sum_le_sum htop_bound
      _ = ∫ x in ⋃ I₀ ∈ topFin, TauCeti.dyadicCube I₀.1 I₀.2, ‖g x‖ ^ 2 := by
          symm; exact integral_biUnion_finset topFin
            (fun I₀ _ ↦ TauCeti.measurableSet_dyadicCube I₀.1 I₀.2) htop_disj
            (fun I₀ _ ↦ (hg.integrable_norm_pow (by norm_num)).integrableOn)
      _ ≤ ∫ x, ‖g x‖ ^ 2 := setIntegral_le_integral (hg.integrable_norm_pow (by norm_num))
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at h𝒯; rw [h𝒯, Finset.sum_empty, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
end DyadicBellmanInduction
/-! ### Section 4: Backward Embedding `(iii) → (i)` with $4 d^2$, Main Theorem A, and Witness -/
section MainTheorem
private lemma cfcSqrt_coe_smul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (v : EuclideanSpace ℂ (Fin d)) :
    ‖(CFC.sqrt (((c : ℝ) : ℂ) • A)).toEuclideanLin v‖ ^ 2 =
      c * ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 := by
  rw [re_inner_cfcSqrt_norm_sq (posSemidef_coe_smul_matrix hc hA) v, re_inner_cfcSqrt_norm_sq hA v]
  have hsmul : (((c : ℝ) : ℂ) • A).toEuclideanLin v = (c : ℂ) • A.toEuclideanLin v := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
  rw [hsmul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
private lemma rescaled_testing_props {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    {B : ℝ} (hB_pos : 0 < B) (hTest : HasMatrixCarlesonTesting W A_seq B) :
    let A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ := fun I ↦ ((B⁻¹ : ℝ) : ℂ) • A_seq I
    (∀ I, (A'_seq I).PosSemidef) ∧
    (∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1)) ∧
    (∀ I₀ : ℤ × (κ → ℤ), (carlesonSubtreeMat W A'_seq I₀).PosSemidef) ∧
    (∀ I₀ : ℤ × (κ → ℤ), carlesonSubtreeMat W A'_seq I₀ ≤ dyadicCubeAvg W I₀) := by
  intro A'_seq; obtain ⟨_, hTestI⟩ := hTest; have hA'_psd : ∀ I, (A'_seq I).PosSemidef :=
    fun I ↦ posSemidef_coe_smul_matrix (inv_nonneg.mpr hB_pos.le) (hA_psd I)
  have hcongr : ∀ I₀, (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1) =
      fun I ↦ ((B⁻¹ : ℝ) : ℂ) • AtomTerm W A_seq I.1 := fun I₀ ↦ by
    ext I; simp only [A'_seq, AtomTerm, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm ((B⁻¹ : ℝ) : ℂ)]
  have hSum' : ∀ I₀, Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1) := fun I₀ ↦ by
    rw [hcongr I₀]; exact (hTestI I₀).1.const_smul ((B⁻¹ : ℝ) : ℂ)
  refine ⟨hA'_psd, hSum',
    fun I₀ ↦ carlesonSubtreeMat_posSemidef hW_psd hW_locInt hA'_psd (hSum' I₀), fun I₀ ↦ ?_⟩
  obtain ⟨hSumI, hLeI⟩ := hTestI I₀
  rw [carlesonSubtreeMat, hcongr I₀, hSumI.tsum_const_smul, smul_comm]
  have hscale : ((B⁻¹ : ℝ) : ℂ) • (((volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℂ) •
      ∑' I : Subcube I₀, AtomTerm W A_seq I.1) ≤
      ((B⁻¹ : ℝ) : ℂ) • ((B : ℂ) • dyadicCubeAvg W I₀) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact posSemidef_coe_smul_matrix (inv_nonneg.mpr hB_pos.le) (Matrix.le_iff.mp hLeI)
  have hcancel : ((B⁻¹ : ℝ) : ℂ) • ((B : ℂ) • dyadicCubeAvg W I₀) = dyadicCubeAvg W I₀ := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hB_pos.ne', Complex.ofReal_one, one_smul]
  rwa [hcancel] at hscale
private lemma bellman_finset_dyadic_bound_all {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA'_psd : ∀ I, (A'_seq I).PosSemidef)
    (hSum : ∀ I₀ : ℤ × (κ → ℤ), Summable (fun I : Subcube I₀ ↦ AtomTerm W A'_seq I.1))
    {g : (κ → ℝ) → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2)
    {ε : ℝ} (hε : 0 < ε) (𝒯 : Finset (ℤ × (κ → ℤ))) {t : ℝ} (ht : 0 ≤ t) :
    let F_vec := fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)
    t * (∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε t I) ≤ ∫ x, ‖g x‖ ^ 2 := by
  intro F_vec; rcases isEmpty_or_nonempty κ with hemp_κ | hne_κ
  · have : IsEmpty κ := hemp_κ
    let I₀ : ℤ × (κ → ℤ) := (0, fun i ↦ IsEmpty.elim ‹IsEmpty κ› i)
    have hcube_univ : ∀ I : ℤ × (κ → ℤ), TauCeti.dyadicCube I.1 I.2 = Set.univ := fun I ↦ by
      ext x; simp
    have hvol_one : ∀ I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) = 1 :=
      fun I ↦ by rw [volume_real_dyadicCube_eq]; simp
    have havg_eq : ∀ I, dyadicCubeAvg W I = dyadicCubeAvg W I₀ :=
      fun I ↦ by simp [dyadicCubeAvg_def]
    have hfavg_eq : ∀ I, dyadicCubeVecAvg F_vec I = dyadicCubeVecAvg F_vec I₀ :=
      fun I ↦ by simp [dyadicCubeVecAvg_def]
    have hM_all : ∀ I, carlesonSubtreeMat W A'_seq I =
        ∑' J : ℤ × (κ → ℤ), dyadicCubeAvg W I₀ * A'_seq J * dyadicCubeAvg W I₀ := fun I ↦ by
      simp only [carlesonSubtreeMat, AtomTerm, hvol_one, Complex.ofReal_one, inv_one, one_smul]
      have huniv : ∀ J : ℤ × (κ → ℤ), TauCeti.dyadicCube J.1 J.2 ⊆ TauCeti.dyadicCube I.1 I.2 :=
        fun J ↦ by simp
      rw [((Equiv.subtypeUnivEquiv huniv).symm.tsum_eq
        (fun J : Subcube I ↦ dyadicCubeAvg W J.1 * A'_seq J.1 * dyadicCubeAvg W J.1)).symm]
      exact tsum_congr fun J ↦ by simp [havg_eq J]
    have hM_eq : ∀ I, carlesonSubtreeMat W A'_seq I = carlesonSubtreeMat W A'_seq I₀ :=
      fun I ↦ by rw [hM_all I, hM_all I₀]
    let f_emb : 𝒯 → Subcube I₀ := fun I ↦ ⟨I.1, by simp⟩
    have hf_inj : Function.Injective f_emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hsum_le_M : ∑ I ∈ 𝒯, (dyadicCubeAvg W I₀ * A'_seq I * dyadicCubeAvg W I₀) ≤
        carlesonSubtreeMat W A'_seq I₀ := by
      have heq_sum : ∑ I ∈ 𝒯, (dyadicCubeAvg W I₀ * A'_seq I * dyadicCubeAvg W I₀) =
          ∑ J ∈ (Finset.univ : Finset 𝒯).map ⟨f_emb, hf_inj⟩, AtomTerm W A'_seq J.1 := by
        rw [Finset.sum_map, ← Finset.sum_coe_sort]; refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp only [Function.Embedding.coeFn_mk, f_emb, AtomTerm, hvol_one, Complex.ofReal_one,
          one_smul, havg_eq]
      rw [heq_sum, carlesonSubtreeMat, hvol_one I₀, Complex.ofReal_one, inv_one, one_smul,
        Matrix.le_iff]; have hPsdJ : ∀ J : Subcube I₀, (AtomTerm W A'_seq J.1).PosSemidef :=
        fun J ↦ posSemidef_dyadicAtom hW_psd hW_locInt (hA'_psd J.1) J.1
      have hP_herm : (∑ J ∈ (Finset.univ : Finset 𝒯).map ⟨f_emb, hf_inj⟩,
          AtomTerm W A'_seq J.1).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun J _ ↦ (hPsdJ J).isHermitian.eq
      refine posSemidef_of_hermitian_quadForm
        ((isHermitian_tsum_of_isHermitian (hSum I₀) fun J ↦ (hPsdJ J).isHermitian).sub hP_herm)
        fun v ↦ ?_; rw [map_sub, (quadFormCLM v).map_tsum (hSum I₀), map_sum, sub_nonneg]
      exact ((quadFormCLM v).summable (hSum I₀)).sum_le_tsum _ fun J _ ↦ by
        have h := (hPsdJ J).re_dotProduct_nonneg v; rwa [RCLike.re_eq_complex_re] at h
    set Y := dyadicCubeAvg W I₀ + (ε : ℂ) • 1 + (t : ℂ) • carlesonSubtreeMat W A'_seq I₀
    set u := Y⁻¹.toEuclideanLin (dyadicCubeVecAvg F_vec I₀)
    have hW_herm := (posSemidef_dyadicCubeAvg hW_psd hW_locInt I₀).isHermitian
    have hM_psd := carlesonSubtreeMat_posSemidef hW_psd hW_locInt hA'_psd (hSum I₀)
    have hsum_q : ∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε t I =
        (⟪u, (∑ I ∈ 𝒯, dyadicCubeAvg W I₀ * A'_seq I * dyadicCubeAvg W I₀).toEuclideanLin
          u⟫_ℂ).re := by
      dsimp only [bellmanTerm]; simp_rw [hvol_one, one_mul, havg_eq, hfavg_eq, hM_eq]
      rw [Finset.sum_congr rfl fun I _ ↦ norm_cfcSqrt_hermitian_mul_sq hW_herm (hA'_psd I) u,
        ← Complex.re_sum, ← inner_sum]
      congr 2; refine PiLp.ext fun i ↦ ?_; simp [Matrix.toLpLin_apply]
    have hle_M : (⟪u, (∑ I ∈ 𝒯, dyadicCubeAvg W I₀ * A'_seq I * dyadicCubeAvg W I₀).toEuclideanLin
        u⟫_ℂ).re ≤ (⟪u, (carlesonSubtreeMat W A'_seq I₀).toEuclideanLin u⟫_ℂ).re := by
      have hdiff := (Matrix.le_iff.mp hsum_le_M).re_dotProduct_nonneg u.ofLp
      rw [RCLike.re_eq_complex_re, ← quadFormCLM_apply, quadFormCLM_eq_re_inner,
        map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re] at hdiff; linarith
    have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε); have hY_pd : Y.PosDef :=
      (hε_pd.posSemidef_add (posSemidef_dyadicCubeAvg hW_psd hW_locInt I₀)).add_posSemidef
        (posSemidef_coe_smul_matrix ht hM_psd)
    have hYu : Y.toEuclideanLin u = dyadicCubeVecAvg F_vec I₀ := by
      have hmul : Y * Y⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hY_pd.isUnit)
      have hcomp : Y.toEuclideanLin u = (Y * Y⁻¹).toEuclideanLin (dyadicCubeVecAvg F_vec I₀) := by
        simp only [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hcomp, hmul]; refine PiLp.ext fun i ↦ ?_; simp
    have htM_le_Y : t * (⟪u, (carlesonSubtreeMat W A'_seq I₀).toEuclideanLin u⟫_ℂ).re ≤
        (⟪dyadicCubeVecAvg F_vec I₀, u⟫_ℂ).re := by
      have hWε_nn : 0 ≤ (⟪u, (dyadicCubeAvg W I₀ + (ε : ℂ) • 1).toEuclideanLin u⟫_ℂ).re := by
        have h := (hε_pd.posSemidef_add
          (posSemidef_dyadicCubeAvg hW_psd hW_locInt I₀)).posSemidef.re_dotProduct_nonneg u.ofLp
        rwa [RCLike.re_eq_complex_re, ← quadFormCLM_apply, quadFormCLM_eq_re_inner] at h
      have hsplit : (⟪u, Y.toEuclideanLin u⟫_ℂ).re =
          (⟪u, (dyadicCubeAvg W I₀ + (ε : ℂ) • 1).toEuclideanLin u⟫_ℂ).re +
            t * (⟪u, (carlesonSubtreeMat W A'_seq I₀).toEuclideanLin u⟫_ℂ).re := by
        have hY_eq : Y.toEuclideanLin u = (dyadicCubeAvg W I₀ + (ε : ℂ) • 1).toEuclideanLin u +
            (t : ℂ) • (carlesonSubtreeMat W A'_seq I₀).toEuclideanLin u := by
          refine PiLp.ext fun i ↦ ?_; simp [Y, Matrix.toLpLin_apply, Matrix.smul_mulVec]
        rw [hY_eq, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hYu, ← inner_conj_symm u, Complex.conj_re] at hsplit; linarith
    have hleaf := (mul_re_inner_inv_add_smul_le_setIntegral_norm_sq hW_meas hW_psd
      (TauCeti.measurableSet_dyadicCube I₀.1 I₀.2) (volume_real_dyadicCube_pos I₀)
      (hW_locInt I₀) hg hε hM_psd ht).2
    rw [← dyadicCubeAvg_def, ← dyadicCubeVecAvg_def, hvol_one I₀, one_mul, hcube_univ I₀,
      Measure.restrict_univ] at hleaf
    rw [hsum_q]; exact (mul_le_mul_of_nonneg_left hle_M ht).trans (htM_le_Y.trans hleaf)
  · have : Nonempty κ := hne_κ
    exact bellman_finset_dyadic_bound hW_meas hW_psd hW_locInt hA'_psd hSum hg hε 𝒯 ht
private lemma hasMatrixCarlesonEmbedI_of_testing_zero {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    (hTest : HasMatrixCarlesonTesting W A_seq 0) : HasMatrixCarlesonEmbedI W A_seq 0 := by
  obtain ⟨_, hTestI⟩ := hTest; refine ⟨le_rfl, fun g hg ↦ ?_⟩
  let F_vec : (κ → ℝ) → EuclideanSpace ℂ (Fin d) := fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)
  have hzero : ∀ I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I)‖ ^ 2 = 0 := by
    intro I; obtain ⟨hSumI, hLeI⟩ := hTestI I; rw [Complex.ofReal_zero, zero_smul] at hLeI
    have hdiag_le := le_tsum_of_posSemidef hSumI
      (fun J ↦ posSemidef_dyadicAtom hW_psd hW_locInt (hA_psd J.1) J.1)
      (⟨I, Subset.rfl⟩ : Subcube I)
    have hWAW_le : dyadicCubeAvg W I * A_seq I * dyadicCubeAvg W I ≤ 0 := by
      have hscale : ((volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹ : ℂ) • AtomTerm W A_seq I ≤
          ((volume.real (TauCeti.dyadicCube I.1 I.2))⁻¹ : ℂ) •
            ∑' J : Subcube I, AtomTerm W A_seq J.1 := by
        rw [Matrix.le_iff, ← smul_sub, ← Complex.ofReal_inv]
        exact posSemidef_coe_smul_matrix (inv_nonneg.mpr (volume_real_dyadicCube_pos I).le)
          (Matrix.le_iff.mp hdiag_le)
      rw [smul_smul, inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (volume_real_dyadicCube_pos I).ne'), one_smul] at hscale
      exact hscale.trans hLeI
    have hWAW_zero : dyadicCubeAvg W I * A_seq I * dyadicCubeAvg W I = 0 :=
      le_antisymm hWAW_le (Matrix.nonneg_iff_posSemidef.mpr
        (posSemidef_hermitian_conj (posSemidef_dyadicCubeAvg hW_psd hW_locInt I).isHermitian
          (hA_psd I)))
    have hlim_zero :=
      ((CFC.sqrt (A_seq I)).toEuclideanLin.toContinuousLinearMap.continuous.tendsto _).comp
        (tendsto_mul_inv_add_smul_cubeAvg hW_meas hW_psd
          (volume_real_dyadicCube_pos I) (hW_locInt I) hg)
    rw [← dyadicCubeAvg_def, ← dyadicCubeVecAvg_def] at hlim_zero
    have hev_zero : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (CFC.sqrt (A_seq I)).toEuclideanLin ((dyadicCubeAvg W I).toEuclideanLin
          ((dyadicCubeAvg W I + (ε : ℂ) • 1)⁻¹.toEuclideanLin (dyadicCubeVecAvg F_vec I))) = 0
    := by
      refine Filter.Eventually.of_forall fun ε ↦ ?_
      set u := (dyadicCubeAvg W I + (ε : ℂ) • 1)⁻¹.toEuclideanLin (dyadicCubeVecAvg F_vec I)
      have hsq0 :
          ‖(CFC.sqrt (A_seq I)).toEuclideanLin ((dyadicCubeAvg W I).toEuclideanLin u)‖ ^ 2 = 0 := by
        rw [norm_cfcSqrt_hermitian_mul_sq
          (posSemidef_dyadicCubeAvg hW_psd hW_locInt I).isHermitian (hA_psd I) u, hWAW_zero]; simp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hvec0 := tendsto_nhds_unique hlim_zero
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
    change (CFC.sqrt (A_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I) = 0 at hvec0
    simp [hvec0]
  simp only [F_vec] at hzero
  simp only [hzero, summable_zero (α := ℝ), tsum_zero, zero_mul, le_refl, and_self]
private lemma finset_bound_of_testing_pos {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    {B : ℝ} (hB_pos : 0 < B) (hTest : HasMatrixCarlesonTesting W A_seq B)
    {g : (κ → ℝ) → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2) (𝒯 : Finset (ℤ × (κ → ℤ))) :
    ∑ I ∈ 𝒯, volume.real (TauCeti.dyadicCube I.1 I.2) * ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2 ≤
      4 * (d : ℝ) ^ 2 * B * ∫ x, ‖g x‖ ^ 2 := by
  let F_vec : (κ → ℝ) → EuclideanSpace ℂ (Fin d) := fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)
  let C_g : ℝ := ∫ x, ‖g x‖ ^ 2; have hCg_nn : 0 ≤ C_g := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hCg_nn with hCg0 | hCg_pos
  · have hg_ae : g =ᵐ[volume] 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hg.integrable_norm_pow (by norm_num))).mp hCg0.symm
      filter_upwards [hae] with x hx; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hzero : ∀ I, volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I)‖ ^ 2 = 0 := fun I ↦ by
      have hF_ae : F_vec =ᵐ[volume] 0 := hg_ae.mono fun x hx ↦ by simp [F_vec, hx]
      rw [dyadicCubeVecAvg_def, integral_congr_ae hF_ae.restrict]; simp
    simp only [F_vec, hzero, Finset.sum_const_zero]; exact mul_nonneg (by positivity) hCg_nn
  obtain ⟨hA'_psd, hSum', hM_psd, hM_le_W⟩ :=
    rescaled_testing_props hW_psd hW_locInt hA_psd hB_pos hTest
  let A'_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ := fun I ↦ ((B⁻¹ : ℝ) : ℂ) • A_seq I
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε 0 I ≤ 4 * (d : ℝ) ^ 2 * C_g := by
    intro ε hε; have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)
    have hWε_pd : ∀ I, (dyadicCubeAvg W I + (ε : ℂ) • 1).PosDef :=
      fun I ↦ hε_pd.posSemidef_add (posSemidef_dyadicCubeAvg hW_psd hW_locInt I)
    have hMWε : ∀ I, carlesonSubtreeMat W A'_seq I ≤ dyadicCubeAvg W I + (ε : ℂ) • 1 :=
      fun I ↦ (hM_le_W I).trans (le_add_of_nonneg_right
        (Matrix.nonneg_iff_posSemidef.mpr hε_pd.posSemidef))
    let P_ε : ℂ[X] := ∑ I ∈ 𝒯, ((volume.real (TauCeti.dyadicCube I.1 I.2) / C_g : ℝ) : ℂ) •
      Matrix.bellmanNodePoly (A'_seq I) (dyadicCubeAvg W I)
        (dyadicCubeAvg W I + (ε : ℂ) • 1) (carlesonSubtreeMat W A'_seq I)
        (dyadicCubeVecAvg F_vec I)
    have hP_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ P_ε.eval (s : ℂ) := fun s hs ↦ by
      dsimp only [P_ε]; rw [eval_finsetSum]; refine Finset.sum_nonneg fun I _ ↦ ?_
      rw [eval_smul, smul_eq_mul]; exact mul_nonneg (RCLike.ofReal_nonneg.mpr
        (div_nonneg (volume_real_dyadicCube_pos I).le hCg_pos.le))
        (Matrix.eval_bellmanNodePoly_nonneg _ _ _ _ _ s)
    have hP_bd : ∀ s : ℝ, 0 < s → ‖P_ε.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ (2 * d) := by
      intro s hs; dsimp only [P_ε]; rw [eval_finsetSum]
      have htree := bellman_finset_dyadic_bound_all hW_meas hW_psd hW_locInt hA'_psd hSum'
        hg hε 𝒯 hs.le; dsimp only at htree
      calc ‖∑ I ∈ 𝒯, (((volume.real (TauCeti.dyadicCube I.1 I.2) / C_g : ℝ) : ℂ) •
            Matrix.bellmanNodePoly (A'_seq I) (dyadicCubeAvg W I)
              (dyadicCubeAvg W I + (ε : ℂ) • 1) (carlesonSubtreeMat W A'_seq I)
              (dyadicCubeVecAvg F_vec I)).eval (s : ℂ)‖
          ≤ ∑ I ∈ 𝒯, ‖(((volume.real (TauCeti.dyadicCube I.1 I.2) / C_g : ℝ) : ℂ) •
              Matrix.bellmanNodePoly (A'_seq I) (dyadicCubeAvg W I)
                (dyadicCubeAvg W I + (ε : ℂ) • 1) (carlesonSubtreeMat W A'_seq I)
                (dyadicCubeVecAvg F_vec I)).eval (s : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ I ∈ 𝒯, (volume.real (TauCeti.dyadicCube I.1 I.2) / C_g) *
              ((1 + s) ^ (2 * d) * ‖(CFC.sqrt (A'_seq I)).toEuclideanLin
                ((dyadicCubeAvg W I).toEuclideanLin ((dyadicCubeAvg W I + (ε : ℂ) • 1 +
                  (s : ℂ) • carlesonSubtreeMat W A'_seq I)⁻¹.toEuclideanLin
                  (dyadicCubeVecAvg F_vec I)))‖ ^ 2) := by
            refine Finset.sum_le_sum fun I _ ↦ ?_
            rw [eval_smul, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (volume_real_dyadicCube_pos I).le hCg_pos.le)]
            exact mul_le_mul_of_nonneg_left
              (Matrix.norm_eval_bellmanNodePoly_le _ _ (hWε_pd I) (hM_psd I) (hMWε I) _ hs.le)
              (div_nonneg (volume_real_dyadicCube_pos I).le hCg_pos.le)
        _ = ((1 + s) ^ (2 * d) / (s * C_g)) * (s * ∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε s I) :=
    by
            dsimp only [bellmanTerm]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ ↦ ?_; field_simp [hs.ne', hCg_pos.ne']
        _ ≤ ((1 + s) ^ (2 * d) / (s * C_g)) * C_g := mul_le_mul_of_nonneg_left htree (by
    positivity)
        _ = s⁻¹ * (1 + s) ^ (2 * d) := by field_simp [hs.ne', hCg_pos.ne']
    have hP0 := Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound hP_nn hP_bd
    have hP0_eq : ‖P_ε.eval 0‖ = (∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε 0 I) / C_g := by
      have heval : P_ε.eval 0 = (((∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε 0 I) / C_g : ℝ) : ℂ) :=
    by
        dsimp only [P_ε, bellmanTerm]
        rw [eval_finsetSum, Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [eval_smul, smul_eq_mul, Matrix.eval_zero_bellmanNodePoly _ _ (hWε_pd I) _ _,
          Complex.ofReal_div, Complex.ofReal_mul]
        simp only [Complex.ofReal_zero, zero_smul, add_zero]; ring
      have hsum_nn : 0 ≤ (∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε 0 I) / C_g :=
        div_nonneg (Finset.sum_nonneg fun I _ ↦
          mul_nonneg (volume_real_dyadicCube_pos I).le (sq_nonneg _)) hCg_pos.le
      rw [heval, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    rw [hP0_eq, div_le_iff₀ hCg_pos] at hP0
    have hd_sq : ((2 * d : ℕ) : ℝ) ^ 2 = 4 * (d : ℝ) ^ 2 := by push_cast; ring
    rwa [hd_sq] at hP0
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ ∑ I ∈ 𝒯, bellmanTerm W A'_seq F_vec ε 0 I)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∑ I ∈ 𝒯, volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A'_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I)‖ ^ 2)) := by
    refine tendsto_finset_sum' 𝒯 fun I _ ↦ ?_
    dsimp only [bellmanTerm]; simp only [Complex.ofReal_zero, zero_smul, add_zero]
    have hlin := ((CFC.sqrt (A'_seq I)).toEuclideanLin.toContinuousLinearMap.continuous.tendsto
      _).comp (tendsto_mul_inv_add_smul_cubeAvg hW_meas hW_psd
        (volume_real_dyadicCube_pos I) (hW_locInt I) hg); exact (hlin.norm.pow 2).const_mul _
  have hle_Cg := le_of_tendsto hlim
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hε_bound ε hε)
  have hscale_B : ∑ I ∈ 𝒯, volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I)‖ ^ 2 =
      B * ∑ I ∈ 𝒯, volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A'_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_; dsimp only [A'_seq]
    rw [cfcSqrt_coe_smul_norm_sq (inv_nonneg.mpr hB_pos.le) (hA_psd I),
      ← mul_assoc, mul_comm B, mul_assoc (volume.real (TauCeti.dyadicCube I.1 I.2)),
      ← mul_assoc B, mul_inv_cancel₀ hB_pos.ne', one_mul]
  rw [hscale_B]; calc B * ∑ I ∈ 𝒯, volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A'_seq I)).toEuclideanLin (dyadicCubeVecAvg F_vec I)‖ ^ 2
      ≤ B * (4 * (d : ℝ) ^ 2 * C_g) := mul_le_mul_of_nonneg_left hle_Cg hB_pos.le
    _ = 4 * (d : ℝ) ^ 2 * B * C_g := by ring

/-- Backward Carleson embedding implication `(iii) → (i)` in Theorem A (`arXiv:2110.10730v1`)
with the sharp constant `C(d) = 4 * d ^ 2` (lines 351–355). -/
theorem HasMatrixCarlesonTesting.hasMatrixCarlesonEmbedI {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    {B : ℝ} (hTest : HasMatrixCarlesonTesting W A_seq B) :
    HasMatrixCarlesonEmbedI W A_seq (4 * (d : ℝ) ^ 2 * B) := by
  obtain ⟨hB0, hTestI⟩ := hTest
  rcases Nat.eq_zero_or_pos d with rfl | _
  · refine ⟨by positivity, fun g _ ↦ ?_⟩
    have hzero : ∀ I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin
          (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2 = 0 :=
      fun I ↦ by
        have hsub : Subsingleton (EuclideanSpace ℂ (Fin 0)) := inferInstance
        simp [Subsingleton.elim ((CFC.sqrt (A_seq I)).toEuclideanLin _) 0]
    simp only [hzero, summable_zero (α := ℝ), tsum_zero, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, le_refl, and_self]
  rcases eq_or_lt_of_le hB0 with rfl | hB_pos
  · simpa using hasMatrixCarlesonEmbedI_of_testing_zero hW_meas hW_psd hW_locInt hA_psd
      ⟨le_rfl, hTestI⟩
  refine ⟨by positivity, fun g hg ↦ ?_⟩
  have hterm_nn : ∀ I : ℤ × (κ → ℤ), 0 ≤ volume.real (TauCeti.dyadicCube I.1 I.2) *
      ‖(CFC.sqrt (A_seq I)).toEuclideanLin
        (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2 :=
    fun I ↦ mul_nonneg (volume_real_dyadicCube_pos I).le (sq_nonneg _)
  have hfin := finset_bound_of_testing_pos hW_meas hW_psd hW_locInt hA_psd hB_pos ⟨hB0, hTestI⟩ hg
  exact ⟨summable_of_sum_le hterm_nn hfin, Real.tsum_le_of_sum_le hterm_nn hfin⟩
private lemma hasMatrixCarlesonEmbedI_sInf {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ}
    (hne : {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A}.Nonempty) :
    HasMatrixCarlesonEmbedI W A_seq (sInf {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A}) := by
  have hne' := hne; obtain ⟨A₀, hA₀⟩ := hne'
  refine ⟨le_csInf hne fun _ hA ↦ hA.1, fun g hg ↦ ⟨(hA₀.2 g hg).1, ?_⟩⟩
  have hle_all : ∀ A ∈ {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A},
      (∑' I : ℤ × (κ → ℤ), volume.real (TauCeti.dyadicCube I.1 I.2) *
        ‖(CFC.sqrt (A_seq I)).toEuclideanLin
          (dyadicCubeVecAvg (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) I)‖ ^ 2) ≤
        A * ∫ x, ‖g x‖ ^ 2 := fun _ hA ↦ (hA.2 g hg).2
  have hg_nn : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · have h0 := hle_all A₀ hA₀; rw [← hg0, mul_zero] at h0 ⊢; exact h0
  · rw [← div_le_iff₀ hg_pos]
    exact le_csInf hne fun A hA ↦ (div_le_iff₀ hg_pos).mpr (hle_all A hA)
private lemma hasMatrixCarlesonTesting_sInf {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    (hne : {B : ℝ | HasMatrixCarlesonTesting W A_seq B}.Nonempty) :
    HasMatrixCarlesonTesting W A_seq (sInf {B : ℝ | HasMatrixCarlesonTesting W A_seq B}) := by
  have hne' := hne; obtain ⟨B₀, hB₀⟩ := hne'
  refine ⟨le_csInf hne fun _ hB ↦ hB.1, fun I₀ ↦ ⟨(hB₀.2 I₀).1, ?_⟩⟩; rw [Matrix.le_iff]
  set LHS := ((volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℂ) •
    ∑' I : Subcube I₀, AtomTerm W A_seq I.1; have hLHS_herm : LHS.IsHermitian := by
    dsimp only [LHS]; rw [← Complex.ofReal_inv]
    exact isHermitian_coe_smul _ (isHermitian_tsum_of_isHermitian (hB₀.2 I₀).1 fun I ↦
      (posSemidef_dyadicAtom hW_psd hW_locInt (hA_psd I.1) I.1).isHermitian)
  have hW_psd_I₀ := posSemidef_dyadicCubeAvg hW_psd hW_locInt I₀
  refine posSemidef_of_hermitian_quadForm
    ((isHermitian_coe_smul _ hW_psd_I₀.isHermitian).sub hLHS_herm) fun v ↦ ?_
  rw [map_sub, sub_nonneg, quadFormCLM_coe_smul]
  have hW_nn : 0 ≤ quadFormCLM v (dyadicCubeAvg W I₀) := by
    have h := hW_psd_I₀.re_dotProduct_nonneg v; rwa [RCLike.re_eq_complex_re] at h
  have hle_B : ∀ B ∈ {B : ℝ | HasMatrixCarlesonTesting W A_seq B},
      quadFormCLM v LHS ≤ B * quadFormCLM v (dyadicCubeAvg W I₀) := by
    intro B hB; have hdiff := (Matrix.le_iff.mp (hB.2 I₀).2).re_dotProduct_nonneg v
    rw [RCLike.re_eq_complex_re] at hdiff
    change 0 ≤ quadFormCLM v ((B : ℂ) • dyadicCubeAvg W I₀ - LHS) at hdiff
    rw [map_sub, quadFormCLM_coe_smul, sub_nonneg] at hdiff; exact hdiff
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have h0 := hle_B B₀ hB₀; rw [← hW0, mul_zero] at h0 ⊢; exact h0
  · rw [← div_le_iff₀ hW_pos]; exact le_csInf hne fun B hB ↦ (div_le_iff₀ hW_pos).mpr (hle_B B hB)

/-- **Main Theorem A (`arXiv:2110.10730v1`, sharp constant $4 d^2$)**:
For a locally integrable matrix-valued weight $W(x) \ge 0$ and positive semidefinite matrices
$A_I \ge 0$, the unweighted $L^2$ Carleson embedding `(i)`, the weighted $L^2(W)$ Carleson
embedding `(ii)`, and the dyadic testing condition `(iii)` are equivalent, and the best
constants $A_{\mathrm{best}}, B_{\mathrm{best}} \ge 0$ satisfy
$B_{\mathrm{best}} \le A_{\mathrm{best}} \le 4 d^2 B_{\mathrm{best}} \le
4 e^2 d^2 B_{\mathrm{best}}$. -/
theorem carleson_embedding_matrix_weights {κ : Type*} [Fintype κ] {d : ℕ}
    {W : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin d) (Fin d) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef) :
    ((∃ A, HasMatrixCarlesonEmbedI W A_seq A) ↔ (∃ A, HasMatrixCarlesonEmbedII W A_seq A)) ∧
    ((∃ A, HasMatrixCarlesonEmbedII W A_seq A) ↔ (∃ B, HasMatrixCarlesonTesting W A_seq B)) ∧
    ((∃ B, HasMatrixCarlesonTesting W A_seq B) →
      let A_best := sInf {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A}
      let B_best := sInf {B : ℝ | HasMatrixCarlesonTesting W A_seq B}
      HasMatrixCarlesonEmbedI W A_seq A_best ∧ HasMatrixCarlesonTesting W A_seq B_best ∧
        B_best ≤ A_best ∧
        A_best ≤ 4 * (d : ℝ) ^ 2 * B_best ∧
        4 * (d : ℝ) ^ 2 * B_best ≤ 4 * Real.exp 1 ^ 2 * (d : ℝ) ^ 2 * B_best) := by
  have h12 : (∃ A, HasMatrixCarlesonEmbedI W A_seq A) ↔
      (∃ A, HasMatrixCarlesonEmbedII W A_seq A) :=
    ⟨fun ⟨A, hA⟩ ↦ ⟨A, (hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII
      hW_meas hW_psd hW_locInt A_seq A).mp hA⟩,
     fun ⟨A, hA⟩ ↦ ⟨A, (hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII
      hW_meas hW_psd hW_locInt A_seq A).mpr hA⟩⟩
  have h23 : (∃ A, HasMatrixCarlesonEmbedII W A_seq A) ↔
      (∃ B, HasMatrixCarlesonTesting W A_seq B) :=
    ⟨fun ⟨A, hA⟩ ↦ ⟨A, hA.hasMatrixCarlesonTesting hW_psd hW_locInt hA_psd⟩,
     fun ⟨B, hB⟩ ↦ ⟨4 * (d : ℝ) ^ 2 * B, (hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII
         hW_meas hW_psd hW_locInt A_seq (4 * (d : ℝ) ^ 2 * B)).mp
         (hB.hasMatrixCarlesonEmbedI hW_meas hW_psd hW_locInt hA_psd)⟩⟩
  refine ⟨h12, h23, fun hne_B ↦ ?_⟩; intro A_best B_best
  have hA_min := hasMatrixCarlesonEmbedI_sInf (h12.mpr (h23.mpr hne_B))
  have hB_min := hasMatrixCarlesonTesting_sInf hW_psd hW_locInt hA_psd hne_B
  have hB_le_A : B_best ≤ A_best := csInf_le ⟨0, fun _ hB ↦ hB.1⟩
    (((hasMatrixCarlesonEmbedI_iff_hasMatrixCarlesonEmbedII
      hW_meas hW_psd hW_locInt A_seq A_best).mp hA_min).hasMatrixCarlesonTesting
      hW_psd hW_locInt hA_psd)
  have hA_le_4d2B : A_best ≤ 4 * (d : ℝ) ^ 2 * B_best := csInf_le ⟨0, fun _ hA ↦ hA.1⟩
    (hB_min.hasMatrixCarlesonEmbedI hW_meas hW_psd hW_locInt hA_psd)
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; nlinarith
  have h4d2_le_4e2d2 : 4 * (d : ℝ) ^ 2 * B_best ≤ 4 * Real.exp 1 ^ 2 * (d : ℝ) ^ 2 * B_best := by
    have hB_nn : 0 ≤ B_best := hB_min.1; nlinarith [sq_nonneg (d : ℝ)]
  exact ⟨hA_min, hB_min, hB_le_A, hA_le_4d2B, h4d2_le_4e2d2⟩

/-- **Scalar weight specialization ($d = 1$) of Theorem A (`arXiv:2110.10730v1`, line 355)**:
for $d = 1$, the sharp constant $C(1) = 4$ recovers the optimal Nazarov–Treil–Volberg bound
$B_{\mathrm{best}} \le A_{\mathrm{best}} \le 4 B_{\mathrm{best}}$. -/
theorem carleson_embedding_scalar_weight {κ : Type*} [Fintype κ]
    {W : (κ → ℝ) → Matrix (Fin 1) (Fin 1) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef)
    (hW_locInt : ∀ I : ℤ × (κ → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2))
    {A_seq : ℤ × (κ → ℤ) → Matrix (Fin 1) (Fin 1) ℂ} (hA_psd : ∀ I, (A_seq I).PosSemidef)
    (hne_B : ∃ B, HasMatrixCarlesonTesting W A_seq B) :
    let A_best := sInf {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A}
    let B_best := sInf {B : ℝ | HasMatrixCarlesonTesting W A_seq B}
    B_best ≤ A_best ∧ A_best ≤ 4 * B_best := by
  intro A_best B_best; obtain ⟨_, _, hBA, hAB, _⟩ :=
    (carleson_embedding_matrix_weights hW_meas hW_psd hW_locInt hA_psd).2.2 hne_B
  dsimp only [A_best, B_best] at hBA hAB ⊢
  exact ⟨hBA, by calc A_best ≤ 4 * ((1 : ℕ) : ℝ) ^ 2 * B_best := hAB
    _ = 4 * B_best := by norm_num⟩

/-- Concrete `Fin 2`, `κ = Fin 1` non-vacuity check for Theorem A: for the constant $2 \times 2$
identity matrix weight $W(x) = I_2$ on $\mathbb{R}^1$ and single unit-cube Carleson atom
$A_{(0, 0)} = I_2$ ($A_I = 0$ otherwise), all weight and positivity hypotheses hold,
`HasMatrixCarlesonTesting W A_seq 1` holds, `HasMatrixCarlesonEmbedI W A_seq 16` holds via
$C(2) = 16$, and the infimum constants satisfy
$B_{\mathrm{best}} \le A_{\mathrm{best}} \le 16 B_{\mathrm{best}}$. -/
theorem carleson_embedding_fin_two_witness :
    let W : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let A_seq : ℤ × (Fin 1 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun I ↦ if I = (0, 0) then 1 else 0
    Measurable W ∧ (∀ x, (W x).PosSemidef) ∧
      (∀ I : ℤ × (Fin 1 → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2)) ∧
      (∀ I, (A_seq I).PosSemidef) ∧
      HasMatrixCarlesonTesting W A_seq 1 ∧ HasMatrixCarlesonEmbedI W A_seq 16 ∧
      let A_best := sInf {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A}
      let B_best := sInf {B : ℝ | HasMatrixCarlesonTesting W A_seq B}
      B_best ≤ A_best ∧ A_best ≤ 16 * B_best := by
  intro W A_seq; have hW_meas : Measurable W := measurable_const
  have hW_psd : ∀ x, (W x).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
  have hW_locInt : ∀ I : ℤ × (Fin 1 → ℤ), IntegrableOn W (TauCeti.dyadicCube I.1 I.2) :=
    fun I ↦ integrableOn_const (hs := TauCeti.volume_dyadicCube_ne_top I.1 I.2)
  have hA_psd : ∀ I, (A_seq I).PosSemidef := fun I ↦ by
    dsimp only [A_seq]; split_ifs; exacts [Matrix.PosDef.one.posSemidef, Matrix.PosSemidef.zero]
  have hW_avg : ∀ I : ℤ × (Fin 1 → ℤ), dyadicCubeAvg W I = 1 := fun I ↦ by
    rw [dyadicCubeAvg_def]; dsimp only [W]
    rw [setIntegral_const, smul_smul, inv_mul_cancel₀ (volume_real_dyadicCube_pos I).ne',
      one_smul]
  have hTest1 : HasMatrixCarlesonTesting W A_seq 1 := by
    refine ⟨zero_le_one, fun I₀ ↦ ?_⟩; let SubI₀ := Subcube I₀
    let f : SubI₀ → Matrix (Fin 2) (Fin 2) ℂ := fun I ↦ AtomTerm W A_seq I.1
    have hf_eq : ∀ I : SubI₀, f I = if I.1 = (0, 0) then 1 else 0 := fun I ↦ by
      rcases I with ⟨I_val, hI_sub⟩; dsimp only [f, A_seq, AtomTerm]; rw [hW_avg I_val]
      split_ifs with h0
      · subst h0; rw [volume_real_dyadicCube_eq, Fintype.card_fin]; norm_num
      · simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    have hnot_mem : ¬ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ⊆
        TauCeti.dyadicCube I₀.1 I₀.2 → ∀ I : SubI₀, I.1 ≠ (0, 0) := by
      intro hno ⟨Iv, hIv⟩ heq; dsimp only at heq; subst heq; exact hno hIv
    have hsum : Summable f := (summable_congr hf_eq).mpr <| by
      by_cases h0_mem : TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ⊆ TauCeti.dyadicCube I₀.1 I₀.2
      · exact summable_of_ne_finset_zero (s := {⟨(0, 0), h0_mem⟩}) fun I hI ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr (Subtype.ext h)) hI
      · exact summable_of_ne_finset_zero (s := ∅) fun I _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (hnot_mem h0_mem I)
    refine ⟨hsum, ?_⟩; rw [tsum_congr hf_eq]
    by_cases h0_mem : TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ⊆ TauCeti.dyadicCube I₀.1 I₀.2
    · rw [tsum_eq_single (b := (⟨(0, 0), h0_mem⟩ : SubI₀)) fun I hI ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hI]
      simp only [↓reduceIte, hW_avg I₀, Complex.ofReal_one, one_smul]
      have hvol_ge : (1 : ℝ) ≤ volume.real (TauCeti.dyadicCube I₀.1 I₀.2) := by
        rw [volume_real_dyadicCube_eq, Fintype.card_fin, pow_one]
        exact one_le_zpow₀ (by norm_num) (scale_le_of_dyadicCube_subset h0_mem)
      have hinv_le := inv_le_one_of_one_le₀ hvol_ge; rw [Matrix.le_iff]
      have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ((volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℂ) • 1 =
          ((1 - (volume.real (TauCeti.dyadicCube I₀.1 I₀.2))⁻¹ : ℝ) : ℂ) • 1 := by
        nth_rw 1 [← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
        rw [← sub_smul, ← Complex.ofReal_one, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
      rw [hdiff]; exact posSemidef_coe_smul_matrix (by linarith) Matrix.PosDef.one.posSemidef
    · have htsum0 :
          (∑' I : SubI₀, if I.1 = (0, 0) then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) = 0 := by
        rw [tsum_congr fun I ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot_mem h0_mem I),
          tsum_zero]
      rw [htsum0, smul_zero, hW_avg I₀, Complex.ofReal_one, one_smul]
      exact Matrix.nonneg_iff_posSemidef.mpr Matrix.PosDef.one.posSemidef
  have hEmbed16 : HasMatrixCarlesonEmbedI W A_seq 16 := by
    have h := hTest1.hasMatrixCarlesonEmbedI hW_meas hW_psd hW_locInt hA_psd
    have h16 : (4 * ((2 : ℕ) : ℝ) ^ 2 * 1 : ℝ) = 16 := by norm_num
    rwa [h16] at h
  obtain ⟨_, _, hBA, hAB, _⟩ :=
    (carleson_embedding_matrix_weights hW_meas hW_psd hW_locInt hA_psd).2.2 ⟨1, hTest1⟩
  refine ⟨hW_meas, hW_psd, hW_locInt, hA_psd, hTest1, hEmbed16, hBA, ?_⟩
  calc sInf {A : ℝ | HasMatrixCarlesonEmbedI W A_seq A}
      ≤ 4 * ((2 : ℕ) : ℝ) ^ 2 * sInf {B : ℝ | HasMatrixCarlesonTesting W A_seq B} := hAB
    _ = 16 * sInf {B : ℝ | HasMatrixCarlesonTesting W A_seq B} := by norm_num
end MainTheorem
end MeasureTheory
end Papers.arxiv_2110_10730
