module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ComplexStabilizability
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2111_08923.PositiveExtremalRate

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Positive Semidefinite Extremal Solutions and Stabilizability Equivalences for DARE

Section 3.1 and the concluding positive-extremal comparison proposition
(`L1078–1085`) of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean axioms:

1. **Minimal positive semidefinite solution** (`thm3p1`,
   `thm3p1_lim_eq_zero_init`): when `dareSuperSet A B R H ∩ PSD ≠ ∅`, the FPI
   `dareFPI A (dareG B R) H X₀` starting from any `0 ≤ X₀ ≤ H` increases monotonically in the
   Loewner order to the minimal element `Xpm` of `dareSuperSet A B R H ∩ PSD` (and of
   `dareSolSet A B R H ∩ PSD`), with R-linear rate bounded by `ρ_D(T_{X_{+,m}})^2 < 1`.
2. **Maximal / almost stabilizing solution** (`thm3p2_i`, `thm3p2_ii`,
   `thm3p2_iii`, `thm3p2`, `thm3p2_superSet_unbounded_counterexample`): assuming `Xstar` with
   `ρ(T_{Xstar}) < 1`, the Stein supersolution set `dareSteinSuperSet` (`\mathcal{S}_\geq`) is
   a nonempty subset of `dareSuperSet A B R H ∩ PSD`, and the FPI from
   `X₀ = hermitianSteinSeries T_{Xstar} H_{Xstar}` decreases monotonically to the maximal element
   `XpM` of `dareSolSet A B R H` (logging the `L718` discrepancy via an explicit `Fin 2` witness
   showing `dareSuperSet ∩ PSD` is unbounded above), with `ρ(T_{X_k}) < 1`, `ρ(T_{XpM}) ≤ 1`,
   and R-linear rate `ρ(T_{XpM})^2` when `ρ(T_{XpM}) < 1`.
3. **Stabilizability four-way equivalence** (`thm3p3`): equivalence of complex
   stabilizability of `(A, B)`, existence of a closed-loop Schur-stabilizing Hermitian `Xstar`,
   existence of a unique almost stabilizing solution, and existence of a maximal almost
   stabilizing solution.
4. **Comparison proposition (`L1078–1085`)** (`prop_positiveExtremal_comparison`): identification of
   the unique almost stabilizing solution `Xs` with `XpM ≥ 0`, existence of `Xpm`, and exact
   dichotomy `Xs = Xpm` for `ρ(T_{Xpm}) ≤ 1` vs `Xpm ≠ Xs` for `1 < ρ(T_{Xpm})`.

## Main declarations

- `Papers.arxiv_2111_08923.dareSteinSuperSet`,
  `Papers.arxiv_2111_08923.IsAlmostStabilizingSol`.
- `Papers.arxiv_2111_08923.thm3p1`, `Papers.arxiv_2111_08923.thm3p1_lim_eq_zero_init`.
- `Papers.arxiv_2111_08923.thm3p2_i`, `Papers.arxiv_2111_08923.thm3p2_ii`,
  `Papers.arxiv_2111_08923.thm3p2_iii`, `Papers.arxiv_2111_08923.thm3p2`,
  `Papers.arxiv_2111_08923.thm3p2_superSet_unbounded_counterexample`.
- `Papers.arxiv_2111_08923.thm3p3_i_iff_ii`, `Papers.arxiv_2111_08923.thm3p3_i_iff_iii`,
  `Papers.arxiv_2111_08923.thm3p3_i_iff_iv`, `Papers.arxiv_2111_08923.thm3p3`.
- `Papers.arxiv_2111_08923.prop_positiveExtremal_comparison`,
  `Papers.arxiv_2111_08923.intro_L112_solSet_inter_psd_eq_singleton`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `L111–112`: uniqueness of `X_s` in $\mathcal{R}_= \cap \mathbb{N}_n$ under stabilizability and
  detectability.
- `\label{sec3p1}` (`L646–838`): Theorems 3.1, 3.2, and 3.3.
- `L1078–1085`: Unnumbered comparison proposition between `X_s`, `X_{+,M}`, and `X_{+,m}`.

## Formalization notes

In `L112` and Theorem 3.2(ii) (`MaxSolDARE_1022_arxiv.tex` lines 112 and 718), the source states
equality/maximality for $\mathcal{R}_\geq \cap \mathbb{N}_n$ instead of
$\mathcal{R}_= \cap \mathbb{N}_n$ (and $\mathcal{R}_=$); see
`thm3p2_superSet_unbounded_counterexample`, `intro_L112_solSet_inter_psd_eq_singleton`, and
`Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder ENNReal

namespace Papers.arxiv_2111_08923

/-! ### 1. Stein supersolution set, almost stabilizing solutions, and continuity helpers -/

section DefsAndHelpers

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Stein supersolution set $\mathcal{S}_\geq := \{X \in \mathbb{H}_n :
\mathcal{S}_{T_{X_\star}}(X) \geq H_{X_\star}\}$ associated with reference matrix `Xstar`
(`\label{thm3p2}`(i)). -/
def dareSteinSuperSet (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H Xstar : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {X : Matrix n n ℂ |
    X.IsHermitian ∧
      (Matrix.hermitianSteinMap (dareClosedLoop A B R Xstar) X -
        dareClosedCost A B R H Xstar).PosSemidef}

omit [DecidableEq n] in
/-- Definitional unfolding of `dareSteinSuperSet`. -/
theorem dareSteinSuperSet_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H Xstar : Matrix n n ℂ) :
    dareSteinSuperSet A B R H Xstar =
      {X : Matrix n n ℂ |
        X.IsHermitian ∧
          (Matrix.hermitianSteinMap (dareClosedLoop A B R Xstar) X -
            dareClosedCost A B R H Xstar).PosSemidef} := by rfl

omit [DecidableEq n] in
/-- Membership characterization for `dareSteinSuperSet`. -/
@[simp, grind =]
theorem mem_dareSteinSuperSet_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Xstar X : Matrix n n ℂ} :
    X ∈ dareSteinSuperSet A B R H Xstar ↔
      X.IsHermitian ∧
        (Matrix.hermitianSteinMap (dareClosedLoop A B R Xstar) X -
          dareClosedCost A B R H Xstar).PosSemidef := by rfl

/-- Predicate expressing that `X` is an **almost stabilizing solution** of the DARE
(`X ∈ dareSolSet A B R H` and `spectralRadiusReal (dareClosedLoop A B R X) ≤ 1`). -/
def IsAlmostStabilizingSol (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) : Prop :=
  X ∈ dareSolSet A B R H ∧ spectralRadiusReal (dareClosedLoop A B R X) ≤ 1

/-- Definitional unfolding of `IsAlmostStabilizingSol`. -/
theorem isAlmostStabilizingSol_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) :
    IsAlmostStabilizingSol A B R H X =
      (X ∈ dareSolSet A B R H ∧ spectralRadiusReal (dareClosedLoop A B R X) ≤ 1) := by rfl

/-- Simplification characterization of `IsAlmostStabilizingSol`. -/
@[simp, grind =]
theorem isAlmostStabilizingSol_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H X : Matrix n n ℂ} :
    IsAlmostStabilizingSol A B R H X ↔
      X ∈ dareSolSet A B R H ∧ spectralRadiusReal (dareClosedLoop A B R X) ≤ 1 := by rfl

/-- Every almost stabilizing DARE solution is Hermitian. -/
theorem IsAlmostStabilizingSol.isHermitian {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H X : Matrix n n ℂ} (hX : IsAlmostStabilizingSol A B R H X) :
    X.IsHermitian :=
  (inDareDom_iff.mp (mem_dareSolSet_iff.mp hX.1).1).1

private lemma tendsto_matrix_mul {p q r : Type*} [Fintype q]
    {f : ℕ → Matrix p q ℂ} {g : ℕ → Matrix q r ℂ}
    {M : Matrix p q ℂ} {N : Matrix q r ℂ}
    (hf : Tendsto f atTop (𝓝 M)) (hg : Tendsto g atTop (𝓝 N)) :
    Tendsto (fun k ↦ f k * g k) atTop (𝓝 (M * N)) :=
  ((Continuous.matrix_mul continuous_fst continuous_snd).tendsto (M, N)).comp
    (hf.prodMk_nhds hg)

private lemma tendsto_inv_of_isUnit {q : Type*} [Fintype q] [DecidableEq q]
    {f : ℕ → Matrix q q ℂ} {M : Matrix q q ℂ} (hM : IsUnit M) (hf : Tendsto f atTop (𝓝 M)) :
    Tendsto (fun k ↦ (f k)⁻¹) atTop (𝓝 M⁻¹) := by
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  exact (ContinuousAt.matrix_inv continuousAt_id hdet).tendsto.comp hf

private lemma tendsto_dareMap_of_tendsto {A G H Xlim : Matrix n n ℂ} {X : ℕ → Matrix n n ℂ}
    (hGX : IsUnit (1 + G * Xlim)) (hlim : Tendsto X atTop (𝓝 Xlim)) :
    Tendsto (fun k ↦ dareMap A G H (X k)) atTop (𝓝 (dareMap A G H Xlim)) := by
  simp_rw [dareMap_def]
  have h1GX_lim : Tendsto (fun k ↦ 1 + G * X k) atTop (𝓝 (1 + G * Xlim)) :=
    tendsto_const_nhds.add (tendsto_matrix_mul tendsto_const_nhds hlim)
  have hinv_lim := tendsto_inv_of_isUnit hGX h1GX_lim
  exact (tendsto_matrix_mul
    (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hlim) hinv_lim)
    tendsto_const_nhds).add tendsto_const_nhds

omit [DecidableEq n] in
private lemma tendsto_dareClosedLoop_of_tendsto {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {Xlim : Matrix n n ℂ} {X : ℕ → Matrix n n ℂ}
    (hS : IsUnit (R + Bᴴ * Xlim * B)) (hlim : Tendsto X atTop (𝓝 Xlim)) :
    Tendsto (fun k ↦ dareClosedLoop A B R (X k)) atTop (𝓝 (dareClosedLoop A B R Xlim)) := by
  simp_rw [dareClosedLoop_def, dareGain_def]
  have hS_lim : Tendsto (fun k ↦ R + Bᴴ * X k * B) atTop (𝓝 (R + Bᴴ * Xlim * B)) :=
    tendsto_const_nhds.add
      (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hlim) tendsto_const_nhds)
  have hinv_lim := tendsto_inv_of_isUnit hS hS_lim
  exact tendsto_const_nhds.sub
    (tendsto_matrix_mul tendsto_const_nhds
      (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_matrix_mul hinv_lim tendsto_const_nhds) hlim)
        tendsto_const_nhds))

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_antisymm {X Y : Matrix n n ℂ}
    (hXY : (X - Y).PosSemidef) (hYX : (Y - X).PosSemidef) : X = Y :=
  le_antisymm (Matrix.le_iff.mpr hYX) (Matrix.le_iff.mpr hXY)

end DefsAndHelpers

/-! ### 2. Minimal positive semidefinite solution -/

section Theorem3p1

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Theorem 3.1**: if `R > 0`, `H ≥ 0`, `dareSuperSet A B R H ∩ PSD` is
nonempty, and `0 ≤ X₀ ≤ H`, then the FPI `X k = dareFPI A (dareG B R) H X₀ k` produces a
nondecreasing sequence of positive semidefinite matrices converging at least R-linearly to the
minimal element `Xpm` of `dareSuperSet A B R H ∩ PSD` (and hence of `dareSolSet A B R H ∩ PSD`),
with root-convergence rate bounded by
`(dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2 < 1`. -/
theorem thm3p1 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X₀ : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H ∧ S.PosSemidef)
    (hX₀ : X₀.PosSemidef) (hHX₀ : (H - X₀).PosSemidef) :
    let X := dareFPI A (dareG B R) H X₀
    let Xpm := Matrix.hermitianLoewnerLim X
    (∀ k : ℕ, (X k).PosSemidef) ∧
      (∀ k : ℕ, (X (k + 1) - X k).PosSemidef) ∧
      Tendsto X atTop (𝓝 Xpm) ∧
      Xpm ∈ dareSolSet A B R H ∧
      Xpm.PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H → S.PosSemidef → (S - Xpm).PosSemidef) ∧
      matrixRootFactor X Xpm ≤
        ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRLinearlyTo X Xpm := by
  intro X Xpm
  let G := dareG B R
  have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
  have hXk_psd : ∀ k : ℕ, (X k).PosSemidef := posSemidef_dareFPI A hG_psd hH hX₀
  have hmono : ∀ k : ℕ, (X (k + 1) - X k).PosSemidef := fun k ↦ by
    induction k with
    | zero =>
      dsimp [X]
      rw [dareFPI_succ, dareFPI_zero]
      have hdec : dareMap A G H X₀ - X₀ = (dareMap A G H X₀ - H) + (H - X₀) := by abel
      exact hdec ▸ (posSemidef_dareMap_sub A H hG_psd hX₀).add hHX₀
    | succ k ih =>
      dsimp [X] at ih ⊢
      have ih' : (dareMap A G H (X k) - X k).PosSemidef := dareFPI_succ A G H X₀ k ▸ ih
      rw [dareFPI_succ, dareFPI_succ]
      exact dareMap_mono A H hG_psd (hXk_psd k) ih'
  have hbdd : ∀ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H → S.PosSemidef →
      ∀ k : ℕ, (S - X k).PosSemidef := by
    intro S hS_super hS_psd k
    have hS_step : (S - dareMap A G H S).PosSemidef := by
      simpa [G, dareOp_def] using (mem_dareSuperSet_iff.mp hS_super).2
    induction k with
    | zero =>
      dsimp [X]
      rw [dareFPI_zero]
      have hdec : S - X₀ = (S - dareMap A G H S) + (dareMap A G H S - H) + (H - X₀) := by abel
      exact hdec ▸ (hS_step.add (posSemidef_dareMap_sub A H hG_psd hS_psd)).add hHX₀
    | succ k ih =>
      dsimp [X] at ih ⊢
      rw [dareFPI_succ]
      have hdec : S - dareMap A G H (X k) =
          (S - dareMap A G H S) + (dareMap A G H S - dareMap A G H (X k)) := by abel
      exact hdec ▸ hS_step.add (dareMap_mono A H hG_psd (hXk_psd k) ih)
  obtain ⟨S₀, hS₀_super, hS₀_psd⟩ := hnonempty
  have hbdd₀ : ∀ k : ℕ, (S₀ - X k).PosSemidef := hbdd S₀ hS₀_super hS₀_psd
  have hlim : Tendsto X atTop (𝓝 Xpm) := Matrix.tendsto_hermitianLoewnerLim hmono hbdd₀
  have hXpm_psd : Xpm.PosSemidef :=
    Matrix.posSemidef_hermitianLoewnerLim (by simpa [X, dareFPI_zero] using hX₀) hmono hbdd₀
  have hsub_all : ∀ k : ℕ, (Xpm - X k).PosSemidef := fun k ↦
    Matrix.posSemidef_hermitianLoewnerLim_sub hmono hbdd₀ k
  have hmin : ∀ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H → S.PosSemidef →
      (S - Xpm).PosSemidef := fun S hS_super hS_psd ↦
    Matrix.posSemidef_sub_hermitianLoewnerLim hmono (hbdd S hS_super hS_psd)
  have hXpm_sol : Xpm ∈ dareSolSet A B R H := by
    rw [mem_dareSolSet_iff]
    refine ⟨inDareDom_of_posSemidef hR B hXpm_psd, ?_⟩
    have hGX_unit : IsUnit (1 + G * Xpm) := isUnit_one_add_mul_of_posSemidef hG_psd hXpm_psd
    have hmap_lim := tendsto_dareMap_of_tendsto (A := A) (H := H) hGX_unit hlim
    have hshift : Tendsto (fun k : ℕ ↦ X (k + 1)) atTop (𝓝 Xpm) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hstep_eq : (fun k : ℕ ↦ X (k + 1)) = (fun k : ℕ ↦ dareMap A G H (X k)) :=
      funext fun k ↦ dareFPI_succ A G H X₀ k
    rw [dareOp_def]
    exact tendsto_nhds_unique hshift (hstep_eq ▸ hmap_lim)
  obtain ⟨hrate_le, hrate_lin⟩ :=
    dareFPI_nondecreasing_rate hR hH hX₀ hHX₀ hXpm_sol hXpm_psd hsub_all hlim
  have hrho_sq_lt1 : (dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2 < 1 := by
    have h0 := Matrix.spectralRadiusInOpenUnitDisk_nonneg (dareClosedLoop A B R Xpm)
    have h1 := Matrix.spectralRadiusInOpenUnitDisk_lt_one (dareClosedLoop A B R Xpm)
    nlinarith
  exact ⟨hXk_psd, hmono, hlim, hXpm_sol, hXpm_psd, hmin, hrate_le, hrho_sq_lt1, hrate_lin⟩

/-- The minimal positive semidefinite solution limit in Theorem 3.1 is
independent of the initial matrix `X₀` satisfying `0 ≤ X₀ ≤ H`. -/
theorem thm3p1_lim_eq_zero_init {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H X₀ : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H ∧ S.PosSemidef)
    (hX₀ : X₀.PosSemidef) (hHX₀ : (H - X₀).PosSemidef) :
    Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀) =
      Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H 0) := by
  have h0_sub : (H - (0 : Matrix n n ℂ)).PosSemidef := by simpa using hH
  obtain ⟨_, _, _, h1_sol, h1_psd, h1_min, _⟩ := thm3p1 hR hH hnonempty hX₀ hHX₀
  obtain ⟨_, _, _, h0_sol, h0_psd, h0_min, _⟩ :=
    thm3p1 hR hH hnonempty Matrix.PosSemidef.zero h0_sub
  exact posSemidef_antisymm
    (h0_min _ (dareSolSet_subset_dareSuperSet A B R H h1_sol) h1_psd)
    (h1_min _ (dareSolSet_subset_dareSuperSet A B R H h0_sol) h0_psd)

end Theorem3p1

/-! ### 3. Maximal and almost stabilizing positive semidefinite solution -/

section Theorem3p2

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
private lemma posSemidef_of_dareQuadK_mulVec_eq_zero {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {X : Matrix n n ℂ} (hRX : (R + Bᴴ * X * B).PosDef)
    {F : Matrix m n ℂ} {v : n → ℂ} (hv : dareQuadK A B R F X *ᵥ v = 0) :
    (F - dareGain A B R X) *ᵥ v = 0 := by
  let S : Matrix m m ℂ := R + Bᴴ * X * B
  let w : m → ℂ := (F - dareGain A B R X) *ᵥ v
  have hre : (star w ⬝ᵥ (S *ᵥ w)).re = 0 := by
    have hquad : star w ⬝ᵥ (S *ᵥ w) = star v ⬝ᵥ (dareQuadK A B R F X *ᵥ v) := by
      calc star w ⬝ᵥ (S *ᵥ w)
          = (star v ᵥ* (F - dareGain A B R X)ᴴ) ⬝ᵥ (S *ᵥ ((F - dareGain A B R X) *ᵥ v)) := by
              dsimp [w]; rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ ((F - dareGain A B R X)ᴴ *ᵥ (S *ᵥ ((F - dareGain A B R X) *ᵥ v))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (dareQuadK A B R F X *ᵥ v) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dareQuadK_def, Matrix.mul_assoc]
    rw [hquad, hv, dotProduct_zero, Complex.zero_re]
  by_contra hne
  exact absurd hre (hRX.re_dotProduct_pos hne).ne'

/-- **Theorem 3.2(i)**: if `R > 0`, `H ≥ 0`, and there exists `Xstar` with
`spectralRadiusReal (dareClosedLoop A B R Xstar) < 1`, then `dareSteinSuperSet A B R H Xstar` is a
nonempty subset of `dareSuperSet A B R H ∩ PSD` (containing
`Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)`). -/
theorem thm3p2_i {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xstar : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let Tstar := dareClosedLoop A B R Xstar
    let Hstar := dareClosedCost A B R H Xstar
    Matrix.hermitianSteinSeries Tstar Hstar ∈ dareSteinSuperSet A B R H Xstar ∧
      (dareSteinSuperSet A B R H Xstar).Nonempty ∧
      ∀ X ∈ dareSteinSuperSet A B R H Xstar, X ∈ dareSuperSet A B R H ∧ X.PosSemidef := by
  intro Tstar Hstar
  have hTstar_schur : Tstar.IsComplexSchurStable :=
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one Tstar).mpr hTstar
  have hHstar_psd : Hstar.PosSemidef := posSemidef_dareClosedCost A B Xstar hH hR.posSemidef
  let X₀ : Matrix n n ℂ := Matrix.hermitianSteinSeries Tstar Hstar
  have hX₀_mem : X₀ ∈ dareSteinSuperSet A B R H Xstar := by
    rw [mem_dareSteinSuperSet_iff]
    refine ⟨hTstar_schur.isHermitian_hermitianSteinSeries hHstar_psd.isHermitian, ?_⟩
    rw [hTstar_schur.hermitianSteinMap_hermitianSteinSeries Hstar, sub_self]
    exact Matrix.PosSemidef.zero
  refine ⟨hX₀_mem, ⟨X₀, hX₀_mem⟩, fun X hX ↦ ?_⟩
  obtain ⟨_, hS_sub⟩ := mem_dareSteinSuperSet_iff.mp hX
  have hSX_psd : (Matrix.hermitianSteinMap Tstar X).PosSemidef :=
    sub_add_cancel (Matrix.hermitianSteinMap Tstar X) Hstar ▸ hS_sub.add hHstar_psd
  have hX_eq : X = Matrix.hermitianSteinSeries Tstar (Matrix.hermitianSteinMap Tstar X) :=
    hTstar_schur.eq_hermitianSteinSeries_of_hermitianSteinMap_eq rfl
  have hX_psd : X.PosSemidef := hX_eq ▸ hTstar_schur.posSemidef_hermitianSteinSeries hSX_psd
  have hX_dom : inDareDom B R X := inDareDom_of_posSemidef hR B hX_psd
  have hK_eq := (lem2p1_ii A H Xstar hR hX_dom).1
  have hK_psd : (darePairK A B R Xstar X).PosSemidef :=
    posSemidef_darePairK A B Xstar (posDef_add_conj_of_posSemidef hR B hX_psd).posSemidef
  refine ⟨mem_dareSuperSet_iff.mpr ⟨hX_dom, ?_⟩, hX_psd⟩
  exact hK_eq ▸ hS_sub.add hK_psd

/-- **Theorem 3.2(ii)**: starting from
`X₀ = Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)`,
the FPI `X k = dareFPI A (dareG B R) H X₀ k` generates a nonincreasing sequence of positive
semidefinite matrices converging to the maximal element `XpM` of `dareSolSet A B R H` (and at least
R-linearly with rate `spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2` whenever
`spectralRadiusReal (dareClosedLoop A B R XpM) < 1`). -/
theorem thm3p2_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xstar : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let Tstar := dareClosedLoop A B R Xstar
    let Hstar := dareClosedCost A B R H Xstar
    let X₀ := Matrix.hermitianSteinSeries Tstar Hstar
    let X := dareFPI A (dareG B R) H X₀
    let XpM := Matrix.hermitianLoewnerLim X
    (∀ k : ℕ, (X k).PosSemidef) ∧
      (∀ k : ℕ, (X k - X (k + 1)).PosSemidef) ∧
      Tendsto X atTop (𝓝 XpM) ∧
      XpM ∈ dareSolSet A B R H ∧
      XpM.PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (XpM - S).PosSemidef) ∧
      (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
        matrixRootFactor X XpM ≤
            ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
          ConvergesAtLeastRLinearlyTo X XpM) := by
  intro Tstar Hstar X₀ X XpM
  let G := dareG B R
  have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
  have hTstar_schur : Tstar.IsComplexSchurStable :=
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one Tstar).mpr hTstar
  obtain ⟨hX₀_stein, _, hsubset⟩ := thm3p2_i hR hH hTstar
  obtain ⟨hX₀_super, hX₀_psd⟩ := hsubset X₀ hX₀_stein
  have hXk_psd : ∀ k : ℕ, (X k).PosSemidef := posSemidef_dareFPI A hG_psd hH hX₀_psd
  have hanti : ∀ k : ℕ, (X k - X (k + 1)).PosSemidef := fun k ↦ by
    induction k with
    | zero =>
      dsimp [X]
      rw [dareFPI_succ, dareFPI_zero, ← dareOp_def]
      exact (mem_dareSuperSet_iff.mp hX₀_super).2
    | succ k ih =>
      dsimp [X] at ih ⊢
      rw [dareFPI_succ, dareFPI_succ]
      exact dareMap_mono A H hG_psd (hXk_psd (k + 1)) ih
  have hbdd0 : ∀ k : ℕ, (X k - (0 : Matrix n n ℂ)).PosSemidef := fun k ↦ by
    simpa using hXk_psd k
  have hlim : Tendsto X atTop (𝓝 XpM) := Matrix.tendsto_hermitianLoewnerLim_antitone hanti hbdd0
  have hXpM_psd : XpM.PosSemidef :=
    Matrix.posSemidef_hermitianLoewnerLim_antitone Matrix.PosSemidef.zero hanti hbdd0
  have hsub : ∀ k : ℕ, (X k - XpM).PosSemidef := fun k ↦
    Matrix.posSemidef_sub_hermitianLoewnerLim_antitone hanti hbdd0 k
  have hXpM_sol : XpM ∈ dareSolSet A B R H := by
    rw [mem_dareSolSet_iff]
    refine ⟨inDareDom_of_posSemidef hR B hXpM_psd, ?_⟩
    have hGX_unit : IsUnit (1 + G * XpM) := isUnit_one_add_mul_of_posSemidef hG_psd hXpM_psd
    have hmap_lim := tendsto_dareMap_of_tendsto (A := A) (H := H) hGX_unit hlim
    have hshift : Tendsto (fun k : ℕ ↦ X (k + 1)) atTop (𝓝 XpM) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hstep_eq : (fun k : ℕ ↦ X (k + 1)) = (fun k : ℕ ↦ dareMap A G H (X k)) :=
      funext fun k ↦ dareFPI_succ A G H X₀ k
    rw [dareOp_def]
    exact tendsto_nhds_unique hshift (hstep_eq ▸ hmap_lim)
  have hmax : ∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (XpM - S).PosSemidef := by
    intro S hS_sol
    obtain ⟨hS_dom, hS_eq⟩ := mem_dareSolSet_iff.mp hS_sol
    obtain ⟨hRS_pd, hK_psd_all⟩ := thm2p3 hR hH (dareSolSet_subset_dareSuperSet A B R H hS_sol)
    have hK_eq := (lem2p1_ii A H Xstar hR hS_dom).1
    rw [← hS_eq, sub_self] at hK_eq
    have hstein_diff : (Hstar - Matrix.hermitianSteinMap Tstar S).PosSemidef := by
      have heq : Hstar - Matrix.hermitianSteinMap Tstar S = darePairK A B R Xstar S := by
        calc Hstar - Matrix.hermitianSteinMap Tstar S
            = darePairK A B R Xstar S -
                (Matrix.hermitianSteinMap Tstar S - Hstar + darePairK A B R Xstar S) := by abel
          _ = darePairK A B R Xstar S := by rw [← hK_eq, sub_zero]
      exact heq ▸ hK_psd_all Xstar
    have hX₀_ge_S : (X₀ - S).PosSemidef := by
      have hS_eq_ser : S = Matrix.hermitianSteinSeries Tstar (Matrix.hermitianSteinMap Tstar S) :=
        hTstar_schur.eq_hermitianSteinSeries_of_hermitianSteinMap_eq rfl
      rw [hS_eq_ser]
      exact hTstar_schur.hermitianSteinSeries_mono hstein_diff
    have hXk_ge_S : ∀ k : ℕ, (X k - S).PosSemidef := fun k ↦ by
      induction k with
      | zero => dsimp [X]; rw [dareFPI_zero]; exact hX₀_ge_S
      | succ k ih =>
        dsimp [X]
        rw [dareFPI_succ, ← dareOp_def, hS_eq]
        exact dareOp_mono A H hR hS_dom (inDareDom_of_posSemidef hR B (hXk_psd k))
          hRS_pd.posSemidef ih
    exact Matrix.posSemidef_hermitianLoewnerLim_sub_antitone hanti hXk_ge_S
  refine ⟨hXk_psd, hanti, hlim, hXpM_sol, hXpM_psd, hmax, fun hrho_lt1 ↦ ?_⟩
  have hschur : (dareClosedLoop A B R XpM).IsComplexSchurStable :=
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hrho_lt1
  exact dareFPI_nonincreasing_rate hR hXk_psd hXpM_sol hsub hschur

/-- **Theorem 3.2(iii)**: for every iterate `X k` of the nonincreasing FPI in
Theorem 3.2(ii), `spectralRadiusReal (dareClosedLoop A B R (X k)) < 1`, and consequently the limit
satisfies `spectralRadiusReal (dareClosedLoop A B R XpM) ≤ 1`. -/
theorem thm3p2_iii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Xstar : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let X₀ :=
      Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
    let X := dareFPI A (dareG B R) H X₀
    let XpM := Matrix.hermitianLoewnerLim X
    (∀ k : ℕ, spectralRadiusReal (dareClosedLoop A B R (X k)) < 1) ∧
      spectralRadiusReal (dareClosedLoop A B R XpM) ≤ 1 := by
  intro X₀ X XpM
  obtain ⟨hXk_psd, hanti, hlim, _, hXpM_psd, _, _⟩ := thm3p2_ii hR hH hTstar
  have hXk_rho : ∀ k : ℕ, spectralRadiusReal (dareClosedLoop A B R (X k)) < 1 := by
    by_cases hne : Nonempty n
    · intro k
      induction k with
      | zero =>
        let T₀ := dareClosedLoop A B R X₀
        let Q₀ := darePairK A B R Xstar X₀
        have hX₀_psd : X₀.PosSemidef := dareFPI_zero A (dareG B R) H X₀ ▸ hXk_psd 0
        have hX₀_dom : inDareDom B R X₀ := inDareDom_of_posSemidef hR B hX₀_psd
        have hRX₀ : (R + Bᴴ * X₀ * B).PosDef := posDef_add_conj_of_posSemidef hR B hX₀_psd
        have hQ₀_psd : Q₀.PosSemidef := posSemidef_darePairK A B Xstar hRX₀.posSemidef
        have hTstar_schur : (dareClosedLoop A B R Xstar).IsComplexSchurStable :=
          (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hTstar
        have hstein_X₀ :
            Matrix.hermitianSteinMap (dareClosedLoop A B R Xstar) X₀ =
              dareClosedCost A B R H Xstar :=
          hTstar_schur.hermitianSteinMap_hermitianSteinSeries _
        have h1 := (lem2p1_ii A H X₀ hR hX₀_dom).1
        have h2 := (lem2p1_ii A H Xstar hR hX₀_dom).1
        rw [darePairK_self, add_zero] at h1
        rw [hstein_X₀, sub_self, zero_add] at h2
        have hstein_ge :
            (Matrix.hermitianSteinMap T₀ X₀ - Q₀).PosSemidef := by
          have heq : Matrix.hermitianSteinMap T₀ X₀ - Q₀ = dareClosedCost A B R H X₀ := by
            calc Matrix.hermitianSteinMap T₀ X₀ - Q₀
                = (Matrix.hermitianSteinMap T₀ X₀ - dareClosedCost A B R H X₀ - Q₀) +
                    dareClosedCost A B R H X₀ := by abel
              _ = dareClosedCost A B R H X₀ := by rw [← h1, h2, sub_self, zero_add]
          exact heq ▸ posSemidef_dareClosedCost A B X₀ hH hR.posSemidef
        have hker : ∀ v : n → ℂ, Q₀ *ᵥ v = 0 → (T₀ - dareClosedLoop A B R Xstar) *ᵥ v = 0 := by
          intro v hv
          dsimp [Q₀] at hv
          rw [darePairK_def] at hv
          have hF : (dareGain A B R Xstar - dareGain A B R X₀) *ᵥ v = 0 :=
            posSemidef_of_dareQuadK_mulVec_eq_zero hRX₀ hv
          have hdiff : T₀ - dareClosedLoop A B R Xstar =
              B * (dareGain A B R Xstar - dareGain A B R X₀) := by
            dsimp [T₀]
            rw [dareClosedLoop_def, dareClosedLoop_def, Matrix.mul_sub]
            abel
          rw [hdiff, ← Matrix.mulVec_mulVec, hF, Matrix.mulVec_zero]
        dsimp [X]
        rw [dareFPI_zero]
        exact lem2p2_ii hX₀_psd hQ₀_psd hstein_ge hker (Or.inl hTstar)
      | succ k ih =>
        let T_prev := dareClosedLoop A B R (X k)
        let T_curr := dareClosedLoop A B R (X (k + 1))
        let Q_k := darePairK A B R (X k) (X (k + 1))
        have hXk_dom : inDareDom B R (X k) := inDareDom_of_posSemidef hR B (hXk_psd k)
        have hXsucc_dom : inDareDom B R (X (k + 1)) :=
          inDareDom_of_posSemidef hR B (hXk_psd (k + 1))
        have hRXsucc : (R + Bᴴ * X (k + 1) * B).PosDef :=
          posDef_add_conj_of_posSemidef hR B (hXk_psd (k + 1))
        have hQk_psd : Q_k.PosSemidef := posSemidef_darePairK A B (X k) hRXsucc.posSemidef
        have hprev := (lem2p1_ii A H (X k) hR hXk_dom).1
        rw [darePairK_self, add_zero] at hprev
        have hXsucc_eq : X (k + 1) = dareOp A B R H (X k) := by
          dsimp [X]; rw [dareFPI_succ, dareOp_def]
        have hprev_eq : X (k + 1) =
            T_prevᴴ * X k * T_prev + dareClosedCost A B R H (X k) := by
          have h1 : X k - X (k + 1) =
              (X k - T_prevᴴ * X k * T_prev) - dareClosedCost A B R H (X k) := by
            simpa [T_prev, Matrix.hermitianSteinMap_apply, hXsucc_eq] using hprev
          calc X (k + 1) = X k - (X k - X (k + 1)) := by abel
            _ = T_prevᴴ * X k * T_prev + dareClosedCost A B R H (X k) := by rw [h1]; abel
        have hstep_prev :
            (Matrix.hermitianSteinMap T_prev (X (k + 1)) -
              dareClosedCost A B R H (X k)).PosSemidef := by
          have heq : Matrix.hermitianSteinMap T_prev (X (k + 1)) - dareClosedCost A B R H (X k) =
              T_prevᴴ * (X k - X (k + 1)) * T_prev := by
            calc Matrix.hermitianSteinMap T_prev (X (k + 1)) - dareClosedCost A B R H (X k)
                = (X (k + 1) - dareClosedCost A B R H (X k)) - T_prevᴴ * X (k + 1) * T_prev := by
                    rw [Matrix.hermitianSteinMap_apply]; abel
              _ = T_prevᴴ * X k * T_prev - T_prevᴴ * X (k + 1) * T_prev := by
                    rw [hprev_eq, add_sub_cancel_right]
              _ = T_prevᴴ * (X k - X (k + 1)) * T_prev := by
                    rw [Matrix.mul_sub, Matrix.sub_mul]
          exact heq ▸ (hanti k).conjTranspose_mul_mul_same T_prev
        have h1 := (lem2p1_ii A H (X (k + 1)) hR hXsucc_dom).1
        have h2 := (lem2p1_ii A H (X k) hR hXsucc_dom).1
        rw [darePairK_self, add_zero] at h1
        have hstein_ge : (Matrix.hermitianSteinMap T_curr (X (k + 1)) - Q_k).PosSemidef := by
          have heq : Matrix.hermitianSteinMap T_curr (X (k + 1)) - Q_k =
              dareClosedCost A B R H (X (k + 1)) +
                (Matrix.hermitianSteinMap T_prev (X (k + 1)) - dareClosedCost A B R H (X k)) := by
            calc Matrix.hermitianSteinMap T_curr (X (k + 1)) - Q_k
                = dareClosedCost A B R H (X (k + 1)) +
                    (Matrix.hermitianSteinMap T_curr (X (k + 1)) -
                      dareClosedCost A B R H (X (k + 1))) - Q_k := by abel
              _ = dareClosedCost A B R H (X (k + 1)) +
                    (Matrix.hermitianSteinMap T_prev (X (k + 1)) -
                      dareClosedCost A B R H (X k) + Q_k) - Q_k := by rw [← h1, h2]
              _ = dareClosedCost A B R H (X (k + 1)) +
                    (Matrix.hermitianSteinMap T_prev (X (k + 1)) -
                      dareClosedCost A B R H (X k)) := by abel
          exact heq ▸ (posSemidef_dareClosedCost A B (X (k + 1)) hH hR.posSemidef).add hstep_prev
        have hker : ∀ v : n → ℂ, Q_k *ᵥ v = 0 → (T_curr - T_prev) *ᵥ v = 0 := by
          intro v hv
          dsimp [Q_k] at hv
          rw [darePairK_def] at hv
          have hF : (dareGain A B R (X k) - dareGain A B R (X (k + 1))) *ᵥ v = 0 :=
            posSemidef_of_dareQuadK_mulVec_eq_zero hRXsucc hv
          have hdiff : T_curr - T_prev =
              B * (dareGain A B R (X k) - dareGain A B R (X (k + 1))) := by
            dsimp [T_curr, T_prev]
            rw [dareClosedLoop_def, dareClosedLoop_def, Matrix.mul_sub]
            abel
          rw [hdiff, ← Matrix.mulVec_mulVec, hF, Matrix.mulVec_zero]
        exact lem2p2_ii (hXk_psd (k + 1)) hQk_psd hstein_ge hker (Or.inl ih)
    · have : IsEmpty n := not_nonempty_iff.mp hne
      intro k
      rw [Subsingleton.elim (dareClosedLoop A B R (X k)) 0, spectralRadiusReal_zero]
      exact zero_lt_one
  refine ⟨hXk_rho, ?_⟩
  have hS_pd : (R + Bᴴ * XpM * B).PosDef := posDef_add_conj_of_posSemidef hR B hXpM_psd
  have hT_lim := tendsto_dareClosedLoop_of_tendsto (A := A) (R := R) hS_pd.isUnit hlim
  have hT_schur : ∀ k : ℕ, (dareClosedLoop A B R (X k)).IsComplexSchurStable := fun k ↦
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr (hXk_rho k)
  exact spectralRadiusReal_le_one_of_tendsto_isComplexSchurStable hT_lim hT_schur

/-- **Theorem 3.2**: bundled statement combining parts (i), (ii), and (iii). -/
theorem thm3p2 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xstar : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let Tstar := dareClosedLoop A B R Xstar
    let Hstar := dareClosedCost A B R H Xstar
    let X₀ := Matrix.hermitianSteinSeries Tstar Hstar
    let X := dareFPI A (dareG B R) H X₀
    let XpM := Matrix.hermitianLoewnerLim X
    (X₀ ∈ dareSteinSuperSet A B R H Xstar ∧
        (dareSteinSuperSet A B R H Xstar).Nonempty ∧
        ∀ S ∈ dareSteinSuperSet A B R H Xstar, S ∈ dareSuperSet A B R H ∧ S.PosSemidef) ∧
      ((∀ k : ℕ, (X k).PosSemidef) ∧
        (∀ k : ℕ, (X k - X (k + 1)).PosSemidef) ∧
        Tendsto X atTop (𝓝 XpM) ∧
        XpM ∈ dareSolSet A B R H ∧
        XpM.PosSemidef ∧
        (∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (XpM - S).PosSemidef) ∧
        (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
          matrixRootFactor X XpM ≤
              ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
            ConvergesAtLeastRLinearlyTo X XpM)) ∧
      ((∀ k : ℕ, spectralRadiusReal (dareClosedLoop A B R (X k)) < 1) ∧
        spectralRadiusReal (dareClosedLoop A B R XpM) ≤ 1) :=
  ⟨thm3p2_i hR hH hTstar, thm3p2_ii hR hH hTstar, thm3p2_iii hR hH hTstar⟩

/-- Explicit `Fin 2` counterexample showing that the maximal element `XpM` in Theorem 3.2(ii) is
maximal in `dareSolSet A B R H` (`\mathcal{R}_=`), whereas `dareSuperSet A B R H ∩ PSD` is
unbounded above (`MaxSolDARE_1022_arxiv.tex` line 718 discrepancy). For `A = (1 / 2) • 1`, `B = 1`,
`R = 1`, `H = 1`, and `Xstar = 0`, every `c • 1` with `c ≥ 2` lies in `dareSuperSet A B R H ∩ PSD`
while `(XpM - c • 1).PosSemidef` fails because `X₀ = (4 / 3) • 1 ≥ XpM`. -/
theorem thm3p2_superSet_unbounded_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Xstar : Matrix (Fin 2) (Fin 2) ℂ := 0
    let X₀ :=
      Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
    let XpM := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H X₀)
    R.PosDef ∧ H.PosSemidef ∧ spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 ∧
      ∀ c : ℝ, 2 ≤ c →
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ dareSuperSet A B R H ∧
          (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
          ¬ (XpM - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  intro A B R H Xstar X₀ XpM
  have hTstar_eq : dareClosedLoop A B R Xstar = A := by simp [Xstar]
  have hTstar_rho : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 := by
    rw [hTstar_eq, ← isComplexSchurStable_iff_spectralRadiusReal_lt_one]
    exact Matrix.isComplexSchurStable_smul_one (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one
  have hH : H.PosSemidef := Matrix.PosSemidef.one
  refine ⟨hR, hH, hTstar_rho, fun c hc ↦ ?_⟩
  let S : Matrix (Fin 2) (Fin 2) ℂ := c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hc0 : 0 ≤ c := by linarith
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.one.smul hc0
  have hS_dom : inDareDom B R S := inDareDom_of_posSemidef hR B hS_psd
  have h1c_pos : (0 : ℝ) < 1 + c := by linarith
  have hS_coe : S = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; simp [S, Complex.real_smul]
  have hS_inv :
      (1 + dareG B R * S)⁻¹ = (((1 + c)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul :
        (1 + dareG B R * S) * ((((1 + c)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      have h1G : 1 + dareG B R * S = (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [hS_coe]
        simp [B, R, add_smul]
      rw [h1G, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ h1c_pos.ne', Complex.ofReal_one, one_smul]
    exact (isUnit_and_inv_eq_of_mul_eq_one hmul).2
  have hA_conj : Aᴴ = A := by
    dsimp [A]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hR_eval : dareOp A B R H S =
      (((c / (4 * (1 + c)) + 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [dareOp_def, dareMap_def, hS_inv, hA_conj, hS_coe]
    dsimp [A, H]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [Complex.real_smul]
      have hc1_ne : (1 + (c : ℂ)) ≠ 0 := by exact_mod_cast h1c_pos.ne'
      field_simp [hc1_ne]
      ring
    · simp [hij]
  have hcoeff_nn : 0 ≤ c - (c / (4 * (1 + c)) + 1) := by
    have hle_quarter : c / (4 * (1 + c)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hS_super : S ∈ dareSuperSet A B R H := by
    rw [mem_dareSuperSet_iff]
    refine ⟨hS_dom, ?_⟩
    have hsub_eq : S - dareOp A B R H S =
        (c - (c / (4 * (1 + c)) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hR_eval, hS_coe, ← sub_smul, ← Complex.ofReal_sub]
      ext i j
      simp [Complex.real_smul]
    exact hsub_eq ▸ Matrix.PosSemidef.one.smul hcoeff_nn
  refine ⟨hS_super, hS_psd, fun hXpM_ge ↦ ?_⟩
  have hTstar_schur : (dareClosedLoop A B R Xstar).IsComplexSchurStable :=
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hTstar_rho
  have hX₀_eq : X₀ = (4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hstein_43 :
        Matrix.hermitianSteinMap (dareClosedLoop A B R Xstar)
          ((4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = dareClosedCost A B R H Xstar := by
      have hcost_eq : dareClosedCost A B R H Xstar = 1 := by
        rw [dareClosedCost_def]; simp [Xstar, H]
      rw [hTstar_eq, hcost_eq, Matrix.hermitianSteinMap_apply, hA_conj]
      dsimp [A]
      refine Matrix.ext fun i j ↦ ?_
      revert i j
      simp [Fin.forall_fin_two, Complex.real_smul]
      norm_num
    exact (hTstar_schur.eq_hermitianSteinSeries_of_hermitianSteinMap_eq hstein_43).symm
  have hX₀_ge_XpM : (X₀ - XpM).PosSemidef := by
    have hanti := (thm3p2_ii hR hH hTstar_rho).2.1
    have hXk_psd := (thm3p2_ii hR hH hTstar_rho).1
    have hsub0 := Matrix.posSemidef_sub_hermitianLoewnerLim_antitone
      (M := (0 : Matrix (Fin 2) (Fin 2) ℂ)) hanti (fun k ↦ by simpa using hXk_psd k) 0
    simpa [dareFPI_zero] using hsub0
  have hX₀_ge_S : (X₀ - S).PosSemidef :=
    (show X₀ - S = (X₀ - XpM) + (XpM - S) by abel) ▸ hX₀_ge_XpM.add hXpM_ge
  have hdiag := (Complex.nonneg_iff.mp (hX₀_ge_S.diag_nonneg (i := 0))).1
  rw [hX₀_eq, hS_coe] at hdiag
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
    smul_eq_mul, mul_one] at hdiag
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hdiag
  linarith

end Theorem3p2

/-! ### 4. Four-way stabilizability equivalence and comparison proposition -/

section Theorem3p3AndComparison

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma exists_add_rankOne_almostStabilizing_of_not_isComplexStabilizable
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X : Matrix n n ℂ}
    (hR : R.PosDef) (hX : IsAlmostStabilizingSol A B R H X)
    (hnot : ¬ Matrix.IsComplexStabilizable A B) :
    ∃ Δ : Matrix n n ℂ,
      Δ.PosSemidef ∧ Δ ≠ 0 ∧ IsAlmostStabilizingSol A B R H (X + Δ) := by
  have hpbh : ∃ (lam : ℂ) (v : n → ℂ), 1 ≤ ‖lam‖ ∧ v ≠ 0 ∧ Aᴴ *ᵥ v = lam • v ∧ Bᴴ *ᵥ v = 0 := by
    have := mt Matrix.isComplexStabilizable_iff_forall_eigenvector_conjTranspose.mpr hnot
    push Not at this
    exact this
  obtain ⟨lam, y, hlam_ge, hy_ne, hAy, hBy⟩ := hpbh
  have hT_conj_eig : (dareClosedLoop A B R X)ᴴ *ᵥ y = lam • y := by
    rw [dareClosedLoop_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hBy, Matrix.mulVec_zero, sub_zero, hAy]
  have hlam_spec_T : star lam ∈ spectrum ℂ (dareClosedLoop A B R X) := by
    rw [← mem_spectrum_conjTranspose_iff]
    exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨y, hy_ne, hT_conj_eig⟩
  have hlam_le1 : ‖lam‖ ≤ 1 := by
    have hle := norm_le_spectralRadiusReal hlam_spec_T
    rw [norm_star] at hle
    exact hle.trans hX.2
  have hlam_eq1 : ‖lam‖ = 1 := le_antisymm hlam_le1 hlam_ge
  let Ycol : Matrix n (Fin 1) ℂ := Matrix.of fun i _ ↦ y i
  let Δ : Matrix n n ℂ := Ycol * Ycolᴴ
  have hΔ_psd : Δ.PosSemidef := by
    simpa [Δ] using Matrix.posSemidef_conjTranspose_mul_self Ycolᴴ
  have hΔ_ne0 : Δ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    intro h0
    have hent := congrFun (congrFun h0 i₀) i₀
    simp only [Δ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply, Matrix.of_apply, Ycol, Matrix.zero_apply,
      RCLike.star_def] at hent
    exact hi₀ (Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp (by
      rwa [Complex.mul_conj] at hent)))
  have hBY_zero : Bᴴ * Ycol = 0 := by
    ext k _
    have h := congrFun hBy k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ycol] using h
  have hBΔ_zero : Bᴴ * Δ = 0 := by
    dsimp [Δ]; rw [← Matrix.mul_assoc, hBY_zero, Matrix.zero_mul]
  have hΔB_zero : Δ * B = 0 := by
    have h := congrArg Matrix.conjTranspose hBΔ_zero
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΔ_psd.isHermitian.eq,
      Matrix.conjTranspose_zero] at h
  have hS_eq : R + Bᴴ * (X + Δ) * B = R + Bᴴ * X * B := by
    rw [Matrix.mul_add, Matrix.add_mul, hBΔ_zero, Matrix.zero_mul, add_zero]
  have hX_dom : inDareDom B R X := (mem_dareSolSet_iff.mp hX.1).1
  have hXΔ_dom : inDareDom B R (X + Δ) := by
    rw [inDareDom_iff, hS_eq]
    exact ⟨hX.isHermitian.add hΔ_psd.isHermitian, (inDareDom_iff.mp hX_dom).2⟩
  have hF_eq : dareGain A B R (X + Δ) = dareGain A B R X := by
    rw [dareGain_def, dareGain_def, hS_eq, Matrix.mul_add,
      Matrix.mul_assoc _ Bᴴ Δ, hBΔ_zero, Matrix.mul_zero, add_zero]
  have hT_eq : dareClosedLoop A B R (X + Δ) = dareClosedLoop A B R X := by
    rw [dareClosedLoop_def, dareClosedLoop_def, hF_eq]
  have hTY : (dareClosedLoop A B R X)ᴴ * Ycol = lam • Ycol := by
    ext i _
    have h := congrFun hT_conj_eig i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ycol] using h
  have hYT : Ycolᴴ * dareClosedLoop A B R X = (star lam) • Ycolᴴ := by
    have h := congrArg Matrix.conjTranspose hTY
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul]
      at h
  have hlam_star : lam * star lam = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_eq1]
    norm_num
  have hTΔT : (dareClosedLoop A B R X)ᴴ * Δ * dareClosedLoop A B R X = Δ := by
    calc (dareClosedLoop A B R X)ᴴ * (Ycol * Ycolᴴ) * dareClosedLoop A B R X
        = ((dareClosedLoop A B R X)ᴴ * Ycol) * (Ycolᴴ * dareClosedLoop A B R X) := by
          simp only [Matrix.mul_assoc]
      _ = (lam • Ycol) * ((star lam) • Ycolᴴ) := by rw [hTY, hYT]
      _ = (lam * star lam) • Δ := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = Δ := by rw [hlam_star, one_smul]
  have hdiff : (X + Δ) - X ∈ steinDiffSolSet A B R (X + Δ) X := by
    rw [add_sub_cancel_left, mem_steinDiffSolSet_iff]
    refine ⟨hΔ_psd.isHermitian, ?_⟩
    rw [Matrix.hermitianSteinMap_apply, hT_eq, hTΔT, sub_self, darePairK_def, dareQuadK_def, hF_eq]
    simp
  have hXΔ_sol : X + Δ ∈ dareSolSet A B R H := lem2p7_ii A hR hX.1 hXΔ_dom hdiff
  exact ⟨Δ, hΔ_psd, hΔ_ne0, hXΔ_sol, hT_eq ▸ hX.2⟩

/-- **Theorem 3.3, equivalence (i) ↔ (ii)**: `(A, B)` is complex stabilizable
if and only if there exists Hermitian `Xstar` with
`spectralRadiusReal (dareClosedLoop A B R Xstar) < 1`. -/
theorem thm3p3_i_iff_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    (H : Matrix n n ℂ) (hR : R.PosDef) (hH : H.PosSemidef) :
    Matrix.IsComplexStabilizable A B ↔
      ∃ Xstar : Matrix n n ℂ,
        Xstar.IsHermitian ∧ spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 := by
  constructor
  · intro hstab
    obtain ⟨F, hF⟩ := Matrix.isComplexStabilizable_iff.mp hstab
    let A_F := dareFeedbackMat A B F
    let H_F := dareCostMat H R F
    have hAF_schur : A_F.IsComplexSchurStable := by
      dsimp [A_F]; rw [dareFeedbackMat_def]; exact Matrix.isComplexSchurStable_iff.mpr hF
    have hHF_psd : H_F.PosSemidef := posSemidef_dareCostMat hH hR.posSemidef F
    let Xstar := Matrix.hermitianSteinSeries A_F H_F
    have hXstar_psd : Xstar.PosSemidef := hAF_schur.posSemidef_hermitianSteinSeries hHF_psd
    have hXstar_dom : inDareDom B R Xstar := inDareDom_of_posSemidef hR B hXstar_psd
    refine ⟨Xstar, hXstar_psd.isHermitian, ?_⟩
    by_cases hne : Nonempty n
    · have h1 := lem2p1_i A H F hR hXstar_dom
      have h2 := (lem2p1_ii A H Xstar hR hXstar_dom).1
      rw [darePairK_self, add_zero] at h2
      have hstein_AF : Matrix.hermitianSteinMap A_F Xstar = H_F :=
        hAF_schur.hermitianSteinMap_hermitianSteinSeries H_F
      rw [hstein_AF, sub_self, zero_add] at h1
      let Tstar := dareClosedLoop A B R Xstar
      let Q := dareQuadK A B R F Xstar
      have hRXstar : (R + Bᴴ * Xstar * B).PosDef :=
        posDef_add_conj_of_posSemidef hR B hXstar_psd
      have hQ_psd : Q.PosSemidef := posSemidef_dareQuadK A B F hRXstar.posSemidef
      have hstein_ge : (Matrix.hermitianSteinMap Tstar Xstar - Q).PosSemidef := by
        have heq : Matrix.hermitianSteinMap Tstar Xstar - Q = dareClosedCost A B R H Xstar := by
          calc Matrix.hermitianSteinMap Tstar Xstar - Q
              = (Matrix.hermitianSteinMap Tstar Xstar - dareClosedCost A B R H Xstar - Q) +
                  dareClosedCost A B R H Xstar := by abel
            _ = dareClosedCost A B R H Xstar := by rw [← h2, h1, sub_self, zero_add]
        exact heq ▸ posSemidef_dareClosedCost A B Xstar hH hR.posSemidef
      have hker : ∀ v : n → ℂ, Q *ᵥ v = 0 → (Tstar - A_F) *ᵥ v = 0 := fun v hv ↦ by
        have hFv : (F - dareGain A B R Xstar) *ᵥ v = 0 :=
          posSemidef_of_dareQuadK_mulVec_eq_zero hRXstar hv
        have hdiff : Tstar - A_F = B * (F - dareGain A B R Xstar) := by
          dsimp [Tstar, A_F]
          rw [dareClosedLoop_def, dareFeedbackMat_def, Matrix.mul_sub]
          abel
        rw [hdiff, ← Matrix.mulVec_mulVec, hFv, Matrix.mulVec_zero]
      have hAF_rho : spectralRadiusReal A_F < 1 :=
        (isComplexSchurStable_iff_spectralRadiusReal_lt_one A_F).mp hAF_schur
      exact lem2p2_ii hXstar_psd hQ_psd hstein_ge hker (Or.inl hAF_rho)
    · have : IsEmpty n := not_nonempty_iff.mp hne
      rw [Subsingleton.elim (dareClosedLoop A B R Xstar) 0, spectralRadiusReal_zero]
      exact zero_lt_one
  · rintro ⟨Xstar, _, hTstar⟩
    have hschur : (dareClosedLoop A B R Xstar).IsComplexSchurStable :=
      (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hTstar
    refine Matrix.isComplexStabilizable_iff.mpr ⟨dareGain A B R Xstar, ?_⟩
    rw [← dareClosedLoop_def]
    exact Matrix.isComplexSchurStable_iff.mp hschur

/-- **Theorem 3.3, equivalence (i) ↔ (iii)**: `(A, B)` is complex stabilizable
if and only if the DARE has a unique almost stabilizing solution. -/
theorem thm3p3_i_iff_iii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    Matrix.IsComplexStabilizable A B ↔
      ∃! X : Matrix n n ℂ, IsAlmostStabilizingSol A B R H X := by
  constructor
  · intro hstab
    obtain ⟨Xstar, _, hTstar⟩ := (thm3p3_i_iff_ii H hR hH).mp hstab
    obtain ⟨_, _, _, hX_sol, hX_psd, hX_max, _⟩ := thm3p2_ii hR hH hTstar
    obtain ⟨_, hX_rho⟩ := thm3p2_iii hR hH hTstar
    let XpM := Matrix.hermitianLoewnerLim
      (dareFPI A (dareG B R) H
        (Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)))
    refine ⟨XpM, ⟨hX_sol, hX_rho⟩, fun Xhat hXhat ↦ ?_⟩
    have hXpM_ge_Xhat : (XpM - Xhat).PosSemidef := hX_max Xhat hXhat.1
    have hXhat_ge_XpM : (Xhat - XpM).PosSemidef := by
      let Δ := Xhat - XpM
      let That := dareClosedLoop A B R Xhat
      obtain ⟨hRX_pd, _⟩ := thm2p3 hR hH (dareSolSet_subset_dareSuperSet A B R H hX_sol)
      have hK_quad : darePairK A B R Xhat XpM =
          (Δ * That)ᴴ * (B * (R + Bᴴ * XpM * B)⁻¹ * Bᴴ) * (Δ * That) :=
        darePairK_eq_closedLoop_quad A hR.isHermitian (mem_dareSolSet_iff.mp hXhat.1).1
          (mem_dareSolSet_iff.mp hX_sol).1
      have hdiff := lem2p7_i A hR hX_sol hXhat.1
      obtain ⟨hΔ_her, hΔ_stein⟩ := mem_steinDiffSolSet_iff.mp hdiff
      let Q₁ : Matrix n n ℂ := B * (R + Bᴴ * XpM * B)⁻¹ * Bᴴ
      have hQ₁_psd : Q₁.PosSemidef := by
        simpa only [Q₁, Matrix.conjTranspose_conjTranspose] using
          hRX_pd.inv.posSemidef.conjTranspose_mul_mul_same Bᴴ
      have hstein_ge :
          (Matrix.hermitianSteinMap That Δ - (Δ * That)ᴴ * Q₁ * (Δ * That)).PosSemidef := by
        rw [hΔ_stein, hK_quad, sub_self]
        exact Matrix.PosSemidef.zero
      have hThat_stab : Matrix.IsComplexStabilizable That B := by
        dsimp [That]
        rw [dareClosedLoop_def, Matrix.isComplexStabilizable_sub_mul_iff]
        exact hstab
      have hunit : ∀ lam ∈ spectrum ℂ That, ‖lam‖ = 1 →
          LinearMap.ker (Thatᴴ - star lam • 1).mulVecLin ⊓ LinearMap.ker Q₁.mulVecLin = ⊥ := by
        intro lam _ hlam_norm
        rw [eq_bot_iff]
        rintro v ⟨hv_kerT, hv_kerQ⟩
        have hTv : Thatᴴ *ᵥ v = star lam • v := by
          have h := LinearMap.mem_ker.mp hv_kerT
          rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            sub_eq_zero] at h
          exact h
        have hQv : Q₁ *ᵥ v = 0 := LinearMap.mem_ker.mp hv_kerQ
        have hBv : Bᴴ *ᵥ v = 0 := by
          have hre : (star (Bᴴ *ᵥ v) ⬝ᵥ ((R + Bᴴ * XpM * B)⁻¹ *ᵥ (Bᴴ *ᵥ v))).re = 0 := by
            have h1 : star (Bᴴ *ᵥ v) ⬝ᵥ ((R + Bᴴ * XpM * B)⁻¹ *ᵥ (Bᴴ *ᵥ v)) =
                star v ⬝ᵥ (Q₁ *ᵥ v) := by
              calc star (Bᴴ *ᵥ v) ⬝ᵥ ((R + Bᴴ * XpM * B)⁻¹ *ᵥ (Bᴴ *ᵥ v))
                  = (star v ᵥ* B) ⬝ᵥ ((R + Bᴴ * XpM * B)⁻¹ *ᵥ (Bᴴ *ᵥ v)) := by
                      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
                _ = star v ⬝ᵥ (B *ᵥ ((R + Bᴴ * XpM * B)⁻¹ *ᵥ (Bᴴ *ᵥ v))) :=
                      (Matrix.dotProduct_mulVec _ _ _).symm
                _ = star v ⬝ᵥ (Q₁ *ᵥ v) := by
                      dsimp [Q₁]
                      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [h1, hQv, dotProduct_zero, Complex.zero_re]
          by_contra hne
          exact absurd hre (hRX_pd.inv.re_dotProduct_pos hne).ne'
        by_contra hv0
        exact Matrix.isComplexStabilizable_iff_forall_eigenvector_conjTranspose.mp hThat_stab
          (star lam) v (by rw [norm_star, hlam_norm]) hv0 hTv hBv
      exact lem2p5_eigenspace hXhat.2 hQ₁_psd hΔ_her hstein_ge hunit
    exact posSemidef_antisymm hXhat_ge_XpM hXpM_ge_Xhat
  · rintro ⟨X, hX, huniq⟩
    by_contra hnot
    obtain ⟨Δ, _, hΔ_ne0, hXΔ⟩ :=
      exists_add_rankOne_almostStabilizing_of_not_isComplexStabilizable hR hX hnot
    have heq := huniq (X + Δ) hXΔ
    exact hΔ_ne0 (by simpa using congrArg (· - X) heq)

/-- **Theorem 3.3, equivalence (i) ↔ (iv)**: `(A, B)` is complex stabilizable
if and only if the DARE has a maximal and almost stabilizing solution. -/
theorem thm3p3_i_iff_iv {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    Matrix.IsComplexStabilizable A B ↔
      ∃ X : Matrix n n ℂ,
        IsAlmostStabilizingSol A B R H X ∧ ∀ S ∈ dareSolSet A B R H, (X - S).PosSemidef := by
  constructor
  · intro hstab
    obtain ⟨Xstar, _, hTstar⟩ := (thm3p3_i_iff_ii H hR hH).mp hstab
    obtain ⟨_, _, _, hX_sol, _, hX_max, _⟩ := thm3p2_ii hR hH hTstar
    obtain ⟨_, hX_rho⟩ := thm3p2_iii hR hH hTstar
    exact ⟨_, ⟨hX_sol, hX_rho⟩, hX_max⟩
  · rintro ⟨X, hX, hmax⟩
    by_contra hnot
    obtain ⟨Δ, hΔ_psd, hΔ_ne0, hXΔ⟩ :=
      exists_add_rankOne_almostStabilizing_of_not_isComplexStabilizable hR hX hnot
    have hneg_Δ : (-Δ).PosSemidef := by
      have h := hmax (X + Δ) hXΔ.1
      rwa [show X - (X + Δ) = -Δ by abel] at h
    have hΔ0 : Δ = 0 := posSemidef_antisymm (by simpa using hΔ_psd) (by simpa using hneg_Δ)
    exact hΔ_ne0 hΔ0

/-- **Theorem 3.3**: four-way equivalence for complex stabilizability of
`(A, B)`. -/
theorem thm3p3 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef) :
    List.TFAE [
      Matrix.IsComplexStabilizable A B,
      ∃ Xstar : Matrix n n ℂ,
        Xstar.IsHermitian ∧ spectralRadiusReal (dareClosedLoop A B R Xstar) < 1,
      ∃! X : Matrix n n ℂ, IsAlmostStabilizingSol A B R H X,
      ∃ X : Matrix n n ℂ,
        IsAlmostStabilizingSol A B R H X ∧ ∀ S ∈ dareSolSet A B R H, (X - S).PosSemidef
    ] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  have h12 := thm3p3_i_iff_ii (A := A) (B := B) H hR hH
  have h13 := thm3p3_i_iff_iii (A := A) (B := B) hR hH
  have h14 := thm3p3_i_iff_iv (A := A) (B := B) hR hH
  exact ⟨h12, h12.symm.trans h13, h13.symm.trans h14, List.tfae_singleton _⟩

/-- **Unnumbered Proposition** (`MaxSolDARE_1022_arxiv.tex` lines 1078–1085): if `Xs` is the unique
almost stabilizing solution of the DARE, then:
1. `Xs` coincides with the maximal solution `XpM ≥ 0` from Theorem 3.2;
2. the minimal positive semidefinite solution `Xpm` from Theorem 3.1 exists, with `Xs = Xpm` if
   `spectralRadiusReal (dareClosedLoop A B R Xpm) ≤ 1` and `Xpm ≠ Xs` if
   `1 < spectralRadiusReal (dareClosedLoop A B R Xpm)`. -/
theorem prop_positiveExtremal_comparison {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Xs : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (huniq : ∀ X : Matrix n n ℂ, IsAlmostStabilizingSol A B R H X → X = Xs)
    (hXs : IsAlmostStabilizingSol A B R H Xs) :
    let Xpm := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H 0)
    Xs.PosSemidef ∧
      (∀ S ∈ dareSolSet A B R H, (Xs - S).PosSemidef) ∧
      (∃ Xstar : Matrix n n ℂ,
        Xstar.IsHermitian ∧ spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 ∧
          Matrix.hermitianLoewnerLim
            (dareFPI A (dareG B R) H
              (Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar)
                (dareClosedCost A B R H Xstar))) = Xs) ∧
      Xpm ∈ dareSolSet A B R H ∧
      Xpm.PosSemidef ∧
      (∀ S ∈ dareSuperSet A B R H, S.PosSemidef → (S - Xpm).PosSemidef) ∧
      (spectralRadiusReal (dareClosedLoop A B R Xpm) ≤ 1 → Xs = Xpm) ∧
      (1 < spectralRadiusReal (dareClosedLoop A B R Xpm) → Xpm ≠ Xs) := by
  intro Xpm
  have hstab : Matrix.IsComplexStabilizable A B :=
    (thm3p3_i_iff_iii hR hH).mpr ⟨Xs, hXs, huniq⟩
  obtain ⟨Xstar, hXstar_her, hTstar⟩ := (thm3p3_i_iff_ii H hR hH).mp hstab
  obtain ⟨_, _, _, hXpM_sol, hXpM_psd, hXpM_max, _⟩ := thm3p2_ii hR hH hTstar
  obtain ⟨_, hXpM_rho⟩ := thm3p2_iii hR hH hTstar
  let XpM := Matrix.hermitianLoewnerLim
    (dareFPI A (dareG B R) H
      (Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)))
  have hXpM_eq_Xs : XpM = Xs := huniq XpM ⟨hXpM_sol, hXpM_rho⟩
  have hXs_psd : Xs.PosSemidef := hXpM_eq_Xs ▸ hXpM_psd
  have hXs_max : ∀ S ∈ dareSolSet A B R H, (Xs - S).PosSemidef := hXpM_eq_Xs ▸ hXpM_max
  have hnonempty : ∃ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H ∧ S.PosSemidef :=
    ⟨Xs, dareSolSet_subset_dareSuperSet A B R H hXs.1, hXs_psd⟩
  obtain ⟨_, _, _, hXpm_sol, hXpm_psd, hXpm_min, _⟩ :=
    thm3p1 hR hH hnonempty Matrix.PosSemidef.zero (by simpa using hH)
  refine ⟨hXs_psd, hXs_max, ⟨Xstar, hXstar_her, hTstar, hXpM_eq_Xs⟩,
    hXpm_sol, hXpm_psd, hXpm_min, ?_, ?_⟩
  · intro hle
    exact (huniq Xpm ⟨hXpm_sol, hle⟩).symm
  · intro hgt heq
    rw [heq] at hgt
    linarith [hXs.2]

/-- **Introduction (`L112`, repaired $\mathcal{R}_= \cap \mathbb{N}_n$ uniqueness)**: under
`R > 0`, complex stabilizability of `(A, B)`, and complex detectability of `(A, C)` with
`H = Cᴴ * C`, every positive semidefinite DARE solution `X ∈ dareSolSet A B R H` is stabilizing
(`spectralRadiusReal (dareClosedLoop A B R X) < 1`) and equals the unique almost stabilizing
solution `Xs` (`{X | X ∈ dareSolSet A B R H ∧ X.PosSemidef} = {Xs}`), whereas
`dareSuperSet A B R H ∩ PSD` can be unbounded above (`thm3p2_superSet_unbounded_counterexample`).
-/
theorem intro_L112_solSet_inter_psd_eq_singleton {p : Type*} [Fintype p]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {C : Matrix p n ℂ}
    (hR : R.PosDef) (hstab : Matrix.IsComplexStabilizable A B)
    (hdet : Matrix.IsComplexDetectable A C) :
    let H := Cᴴ * C
    ∃ Xs : Matrix n n ℂ,
      Xs ∈ dareSolSet A B R H ∧ Xs.PosSemidef ∧
        spectralRadiusReal (dareClosedLoop A B R Xs) < 1 ∧
        {X : Matrix n n ℂ | X ∈ dareSolSet A B R H ∧ X.PosSemidef} = {Xs} := by
  intro H
  classical
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self C
  obtain ⟨Xs, hXs, huniq⟩ := (thm3p3_i_iff_iii hR hH).mp hstab
  have hXs_psd : Xs.PosSemidef := (prop_positiveExtremal_comparison hR hH huniq hXs).1
  have hcl_schur : ∀ X : Matrix n n ℂ, X ∈ dareSolSet A B R H → X.PosSemidef →
      spectralRadiusReal (dareClosedLoop A B R X) < 1 := by
    intro X hX_sol hX_psd
    rw [← isComplexSchurStable_iff_spectralRadiusReal_lt_one,
      Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro lam hlam
    by_contra hnot
    have hlam_ge : 1 ≤ ‖lam‖ := not_lt.mp hnot
    obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    let T := dareClosedLoop A B R X
    have hstein := stein_closedLoop_self_of_mem_dareSolSet A hR hX_sol
    have hquad_lhs : (star v ⬝ᵥ (Matrix.hermitianSteinMap T X *ᵥ v)).re =
        (1 - ‖lam‖ ^ 2) * (star v ⬝ᵥ (X *ᵥ v)).re := by
      have hsub := Matrix.star_dotProduct_hermitianSteinMap_mulVec T X v
      have hTv_dot : star (T *ᵥ v) ⬝ᵥ (X *ᵥ (T *ᵥ v)) =
          ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (X *ᵥ v)) := by
        rw [show T *ᵥ v = lam • v from hv_eig, star_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hlam_sq : star lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        calc lam * (star lam * (star v ⬝ᵥ (X *ᵥ v)))
            = (star lam * lam) * (star v ⬝ᵥ (X *ᵥ v)) := by ring
          _ = ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (X *ᵥ v)) := by rw [hlam_sq]
      rw [← hsub, hTv_dot]
      have hcomb : star v ⬝ᵥ (X *ᵥ v) - ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (X *ᵥ v)) =
          ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (X *ᵥ v)) := by
        push_cast; ring
      rw [hcomb, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hle0 : (star v ⬝ᵥ (Matrix.hermitianSteinMap T X *ᵥ v)).re ≤ 0 := by
      rw [hquad_lhs]
      have h1 : 1 - ‖lam‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg lam]
      exact mul_nonpos_of_nonpos_of_nonneg h1 (hX_psd.re_dotProduct_nonneg v)
    have hCv_dot : (star v ⬝ᵥ (H *ᵥ v)) = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
      dsimp [H]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hKv_dot : star v ⬝ᵥ (darePairK A B R X 0 *ᵥ v) =
        star (dareGain A B R X *ᵥ v) ⬝ᵥ (R *ᵥ (dareGain A B R X *ᵥ v)) := by
      rw [darePairK_zero_right, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hrhs_eq : (star v ⬝ᵥ (Matrix.hermitianSteinMap T X *ᵥ v)).re =
        (star (C *ᵥ v) ⬝ᵥ (C *ᵥ v)).re +
          (star (dareGain A B R X *ᵥ v) ⬝ᵥ (R *ᵥ (dareGain A B R X *ᵥ v))).re := by
      rw [hstein, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hCv_dot, hKv_dot]
    have hCv_nn : 0 ≤ (star (C *ᵥ v) ⬝ᵥ (C *ᵥ v)).re := by
      rw [← hCv_dot]
      exact hH.re_dotProduct_nonneg v
    have hKv_nn : 0 ≤ (star (dareGain A B R X *ᵥ v) ⬝ᵥ (R *ᵥ (dareGain A B R X *ᵥ v))).re :=
      hR.posSemidef.re_dotProduct_nonneg _
    have hCv0_re : (star (C *ᵥ v) ⬝ᵥ (C *ᵥ v)).re = 0 := by linarith
    have hKv0_re : (star (dareGain A B R X *ᵥ v) ⬝ᵥ (R *ᵥ (dareGain A B R X *ᵥ v))).re = 0 := by
      linarith
    have hCv0 : C *ᵥ v = 0 := by
      have hnorm : ‖WithLp.toLp 2 (C *ᵥ v)‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq, ← hCv0_re, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖(C *ᵥ v) i‖ ^ 2 = (star ((C *ᵥ v) i) * (C *ᵥ v) i).re
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    have hFv0 : dareGain A B R X *ᵥ v = 0 := by
      by_contra hne
      exact absurd hKv0_re (hR.re_dotProduct_pos hne).ne'
    have hAv : A *ᵥ v = lam • v := by
      have hdecomp : A = T + B * dareGain A B R X := by
        dsimp [T]; rw [dareClosedLoop_def]; abel
      rw [hdecomp, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hFv0, Matrix.mulVec_zero, add_zero]
      exact hv_eig
    exact Matrix.isComplexDetectable_iff_forall_eigenvector.mp hdet lam v hlam_ge hv_ne hAv hCv0
  refine ⟨Xs, hXs.1, hXs_psd, hcl_schur Xs hXs.1 hXs_psd, ?_⟩
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hX_sol, hX_psd⟩ ↦ huniq X ⟨hX_sol, (hcl_schur X hX_sol hX_psd).le⟩, ?_⟩
  rintro rfl
  exact ⟨hXs.1, hXs_psd⟩

end Theorem3p3AndComparison

end Papers.arxiv_2111_08923
