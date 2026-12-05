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

public import Papers.arxiv_2111_08923.DualDARE
public import Papers.arxiv_2111_08923.PositiveExtremal

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Negative Semidefinite Extremal Solutions via the First Dual DARE

Section 3.2.1 of Chiang and Fan (`arXiv:2111.08923v1`)
under standard Lean axioms:

1. **Feedback-initialized nonincreasing DARE FPI** (`dareFPI_nonincreasing_of_feedback`): given any
   stabilizing feedback `F` (`(dareFeedbackMat A B F).IsComplexSchurStable`), the FPI starting from
   `X₀ = Matrix.hermitianSteinSeries (dareFeedbackMat A B F) (dareCostMat H R F)` decreases
   monotonically in the Loewner order to the maximal DARE solution `XpM` with closed-loop Schur
   stability at every iterate and R-linear convergence rate `ρ(T_{XpM})^2` when `ρ(T_{XpM}) < 1`.
2. **Negative semidefinite extremal solutions via $\mathcal{D}_1$**:
   - Part (i) (`thm3p1_dual_i`): when $\mathcal{D}_\ge^{(1)} \cap \mathbb{N}_n \neq \emptyset$ and
     $0 \le Y_0 \le \widehat{H}$, the first dual FPI increases monotonically to $-X_{-,M}$ with
     R-linear convergence rate $\rho_{\mathbb{D}}(T_{X_{-,M}}^{-1})^2 < 1$.
   - Part (ii) (`thm3p1_dual_ii`): when $\mathrm{rank}[A - \lambda I \;\; B] = n$ on
     $0 < |\lambda| \le 1$, for any Schur-stabilizing gain $\widehat{F}$ of $(\widehat{A},
     \widehat{B})$ and repaired initial iterate
     $Y_0 = \mathcal{S}_{\widehat{A}_{\widehat{F}}}^{-1}(\widehat{H} +
     \widehat{F}^{\mathrm{H}} \widehat{R} \widehat{F})$, the first dual FPI decreases monotonically
     to $-X_{-,m}$, where $X_{-,m} \le 0$ is the minimal solution in $\mathcal{R}_=$ and satisfies
     $\mu(T_{X_{-,m}}) \ge 1$ and convergence rate bounded by
     $\rho(T_{X_{-,m}}^{-1})^2 = \mu(T_{X_{-,m}})^{-2} \le 1$.
3. **Source discrepancy counterexamples** (`thm3p1_dual_L923_counterexample`,
   `thm3p1_dual_L925_counterexample`, `thm3p1_dual_L926_counterexample`): explicit `Fin 2`
   witnesses refuting the missing inverse `S_{Ahat_Fhat}(Hhat_Fhat)` (`L923`), the missing minus
   sign `μ(T_{X_{-,m}})^2 ≤ 1` (`L925`), and `R` for `\widehat{R}` (`L926`).

## Main declarations

- `Papers.arxiv_2111_08923.dareFPI_nonincreasing_of_feedback`.
- `Papers.arxiv_2111_08923.thm3p1_dual_i`,
  `Papers.arxiv_2111_08923.thm3p1_dual_ii`, `Papers.arxiv_2111_08923.thm3p1_dual`.
- `Papers.arxiv_2111_08923.thm3p1_dual_L923_counterexample`,
  `Papers.arxiv_2111_08923.thm3p1_dual_L925_counterexample`,
  `Papers.arxiv_2111_08923.thm3p1_dual_L926_counterexample`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{sec3p4}` (`L900–928`): Section 3.2.1 and `\label{thm3p1-dual}`.

## Formalization notes

- `L923`: missing `^{-1}` in $Y_0 = \mathcal{S}_{\widehat{A}_{\widehat{F}}}(%
  \widehat{H}_{\widehat{F}})$ (`thm3p1_dual_L923_counterexample`).
- `L925`: missing minus sign in $\mu(T_{X_{-,m}})^2 \le 1$ (`thm3p1_dual_L925_counterexample`).
- `L926`: $R$ written instead of $\widehat{R}$ in $\widehat{H}_{\widehat{F}}$
  (`thm3p1_dual_L926_counterexample`).
See `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

/-! ### 1. Private continuity, order, and closed-loop helpers -/

section Helpers

variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma tendsto_matrix_mul {p q r : Type*} [Fintype q]
    {f : ℕ → Matrix p q ℂ} {g : ℕ → Matrix q r ℂ} {M : Matrix p q ℂ} {N : Matrix q r ℂ}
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
private lemma tendsto_dareClosedLoop_of_tendsto [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {Xlim : Matrix n n ℂ}
    {X : ℕ → Matrix n n ℂ} (hS : IsUnit (R + Bᴴ * Xlim * B)) (hlim : Tendsto X atTop (𝓝 Xlim)) :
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

omit [DecidableEq n] in
private lemma posSemidef_of_dareQuadK_mulVec_eq_zero [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {X : Matrix n n ℂ}
    (hRX : (R + Bᴴ * X * B).PosDef) {F : Matrix m n ℂ} {v : n → ℂ}
    (hv : dareQuadK A B R F X *ᵥ v = 0) : (F - dareGain A B R X) *ᵥ v = 0 := by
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

private lemma matrixRootFactor_le_one_of_tendsto {X : ℕ → Matrix n n ℂ} {Xlim : Matrix n n ℂ}
    (hlim : Tendsto X atTop (𝓝 Xlim)) : matrixRootFactor X Xlim ≤ ENNReal.ofReal 1 := by
  have hnorm : Tendsto (fun k ↦ ‖X k - Xlim‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hev : ∀ᶠ k in atTop, ‖X k - Xlim‖ ≤ 1 * (1 : ℝ) ^ k :=
    (hnorm.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ by simpa using hk.le
  exact matrixRootFactor_le_of_eventually_norm_sub_le zero_le_one hev

private lemma spectralRadiusReal_conj_eq {A P : Matrix n n ℂ} (hP : IsUnit P) :
    spectralRadiusReal (P * A * P⁻¹) = spectralRadiusReal A := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hspec : spectrum ℂ (P * A * P⁻¹) = spectrum ℂ A := by
    ext lam
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, show lam • (1 : Matrix n n ℂ) -
        P * A * P⁻¹ = P * (lam • 1 - A) * P⁻¹ by
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv P hdetP],
      IsUnit.mul_iff, and_iff_left (isUnit_nonsing_inv hP), and_iff_right hP]
  simp [spectralRadiusReal_def, spectralRadius_eq_of_unital, hspec]

private lemma spectralRadiusInOpenUnitDisk_conj_eq {A P : Matrix n n ℂ} (hP : IsUnit P) :
    (P * A * P⁻¹).spectralRadiusInOpenUnitDisk = A.spectralRadiusInOpenUnitDisk := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hspec : spectrum ℂ (P * A * P⁻¹) = spectrum ℂ A := by
    ext lam
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, show lam • (1 : Matrix n n ℂ) -
        P * A * P⁻¹ = P * (lam • 1 - A) * P⁻¹ by
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv P hdetP],
      IsUnit.mul_iff, and_iff_left (isUnit_nonsing_inv hP), and_iff_right hP]
  simp [Matrix.spectralRadiusInOpenUnitDisk_def, hspec]

end Helpers

/-! ### 2. Feedback-initialized nonincreasing DARE FPI (`L688`, `L923`, `L1335`) -/

section FeedbackFPI

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Starting from $X_0 = \mathcal{S}_{A_F}^{-1}(H_F)$ where $A_F = A - B F$ is Schur stable and
$H_F = H + F^{\mathrm{H}} R F$ (`R > 0`, `H ≥ 0`), the FPI `dareFPI A (dareG B R) H X₀` generates a
nonincreasing PSD sequence converging to the maximal element `XpM` of `dareSolSet A B R H`, with
`spectralRadiusReal (dareClosedLoop A B R (X k)) < 1` for every `k`, `spectralRadiusReal
(dareClosedLoop A B R XpM) ≤ 1`, and R-linear convergence rate `ρ(T_{XpM})^2` whenever
`ρ(T_{XpM}) < 1`. -/
theorem dareFPI_nonincreasing_of_feedback {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} {F : Matrix m n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hF : (dareFeedbackMat A B F).IsComplexSchurStable) :
    let X₀ := Matrix.hermitianSteinSeries (dareFeedbackMat A B F) (dareCostMat H R F)
    let X := dareFPI A (dareG B R) H X₀
    let XpM := Matrix.hermitianLoewnerLim X
    (∀ k : ℕ, (X k).PosSemidef) ∧
      (∀ k : ℕ, (X k - X (k + 1)).PosSemidef) ∧
      Tendsto X atTop (𝓝 XpM) ∧
      XpM ∈ dareSolSet A B R H ∧
      XpM.PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (XpM - S).PosSemidef) ∧
      (∀ k : ℕ, spectralRadiusReal (dareClosedLoop A B R (X k)) < 1) ∧
      spectralRadiusReal (dareClosedLoop A B R XpM) ≤ 1 ∧
      (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
        matrixRootFactor X XpM ≤
            ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
          ConvergesAtLeastRLinearlyTo X XpM) := by
  intro X₀ X XpM
  let G := dareG B R
  let A_F := dareFeedbackMat A B F
  let H_F := dareCostMat H R F
  have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
  have hHF_psd : H_F.PosSemidef := posSemidef_dareCostMat hH hR.posSemidef F
  have hX₀_psd : X₀.PosSemidef := hF.posSemidef_hermitianSteinSeries hHF_psd
  have hX₀_dom : inDareDom B R X₀ := inDareDom_of_posSemidef hR B hX₀_psd
  have hstein_X₀ : Matrix.hermitianSteinMap A_F X₀ = H_F :=
    hF.hermitianSteinMap_hermitianSteinSeries _
  have hX₀_super : X₀ ∈ dareSuperSet A B R H := by
    refine mem_dareSuperSet_iff.mpr ⟨hX₀_dom, ?_⟩
    rw [lem2p1_i A H F hR hX₀_dom, hstein_X₀, sub_self, zero_add]
    exact posSemidef_dareQuadK A B F (posDef_add_conj_of_posSemidef hR B hX₀_psd).posSemidef
  have hXk_psd : ∀ k : ℕ, (X k).PosSemidef := posSemidef_dareFPI A hG_psd hH hX₀_psd
  have hanti : ∀ k : ℕ, (X k - X (k + 1)).PosSemidef := fun k ↦ by
    induction k with
    | zero => simpa [X, dareFPI_succ, dareFPI_zero, dareOp_def] using
        (mem_dareSuperSet_iff.mp hX₀_super).2
    | succ k ih =>
        dsimp [X] at ih ⊢; rw [dareFPI_succ, dareFPI_succ]
        exact dareMap_mono A H hG_psd (hXk_psd (k + 1)) ih
  have hbdd0 : ∀ k : ℕ, (X k - (0 : Matrix n n ℂ)).PosSemidef := fun k ↦ by
    simpa using hXk_psd k
  have hlim : Tendsto X atTop (𝓝 XpM) := Matrix.tendsto_hermitianLoewnerLim_antitone hanti hbdd0
  have hXpM_psd : XpM.PosSemidef :=
    Matrix.posSemidef_hermitianLoewnerLim_antitone Matrix.PosSemidef.zero hanti hbdd0
  have hsub : ∀ k : ℕ, (X k - XpM).PosSemidef := fun k ↦
    Matrix.posSemidef_sub_hermitianLoewnerLim_antitone hanti hbdd0 k
  have hXpM_sol : XpM ∈ dareSolSet A B R H := by
    refine mem_dareSolSet_iff.mpr ⟨inDareDom_of_posSemidef hR B hXpM_psd, ?_⟩
    have hmap := tendsto_dareMap_of_tendsto (A := A) (H := H)
      (isUnit_one_add_mul_of_posSemidef hG_psd hXpM_psd) hlim
    rw [dareOp_def]
    exact tendsto_nhds_unique
      ((hlim.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ dareFPI_succ A G H X₀ k) hmap
  have hmax : ∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (XpM - S).PosSemidef := fun S hS ↦ by
    obtain ⟨hS_dom, hS_eq⟩ := mem_dareSolSet_iff.mp hS
    obtain ⟨hRS_pd, _⟩ := thm2p3 hR hH (dareSolSet_subset_dareSuperSet A B R H hS)
    have hK := lem2p1_i A H F hR hS_dom
    rw [← hS_eq, sub_self] at hK
    have hdiff : (H_F - Matrix.hermitianSteinMap A_F S).PosSemidef := by
      have heq : H_F - Matrix.hermitianSteinMap A_F S = dareQuadK A B R F S := by
        calc H_F - Matrix.hermitianSteinMap A_F S
            = dareQuadK A B R F S - (Matrix.hermitianSteinMap A_F S - H_F + dareQuadK A B R F S) :=
                by abel
          _ = dareQuadK A B R F S := by rw [← hK, sub_zero]
      exact heq ▸ posSemidef_dareQuadK A B F hRS_pd.posSemidef
    have hX₀_ge : (X₀ - S).PosSemidef := by
      rw [hF.eq_hermitianSteinSeries_of_hermitianSteinMap_eq (X := S) rfl]
      exact hF.hermitianSteinSeries_mono hdiff
    have hXk_ge : ∀ k : ℕ, (X k - S).PosSemidef := fun k ↦ by
      induction k with
      | zero => simpa [X] using hX₀_ge
      | succ k ih =>
          dsimp [X]; rw [dareFPI_succ, ← dareOp_def, hS_eq]
          exact dareOp_mono A H hR hS_dom (inDareDom_of_posSemidef hR B (hXk_psd k))
            hRS_pd.posSemidef ih
    exact Matrix.posSemidef_hermitianLoewnerLim_sub_antitone hanti hXk_ge
  have hXk_rho : ∀ k : ℕ, spectralRadiusReal (dareClosedLoop A B R (X k)) < 1 := by
    by_cases hne : Nonempty n
    · intro k
      induction k with
      | zero =>
          let T₀ := dareClosedLoop A B R X₀
          let Q₀ := dareQuadK A B R F X₀
          have hRX₀ : (R + Bᴴ * X₀ * B).PosDef := posDef_add_conj_of_posSemidef hR B hX₀_psd
          have h1 := lem2p1_i A H F hR hX₀_dom
          have h2 := (lem2p1_ii A H X₀ hR hX₀_dom).1
          rw [darePairK_self, add_zero] at h2
          rw [hstein_X₀, sub_self, zero_add] at h1
          have hstein_ge : (Matrix.hermitianSteinMap T₀ X₀ - Q₀).PosSemidef := by
            have heq : Matrix.hermitianSteinMap T₀ X₀ - Q₀ = dareClosedCost A B R H X₀ := by
              calc Matrix.hermitianSteinMap T₀ X₀ - Q₀
                  = (Matrix.hermitianSteinMap T₀ X₀ - dareClosedCost A B R H X₀ - Q₀) +
                      dareClosedCost A B R H X₀ := by abel
                _ = dareClosedCost A B R H X₀ := by rw [← h2, h1, sub_self, zero_add]
            exact heq ▸ posSemidef_dareClosedCost A B X₀ hH hR.posSemidef
          have hker : ∀ v : n → ℂ, Q₀ *ᵥ v = 0 → (T₀ - A_F) *ᵥ v = 0 := fun v hv ↦ by
            have hFv := posSemidef_of_dareQuadK_mulVec_eq_zero hRX₀ hv
            have hdiff : T₀ - A_F = B * (F - dareGain A B R X₀) := by
              dsimp [T₀, A_F]; rw [dareClosedLoop_def, dareFeedbackMat_def, Matrix.mul_sub]; abel
            rw [hdiff, ← Matrix.mulVec_mulVec, hFv, Matrix.mulVec_zero]
          simpa [X] using lem2p2_ii hX₀_psd (posSemidef_dareQuadK A B F hRX₀.posSemidef) hstein_ge
            hker (Or.inl ((isComplexSchurStable_iff_spectralRadiusReal_lt_one A_F).mp hF))
      | succ k ih =>
          let Tp := dareClosedLoop A B R (X k)
          let Tc := dareClosedLoop A B R (X (k + 1))
          let Qk := darePairK A B R (X k) (X (k + 1))
          have hXk_dom : inDareDom B R (X k) := inDareDom_of_posSemidef hR B (hXk_psd k)
          have hXs_dom : inDareDom B R (X (k + 1)) := inDareDom_of_posSemidef hR B (hXk_psd (k + 1))
          have hRXs : (R + Bᴴ * X (k + 1) * B).PosDef :=
            posDef_add_conj_of_posSemidef hR B (hXk_psd (k + 1))
          have hprev := (lem2p1_ii A H (X k) hR hXk_dom).1
          rw [darePairK_self, add_zero] at hprev
          have hXsucc_eq : X (k + 1) = dareOp A B R H (X k) := by
            dsimp [X]; rw [dareFPI_succ, dareOp_def]
          have hprev_eq : X (k + 1) = Tpᴴ * X k * Tp + dareClosedCost A B R H (X k) := by
            have h1 : X k - X (k + 1) =
                (X k - Tpᴴ * X k * Tp) - dareClosedCost A B R H (X k) := by
              simpa [Tp, Matrix.hermitianSteinMap_apply, hXsucc_eq] using hprev
            calc X (k + 1) = X k - (X k - X (k + 1)) := by abel
              _ = Tpᴴ * X k * Tp + dareClosedCost A B R H (X k) := by rw [h1]; abel
          have hstep_prev :
              (Matrix.hermitianSteinMap Tp (X (k + 1)) -
                dareClosedCost A B R H (X k)).PosSemidef := by
            have heq : Matrix.hermitianSteinMap Tp (X (k + 1)) - dareClosedCost A B R H (X k) =
                Tpᴴ * (X k - X (k + 1)) * Tp := by
              calc Matrix.hermitianSteinMap Tp (X (k + 1)) - dareClosedCost A B R H (X k)
                  = (X (k + 1) - dareClosedCost A B R H (X k)) - Tpᴴ * X (k + 1) * Tp := by
                      rw [Matrix.hermitianSteinMap_apply]; abel
                _ = Tpᴴ * X k * Tp - Tpᴴ * X (k + 1) * Tp := by rw [hprev_eq, add_sub_cancel_right]
                _ = Tpᴴ * (X k - X (k + 1)) * Tp := by rw [Matrix.mul_sub, Matrix.sub_mul]
            exact heq ▸ (hanti k).conjTranspose_mul_mul_same Tp
          have h1 := (lem2p1_ii A H (X (k + 1)) hR hXs_dom).1
          have h2 := (lem2p1_ii A H (X k) hR hXs_dom).1
          rw [darePairK_self, add_zero] at h1
          have hstein_ge : (Matrix.hermitianSteinMap Tc (X (k + 1)) - Qk).PosSemidef := by
            have heq : Matrix.hermitianSteinMap Tc (X (k + 1)) - Qk =
                dareClosedCost A B R H (X (k + 1)) +
                  (Matrix.hermitianSteinMap Tp (X (k + 1)) - dareClosedCost A B R H (X k)) := by
              calc Matrix.hermitianSteinMap Tc (X (k + 1)) - Qk
                  = dareClosedCost A B R H (X (k + 1)) +
                      (Matrix.hermitianSteinMap Tc (X (k + 1)) -
                        dareClosedCost A B R H (X (k + 1))) - Qk := by abel
                _ = dareClosedCost A B R H (X (k + 1)) +
                      (Matrix.hermitianSteinMap Tp (X (k + 1)) -
                        dareClosedCost A B R H (X k) + Qk) - Qk := by rw [← h1, h2]
                _ = dareClosedCost A B R H (X (k + 1)) +
                      (Matrix.hermitianSteinMap Tp (X (k + 1)) - dareClosedCost A B R H (X k)) := by
                      abel
            exact heq ▸ (posSemidef_dareClosedCost A B (X (k + 1)) hH hR.posSemidef).add hstep_prev
          have hker : ∀ v : n → ℂ, Qk *ᵥ v = 0 → (Tc - Tp) *ᵥ v = 0 := fun v hv ↦ by
            have hFv := posSemidef_of_dareQuadK_mulVec_eq_zero hRXs
              (by simpa [Qk, darePairK_def] using hv)
            have hdiff : Tc - Tp = B * (dareGain A B R (X k) - dareGain A B R (X (k + 1))) := by
              dsimp [Tc, Tp]; rw [dareClosedLoop_def, dareClosedLoop_def, Matrix.mul_sub]; abel
            rw [hdiff, ← Matrix.mulVec_mulVec, hFv, Matrix.mulVec_zero]
          exact lem2p2_ii (hXk_psd (k + 1)) (posSemidef_darePairK A B (X k) hRXs.posSemidef)
            hstein_ge hker (Or.inl ih)
    · have : IsEmpty n := not_nonempty_iff.mp hne
      intro k; rw [Subsingleton.elim (dareClosedLoop A B R (X k)) 0, spectralRadiusReal_zero]
      exact zero_lt_one
  have hXpM_rho : spectralRadiusReal (dareClosedLoop A B R XpM) ≤ 1 :=
    spectralRadiusReal_le_one_of_tendsto_isComplexSchurStable
      (tendsto_dareClosedLoop_of_tendsto (posDef_add_conj_of_posSemidef hR B hXpM_psd).isUnit hlim)
      fun k ↦ (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr (hXk_rho k)
  refine ⟨hXk_psd, hanti, hlim, hXpM_sol, hXpM_psd, hmax, hXk_rho, hXpM_rho, fun hlt ↦ ?_⟩
  exact dareFPI_nonincreasing_rate hR hXk_psd hXpM_sol hsub
    ((isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hlt)

end FeedbackFPI

/-! ### 3. Negative semidefinite extremal solutions via $\mathcal{D}_1$ -/

section Theorem3p1Dual

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Theorem 3.1 (dual, part (i))**: assuming `IsUnit A`, `R > 0`, `H ≥ 0`,
$\mathcal{D}_\ge^{(1)} \cap \mathbb{N}_n \neq \emptyset$, and $0 \le Y_0 \le \widehat{H}$, the first
dual FPI `Y k = dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Y₀ k` produces
a nondecreasing PSD sequence converging at least R-linearly to `-XmM`, where `XmM ≤ 0` is the
maximal negative semidefinite solution of the primal DARE, with rate
`(dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1`. -/
theorem thm3p1_dual_i {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Y₀ : Matrix n n ℂ} (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual1SuperSet A B R H ∧ S.PosSemidef)
    (hY₀ : Y₀.PosSemidef) (hHY₀ : (dual1Hhat A B R H - Y₀).PosSemidef) :
    let Y := dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Y₀
    let XmM := -Matrix.hermitianLoewnerLim Y
    (∀ k : ℕ, (Y k).PosSemidef) ∧
      (∀ k : ℕ, (Y (k + 1) - Y k).PosSemidef) ∧
      Tendsto Y atTop (𝓝 (-XmM)) ∧
      XmM ∈ dareSolSet A B R H ∧
      (-XmM).PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (-S).PosSemidef → (XmM - S).PosSemidef) ∧
      IsUnit (dareClosedLoop A B R XmM) ∧
      matrixRootFactor Y (-XmM) ≤
        ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRLinearlyTo Y (-XmM) := by
  intro Y XmM
  let Ahat := dual1Ahat A B R H; let Bhat := dual1Bhat A B
  let Rhat := dual1Rhat A B R H; let Hhat := dual1Hhat A B R H
  have hRhat : Rhat.PosDef := posDef_dual1Rhat A B hR hH
  have hHhat : Hhat.PosSemidef := posSemidef_dual1Hhat A B hR hH
  have hGhat : dareG Bhat Rhat = dual1Ghat A B R H := (dual1Ghat_eq_dareG A B hR hH).symm
  have hne' : ∃ S : Matrix n n ℂ, S ∈ dareSuperSet Ahat Bhat Rhat Hhat ∧ S.PosSemidef := by
    rwa [← dual1SuperSet_eq_dareSuperSet A B hR hH]
  have h31 := thm3p1 (A := Ahat) (B := Bhat) (R := Rhat) (H := Hhat) (X₀ := Y₀)
    hRhat hHhat hne' hY₀ hHY₀
  simp only [hGhat] at h31
  obtain ⟨hYk_psd, hmono, hlim, hYlim_sol, hYlim_psd, hYlim_min, hrate, hrho_lt, hlin⟩ := h31
  let Ylim := Matrix.hermitianLoewnerLim Y
  have hneg_XmM : -XmM = Ylim := neg_neg Ylim
  have hYlim_dual1 : Ylim ∈ dual1SolSet A B R H := by
    rwa [dual1SolSet_eq_dareSolSet A B hR hH]
  have hXmM_sol : XmM ∈ dareSolSet A B R H :=
    (mem_dareSolSet_iff_neg_mem_dual1SolSet hA hR hH).mpr (by simpa [XmM] using hYlim_dual1)
  have hXmM_max : ∀ S ∈ dareSolSet A B R H, (-S).PosSemidef → (XmM - S).PosSemidef := by
    intro S hS hS_nsd
    have hnegS_super : -S ∈ dareSuperSet Ahat Bhat Rhat Hhat := by
      rw [← dual1SuperSet_eq_dareSuperSet A B hR hH]
      exact dual1SolSet_subset_dual1SuperSet A B R H
        ((mem_dareSolSet_iff_neg_mem_dual1SolSet hA hR hH).mp hS)
    have hle := hYlim_min (-S) hnegS_super hS_nsd
    simpa [XmM, Ylim, sub_eq_add_neg, add_comm] using hle
  have hG_psd := posSemidef_dareG B hR.posSemidef
  have hXmM_compact : XmM ∈ dareCompactSolSet A (dareG B R) H := by
    rwa [← dareSolSet_eq_dareCompactSolSet A B H hR]
  have hGH : IsUnit (1 + dareG B R * conjInv A H) :=
    isUnit_one_add_mul_of_posSemidef hG_psd (posSemidef_conjInv A hH)
  have hrec := dareClosedLoopCompact_mul_dual1ClosedLoop_eq_one hA hGH hXmM_compact
  have hcl_eq : dareClosedLoop A B R XmM = dareClosedLoopCompact A (dareG B R) XmM :=
    dareClosedLoop_eq_dareClosedLoopCompact A hR (mem_dareSolSet_iff.mp hXmM_sol).1
  have hAhat_eq : dual1AhatCompact A (dareG B R) H = Ahat := by
    simp only [dual1AhatCompact_def, dual1Ahat_def, Ahat]
  have hGhat_eq : dual1GhatCompact A (dareG B R) H = dual1Ghat A B R H := by
    simp only [dual1GhatCompact_def, dual1Ghat_def, dual1AhatCompact_def, dual1Ahat_def]
  have hdual_cl_eq : dareClosedLoop Ahat Bhat Rhat Ylim =
      dareClosedLoopCompact (dual1AhatCompact A (dareG B R) H)
        (dual1GhatCompact A (dareG B R) H) (-XmM) := by
    rw [dareClosedLoop_eq_dareClosedLoopCompact Ahat hRhat (mem_dareSolSet_iff.mp hYlim_sol).1,
      hGhat, hneg_XmM, hAhat_eq, hGhat_eq]
  have hcl_unit : IsUnit (dareClosedLoop A B R XmM) := hcl_eq ▸ hrec.2.1
  have hcl_inv_eq : dareClosedLoop Ahat Bhat Rhat Ylim = (dareClosedLoop A B R XmM)⁻¹ := by
    rw [hdual_cl_eq, hcl_eq, hrec.2.2]
  rw [hcl_inv_eq] at hrate hrho_lt
  refine ⟨hYk_psd, hmono, ?_, hXmM_sol, ?_, hXmM_max, hcl_unit, ?_, hrho_lt, ?_⟩ <;>
    simpa only [hneg_XmM] using ‹_›

/-- **Theorem 3.1 (dual, part (ii))** (`\label{thm3p1-dual}`, repaired `L923`, `L925`, `L926`):
assuming `IsUnit A`, `R > 0`, `H ≥ 0`, and $\mathrm{rank}[A - \lambda I \;\; B] = n$ for all
$0 < |\lambda| \le 1$, for any Schur-stabilizing gain $\widehat{F}$ of
$(\widehat{A}, \widehat{B})$, the FPI starting from
$Y_0 = \mathcal{S}_{\widehat{A}_{\widehat{F}}}^{-1}(\widehat{H} +
\widehat{F}^{\mathrm{H}} \widehat{R} \widehat{F})$ decreases monotonically to `-Xmm`, where
`Xmm ≤ 0` is the minimal element of `dareSolSet A B R H` (and satisfies `IsUnit T_{Xmm}`,
`spectralRadiusReal (T_{Xmm})⁻¹ ≤ 1`, and on `[Nonempty n]` `1 ≤ minSpectrumNorm T_{Xmm}`), with
convergence rate bounded by `spectralRadiusReal (T_{Xmm})⁻¹ ^ 2 ≤ 1` (and R-linear convergence
whenever `spectralRadiusReal (T_{Xmm})⁻¹ < 1`). -/
theorem thm3p1_dual_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} {Fhat : Matrix m n ℂ} (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef)
    (hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
      (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n)
    (hFhat : (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable) :
    let Ahat := dual1Ahat A B R H
    let Bhat := dual1Bhat A B
    let Rhat := dual1Rhat A B R H
    let Hhat := dual1Hhat A B R H
    let Y₀ := Matrix.hermitianSteinSeries (dareFeedbackMat Ahat Bhat Fhat)
      (dareCostMat Hhat Rhat Fhat)
    let Y := dareFPI Ahat (dual1Ghat A B R H) Hhat Y₀
    let Xmm := -Matrix.hermitianLoewnerLim Y
    (∃ F0 : Matrix m n ℂ, (dareFeedbackMat Ahat Bhat F0).IsComplexSchurStable) ∧
      (∀ k : ℕ, (Y k).PosSemidef) ∧
      (∀ k : ℕ, (Y k - Y (k + 1)).PosSemidef) ∧
      Tendsto Y atTop (𝓝 (-Xmm)) ∧
      Xmm ∈ dareSolSet A B R H ∧
      (-Xmm).PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (S - Xmm).PosSemidef) ∧
      IsUnit (dareClosedLoop A B R Xmm) ∧
      spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ≤ 1 ∧
      matrixRootFactor Y (-Xmm) ≤
        ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) ∧
      spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 ≤ 1 ∧
      (Nonempty n →
        1 ≤ minSpectrumNorm (dareClosedLoop A B R Xmm) ∧
        spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 =
          (minSpectrumNorm (dareClosedLoop A B R Xmm))⁻¹ ^ 2) ∧
      (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1 →
        ConvergesAtLeastRLinearlyTo Y (-Xmm)) := by
  intro Ahat Bhat Rhat Hhat Y₀ Y Xmm
  have hex : ∃ F0 : Matrix m n ℂ, (dareFeedbackMat Ahat Bhat F0).IsComplexSchurStable := by
    obtain ⟨F0, hF0⟩ := Matrix.isComplexStabilizable_iff.mp
      ((isComplexStabilizable_dual1Ahat_dual1Bhat_iff_pbh B hA hR hH).mpr hpbh)
    exact ⟨F0, by rw [dareFeedbackMat_def]; exact Matrix.isComplexSchurStable_iff.mpr hF0⟩
  have hRhat : Rhat.PosDef := posDef_dual1Rhat A B hR hH
  have hHhat : Hhat.PosSemidef := posSemidef_dual1Hhat A B hR hH
  have hGhat : dareG Bhat Rhat = dual1Ghat A B R H := (dual1Ghat_eq_dareG A B hR hH).symm
  have hfb := dareFPI_nonincreasing_of_feedback (A := Ahat) (B := Bhat) (R := Rhat) (H := Hhat)
    hRhat hHhat hFhat
  simp only [hGhat] at hfb
  obtain ⟨hYk_psd, hanti, hlim, hYlim_sol, hYlim_psd, hYlim_max, _, hYlim_rho, hYlim_rate⟩ := hfb
  let Ylim := Matrix.hermitianLoewnerLim Y
  have hneg_Xmm : -Xmm = Ylim := neg_neg Ylim
  have hYlim_dual1 : Ylim ∈ dual1SolSet A B R H := by
    rwa [dual1SolSet_eq_dareSolSet A B hR hH]
  have hXmm_sol : Xmm ∈ dareSolSet A B R H :=
    (mem_dareSolSet_iff_neg_mem_dual1SolSet hA hR hH).mpr (by simpa [Xmm] using hYlim_dual1)
  have hXmm_min : ∀ S ∈ dareSolSet A B R H, (S - Xmm).PosSemidef := fun S hS ↦ by
    have hnegS_sol : -S ∈ dareSolSet Ahat Bhat Rhat Hhat := by
      rw [← dual1SolSet_eq_dareSolSet A B hR hH]
      exact (mem_dareSolSet_iff_neg_mem_dual1SolSet hA hR hH).mp hS
    simpa [Xmm, Ylim, sub_eq_add_neg, add_comm] using hYlim_max (-S) hnegS_sol
  have hG_psd := posSemidef_dareG B hR.posSemidef
  have hXmm_compact : Xmm ∈ dareCompactSolSet A (dareG B R) H := by
    rwa [← dareSolSet_eq_dareCompactSolSet A B H hR]
  have hGH : IsUnit (1 + dareG B R * conjInv A H) :=
    isUnit_one_add_mul_of_posSemidef hG_psd (posSemidef_conjInv A hH)
  have hrec := dareClosedLoopCompact_mul_dual1ClosedLoop_eq_one hA hGH hXmm_compact
  have hcl_eq : dareClosedLoop A B R Xmm = dareClosedLoopCompact A (dareG B R) Xmm :=
    dareClosedLoop_eq_dareClosedLoopCompact A hR (mem_dareSolSet_iff.mp hXmm_sol).1
  have hAhat_eq : dual1AhatCompact A (dareG B R) H = Ahat := by
    simp only [dual1AhatCompact_def, dual1Ahat_def, Ahat]
  have hGhat_eq : dual1GhatCompact A (dareG B R) H = dual1Ghat A B R H := by
    simp only [dual1GhatCompact_def, dual1Ghat_def, dual1AhatCompact_def, dual1Ahat_def]
  have hdual_cl_eq : dareClosedLoop Ahat Bhat Rhat Ylim =
      dareClosedLoopCompact (dual1AhatCompact A (dareG B R) H)
        (dual1GhatCompact A (dareG B R) H) (-Xmm) := by
    rw [dareClosedLoop_eq_dareClosedLoopCompact Ahat hRhat (mem_dareSolSet_iff.mp hYlim_sol).1,
      hGhat, hneg_Xmm, hAhat_eq, hGhat_eq]
  have hcl_unit : IsUnit (dareClosedLoop A B R Xmm) := hcl_eq ▸ hrec.2.1
  have hcl_inv_eq : dareClosedLoop Ahat Bhat Rhat Ylim = (dareClosedLoop A B R Xmm)⁻¹ := by
    rw [hdual_cl_eq, hcl_eq, hrec.2.2]
  rw [hcl_inv_eq] at hYlim_rho hYlim_rate
  have hsq_le1 : spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 ≤ 1 := by
    have h0 := spectralRadiusReal_nonneg (dareClosedLoop A B R Xmm)⁻¹
    nlinarith
  have hrate_bound : matrixRootFactor Y (-Xmm) ≤
      ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) := by
    by_cases hlt : spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1
    · simpa only [hneg_Xmm] using (hYlim_rate hlt).1
    · have heq1 : spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ = 1 :=
        le_antisymm hYlim_rho (not_lt.mp hlt)
      rw [heq1, one_pow]
      exact matrixRootFactor_le_one_of_tendsto (by simpa [hneg_Xmm] using hlim)
  refine ⟨hex, hYk_psd, hanti, by simpa [hneg_Xmm] using hlim, hXmm_sol,
    by simpa [hneg_Xmm] using hYlim_psd, hXmm_min, hcl_unit, hYlim_rho, hrate_bound, hsq_le1,
    fun hne ↦ ?_, fun hlt ↦ by simpa only [hneg_Xmm] using (hYlim_rate hlt).2⟩
  exact ⟨(one_le_minSpectrumNorm_iff_spectralRadiusReal_inv_le_one hcl_unit).mpr hYlim_rho,
    by rw [spectralRadiusReal_inv hcl_unit]⟩

/-- **Theorem 3.1 (dual)**: existence form combining parts (i) and (ii).
Under the PBH condition in part (ii), a stabilizing gain $\widehat{F}$ for
$(\widehat{A}, \widehat{B})$ exists and gives the monotone nonincreasing FPI to $-X_{-,m}$. -/
theorem thm3p1_dual {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H : Matrix n n ℂ} (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef) :
    ((∃ S : Matrix n n ℂ, S ∈ dual1SuperSet A B R H ∧ S.PosSemidef) →
      ∀ Y₀ : Matrix n n ℂ, Y₀.PosSemidef → (dual1Hhat A B R H - Y₀).PosSemidef →
        let Y := dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Y₀
        let XmM := -Matrix.hermitianLoewnerLim Y
        (∀ k : ℕ, (Y k).PosSemidef) ∧ (∀ k : ℕ, (Y (k + 1) - Y k).PosSemidef) ∧
          Tendsto Y atTop (𝓝 (-XmM)) ∧ XmM ∈ dareSolSet A B R H ∧ (-XmM).PosSemidef ∧
          (∀ S ∈ dareSolSet A B R H, (-S).PosSemidef → (XmM - S).PosSemidef) ∧
          matrixRootFactor Y (-XmM) ≤
            ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
          (dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
          ConvergesAtLeastRLinearlyTo Y (-XmM)) ∧
    ((∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
        (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n) →
      ∃ Fhat : Matrix m n ℂ,
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable ∧
        let Y₀ := Matrix.hermitianSteinSeries
          (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
          (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)
        let Y := dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Y₀
        let Xmm := -Matrix.hermitianLoewnerLim Y
        (∀ k : ℕ, (Y k).PosSemidef) ∧ (∀ k : ℕ, (Y k - Y (k + 1)).PosSemidef) ∧
          Tendsto Y atTop (𝓝 (-Xmm)) ∧ Xmm ∈ dareSolSet A B R H ∧ (-Xmm).PosSemidef ∧
          (∀ S ∈ dareSolSet A B R H, (S - Xmm).PosSemidef) ∧
          matrixRootFactor Y (-Xmm) ≤
            ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) ∧
          spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 ≤ 1) := by
  refine ⟨fun hne Y₀ hY₀ hHY₀ ↦ ?_, fun hpbh ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10⟩ := thm3p1_dual_i hA hR hH hne hY₀ hHY₀
    exact ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10⟩
  · obtain ⟨Fhat, hFhat⟩ := Matrix.isComplexStabilizable_iff.mp
      ((isComplexStabilizable_dual1Ahat_dual1Bhat_iff_pbh B hA hR hH).mpr hpbh)
    have hFhat_schur :
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable := by
      rw [dareFeedbackMat_def]
      exact Matrix.isComplexSchurStable_iff.mpr hFhat
    obtain ⟨_, h1, h2, h3, h4, h5, h6, _, _, h9, h10, _, _⟩ :=
      thm3p1_dual_ii hA hR hH hpbh hFhat_schur
    exact ⟨Fhat, hFhat_schur, h1, h2, h3, h4, h5, h6, h9, h10⟩

/-! ### 4. Section 3.2.1 source discrepancy counterexamples (`L923`, `L925`, `L926`) -/

private lemma rank_fromCols_one {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k k ℂ) :
    (Matrix.fromCols M (1 : Matrix k k ℂ)).rank = Fintype.card k := by
  rw [Matrix.rank_eq_card_iff_vecMul_injective]
  intro v₁ v₂ h
  have hsub : (v₁ - v₂) ᵥ* Matrix.fromCols M (1 : Matrix k k ℂ) = 0 := by
    change v₁ ᵥ* Matrix.fromCols M 1 = v₂ ᵥ* Matrix.fromCols M 1 at h
    rw [Matrix.sub_vecMul, h, sub_self]
  ext j
  have hj := congrFun hsub (Sum.inr j)
  simp only [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hj
  exact sub_eq_zero.mp hj

/-- Counterexample on `Fin 2` to the missing inverse in `Y₀ = S_{Ahat_Fhat}(Hhat_Fhat)` at
`MaxSolDARE_1022_arxiv.tex` line 923: with `A = diagonal ![1/4, 1]`, `B = 1`, `R = 1`,
`H = diagonal ![1/16, 0]`, and Schur-stabilizing gain `Fhat = !![1/2, -1; 0, 1]` (giving nilpotent
`Ahat_Fhat = !![0, 4; 0, 0]`), the literal formula `Y₀ = hermitianSteinMap Ahat_Fhat Hhat_Fhat`
has `(1, 1)` entry `-13`, so `¬ Y₀.PosSemidef`. -/
theorem thm3p1_dual_L923_counterexample :
    ∃ (A B R H Fhat : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
      (∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 → (Matrix.fromCols (A - lam • 1) B).rank = 2) ∧
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable ∧
      ¬ (Matrix.hermitianSteinMap (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
        (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 / 4 : ℝ) : ℂ), 1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 / 16 : ℝ) : ℂ), 0]
  let Fhat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![((1 / 2 : ℝ) : ℂ), -1], ![0, 1]]
  have hA : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [A, Matrix.det_diagonal])
  have hH : H.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> [exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩; exact le_rfl]
  have hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
      (Matrix.fromCols (A - lam • 1) B).rank = 2 := fun lam _ _ ↦
    (rank_fromCols_one (A - lam • 1)).trans (Fintype.card_fin 2)
  have hinvA : A⁻¹ = Matrix.diagonal ![(4 : ℂ), 1] :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A])).2
  have hconjH : conjInv A H = Matrix.diagonal ![(1 : ℂ), 0] := by
    rw [conjInv_def, hinvA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [map_ofNat]
  have hinv1GH : (1 + dareG B R * conjInv A H)⁻¹ = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 1] :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      rw [dareG_one_right]; dsimp only [B, R]
      rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mul, hconjH]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num)).2
  have hAhat : dual1Ahat A B R H = Matrix.diagonal ![(2 : ℂ), 1] := by
    rw [dual1Ahat_def, hinv1GH, hinvA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hBhat : dual1Bhat A B = Matrix.diagonal ![(4 : ℂ), 1] := by
    rw [dual1Bhat_def, hinvA, Matrix.mul_one]
  have hAF : dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat =
      Matrix.of ![![0, (4 : ℂ)], ![0, 0]] := by
    rw [dareFeedbackMat_def, hAhat, hBhat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fhat, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hAF_nil : dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat ^ 2 = 0 := by
    rw [hAF, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAF_schur :
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable :=
    Matrix.IsNilpotent.isComplexSchurStable ⟨2, hAF_nil⟩
  refine ⟨A, B, R, H, Fhat, hA, Matrix.PosDef.one, hH, hpbh, hAF_schur, fun hpsd ↦ ?_⟩
  have hRhat : dual1Rhat A B R H = Matrix.diagonal ![(2 : ℂ), 1] := by
    rw [dual1Rhat_def, hconjH]; dsimp only [B, R]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hHhat : dual1Hhat A B R H = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0] := by
    rw [dual1Hhat_def, hAhat, hinvA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [map_ofNat]
  have h11 := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1
  rw [Matrix.hermitianSteinMap_apply, hAF, dareCostMat_def, hHhat, hRhat] at h11
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue] at h11
  norm_num [Fhat] at h11

/-- Counterexample on `Fin 2` to the missing minus sign in `μ(T_{X_{-,m}})^2 ≤ 1` at
`MaxSolDARE_1022_arxiv.tex` line 925: for `A = (2 : ℂ) • 1`, `B = 1`, `R = 1`, `H = 0`, the minimal
solution is `Xmm = 0` with `T_{Xmm} = (2 : ℂ) • 1`, so `μ(T_{Xmm}) = 2` and
`μ(T_{Xmm})^2 = 4 ≠ ρ(T_{Xmm}⁻¹)^2 = 1/4` (and `¬ μ(T_{Xmm})^2 ≤ 1`). -/
theorem thm3p1_dual_L925_counterexample :
    ∃ (A B R H Fhat : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
      (∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 → (Matrix.fromCols (A - lam • 1) B).rank = 2) ∧
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable ∧
      let Y₀ := Matrix.hermitianSteinSeries
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
        (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)
      let Xmm := -Matrix.hermitianLoewnerLim (dareFPI (dual1Ahat A B R H)
        (dual1Ghat A B R H) (dual1Hhat A B R H) Y₀)
      ¬ (minSpectrumNorm (dareClosedLoop A B R Xmm) ^ 2 ≤ 1) ∧
      spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 ≠
        minSpectrumNorm (dareClosedLoop A B R Xmm) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := 0
  let Fhat : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [A])
  have hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
      (Matrix.fromCols (A - lam • 1) B).rank = 2 := fun lam _ _ ↦
    (rank_fromCols_one (A - lam • 1)).trans (Fintype.card_fin 2)
  have hinvA : A⁻¹ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A])).2
  have hFhat_schur :
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable := by
    rw [dareFeedbackMat_zero, dual1Ahat_zero, hinvA]
    exact Matrix.isComplexSchurStable_smul_one (by norm_num)
  have hY₀_zero : Matrix.hermitianSteinSeries
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
      (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat) = 0 := by
    simp only [H, Fhat, dareCostMat_zero, dual1Hhat_zero]
    exact (hFhat_schur.eq_hermitianSteinSeries_of_hermitianSteinMap_eq (X := 0) (by simp)).symm
  have hFPI_zero :
      dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0 = 0 := by
    funext k
    induction k with
    | zero => simp
    | succ k ih => rw [dareFPI_succ, ih]; simp [H]
  have hXmm_zero : -Matrix.hermitianLoewnerLim
      (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0) = 0 := by
    rw [hFPI_zero, show (0 : ℕ → Matrix (Fin 2) (Fin 2) ℂ) = fun _ ↦ 0 from rfl,
      Matrix.hermitianLoewnerLim_eq_of_tendsto (L := 0) tendsto_const_nhds, neg_zero]
  have hT_eq : dareClosedLoop A B R 0 = (2 : ℂ) • 1 := by simp [A]
  have hmu : minSpectrumNorm ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 := by
    have hspec : spectrum ℂ ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = {(2 : ℂ)} := by
      ext z
      simp only [spectrum.mem_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one,
        ← sub_smul, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_fin, isUnit_iff_ne_zero, ne_eq, not_not]
      constructor
      · intro h; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
      · rintro rfl; simp
    simp [minSpectrumNorm_def, hspec]
  refine ⟨A, B, R, H, Fhat, hA, Matrix.PosDef.one, Matrix.PosSemidef.zero, hpbh, hFhat_schur, ?_⟩
  dsimp only
  rw [hY₀_zero, hXmm_zero, hT_eq, hmu, spectralRadiusReal_inv hA]
  dsimp only [A]
  rw [hmu]
  norm_num

/-- Counterexample on `Fin 2` to using `R` instead of `\widehat{R}` in `Hhat_Fhat` at
`MaxSolDARE_1022_arxiv.tex` line 926: with `A = (1/2) • 1`, `B = 1`, `R = 1`, `H = 1`, and
`Fhat = (1/5) • 1` (giving `Ahat_Fhat = 0`), the iterate `Y₀ = S_{Ahat_Fhat}^{-1}(Hhat +
Fhat^H R Fhat) = (21/25) • 1` increases at step 1 to `D_1(Y₀) = (184/209) • 1 > Y₀`, violating
the nonincreasingness claim. -/
theorem thm3p1_dual_L926_counterexample :
    ∃ (A B R H Fhat : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable ∧
      let Y₀_wrong := Matrix.hermitianSteinSeries
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
        (dareCostMat (dual1Hhat A B R H) R Fhat)
      ¬ (Y₀_wrong - dareMap (dual1Ahat A B R H) (dual1Ghat A B R H)
        (dual1Hhat A B R H) Y₀_wrong).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Fhat : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 5 : ℝ) : ℂ) • 1
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [A])
  have hinvA : A⁻¹ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A])).2
  have hconjH : conjInv A H = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [conjInv_def, hinvA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [map_ofNat]
  have hinv1GH : (1 + dareG B R * conjInv A H)⁻¹ =
      ((1 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      rw [dareG_one_right]; dsimp only [B, R]
      rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mul, hconjH]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)).2
  have hAhat : dual1Ahat A B R H = ((2 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [dual1Ahat_def, hinv1GH, hinvA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hBhat : dual1Bhat A B = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [dual1Bhat_def, hinvA, Matrix.mul_one]
  have hAF0 : dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat = 0 := by
    rw [dareFeedbackMat_def, hAhat, hBhat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fhat] <;> norm_num
  have hHhat : dual1Hhat A B R H = ((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [dual1Hhat_def, hAhat, hinvA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num [map_div₀, map_ofNat]
  have hGhat : dual1Ghat A B R H = ((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [dual1Ghat_def, hAhat, hinvA, dareG_one_right]; dsimp only [B, R]
    simp only [Matrix.one_mul, Matrix.conjTranspose_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [map_ofNat]
  refine ⟨A, B, R, H, Fhat, hA, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef,
    hAF0 ▸ Matrix.isComplexSchurStable_zero, fun hpsd ↦ ?_⟩
  have hY₀ : ((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Fhatᴴ * R * Fhat =
      ((21 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fhat, R] <;>
      norm_num [map_div₀, map_ofNat]
  have hY₀_eq : Matrix.hermitianSteinSeries
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
      (dareCostMat (dual1Hhat A B R H) R Fhat) =
      ((21 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hAF0, dareCostMat_def, hHhat, hY₀]
    exact (Matrix.isComplexSchurStable_zero.eq_hermitianSteinSeries_of_hermitianSteinMap_eq
      (X := ((21 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (by simp [Matrix.hermitianSteinMap_apply])).symm
  rw [hY₀_eq] at hpsd
  have hinv_D : (1 + dual1Ghat A B R H *
      (((21 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ =
      ((125 / 209 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      rw [hGhat]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)).2
  have h00 := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
  rw [dareMap_def, hinv_D, hAhat, hHhat] at h00
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue] at h00
  norm_num [map_div₀, map_ofNat] at h00

end Theorem3p1Dual

end Papers.arxiv_2111_08923
