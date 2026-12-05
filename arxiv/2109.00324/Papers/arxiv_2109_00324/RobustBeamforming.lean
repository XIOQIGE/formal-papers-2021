module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Junchang
   Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li, "Covert Beamforming Design for Intelligent
   Reflecting Surface Assisted IoT Networks", arXiv:2109.00324 (v1),
   https://arxiv.org/abs/2109.00324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00324.ContinuousBeamforming
public import Papers.arxiv_2109_00324.WillieDetection
public import PaperLib.Optimization.Conic.ComplexSLemma

/-!
# Robust Covert Beamforming Design for Imperfect Willie CSI

Formalization of Sections IV-B, Lemma 1, and IV-C of Shuai Ma et al., *Covert Beamforming Design
for Intelligent Reflecting Surface Assisted IoT Networks* (`arXiv:2109.00324v1`) under standard
Lean axioms:

1. **Ellipsoidal WCSI uncertainty model (`\eqref{C_25}`–`\eqref{C_26}`)**: `ellipsoidSet`,
   `WCSIUncertainty`, and `perturbedWillieNet`.
2. **Lemma 1 (Complex Inhomogeneous $\mathcal{S}$-Lemma, `\eqref{spro}`)**: Case-1 erratum
   disproof `lemma1_noSlater_counterexample` refuting literal omission of Slater strict
   feasibility, together with the sharp repair `lemma1_sLemma_iff`.
3. **Sub-Problem 5 (`\eqref{problem2sub1}`–`\eqref{2sub1sdr2}`)**: channel and beamforming lifts
   (`wHat`, `gBobVec`, `gWillieVec`, `deltaGWillieVec`, `wPullbackMatrix`), erratum disproofs for
   literal `e_1` (`subProblem5_e1_counterexample`) and missing `Re` in `\eqref{W1a}`–`\eqref{W1b}`
   (`subProblem5_missing_re_counterexample`), repaired LMI soundness
   (`\eqref{slemma1}`–`\eqref{slemma2}`), rank-1 recovery, an exact direct joint `(δIW, δAW)`
   LMI (`subProblem5_directJointLMI_sound`), and its Lemma 1 rank-1 equivalence
   (`subProblem5_directJointLMI_rankOne_iff`).
4. **Sub-Problem 6 (`\eqref{problem2sub2}`–`\eqref{2sub2sdr}`), Algorithm 3, and Section IV-C
   (`\eqref{problem3}`)**: `SubProblem6Feasible`, `SubProblem6SDPFeasible`, rank-1 SDR lift and
   recovery, `RobustPrimalFeasible`, Algorithm 3 step monotonicity and nominal-step caveat,
   `RobustReverseKLFeasible`, `(38)`, and the feasibility inclusion `\eqref{problem3}` →
   `\eqref{problem2}`.
-/

public section

open InformationTheory
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00324

/-! ### 1. Ellipsoidal WCSI Error Model (`\eqref{C_25}`–`\eqref{C_26}`) -/

section WCSIModel

/-- Ellipsoidal channel-estimation uncertainty region
$\mathcal{E} = \{ \delta \mid \mathrm{Re}(\delta^H \mathbf{C} \delta) \le v \}$
(`\eqref{C_25}`–`\eqref{C_26}`). -/
def ellipsoidSet {n : Type*} (C : Matrix n n ℂ) (v : ℝ) [Fintype n] : Set (n → ℂ) :=
  {δ | (star δ ⬝ᵥ C *ᵥ δ).re ≤ v}

/-- Definitional unfolding of `ellipsoidSet`. -/
theorem ellipsoidSet_def {n : Type*} [Fintype n] (C : Matrix n n ℂ) (v : ℝ) :
    ellipsoidSet C v = {δ | (star δ ⬝ᵥ C *ᵥ δ).re ≤ v} := by rfl

/-- Membership characterization for `ellipsoidSet`. -/
@[simp, grind =]
theorem mem_ellipsoidSet_iff {n : Type*} [Fintype n] (C : Matrix n n ℂ) (v : ℝ) (δ : n → ℂ) :
    δ ∈ ellipsoidSet C v ↔ (star δ ⬝ᵥ C *ᵥ δ).re ≤ v := by rfl

/-- The zero error vector lies in `ellipsoidSet C v` whenever `0 ≤ v`. -/
theorem zero_mem_ellipsoidSet {n : Type*} [Fintype n] (C : Matrix n n ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (0 : n → ℂ) ∈ ellipsoidSet C v := by
  simp [hv]

/-- Membership in `ellipsoidSet C v` expressed via `Matrix.complexInhomogQuad`. -/
theorem mem_ellipsoidSet_iff_complexInhomogQuad {n : Type*} [Fintype n] (C : Matrix n n ℂ) (v : ℝ)
    (δ : n → ℂ) :
    δ ∈ ellipsoidSet C v ↔ Matrix.complexInhomogQuad C 0 (-v) δ ≤ 0 := by
  rw [mem_ellipsoidSet_iff, Matrix.complexInhomogQuad_apply]
  simp

/-- Parameters of the ellipsoidal Willie CSI uncertainty sets `\eqref{C_25}`–`\eqref{C_26}`. -/
structure WCSIUncertainty (N M : ℕ) where
  /-- Shape matrix $\mathbf{C}_{\mathrm{AW}} \succeq \mathbf{0}$ for the Alice-Willie link. -/
  C_AW : Matrix (Fin N) (Fin N) ℂ
  /-- Shape matrix $\mathbf{C}_{\mathrm{IW}} \succeq \mathbf{0}$ for the IRS-Willie link. -/
  C_IW : Matrix (Fin M) (Fin M) ℂ
  /-- Ellipsoid radius $v_{\mathrm{AW}} > 0$ for the Alice-Willie link. -/
  v_AW : ℝ
  /-- Ellipsoid radius $v_{\mathrm{IW}} > 0$ for the IRS-Willie link. -/
  v_IW : ℝ
  /-- Positive semidefiniteness of $\mathbf{C}_{\mathrm{AW}}$. -/
  hCAW_psd : C_AW.PosSemidef
  /-- Positive semidefiniteness of $\mathbf{C}_{\mathrm{IW}}$. -/
  hCIW_psd : C_IW.PosSemidef
  /-- Strict positivity of $v_{\mathrm{AW}}$. -/
  hvAW_pos : 0 < v_AW
  /-- Strict positivity of $v_{\mathrm{IW}}$. -/
  hvIW_pos : 0 < v_IW

/-- Perturbed IRS network obtained by adding Willie CSI errors `δh_IW` and `δh_AW` to the
nominal estimated channels `net.h_IW` and `net.h_AW`. -/
def perturbedWillieNet {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) : IRSNetwork N M :=
  { net with
    h_IW := net.h_IW + WithLp.toLp 2 δh_IW
    h_AW := net.h_AW + WithLp.toLp 2 δh_AW }

/-- Definitional unfolding of `perturbedWillieNet`. -/
theorem perturbedWillieNet_def {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    perturbedWillieNet net δh_IW δh_AW =
      { net with
        h_IW := net.h_IW + WithLp.toLp 2 δh_IW
        h_AW := net.h_AW + WithLp.toLp 2 δh_AW } := by rfl

@[simp, grind =]
theorem perturbedWillieNet_h_IW {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).h_IW = net.h_IW + WithLp.toLp 2 δh_IW := by rfl

@[simp, grind =]
theorem perturbedWillieNet_h_AW {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).h_AW = net.h_AW + WithLp.toLp 2 δh_AW := by rfl

@[simp, grind =]
theorem perturbedWillieNet_h_IB {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).h_IB = net.h_IB := by rfl

@[simp, grind =]
theorem perturbedWillieNet_h_AB {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).h_AB = net.h_AB := by rfl

@[simp, grind =]
theorem perturbedWillieNet_H_AI {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).H_AI = net.H_AI := by rfl

@[simp, grind =]
theorem perturbedWillieNet_σB_sq {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).σB_sq = net.σB_sq := by rfl

@[simp, grind =]
theorem perturbedWillieNet_σW_sq {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).σW_sq = net.σW_sq := by rfl

@[simp, grind =]
theorem perturbedWillieNet_P_total {N M : ℕ} (net : IRSNetwork N M) (δh_IW : Fin M → ℂ)
    (δh_AW : Fin N → ℂ) :
    (perturbedWillieNet net δh_IW δh_AW).P_total = net.P_total := by rfl

@[simp, grind =]
theorem perturbedWillieNet_zero_zero {N M : ℕ} (net : IRSNetwork N M) :
    perturbedWillieNet net 0 0 = net := by
  cases net; simp [perturbedWillieNet]

end WCSIModel

/-! ### 2. Lemma 1: Complex Inhomogeneous $\mathcal{S}$-Lemma (`\eqref{spro}`) -/

section LemmaOne

/-- **Erratum disproof for literal Lemma 1**: omitting Slater's strict feasibility hypothesis
`∃ x₀, f₁(x₀) < 0` in Lemma 1 (`\eqref{spro}`) renders the equivalence false even on `Fin 1`. -/
theorem lemma1_noSlater_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 1) (Fin 1) ℂ) (b₁ b₂ : Fin 1 → ℂ) (c₁ c₂ : ℝ),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      (∀ x : Fin 1 → ℂ,
        Matrix.complexInhomogQuad A₁ b₁ c₁ x ≤ 0 →
          Matrix.complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ∧
      ¬ ∃ η : ℝ, 0 ≤ η ∧
        (η • Matrix.complexHomogQuadMatrix A₁ b₁ c₁ -
          Matrix.complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef := by
  obtain ⟨A₁, A₂, b₁, b₂, c₁, c₂, hA₁, hA₂, _, himp, _, hnoLMI⟩ :=
    Matrix.exists_complex_sLemma_inhomog_slater_sharpness_fin_one
  exact ⟨A₁, A₂, b₁, b₂, c₁, c₂, hA₁, hA₂, himp, hnoLMI⟩

/-- **Repaired Lemma 1 (Complex Inhomogeneous $\mathcal{S}$-Lemma)**: with explicit Slater
regularity `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, quadratic implication is equivalent to
the LMI `\eqref{spro}`. -/
theorem lemma1_sLemma_iff {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, Matrix.complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ,
      Matrix.complexInhomogQuad A₁ b₁ c₁ x ≤ 0 →
        Matrix.complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
      ∃ η : ℝ, 0 ≤ η ∧
        (η • Matrix.complexHomogQuadMatrix A₁ b₁ c₁ -
          Matrix.complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef :=
  Matrix.complex_sLemma_inhomog_lmi_iff hA₁ hA₂ hSlater

/-- **Repaired Lemma 1 (lower-bound LMI sum form)**: under Slater regularity, `f₁(x) ≤ 0`
implies `0 ≤ g(x)` if and only if there exists `η ≥ 0` making the LMI sum positive
semidefinite. -/
theorem lemma1_sLemma_ge_iff {n : Type*} [Fintype n] {A₁ G : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hG : G.IsHermitian) {b₁ g : n → ℂ} {c₁ γ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, Matrix.complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ,
      Matrix.complexInhomogQuad A₁ b₁ c₁ x ≤ 0 →
        0 ≤ Matrix.complexInhomogQuad G g γ x) ↔
      ∃ η : ℝ, 0 ≤ η ∧
        (Matrix.complexHomogQuadMatrix G g γ +
          η • Matrix.complexHomogQuadMatrix A₁ b₁ c₁).PosSemidef :=
  Matrix.complex_sLemma_inhomog_ge_lmi_iff hA₁ hG hSlater

end LemmaOne

/-! ### 3. Sub-Problem 5 (`\eqref{problem2sub1}`–`\eqref{2sub1sdr2}`) -/

section SubProblem5

/-- Stacked beamformer vector $\widehat{\mathbf{w}}_{\mathrm{b}} = [\mathbf{w}_{\mathrm{b}};
\mathbf{w}_{\mathrm{b}}] \in \mathbb{C}^{2N}$. -/
def wHat {N : ℕ} (w_b : EuclideanSpace ℂ (Fin N)) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim w_b.ofLp w_b.ofLp

/-- Definitional unfolding of `wHat`. -/
theorem wHat_def {N : ℕ} (w_b : EuclideanSpace ℂ (Fin N)) :
    wHat w_b = Sum.elim w_b.ofLp w_b.ofLp := by rfl

@[simp, grind =]
theorem wHat_inl {N : ℕ} (w_b : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    wHat w_b (Sum.inl i) = w_b i := by rfl

@[simp, grind =]
theorem wHat_inr {N : ℕ} (w_b : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    wHat w_b (Sum.inr i) = w_b i := by rfl

/-- Stacked Bob channel vector $\mathbf{g}_{\mathrm{B}} =
[\mathbf{h}_{\mathrm{IB}}^H \mathbf{Q} \mathbf{H}_{\mathrm{AI}},\,
\mathbf{h}_{\mathrm{AB}}^H]^H$. -/
def gBobVec {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (star (Matrix.vecMul (star net.h_IB.ofLp) (irsDiag q * net.H_AI))) net.h_AB.ofLp

/-- Definitional unfolding of `gBobVec`. -/
theorem gBobVec_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    gBobVec net q =
      Sum.elim (star (Matrix.vecMul (star net.h_IB.ofLp) (irsDiag q * net.H_AI)))
        net.h_AB.ofLp := by rfl

/-- Stacked nominal Willie channel vector $\hat{\mathbf{g}}_{\mathrm{W}} =
[\hat{\mathbf{h}}_{\mathrm{IW}}^H \mathbf{Q} \mathbf{H}_{\mathrm{AI}},\,
\hat{\mathbf{h}}_{\mathrm{AW}}^H]^H$. -/
def gWillieVec {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (star (Matrix.vecMul (star net.h_IW.ofLp) (irsDiag q * net.H_AI))) net.h_AW.ofLp

/-- Definitional unfolding of `gWillieVec`. -/
theorem gWillieVec_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    gWillieVec net q =
      Sum.elim (star (Matrix.vecMul (star net.h_IW.ofLp) (irsDiag q * net.H_AI)))
        net.h_AW.ofLp := by rfl

/-- Stacked Willie channel error vector $\Delta\mathbf{g}_{\mathrm{W}} =
[\Delta\mathbf{h}_{\mathrm{IW}}^H \mathbf{Q} \mathbf{H}_{\mathrm{AI}},\,
\Delta\mathbf{h}_{\mathrm{AW}}^H]^H$. -/
def deltaGWillieVec {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) (δIW : Fin M → ℂ)
    (δAW : Fin N → ℂ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (star (Matrix.vecMul (star δIW) (irsDiag q * net.H_AI))) δAW

/-- Definitional unfolding of `deltaGWillieVec`. -/
theorem deltaGWillieVec_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (δIW : Fin M → ℂ) (δAW : Fin N → ℂ) :
    deltaGWillieVec net q δIW δAW =
      Sum.elim (star (Matrix.vecMul (star δIW) (irsDiag q * net.H_AI))) δAW := by rfl

/-- Linear pullback map sending joint WCSI errors `(δIW, δAW)` to `deltaGWillieVec`. -/
def wPullbackMatrix {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (irsDiag q * net.H_AI)ᴴ 0 0 1

/-- Definitional unfolding of `wPullbackMatrix`. -/
theorem wPullbackMatrix_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    wPullbackMatrix net q = Matrix.fromBlocks (irsDiag q * net.H_AI)ᴴ 0 0 1 := by rfl

/-- `gBobVec` inner product with `wHat w_b` reproduces `effectiveBobGain net q w_b`. -/
theorem star_gBobVec_dotProduct_wHat {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    star (gBobVec net q) ⬝ᵥ wHat w_b = effectiveBobGain net q w_b := by
  simp only [gBobVec_def, wHat_def, effectiveBobGain_def, effectiveBobRow_def, dotProduct,
    Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, star_star, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

/-- `gWillieVec` inner product with `wHat w_b` reproduces `effectiveWillieGain net q w_b`. -/
theorem star_gWillieVec_dotProduct_wHat {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    star (gWillieVec net q) ⬝ᵥ wHat w_b = effectiveWillieGain net q w_b := by
  simp only [gWillieVec_def, wHat_def, effectiveWillieGain_def, effectiveWillieRow_def, dotProduct,
    Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, star_star, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

/-- Exact linear representation `deltaGWillieVec net q δIW δAW = wPullbackMatrix net q *ᵥ δ`. -/
theorem deltaGWillieVec_eq_wPullbackMatrix_mulVec {N M : ℕ} (net : IRSNetwork N M)
    (q : Fin M → ℂ) (δIW : Fin M → ℂ) (δAW : Fin N → ℂ) :
    deltaGWillieVec net q δIW δAW = wPullbackMatrix net q *ᵥ Sum.elim δIW δAW := by
  rw [deltaGWillieVec_def, wPullbackMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec]
  congr 1
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- Perturbed Willie channel decomposes additively as `gWillieVec + deltaGWillieVec`. -/
theorem gWillieVec_perturbedWillieNet {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (δIW : Fin M → ℂ) (δAW : Fin N → ℂ) :
    gWillieVec (perturbedWillieNet net δIW δAW) q =
      gWillieVec net q + deltaGWillieVec net q δIW δAW := by
  ext (i | i)
  · simp [gWillieVec_def, deltaGWillieVec_def, Matrix.vecMul, dotProduct, add_mul,
      Finset.sum_add_distrib]
  · simp [gWillieVec_def, deltaGWillieVec_def]

/-- Literal `1 × 2N` selector vector $\mathbf{e}_1 = [1,\dots,1,0,\dots,0]$ from
`\eqref{problem2sub1}`. -/
def literalE1Vec (N : ℕ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

/-- Definitional unfolding of `literalE1Vec`. -/
theorem literalE1Vec_def (N : ℕ) :
    literalE1Vec N = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := by rfl

/-- **Erratum disproof for literal `\eqref{problem2sub1}` (`e_1` constraint)**:
the literal vector `e_1 = [1,...,1,0,...,0]` yields `‖e_1 ⬝ᵥ wHat w_b‖^2 = 0 ≤ 1` and trace `0 ≤ 1`
for `w_b = ![2, -2]`, even though `‖w_b‖^2 = 8 > P_total = 1`. -/
theorem subProblem5_e1_counterexample :
    ∃ (w_b : EuclideanSpace ℂ (Fin 2)),
      ‖literalE1Vec 2 ⬝ᵥ wHat w_b‖ ^ 2 ≤ (1 : ℝ) ∧
      Matrix.hermTraceInner (Matrix.vecMulVec (star (literalE1Vec 2)) (literalE1Vec 2))
        (Matrix.vecMulVec (wHat w_b) (star (wHat w_b))) ≤ (1 : ℝ) ∧
      ¬ PowerConstraint (1 : ℝ) w_b ∧ 1 < ‖w_b‖ ^ 2 := by
  let w_b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, -2]
  have hdot : literalE1Vec 2 ⬝ᵥ wHat w_b = 0 := by
    simp [literalE1Vec_def, wHat_def, dotProduct, Fin.sum_univ_two, w_b]
  have htr : Matrix.hermTraceInner (Matrix.vecMulVec (star (literalE1Vec 2)) (literalE1Vec 2))
      (Matrix.vecMulVec (wHat w_b) (star (wHat w_b))) = 0 := by
    simp [Matrix.hermTraceInner_def, Matrix.vecMulVec_mul_vecMulVec, hdot]
  have hnorm : ‖w_b‖ ^ 2 = 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w_b]; norm_num
  refine ⟨w_b, by simp [hdot], by simp [htr], ?_, by linarith⟩
  rw [powerConstraint_iff, hnorm]; norm_num

/-- Real-part expansion of `(g_hat + Δg)^H W (g_hat + Δg)` as `Matrix.complexInhomogQuad` when
`W` is Hermitian. -/
theorem re_quad_add_eq_complexInhomogQuad {n : Type*} [Fintype n] {W : Matrix n n ℂ}
    (hW : W.IsHermitian) (g_hat Δg : n → ℂ) :
    (star (g_hat + Δg) ⬝ᵥ W *ᵥ (g_hat + Δg)).re =
      Matrix.complexInhomogQuad W (W *ᵥ g_hat) (star g_hat ⬝ᵥ W *ᵥ g_hat).re Δg := by
  have hconj : star (star g_hat ⬝ᵥ W *ᵥ Δg) = star Δg ⬝ᵥ W *ᵥ g_hat := by
    calc star (star g_hat ⬝ᵥ W *ᵥ Δg)
        = star (W *ᵥ Δg) ⬝ᵥ g_hat := by simp [dotProduct, mul_comm]
      _ = (star Δg ᵥ* Wᴴ) ⬝ᵥ g_hat := by rw [Matrix.star_mulVec]
      _ = (star Δg ᵥ* W) ⬝ᵥ g_hat := by rw [hW.eq]
      _ = star Δg ⬝ᵥ W *ᵥ g_hat := (Matrix.dotProduct_mulVec _ _ _).symm
  have hlin : star (W *ᵥ g_hat) ⬝ᵥ Δg = star g_hat ⬝ᵥ W *ᵥ Δg := by
    rw [Matrix.star_mulVec, hW.eq, Matrix.dotProduct_mulVec]
  have hre : (star Δg ⬝ᵥ W *ᵥ g_hat).re = (star g_hat ⬝ᵥ W *ᵥ Δg).re := by
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [Matrix.complexInhomogQuad_apply, star_add, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re, Complex.add_re, hlin, hre]
  ring

/-- **Erratum disproof for missing `Re` in `\eqref{W1a}`–`\eqref{W1b}`**: omitting `Re` yields
nonzero imaginary part `-2` at `Δg = ![I]`, `W = 1`, `g_hat = ![1]`. -/
theorem subProblem5_missing_re_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℂ := 1
    let g_hat : Fin 1 → ℂ := ![1]
    let Δg : Fin 1 → ℂ := ![Complex.I]
    (star Δg ⬝ᵥ W *ᵥ Δg + 2 * (star Δg ⬝ᵥ W *ᵥ g_hat) + star g_hat ⬝ᵥ W *ᵥ g_hat).im ≠ 0 := by
  intro W g_hat Δg
  have hval : star Δg ⬝ᵥ W *ᵥ Δg + 2 * (star Δg ⬝ᵥ W *ᵥ g_hat) +
      star g_hat ⬝ᵥ W *ᵥ g_hat = 2 - 2 * Complex.I := by
    simp [W, g_hat, Δg, dotProduct]; ring
  rw [hval]
  norm_num

private lemma vecMulVec_wHat_toBlocks {N : ℕ} (w_b : EuclideanSpace ℂ (Fin N)) :
    let W := Matrix.vecMulVec (wHat w_b) (star (wHat w_b))
    W.toBlocks₁₁ = Matrix.vecMulVec w_b.ofLp (star w_b.ofLp) ∧
      W.toBlocks₁₁ = W.toBlocks₁₂ ∧ W.toBlocks₁₁ = W.toBlocks₂₁ ∧
      W.toBlocks₁₁ = W.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.vecMulVec_apply]

private lemma trace_re_vecMulVec_w_eq {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    (Matrix.vecMulVec w.ofLp (star w.ofLp)).trace.re = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma dotProduct_vecMulVec_wHat_eq_gain_sq {N M : ℕ} (net : IRSNetwork N M)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) (δIW : Fin M → ℂ) (δAW : Fin N → ℂ) :
    (star (gWillieVec net q + deltaGWillieVec net q δIW δAW) ⬝ᵥ
        Matrix.vecMulVec (wHat w_b) (star (wHat w_b)) *ᵥ
          (gWillieVec net q + deltaGWillieVec net q δIW δAW)).re =
      ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b‖ ^ 2 := by
  have hg := gWillieVec_perturbedWillieNet net q δIW δAW
  rw [← hg, Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  have hst : star (wHat w_b) ⬝ᵥ gWillieVec (perturbedWillieNet net δIW δAW) q =
      star (star (gWillieVec (perturbedWillieNet net δIW δAW) q) ⬝ᵥ wHat w_b) := by
    simp [dotProduct, mul_comm]
  rw [hst, star_gWillieVec_dotProduct_wHat]
  simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

/-- Repaired feasibility predicate for Sub-Problem 5 SDR (`\eqref{slemma1}`–`\eqref{slemma2}`),
using block `[I_N, 0]` power bound `W₁₁.trace.re ≤ P_total` and `[I_N, -I_N]` block consistency. -/
def SubProblem5RepairedFeasible {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (q : Fin M → ℂ) (ε : ℝ) (C_W : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  W_hat.PosSemidef ∧
    W_hat.toBlocks₁₁.trace.re ≤ net.P_total ∧
    W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂ ∧
    W_hat.toBlocks₁₁ = W_hat.toBlocks₂₁ ∧
    W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂ ∧
    ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
      (Matrix.complexHomogQuadMatrix W_hat (W_hat *ᵥ gWillieVec net q)
          ((star (gWillieVec net q) ⬝ᵥ W_hat *ᵥ gWillieVec net q).re -
            net.σW_sq * (klLowerBound ε - 1)) +
        η₁ • Matrix.complexHomogQuadMatrix C_W 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
      (η₂ • Matrix.complexHomogQuadMatrix C_W 0 (-(u.v_IW + u.v_AW)) -
        Matrix.complexHomogQuadMatrix W_hat (W_hat *ᵥ gWillieVec net q)
          ((star (gWillieVec net q) ⬝ᵥ W_hat *ᵥ gWillieVec net q).re -
            net.σW_sq * (klUpperBound ε - 1))).PosSemidef

/-- Definitional unfolding of `SubProblem5RepairedFeasible`. -/
theorem subProblem5RepairedFeasible_def {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (q : Fin M → ℂ) (ε : ℝ) (C_W : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    SubProblem5RepairedFeasible net u q ε C_W W_hat =
      (W_hat.PosSemidef ∧
        W_hat.toBlocks₁₁.trace.re ≤ net.P_total ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₁ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂ ∧
        ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
          (Matrix.complexHomogQuadMatrix W_hat (W_hat *ᵥ gWillieVec net q)
              ((star (gWillieVec net q) ⬝ᵥ W_hat *ᵥ gWillieVec net q).re -
                net.σW_sq * (klLowerBound ε - 1)) +
            η₁ • Matrix.complexHomogQuadMatrix C_W 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
          (η₂ • Matrix.complexHomogQuadMatrix C_W 0 (-(u.v_IW + u.v_AW)) -
            Matrix.complexHomogQuadMatrix W_hat (W_hat *ᵥ gWillieVec net q)
              ((star (gWillieVec net q) ⬝ᵥ W_hat *ᵥ gWillieVec net q).re -
                net.σW_sq * (klUpperBound ε - 1))).PosSemidef) := by rfl

/-- Characterization of `SubProblem5RepairedFeasible`. -/
@[simp, grind =]
theorem subProblem5RepairedFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {u : WCSIUncertainty N M} {q : Fin M → ℂ} {ε : ℝ}
    {C_W W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} :
    SubProblem5RepairedFeasible net u q ε C_W W_hat ↔
      W_hat.PosSemidef ∧
        W_hat.toBlocks₁₁.trace.re ≤ net.P_total ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₁ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂ ∧
        ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
          (Matrix.complexHomogQuadMatrix W_hat (W_hat *ᵥ gWillieVec net q)
              ((star (gWillieVec net q) ⬝ᵥ W_hat *ᵥ gWillieVec net q).re -
                net.σW_sq * (klLowerBound ε - 1)) +
            η₁ • Matrix.complexHomogQuadMatrix C_W 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
          (η₂ • Matrix.complexHomogQuadMatrix C_W 0 (-(u.v_IW + u.v_AW)) -
            Matrix.complexHomogQuadMatrix W_hat (W_hat *ᵥ gWillieVec net q)
              ((star (gWillieVec net q) ⬝ᵥ W_hat *ᵥ gWillieVec net q).re -
                net.σW_sq * (klUpperBound ε - 1))).PosSemidef := by rfl

/-- Rank-one recovery from block-consistent PSD `W_hat` to `wHat w_b` and `PowerConstraint`. -/
theorem subProblem5_rankOne_recover {N : ℕ} {P_total : ℝ}
    {W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hPSD : W_hat.PosSemidef)
    (hPow : W_hat.toBlocks₁₁.trace.re ≤ P_total)
    (h12 : W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂)
    (h22 : W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂)
    (hrank : W_hat.rank ≤ 1) :
    ∃ w_b : EuclideanSpace ℂ (Fin N),
      W_hat = Matrix.vecMulVec (wHat w_b) (star (wHat w_b)) ∧
      PowerConstraint P_total w_b := by
  obtain ⟨v, hv⟩ := exists_vecMulVec_of_posSemidef_of_rank_le_one hPSD hrank
  have heq : ∀ i : Fin N, v.ofLp (Sum.inl i) = v.ofLp (Sum.inr i) := by
    by_cases h0 : ∀ i : Fin N, v.ofLp (Sum.inl i) = 0
    · intro i
      have hdiag : W_hat (Sum.inr i) (Sum.inr i) = 0 := by
        have h := congrFun (congrFun h22 i) i
        simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply] at h
        have h11 : W_hat (Sum.inl i) (Sum.inl i) = 0 := by
          simp [hv, Matrix.vecMulVec_apply, h0 i]
        exact h.symm.trans h11
      rw [hv, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
        Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hdiag
      rw [h0 i, hdiag]
    · push Not at h0
      obtain ⟨i₀, hi₀⟩ := h0
      intro j
      have hij : W_hat (Sum.inl i₀) (Sum.inl j) = W_hat (Sum.inl i₀) (Sum.inr j) :=
        congrFun (congrFun h12 i₀) j
      simp only [hv, Matrix.vecMulVec_apply, Pi.star_apply] at hij
      exact star_injective (mul_left_cancel₀ hi₀ hij)
  let w_b : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i))
  have hv_eq : v.ofLp = wHat w_b := by
    ext (i | i)
    · rfl
    · exact (heq i).symm
  have hW_eq : W_hat = Matrix.vecMulVec (wHat w_b) (star (wHat w_b)) := by
    rw [hv, hv_eq]
  refine ⟨w_b, hW_eq, ?_⟩
  rw [powerConstraint_iff, ← trace_re_vecMulVec_w_eq w_b,
    ← (vecMulVec_wHat_toBlocks w_b).1, ← hW_eq]
  exact hPow

/-- **Soundness of repaired Sub-Problem 5 LMI (`\eqref{slemma1}`–`\eqref{slemma2}`)**: under any
pullback bound into `ellipsoidSet C_W (v_IW + v_AW)`, a rank-1 solution `wHat w_b` satisfies
`PowerConstraint` and the uniform worst-case KL bound `D(p₀ ‖ p₁) ≤ 2ε²`. -/
theorem subProblem5_repaired_lmi_sound {N M : ℕ} (net : IRSNetwork N M) (hσW : 0 < net.σW_sq)
    (u : WCSIUncertainty N M) (q : Fin M → ℂ) (ε : ℝ)
    (C_W : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (w_b : EuclideanSpace ℂ (Fin N))
    (hPull : ∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
      deltaGWillieVec net q δIW δAW ∈ ellipsoidSet C_W (u.v_IW + u.v_AW))
    (hFeas : SubProblem5RepairedFeasible net u q ε C_W
      (Matrix.vecMulVec (wHat w_b) (star (wHat w_b)))) :
    PowerConstraint net.P_total w_b ∧
      ∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
          (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2 := by
  rcases hFeas with ⟨hPSD, hPow, _, _, _, η₁, η₂, hη₁, hη₂, hLMI₁, hLMI₂⟩
  have hPow' : PowerConstraint net.P_total w_b := by
    rw [powerConstraint_iff, ← trace_re_vecMulVec_w_eq w_b, ← (vecMulVec_wHat_toBlocks w_b).1]
    exact hPow
  refine ⟨hPow', fun δIW hIW δAW hAW ↦ ?_⟩
  let W := Matrix.vecMulVec (wHat w_b) (star (wHat w_b))
  let g := gWillieVec net q
  let Δg := deltaGWillieVec net q δIW δAW
  have hΔg : Matrix.complexInhomogQuad C_W 0 (-(u.v_IW + u.v_AW)) Δg ≤ 0 :=
    (mem_ellipsoidSet_iff_complexInhomogQuad C_W (u.v_IW + u.v_AW) Δg).mp
      (hPull δIW hIW δAW hAW)
  have hlow := Matrix.complexInhomogQuad_nonneg_of_lmi hη₁ hLMI₁ Δg hΔg
  have hup := Matrix.complexInhomogQuad_nonpos_of_lmi hη₂ hLMI₂ Δg hΔg
  have hsub1 : Matrix.complexInhomogQuad W (W *ᵥ g)
      ((star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1)) Δg =
      (star (g + Δg) ⬝ᵥ W *ᵥ (g + Δg)).re - net.σW_sq * (klLowerBound ε - 1) := by
    rw [re_quad_add_eq_complexInhomogQuad hPSD.isHermitian g Δg]
    simp [Matrix.complexInhomogQuad_apply]; ring
  have hsub2 : Matrix.complexInhomogQuad W (W *ᵥ g)
      ((star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klUpperBound ε - 1)) Δg =
      (star (g + Δg) ⬝ᵥ W *ᵥ (g + Δg)).re - net.σW_sq * (klUpperBound ε - 1) := by
    rw [re_quad_add_eq_complexInhomogQuad hPSD.isHermitian g Δg]
    simp [Matrix.complexInhomogQuad_apply]; ring
  rw [hsub1, sub_nonneg] at hlow
  rw [hsub2, sub_nonpos] at hup
  rw [dotProduct_vecMulVec_wHat_eq_gain_sq] at hlow hup
  exact (klNullAlt_le_iff_gain_bounds (perturbedWillieNet net δIW δAW) hσW q w_b ε).mpr
    ⟨hlow, hup⟩

/-- Joint block-diagonal uncertainty matrix $\mathbf{C}_{\mathrm{joint}} =
\mathrm{diag}(\mathbf{C}_{\mathrm{IW}}, \mathbf{C}_{\mathrm{AW}})$ over
`Fin M ⊕ Fin N`. -/
def jointEllipsoidMatrix {N M : ℕ} (u : WCSIUncertainty N M) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  Matrix.fromBlocks u.C_IW 0 0 u.C_AW

/-- Definitional unfolding of `jointEllipsoidMatrix`. -/
theorem jointEllipsoidMatrix_def {N M : ℕ} (u : WCSIUncertainty N M) :
    jointEllipsoidMatrix u = Matrix.fromBlocks u.C_IW 0 0 u.C_AW := by rfl

private lemma jointEllipsoidMatrix_quad {N M : ℕ} (u : WCSIUncertainty N M)
    (δIW : Fin M → ℂ) (δAW : Fin N → ℂ) :
    (star (Sum.elim δIW δAW) ⬝ᵥ jointEllipsoidMatrix u *ᵥ Sum.elim δIW δAW).re =
      (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re := by
  rw [jointEllipsoidMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.zero_mulVec, add_zero, zero_add, Complex.add_re]
  rfl

private lemma complexInhomogQuad_pullback {n m : Type*} [Fintype n] [Fintype m]
    (P : Matrix n m ℂ) (W : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (δ : m → ℂ) :
    Matrix.complexInhomogQuad (Pᴴ * W * P) (Pᴴ *ᵥ b) c δ =
      Matrix.complexInhomogQuad W b c (P *ᵥ δ) := by
  rw [Matrix.complexInhomogQuad_apply, Matrix.complexInhomogQuad_apply]
  have h1 : star δ ⬝ᵥ (Pᴴ * W * P) *ᵥ δ = star (P *ᵥ δ) ⬝ᵥ W *ᵥ (P *ᵥ δ) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have h2 : star (Pᴴ *ᵥ b) ⬝ᵥ δ = star b ⬝ᵥ (P *ᵥ δ) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  rw [h1, h2]

/-- Direct joint-space `(δIW, δAW)` LMI feasibility predicate for Sub-Problem 5, eliminating the
undefined intermediate `C_W` matrix via `wPullbackMatrix` and `jointEllipsoidMatrix`. -/
def SubProblem5DirectJointFeasible {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (q : Fin M → ℂ) (ε : ℝ) (W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  let P := wPullbackMatrix net q
  let g := gWillieVec net q
  let C_J := jointEllipsoidMatrix u
  W_hat.PosSemidef ∧
    W_hat.toBlocks₁₁.trace.re ≤ net.P_total ∧
    W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂ ∧
    W_hat.toBlocks₁₁ = W_hat.toBlocks₂₁ ∧
    W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂ ∧
    ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
      (Matrix.complexHomogQuadMatrix (Pᴴ * W_hat * P) (Pᴴ *ᵥ (W_hat *ᵥ g))
          ((star g ⬝ᵥ W_hat *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1)) +
        η₁ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
      (η₂ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW)) -
        Matrix.complexHomogQuadMatrix (Pᴴ * W_hat * P) (Pᴴ *ᵥ (W_hat *ᵥ g))
          ((star g ⬝ᵥ W_hat *ᵥ g).re - net.σW_sq * (klUpperBound ε - 1))).PosSemidef

/-- Definitional unfolding of `SubProblem5DirectJointFeasible`. -/
theorem subProblem5DirectJointFeasible_def {N M : ℕ} (net : IRSNetwork N M)
    (u : WCSIUncertainty N M) (q : Fin M → ℂ) (ε : ℝ)
    (W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    SubProblem5DirectJointFeasible net u q ε W_hat =
      (let P := wPullbackMatrix net q
      let g := gWillieVec net q
      let C_J := jointEllipsoidMatrix u
      W_hat.PosSemidef ∧
        W_hat.toBlocks₁₁.trace.re ≤ net.P_total ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₁ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂ ∧
        ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
          (Matrix.complexHomogQuadMatrix (Pᴴ * W_hat * P) (Pᴴ *ᵥ (W_hat *ᵥ g))
              ((star g ⬝ᵥ W_hat *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1)) +
            η₁ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
          (η₂ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW)) -
            Matrix.complexHomogQuadMatrix (Pᴴ * W_hat * P) (Pᴴ *ᵥ (W_hat *ᵥ g))
              ((star g ⬝ᵥ W_hat *ᵥ g).re -
                net.σW_sq * (klUpperBound ε - 1))).PosSemidef) := by rfl

/-- Characterization of `SubProblem5DirectJointFeasible`. -/
@[simp, grind =]
theorem subProblem5DirectJointFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {u : WCSIUncertainty N M} {q : Fin M → ℂ} {ε : ℝ}
    {W_hat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} :
    SubProblem5DirectJointFeasible net u q ε W_hat ↔
      let P := wPullbackMatrix net q
      let g := gWillieVec net q
      let C_J := jointEllipsoidMatrix u
      W_hat.PosSemidef ∧
        W_hat.toBlocks₁₁.trace.re ≤ net.P_total ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₁₂ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₁ ∧
        W_hat.toBlocks₁₁ = W_hat.toBlocks₂₂ ∧
        ∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
          (Matrix.complexHomogQuadMatrix (Pᴴ * W_hat * P) (Pᴴ *ᵥ (W_hat *ᵥ g))
              ((star g ⬝ᵥ W_hat *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1)) +
            η₁ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
          (η₂ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW)) -
            Matrix.complexHomogQuadMatrix (Pᴴ * W_hat * P) (Pᴴ *ᵥ (W_hat *ᵥ g))
              ((star g ⬝ᵥ W_hat *ᵥ g).re -
                net.σW_sq * (klUpperBound ε - 1))).PosSemidef := by rfl

/-- **Unconditional soundness of the direct joint-space LMI**: without any undefined `C_W`
assumption, every rank-1 solution `wHat w_b` of `SubProblem5DirectJointFeasible` satisfies
`PowerConstraint net.P_total w_b` and uniform covertness `D(p₀ ‖ p₁) ≤ 2ε²` over all
`(δIW, δAW) ∈ ellipsoidSet u.C_IW u.v_IW × ellipsoidSet u.C_AW u.v_AW`. -/
theorem subProblem5_directJointLMI_sound {N M : ℕ} (net : IRSNetwork N M) (hσW : 0 < net.σW_sq)
    (u : WCSIUncertainty N M) (q : Fin M → ℂ) (ε : ℝ) (w_b : EuclideanSpace ℂ (Fin N))
    (hFeas : SubProblem5DirectJointFeasible net u q ε
      (Matrix.vecMulVec (wHat w_b) (star (wHat w_b)))) :
    PowerConstraint net.P_total w_b ∧
      ∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
          (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2 := by
  rcases hFeas with ⟨hPSD, hPow, _, _, _, η₁, η₂, hη₁, hη₂, hLMI₁, hLMI₂⟩
  have hPow' : PowerConstraint net.P_total w_b := by
    rw [powerConstraint_iff, ← trace_re_vecMulVec_w_eq w_b, ← (vecMulVec_wHat_toBlocks w_b).1]
    exact hPow
  refine ⟨hPow', fun δIW hIW δAW hAW ↦ ?_⟩
  let W := Matrix.vecMulVec (wHat w_b) (star (wHat w_b))
  let P := wPullbackMatrix net q
  let g := gWillieVec net q
  let δ := Sum.elim δIW δAW
  have hδ : Matrix.complexInhomogQuad (jointEllipsoidMatrix u) 0 (-(u.v_IW + u.v_AW)) δ ≤ 0 := by
    rw [Matrix.complexInhomogQuad_apply, jointEllipsoidMatrix_quad]
    simp only [star_zero, zero_dotProduct, Complex.zero_re, mul_zero, add_zero]
    rw [mem_ellipsoidSet_iff] at hIW hAW
    linarith
  have hlow := Matrix.complexInhomogQuad_nonneg_of_lmi hη₁ hLMI₁ δ hδ
  have hup := Matrix.complexInhomogQuad_nonpos_of_lmi hη₂ hLMI₂ δ hδ
  rw [complexInhomogQuad_pullback, ← deltaGWillieVec_eq_wPullbackMatrix_mulVec] at hlow hup
  have hsub1 : Matrix.complexInhomogQuad W (W *ᵥ g)
      ((star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1))
      (deltaGWillieVec net q δIW δAW) =
      (star (g + deltaGWillieVec net q δIW δAW) ⬝ᵥ
        W *ᵥ (g + deltaGWillieVec net q δIW δAW)).re -
      net.σW_sq * (klLowerBound ε - 1) := by
    rw [re_quad_add_eq_complexInhomogQuad hPSD.isHermitian]
    simp [Matrix.complexInhomogQuad_apply]; ring
  have hsub2 : Matrix.complexInhomogQuad W (W *ᵥ g)
      ((star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klUpperBound ε - 1))
      (deltaGWillieVec net q δIW δAW) =
      (star (g + deltaGWillieVec net q δIW δAW) ⬝ᵥ
        W *ᵥ (g + deltaGWillieVec net q δIW δAW)).re -
      net.σW_sq * (klUpperBound ε - 1) := by
    rw [re_quad_add_eq_complexInhomogQuad hPSD.isHermitian]
    simp [Matrix.complexInhomogQuad_apply]; ring
  rw [hsub1, sub_nonneg] at hlow
  rw [hsub2, sub_nonpos] at hup
  rw [dotProduct_vecMulVec_wHat_eq_gain_sq] at hlow hup
  exact (klNullAlt_le_iff_gain_bounds (perturbedWillieNet net δIW δAW) hσW q w_b ε).mpr
    ⟨hlow, hup⟩

/-- **Exact characterization of rank-1 direct joint-space LMI feasibility via Lemma 1**:
by Slater strict feasibility at `0` (`0 < v_IW + v_AW`), a rank-1 lift `wHat w_b` satisfies
`SubProblem5DirectJointFeasible` if and only if `w_b` obeys `PowerConstraint` and uniform
covertness `D(p₀ ‖ p₁) ≤ 2ε²` over the joint ellipsoid
`Re(δIW^H C_IW δIW) + Re(δAW^H C_AW δAW) ≤ v_IW + v_AW`. -/
theorem subProblem5_directJointLMI_rankOne_iff {N M : ℕ} (net : IRSNetwork N M)
    (hσW : 0 < net.σW_sq) (u : WCSIUncertainty N M) (q : Fin M → ℂ) (ε : ℝ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    SubProblem5DirectJointFeasible net u q ε
        (Matrix.vecMulVec (wHat w_b) (star (wHat w_b))) ↔
      PowerConstraint net.P_total w_b ∧
        ∀ (δIW : Fin M → ℂ) (δAW : Fin N → ℂ),
          (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re ≤ u.v_IW + u.v_AW →
          (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
            (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2 := by
  let W := Matrix.vecMulVec (wHat w_b) (star (wHat w_b))
  let P := wPullbackMatrix net q
  let g := gWillieVec net q
  let C_J := jointEllipsoidMatrix u
  have hW_psd : W.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hblocks := vecMulVec_wHat_toBlocks w_b
  have hCJ_herm : C_J.IsHermitian := by
    rw [Matrix.IsHermitian, show C_J = Matrix.fromBlocks u.C_IW 0 0 u.C_AW from rfl,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      u.hCIW_psd.isHermitian.eq, u.hCAW_psd.isHermitian.eq]
    simp only [Matrix.conjTranspose_zero]
  have hPWP_herm : (Pᴴ * W * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hW_psd.isHermitian.eq, Matrix.mul_assoc]
  have hSlater : ∃ x₀ : Fin M ⊕ Fin N → ℂ,
      Matrix.complexInhomogQuad C_J 0 (-(u.v_IW + u.v_AW)) x₀ < 0 :=
    ⟨0, by rw [Matrix.complexInhomogQuad_zero, neg_lt_zero]; exact add_pos u.hvIW_pos u.hvAW_pos⟩
  have hLMI_iff :
      (∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧
        (Matrix.complexHomogQuadMatrix (Pᴴ * W * P) (Pᴴ *ᵥ (W *ᵥ g))
            ((star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1)) +
          η₁ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW))).PosSemidef ∧
        (η₂ • Matrix.complexHomogQuadMatrix C_J 0 (-(u.v_IW + u.v_AW)) -
          Matrix.complexHomogQuadMatrix (Pᴴ * W * P) (Pᴴ *ᵥ (W *ᵥ g))
            ((star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klUpperBound ε - 1))).PosSemidef) ↔
      ∀ (δIW : Fin M → ℂ) (δAW : Fin N → ℂ),
        (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re ≤ u.v_IW + u.v_AW →
        (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
          (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2 := by
    have hsplit : ∀ (Q₁ Q₂ : ℝ → Prop),
        (∃ η₁ η₂ : ℝ, 0 ≤ η₁ ∧ 0 ≤ η₂ ∧ Q₁ η₁ ∧ Q₂ η₂) ↔
          (∃ η₁ : ℝ, 0 ≤ η₁ ∧ Q₁ η₁) ∧ (∃ η₂ : ℝ, 0 ≤ η₂ ∧ Q₂ η₂) := fun _ _ ↦
      ⟨fun ⟨η₁, η₂, h1, h2, q1, q2⟩ ↦ ⟨⟨η₁, h1, q1⟩, ⟨η₂, h2, q2⟩⟩,
        fun ⟨⟨η₁, h1, q1⟩, ⟨η₂, h2, q2⟩⟩ ↦ ⟨η₁, η₂, h1, h2, q1, q2⟩⟩
    rw [hsplit]
    have h1 := (lemma1_sLemma_ge_iff hCJ_herm hPWP_herm hSlater
      (b₁ := 0) (g := Pᴴ *ᵥ (W *ᵥ g))
      (c₁ := -(u.v_IW + u.v_AW))
      (γ := (star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klLowerBound ε - 1))).symm
    have h2 := (lemma1_sLemma_iff hCJ_herm hPWP_herm hSlater
      (b₁ := 0) (b₂ := Pᴴ *ᵥ (W *ᵥ g))
      (c₁ := -(u.v_IW + u.v_AW))
      (c₂ := (star g ⬝ᵥ W *ᵥ g).re - net.σW_sq * (klUpperBound ε - 1))).symm
    rw [h1, h2]
    have hforall : ∀ (R : (Fin M ⊕ Fin N → ℂ) → Prop),
        (∀ δ : Fin M ⊕ Fin N → ℂ, R δ) ↔
          ∀ (δIW : Fin M → ℂ) (δAW : Fin N → ℂ), R (Sum.elim δIW δAW) := fun R ↦
      ⟨fun h δIW δAW ↦ h (Sum.elim δIW δAW), fun h δ ↦ by
        have hδ : δ = Sum.elim (fun i ↦ δ (Sum.inl i)) (fun j ↦ δ (Sum.inr j)) := by
          ext (i | j) <;> rfl
        rw [hδ]
        exact h _ _⟩
    have hquad_eval : ∀ (δIW : Fin M → ℂ) (δAW : Fin N → ℂ) (c₀ : ℝ),
        Matrix.complexInhomogQuad (Pᴴ * W * P) (Pᴴ *ᵥ (W *ᵥ g))
            ((star g ⬝ᵥ W *ᵥ g).re - c₀) (Sum.elim δIW δAW) =
          ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b‖ ^ 2 - c₀ := by
      intro δIW δAW c₀
      rw [complexInhomogQuad_pullback, ← deltaGWillieVec_eq_wPullbackMatrix_mulVec]
      have hsub : Matrix.complexInhomogQuad W (W *ᵥ g) ((star g ⬝ᵥ W *ᵥ g).re - c₀)
          (deltaGWillieVec net q δIW δAW) =
          (star (g + deltaGWillieVec net q δIW δAW) ⬝ᵥ
            W *ᵥ (g + deltaGWillieVec net q δIW δAW)).re - c₀ := by
        rw [re_quad_add_eq_complexInhomogQuad hW_psd.isHermitian]
        simp [Matrix.complexInhomogQuad_apply]; ring
      rw [hsub, dotProduct_vecMulVec_wHat_eq_gain_sq]
    have hball : ∀ (δIW : Fin M → ℂ) (δAW : Fin N → ℂ),
        Matrix.complexInhomogQuad C_J 0 (-(u.v_IW + u.v_AW)) (Sum.elim δIW δAW) ≤ 0 ↔
          (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re ≤
            u.v_IW + u.v_AW := by
      intro δIW δAW
      rw [Matrix.complexInhomogQuad_apply, jointEllipsoidMatrix_quad]
      simp only [star_zero, zero_dotProduct, Complex.zero_re, mul_zero, add_zero]
      rw [add_neg_le_iff_le_add, zero_add]
    rw [hforall, hforall]
    simp only [hquad_eval, hball, sub_nonneg, sub_nonpos, ← forall_and]
    refine forall₃_congr fun δIW δAW _ ↦ ?_
    exact (klNullAlt_le_iff_gain_bounds (perturbedWillieNet net δIW δAW) hσW q w_b ε).symm
  have hpow : W.toBlocks₁₁.trace.re ≤ net.P_total ↔ PowerConstraint net.P_total w_b := by
    rw [powerConstraint_iff, ← trace_re_vecMulVec_w_eq w_b, ← hblocks.1]
  rw [subProblem5DirectJointFeasible_iff]
  exact ⟨fun ⟨_, hpow', _, _, _, hlmi⟩ ↦ ⟨hpow.mp hpow', hLMI_iff.mp hlmi⟩,
    fun ⟨hpow', hlmi⟩ ↦ ⟨hW_psd, hpow.mpr hpow', hblocks.2.1, hblocks.2.2.1, hblocks.2.2.2,
      hLMI_iff.mpr hlmi⟩⟩

end SubProblem5

/-! ### 4. Sub-Problem 6, Algorithm 3, and Section IV-C (`\eqref{problem3}`) -/

section SubProblem6AndAlgorithm3

private lemma hermTraceInner_vecMulVec_right' {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (v : n → ℂ) :
    Matrix.hermTraceInner A (Matrix.vecMulVec v (star v)) = (star v ⬝ᵥ A *ᵥ v).re := by
  rw [Matrix.hermTraceInner_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermTraceInner_basisDiag' {M : ℕ} (m : Fin M ⊕ Unit)
    (Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ) :
    Matrix.hermTraceInner (basisDiag m) Q_bar = (Q_bar m m).re := by
  rw [basisDiag_def, Matrix.hermTraceInner_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single m (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi])
    (fun hm ↦ (hm (Finset.mem_univ m)).elim),
    Finset.sum_eq_single m (fun _ _ hj ↦ by simp [hj.symm])
      (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
  simp

private lemma rank_vecMulVec_qLift {M : ℕ} (q : Fin M → ℂ) :
    (Matrix.vecMulVec (qLift q) (star (qLift q))).rank = 1 := by
  classical
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  by_contra hlt
  have hr0 : (Matrix.vecMulVec (qLift q) (star (qLift q))).rank = 0 := by omega
  have hmem : Matrix.vecMulVec (qLift q) (star (qLift q)) *ᵥ Pi.single (Sum.inr ()) (1 : ℂ) ∈
      LinearMap.range (Matrix.vecMulVec (qLift q) (star (qLift q))).mulVecLin :=
    ⟨Pi.single (Sum.inr ()) 1, rfl⟩
  rw [Submodule.finrank_eq_zero.mp hr0, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem (Sum.inr ())
  simp [Matrix.vecMulVec_apply, qLift_inr] at h1

/-- Feasibility predicate for Sub-Problem 6 (`\eqref{problem2sub2}`). -/
def SubProblem6Feasible {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N))
    (ε : ℝ) (q : Fin M → ℂ) : Prop :=
  net.σW_sq * (klLowerBound ε - 1) ≤ ‖effectiveWillieGain net q w_b‖ ^ 2 ∧
    ‖effectiveWillieGain net q w_b‖ ^ 2 ≤ net.σW_sq * (klUpperBound ε - 1) ∧
    UnitModulusPhase q

/-- Definitional unfolding of `SubProblem6Feasible`. -/
theorem subProblem6Feasible_def {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ) (q : Fin M → ℂ) :
    SubProblem6Feasible net w_b ε q =
      (net.σW_sq * (klLowerBound ε - 1) ≤ ‖effectiveWillieGain net q w_b‖ ^ 2 ∧
        ‖effectiveWillieGain net q w_b‖ ^ 2 ≤ net.σW_sq * (klUpperBound ε - 1) ∧
        UnitModulusPhase q) := by rfl

/-- Characterization of `SubProblem6Feasible`. -/
@[simp, grind =]
theorem subProblem6Feasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {w_b : EuclideanSpace ℂ (Fin N)} {ε : ℝ} {q : Fin M → ℂ} :
    SubProblem6Feasible net w_b ε q ↔
      net.σW_sq * (klLowerBound ε - 1) ≤ ‖effectiveWillieGain net q w_b‖ ^ 2 ∧
        ‖effectiveWillieGain net q w_b‖ ^ 2 ≤ net.σW_sq * (klUpperBound ε - 1) ∧
        UnitModulusPhase q := by rfl

/-- Equivalence of `SubProblem6Feasible` with nominal KL divergence covertness `D(p₀ ‖ p₁) ≤ 2ε²`
and unit-modulus phase shifts (`0 < net.σW_sq`). -/
theorem subProblem6Feasible_iff_kl {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ) (q : Fin M → ℂ) :
    SubProblem6Feasible net w_b ε q ↔
      (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal ≤ 2 * ε ^ 2 ∧
        UnitModulusPhase q := by
  rw [subProblem6Feasible_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(klNullAlt_le_iff_gain_bounds net hσ q w_b ε).mpr ⟨h1, h2⟩, h3⟩
  · rintro ⟨h1, h2⟩
    have hb := (klNullAlt_le_iff_gain_bounds net hσ q w_b ε).mp h1
    exact ⟨hb.1, hb.2, h2⟩

/-- Repaired SDP feasibility predicate for `\eqref{2sub2sdr}` retaining `+ ‖willieDirectGain‖^2`
and unit-diagonal constraints over all `Fin M ⊕ Unit`. -/
def SubProblem6SDPFeasible {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N))
    (ε : ℝ) (Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ) : Prop :=
  Q_bar.PosSemidef ∧
    net.σW_sq * (klLowerBound ε - 1) ≤
      Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
        ‖willieDirectGain net w_b‖ ^ 2 ∧
    Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
        ‖willieDirectGain net w_b‖ ^ 2 ≤
      net.σW_sq * (klUpperBound ε - 1) ∧
    ∀ m : Fin M ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1

/-- Definitional unfolding of `SubProblem6SDPFeasible`. -/
theorem subProblem6SDPFeasible_def {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ)
    (Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ) :
    SubProblem6SDPFeasible net w_b ε Q_bar =
      (Q_bar.PosSemidef ∧
        net.σW_sq * (klLowerBound ε - 1) ≤
          Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
            ‖willieDirectGain net w_b‖ ^ 2 ∧
        Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
            ‖willieDirectGain net w_b‖ ^ 2 ≤
          net.σW_sq * (klUpperBound ε - 1) ∧
        ∀ m : Fin M ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1) := by rfl

/-- Characterization of `SubProblem6SDPFeasible`. -/
@[simp, grind =]
theorem subProblem6SDPFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {w_b : EuclideanSpace ℂ (Fin N)} {ε : ℝ}
    {Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ} :
    SubProblem6SDPFeasible net w_b ε Q_bar ↔
      Q_bar.PosSemidef ∧
        net.σW_sq * (klLowerBound ε - 1) ≤
          Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
            ‖willieDirectGain net w_b‖ ^ 2 ∧
        Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
            ‖willieDirectGain net w_b‖ ^ 2 ≤
          net.σW_sq * (klUpperBound ε - 1) ∧
        ∀ m : Fin M ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1 := by rfl

/-- Rank-one lifting from Sub-Problem 6 (`\eqref{problem2sub2}`) to repaired `\eqref{2sub2sdr}`. -/
theorem subProblem6_rankOneLift {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ) {q : Fin M → ℂ}
    (hFeas : SubProblem6Feasible net w_b ε q) :
    let Q_bar := Matrix.vecMulVec (qLift q) (star (qLift q))
    SubProblem6SDPFeasible net w_b ε Q_bar ∧ Q_bar.rank = 1 ∧
      Matrix.hermTraceInner (bobPhaseQuadMatrix net w_b) Q_bar +
        ‖bobDirectGain net w_b‖ ^ 2 = ‖effectiveBobGain net q w_b‖ ^ 2 := by
  intro Q_bar
  rw [subProblem6Feasible_iff, unitModulusPhase_iff] at hFeas
  refine ⟨subProblem6SDPFeasible_iff.mpr
    ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_, ?_, fun m ↦ ?_⟩,
    rank_vecMulVec_qLift q, ?_⟩
  · rw [hermTraceInner_vecMulVec_right', re_qLift_williePhaseQuadMatrix_add]
    exact hFeas.1
  · rw [hermTraceInner_vecMulVec_right', re_qLift_williePhaseQuadMatrix_add]
    exact hFeas.2.1
  · rw [hermTraceInner_basisDiag']
    rcases m with i | u
    · simp only [Q_bar, Matrix.vecMulVec_apply, Pi.star_apply, qLift_inl, star_star]
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hFeas.2.2 i, one_pow]
    · simp [Q_bar, Matrix.vecMulVec_apply]
  · rw [hermTraceInner_vecMulVec_right', re_qLift_bobPhaseQuadMatrix_add]

/-- Exact rank-1 recovery from repaired `\eqref{2sub2sdr}` back to `\eqref{problem2sub2}`. -/
theorem subProblem6_rankOne_recover {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (ε : ℝ)
    {Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ}
    (hFeas : SubProblem6SDPFeasible net w_b ε Q_bar) (hrank : Q_bar.rank ≤ 1) :
    ∃ q : Fin M → ℂ, Q_bar = Matrix.vecMulVec (qLift q) (star (qLift q)) ∧
      SubProblem6Feasible net w_b ε q ∧ ‖effectiveBobGain net q w_b‖ ^ 2 =
        Matrix.hermTraceInner (bobPhaseQuadMatrix net w_b) Q_bar +
          ‖bobDirectGain net w_b‖ ^ 2 := by
  rw [subProblem6SDPFeasible_iff] at hFeas
  obtain ⟨v, hv⟩ := exists_vecMulVec_of_posSemidef_of_rank_le_one hFeas.1 hrank
  have hnorm (m : Fin M ⊕ Unit) : ‖v.ofLp m‖ = 1 := by
    have hm := hFeas.2.2.2 m
    rw [hv, hermTraceInner_basisDiag'] at hm
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hm
    nlinarith [norm_nonneg (v.ofLp m)]
  let α : ℂ := v.ofLp (Sum.inr ())
  have hα_norm : ‖α‖ = 1 := hnorm (Sum.inr ())
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_norm
  have hα_mul : α⁻¹ * star α⁻¹ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hα_norm]; norm_num
  let q : Fin M → ℂ := fun m ↦ star (α⁻¹ * v.ofLp (Sum.inl m))
  have hqLift_eq : qLift q = α⁻¹ • v.ofLp := by
    ext (i | u)
    · simp [q]
    · simp [α, inv_mul_cancel₀ hα_ne]
  have hQ_eq : Q_bar = Matrix.vecMulVec (qLift q) (star (qLift q)) := by
    rw [hqLift_eq, hv]; ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_smul]
    rw [← one_mul (v.ofLp i * star (v.ofLp j)), ← hα_mul]; ring
  refine ⟨q, hQ_eq, ⟨?_, ?_, unitModulusPhase_iff.mpr fun m ↦ by
    simp only [q, norm_star, norm_mul, norm_inv, hα_norm, hnorm (Sum.inl m), inv_one,
      mul_one]⟩, ?_⟩
  · rw [← re_qLift_williePhaseQuadMatrix_add, ← hermTraceInner_vecMulVec_right', ← hQ_eq]
    exact hFeas.2.1
  · rw [← re_qLift_williePhaseQuadMatrix_add, ← hermTraceInner_vecMulVec_right', ← hQ_eq]
    exact hFeas.2.2.1
  · rw [← re_qLift_bobPhaseQuadMatrix_add, ← hermTraceInner_vecMulVec_right', ← hQ_eq]

/-- Robust covert rate maximization feasibility predicate for `\eqref{problem2}` (`L870–879`). -/
def RobustPrimalFeasible {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (ε : ℝ) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) : Prop :=
  (∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
    (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
      (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2) ∧
    PowerConstraint net.P_total w_b ∧ UnitModulusPhase q

/-- Definitional unfolding of `RobustPrimalFeasible`. -/
theorem robustPrimalFeasible_def {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (ε : ℝ) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    RobustPrimalFeasible net u ε q w_b =
      ((∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
          (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2) ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q) := by rfl

/-- Characterization of `RobustPrimalFeasible`. -/
@[simp, grind =]
theorem robustPrimalFeasible_iff {N M : ℕ} {net : IRSNetwork N M} {u : WCSIUncertainty N M}
    {ε : ℝ} {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)} :
    RobustPrimalFeasible net u ε q w_b ↔
      (∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
          (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2) ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q := by rfl

/-- Algorithm 3 initialization `(w_b^{(0)}, q^{(0)})`, with `q^{(0)} = 1_M` (fixing the
`1_N` dimension typo in Algorithm 3 line 1). -/
noncomputable def alg3Init {N M : ℕ} (net : IRSNetwork N M) :
    EuclideanSpace ℂ (Fin N) × (Fin M → ℂ) :=
  alg2Init net

/-- Definitional unfolding of `alg3Init`. -/
theorem alg3Init_def {N M : ℕ} (net : IRSNetwork N M) :
    alg3Init net = alg2Init net := by rfl

/-- `alg3Init` satisfies Alice's transmit power bound when `0 ≤ net.P_total`. -/
theorem powerConstraint_alg3Init {N M : ℕ} (net : IRSNetwork N M) (hP : 0 ≤ net.P_total) :
    PowerConstraint net.P_total (alg3Init net).1 :=
  powerConstraint_alg2Init net hP

/-- `alg3Init` satisfies the unit-modulus IRS reflection constraint. -/
theorem unitModulusPhase_alg3Init {N M : ℕ} (net : IRSNetwork N M) :
    UnitModulusPhase (alg3Init net).2 :=
  unitModulusPhase_alg2Init net

/-- **Algorithm 3 per-iteration feasibility and `bobRate` monotonicity invariant**: a rank-1
`SubProblem5DirectJointFeasible` update `w₁` paired with a robust `SubProblem6Feasible` update
`q₁` preserves `RobustPrimalFeasible` at both half-steps and increases/maintains `bobRate`. -/
theorem alg3_step_feasible_and_monotone {N M : ℕ} (net : IRSNetwork N M) (hσB : 0 < net.σB_sq)
    (hσW : 0 < net.σW_sq) (u : WCSIUncertainty N M) (ε : ℝ) {q₀ q₁ : Fin M → ℂ}
    {w₀ w₁ : EuclideanSpace ℂ (Fin N)}
    (hFeas₀ : RobustPrimalFeasible net u ε q₀ w₀)
    (hSub5 : SubProblem5DirectJointFeasible net u q₀ ε
      (Matrix.vecMulVec (wHat w₁) (star (wHat w₁))))
    (hMono1 : ‖effectiveBobGain net q₀ w₀‖ ^ 2 ≤ ‖effectiveBobGain net q₀ w₁‖ ^ 2)
    (hSub6 : ∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
      SubProblem6Feasible (perturbedWillieNet net δIW δAW) w₁ ε q₁)
    (hMono2 : ‖effectiveBobGain net q₀ w₁‖ ^ 2 ≤ ‖effectiveBobGain net q₁ w₁‖ ^ 2) :
    RobustPrimalFeasible net u ε q₀ w₁ ∧ RobustPrimalFeasible net u ε q₁ w₁ ∧
      bobRate net q₀ w₀ ≤ bobRate net q₀ w₁ ∧ bobRate net q₀ w₁ ≤ bobRate net q₁ w₁ ∧
      bobRate net q₀ w₀ ≤ bobRate net q₁ w₁ := by
  obtain ⟨hPow₁, hKL₁⟩ := subProblem5_directJointLMI_sound net hσW u q₀ ε w₁ hSub5
  have hq₀ : UnitModulusPhase q₀ := (robustPrimalFeasible_iff.mp hFeas₀).2.2
  have h0IW : (0 : Fin M → ℂ) ∈ ellipsoidSet u.C_IW u.v_IW :=
    zero_mem_ellipsoidSet u.C_IW u.hvIW_pos.le
  have h0AW : (0 : Fin N → ℂ) ∈ ellipsoidSet u.C_AW u.v_AW :=
    zero_mem_ellipsoidSet u.C_AW u.hvAW_pos.le
  have hq₁ : UnitModulusPhase q₁ := (subProblem6Feasible_iff.mp (hSub6 0 h0IW 0 h0AW)).2.2
  have hKL₂ : ∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
      (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
        (willieLawAlt (perturbedWillieNet net δIW δAW) q₁ w₁)).toReal ≤ 2 * ε ^ 2 := by
    intro δIW hIW δAW hAW
    exact ((subProblem6Feasible_iff_kl (perturbedWillieNet net δIW δAW) hσW w₁ ε q₁).mp
      (hSub6 δIW hIW δAW hAW)).1
  have hR1 := (bobRate_le_bobRate_iff net hσB q₀ q₀ w₀ w₁).mpr hMono1
  have hR2 := (bobRate_le_bobRate_iff net hσB q₀ q₁ w₁ w₁).mpr hMono2
  exact ⟨⟨hKL₁, hPow₁, hq₀⟩, ⟨hKL₂, hPow₁, hq₁⟩, hR1, hR2, hR1.trans hR2⟩

/-- **Erratum note on literal Sub-Problem 6 (`L1033`)**: dropping the uncertainty sets `(32d)–(32e)`
in Sub-Problem 6 admits a nominally feasible `q₁` that violates `RobustPrimalFeasible`, even when
`(q₀, w_b)` is robustly feasible (`N = M = 1`, for every `ε > 0`). -/
theorem subProblem6_nominal_loses_robustness_counterexample {ε : ℝ} (hε : 0 < ε) :
    ∃ (net : IRSNetwork 1 1) (u : WCSIUncertainty 1 1) (w_b : EuclideanSpace ℂ (Fin 1))
      (q₀ q₁ : Fin 1 → ℂ),
      0 < net.σB_sq ∧ 0 < net.σW_sq ∧
      RobustPrimalFeasible net u ε q₀ w_b ∧ SubProblem6Feasible net w_b ε q₁ ∧
      ¬ RobustPrimalFeasible net u ε q₁ w_b := by
  let r : ℝ := klUpperBound ε - 1
  have hr : 0 < r := sub_pos.mpr (klLowerBound_lt_one_and_one_lt_klUpperBound hε).2
  let s : ℝ := Real.sqrt r
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
  let net : IRSNetwork 1 1 :=
    { h_AB := 0, h_AW := WithLp.toLp 2 ![(s : ℂ)], h_IB := 0,
      h_IW := WithLp.toLp 2 ![(s : ℂ)], H_AI := !![1],
      σB_sq := 1, σW_sq := 1, P_total := 1 }
  let u : WCSIUncertainty 1 1 :=
    { C_AW := 1, C_IW := 1, v_AW := r, v_IW := r,
      hCAW_psd := Matrix.PosSemidef.one, hCIW_psd := Matrix.PosSemidef.one,
      hvAW_pos := hr, hvIW_pos := hr }
  let w_b : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℂ)]
  let q₀ : Fin 1 → ℂ := ![-1]
  let q₁ : Fin 1 → ℂ := ![1]
  have hpow : PowerConstraint net.P_total w_b := by
    rw [powerConstraint_iff, EuclideanSpace.norm_sq_eq]
    simp [w_b, net]; norm_num
  have hgain₀ (δIW δAW : Fin 1 → ℂ) :
      ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q₀ w_b‖ ^ 2 =
        ‖(star (δAW 0) - star (δIW 0)) * (1 / 2 : ℂ)‖ ^ 2 := by
    simp only [effectiveWillieGain_def, effectiveWillieRow_apply, Fin.sum_univ_one,
      Fin.isValue, perturbedWillieNet_h_IW, perturbedWillieNet_h_AW,
      perturbedWillieNet_H_AI, PiLp.add_apply, dotProduct, net, w_b, q₀, star_add, Matrix.of_apply,
      Matrix.cons_val_fin_one, RCLike.star_def, Complex.conj_ofReal]
    congr 1; ring
  have hnorm_le {δ : Fin 1 → ℂ} (hδ : δ ∈ ellipsoidSet (1 : Matrix (Fin 1) (Fin 1) ℂ) r) :
      ‖δ 0‖ ≤ s := by
    rw [mem_ellipsoidSet_iff] at hδ
    have hsq : ‖δ 0‖ ^ 2 ≤ r := by
      simpa [dotProduct, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm, ← Complex.ofReal_pow] using hδ
    exact (Real.le_sqrt_of_sq_le hsq)
  have hlow_nonpos : 1 * (klLowerBound ε - 1) ≤ 0 := by
    linarith [klLowerBound_le_one ε]
  have hrob₀ : RobustPrimalFeasible net u ε q₀ w_b := by
    refine ⟨fun δIW hIW δAW hAW ↦ ?_, hpow,
      unitModulusPhase_iff.mpr fun i ↦ by fin_cases i; simp [q₀]⟩
    refine (klNullAlt_le_iff_gain_bounds (perturbedWillieNet net δIW δAW)
      zero_lt_one q₀ w_b ε).mpr ⟨hlow_nonpos.trans (sq_nonneg _), ?_⟩
    rw [perturbedWillieNet_σW_sq, hgain₀, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have htri : ‖star (δAW 0) - star (δIW 0)‖ ≤ 2 * s := by
      calc ‖star (δAW 0) - star (δIW 0)‖
          ≤ ‖star (δAW 0)‖ + ‖star (δIW 0)‖ := norm_sub_le _ _
        _ = ‖δAW 0‖ + ‖δIW 0‖ := by rw [norm_star, norm_star]
        _ ≤ s + s := add_le_add (hnorm_le hAW) (hnorm_le hIW)
        _ = 2 * s := by ring
    have hm : ‖star (δAW 0) - star (δIW 0)‖ * (1 / 2) ≤ s := by linarith
    calc (‖star (δAW 0) - star (δIW 0)‖ * (1 / 2)) ^ 2 ≤ s ^ 2 := by gcongr
      _ = 1 * (klUpperBound ε - 1) := by rw [hs2, one_mul]
  have hsub6 : SubProblem6Feasible net w_b ε q₁ := by
    refine ⟨hlow_nonpos.trans (sq_nonneg _), ?_,
      unitModulusPhase_iff.mpr fun i ↦ by fin_cases i; simp [q₁]⟩
    have hg : effectiveWillieGain net q₁ w_b = (s : ℂ) := by
      simp [effectiveWillieGain_def, effectiveWillieRow_apply, net, w_b, q₁, dotProduct]; ring
    rw [hg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs2, one_mul]
  have hnotrob₁ : ¬ RobustPrimalFeasible net u ε q₁ w_b := by
    intro hrob
    have hs_mem : (fun _ : Fin 1 ↦ (s : ℂ)) ∈ ellipsoidSet (1 : Matrix (Fin 1) (Fin 1) ℂ) r := by
      rw [mem_ellipsoidSet_iff]
      simp [dotProduct, ← sq, ← Complex.ofReal_pow, hs2]
    have hkl := (robustPrimalFeasible_iff.mp hrob).1 _ hs_mem _ hs_mem
    have hbd := (klNullAlt_le_iff_gain_bounds _ zero_lt_one q₁ w_b ε).mp hkl
    have hg : effectiveWillieGain (perturbedWillieNet net (fun _ ↦ (s : ℂ)) (fun _ ↦ (s : ℂ)))
        q₁ w_b = ((2 * s : ℝ) : ℂ) := by
      simp [effectiveWillieGain_def, effectiveWillieRow_apply, net, w_b, q₁, dotProduct]; ring
    have hup := hbd.2
    rw [perturbedWillieNet_σW_sq, hg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hup
    have h4 : (2 * s) ^ 2 = 4 * r := by rw [mul_pow, hs2]; norm_num
    rw [h4, one_mul] at hup
    linarith
  exact ⟨net, u, w_b, q₀, q₁, zero_lt_one, zero_lt_one, hrob₀, hsub6, hnotrob₁⟩

/-- Feasibility predicate for Section IV-C (`\eqref{problem3}`, `L1088–1097`) under the reverse KL
covertness constraint $D(p_1 \| p_0) \le 2\varepsilon^2$. -/
def RobustReverseKLFeasible {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (ε : ℝ) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) : Prop :=
  (∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
    (klDiv (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)
      (willieLawNull (perturbedWillieNet net δIW δAW))).toReal ≤ 2 * ε ^ 2) ∧
    PowerConstraint net.P_total w_b ∧ UnitModulusPhase q

/-- Definitional unfolding of `RobustReverseKLFeasible`. -/
theorem robustReverseKLFeasible_def {N M : ℕ} (net : IRSNetwork N M) (u : WCSIUncertainty N M)
    (ε : ℝ) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    RobustReverseKLFeasible net u ε q w_b =
      ((∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        (klDiv (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)
          (willieLawNull (perturbedWillieNet net δIW δAW))).toReal ≤ 2 * ε ^ 2) ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q) := by rfl

/-- Characterization of `RobustReverseKLFeasible`. -/
@[simp, grind =]
theorem robustReverseKLFeasible_iff {N M : ℕ} {net : IRSNetwork N M} {u : WCSIUncertainty N M}
    {ε : ℝ} {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)} :
    RobustReverseKLFeasible net u ε q w_b ↔
      (∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        (klDiv (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)
          (willieLawNull (perturbedWillieNet net δIW δAW))).toReal ≤ 2 * ε ^ 2) ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q := by rfl

/-- Level-set interval reformulation `(38)` of `\eqref{problem3}` (`L1112`):
`RobustReverseKLFeasible` holds iff `klLowerBound ε ≤ λ₀ / λ₁ ≤ klUpperBound ε` across all
admissible CSI errors, together with transmit power and unit-modulus constraints. -/
theorem robustReverseKLFeasible_iff_bounds {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (u : WCSIUncertainty N M) (ε : ℝ) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    RobustReverseKLFeasible net u ε q w_b ↔
      (∀ δIW ∈ ellipsoidSet u.C_IW u.v_IW, ∀ δAW ∈ ellipsoidSet u.C_AW u.v_AW,
        let net' := perturbedWillieNet net δIW δAW
        klLowerBound ε ≤ willieVarNull net' / willieVarAlt net' q w_b ∧
          willieVarNull net' / willieVarAlt net' q w_b ≤ klUpperBound ε) ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q := by
  rw [robustReverseKLFeasible_iff]
  refine and_congr_left fun _ ↦ forall₂_congr fun δIW _ ↦ forall₂_congr fun δAW _ ↦ ?_
  exact klAltNull_le_iff_bounds (perturbedWillieNet net δIW δAW) hσ q w_b ε

/-- Feasibility inclusion `\eqref{problem3}` → `\eqref{problem2}`: every feasible beamformer pair
under $D(p_1 \| p_0) \le 2\varepsilon^2$ is also robustly feasible under
$D(p_0 \| p_1) \le 2\varepsilon^2$. -/
theorem robustPrimalFeasible_of_robustReverseKLFeasible {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (u : WCSIUncertainty N M) (ε : ℝ) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N))
    (hRev : RobustReverseKLFeasible net u ε q w_b) :
    RobustPrimalFeasible net u ε q w_b := by
  rw [robustReverseKLFeasible_iff] at hRev
  exact robustPrimalFeasible_iff.mpr ⟨fun δIW hIW δAW hAW ↦
    klNullAlt_le_of_klAltNull_le (perturbedWillieNet net δIW δAW) hσ q w_b
      (hRev.1 δIW hIW δAW hAW), hRev.2⟩

end SubProblem6AndAlgorithm3

end Papers.arxiv_2109_00324
