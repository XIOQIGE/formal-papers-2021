module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.NonlinearExpectation
public import PaperLib.Probability.Decision.RiskMeasure

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Probability.Quantile

/-!
# Worst-Case Gelbrich Probabilities (Corollary 5) and VaR Reduction Tools

Formalization of Corollary 5 (`corollary:WC-prob`, `arxiv.tex:2087–2114`) and the attainment and
tail-probability reduction lemmas supporting Gelbrich VaR SDPs in Sections 5.1–5.2 of Nguyen,
Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `probDualSet`: dual SDP feasible objective values for `sup_{Q ∈ G_ρ} Q(ξ ∈ Xi)`.
- `worstCaseProb_gelbrich_eq_sInf_sdp`: **Corollary 5 (`corollary:WC-prob`)**.
- `dualProb_attained_le_beta`: attainment of `sInf (probDualSet ρ μHat SHat Xi) ≤ β`.
- `var_le_iff_real_gt`, `gelbrichVaR_eq_sInf_Tge`: worst-case Gelbrich VaR reduction to
  worst-case exceedance probabilities.

## Source correspondence

- `corollary:WC-prob` (`arxiv.tex:2087–2114`): `probDualSet`, `worstCaseProb_gelbrich_eq_sInf_sdp`.
- `arxiv.tex:2118–2127`: `var_le_iff_real_gt`, `gelbrichVaR_eq_sInf_Tge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section WorstCaseProb

variable {n : ℕ}

/-- Dual SDP feasible objective set for worst-case Gelbrich probability `sup_{Q ∈ G_ρ} Q(ξ ∈ Xi)`
(`corollary:WC-prob`, `arxiv.tex:2090–2099`). -/
def probDualSet (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (Xi : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
    0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧
      (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
      (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
      (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
      (∀ ξ ∈ Xi, 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) ∧
      val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace}

/-- Definitional expansion of `probDualSet`. -/
lemma probDualSet_def (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (Xi : Set (EuclideanSpace ℝ (Fin n))) :
    probDualSet ρ μHat SHat Xi =
      {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
          (∀ ξ ∈ Xi, 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  unfold probDualSet
  rfl

/-- Membership characterization for `probDualSet`. -/
lemma mem_probDualSet_iff {ρ : ℝ} {μHat : EuclideanSpace ℝ (Fin n)}
    {SHat : Matrix (Fin n) (Fin n) ℝ} {Xi : Set (EuclideanSpace ℝ (Fin n))} {val : ℝ} :
    val ∈ probDualSet ρ μHat SHat Xi ↔
      ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
          (∀ ξ ∈ Xi, 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace := by
  unfold probDualSet
  exact Iff.rfl

/-- **Corollary 5 (`corollary:WC-prob`) — Worst-case probabilities over Gelbrich ambiguity sets**:
for any measurable set `Xi ⊆ ℝ^n`, `0 < ρ`, and `SHat ∈ S_+^n`,
`sup_{Q ∈ G_ρ(μHat, SHat)} Q(ξ ∈ Xi)` equals its conic SDP dual (`arxiv.tex:2087–2100`). -/
theorem worstCaseProb_gelbrich_eq_sInf_sdp
    {ρ : ℝ} (hρ : 0 < ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {Xi : Set (EuclideanSpace ℝ (Fin n))} (hXi : MeasurableSet Xi) :
    sSup ((fun Q ↦ Q.real Xi) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
        (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
          (∀ ξ ∈ Xi, 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := Xi.indicator (fun _ ↦ 1)
  have hℓ : Measurable ℓ := measurable_const.indicator hXi
  have hInt : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat, Integrable ℓ Q := fun Q hQ ↦
    integrable_of_abs_le_quad hQ.1 hℓ (A := 1) (B := 0) fun ξ ↦ by
      by_cases h : ξ ∈ Xi <;> simp [ℓ, h]
  have hY_ne : (ellUpperDualSet ℓ).Nonempty := ⟨(1, 0, 0), Matrix.isSymm_zero, fun ξ ↦ by
    by_cases h : ξ ∈ Xi <;> simp [ℓ, h]⟩
  have heq := worstCaseExpectation_gelbrich_eq_sInf_sdp hρ μHat hSHat hℓ hInt hY_ne
  have himg : (fun Q ↦ Q.real Xi) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat =
      (fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat := by
    ext r; simp only [mem_image]
    exact exists_congr fun Q ↦ and_congr_right fun _ ↦ by
      rw [integral_indicator_const (1 : ℝ) hXi, smul_eq_mul, mul_one]
  rw [himg, heq]
  congr 1; ext val; simp only [mem_ofPred_eq]
  refine exists_congr fun γ ↦ exists_congr fun z ↦ exists_congr fun y₀ ↦ exists_congr fun y ↦
    exists_congr fun Y ↦ exists_congr fun Z ↦ ?_
  have hdual_iff : (y₀, y, Y) ∈ ellUpperDualSet ℓ ↔
      (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
        ∀ ξ ∈ Xi, 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫ := by
    rw [mem_ellUpperDualSet_iff, homogQuadMatrix_posSemidef_iff]
    refine ⟨fun ⟨hYs, hle⟩ ↦ ⟨⟨hYs, fun ξ ↦ ?_⟩, fun ξ hξ ↦ by
        simpa [ℓ, indicator_of_mem hξ] using hle ξ⟩,
      fun ⟨⟨hYs, h0⟩, h1⟩ ↦ ⟨hYs, fun ξ ↦ ?_⟩⟩
    · by_cases hmem : ξ ∈ Xi
      · linarith [show 1 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫ by
          simpa [ℓ, indicator_of_mem hmem] using hle ξ]
      · simpa [ℓ, indicator_of_notMem hmem] using hle ξ
    · by_cases hmem : ξ ∈ Xi
      · simpa [ℓ, indicator_of_mem hmem] using h1 ξ hmem
      · simpa [ℓ, indicator_of_notMem hmem] using h0 ξ
  simp only [hdual_iff]; tauto

private lemma isClosed_posSemidef_set {ι : Type*} [Finite ι] :
    IsClosed {M : Matrix ι ι ℝ | M.PosSemidef} := by
  classical
  have _ := Fintype.ofFinite ι
  have heq : {M : Matrix ι ι ℝ | M.PosSemidef} =
      (⋂ i : ι, ⋂ j : ι, {M : Matrix ι ι ℝ | M j i = M i j}) ∩
        (⋂ x : ι → ℝ, {M : Matrix ι ι ℝ | 0 ≤ x ⬝ᵥ M *ᵥ x}) := by
    ext M
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.isHermitian_iff_isSymm, star_trivial]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1.apply i j, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Matrix.ext fun i j ↦ h1 i j, h2⟩⟩
  rw [heq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
    ((continuous_apply i).comp (continuous_apply j))
    ((continuous_apply j).comp (continuous_apply i))).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec]; fun_prop

private lemma isClosed_posSemidef_preimage {α ι : Type*} [TopologicalSpace α] [Finite ι]
    (F : α → Matrix ι ι ℝ) (hF : ∀ i j, Continuous fun p ↦ F p i j) :
    IsClosed {p | (F p).PosSemidef} :=
  isClosed_posSemidef_set.preimage (continuous_pi fun i ↦ continuous_pi fun j ↦ hF i j)

private lemma psd_entry_abs_le_trace {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (i j : Fin n) : |M i j| ≤ M.trace := by
  have hdiag (k : Fin n) : 0 ≤ M k k ∧ M k k ≤ M.trace := by
    have hq (r : Fin n) : 0 ≤ M r r := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
        hM.dotProduct_mulVec_nonneg (Pi.single r 1)
    exact ⟨hq k, Finset.single_le_sum (fun r _ ↦ hq r) (Finset.mem_univ k)⟩
  have hsq : M i j ^ 2 ≤ M i i * M j j := by
    have hsym : M j i = M i j := (hM.isHermitian.apply j i).symm
    have hv (t : ℝ) : 0 ≤ M i i * t ^ 2 + 2 * M i j * t + M j j := by
      have h0 := hM.dotProduct_mulVec_nonneg (Pi.single i t + Pi.single j 1)
      simp only [dotProduct, star_trivial, Matrix.mulVec, Pi.add_apply, Pi.single_apply,
        mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, mul_one] at h0
      rw [hsym] at h0; linarith
    by_cases h0 : M i i = 0
    · by_contra! hgt
      have hne : M i j ≠ 0 := fun h ↦ by rw [h, h0] at hgt; linarith
      have hv1 := hv (-(M j j + 1) / (2 * M i j))
      rw [h0, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at hv1
      linarith
    · have hpos : 0 < M i i := lt_of_le_of_ne (hdiag i).1 (Ne.symm h0)
      have hv1 := hv (-M i j / M i i)
      have hid : M i i * (-M i j / M i i) ^ 2 + 2 * M i j * (-M i j / M i i) + M j j =
          (M i i * M j j - M i j ^ 2) / M i i := by field_simp; ring
      rw [hid, div_nonneg_iff] at hv1
      rcases hv1 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM.trace_nonneg]
  exact Real.sqrt_le_sqrt <| hsq.trans
    ((mul_le_mul (hdiag i).2 (hdiag j).2 (hdiag j).1 hM.trace_nonneg).trans_eq (sq _).symm)

private abbrev DualTuple (n : ℕ) :=
  ℝ × ℝ × ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- Compactness attainment for `probDualSet`: whenever `sup_{Q ∈ G_ρ} Q(ξ ∈ Xi) ≤ β < 1` with
`0 < ρ`, there exists a feasible dual tuple in `probDualSet` with objective `≤ β`. -/
lemma dualProb_attained_le_beta {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {Xi : Set (EuclideanSpace ℝ (Fin n))} (hXi : MeasurableSet Xi)
    (hsup : sSup ((fun Q ↦ Q.real Xi) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) ≤ β) :
    ∃ val ∈ probDualSet ρ μHat SHat Xi, val ≤ β := by
  let obj : DualTuple n → ℝ := fun p ↦
    p.2.2.1 + p.1 * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + p.2.1 + (Matrix.of p.2.2.2.2.2).trace
  let blkZ : DualTuple n → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun p ↦
    Matrix.fromBlocks (p.1 • 1 - Matrix.of p.2.2.2.2.1) (p.1 • CFC.sqrt SHat)
      (p.1 • CFC.sqrt SHat) (Matrix.of p.2.2.2.2.2)
  let blkz : DualTuple n → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := fun p ↦
    Matrix.homogQuadMatrix (p.1 • 1 - Matrix.of p.2.2.2.2.1)
      (fun i ↦ p.1 * μHat i + p.2.2.2.1 i) p.2.1
  let blkY : DualTuple n → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := fun p ↦
    Matrix.homogQuadMatrix (Matrix.of p.2.2.2.2.1) p.2.2.2.1 p.2.2.1
  let K : Set (DualTuple n) :=
    {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (Matrix.of p.2.2.2.2.2).PosSemidef ∧
      (blkZ p).PosSemidef ∧ (blkz p).PosSemidef ∧ (blkY p).PosSemidef ∧
      (∀ ξ ∈ Xi, 1 ≤ p.2.2.1 + 2 * (p.2.2.2.1 ⬝ᵥ ξ.ofLp) +
        (ξ.ofLp ⬝ᵥ (Matrix.of p.2.2.2.2.1) *ᵥ ξ.ofLp)) ∧ obj p ≤ 1}
  have hobj_cont : Continuous obj := by
    simp only [obj, Matrix.trace, Matrix.diag, Matrix.of_apply]; fun_prop
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : DualTuple n | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {p : DualTuple n | 0 ≤ p.2.1} :=
      isClosed_le continuous_const (continuous_fst.comp continuous_snd)
    have h3 : IsClosed {p : DualTuple n | (Matrix.of p.2.2.2.2.2).PosSemidef} :=
      isClosed_posSemidef_preimage _ fun i j ↦ by simp only [Matrix.of_apply]; fun_prop
    have h4 : IsClosed {p : DualTuple n | (blkZ p).PosSemidef} :=
      isClosed_posSemidef_preimage blkZ fun i j ↦ by
        rcases i with i | i <;> rcases j with j | j <;>
          simp only [blkZ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] <;> fun_prop
    have h5 : IsClosed {p : DualTuple n | (blkz p).PosSemidef} :=
      isClosed_posSemidef_preimage blkz fun i j ↦ by
        rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
          simp only [blkz, Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
            Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] <;> fun_prop
    have h6 : IsClosed {p : DualTuple n | (blkY p).PosSemidef} :=
      isClosed_posSemidef_preimage blkY fun i j ↦ by
        rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
          simp only [blkY, Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
            Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr,
            Matrix.of_apply] <;> fun_prop
    have h7 : IsClosed {p : DualTuple n | ∀ ξ ∈ Xi, 1 ≤ p.2.2.1 + 2 * (p.2.2.2.1 ⬝ᵥ ξ.ofLp) +
        (ξ.ofLp ⬝ᵥ (Matrix.of p.2.2.2.2.1) *ᵥ ξ.ofLp)} := by
      rw [show {p : DualTuple n | ∀ ξ ∈ Xi, 1 ≤ p.2.2.1 + 2 * (p.2.2.2.1 ⬝ᵥ ξ.ofLp) +
            (ξ.ofLp ⬝ᵥ (Matrix.of p.2.2.2.2.1) *ᵥ ξ.ofLp)} =
          ⋂ ξ ∈ Xi, {p : DualTuple n | 1 ≤ p.2.2.1 + 2 * (p.2.2.2.1 ⬝ᵥ ξ.ofLp) +
            (ξ.ofLp ⬝ᵥ (Matrix.of p.2.2.2.2.1) *ᵥ ξ.ofLp)} by ext p; simp]
      refine isClosed_biInter fun ξ _ ↦ isClosed_le continuous_const ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]; fun_prop
    exact h1.inter <| h2.inter <| h3.inter <| h4.inter <| h5.inter <| h6.inter <|
      h7.inter (isClosed_le hobj_cont continuous_const)
  let c : ℝ := ρ ^ 2 / (2 * max (n : ℝ) 1)
  have hc_pos : 0 < c := by positivity
  let S₁ : Matrix (Fin n) (Fin n) ℝ := SHat + c • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS₁_psd : S₁.PosSemidef := (posDef_add_smul_one hSHat hc_pos).posSemidef
  have hgd : gelbrichDistSq μHat μHat S₁ SHat ≤ ρ ^ 2 / 2 := by
    have hmax_pos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcn : c * (n : ℝ) ≤ ρ ^ 2 / 2 := by
      have hmax : (n : ℝ) ≤ max (n : ℝ) 1 := le_max_left _ _
      dsimp [c]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [sq_nonneg ρ]
    have h1 := gelbrichDist_add_smul_one_le μHat hSHat hc_pos.le
    rw [gelbrichDist_def] at h1
    exact ((Real.sq_sqrt (gelbrichDistSq_nonneg hS₁_psd hSHat)).symm.trans_le
      ((pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2).trans_eq
        (Real.sq_sqrt (mul_nonneg hc_pos.le (Nat.cast_nonneg n))))).trans hcn
  let Mconst : ℝ := 1 + (2 / ρ ^ 2) * |ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace|
  let B : ℝ := max (2 / ρ ^ 2) (max (1 / c) (max Mconst ((1 / c + Mconst) / 2)))
  have hK_bdd : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B, fun p hp ↦ ?_⟩
    obtain ⟨hγ, hz, hZ, hblkZ, hblkz, hblkY, _, hobj⟩ := hp
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 p.2.2.2.1
    let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of p.2.2.2.2.1
    let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.of p.2.2.2.2.2
    have hY_psd : Y.PosSemidef := homogQuad_fst_posSemidef hblkY
    have hblkY_iff := homogQuadMatrix_posSemidef_iff (y := y) (Y := Y) (y₀ := p.2.2.1)
    have hy₀_nn : 0 ≤ p.2.2.1 := by simpa using (hblkY_iff.mp hblkY).2 0
    have hblkz' :
        (Matrix.homogQuadMatrix (p.1 • 1 - Y) (fun i ↦ (p.1 • μHat + y) i) p.2.1).PosSemidef := by
      convert hblkz using 1
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [blkz, Matrix.homogQuadMatrix_inl_inl,
        Matrix.homogQuadMatrix_inl_inr, Matrix.homogQuadMatrix_inr_inl,
        Matrix.homogQuadMatrix_inr_inr, y, Y, PiLp.add_apply, PiLp.smul_apply]
    have hlmi := gelbrich_dual_lmi_bound ρ μHat μHat hSHat hS₁_psd hblkZ hblkz'
    have hyμ_nn := (hblkY_iff.mp hblkY).2 μHat
    have hYS₁ : (Y * S₁).trace = (Y * SHat).trace + c * Y.trace := by
      simp [S₁, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
    have hYS_nn : 0 ≤ (Y * SHat).trace := Matrix.PosSemidef.trace_mul_nonneg hY_psd hSHat
    rw [hYS₁] at hlmi
    have hsum_le : c * Y.trace + p.1 * (ρ ^ 2 / 2) ≤ 1 := by
      change p.2.2.1 + p.1 * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + p.2.1 + Z.trace ≤ 1 at hobj
      nlinarith
    have hγ_le : p.1 ≤ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hρ)]; nlinarith [mul_nonneg hc_pos.le hY_psd.trace_nonneg]
    have hY_tr : Y.trace ≤ 1 / c := by
      rw [le_div_iff₀ hc_pos]; nlinarith [mul_nonneg hγ (by positivity : 0 ≤ ρ ^ 2 / 2)]
    have hM_le : p.2.2.1 + p.2.1 + Z.trace ≤ Mconst := by
      have h1 : -(p.1 * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace)) ≤
          (2 / ρ ^ 2) * |ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace| :=
        (neg_le_abs _).trans (by
          rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _))
      change p.2.2.1 + p.1 * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + p.2.1 + Z.trace ≤ 1 at hobj
      linarith
    have hy_le (i : Fin n) : |p.2.2.2.1 i| ≤ (1 / c + Mconst) / 2 := by
      have hpos1 := (hblkY_iff.mp hblkY).2 (WithLp.toLp 2 (Pi.single i 1))
      have hneg1 := (hblkY_iff.mp hblkY).2 (WithLp.toLp 2 (Pi.single i (-1)))
      have hdiag : Y i i ≤ Y.trace := Finset.single_le_sum (fun r _ ↦ by
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
          hY_psd.dotProduct_mulVec_nonneg (Pi.single r 1)) (Finset.mem_univ i)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_neg, neg_mul, neg_neg, y] at hpos1 hneg1
      exact abs_le.mpr ⟨by linarith [hZ.trace_nonneg], by linarith [hZ.trace_nonneg]⟩
    have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
    have hMB : Mconst ≤ B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hCB : 1 / c ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hYB : (1 / c + Mconst) / 2 ≤ B :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨(abs_of_nonneg hγ).trans_le (hγ_le.trans (le_max_left _ _)),
      (abs_of_nonneg hz).trans_le (by linarith [hZ.trace_nonneg]),
      (abs_of_nonneg hy₀_nn).trans_le (by linarith [hZ.trace_nonneg]),
      (pi_norm_le_iff_of_nonneg hB_nn).mpr (fun i ↦ (hy_le i).trans hYB),
      (pi_norm_le_iff_of_nonneg hB_nn).mpr (fun i ↦ (pi_norm_le_iff_of_nonneg hB_nn).mpr fun j ↦
        (psd_entry_abs_le_trace hY_psd i j).trans (hY_tr.trans hCB)),
      (pi_norm_le_iff_of_nonneg hB_nn).mpr (fun i ↦ (pi_norm_le_iff_of_nonneg hB_nn).mpr fun j ↦
        (psd_entry_abs_le_trace hZ i j).trans (by linarith))⟩
  have hK_ne : K.Nonempty := by
    refine ⟨(0, 0, 1, 0, 0, 0), le_rfl, le_rfl, Matrix.PosSemidef.zero, ?_, ?_, ?_,
      fun _ _ ↦ by simp, by simp [obj]⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by ext (i | i) (j | j) <;> simp [blkZ],
        fun v ↦ by simp [blkZ, dotProduct, Matrix.mulVec]⟩
    · convert (homogQuadMatrix_posSemidef_iff (Y := (0 : Matrix (Fin n) (Fin n) ℝ))
        (y := (0 : EuclideanSpace ℝ (Fin n))) (y₀ := 0)).mpr ⟨by simp, fun _ ↦ by simp⟩ using 1
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [blkz, Matrix.homogQuadMatrix_inl_inl,
        Matrix.homogQuadMatrix_inl_inr, Matrix.homogQuadMatrix_inr_inl,
        Matrix.homogQuadMatrix_inr_inr]
    · convert (homogQuadMatrix_posSemidef_iff (Y := (0 : Matrix (Fin n) (Fin n) ℝ))
        (y := (0 : EuclideanSpace ℝ (Fin n))) (y₀ := 1)).mpr ⟨by simp, fun _ ↦ by simp⟩ using 1
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [blkY, Matrix.homogQuadMatrix_inl_inl,
        Matrix.homogQuadMatrix_inl_inr, Matrix.homogQuadMatrix_inr_inl,
        Matrix.homogQuadMatrix_inr_inr]
  obtain ⟨p, hpK, hp_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn hK_ne
      hobj_cont.continuousOn
  have hwcp : sSup ((fun Q ↦ Q.real Xi) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf (probDualSet ρ μHat SHat Xi) :=
    (worstCaseProb_gelbrich_eq_sInf_sdp hρ μHat hSHat hXi).trans (by rw [← probDualSet_def])
  have hobj_le : obj p ≤ β := by
    have hDual_ne : (probDualSet ρ μHat SHat Xi).Nonempty := by
      refine ⟨1, mem_probDualSet_iff.mpr ⟨0, 0, 1, 0, 0, 0, le_rfl, le_rfl,
        Matrix.PosSemidef.zero, ?_, ?_, ?_, fun _ _ ↦ by simp, by simp⟩⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨by ext (i | i) (j | j) <;> simp, fun v ↦ by simp [dotProduct, Matrix.mulVec]⟩
      · rw [homogQuadMatrix_posSemidef_iff]; exact ⟨by simp, fun _ ↦ by simp⟩
      · rw [homogQuadMatrix_posSemidef_iff]; exact ⟨by simp, fun _ ↦ by simp⟩
    have hbdd_dual : BddBelow (probDualSet ρ μHat SHat Xi) := ⟨0, by
      intro _ hv
      rcases mem_probDualSet_iff.mp hv with ⟨γ, z, y₀, y, Y, Z, hγ, hz, hZ, hblkZ, hblkz, hblkY, _,
        rfl⟩
      have hyμ := (homogQuadMatrix_posSemidef_iff.mp hblkY).2 μHat
      have hYS := Matrix.PosSemidef.trace_mul_nonneg (homogQuad_fst_posSemidef hblkY) hSHat
      have hlmi := gelbrich_dual_lmi_bound ρ μHat μHat hSHat hSHat hblkZ hblkz
      rw [gelbrichDistSq_self_eq_zero μHat hSHat, sub_zero] at hlmi
      nlinarith [mul_nonneg hγ (sq_nonneg ρ)]⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set ε' := min ε ((1 - β) / 2)
    have hε'_pos : 0 < ε' := lt_min hε (div_pos (sub_pos.mpr hβ.2) zero_lt_two)
    have hinf_lt : sInf (probDualSet ρ μHat SHat Xi) < β + ε' := hwcp ▸ hsup.trans_lt (by linarith)
    obtain ⟨val, hval_mem, hlt⟩ := (csInf_lt_iff hbdd_dual hDual_ne).mp hinf_lt
    rcases mem_probDualSet_iff.mp hval_mem with
      ⟨γ, z, y₀, y, Y, Z, hγ, hz, hZ, hblkZ, hblkz, hblkY, hXi_val, rfl⟩
    let q : DualTuple n := (γ, z, y₀, y.ofLp, fun i j ↦ Y i j, fun i j ↦ Z i j)
    have hqK : q ∈ K := ⟨hγ, hz, hZ, hblkZ, by
        convert hblkz using 1
        ext (i | ⟨⟩) (j | ⟨⟩) <;>
          simp [blkz, q, Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
            Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr,
            PiLp.add_apply, PiLp.smul_apply],
      hblkY, fun ξ hξ ↦ by
        simpa [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, mul_comm] using hXi_val ξ hξ,
      by change y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace ≤ 1
         linarith [min_le_right ε ((1 - β) / 2), hβ.2]⟩
    have hmin := hp_min hqK
    change obj p ≤ y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace at hmin
    linarith [min_le_left ε ((1 - β) / 2)]
  obtain ⟨hγ, hz, hZ, hblkZ, hblkz, hblkY, hXi_p, _⟩ := hpK
  refine ⟨obj p, mem_probDualSet_iff.mpr ⟨p.1, p.2.1, p.2.2.1, WithLp.toLp 2 p.2.2.2.1,
    Matrix.of p.2.2.2.2.1, Matrix.of p.2.2.2.2.2, hγ, hz, hZ, hblkZ, ?_, hblkY, fun ξ hξ ↦ ?_,
    rfl⟩, hobj_le⟩
  · convert hblkz using 1
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [blkz, Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
        Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr,
        PiLp.add_apply, PiLp.smul_apply]
  · simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hXi_p ξ hξ

/-- Quantile-to-tail equivalence: `rvValueAtRisk Q (1 - β) ℓ ≤ τ ↔ Q{τ < ℓ(ξ)} ≤ β`. -/
lemma var_le_iff_real_gt {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable ℓ) (τ : ℝ) :
    rvValueAtRisk Q (1 - β) ℓ ≤ τ ↔ Q.real {ξ | τ < ℓ ξ} ≤ β := by
  have _ := hQ.1
  have : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr inferInstance
  have hcompl : {ξ | τ < ℓ ξ} = (ℓ ⁻¹' Set.Iic τ)ᶜ := by ext ξ; simp [not_le]
  have hreal : Q.real {ξ | τ < ℓ ξ} = 1 - Q.real (ℓ ⁻¹' Set.Iic τ) := by
    rw [hcompl, measureReal_compl (hℓ measurableSet_Iic), probReal_univ]
  rw [rvValueAtRisk_apply, valueAtRisk_apply,
    Measure.quantile_le_iff _ (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1),
    cdf_eq_real, map_measureReal_apply hℓ measurableSet_Iic, hreal]
  constructor <;> intro h <;> linarith

/-- Equivalence between worst-case Gelbrich VaR and the infimum over thresholds `τ` satisfying
`sup_{Q ∈ G_ρ} Q{τ ≤ ℓ(ξ)} ≤ β` (`arxiv.tex:2118–2127`). -/
lemma gelbrichVaR_eq_sInf_Tge {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable ℓ)
    {M₀ : ℝ} (hM₀ : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      rvValueAtRisk Q (1 - β) ℓ ≤ M₀) :
    sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) ℓ) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {τ : ℝ | ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat, Q.real {ξ | τ ≤ ℓ ξ} ≤ β} := by
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let Tgt : Set ℝ := {τ | ∀ Q ∈ G, Q.real {ξ | τ < ℓ ξ} ≤ β}
  let Tge : Set ℝ := {τ | ∀ Q ∈ G, Q.real {ξ | τ ≤ ℓ ξ} ≤ β}
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hM₀_Tgt : M₀ ∈ Tgt := fun Q hQ ↦ (var_le_iff_real_gt hβ hQ.1 hℓ M₀).mp (hM₀ Q hQ)
  have hTgt_bdd : BddBelow Tgt := ⟨rvValueAtRisk hG_ne.some (1 - β) ℓ, fun τ hτ ↦
    (var_le_iff_real_gt hβ hG_ne.some_mem.1 hℓ τ).mpr (hτ _ hG_ne.some_mem)⟩
  have hsup_eq_Tgt : sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) ℓ) '' G) = sInf Tgt :=
    le_antisymm (le_csInf ⟨M₀, hM₀_Tgt⟩ fun τ hτ ↦ csSup_le (hG_ne.image _)
        (by rintro _ ⟨Q, hQ, rfl⟩; exact (var_le_iff_real_gt hβ hQ.1 hℓ τ).mpr (hτ Q hQ)))
      (csInf_le hTgt_bdd fun Q hQ ↦ (var_le_iff_real_gt hβ hQ.1 hℓ _).mp
        (le_csSup ⟨M₀, by rintro _ ⟨Q', hQ', rfl⟩; exact hM₀ Q' hQ'⟩ ⟨Q, hQ, rfl⟩))
  have hTge_sub : Tge ⊆ Tgt := fun τ hτ Q hQ ↦ by
    have _ := hQ.1.1
    exact (measureReal_mono (show {ξ | τ < ℓ ξ} ⊆ {ξ | τ ≤ ℓ ξ} from
      fun ξ (h : τ < ℓ ξ) ↦ le_of_lt h)).trans (hτ Q hQ)
  have hM₁_Tge : M₀ + 1 ∈ Tge := fun Q hQ ↦ by
    have _ := hQ.1.1
    exact (measureReal_mono (show {ξ | M₀ + 1 ≤ ℓ ξ} ⊆ {ξ | M₀ < ℓ ξ} from
      fun ξ (h : M₀ + 1 ≤ ℓ ξ) ↦ by dsimp at h ⊢; linarith)).trans (hM₀_Tgt Q hQ)
  rw [hsup_eq_Tgt]
  refine le_antisymm (csInf_le_csInf hTgt_bdd ⟨M₀ + 1, hM₁_Tge⟩ hTge_sub)
    (le_csInf ⟨M₀, hM₀_Tgt⟩ fun τ hτ ↦ le_of_forall_pos_le_add fun ε hε ↦
      csInf_le (hTgt_bdd.mono hTge_sub) fun Q hQ ↦ by
        have _ := hQ.1.1
        exact (measureReal_mono (show {ξ | τ + ε ≤ ℓ ξ} ⊆ {ξ | τ < ℓ ξ} from
          fun ξ (h : τ + ε ≤ ℓ ξ) ↦ by dsimp at h ⊢; linarith)).trans (hτ Q hQ))

end WorstCaseProb

end Papers.arxiv_2112_09959

end
