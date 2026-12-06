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

public import Papers.arxiv_2112_09959.AmbiguitySets

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convexity and Compactness of Moment Uncertainty Balls and Gelbrich Ambiguity Sets

Formalization of Section 3.3 and Appendix B (computational properties) of Nguyen, Shafiee,
Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved
under standard Lean axioms:

- **Proposition 2 (`prop:compact:U`)**: convexity (`convex_meanCovBall`) and compactness
  (`isCompact_meanCovBall`) of the mean-covariance ball `U_ρ(μHat, SHat)`.
- **Proposition 3 (`prop:compact:V`)**: compactness (`isCompact_secondMomentBall`) and convexity
  (`convex_secondMomentBall`) of the second-moment uncertainty ball `V_ρ(μHat, SHat)`.
- **Corollary 3 (repaired)**: convexity (`convex_gelbrichAmbiguitySet_of_convex`) of the Gelbrich
  ambiguity set `G_ρ(μHat, SHat)` when the structural ambiguity set `S` is convex (e.g.,
  `S = M2 n`).
- **Two-layer Gelbrich decompositions (`eq:two-layer-a`, `eq:two-layer-b`)**:
  `gelbrichAmbiguitySet_eq_iUnion_secondMomentBall`,
  `sSup_gelbrichAmbiguitySet_eq_twoLayer_meanCovBall`, and
  `sSup_gelbrichAmbiguitySet_eq_twoLayer_secondMomentBall`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section MomentBallGeometry

variable {n : ℕ}

private lemma memLp_coord' {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : MemLp id 2 Q)
    (i : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 Q := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hQ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma trace_add_sub_two_nsmul (A B C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (A + B - (2 : ℕ) • C) = A.trace + B.trace - 2 * C.trace := by
  have h2 : ((2 : ℕ) • C).trace = 2 * C.trace := by
    simp [Matrix.trace, Matrix.diag, two_mul, Finset.sum_add_distrib]
  rw [Matrix.trace_sub, Matrix.trace_add, h2]

private lemma norm_sq_convex_comb_le {u v : EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hdiff : 0 ≤ a * b * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h1 : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  rw [h2] at hdiff
  have ha1 : a ^ 2 = a - a * b := by
    calc a ^ 2 = a * (a + b) - a * b := by ring
      _ = a * 1 - a * b := by rw [hab]
      _ = a - a * b := by ring
  have hb1 : b ^ 2 = b - a * b := by
    calc b ^ 2 = b * (a + b) - a * b := by ring
      _ = b * 1 - a * b := by rw [hab]
      _ = b - a * b := by ring
  rw [h1, ha1, hb1]
  linarith

private def liftedMeanCovBall (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {t | t.2.1.PosSemidef ∧ (Matrix.fromBlocks t.2.1 t.2.2 t.2.2ᵀ SHat).PosSemidef ∧
    ‖t.1 - μHat‖ ^ 2 + Matrix.trace (t.2.1 + SHat - 2 • t.2.2) ≤ ρ ^ 2}

private lemma image_liftedMeanCovBall {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    (fun t ↦ (t.1, t.2.1)) '' liftedMeanCovBall ρ μHat SHat = meanCovBall ρ μHat SHat := by
  ext ⟨μ, S⟩
  simp only [mem_image, liftedMeanCovBall, mem_ofPred_eq, Prod.ext_iff,
    mem_meanCovBall_iff_sq hρ]
  constructor
  · rintro ⟨⟨μ', S', C⟩, ⟨hS', hblk, hle⟩, rfl, rfl⟩
    refine ⟨hS', ?_⟩
    rw [gelbrichDistSq_eq_sInf_sdp μ' μHat hS' hSHat]
    refine le_trans (csInf_le ?_ ⟨C, hblk, rfl⟩) hle
    refine ⟨gelbrichDistSq μ' μHat S' SHat, ?_⟩
    rintro v ⟨C', hC', rfl⟩
    rw [gelbrichDistSq_def, trace_add_sub_two_nsmul]
    linarith [(le_abs_self C'.trace).trans
      (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hC')]
  · rintro ⟨hS, hle⟩
    obtain ⟨C, hblk, hC⟩ := exists_posSemidef_fromBlocks_gelbrichDistSq hS hSHat
    refine ⟨(μ, S, C), ⟨hS, hblk, ?_⟩, rfl, rfl⟩
    dsimp only
    rw [gelbrichDistSq_def, ← hC] at hle
    rw [trace_add_sub_two_nsmul]
    linarith

private lemma convex_liftedMeanCovBall (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (liftedMeanCovBall ρ μHat SHat) := by
  rintro ⟨μ₁, S₁, C₁⟩ ⟨hS₁, hblk₁, hle₁⟩ ⟨μ₂, S₂, C₂⟩ ⟨hS₂, hblk₂, hle₂⟩ a b ha hb hab
  simp only [liftedMeanCovBall, mem_ofPred_eq] at hle₁ hle₂ ⊢
  refine ⟨hS₁.smul ha |>.add (hS₂.smul hb), ?_, ?_⟩
  · have hsum : Matrix.fromBlocks (a • S₁ + b • S₂) (a • C₁ + b • C₂) (a • C₁ + b • C₂)ᵀ SHat =
        a • Matrix.fromBlocks S₁ C₁ C₁ᵀ SHat + b • Matrix.fromBlocks S₂ C₂ C₂ᵀ SHat := by
      ext (i | i) (j | j)
      · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      · simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc SHat i j = (a + b) * SHat i j := by rw [hab, one_mul]
          _ = a * SHat i j + b * SHat i j := by ring
    change (Matrix.fromBlocks (a • S₁ + b • S₂) (a • C₁ + b • C₂)
      (a • C₁ + b • C₂)ᵀ SHat).PosSemidef
    rw [hsum]
    exact (hblk₁.smul ha).add (hblk₂.smul hb)
  · have hnorm : ‖(a • μ₁ + b • μ₂) - μHat‖ ^ 2 ≤ a * ‖μ₁ - μHat‖ ^ 2 + b * ‖μ₂ - μHat‖ ^ 2 := by
      have hdiff : (a • μ₁ + b • μ₂) - μHat = a • (μ₁ - μHat) + b • (μ₂ - μHat) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc a * μ₁ i + b * μ₂ i - μHat i
            = a * μ₁ i + b * μ₂ i - (a + b) * μHat i := by rw [hab, one_mul]
          _ = a * (μ₁ i - μHat i) + b * (μ₂ i - μHat i) := by ring
      rw [hdiff]
      exact norm_sq_convex_comb_le ha hb hab
    have htr : Matrix.trace ((a • S₁ + b • S₂) + SHat - (2 : ℕ) • (a • C₁ + b • C₂)) =
        a * Matrix.trace (S₁ + SHat - (2 : ℕ) • C₁) +
          b * Matrix.trace (S₂ + SHat - (2 : ℕ) • C₂) := by
      rw [trace_add_sub_two_nsmul, trace_add_sub_two_nsmul, trace_add_sub_two_nsmul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      calc (a * S₁.trace + b * S₂.trace) + SHat.trace - 2 * (a * C₁.trace + b * C₂.trace)
          = (a * S₁.trace + b * S₂.trace) + (a + b) * SHat.trace -
              2 * (a * C₁.trace + b * C₂.trace) := by rw [hab, one_mul]
        _ = a * (S₁.trace + SHat.trace - 2 * C₁.trace) +
              b * (S₂.trace + SHat.trace - 2 * C₂.trace) := by ring
    change ‖(a • μ₁ + b • μ₂) - μHat‖ ^ 2 +
      Matrix.trace ((a • S₁ + b • S₂) + SHat - (2 : ℕ) • (a • C₁ + b • C₂)) ≤ ρ ^ 2
    nlinarith

private lemma isClosed_posSemidef_set {ι : Type*} [Finite ι] :
    IsClosed {M : Matrix ι ι ℝ | M.PosSemidef} := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have heq : {M : Matrix ι ι ℝ | M.PosSemidef} =
      (⋂ i : ι, ⋂ j : ι, {M : Matrix ι ι ℝ | M j i = M i j}) ∩
        (⋂ x : ι → ℝ, {M : Matrix ι ι ℝ |
          0 ≤ ∑ i, ∑ j, star (x i) * M i j * x j}) := by
    ext M
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      refine ⟨fun i j ↦ by simpa using congrFun (congrFun h.isHermitian.eq i) j, fun x ↦ ?_⟩
      simpa [Finsupp.sum_fintype, mul_assoc] using h.2 (Finsupp.equivFunOnFinite.symm x)
    · rintro ⟨hsym, hquad⟩
      refine ⟨by ext i j; exact hsym i j, fun x ↦ ?_⟩
      simpa [Finsupp.sum_fintype, mul_assoc] using hquad x
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun x ↦ ?_
    refine isClosed_le continuous_const ?_
    fun_prop

private lemma isCompact_liftedMeanCovBall {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact (liftedMeanCovBall ρ μHat SHat) := by
  let T := EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  have hclosed : IsClosed (liftedMeanCovBall ρ μHat SHat) := by
    have h21 : Continuous (fun t : T ↦ t.2.1) := continuous_fst.comp continuous_snd
    have h22 : Continuous (fun t : T ↦ t.2.2) := continuous_snd.comp continuous_snd
    change IsClosed ((fun t : T ↦ t.2.1) ⁻¹' {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} ∩
      ((fun t : T ↦ Matrix.fromBlocks t.2.1 t.2.2 t.2.2ᵀ SHat) ⁻¹'
        {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ | M.PosSemidef} ∩
        {t : T | ‖t.1 - μHat‖ ^ 2 + Matrix.trace (t.2.1 + SHat - 2 • t.2.2) ≤ ρ ^ 2}))
    refine IsClosed.inter (isClosed_posSemidef_set.preimage h21) (IsClosed.inter ?_ ?_)
    · have hcont : Continuous (fun t : T ↦ Matrix.fromBlocks t.2.1 t.2.2 t.2.2ᵀ SHat) := by
        change Continuous (fun t : T ↦ fun i j : Fin n ⊕ Fin n ↦
          Matrix.fromBlocks t.2.1 t.2.2 t.2.2ᵀ SHat i j)
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        rcases i with i | i <;> rcases j with j | j
        · exact (continuous_apply j).comp ((continuous_apply i).comp h21)
        · exact (continuous_apply j).comp ((continuous_apply i).comp h22)
        · exact (continuous_apply i).comp ((continuous_apply j).comp h22)
        · exact continuous_const
      exact isClosed_posSemidef_set.preimage hcont
    · refine isClosed_le ?_ continuous_const
      have hcont : Continuous
          (fun t : T ↦ ‖t.1 - μHat‖ ^ 2 + Matrix.trace (t.2.1 + SHat - 2 • t.2.2)) := by
        fun_prop
      exact hcont
  let vecEquiv : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    { toFun := fun x ↦ x
      invFun := WithLp.toLp 2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := PiLp.continuous_toLp 2 _ }
  let matEquiv : Matrix (Fin n) (Fin n) ℝ ≃ₜ (Fin n → Fin n → ℝ) :=
    { toFun := fun M i j ↦ M i j
      invFun := Matrix.of
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_apply i) }
  let e : T ≃ₜ ((Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    Homeomorph.prodCongr vecEquiv (Homeomorph.prodCongr matEquiv matEquiv)
  rw [← e.isCompact_image]
  refine Metric.isCompact_of_isClosed_isBounded (e.isClosed_image.mpr hclosed) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (‖μHat‖ + ρ) (2 * (ρ ^ 2 + SHat.trace) + 1), ?_⟩
  rintro _ ⟨⟨μ, S, C⟩, ⟨hS, hblk, hle⟩, rfl⟩
  dsimp only [liftedMeanCovBall] at hS hblk hle
  have htr_nonneg : 0 ≤ S.trace := hS.trace_nonneg
  have hC_bound : 2 * C.trace ≤ (1 / 2 : ℝ) * S.trace + 2 * SHat.trace := by
    have hquad : ∀ i : Fin n, 0 ≤ (1 / 4 : ℝ) * S i i - C i i + SHat i i := by
      intro i
      let v : Fin n ⊕ Fin n → ℝ := fun k ↦ match k with
        | Sum.inl r => if r = i then (1 / 2 : ℝ) else 0
        | Sum.inr r => if r = i then (-1 : ℝ) else 0
      have hv := hblk.dotProduct_mulVec_nonneg v
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, v, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
      have hCsym : C i i = Cᵀ i i := rfl
      linarith
    simp only [Matrix.trace, Matrix.diag]
    have hsum1 : ∑ i, ((1 / 4 : ℝ) * S i i + SHat i i) =
        (1 / 4 : ℝ) * (∑ i, S i i) + ∑ i, SHat i i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc 2 * (∑ i, C i i) ≤ 2 * (∑ i, ((1 / 4 : ℝ) * S i i + SHat i i)) := by
          gcongr with i _
          linarith [hquad i]
      _ = 2 * ((1 / 4 : ℝ) * (∑ i, S i i) + ∑ i, SHat i i) := by rw [hsum1]
      _ = (1 / 2 : ℝ) * S.trace + 2 * SHat.trace := by
          simp only [Matrix.trace, Matrix.diag]
          ring
  have htr_eq : Matrix.trace (S + SHat - (2 : ℕ) • C) = S.trace + SHat.trace - 2 * C.trace :=
    trace_add_sub_two_nsmul S SHat C
  have htr_comb : 0 ≤ S.trace + SHat.trace - 2 * C.trace := by
    have hquad : ∀ i : Fin n, 0 ≤ S i i - 2 * C i i + SHat i i := by
      intro i
      let v : Fin n ⊕ Fin n → ℝ := fun k ↦ match k with
        | Sum.inl r => if r = i then (1 : ℝ) else 0
        | Sum.inr r => if r = i then (-1 : ℝ) else 0
      have hv := hblk.dotProduct_mulVec_nonneg v
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, v, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
      have hCsym : C i i = Cᵀ i i := rfl
      linarith
    simp only [Matrix.trace, Matrix.diag]
    calc (0 : ℝ) ≤ ∑ i, (S i i - 2 * C i i + SHat i i) :=
          Finset.sum_nonneg fun i _ ↦ hquad i
      _ = (∑ i, S i i) + (∑ i, SHat i i) - 2 * (∑ i, C i i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
  have hle' : ‖μ - μHat‖ ^ 2 + (S.trace + SHat.trace - 2 * C.trace) ≤ ρ ^ 2 := by
    rw [← htr_eq]
    exact hle
  have hS_tr_le : S.trace ≤ 2 * ρ ^ 2 + 2 * SHat.trace := by
    linarith [sq_nonneg ‖μ - μHat‖]
  have hμ_le : ‖μ‖ ≤ ‖μHat‖ + ρ := by
    have h1 : ‖μ - μHat‖ ≤ ρ := by nlinarith [sq_nonneg ‖μ - μHat‖]
    calc ‖μ‖ = ‖(μ - μHat) + μHat‖ := by abel_nf
      _ ≤ ‖μ - μHat‖ + ‖μHat‖ := norm_add_le _ _
      _ ≤ ρ + ‖μHat‖ := by linarith
      _ = ‖μHat‖ + ρ := by ring
  have hμ_pi : ‖vecEquiv μ‖ ≤ ‖μHat‖ + ρ := by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hρ)]
    intro i
    change ‖μ i‖ ≤ _
    exact (PiLp.norm_apply_le μ i).trans hμ_le
  have hSHat_psd : SHat.PosSemidef := by
    convert hblk.submatrix Sum.inr using 1
    ext a b
    simp
  have hSHat_tr_nonneg : 0 ≤ SHat.trace := hSHat_psd.trace_nonneg
  have hSii_le : ∀ k : Fin n, 0 ≤ S k k ∧ S k k ≤ S.trace := by
    intro k
    have hk0 : 0 ≤ S k k := by
      have := hS.dotProduct_mulVec_nonneg (fun r ↦ if r = k then 1 else 0)
      simpa [dotProduct, Matrix.mulVec] using this
    refine ⟨hk0, ?_⟩
    have hkdiag : S k k = Matrix.diag S k := rfl
    rw [hkdiag, Matrix.trace]
    refine Finset.single_le_sum (fun r _ ↦ ?_) (Finset.mem_univ k)
    have := hS.dotProduct_mulVec_nonneg (fun s ↦ if s = r then 1 else 0)
    simpa [dotProduct, Matrix.mulVec, Matrix.diag] using this
  have hS_norm : ‖matEquiv S‖ ≤ 2 * (ρ ^ 2 + SHat.trace) + 1 := by
    rw [pi_norm_le_iff_of_nonneg (by nlinarith [sq_nonneg ρ])]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by nlinarith [sq_nonneg ρ])]
    intro j
    change ‖S i j‖ ≤ _
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    have hdet : S i j ^ 2 ≤ S i i * S j j := by
      have hv : ∀ t : ℝ, 0 ≤ S i i * t ^ 2 + 2 * S i j * t + S j j := by
        intro t
        by_cases hij : i = j
        · subst hij
          have h0 := hS.dotProduct_mulVec_nonneg (fun k ↦ if k = i then t + 1 else 0)
          simp [dotProduct, Matrix.mulVec] at h0
          nlinarith
        · have h0 := hS.dotProduct_mulVec_nonneg (Pi.single i t + Pi.single j (1 : ℝ))
          have hsym : S j i = S i j :=
            (congrFun (congrFun hS.isHermitian.eq j) i).symm
          simp only [dotProduct, star_trivial, Matrix.mulVec, Pi.add_apply, Pi.single_apply,
            mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, mul_one] at h0
          rw [hsym] at h0
          nlinarith
      by_cases h0 : S i i = 0
      · by_contra hgt
        push Not at hgt
        have hs0 : S i j ≠ 0 := fun h ↦ by rw [h, h0] at hgt; linarith
        have hneg := hv (-(S j j + 1) / (2 * S i j))
        rw [h0, zero_mul, zero_add] at hneg
        have hcancel : 2 * S i j * (-(S j j + 1) / (2 * S i j)) = -(S j j + 1) := by field_simp
        linarith
      · have hpos : 0 < S i i := lt_of_le_of_ne (hSii_le i).1 (Ne.symm h0)
        have hmin := hv (-S i j / S i i)
        have heq : S i i * (-S i j / S i i) ^ 2 + 2 * S i j * (-S i j / S i i) + S j j =
            (S i i * S j j - S i j ^ 2) / S i i := by field_simp; ring
        rw [heq] at hmin
        exact sub_nonneg.mp ((div_nonneg_iff.mp hmin).elim
          (fun h ↦ h.1) (fun h ↦ absurd hpos h.2.not_gt))
    have hSii : S i i ≤ 2 * (ρ ^ 2 + SHat.trace) + 1 := by linarith [(hSii_le i).2]
    have hSjj : S j j ≤ 2 * (ρ ^ 2 + SHat.trace) + 1 := by linarith [(hSii_le j).2]
    have hSii0 := (hSii_le i).1
    have hsq_le : S i j ^ 2 ≤ (2 * (ρ ^ 2 + SHat.trace) + 1) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by nlinarith [sq_nonneg ρ]))
  have hC_norm : ‖matEquiv C‖ ≤ 2 * (ρ ^ 2 + SHat.trace) + 1 := by
    rw [pi_norm_le_iff_of_nonneg (by nlinarith [sq_nonneg ρ])]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by nlinarith [sq_nonneg ρ])]
    intro j
    change ‖C i j‖ ≤ _
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    have hquad_pos : ∀ t : ℝ, 0 ≤ S i i * t ^ 2 + 2 * C i j * t + SHat j j := by
      intro t
      let v : Fin n ⊕ Fin n → ℝ := fun k ↦ match k with
        | Sum.inl r => if r = i then t else 0
        | Sum.inr r => if r = j then 1 else 0
      have hv := hblk.dotProduct_mulVec_nonneg v
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, v, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
      have hCsym : Cᵀ j i = C i j := rfl
      rw [hCsym] at hv
      linarith
    have hSii0 := (hSii_le i).1
    have hSHat0 : 0 ≤ SHat j j := by
      have := hSHat_psd.dotProduct_mulVec_nonneg (fun r ↦ if r = j then 1 else 0)
      simpa [dotProduct, Matrix.mulVec] using this
    have hdet : C i j ^ 2 ≤ S i i * SHat j j := by
      by_cases h0 : S i i = 0
      · by_contra hgt
        push Not at hgt
        have hc0 : C i j ≠ 0 := by
          intro h
          rw [h, h0] at hgt
          linarith
        have hneg := hquad_pos (-(SHat j j + 1) / (2 * C i j))
        rw [h0, zero_mul, zero_add] at hneg
        have hcancel : 2 * C i j * (-(SHat j j + 1) / (2 * C i j)) = -(SHat j j + 1) := by
          field_simp
        linarith
      · have hpos : 0 < S i i := lt_of_le_of_ne hSii0 (Ne.symm h0)
        have hmin := hquad_pos (-C i j / S i i)
        have heq : S i i * (-C i j / S i i) ^ 2 + 2 * C i j * (-C i j / S i i) + SHat j j =
            (S i i * SHat j j - C i j ^ 2) / S i i := by
          field_simp
          ring
        rw [heq] at hmin
        exact sub_nonneg.mp ((div_nonneg_iff.mp hmin).elim
          (fun h ↦ h.1) (fun h ↦ absurd hpos h.2.not_gt))
    have hSii : S i i ≤ 2 * (ρ ^ 2 + SHat.trace) + 1 := by linarith [(hSii_le i).2]
    have hSHat_tr : SHat j j ≤ SHat.trace := by
      have hjdiag : SHat j j = Matrix.diag SHat j := rfl
      rw [hjdiag, Matrix.trace]
      refine Finset.single_le_sum (fun k _ ↦ ?_) (Finset.mem_univ j)
      have := hSHat_psd.dotProduct_mulVec_nonneg (fun r ↦ if r = k then 1 else 0)
      simpa [dotProduct, Matrix.mulVec, Matrix.diag] using this
    have hsq_le : C i j ^ 2 ≤ (2 * (ρ ^ 2 + SHat.trace) + 1) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by nlinarith [sq_nonneg ρ]))
  change ‖(vecEquiv μ, matEquiv S, matEquiv C)‖ ≤ _
  rw [Prod.norm_def, Prod.norm_def]
  simp only [sup_le_iff]
  exact ⟨hμ_pi.trans (le_max_left _ _),
    hS_norm.trans (le_max_right _ _),
    hC_norm.trans (le_max_right _ _)⟩

/-- **Proposition 2 (`prop:compact:U`), Part 1 — Convexity of `U_ρ(μHat, SHat)`**:
for any `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, and `ρ ≥ 0`, `meanCovBall ρ μHat SHat` is convex. -/
theorem convex_meanCovBall {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    Convex ℝ (meanCovBall ρ μHat SHat) := by
  rw [← image_liftedMeanCovBall hρ μHat hSHat]
  exact (convex_liftedMeanCovBall ρ μHat SHat).linear_image
    ({ toFun := fun t ↦ (t.1, t.2.1),
       map_add' := fun x y ↦ rfl,
       map_smul' := fun c x ↦ rfl } :
      (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ))

/-- **Proposition 2 (`prop:compact:U`), Part 2 — Compactness of `U_ρ(μHat, SHat)`**:
for any `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, and `ρ ≥ 0`, `meanCovBall ρ μHat SHat` is compact. -/
theorem isCompact_meanCovBall {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    IsCompact (meanCovBall ρ μHat SHat) := by
  rw [← image_liftedMeanCovBall hρ μHat hSHat]
  exact (isCompact_liftedMeanCovBall hρ μHat SHat).image
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- **Proposition 3 (`prop:compact:V`), Part 1 — Compactness of `V_ρ(μHat, SHat)`**:
for any `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, and `ρ ≥ 0`, `secondMomentBall ρ μHat SHat` is compact. -/
theorem isCompact_secondMomentBall {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    IsCompact (secondMomentBall ρ μHat SHat) := by
  have heq : secondMomentBall ρ μHat SHat =
      (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        (p.1, p.2 + Matrix.of (fun i j ↦ p.1 i * p.1 j))) '' meanCovBall ρ μHat SHat := by
    ext ⟨μ, M⟩
    simp only [mem_secondMomentBall_iff, mem_meanCovBall_iff, mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨_, hS, hG⟩
      refine ⟨(μ, M - Matrix.of (fun i j ↦ μ i * μ j)), ⟨hS, hG⟩, rfl, ?_⟩
      ext i j
      simp
    · rintro ⟨⟨μ', S⟩, ⟨hS, hG⟩, rfl, rfl⟩
      have houter : (Matrix.of (fun i j ↦ μ' i * μ' j)).PosSemidef := by
        let w : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) μ'
        have hww : w * wᴴ = Matrix.of (fun i j ↦ μ' i * μ' j) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          ext i j
          simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, w]
        rw [← hww]
        exact Matrix.posSemidef_self_mul_conjTranspose w
      have hsub : (S + Matrix.of (fun i j ↦ μ' i * μ' j)) -
          Matrix.of (fun i j ↦ μ' i * μ' j) = S := add_sub_cancel_right S _
      exact ⟨hS.add houter, by rwa [hsub], by rwa [hsub]⟩
  rw [heq]
  refine (isCompact_meanCovBall hρ μHat hSHat).image ?_
  fun_prop

/-- **Proposition 3 (`prop:compact:V`), Part 2 — Convexity of `V_ρ(μHat, SHat)`**:
for any `μHat ∈ ℝ^n`, `SHat ∈ S_+^n`, and `ρ ≥ 0`, `secondMomentBall ρ μHat SHat` is convex. -/
theorem convex_secondMomentBall {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    Convex ℝ (secondMomentBall ρ μHat SHat) := by
  let LiftedV :
      Set (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
    {t | t.2.1.PosSemidef ∧
      (Matrix.fromBlocks (t.2.1 - t.2.2.1) t.2.2.2 t.2.2.2ᵀ SHat).PosSemidef ∧
      (Matrix.fromBlocks t.2.2.1 (Matrix.replicateCol (Fin 1) t.1)
        (Matrix.replicateRow (Fin 1) t.1) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      ‖μHat‖ ^ 2 + SHat.trace + t.2.1.trace -
        2 * (∑ i, t.1 i * μHat i) - 2 * t.2.2.2.trace ≤ ρ ^ 2}
  have hconvL : Convex ℝ LiftedV := by
    rintro ⟨μ₁, M₁, U₁, C₁⟩ ⟨hM₁, hblk₁, hU₁, hle₁⟩
      ⟨μ₂, M₂, U₂, C₂⟩ ⟨hM₂, hblk₂, hU₂, hle₂⟩ a b ha hb hab
    simp only [LiftedV, mem_ofPred_eq] at hle₁ hle₂ ⊢
    refine ⟨(hM₁.smul ha).add (hM₂.smul hb), ?_, ?_, ?_⟩
    · have h1 : Matrix.fromBlocks ((a • M₁ + b • M₂) - (a • U₁ + b • U₂))
          (a • C₁ + b • C₂) (a • C₁ + b • C₂)ᵀ SHat =
          a • Matrix.fromBlocks (M₁ - U₁) C₁ C₁ᵀ SHat +
            b • Matrix.fromBlocks (M₂ - U₂) C₂ C₂ᵀ SHat := by
        ext (i | i) (j | j) <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_add,
            Matrix.transpose_smul, Matrix.transpose_apply]
        · ring
        · calc SHat i j = (a + b) * SHat i j := by rw [hab, one_mul]
            _ = a * SHat i j + b * SHat i j := by ring
      change (Matrix.fromBlocks ((a • M₁ + b • M₂) - (a • U₁ + b • U₂))
        (a • C₁ + b • C₂) (a • C₁ + b • C₂)ᵀ SHat).PosSemidef
      rw [h1]
      exact (hblk₁.smul ha).add (hblk₂.smul hb)
    · have h2 : Matrix.fromBlocks (a • U₁ + b • U₂)
          (Matrix.replicateCol (Fin 1) (a • μ₁ + b • μ₂))
          (Matrix.replicateRow (Fin 1) (a • μ₁ + b • μ₂)) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          a • Matrix.fromBlocks U₁ (Matrix.replicateCol (Fin 1) μ₁)
              (Matrix.replicateRow (Fin 1) μ₁) (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            b • Matrix.fromBlocks U₂ (Matrix.replicateCol (Fin 1) μ₂)
              (Matrix.replicateRow (Fin 1) μ₂) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext (i | i) (j | j) <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
            Matrix.one_apply]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · fin_cases i
          fin_cases j
          simp [hab]
      change (Matrix.fromBlocks (a • U₁ + b • U₂)
        (Matrix.replicateCol (Fin 1) (a • μ₁ + b • μ₂))
        (Matrix.replicateRow (Fin 1) (a • μ₁ + b • μ₂))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef
      rw [h2]
      exact (hU₁.smul ha).add (hU₂.smul hb)
    · have htrM : (a • M₁ + b • M₂).trace = a * M₁.trace + b * M₂.trace := by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have htrC : (a • C₁ + b • C₂).trace = a * C₁.trace + b * C₂.trace := by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have hsum_dot : ∑ i, (a • μ₁ + b • μ₂) i * μHat i =
          a * (∑ i, μ₁ i * μHat i) + b * (∑ i, μ₂ i * μHat i) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum]
      change ‖μHat‖ ^ 2 + SHat.trace + (a • M₁ + b • M₂).trace -
        2 * (∑ i, (a • μ₁ + b • μ₂) i * μHat i) - 2 * (a • C₁ + b • C₂).trace ≤ ρ ^ 2
      rw [htrM, htrC, hsum_dot]
      calc ‖μHat‖ ^ 2 + SHat.trace + (a * M₁.trace + b * M₂.trace) -
            2 * (a * ∑ i, μ₁ i * μHat i + b * ∑ i, μ₂ i * μHat i) -
            2 * (a * C₁.trace + b * C₂.trace)
          = a * (‖μHat‖ ^ 2 + SHat.trace + M₁.trace - 2 * ∑ i, μ₁ i * μHat i - 2 * C₁.trace) +
              b * (‖μHat‖ ^ 2 + SHat.trace + M₂.trace -
                2 * ∑ i, μ₂ i * μHat i - 2 * C₂.trace) := by
            calc _ = (a + b) * (‖μHat‖ ^ 2 + SHat.trace) + (a * M₁.trace + b * M₂.trace) -
                2 * (a * ∑ i, μ₁ i * μHat i + b * ∑ i, μ₂ i * μHat i) -
                2 * (a * C₁.trace + b * C₂.trace) := by rw [hab, one_mul]
              _ = _ := by ring
        _ ≤ a * ρ ^ 2 + b * ρ ^ 2 := by gcongr
        _ = ρ ^ 2 := by rw [← add_mul, hab, one_mul]
  have himg : (fun t ↦ (t.1, t.2.1)) '' LiftedV = secondMomentBall ρ μHat SHat := by
    ext ⟨μ, M⟩
    simp only [mem_image, LiftedV, mem_ofPred_eq, Prod.ext_iff, mem_secondMomentBall_iff,
      mem_meanCovBall_iff_sq hρ]
    have houter_psd : ∀ v : EuclideanSpace ℝ (Fin n),
        (Matrix.fromBlocks (Matrix.of fun i j ↦ v i * v j)
          (Matrix.replicateCol (Fin 1) v) (Matrix.replicateRow (Fin 1) v)
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
      intro v
      let w : Matrix (Fin n ⊕ Fin 1) (Fin 1) ℝ := Matrix.of fun k _ ↦ match k with
        | Sum.inl i => v i
        | Sum.inr _ => 1
      have hww : w * wᴴ = Matrix.fromBlocks (Matrix.of fun i j ↦ v i * v j)
          (Matrix.replicateCol (Fin 1) v) (Matrix.replicateRow (Fin 1) v)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        ext (i | i) (j | j)
        · simp [Matrix.mul_apply, w]
        · simp [Matrix.mul_apply, w]
        · simp [Matrix.mul_apply, w]
        · simp [Matrix.mul_apply, w, Subsingleton.elim i 0, Subsingleton.elim j 0]
      rw [← hww]
      exact Matrix.posSemidef_self_mul_conjTranspose w
    have hnorm_id : ∀ (v : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ),
        ‖v - μHat‖ ^ 2 + Matrix.trace (S₀ + SHat) =
          ‖μHat‖ ^ 2 + SHat.trace + (S₀ + Matrix.of fun i j ↦ v i * v j).trace -
            2 * ∑ i, v i * μHat i := by
      intro v S₀
      have hnv : ‖v - μHat‖ ^ 2 =
          (∑ i, v i * v i) + ‖μHat‖ ^ 2 - 2 * ∑ i, v i * μHat i := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm μHat v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          EuclideanSpace.norm_sq_eq v, Real.norm_eq_abs, sq_abs, ← sq]
        ring
      have htrO : (Matrix.of fun i j : Fin n ↦ v i * v j).trace = ∑ i, v i * v i := rfl
      rw [hnv, Matrix.trace_add, Matrix.trace_add, htrO]
      ring
    constructor
    · rintro ⟨⟨μ', M', U', C'⟩, ⟨hM', hblk', hU', hle'⟩, rfl, rfl⟩
      dsimp only at hM' hblk' hU' hle' ⊢
      have hUge : (U' - Matrix.of fun i j ↦ μ' i * μ' j).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext i j
          simpa [mul_comm] using congrFun (congrFun hU'.isHermitian.eq (Sum.inl i)) (Sum.inl j),
          fun x ↦ ?_⟩
        set s : ℝ := ∑ i, x i * μ' i
        have hv := hU'.dotProduct_mulVec_nonneg fun k ↦ match k with
          | Sum.inl i => x i
          | Sum.inr _ => -s
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
          Fintype.sum_unique, Fin.default_eq_zero, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.one_apply, ↓reduceIte,
          Matrix.sub_apply, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib] at hv ⊢
        have hs1 : ∑ a, x a * (μ' a * -s) = -s ^ 2 := by
          calc ∑ a, x a * (μ' a * -s) = (∑ a, x a * μ' a) * -s := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                ring
            _ = -s ^ 2 := by ring
        have hs3 : ∑ a, μ' a * x a = s :=
          Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        have hv' : 0 ≤ (∑ a, x a * ∑ b, U' a b * x b) - s ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, hs1, hs3] at hv
          linarith
        have hsq : ∑ a, x a * ∑ b, μ' a * μ' b * x b = s ^ 2 := by
          have h1 : ∀ a, x a * ∑ b, μ' a * μ' b * x b = (x a * μ' a) * s := by
            intro a
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
          simp_rw [h1, ← Finset.sum_mul]
          exact (sq s).symm
        linarith
      have hSpsd : (M' - Matrix.of fun i j ↦ μ' i * μ' j).PosSemidef := by
        have htop : (M' - U').PosSemidef := by
          convert hblk'.submatrix Sum.inl using 1
          ext a b
          simp
        rw [show M' - Matrix.of (fun i j ↦ μ' i * μ' j) =
            (M' - U') + (U' - Matrix.of fun i j ↦ μ' i * μ' j) by abel]
        exact htop.add hUge
      have hblk_zero22 :
          (Matrix.fromBlocks (U' - Matrix.of fun i j ↦ μ' i * μ' j)
            (0 : Matrix (Fin n) (Fin n) ℝ) 0 0).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext (i | i) (j | j)
          · simpa using congrFun (congrFun hUge.isHermitian.eq i) j
          · simp
          · simp
          · simp, fun w ↦ ?_⟩
        have hw₁ := hUge.dotProduct_mulVec_nonneg (fun i ↦ w (Sum.inl i))
        simpa only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero] using hw₁
      have hblkS :
          (Matrix.fromBlocks (M' - Matrix.of fun i j ↦ μ' i * μ' j) C' C'ᵀ SHat).PosSemidef := by
        have hadd : Matrix.fromBlocks (M' - Matrix.of fun i j ↦ μ' i * μ' j) C' C'ᵀ SHat =
            Matrix.fromBlocks (M' - U') C' C'ᵀ SHat +
              Matrix.fromBlocks (U' - Matrix.of fun i j ↦ μ' i * μ' j) 0 0 0 := by
          ext (i | i) (j | j) <;> simp
        rw [hadd]
        exact hblk'.add hblk_zero22
      let S₁ : Matrix (Fin n) (Fin n) ℝ := M' - Matrix.of fun i j ↦ μ' i * μ' j
      refine ⟨hM', hSpsd, ?_⟩
      change gelbrichDistSq μ' μHat S₁ SHat ≤ ρ ^ 2
      rw [gelbrichDistSq_eq_sInf_sdp μ' μHat hSpsd hSHat]
      refine le_trans (csInf_le ?_ ⟨C', hblkS, rfl⟩) ?_
      · refine ⟨gelbrichDistSq μ' μHat S₁ SHat, ?_⟩
        rintro v ⟨C₀, hC₀, rfl⟩
        rw [gelbrichDistSq_def, trace_add_sub_two_nsmul]
        linarith [(le_abs_self C₀.trace).trans
          (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hC₀)]
      · rw [trace_add_sub_two_nsmul]
        have hid := hnorm_id μ' S₁
        have hS₁_add : S₁ + Matrix.of (fun i j ↦ μ' i * μ' j) = M' := sub_add_cancel M' _
        rw [hS₁_add, Matrix.trace_add S₁ SHat] at hid
        linarith
    · rintro ⟨hM, hS, hG⟩
      obtain ⟨C, hblk, hC⟩ := exists_posSemidef_fromBlocks_gelbrichDistSq hS hSHat
      let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ μ i * μ j
      refine ⟨(μ, M, U, C), ⟨hM, hblk, houter_psd μ, ?_⟩, rfl, rfl⟩
      rw [gelbrichDistSq_def, ← hC] at hG
      have hid := hnorm_id μ (M - Matrix.of fun i j ↦ μ i * μ j)
      rw [sub_add_cancel, Matrix.trace_add (M - Matrix.of fun i j ↦ μ i * μ j) SHat] at hid
      dsimp only
      linarith
  rw [← himg]
  exact hconvL.linear_image
    ({ toFun := fun t ↦ (t.1, t.2.1),
       map_add' := fun x y ↦ rfl,
       map_smul' := fun c x ↦ rfl } :
      (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ))

/-- **Second-moment matrix** `E_Q[ξ ξᵀ]` of a Borel measure `Q` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def momentMatrix (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x, x i * x j ∂Q

/-- Definitional expansion of `momentMatrix`. -/
lemma momentMatrix_def (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    momentMatrix Q = Matrix.of fun i j ↦ ∫ x, x i * x j ∂Q :=
  rfl

private lemma posSemidef_momentMatrix {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    (momentMatrix Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [momentMatrix, mul_comm], fun (x : Fin n → ℝ) ↦ ?_⟩
  have hint : ∀ i j : Fin n, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) Q :=
    fun i j ↦ (memLp_coord' hQ.2 i).integrable_mul (memLp_coord' hQ.2 j)
  have hsum : (∑ i : Fin n, x i * ∑ j : Fin n, momentMatrix Q i j * x j) =
      ∫ z, (∑ i, x i * z i) ^ 2 ∂Q := by
    have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
        (∑ i, x i * z i) ^ 2 = ∑ i, ∑ j, (x i * x j) * (z i * z j) := by
      intro z
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint i j).const_mul (x i * x j)]
    simp only [momentMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul (x i * x j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : ∫ z : EuclideanSpace ℝ (Fin n), (x i * x j) * (z i * z j) ∂Q =
        (x i * x j) * ∫ z, z i * z j ∂Q :=
      integral_const_mul (x i * x j) (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j)
    rw [hi]
    ring
  simpa only [dotProduct, star_trivial, Matrix.mulVec, hsum] using
    integral_nonneg fun z : EuclideanSpace ℝ (Fin n) ↦ sq_nonneg (∑ i, x i * z i)

private lemma momentMatrix_sub_eq_covMatrix {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ M2 n) :
    momentMatrix Q - Matrix.of (fun i j ↦ (∫ x, x ∂Q) i * (∫ x, x ∂Q) j) =
      TauCeti.covMatrix Q := by
  have _ := hQ.1
  have hcoord : ∀ i : Fin n, MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 Q :=
    memLp_coord' hQ.2
  have hmean : ∀ i : Fin n, (∫ x, x ∂Q) i = ∫ z, z i ∂Q := fun i ↦
    eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i
  ext i j
  simp only [Matrix.sub_apply, momentMatrix, Matrix.of_apply, TauCeti.covMatrix_apply,
    hmean i, hmean j]
  exact (covariance_eq_sub (hcoord i) (hcoord j)).symm

private lemma isProb_convexComb (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) := by
  refine ⟨by
    rw [FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab,
      ENNReal.ofReal_one]⟩

private lemma integral_convexComb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → E)
    (hf₁ : Integrable f Q₁) (hf₂ : Integrable f Q₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x, f x ∂(ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      a • ∫ x, f x ∂Q₁ + b • ∫ x, f x ∂Q₂ := by
  rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]

private lemma covMatrix_convexComb (Q₁ Q₂ Q : Measure (EuclideanSpace ℝ (Fin n)))
    (hQ₁ : Q₁ ∈ M2 n) (hQ₂ : Q₂ ∈ M2 n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hQeq : Q = ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) :
    momentMatrix Q - Matrix.of (fun i j ↦ (∫ x, x ∂Q) i * (∫ x, x ∂Q) j) =
      TauCeti.covMatrix Q := by
  have _ := hQ₁.1
  have _ := hQ₂.1
  have hQM2 : Q ∈ M2 n := by
    rw [hQeq]
    exact ⟨isProb_convexComb Q₁ Q₂ ha hb hab,
      (hQ₁.2.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hQ₂.2.smul_measure ENNReal.ofReal_ne_top)⟩
  exact momentMatrix_sub_eq_covMatrix hQM2

/-- **Repaired Corollary 3 (`Corollary 3` — Convexity of `G_ρ(μHat, SHat)`)**:
if the structural ambiguity set `S` is convex (for instance `S = M2 n`), then
`gelbrichAmbiguitySet S ρ μHat SHat` is convex for all `ρ ≥ 0`, `μHat ∈ ℝ^n`, and `SHat ∈ S_+^n`.
(When `S` is non-convex—such as the sets of symmetric, linear unimodal, or Gaussian
distributions—the pre-image of `V_ρ` under `Q ↦ (E_Q[ξ], E_Q[ξ ξᵀ])` must be intersected with `S`,
so `G_ρ` can fail to be convex; see `ErrataWitnessesRisk`.) -/
theorem convex_gelbrichAmbiguitySet_of_convex
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    (hSconv : ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈ S)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    ∀ Q₁ ∈ gelbrichAmbiguitySet S ρ μHat SHat, ∀ Q₂ ∈ gelbrichAmbiguitySet S ρ μHat SHat,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈ gelbrichAmbiguitySet S ρ μHat SHat := by
  intro Q₁ ⟨hQ₁S, hQ₁U⟩ Q₂ ⟨hQ₂S, hQ₂U⟩ a b ha hb hab
  have hQ₁M2 : Q₁ ∈ M2 n := hS hQ₁S
  have hQ₂M2 : Q₂ ∈ M2 n := hS hQ₂S
  have _ : IsProbabilityMeasure Q₁ := hQ₁M2.1
  have _ : IsProbabilityMeasure Q₂ := hQ₂M2.1
  refine ⟨hSconv Q₁ hQ₁S Q₂ hQ₂S a b ha hb hab, ?_⟩
  have hV₁ : (∫ x, x ∂Q₁, momentMatrix Q₁) ∈ secondMomentBall ρ μHat SHat :=
    ⟨posSemidef_momentMatrix hQ₁M2, by rwa [momentMatrix_sub_eq_covMatrix hQ₁M2]⟩
  have hV₂ : (∫ x, x ∂Q₂, momentMatrix Q₂) ∈ secondMomentBall ρ μHat SHat :=
    ⟨posSemidef_momentMatrix hQ₂M2, by rwa [momentMatrix_sub_eq_covMatrix hQ₂M2]⟩
  have hV := convex_secondMomentBall hρ μHat hSHat hV₁ hV₂ ha hb hab
  have hmean : ∫ x, x ∂(ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      a • ∫ x, x ∂Q₁ + b • ∫ x, x ∂Q₂ :=
    integral_convexComb Q₁ Q₂ id (integrable_id_of_mem_M2 hQ₁M2)
      (integrable_id_of_mem_M2 hQ₂M2) ha hb
  have hsec : momentMatrix (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      a • momentMatrix Q₁ + b • momentMatrix Q₂ := by
    ext i j
    simp only [momentMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) Q₁ :=
      (memLp_coord' hQ₁M2.2 i).integrable_mul (memLp_coord' hQ₁M2.2 j)
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) Q₂ :=
      (memLp_coord' hQ₂M2.2 i).integrable_mul (memLp_coord' hQ₂M2.2 j)
    exact integral_convexComb Q₁ Q₂ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
      hint1 hint2 ha hb
  simp only [Prod.smul_mk, Prod.mk_add_mk] at hV
  rw [← hmean, ← hsec] at hV
  rcases hV with ⟨_, hU⟩
  exact (covMatrix_convexComb Q₁ Q₂ (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂)
    hQ₁M2 hQ₂M2 ha hb hab rfl) ▸ hU

/-- Pre-image / union representation of `G_ρ(μHat, SHat)` over `V_ρ(μHat, SHat)` (`arxiv.tex:557,
569`): for any `S ⊆ M2 n`, `gelbrichAmbiguitySet S ρ μHat SHat` equals the union over
`(μ, M) ∈ secondMomentBall ρ μHat SHat` of `{Q ∈ S | ∫ x, x ∂Q = μ ∧ momentMatrix Q = M}`. -/
theorem gelbrichAmbiguitySet_eq_iUnion_secondMomentBall
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ) :
    gelbrichAmbiguitySet S ρ μHat SHat =
      ⋃ p ∈ secondMomentBall ρ μHat SHat,
        {Q | Q ∈ S ∧ ∫ x, x ∂Q = p.1 ∧ momentMatrix Q = p.2} := by
  ext Q
  simp only [mem_gelbrichAmbiguitySet_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨hQS, hQball⟩ ↦ ?_, ?_⟩
  · have hQM2 : Q ∈ M2 n := hS hQS
    exact ⟨(∫ x, x ∂Q, momentMatrix Q),
      ⟨posSemidef_momentMatrix hQM2, by rwa [momentMatrix_sub_eq_covMatrix hQM2]⟩,
      hQS, rfl, rfl⟩
  · rintro ⟨⟨μ, M⟩, ⟨_, hU⟩, hQS, rfl, rfl⟩
    exact ⟨hQS, by rwa [momentMatrix_sub_eq_covMatrix (hS hQS)] at hU⟩

/-- **Two-layer Gelbrich decomposition over `U_ρ` (`eq:two-layer-a`, `arxiv.tex:564–565`)**:
for any `f : Measure (EuclideanSpace ℝ (Fin n)) → ℝ` bounded above on `G_ρ(μHat, SHat)`, with
`0 ≤ ρ`, `SHat ⪰ 0`, and every Chebyshev slice `C(μ, S₀)` (`(μ, S₀) ∈ U_ρ(μHat, SHat)`) nonempty,
`sSup (f '' G_ρ(μHat, SHat)) = sSup ((fun p ↦ sSup (f '' C(p.1, p.2))) '' U_ρ(μHat, SHat))`. -/
theorem sSup_gelbrichAmbiguitySet_eq_twoLayer_meanCovBall
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (hreal : ∀ p ∈ meanCovBall ρ μHat SHat, (structuredChebyshevSet S p.1 p.2).Nonempty)
    (f : Measure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hbdd : BddAbove (f '' gelbrichAmbiguitySet S ρ μHat SHat)) :
    sSup (f '' gelbrichAmbiguitySet S ρ μHat SHat) =
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        sSup (f '' structuredChebyshevSet S p.1 p.2)) '' meanCovBall ρ μHat SHat) := by
  have hU_ne : (meanCovBall ρ μHat SHat).Nonempty :=
    ⟨(μHat, SHat), hSHat, by rw [gelbrichDist_self μHat hSHat]; exact hρ⟩
  have hsub : ∀ p ∈ meanCovBall ρ μHat SHat,
      structuredChebyshevSet S p.1 p.2 ⊆ gelbrichAmbiguitySet S ρ μHat SHat := by
    rintro ⟨μ, S₀⟩ hp Q ⟨hQS, rfl, rfl⟩
    exact ⟨hQS, hp⟩
  have hG_ne : (gelbrichAmbiguitySet S ρ μHat SHat).Nonempty := by
    obtain ⟨p, hp⟩ := hU_ne
    obtain ⟨Q, hQ⟩ := hreal p hp
    exact ⟨Q, hsub p hp hQ⟩
  have hslice_le : ∀ p ∈ meanCovBall ρ μHat SHat,
      sSup (f '' structuredChebyshevSet S p.1 p.2) ≤
        sSup (f '' gelbrichAmbiguitySet S ρ μHat SHat) := fun p hp ↦
    csSup_le ((hreal p hp).image f) (by
      rintro _ ⟨Q, hQ, rfl⟩
      exact le_csSup hbdd ⟨Q, hsub p hp hQ, rfl⟩)
  have hbdd_outer : BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      sSup (f '' structuredChebyshevSet S p.1 p.2)) '' meanCovBall ρ μHat SHat) :=
    ⟨sSup (f '' gelbrichAmbiguitySet S ρ μHat SHat), by
      rintro _ ⟨p, hp, rfl⟩; exact hslice_le p hp⟩
  refine le_antisymm (csSup_le (hG_ne.image f) ?_)
    (csSup_le (hU_ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hslice_le p hp))
  rintro _ ⟨Q, ⟨hQS, hQball⟩, rfl⟩
  have h1 : f Q ≤ sSup (f '' structuredChebyshevSet S (∫ x, x ∂Q) (TauCeti.covMatrix Q)) :=
    le_csSup (hbdd.mono (image_mono (hsub _ hQball))) ⟨Q, ⟨hQS, rfl, rfl⟩, rfl⟩
  exact h1.trans (le_csSup hbdd_outer ⟨(∫ x, x ∂Q, TauCeti.covMatrix Q), hQball, rfl⟩)

/-- **Two-layer Gelbrich decomposition over `V_ρ` (`eq:two-layer-b`, `arxiv.tex:566`)**:
for any `S ⊆ M2 n` and `f : Measure (EuclideanSpace ℝ (Fin n)) → ℝ` bounded above on
`G_ρ(μHat, SHat)`, with `0 ≤ ρ`, `SHat ⪰ 0`, and every Chebyshev slice nonempty,
maximizing `f` over `G_ρ(μHat, SHat)` equals maximizing over `(μ, M) ∈ V_ρ(μHat, SHat)` the inner
supremum over `{Q ∈ S | ∫ x, x ∂Q = μ ∧ momentMatrix Q = M}`. -/
theorem sSup_gelbrichAmbiguitySet_eq_twoLayer_secondMomentBall
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (hreal : ∀ p ∈ meanCovBall ρ μHat SHat, (structuredChebyshevSet S p.1 p.2).Nonempty)
    (f : Measure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hbdd : BddAbove (f '' gelbrichAmbiguitySet S ρ μHat SHat)) :
    sSup (f '' gelbrichAmbiguitySet S ρ μHat SHat) =
      sSup ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        sSup (f '' {Q | Q ∈ S ∧ ∫ x, x ∂Q = p.1 ∧ momentMatrix Q = p.2})) ''
        secondMomentBall ρ μHat SHat) := by
  rw [sSup_gelbrichAmbiguitySet_eq_twoLayer_meanCovBall hρ μHat hSHat hreal f hbdd]
  have hslice : ∀ (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ),
      {Q | Q ∈ S ∧ ∫ x, x ∂Q = μ ∧
        momentMatrix Q = S₀ + Matrix.of (fun i j ↦ μ i * μ j)} =
        structuredChebyshevSet S μ S₀ := fun μ S₀ ↦ by
    ext Q
    simp only [mem_ofPred_eq, mem_structuredChebyshevSet_iff]
    refine ⟨fun ⟨hQS, hm, hM⟩ ↦ ⟨hQS, hm, ?_⟩, fun ⟨hQS, hm, hcov⟩ ↦ ⟨hQS, hm, ?_⟩⟩
    · rw [← momentMatrix_sub_eq_covMatrix (hS hQS), hm, hM, add_sub_cancel_right]
    · rw [← momentMatrix_sub_eq_covMatrix (hS hQS), hm] at hcov
      exact sub_eq_iff_eq_add.mp hcov
  congr 1
  ext val
  simp only [mem_image]
  constructor
  · rintro ⟨⟨μ, S₀⟩, hp, rfl⟩
    have hout_psd : (Matrix.of fun i j : Fin n ↦ μ i * μ j).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [mul_comm], fun x ↦ ?_⟩
      have hsq : x ⬝ᵥ Matrix.of (fun i j ↦ μ i * μ j) *ᵥ x = (∑ i, μ i * x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [star_trivial, hsq]
      exact sq_nonneg _
    refine ⟨(μ, S₀ + Matrix.of fun i j ↦ μ i * μ j),
      ⟨hp.1.add hout_psd, by simpa only [add_sub_cancel_right] using hp⟩, ?_⟩
    dsimp only
    rw [hslice]
  · rintro ⟨⟨μ, M⟩, ⟨_, hU⟩, rfl⟩
    refine ⟨(μ, M - Matrix.of fun i j ↦ μ i * μ j), hU, ?_⟩
    dsimp only
    have h1 := hslice μ (M - Matrix.of fun i j ↦ μ i * μ j)
    rw [sub_add_cancel] at h1
    rw [← h1]

end MomentBallGeometry

end Papers.arxiv_2112_09959

end
