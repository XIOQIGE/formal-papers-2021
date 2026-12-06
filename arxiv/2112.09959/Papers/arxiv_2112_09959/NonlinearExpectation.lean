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

public import Papers.arxiv_2112_09959.NonlinearExpectationTools

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Matrix.Basis

/-!
# Worst-Case Expectations over Gelbrich Ambiguity Sets (Theorem 6)

Formalization of Section 5.1 and Appendix D Theorem 6 (`theorem:WC-exp`,
`arxiv.tex:864–881, 2041–2083`) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `dual_from_supportFunV`: extraction of a dual SDP feasible tuple from the support function of
  `V_ρ(μHat, SHat)`.
- `worstCaseExpectation_gelbrich_eq_sInf_sdp`: **Theorem 6 (`theorem:WC-exp`)**.

## Source correspondence

- `theorem:WC-exp` (`arxiv.tex:867–881, 2041–2083`): `worstCaseExpectation_gelbrich_eq_sInf_sdp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section WorstCaseExpectation

variable {n : ℕ}

private lemma dirac_sum_mem_M2 {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (ξ : ι → EuclideanSpace ℝ (Fin n)) :
    (∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (ξ i)) ∈ M2 n := by
  classical
  have htot (s : Finset ι) :
      (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (ξ i)) Set.univ =
        ENNReal.ofReal (∑ i ∈ s, w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, ENNReal.ofReal_add (hw a)
        (Finset.sum_nonneg fun i _ ↦ hw i), FunLike.coe_add, Pi.add_apply, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul, ih]
      simp
  have hmemLp (s : Finset ι) :
      MemLp id 2 (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (ξ i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact MemLp.add_measure (MemLp.smul_measure ((memLp_two_iff_integrable_sq_norm
        aestronglyMeasurable_id).mpr (integrable_dirac eNorm_lt_top)) ENNReal.ofReal_ne_top) ih
  exact ⟨⟨by rw [htot Finset.univ, hsum, ENNReal.ofReal_one]⟩, hmemLp Finset.univ⟩

private lemma integrable_dirac_sum_nonneg {ι E : Type*} [NormedAddCommGroup E]
    (w : ι → ℝ) (ξ : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (s : Finset ι) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (ξ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_dirac_sum_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ξ : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ x, f x ∂(∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (ξ i)) =
      ∑ i : ι, w i • f (ξ i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        (integrable_dirac_sum_nonneg w ξ f s),
      integral_smul_measure, integral_dirac, ih, ENNReal.toReal_ofReal (hw a)]

private lemma mem_meanCovBall_of_close_add_smul_one [NeZero n] {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hc : 0 < c) (μHat μ : EuclideanSpace ℝ (Fin n))
    {SHat S : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) (hS_sym : S.IsSymm)
    (hS_close : ∀ i j, |S i j - (SHat + c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤
      c / (2 * (n : ℝ)))
    (hball : ‖μ - μHat‖ ^ 2 + (S - SHat).trace ≤ ρ ^ 2) :
    (μ, S) ∈ meanCovBall ρ μHat SHat := by
  set S₁ := SHat + c • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hquad_diff (x : Fin n → ℝ) : |x ⬝ᵥ (S - S₁) *ᵥ x| ≤ (c / 2) * (x ⬝ᵥ x) := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos n)).ne'
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ |x i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
    calc |x ⬝ᵥ (S - S₁) *ᵥ x|
        = |∑ i : Fin n, ∑ j : Fin n, x i * (S i j - S₁ i j) * x j| := by
            simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * (S i j - S₁ i j) * x j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (c / (2 * (n : ℝ))) * (|x i| * |x j|) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul]
              have h1 := mul_le_mul_of_nonneg_left (hS_close i j) (abs_nonneg (x i))
              nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (x j))]
      _ = (c / (2 * (n : ℝ))) * (∑ i : Fin n, |x i|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (c / (2 * (n : ℝ))) * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (c / 2) * (x ⬝ᵥ x) := by
            rw [show x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 by simp [dotProduct, sq]]; field_simp
  have hS_sub_psd : (S - SHat).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (hS_sym.sub (Matrix.isHermitian_iff_isSymm.mp hSHat.isHermitian)), fun x ↦ ?_⟩
    have h1 : x ⬝ᵥ (S - SHat) *ᵥ x = c * (x ⬝ᵥ x) + x ⬝ᵥ (S - S₁) *ᵥ x := by
      rw [show S - SHat = c • (1 : Matrix (Fin n) (Fin n) ℝ) + (S - S₁) by dsimp [S₁]; abel,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have h2 := (abs_le.mp (hquad_diff x)).1
    have hnn : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_self_star_nonneg x
    simp only [star_trivial]; nlinarith
  have hS_psd : S.PosSemidef := by
    rw [show S = SHat + (S - SHat) by abel]; exact hSHat.add hS_sub_psd
  have hblk : (Matrix.fromBlocks S SHat SHatᵀ SHat).PosSemidef := by
    have hlt : (CFC.sqrt SHat)ᵀ = CFC.sqrt SHat :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)).isHermitian.eq
    have hfac := Matrix.posSemidef_self_mul_conjTranspose
      (Matrix.fromBlocks (CFC.sqrt SHat) (0 : Matrix (Fin n) (Fin n) ℝ) (CFC.sqrt SHat) 0)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply] at hfac
    simp only [hlt, CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg,
      Matrix.mul_zero, add_zero] at hfac
    have hE : (Matrix.fromBlocks (S - SHat) (0 : Matrix (Fin n) (Fin n) ℝ) 0 0).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext (i | i) (j | j) <;>
        simp [(hS_sub_psd.isHermitian.apply j i).symm], fun v ↦ ?_⟩
      simpa [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using
        hS_sub_psd.dotProduct_mulVec_nonneg (fun i ↦ v (Sum.inl i))
    convert hE.add hfac using 1
    ext (i | i) (j | j) <;> simp [(hSHat.isHermitian.apply j i).symm]
  refine (mem_meanCovBall_iff_sq hρ).mpr ⟨hS_psd, ?_⟩
  rw [gelbrichDistSq_eq_sInf_sdp μ μHat hS_psd hSHat]
  refine le_trans (csInf_le ⟨gelbrichDistSq μ μHat S SHat, ?_⟩ ⟨SHat, hblk, rfl⟩) ?_
  · rintro _ ⟨C, hC, rfl⟩
    rw [gelbrichDistSq_def, Matrix.trace_sub, Matrix.trace_add, show ((2 : ℕ) • C).trace =
      2 * C.trace by simp [Matrix.trace, Matrix.diag, two_mul, Finset.sum_add_distrib]]
    linarith [(le_abs_self C.trace).trans
      (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hC)]
  · have htr2 : Matrix.trace (S + SHat - (2 : ℕ) • SHat) = (S - SHat).trace := by
      rw [Matrix.trace_sub, Matrix.trace_add, show ((2 : ℕ) • SHat).trace = 2 * SHat.trace by
        simp [Matrix.trace, Matrix.diag, two_mul, Finset.sum_add_distrib], Matrix.trace_sub]; ring
    rwa [htr2]

/-- Extract a feasible dual SDP value strictly below `t` whenever
`y₀ + supportFunV ρ μHat SHat (2 • y) Y < t`. -/
lemma dual_from_supportFunV {ρ : ℝ} (hρ : 0 < ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    (y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hy_mem : (y₀, y, Y) ∈ ellUpperDualSet ℓ) (t : ℝ)
    (ht : y₀ + supportFunV ρ μHat SHat ((2 : ℝ) • y) Y < t) :
    ∃ val ∈ expDualSet ρ μHat SHat ℓ, val < t := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨p, _, hp⟩ := exists_maximizer_supportFunV hρ.le μHat hSHat ((2 : ℝ) • y) Y
    have h0_sup : supportFunV ρ μHat SHat ((2 : ℝ) • y) Y = 0 := by
      rw [← hp, Subsingleton.elim p.1 0, Subsingleton.elim Y 0]; simp
    refine ⟨y₀, mem_expDualSet_iff.mpr ⟨0, 0, y₀, y, Y, 0, le_rfl, le_rfl,
      Matrix.PosSemidef.zero, hy_mem, ?_, ?_,
      by simp [Subsingleton.elim μHat 0, Subsingleton.elim SHat 0]⟩, by linarith⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by ext (i | i) (j | j) <;> exact Fin.elim0 i,
        fun x ↦ by rw [show x = 0 from funext fun k ↦ k.elim Fin.elim0 Fin.elim0]; simp⟩
    · exact homogQuadMatrix_posSemidef_iff.mpr
        ⟨(Matrix.isSymm_one.smul 0).sub (mem_ellUpperDualSet_iff.mp hy_mem).1,
          fun ξ ↦ by simp [Subsingleton.elim ξ 0]⟩
  have : NeZero n := ⟨hn⟩
  have hY_sym := (mem_ellUpperDualSet_iff.mp hy_mem).1
  rw [supportFunV_eq_sInf_nonneg hρ.le μHat hSHat ((2 : ℝ) • y) hY_sym] at ht
  let V : Set ℝ := {val : ℝ | ∃ (γ z : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
    0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧
      (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
      (Matrix.homogQuadMatrix (γ • 1 - Y)
        (fun i ↦ (γ • μHat + (1 / 2 : ℝ) • ((2 : ℝ) • y)) i) z).PosSemidef ∧
      val = γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + Z.trace + z}
  have hb_eq (γ' : ℝ) : (fun i ↦ (γ' • μHat + (1 / 2 : ℝ) • ((2 : ℝ) • y)) i) =
      fun i ↦ (γ' • μHat + y) i := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hne_V : V.Nonempty := by
    set hYh := Matrix.isHermitian_iff_isSymm.mpr hY_sym
    set γ₁ := max hYh.maxEigenvalue 0 + 1
    have hγ₁_max : hYh.maxEigenvalue < γ₁ := by linarith [le_max_left hYh.maxEigenvalue 0]
    set b := γ₁ • μHat + (1 / 2 : ℝ) • ((2 : ℝ) • y)
    let Z₁ : Matrix (Fin n) (Fin n) ℝ := γ₁ ^ 2 • (CFC.sqrt SHat * (γ₁ • 1 - Y)⁻¹ * CFC.sqrt SHat)
    have hZ₁_psd : Z₁.PosSemidef := by
      have hsub := (dual_block_Z_posSemidef hY_sym hγ₁_max (SHat := SHat)).submatrix Sum.inr
      rwa [show Z₁ = (Matrix.fromBlocks (γ₁ • 1 - Y) (γ₁ • CFC.sqrt SHat)
        (γ₁ • CFC.sqrt SHat) Z₁).submatrix Sum.inr Sum.inr from by ext i j; rfl]
    have hz₁_nn : 0 ≤ ⟪b, (γ₁ • 1 - Y)⁻¹.toEuclideanLin b⟫ := by
      have hsub := (dual_homogQuadMatrix_posSemidef hY_sym hγ₁_max b).dotProduct_mulVec_nonneg
        ((0 : Fin n → ℝ) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))
      rwa [star_trivial, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec,
        Matrix.inhomogQuad_zero] at hsub
    exact ⟨_, γ₁, ⟪b, (γ₁ • 1 - Y)⁻¹.toEuclideanLin b⟫, Z₁,
      by linarith [le_max_right hYh.maxEigenvalue 0], hz₁_nn, hZ₁_psd,
      dual_block_Z_posSemidef hY_sym hγ₁_max, dual_homogQuadMatrix_posSemidef hY_sym hγ₁_max b, rfl⟩
  have hbdd_V : BddBelow V := ⟨supportFunV ρ μHat SHat ((2 : ℝ) • y) Y, by
    rintro _ ⟨γ', z', Z', hγ', _, _, hblkZ', hblkz', rfl⟩
    obtain ⟨⟨μ, M⟩, hp, hmax⟩ := exists_maximizer_supportFunV hρ.le μHat hSHat ((2 : ℝ) • y) Y
    obtain ⟨hS_psd, hGle⟩ := (mem_meanCovBall_iff_sq hρ.le).mp ((mem_secondMomentBall_iff.mp hp).2)
    set S := M - Matrix.of (fun i j ↦ μ i * μ j)
    have hYM : (Y * M).trace = (Y * S).trace + ⟪μ, Y.toEuclideanLin μ⟫ := by
      rw [show M = S + Matrix.of (fun i j ↦ μ i * μ j) from (sub_add_cancel M _).symm,
        Matrix.mul_add, Matrix.trace_add, trace_mul_outer hY_sym μ]
    have hbd := gelbrich_dual_lmi_bound ρ μHat μ hSHat hS_psd hblkZ' (hb_eq γ' ▸ hblkz')
    have hγ_nn := mul_nonneg hγ' (sub_nonneg.mpr hGle)
    rw [← hmax, hYM, inner_smul_left, conj_trivial]; linarith⟩
  obtain ⟨valV, ⟨γ, z, Z, hγ, hz, hZ, hblkZ, hblkz, rfl⟩, hlt⟩ :=
    (csInf_lt_iff hbdd_V hne_V).mp (show sInf V < t - y₀ by linarith)
  exact ⟨y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace,
    mem_expDualSet_iff.mpr ⟨γ, z, y₀, y, Y, Z, hγ, hz, hZ, hy_mem, hblkZ, hb_eq γ ▸ hblkz, rfl⟩,
    by linarith⟩

private lemma secondMomentBall_isSymm {ρ : ℝ} {μHat : EuclideanSpace ℝ (Fin n)}
    {SHat : Matrix (Fin n) (Fin n) ℝ} {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ secondMomentBall ρ μHat SHat) : p.2.IsSymm := by
  rw [mem_secondMomentBall_iff] at hp
  simpa only [sub_add_cancel] using (Matrix.isHermitian_iff_isSymm.mp hp.2.1.isHermitian).add
    (Matrix.isHermitian_iff_isSymm.mp (outer_posSemidef p.1).isHermitian)

private lemma disjoint_secondMomentBall_closure_convexHull [NeZero n]
    {ρ : ℝ} (hρ : 0 < ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hInt : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat, Integrable ℓ Q)
    (hbdd : BddAbove ((fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat))
    {t₀ : ℝ}
    (ht₀ : sSup ((fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) < t₀) :
    Disjoint
      ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        (p.1, (p.2 : Fin n → Fin n → ℝ), t₀)) '' secondMomentBall ρ μHat SHat)
      (closure (convexHull ℝ {p : EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ) × ℝ |
        ∃ ξ : EuclideanSpace ℝ (Fin n),
          p.1 = ξ ∧ p.2.1 = (fun i j ↦ ξ i * ξ j) ∧ p.2.2 ≤ ℓ ξ})) := by
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let E := EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ) × ℝ
  let S₀ : Set E := {p : E | ∃ ξ : EuclideanSpace ℝ (Fin n),
    p.1 = ξ ∧ p.2.1 = (fun i j ↦ ξ i * ξ j) ∧ p.2.2 ≤ ℓ ξ}
  set supVal := sSup ((fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' G)
  rw [Set.disjoint_left]
  rintro _ ⟨⟨μ, M'⟩, hpV, rfl⟩ hC_mem
  have hM_sym : M'.IsSymm := secondMomentBall_isSymm hpV
  have hC' : ((μ, (fun i j ↦ M' i j), t₀) : E) ∈ closure (convexHull ℝ S₀) := hC_mem
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hC'
  let c : ℝ := ρ ^ 2 / (4 * (n : ℝ))
  have hc_pos : 0 < c := by have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); positivity
  have hcn : c * (n : ℝ) < ρ ^ 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos n)).ne'
    dsimp [c]; field_simp; nlinarith [sq_pos_of_pos hρ]
  let S₁ : Matrix (Fin n) (Fin n) ℝ := SHat + c • (1 : Matrix (Fin n) (Fin n) ℝ)
  let M₁ : Matrix (Fin n) (Fin n) ℝ := S₁ + Matrix.of fun i j ↦ μHat i * μHat j
  let Q₁ := multivariateGaussian μHat S₁
  have hS₁_psd : S₁.PosSemidef := (posDef_add_smul_one hSHat hc_pos).posSemidef
  have hQ₁_mem : Q₁ ∈ G := by
    have hM2 := multivariateGaussian_mem_M2 μHat hS₁_psd
    have _ := hM2.1
    refine ⟨hM2, mem_meanCovBall_iff.mpr ?_⟩
    dsimp only [Q₁]
    rw [integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian μHat hS₁_psd]
    exact ⟨hS₁_psd, (gelbrichDist_add_smul_one_le μHat hSHat hc_pos.le).trans
      ((Real.sqrt_le_sqrt hcn.le).trans_eq (Real.sqrt_sq hρ.le))⟩
  let I₁ := ∫ ξ, ℓ ξ ∂Q₁
  let θ : ℝ := min (1 / 2) ((t₀ - supVal) / (2 * (|t₀ - I₁| + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hgap_gt : supVal < (1 - θ) * t₀ + θ * I₁ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|t₀ - I₁| + 1))).mp
      (min_le_right (1 / 2 : ℝ) ((t₀ - supVal) / (2 * (|t₀ - I₁| + 1))))
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (t₀ - I₁)) hθ_pos.le
    linarith [hθ_pos.le]
  have hlim_μ : Tendsto (fun k ↦ (seq k).1) atTop (nhds μ) :=
    continuous_fst.continuousAt.tendsto.comp hseq_lim
  have hlim_M : Tendsto (fun k ↦ (seq k).2.1) atTop (nhds (fun i j ↦ M' i j)) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hseq_lim
  have hlim_r : Tendsto (fun k ↦ (seq k).2.2) atTop (nhds t₀) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hseq_lim
  let μtilde : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ μHat + ((1 - θ) / θ) • ((seq k).1 - μ)
  let Mtilde : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ M₁ + ((1 - θ) / θ) • (Matrix.of (seq k).2.1 - M')
  let Stilde : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ Mtilde k - Matrix.of fun i j ↦ μtilde k i * μtilde k j
  have hlim_μt : Tendsto μtilde atTop (nhds μHat) := by
    simpa [μtilde] using (tendsto_const_nhds (x := μHat)).add
      ((tendsto_const_nhds (x := (1 - θ) / θ)).smul (hlim_μ.sub (tendsto_const_nhds (x := μ))))
  have hlim_St (i j : Fin n) : Tendsto (fun k ↦ Stilde k i j) atTop (nhds (S₁ i j)) := by
    have hM := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_M i) j
    have hμ (r : Fin n) := (PiLp.continuous_apply 2 _ r).continuousAt.tendsto.comp hlim_μt
    simpa [Stilde, Mtilde, M₁] using ((tendsto_const_nhds (x := M₁ i j)).add
      ((tendsto_const_nhds (x := (1 - θ) / θ)).mul (hM.sub (tendsto_const_nhds (x := M' i j))))).sub
        ((hμ i).mul (hμ j))
  have hclose : ∀ᶠ k in atTop, ∀ i j : Fin n, |Stilde k i j - S₁ i j| ≤ c / (2 * (n : ℝ)) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
      have habs : Tendsto (fun k ↦ |Stilde k i j - S₁ i j|) atTop (nhds 0) := by
        simpa using ((hlim_St i j).sub (tendsto_const_nhds (x := S₁ i j))).abs
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      exact habs.eventually (Iic_mem_nhds (by positivity))
  have hball_t : ∀ᶠ k in atTop, ‖μtilde k - μHat‖ ^ 2 + (Stilde k - SHat).trace ≤ ρ ^ 2 := by
    have h1 : Tendsto (fun k ↦ ‖μtilde k - μHat‖ ^ 2) atTop (nhds 0) := by
      simpa using (hlim_μt.sub (tendsto_const_nhds (x := μHat))).norm.pow 2
    have h2 : Tendsto (fun k ↦ (Stilde k - SHat).trace) atTop (nhds (S₁ - SHat).trace) :=
      (by fun_prop : Continuous fun X : Fin n → Fin n → ℝ ↦
        ∑ i, (X i i - SHat i i)).continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (hlim_St i))
    have htr : (S₁ - SHat).trace = c * (n : ℝ) := by
      simp [S₁, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    exact (h1.add h2).eventually (Iic_mem_nhds (by linarith [hcn]))
  have hr_gt : ∀ᶠ k in atTop, supVal < (1 - θ) * (seq k).2.2 + θ * I₁ :=
    ((tendsto_const_nhds.mul hlim_r).add tendsto_const_nhds).eventually (lt_mem_nhds hgap_gt)
  obtain ⟨k, hk_close, hk_ball, hk_gt⟩ := (hclose.and (hball_t.and hr_gt)).exists
  classical
  obtain ⟨ι, _, z, w, hz_sub, _, hw_pos, hw_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull (hseq_mem k)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  choose ξk hξk1 hξk2 hξkr using fun i ↦ (hz_sub (Set.mem_range_self i) :
    ∃ ξ : EuclideanSpace ℝ (Fin n),
      (z i).1 = ξ ∧ (z i).2.1 = (fun a b ↦ ξ a * ξ b) ∧ (z i).2.2 ≤ ℓ ξ)
  let Qk := ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (ξk i)
  have hQk_M2 : Qk ∈ M2 n := dirac_sum_mem_M2 w hw_nn hw_sum ξk
  have _ := hQk_M2.1
  have hQk_mean : ∫ ξ, ξ ∂Qk = (seq k).1 := by
    change ∫ x, id x ∂Qk = _
    rw [integral_dirac_sum_nonneg w hw_nn ξk id, ← hz_eq]
    simp only [Prod.fst_sum, id_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hξk1 i]; rfl
  have hQk_mom : momentMat Qk = Matrix.of (seq k).2.1 := by
    ext a b; dsimp only [Qk]
    rw [momentMat_apply, Matrix.of_apply, integral_dirac_sum_nonneg w hw_nn ξk (fun x ↦ x a * x b)]
    have hzm : (∑ i : ι, w i • z i).2.1 a b = (seq k).2.1 a b :=
      congrArg (fun p : E ↦ p.2.1 a b) hz_eq
    rw [Prod.snd_sum, Prod.fst_sum] at hzm
    simp only [Finset.sum_apply] at hzm
    rw [← hzm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * ((ξk i) a * (ξk i) b) = (w i • z i).2.1 a b
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hξk2 i]
  have hQk_exp : (seq k).2.2 ≤ ∫ ξ, ℓ ξ ∂Qk := by
    dsimp only [Qk]
    rw [integral_dirac_sum_nonneg w hw_nn ξk ℓ, show (seq k).2.2 = ∑ i : ι, w i * (z i).2.2 by
      simpa [Finset.sum_apply, Prod.snd_sum] using congrArg (fun p : E ↦ p.2.2) hz_eq.symm]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hξkr i) (hw_nn i)
  have hSt_sym : (Stilde k).IsSymm := by
    have hQk_sym : (Matrix.of (seq k).2.1).IsSymm := by
      rw [← hQk_mom]; ext a b; simp only [Matrix.transpose_apply, momentMat_apply, mul_comm]
    have hM₁_sym : M₁.IsSymm :=
      (Matrix.isHermitian_iff_isSymm.mp hSHat.isHermitian |>.add (Matrix.isSymm_one.smul c)).add
        (Matrix.isHermitian_iff_isSymm.mp (outer_posSemidef μHat).isHermitian)
    exact (hM₁_sym.add ((hQk_sym.sub hM_sym).smul ((1 - θ) / θ))).sub
      (Matrix.isHermitian_iff_isSymm.mp (outer_posSemidef (μtilde k)).isHermitian)
  have hmeanCov_t := mem_meanCovBall_of_close_add_smul_one hρ.le hc_pos μHat (μtilde k) hSHat
    hSt_sym hk_close hk_ball
  have hV_t : (μtilde k, Mtilde k) ∈ secondMomentBall ρ μHat SHat := by
    rw [mem_secondMomentBall_iff]
    refine ⟨?_, by simpa [Stilde] using hmeanCov_t⟩
    rw [show Mtilde k = Stilde k + Matrix.of fun i j ↦ μtilde k i * μtilde k j by
      dsimp [Stilde]; abel]
    exact (mem_meanCovBall_iff.mp hmeanCov_t).1.add (outer_posSemidef (μtilde k))
  let Q' := ENNReal.ofReal (1 - θ) • Qk + ENNReal.ofReal θ • Q₁
  have hQ'_M2 : Q' ∈ M2 n := by
    have _ := hQ₁_mem.1.1
    refine ⟨⟨by rw [FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply, measure_univ,
        measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hθ_lt1.le) hθ_pos.le, sub_add_cancel,
        ENNReal.ofReal_one]⟩,
      (hQk_M2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hQ₁_mem.1.2.smul_measure ENNReal.ofReal_ne_top)⟩
  have hQ'_mean : ∫ ξ, ξ ∂Q' = (1 - θ) • μ + θ • μtilde k := by
    have _ := hQ₁_mem.1.1
    change ∫ x, id x ∂(ENNReal.ofReal (1 - θ) • Qk + ENNReal.ofReal θ • Q₁) = _
    rw [integral_add_measure (hQk_M2.2.integrable one_le_two |>.smul_measure ENNReal.ofReal_ne_top)
      (hQ₁_mem.1.2.integrable one_le_two |>.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_lt1.le), ENNReal.toReal_ofReal hθ_pos.le]
    dsimp only [id]; rw [hQk_mean, integral_id_multivariateGaussian]
    ext i; simp only [μtilde, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hne := hθ_pos.ne'; field_simp; ring
  have hcov1 : momentMat Q₁ = M₁ := by
    ext i j
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i j)
      (momentMat_sub_eq_covMatrix hQ₁_mem.1)
    rw [Matrix.sub_apply, Matrix.of_apply, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian μHat hS₁_psd] at hij
    simp only [M₁, Matrix.add_apply, Matrix.of_apply]; linarith
  have hQ'_mom : momentMat Q' = (1 - θ) • M' + θ • Mtilde k := by
    ext a b; have _ := hQ₁_mem.1.1
    have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X a b) hQk_mom
    have h2 := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X a b) hcov1
    rw [momentMat_apply, Matrix.of_apply] at h1
    rw [momentMat_apply] at h2
    rw [momentMat_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    dsimp only [Q']
    rw [integral_add_measure ((integrable_coord_mul hQk_M2 a b).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_coord_mul hQ₁_mem.1 a b).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_lt1.le), ENNReal.toReal_ofReal hθ_pos.le,
      smul_eq_mul, smul_eq_mul, h1, h2]
    dsimp only [Mtilde]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    have hne := hθ_pos.ne'; field_simp; ring
  have hQ'_G : Q' ∈ G := by
    have hV : (∫ ξ, ξ ∂Q', momentMat Q') ∈ secondMomentBall ρ μHat SHat := by
      rw [hQ'_mean, hQ'_mom]
      exact convex_secondMomentBall hρ.le μHat hSHat hpV hV_t (sub_nonneg.mpr hθ_lt1.le)
        hθ_pos.le (by ring)
    have hV2 : (∫ ξ, ξ ∂Q', momentMat Q' - Matrix.of fun i j ↦ (∫ x, x ∂Q') i * (∫ x, x ∂Q') j) ∈
        meanCovBall ρ μHat SHat := by
      rw [mem_secondMomentBall_iff] at hV; exact hV.2
    rw [momentMat_sub_eq_covMatrix hQ'_M2] at hV2
    exact ⟨hQ'_M2, hV2⟩
  have hQ'_exp : supVal < ∫ ξ, ℓ ξ ∂Q' := by
    rw [integral_add_measure ((integrable_dirac_sum_nonneg w ξk ℓ _).smul_measure
        ENNReal.ofReal_ne_top) ((hInt Q₁ hQ₁_mem).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_lt1.le), ENNReal.toReal_ofReal hθ_pos.le,
      smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hQk_exp (sub_nonneg.mpr hθ_lt1.le)]
  linarith [le_csSup hbdd ⟨Q', hQ'_G, rfl⟩]

private lemma prod3_strongDual_repr
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ) × ℝ))
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hq : ∀ i, q i = f (EuclideanSpace.basisFun (Fin n) ℝ i, 0, 0))
    (hA : ∀ i j, A j i = f (0, (fun a b ↦ (Matrix.single i j (1 : ℝ)) a b), 0))
    (hα : α = f (0, 0, 1)) (μ : EuclideanSpace ℝ (Fin n))
    {M : Matrix (Fin n) (Fin n) ℝ} (hMsym : M.IsSymm) (r : ℝ) :
    f (μ, (M : Fin n → Fin n → ℝ), r) =
      ⟪q, μ⟫ + (((1 / 2 : ℝ) • (A + Aᵀ)) * M).trace + α * r := by
  have hdec : (μ, (fun a b ↦ M a b), r) =
      (∑ i : Fin n, μ i • (EuclideanSpace.basisFun (Fin n) ℝ i,
        (0 : Fin n → Fin n → ℝ), (0 : ℝ))) +
      (∑ i : Fin n, ∑ j : Fin n, M i j • ((0 : EuclideanSpace ℝ (Fin n)),
        (fun a b ↦ (Matrix.single i j (1 : ℝ)) a b : Fin n → Fin n → ℝ), (0 : ℝ))) +
      r • ((0 : EuclideanSpace ℝ (Fin n)), (0 : Fin n → Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j
      have hsum_apply : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n)),
          (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih => simp [has, ih]
      have h1 : (∑ i : Fin n, μ i • (EuclideanSpace.basisFun (Fin n) ℝ i,
          (0 : Fin n → Fin n → ℝ), (0 : ℝ))).1 =
          ∑ i : Fin n, μ i • EuclideanSpace.basisFun (Fin n) ℝ i := by
        rw [Prod.fst_sum]; rfl
      have h2 : (∑ i : Fin n, ∑ k : Fin n, M i k • ((0 : EuclideanSpace ℝ (Fin n)),
          (fun a b ↦ (Matrix.single i k (1 : ℝ)) a b : Fin n → Fin n → ℝ), (0 : ℝ))).1 = 0 := by
        rw [Prod.fst_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Prod.fst_sum]
          exact Finset.sum_eq_zero fun k _ ↦ smul_zero (M i k)
      have h3 : (r • ((0 : EuclideanSpace ℝ (Fin n)), (0 : Fin n → Fin n → ℝ), (1 : ℝ))).1 = 0 :=
        smul_zero r
      rw [Prod.fst_add, Prod.fst_add, h1, h2, h3, add_zero, add_zero, hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · ext a b
      have h1 : (∑ i : Fin n, μ i • (EuclideanSpace.basisFun (Fin n) ℝ i,
          (0 : Fin n → Fin n → ℝ), (0 : ℝ))).2.1 = 0 := by
        rw [Prod.snd_sum, Prod.fst_sum]
        exact Finset.sum_eq_zero fun i _ ↦ smul_zero (μ i)
      have h2 : (∑ i : Fin n, ∑ k : Fin n, M i k • ((0 : EuclideanSpace ℝ (Fin n)),
          (fun a b ↦ (Matrix.single i k (1 : ℝ)) a b : Fin n → Fin n → ℝ), (0 : ℝ))).2.1 =
          ∑ i : Fin n, ∑ k : Fin n, M i k •
            (fun a b ↦ (Matrix.single i k (1 : ℝ)) a b : Fin n → Fin n → ℝ) := by
        rw [Prod.snd_sum, Prod.fst_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Prod.snd_sum, Prod.fst_sum]; rfl
      have h3 : (r • ((0 : EuclideanSpace ℝ (Fin n)), (0 : Fin n → Fin n → ℝ), (1 : ℝ))).2.1 =
          0 := smul_zero r
      rw [Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.fst_add, h1, h2, h3, zero_add, add_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
        mul_one, mul_zero, ite_and]
      rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp
    · have h1 : (∑ i : Fin n, μ i • (EuclideanSpace.basisFun (Fin n) ℝ i,
          (0 : Fin n → Fin n → ℝ), (0 : ℝ))).2.2 = 0 := by
        rw [Prod.snd_sum, Prod.snd_sum]
        exact Finset.sum_eq_zero fun i _ ↦ smul_zero (μ i)
      have h2 : (∑ i : Fin n, ∑ k : Fin n, M i k • ((0 : EuclideanSpace ℝ (Fin n)),
          (fun a b ↦ (Matrix.single i k (1 : ℝ)) a b : Fin n → Fin n → ℝ), (0 : ℝ))).2.2 = 0 := by
        rw [Prod.snd_sum, Prod.snd_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Prod.snd_sum, Prod.snd_sum]
          exact Finset.sum_eq_zero fun k _ ↦ smul_zero (M i k)
      have h3 : (r • ((0 : EuclideanSpace ℝ (Fin n)), (0 : Fin n → Fin n → ℝ), (1 : ℝ))).2.2 =
          r := by
        change r * 1 = r; exact mul_one r
      rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_add, h1, h2, h3, zero_add, zero_add]
  have hf0 : f (μ, (M : Fin n → Fin n → ℝ), r) = f (μ, (fun a b ↦ M a b), r) := rfl
  rw [hf0, hdec, map_add, map_add, map_sum]; simp_rw [map_sum, map_smul, smul_eq_mul]
  have h1 : ∑ i : Fin n, μ i * f (EuclideanSpace.basisFun (Fin n) ℝ i, 0, 0) = ⟪q, μ⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i, mul_comm]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, M i j *
      f (0, (fun a b ↦ (Matrix.single i j (1 : ℝ)) a b), 0) =
      (((1 / 2 : ℝ) • (A + Aᵀ)) * M).trace := by
    have hAM : ∑ i : Fin n, ∑ j : Fin n, M i j * A j i = (A * M).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hAtM : (Aᵀ * M).trace = (A * M).trace := by
      rw [← Matrix.trace_transpose (Aᵀ * M), Matrix.transpose_mul, Matrix.transpose_transpose,
        hMsym.eq, Matrix.trace_mul_comm]
    simp_rw [← hA]; rw [hAM]
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, hAtM]; ring
  rw [h1, h2, ← hα, mul_comm r α]

/-- **Theorem 6 (`theorem:WC-exp`) — Worst-case expectation over Gelbrich ambiguity sets**:
for every measurable loss function `ℓ : ℝ^n → ℝ` that is integrable over `G_ρ(μHat, SHat)` and
admits at least one quadratic upper majorant `(y₀, y, Y) ∈ ellUpperDualSet ℓ`,
the worst-case expectation `sup_{Q ∈ G_ρ} E_Q[ℓ(ξ)]` equals the dual SDP value
(`arxiv.tex:867–881`). -/
theorem worstCaseExpectation_gelbrich_eq_sInf_sdp
    {ρ : ℝ} (hρ : 0 < ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable ℓ)
    (hInt : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat, Integrable ℓ Q)
    (hY_ne : (ellUpperDualSet ℓ).Nonempty) :
    sSup ((fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
        (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧ (y₀, y, Y) ∈ ellUpperDualSet ℓ ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  rw [← expDualSet_def]
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let DualSet := expDualSet ρ μHat SHat ℓ
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hweak_all : ∀ val ∈ DualSet, ∀ Q ∈ G, ∫ ξ, ℓ ξ ∂Q ≤ val := by
    intro _ hv Q hQ
    rcases mem_expDualSet_iff.mp hv with ⟨γ, z, y₀, y, Y, Z, hγ, _, _, hy_mem, hblkZ, hblkz, rfl⟩
    exact weak_duality_expectation hρ.le μHat hSHat hQ (hInt Q hQ) hγ hy_mem hblkZ hblkz
  by_cases hn : n = 0
  · subst hn
    have hconst (Q : Measure (EuclideanSpace ℝ (Fin 0))) (hQ : Q ∈ G) : ∫ ξ, ℓ ξ ∂Q = ℓ 0 := by
      have _ := hQ.1.1
      rw [show ℓ = fun _ ↦ ℓ 0 from funext fun ξ ↦ congrArg ℓ (Subsingleton.elim ξ 0),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have himg : (fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' G = {ℓ 0} := by
      ext r; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hr⟩ ↦ hr ▸ hconst Q hQ,
        fun hr ↦ ⟨hG_ne.some, hG_ne.some_mem, hr ▸ hconst _ hG_ne.some_mem⟩⟩
    have hdual_mem : ℓ 0 ∈ DualSet := by
      refine mem_expDualSet_iff.mpr ⟨0, 0, ℓ 0, 0, 0, 0, le_rfl, le_rfl, Matrix.PosSemidef.zero,
        ⟨Matrix.isSymm_zero, fun ξ ↦ by simp [Subsingleton.elim ξ 0]⟩, ?_, ?_,
        by simp [Subsingleton.elim μHat 0]⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨by ext (i | i) (j | j) <;> exact Fin.elim0 i,
          fun x ↦ by rw [show x = 0 from funext fun k ↦ k.elim Fin.elim0 Fin.elim0]; simp⟩
      · exact homogQuadMatrix_posSemidef_iff.mpr
          ⟨(Matrix.isSymm_one.smul 0).sub Matrix.isSymm_zero,
            fun ξ ↦ by simp [Subsingleton.elim ξ 0]⟩
    have hweak (val) (hv : val ∈ DualSet) : ℓ 0 ≤ val :=
      (hconst _ hG_ne.some_mem) ▸ hweak_all val hv _ hG_ne.some_mem
    rw [himg, csSup_singleton]
    exact le_antisymm (le_csInf ⟨ℓ 0, hdual_mem⟩ hweak) (csInf_le ⟨ℓ 0, hweak⟩ hdual_mem)
  have : NeZero n := ⟨hn⟩
  have hDual_ne : DualSet.Nonempty := by
    obtain ⟨⟨y₀b, yb, Yb⟩, hyb⟩ := hY_ne
    exact ⟨_, (dual_from_supportFunV hρ μHat hSHat y₀b yb Yb hyb
      (y₀b + supportFunV ρ μHat SHat ((2 : ℝ) • yb) Yb + 1) (by linarith)).choose_spec.1⟩
  have hG_bdd : BddAbove ((fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' G) :=
    ⟨hDual_ne.some, by rintro _ ⟨Q, hQ, rfl⟩; exact hweak_all _ hDual_ne.some_mem Q hQ⟩
  set supVal := sSup ((fun Q ↦ ∫ ξ, ℓ ξ ∂Q) '' G)
  have hDual_bdd : BddBelow DualSet := ⟨supVal, fun val hval ↦
    csSup_le (hG_ne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hweak_all val hval Q hQ)⟩
  refine le_antisymm (le_csInf hDual_ne fun val hval ↦
      csSup_le (hG_ne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hweak_all val hval Q hQ))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set t₀ : ℝ := supVal + ε
  let E := EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ) × ℝ
  let K : Set E := (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
    (p.1, (p.2 : Fin n → Fin n → ℝ), t₀)) '' secondMomentBall ρ μHat SHat
  let S₀ : Set E := {p : E | ∃ ξ : EuclideanSpace ℝ (Fin n),
    p.1 = ξ ∧ p.2.1 = (fun i j ↦ ξ i * ξ j) ∧ p.2.2 ≤ ℓ ξ}
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, convex_secondMomentBall hρ.le μHat hSHat hp₁ hp₂ ha hb hab,
      Prod.ext rfl (Prod.ext (by ext i j; rfl) ?_)⟩
    change t₀ = a * t₀ + b * t₀
    rw [← add_mul, hab, one_mul]
  have hK_comp : IsCompact K := (isCompact_secondMomentBall hρ.le μHat hSHat).image
    (Continuous.prodMk continuous_fst (Continuous.prodMk (continuous_pi fun _ ↦
      continuous_pi fun _ ↦ (continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
      continuous_const))
  obtain ⟨f, u, v, hfK, huv, hfC⟩ := geometric_hahn_banach_compact_closed hK_conv hK_comp
    (convex_convexHull ℝ S₀).closure isClosed_closure
    (disjoint_secondMomentBall_closure_convexHull hρ μHat hSHat hInt hG_bdd (by linarith))
  let q : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ f (EuclideanSpace.basisFun (Fin n) ℝ i, 0, 0)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i ↦
    f ((0 : EuclideanSpace ℝ (Fin n)), (fun a b ↦ (Matrix.single i j (1 : ℝ)) a b), (0 : ℝ))
  let Y : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  let α : ℝ := f (0, 0, 1)
  have hY_sym : Y.IsSymm := by ext i j; simp [Y, A, Matrix.transpose_apply]; ring
  have hf_repr (μ : EuclideanSpace ℝ (Fin n)) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
      (r : ℝ) : f (μ, (M : Fin n → Fin n → ℝ), r) = ⟪q, μ⟫ + (Y * M).trace + α * r :=
    prod3_strongDual_repr f q A α (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl μ hM r
  have hα_le : α ≤ 0 := by
    by_contra! hα_pos
    let r : ℝ := min (ℓ 0) ((v - 1) / α)
    have hmem0 : ((0, (0 : Fin n → Fin n → ℝ), r) : E) ∈ S₀ :=
      ⟨0, rfl, by ext; simp, min_le_left _ _⟩
    have hlt := hfC _ (subset_closure (subset_convexHull ℝ S₀ hmem0))
    have hfeq : f (0, (0 : Fin n → Fin n → ℝ), r) = α * r := by
      have h := hf_repr 0 Matrix.isSymm_zero r
      rw [inner_zero_right, Matrix.mul_zero, Matrix.trace_zero, add_zero, zero_add] at h
      exact h
    have hle_v : α * r ≤ v - 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right (ℓ 0) ((v - 1) / α)) hα_pos.le).trans_eq
        (mul_div_cancel₀ _ hα_pos.ne')
    rw [hfeq] at hlt; linarith
  have hS₀_ineq (ξ : EuclideanSpace ℝ (Fin n)) :
      v < ⟪q, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫ + α * ℓ ξ := by
    have hmemξ : ((ξ, (fun i j ↦ ξ i * ξ j), ℓ ξ) : E) ∈ S₀ := ⟨ξ, rfl, rfl, le_rfl⟩
    have hlt : v < f (ξ, (fun i j ↦ ξ i * ξ j), ℓ ξ) :=
      hfC _ (subset_closure (subset_convexHull ℝ S₀ hmemξ))
    have hrepr : f (ξ, (fun i j ↦ ξ i * ξ j), ℓ ξ) =
        ⟪q, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫ + α * ℓ ξ := by
      have h := hf_repr ξ (Matrix.isHermitian_iff_isSymm.mp (outer_posSemidef ξ).isHermitian) (ℓ ξ)
      rw [trace_mul_outer hY_sym ξ] at h
      exact h
    rw [hrepr] at hlt; exact hlt
  have hK_ineq (p) (hp : p ∈ secondMomentBall ρ μHat SHat) :
      ⟪q, p.1⟫ + (Y * p.2).trace + α * t₀ < u := by
    have hlt := hfK _ ⟨p, hp, rfl⟩
    rwa [hf_repr p.1 (secondMomentBall_isSymm hp) t₀] at hlt
  rcases hα_le.lt_or_eq with hα_neg | hα_zero
  · set c : ℝ := -α
    have hc_pos : 0 < c := by linarith
    let y₀ : ℝ := -v / c
    let y : EuclideanSpace ℝ (Fin n) := (1 / (2 * c)) • q
    let Y' : Matrix (Fin n) (Fin n) ℝ := (1 / c) • Y
    have hy_mem : (y₀, y, Y') ∈ ellUpperDualSet ℓ := by
      refine ⟨hY_sym.smul (1 / c), fun ξ ↦ ?_⟩
      have hdiv : ℓ ξ ≤ (-v + ⟪q, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) / c :=
        (le_div_iff₀ hc_pos).mpr (by dsimp [c]; linarith [hS₀_ineq ξ])
      have hY' : Y'.toEuclideanLin ξ = (1 / c) • Y.toEuclideanLin ξ := by
        ext i; simp [Y', Matrix.toLpLin_apply]
      have hne := hc_pos.ne'
      rwa [show (-v + ⟪q, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) / c =
          y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y'.toEuclideanLin ξ⟫ by
        rw [hY']; simp only [y₀, y, inner_smul_left, inner_smul_right, conj_trivial]; field_simp]
        at hdiv
    have hsup_lt : y₀ + supportFunV ρ μHat SHat ((2 : ℝ) • y) Y' < t₀ := by
      obtain ⟨p, hp, hmax⟩ := exists_maximizer_supportFunV hρ.le μHat hSHat ((2 : ℝ) • y) Y'
      have h2y : (2 : ℝ) • y = (1 / c) • q := by dsimp [y]; rw [smul_smul]; congr 1; field_simp
      have hne := hc_pos.ne'
      have hid : y₀ + (⟪(2 : ℝ) • y, p.1⟫ + (Y' * p.2).trace) =
          (⟪q, p.1⟫ + (Y * p.2).trace - v) / c := by
        rw [h2y]; simp only [y₀, Y', inner_smul_left, conj_trivial, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]; field_simp; ring
      rw [← hmax, hid, div_lt_iff₀ hc_pos]; dsimp [c] at *; linarith [hK_ineq p hp]
    obtain ⟨val, hval_mem, hval_lt⟩ := dual_from_supportFunV hρ μHat hSHat y₀ y Y' hy_mem t₀ hsup_lt
    exact (csInf_le hDual_bdd hval_mem).trans hval_lt.le
  · rw [hα_zero] at hS₀_ineq hK_ineq; simp only [zero_mul, add_zero] at hS₀_ineq hK_ineq
    obtain ⟨⟨y₀b, yb, Yb⟩, hyb⟩ := hY_ne
    let Mb : ℝ := y₀b + supportFunV ρ μHat SHat ((2 : ℝ) • yb) Yb
    have hsep_sup : -v + supportFunV ρ μHat SHat q Y ≤ u - v := by
      obtain ⟨p, hp, hmax⟩ := exists_maximizer_supportFunV hρ.le μHat hSHat q Y
      rw [← hmax]; linarith [hK_ineq p hp]
    let gap : ℝ := -(-v + supportFunV ρ μHat SHat q Y)
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let s : ℝ := max 0 ((Mb - t₀ + 1) / gap)
    have hs_nn : 0 ≤ s := le_max_left _ _
    let y₀ : ℝ := y₀b + s * (-v)
    let y : EuclideanSpace ℝ (Fin n) := yb + (s / 2) • q
    let Y' : Matrix (Fin n) (Fin n) ℝ := Yb + s • Y
    have hyb' := mem_ellUpperDualSet_iff.mp hyb
    have hy_mem : (y₀, y, Y') ∈ ellUpperDualSet ℓ := by
      refine ⟨hyb'.1.add (hY_sym.smul s), fun ξ ↦ ?_⟩
      have h3 : 0 ≤ s * (-v + ⟪q, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) :=
        mul_nonneg hs_nn (by linarith [hS₀_ineq ξ])
      have hY' : Y'.toEuclideanLin ξ = Yb.toEuclideanLin ξ + s • Y.toEuclideanLin ξ := by
        ext i; simp [Y', Matrix.toLpLin_apply]
      have hid : y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y'.toEuclideanLin ξ⟫ =
          (y₀b + 2 * ⟪yb, ξ⟫ + ⟪ξ, Yb.toEuclideanLin ξ⟫) +
            s * (-v + ⟪q, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) := by
        rw [hY']; simp only [y₀, y, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, conj_trivial]; ring
      linarith [hyb'.2 ξ]
    have hsup_lt : y₀ + supportFunV ρ μHat SHat ((2 : ℝ) • y) Y' < t₀ := by
      obtain ⟨p, hp, hmax⟩ := exists_maximizer_supportFunV hρ.le μHat hSHat ((2 : ℝ) • y) Y'
      have h1 : y₀b + (⟪(2 : ℝ) • yb, p.1⟫ + (Yb * p.2).trace) ≤ Mb := by
        dsimp [Mb]; linarith [le_supportFunV_of_mem hρ.le hSHat hp ((2 : ℝ) • yb) Yb]
      have h2 : -v + (⟪q, p.1⟫ + (Y * p.2).trace) ≤ -gap := by
        dsimp [gap]; linarith [le_supportFunV_of_mem hρ.le hSHat hp q Y]
      have hid : y₀ + (⟪(2 : ℝ) • y, p.1⟫ + (Y' * p.2).trace) =
          (y₀b + (⟪(2 : ℝ) • yb, p.1⟫ + (Yb * p.2).trace)) +
            s * (-v + (⟪q, p.1⟫ + (Y * p.2).trace)) := by
        simp only [y₀, y, Y', smul_add, smul_smul, Matrix.add_mul, Matrix.smul_mul,
          Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, inner_add_left, inner_smul_left,
          conj_trivial]; ring
      have hs_gap : Mb - s * gap ≤ t₀ - 1 := by
        linarith [(div_le_iff₀ hgap_pos).mp (le_max_right 0 ((Mb - t₀ + 1) / gap))]
      rw [← hmax, hid]; nlinarith
    obtain ⟨val, hval_mem, hval_lt⟩ := dual_from_supportFunV hρ μHat hSHat y₀ y Y' hy_mem t₀ hsup_lt
    exact (csInf_le hDual_bdd hval_mem).trans hval_lt.le

end WorstCaseExpectation

end Papers.arxiv_2112_09959

end
