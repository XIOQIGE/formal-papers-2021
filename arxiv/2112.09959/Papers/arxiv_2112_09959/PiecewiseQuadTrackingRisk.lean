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

/-!
# Piecewise Quadratic Gelbrich Expectations and Index-Tracking Risk SDPs (Corollary 6, Theorem 11)

Formalization of Section 5.3 (`sec:indextracking`, Theorem 11, `arxiv.tex:974–1020`) and Appendix D
Corollary 6 (`corollary:WC-pq`, `arxiv.tex:2340–2366`) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `piecewiseQuadLoss`: pointwise maximum of `J ≥ 1` quadratic forms
  `ℓ(ξ) = max_{j : Fin J} (⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j)`.
- `piecewiseQuadExpectation_gelbrich_eq_sInf_sdp`: **Corollary 6 (`corollary:WC-pq`)**.
- `trackingErrorL1_gelbrich_eq_sInf_sdp`: **Theorem 11 (i) (`theorem:tracking`, `p = 1`)**.
- `trackingErrorL2_gelbrich_eq_sInf_sdp`: **Theorem 11 (ii) (`theorem:tracking`, `p = 2`)**.

## Source correspondence

- `corollary:WC-pq` (`arxiv.tex:2342–2366`): `piecewiseQuadLoss`,
  `piecewiseQuadExpectation_gelbrich_eq_sInf_sdp`.
- `theorem:tracking` (`arxiv.tex:980–1018`): `trackingErrorL1_gelbrich_eq_sInf_sdp`,
  `trackingErrorL2_gelbrich_eq_sInf_sdp`.

## Formalization Notes

None. Note that `0 < ρ` is a standing assumption in Section 5 (`arxiv.tex:868, 2344`), and
`[NeZero J]` reflects the index range `j = 1, …, J` (`J ≥ 1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section PiecewiseQuadraticAndTracking

/-- Piecewise quadratic loss function
`ℓ(ξ) = max_{j : Fin J} (⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j)`
(`corollary:WC-pq`, `arxiv.tex:2343`). -/
@[expose]
def piecewiseQuadLoss {J n : ℕ} [NeZero J]
    (Q : Fin J → Matrix (Fin n) (Fin n) ℝ) (q : Fin J → EuclideanSpace ℝ (Fin n))
    (q₀ : Fin J → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin J ↦
    ⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j

/-- Definitional expansion of `piecewiseQuadLoss`. -/
lemma piecewiseQuadLoss_def {J n : ℕ} [NeZero J]
    (Q : Fin J → Matrix (Fin n) (Fin n) ℝ) (q : Fin J → EuclideanSpace ℝ (Fin n))
    (q₀ : Fin J → ℝ) :
    piecewiseQuadLoss Q q q₀ = fun ξ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin J ↦
        ⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j :=
  rfl

/-- Pointwise evaluation of `piecewiseQuadLoss`. -/
@[simp, grind =]
lemma piecewiseQuadLoss_apply {J n : ℕ} [NeZero J]
    (Q : Fin J → Matrix (Fin n) (Fin n) ℝ) (q : Fin J → EuclideanSpace ℝ (Fin n))
    (q₀ : Fin J → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    piecewiseQuadLoss Q q q₀ ξ =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin J ↦
        ⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j :=
  rfl

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    simp only [Finset.sup'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma continuous_piecewiseQuadLoss {J n : ℕ} [NeZero J]
    (Q : Fin J → Matrix (Fin n) (Fin n) ℝ) (q : Fin J → EuclideanSpace ℝ (Fin n))
    (q₀ : Fin J → ℝ) : Continuous (piecewiseQuadLoss Q q q₀) := by
  simp only [piecewiseQuadLoss_def]
  exact continuous_finset_sup' Finset.univ_nonempty fun j _ ↦ by fun_prop

private lemma exists_abs_piecewiseQuadLoss_le {J n : ℕ} [NeZero J]
    (Q : Fin J → Matrix (Fin n) (Fin n) ℝ) (q : Fin J → EuclideanSpace ℝ (Fin n))
    (q₀ : Fin J → ℝ) :
    ∃ C₁ C₂ : ℝ, ∀ ξ, |piecewiseQuadLoss Q q q₀ ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := by
  let L : Fin J → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (Q j).toEuclideanLin.toContinuousLinearMap
  let C₁ : ℝ := ∑ j : Fin J, (|q₀ j| + ‖q j‖ ^ 2)
  let C₂ : ℝ := ∑ j : Fin J, (1 + ‖L j‖)
  refine ⟨C₁, C₂, fun ξ ↦ ?_⟩
  have hterm (j : Fin J) :
      |⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := by
    have h1 : |2 * ⟪q j, ξ⟫| ≤ ‖q j‖ ^ 2 + ‖ξ‖ ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos]
      nlinarith [abs_real_inner_le_norm (q j) ξ, sq_nonneg (‖q j‖ - ‖ξ‖)]
    have h2 : |⟪ξ, (Q j).toEuclideanLin ξ⟫| ≤ ‖L j‖ * ‖ξ‖ ^ 2 :=
      (abs_real_inner_le_norm ξ _).trans
        ((mul_le_mul_of_nonneg_left ((L j).le_opNorm ξ) (norm_nonneg ξ)).trans_eq (by ring))
    have hsum1 : |q₀ j| + ‖q j‖ ^ 2 ≤ C₁ :=
      Finset.single_le_sum (f := fun k : Fin J ↦ |q₀ k| + ‖q k‖ ^ 2) (fun k _ ↦ by positivity)
        (Finset.mem_univ j)
    have hsum2 : 1 + ‖L j‖ ≤ C₂ :=
      Finset.single_le_sum (f := fun k : Fin J ↦ 1 + ‖L k‖) (fun k _ ↦ by positivity)
        (Finset.mem_univ j)
    have hsq := mul_le_mul_of_nonneg_right hsum2 (sq_nonneg ‖ξ‖)
    have htri1 := abs_add_le (⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫) (q₀ j)
    have htri2 := abs_add_le ⟪ξ, (Q j).toEuclideanLin ξ⟫ (2 * ⟪q j, ξ⟫)
    nlinarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h0 := hterm 0
    have hsup := Finset.le_sup' (fun j : Fin J ↦ ⟪ξ, (Q j).toEuclideanLin ξ⟫ + 2 * ⟪q j, ξ⟫ + q₀ j)
      (Finset.mem_univ (0 : Fin J))
    rw [piecewiseQuadLoss_apply]
    linarith [(abs_le.mp h0).1]
  · rw [piecewiseQuadLoss_apply]
    exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (le_abs_self _).trans (hterm j)

private lemma ellUpperDualSet_piecewiseQuadLoss_iff {J n : ℕ} [NeZero J]
    {Q : Fin J → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ j, (Q j).IsSymm)
    (q : Fin J → EuclideanSpace ℝ (Fin n)) (q₀ : Fin J → ℝ)
    {y₀ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {Y : Matrix (Fin n) (Fin n) ℝ} :
    (y₀, y, Y) ∈ ellUpperDualSet (piecewiseQuadLoss Q q q₀) ↔
      Y.IsSymm ∧
        ∀ j : Fin J, (Matrix.homogQuadMatrix (Y - Q j) (y - q j).ofLp (y₀ - q₀ j)).PosSemidef := by
  rw [mem_ellUpperDualSet_iff]
  refine and_congr_right fun hY_symm ↦ ?_
  have hin (j : Fin J) (ξ : EuclideanSpace ℝ (Fin n)) :
      (Y - Q j).toEuclideanLin ξ = Y.toEuclideanLin ξ - (Q j).toEuclideanLin ξ := by
    ext i; simp [Matrix.toLpLin_apply]
  constructor
  · intro hle j
    rw [homogQuadMatrix_posSemidef_iff]
    refine ⟨hY_symm.sub (hQ j), fun ξ ↦ ?_⟩
    have hξ := (Finset.le_sup' (fun k : Fin J ↦
      ⟪ξ, (Q k).toEuclideanLin ξ⟫ + 2 * ⟪q k, ξ⟫ + q₀ k) (Finset.mem_univ j)).trans (hle ξ)
    rw [hin j ξ, inner_sub_left, inner_sub_right]
    linarith
  · intro hpsd ξ
    rw [piecewiseQuadLoss_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hξ := (homogQuadMatrix_posSemidef_iff.mp (hpsd j)).2 ξ
    rw [hin j ξ, inner_sub_left, inner_sub_right] at hξ
    linarith

/-- **Corollary 6 (`corollary:WC-pq`) — Worst-case expectation of a piecewise quadratic loss**:
for `ℓ(ξ) = max_{j : Fin J} (⟪ξ, Q_j ξ⟫ + 2 ⟪q_j, ξ⟫ + q_j^0)` with `Q_j ∈ S^n`, `0 < ρ`, and
`SHat ∈ S_+^n`, `sup_{P ∈ G_ρ(μHat, SHat)} E_P[ℓ(ξ)]` equals the semidefinite program in
`arxiv.tex:2346–2354`. -/
theorem piecewiseQuadExpectation_gelbrich_eq_sInf_sdp {J n : ℕ} [NeZero J] {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (Q : Fin J → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ j, (Q j).IsSymm)
    (q : Fin J → EuclideanSpace ℝ (Fin n)) (q₀ : Fin J → ℝ) :
    sSup ((fun P ↦ ∫ ξ, piecewiseQuadLoss Q q q₀ ξ ∂P) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
        (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Y.IsSymm ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (∀ j : Fin J,
            (Matrix.homogQuadMatrix (Y - Q j) (y - q j).ofLp (y₀ - q₀ j)).PosSemidef) ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  let ℓ := piecewiseQuadLoss Q q q₀
  have hℓ_meas : Measurable ℓ := (continuous_piecewiseQuadLoss Q q q₀).measurable
  obtain ⟨C₁, C₂, hbd⟩ := exists_abs_piecewiseQuadLoss_le Q q q₀
  have hInt : ∀ P ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat, Integrable ℓ P :=
    fun P hP ↦ integrable_of_abs_le_quad hP.1 hℓ_meas hbd
  have hY_ne : (ellUpperDualSet ℓ).Nonempty := ⟨(C₁, 0, C₂ • 1), Matrix.isSymm_one.smul C₂,
    fun ξ ↦ by
      have hsmul : (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin ξ = C₂ • ξ := by
        ext i; simp
      rw [hsmul, inner_zero_left, inner_smul_right, real_inner_self_eq_norm_sq, mul_zero, add_zero]
      exact (le_abs_self _).trans (hbd ξ)⟩
  rw [worstCaseExpectation_gelbrich_eq_sInf_sdp hρ μHat hSHat hℓ_meas hInt hY_ne]
  congr 1; ext val; simp only [mem_ofPred_eq]
  refine exists_congr fun γ ↦ exists_congr fun z ↦ exists_congr fun y₀ ↦ exists_congr fun y ↦
    exists_congr fun Y ↦ exists_congr fun Z ↦ ?_
  rw [ellUpperDualSet_piecewiseQuadLoss_iff hQ q q₀]
  tauto

private lemma abs_inner_eq_piecewiseQuadLoss {n : ℕ} (w ξ : EuclideanSpace ℝ (Fin n)) :
    |⟪w, ξ⟫| = piecewiseQuadLoss (fun _ : Fin 2 ↦ (0 : Matrix (Fin n) (Fin n) ℝ))
      (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) • w else -(1 / 2 : ℝ) • w)
      (fun _ : Fin 2 ↦ (0 : ℝ)) ξ := by
  rw [piecewiseQuadLoss_apply]
  have h0lin : ⟪ξ, (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ξ⟫ = 0 := by simp
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
      ⟪ξ, (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ξ⟫ +
        2 * ⟪if j = 0 then (1 / 2 : ℝ) • w else -(1 / 2 : ℝ) • w, ξ⟫ + 0) =
      max ⟪w, ξ⟫ (-⟪w, ξ⟫) := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
    · rw [h0lin, zero_add, add_zero]
      split_ifs
      · rw [inner_smul_left, conj_trivial]
        exact le_trans (by linarith) (le_max_left ⟪w, ξ⟫ (-⟪w, ξ⟫))
      · rw [inner_smul_left, conj_trivial]
        exact le_trans (by linarith) (le_max_right ⟪w, ξ⟫ (-⟪w, ξ⟫))
    · refine max_le ?_ ?_
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
        simp only [h0lin, zero_add, add_zero, ↓reduceIte, inner_smul_left, conj_trivial]
        linarith
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
        simp only [h0lin, zero_add, add_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          inner_smul_left, conj_trivial]
        linarith
  rw [hsup, abs_eq_max_neg]

private lemma trackingL1_sdp_set_eq {n : ℕ} (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ γ ∧ 0 ≤ z ∧ Y.IsSymm ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
        (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
        (∀ j : Fin 2, (Matrix.homogQuadMatrix (Y - 0)
          (y - (if j = 0 then (1 / 2 : ℝ) • w else -(1 / 2 : ℝ) • w)).ofLp
          (y₀ - 0)).PosSemidef) ∧
        val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} =
    {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ γ ∧ 0 ≤ z ∧ Y.PosSemidef ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
        (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
        (Matrix.homogQuadMatrix Y (y - (1 / 2 : ℝ) • w).ofLp y₀).PosSemidef ∧
        (Matrix.homogQuadMatrix Y (y + (1 / 2 : ℝ) • w).ofLp y₀).PosSemidef ∧
        val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  ext val; simp only [mem_ofPred_eq]
  refine exists_congr fun γ ↦ exists_congr fun z ↦ exists_congr fun y₀ ↦ exists_congr fun y ↦
    exists_congr fun Y ↦ exists_congr fun Z ↦ ?_
  constructor
  · rintro ⟨hγ, hz, _, hZ, hblkZ, hblkz, hall, rfl⟩
    have h0 : (Matrix.homogQuadMatrix Y (y - (1 / 2 : ℝ) • w).ofLp y₀).PosSemidef := by
      simpa using hall 0
    have h1 : (Matrix.homogQuadMatrix Y (y + (1 / 2 : ℝ) • w).ofLp y₀).PosSemidef := by
      simpa [sub_neg_eq_add] using hall 1
    exact ⟨hγ, hz, homogQuad_fst_posSemidef h0, hZ, hblkZ, hblkz, h0, h1, rfl⟩
  · rintro ⟨hγ, hz, hY, hZ, hblkZ, hblkz, h0, h1, rfl⟩
    refine ⟨hγ, hz, Matrix.isHermitian_iff_isSymm.mp hY.isHermitian, hZ, hblkZ, hblkz, fun j ↦ ?_,
      rfl⟩
    fin_cases j
    · simpa using h0
    · simpa [sub_neg_eq_add] using h1

/-- **Theorem 11 (i) (`theorem:tracking`, `p = 1`) — Worst-case L1 index tracking error**:
for any `w ∈ ℝ^n`, `0 < ρ`, and `SHat ∈ S_+^n`, `sup_{P ∈ G_ρ(μHat, SHat)} E_P[|⟪w, ξ⟫|]`
equals the tractable semidefinite program in `arxiv.tex:984–997`. -/
theorem trackingErrorL1_gelbrich_eq_sInf_sdp {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun P ↦ ∫ ξ, |⟪w, ξ⟫| ∂P) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
        (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Y.PosSemidef ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix Y (y - (1 / 2 : ℝ) • w).ofLp y₀).PosSemidef ∧
          (Matrix.homogQuadMatrix Y (y + (1 / 2 : ℝ) • w).ofLp y₀).PosSemidef ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |⟪w, ξ⟫|) =
      piecewiseQuadLoss (fun _ : Fin 2 ↦ (0 : Matrix (Fin n) (Fin n) ℝ))
        (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℝ) • w else -(1 / 2 : ℝ) • w)
        (fun _ : Fin 2 ↦ (0 : ℝ)) :=
    funext (abs_inner_eq_piecewiseQuadLoss w)
  rw [heq, piecewiseQuadExpectation_gelbrich_eq_sInf_sdp hρ μHat hSHat _
    (fun _ ↦ Matrix.isSymm_zero)]
  rw [trackingL1_sdp_set_eq]

private lemma outerProd_isSymm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec w.ofLp w.ofLp).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma outerProd_posSemidef {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec w.ofLp w.ofLp).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (outerProd_isSymm w), fun x ↦ ?_⟩
  have hsq : star x ⬝ᵥ (Matrix.vecMulVec w.ofLp w.ofLp) *ᵥ x = (w.ofLp ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

private lemma outerProd_inner_eq_sq {n : ℕ} (w ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin ξ⟫ = |⟪w, ξ⟫| ^ 2 := by
  rw [sq_abs]
  have h1 : ⟪ξ, (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin ξ⟫ =
      (∑ i : Fin n, w.ofLp i * ξ.ofLp i) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ⟪w, ξ⟫ = ∑ i : Fin n, w.ofLp i * ξ.ofLp i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2]

private lemma sq_abs_inner_eq_piecewiseQuadLoss {n : ℕ} (w ξ : EuclideanSpace ℝ (Fin n)) :
    |⟪w, ξ⟫| ^ 2 = piecewiseQuadLoss (fun _ : Fin 1 ↦ Matrix.vecMulVec w.ofLp w.ofLp)
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n))) (fun _ : Fin 1 ↦ (0 : ℝ)) ξ := by
  rw [piecewiseQuadLoss_apply]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦
      ⟪ξ, (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin ξ⟫ +
        2 * ⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫ + 0) =
      |⟪w, ξ⟫| ^ 2 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ ?_) ?_
    · rw [inner_zero_left, mul_zero, add_zero, add_zero, outerProd_inner_eq_sq]
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 1)))
      rw [inner_zero_left, mul_zero, add_zero, add_zero, outerProd_inner_eq_sq]
  exact hsup.symm

private lemma sq_inner_le_quad_of_homogQuadMatrix_posSemidef {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} {w ξ : EuclideanSpace ℝ (Fin n)}
    (hD : (Matrix.homogQuadMatrix D w.ofLp 1).PosSemidef) :
    |⟪w, ξ⟫| ^ 2 ≤ ⟪ξ, D.toEuclideanLin ξ⟫ := by
  have hD_psd : D.PosSemidef := homogQuad_fst_posSemidef hD
  have hquad := (homogQuadMatrix_posSemidef_iff.mp hD).2
  set a : ℝ := ⟪ξ, D.toEuclideanLin ξ⟫
  set b : ℝ := ⟪w, ξ⟫
  have ha_nn : 0 ≤ a := by
    have hdot := hD_psd.dotProduct_mulVec_nonneg ξ.ofLp
    have heq : star ξ.ofLp ⬝ᵥ D *ᵥ ξ.ofLp = a := by
      simp only [a, star_trivial, dotProduct, Matrix.mulVec, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hpoly (t : ℝ) : 0 ≤ a * t ^ 2 + 2 * b * t + 1 := by
    have ht := hquad (t • ξ)
    have hlin : D.toEuclideanLin (t • ξ) = t • D.toEuclideanLin ξ := map_smul _ t ξ
    rw [hlin, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial] at ht
    dsimp only [a, b]; linarith
  rw [sq_abs]
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · rw [ha0, hb0]; norm_num
    · have ht := hpoly (-1 / b)
      rw [ha0, zero_mul, zero_add] at ht
      have hmul : 2 * b * (-1 / b) = -2 := by field_simp [hb0]
      linarith
  · have ha_pos : 0 < a := ha_nn.lt_of_ne' ha0
    have ht := hpoly (-b / a)
    have hid : a * (-b / a) ^ 2 + 2 * b * (-b / a) + 1 = (a - b ^ 2) / a := by
      field_simp [ha_pos.ne']; ring
    rw [hid, div_nonneg_iff] at ht
    rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma trackingL2_sdp_set_eq {n : ℕ} (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ γ ∧ 0 ≤ z ∧ Y.IsSymm ∧ Z.PosSemidef ∧
        (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
        (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
        (∀ _ : Fin 1, (Matrix.homogQuadMatrix (Y - Matrix.vecMulVec w.ofLp w.ofLp)
          (y - (0 : EuclideanSpace ℝ (Fin n))).ofLp (y₀ - 0)).PosSemidef) ∧
        val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} =
    {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
      (Y Z M : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ γ ∧ 0 ≤ z ∧ Y.PosSemidef ∧ Z.PosSemidef ∧ M.PosSemidef ∧
        (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
        (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
        (Matrix.homogQuadMatrix M y.ofLp y₀).PosSemidef ∧
        (Matrix.homogQuadMatrix (Y - M) w.ofLp 1).PosSemidef ∧
        val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec w.ofLp w.ofLp
  ext val; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨γ, z, y₀, y, Y, Z, hγ, hz, _, hZ, hblkZ, hblkz, hall, rfl⟩
    have hYW : (Matrix.homogQuadMatrix (Y - W) y.ofLp y₀).PosSemidef := by
      simpa [W] using hall 0
    have hM_psd : (Y - W).PosSemidef := homogQuad_fst_posSemidef hYW
    have hY_psd : Y.PosSemidef := by
      have hY_eq : (Y - W) + Matrix.vecMulVec w.ofLp w.ofLp = Y := sub_add_cancel Y W
      exact hY_eq ▸ hM_psd.add (outerProd_posSemidef w)
    have hYM_psd : (Matrix.homogQuadMatrix (Y - (Y - W)) w.ofLp 1).PosSemidef := by
      rw [sub_sub_cancel]
      refine homogQuadMatrix_posSemidef_iff.mpr ⟨outerProd_isSymm w, fun ξ ↦ ?_⟩
      rw [outerProd_inner_eq_sq, sq_abs]
      nlinarith [sq_nonneg (1 + ⟪w, ξ⟫)]
    exact ⟨γ, z, y₀, y, Y, Z, Y - W, hγ, hz, hY_psd, hZ, hM_psd, hblkZ, hblkz, hYW, hYM_psd, rfl⟩
  · rintro ⟨γ, z, y₀, y, Y, Z, M, hγ, hz, hY, hZ, _, hblkZ, hblkz, hblkM, hblkYM, rfl⟩
    have hY_symm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY.isHermitian
    have hYW_psd : (Matrix.homogQuadMatrix (Y - W) y.ofLp y₀).PosSemidef := by
      refine homogQuadMatrix_posSemidef_iff.mpr ⟨hY_symm.sub (outerProd_isSymm w), fun ξ ↦ ?_⟩
      have h1 := (homogQuadMatrix_posSemidef_iff.mp hblkM).2 ξ
      have h2 := sq_inner_le_quad_of_homogQuadMatrix_posSemidef hblkYM (ξ := ξ)
      have hYW : (Y - W).toEuclideanLin ξ = Y.toEuclideanLin ξ - W.toEuclideanLin ξ := by
        ext i; simp [Matrix.toLpLin_apply]
      have hYM : (Y - M).toEuclideanLin ξ = Y.toEuclideanLin ξ - M.toEuclideanLin ξ := by
        ext i; simp [Matrix.toLpLin_apply]
      rw [hYW, inner_sub_right, outerProd_inner_eq_sq]
      rw [hYM, inner_sub_right] at h2
      linarith
    refine ⟨γ, z, y₀, y, Y, Z, hγ, hz, hY_symm, hZ, hblkZ, hblkz, fun _ ↦ ?_, rfl⟩
    simpa [W] using hYW_psd

/-- **Theorem 11 (ii) (`theorem:tracking`, `p = 2`) — Worst-case L2 index tracking error**:
for any `w ∈ ℝ^n`, `0 < ρ`, and `SHat ∈ S_+^n`,
`sup_{P ∈ G_ρ(μHat, SHat)} E_P[|⟪w, ξ⟫| ^ 2]` equals the tractable semidefinite program in
`arxiv.tex:1001–1016`. -/
theorem trackingErrorL2_gelbrich_eq_sInf_sdp {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun P ↦ ∫ ξ, |⟪w, ξ⟫| ^ 2 ∂P) '' gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
        (Y Z M : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Y.PosSemidef ∧ Z.PosSemidef ∧ M.PosSemidef ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix M y.ofLp y₀).PosSemidef ∧
          (Matrix.homogQuadMatrix (Y - M) w.ofLp 1).PosSemidef ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ |⟪w, ξ⟫| ^ 2) =
      piecewiseQuadLoss (fun _ : Fin 1 ↦ Matrix.vecMulVec w.ofLp w.ofLp)
        (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n))) (fun _ : Fin 1 ↦ (0 : ℝ)) :=
    funext (sq_abs_inner_eq_piecewiseQuadLoss w)
  rw [heq, piecewiseQuadExpectation_gelbrich_eq_sInf_sdp hρ μHat hSHat _
    (fun _ ↦ outerProd_isSymm w)]
  rw [trackingL2_sdp_set_eq]

end PiecewiseQuadraticAndTracking

end Papers.arxiv_2112_09959

end
