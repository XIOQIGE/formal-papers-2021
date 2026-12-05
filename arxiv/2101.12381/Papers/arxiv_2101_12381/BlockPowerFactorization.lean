module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincar\'e recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.BlockFactorization

/-!
# Power Block Factorization Estimates (`Proposition \ref{prfat}`(b))

Formalization in Lean with standard axioms of the Section 4.1 power-telescoping block
factorization estimates (`Proposition \ref{prfat}`(b)) from Abadi–de Amorim–Gallo
(`arXiv:2101.12381v1`), for both unconditional and conditional measures under $\psi$-mixing and
$\phi$-mixing (including both the general incomplete-grammar bound and the
`secondOrderReturnTime μ A ≤ n + 1` constant-`4` bound).

## Main declarations and source correspondence

- `Proposition \ref{prfat}`(b)-1 ($\psi$): `abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_psi`.
- `Proposition \ref{prfat}`(b)-2 ($\phi$):
  `abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_phi_repaired` (general) and
  `abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_phi` (when `secondOrderReturnTime μ A ≤ n + 1`).
- `Proposition \ref{prfat}`(b)-3 (conditional): `abs_cond_hittingTimeGtReal_mul_sub_pow_le_psi`,
  `abs_cond_hittingTimeGtReal_mul_sub_pow_le_phi_repaired`, and
  `abs_cond_hittingTimeGtReal_mul_sub_pow_le_phi`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Power-telescoping block factorization (`Proposition \ref{prfat}`(b)) -/

section PropositionPrfatB

private lemma hittingTimeGtReal_fNat_le_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] (A : Set (ℕ → α)) (n : ℕ) :
    μ.real (hittingTimeGtReal A ((kacHalfScaleNat μ A : ℕ) : ℝ)) ≤
      μ.real (hittingTimeGtReal A ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ)) :=
  measureReal_hittingTimeGtReal_antitone μ A (by exact_mod_cast Nat.sub_le _ _)

private lemma abs_cond_or_meas_mul_sub_pow_le (f : ℕ → ℝ) (q E R : ℝ)
    (hq0 : 0 ≤ q) (hqR : q ≤ R) (hE0 : 0 ≤ E)
    (hstep : ∀ j, 1 ≤ j → |f (j + 1) - f j * q| ≤ E * R ^ (j - 1)) :
    ∀ k, 1 ≤ k → |f k - f 1 * q ^ (k - 1)| ≤ E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 2) := by
  intro k hk1
  have hR0 : 0 ≤ R := hq0.trans hqR
  induction k, hk1 using Nat.le_induction with
  | base => simp
  | succ k hk1 ih =>
    have hpow_eq : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk1]
    have htri : |f (k + 1) - f 1 * q ^ k| ≤
        |f (k + 1) - f k * q| + |f k - f 1 * q ^ (k - 1)| * q := by
      rw [show f (k + 1) - f 1 * q ^ k =
        (f (k + 1) - f k * q) + (f k - f 1 * q ^ (k - 1)) * q by rw [hpow_eq]; ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul, abs_of_nonneg hq0]))
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · have hs := hstep 1 le_rfl
      simp only [pow_zero, mul_one, sub_self, abs_zero, zero_mul, add_zero,
        Nat.add_sub_cancel, Nat.cast_one, show 2 - 2 = 0 by decide] at htri hs ⊢
      linarith
    · have hR_pow : R ^ (k - 2) * R = R ^ (k - 1) := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      have hih_le : |f k - f 1 * q ^ (k - 1)| * q ≤ E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 1) := by
        calc |f k - f 1 * q ^ (k - 1)| * q
            ≤ E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 2) * R := mul_le_mul ih hqR hq0 (by positivity)
          _ = E * ((k - 1 : ℕ) : ℝ) * (R ^ (k - 2) * R) := by ring
          _ = E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 1) := by rw [hR_pow]
      rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega]
      calc |f (k + 1) - f 1 * q ^ k|
          ≤ E * R ^ (k - 1) + E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 1) :=
            htri.trans (add_le_add (hstep k hk1) hih_le)
        _ = E * (1 + ((k - 1 : ℕ) : ℝ)) * R ^ (k - 1) := by ring
        _ = E * (k : ℝ) * R ^ (k - 1) := by
            rw [show 1 + ((k - 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast (by omega : 1 + (k - 1) = k)]

private lemma abs_measureReal_hittingTimeGtReal_mul_sub_pow_of_step {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) {fNat : ℕ} (E R : ℝ)
    (hqR : μ.real (hittingTimeGtReal A (fNat : ℝ)) ≤ R) (hE0 : 0 ≤ E)
    (hstep : ∀ j, 1 ≤ j →
      |μ.real (hittingTimeGtReal A ((j * fNat : ℕ) + (fNat : ℝ))) -
        μ.real (hittingTimeGtReal A ((j * fNat : ℕ) : ℝ)) *
          μ.real (hittingTimeGtReal A (fNat : ℝ))| ≤ E * R ^ (j - 1))
    {k : ℕ} (hk1 : 1 ≤ k) :
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ k| ≤ E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 2) := by
  have hbd := abs_cond_or_meas_mul_sub_pow_le
    (fun j ↦ μ.real (hittingTimeGtReal A ((j * fNat : ℕ) : ℝ)))
    (μ.real (hittingTimeGtReal A (fNat : ℝ))) E R measureReal_nonneg hqR hE0
    (fun j hj1 ↦ by
      simpa only [show ((j * fNat : ℕ) : ℝ) + (fNat : ℝ) = (((j + 1) * fNat : ℕ) : ℝ) by
        push_cast; ring] using hstep j hj1) k hk1
  rwa [one_mul, ← pow_succ', Nat.sub_add_cancel hk1] at hbd

private lemma abs_cond_hittingTimeGtReal_mul_sub_pow_of_step {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) {fNat : ℕ} (E R : ℝ)
    (hqR : μ.real (hittingTimeGtReal A (fNat : ℝ)) ≤ R) (hE0 : 0 ≤ E)
    (hstep : ∀ j, 1 ≤ j →
      |(μ[|A]).real (hittingTimeGtReal A ((j * fNat : ℕ) + (fNat : ℝ))) -
        (μ[|A]).real (hittingTimeGtReal A ((j * fNat : ℕ) : ℝ)) *
          μ.real (hittingTimeGtReal A (fNat : ℝ))| ≤ E * R ^ (j - 1))
    {k : ℕ} (hk1 : 1 ≤ k) :
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      (μ[|A]).real (hittingTimeGtReal A (fNat : ℝ)) *
        μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ (k - 1)| ≤
      E * ((k - 1 : ℕ) : ℝ) * R ^ (k - 2) := by
  have hbd := abs_cond_or_meas_mul_sub_pow_le
    (fun j ↦ (μ[|A]).real (hittingTimeGtReal A ((j * fNat : ℕ) : ℝ)))
    (μ.real (hittingTimeGtReal A (fNat : ℝ))) E R measureReal_nonneg hqR hE0
    (fun j hj1 ↦ by
      simpa only [show ((j * fNat : ℕ) : ℝ) + (fNat : ℝ) = (((j + 1) * fNat : ℕ) : ℝ) by
        push_cast; ring] using hstep j hj1) k hk1
  simpa only [one_mul] using hbd

/-- **Block power factorization (`Proposition \ref{prfat}`(b)-1)**:
under stationary $\psi$-mixing with `n ≥ psiThreshold μ` and `2 * n ≤ fNat`, for `k ≥ 1`,
`|μ.real (T_A > k * fNat) - μ.real (T_A > fNat)^k| ≤
  2 * (psiMixingConst μ + 1) * psiError μ w * (k - 1) * (ψ(n) + 1)^(k - 2) *
    μ.real (T_A > fNat - 2n)^(k - 1)`. -/
theorem abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ k| ≤
      2 * (psiMixingConst μ + 1) * psiError μ w * ((k - 1 : ℕ) : ℝ) *
        (ψn + 1) ^ (k - 2) * pSub ^ (k - 1) := by
  intro A fNat ψn pSub
  have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg
  have hp_nn : 0 ≤ pSub := measureReal_nonneg
  have herr_nn : 0 ≤ psiError μ w := psiError_nonneg μ w
  have hM_nn : 0 ≤ psiMixingConst μ := (psiMixingConst_pos μ).le
  have hbd := abs_measureReal_hittingTimeGtReal_mul_sub_pow_of_step μ A
    (2 * (psiMixingConst μ + 1) * psiError μ w * pSub) ((ψn + 1) * pSub)
    ((hittingTimeGtReal_fNat_le_sub μ A n).trans (le_mul_of_one_le_left hp_nn (by linarith)))
    (by positivity)
    (fun j hj1 ↦ by
      have h := abs_measureReal_hittingTimeGtReal_add_sub_mul_le_psi
        hstat hψ hn w h2nf hj1 (Nat.cast_nonneg fNat)
      dsimp only at h
      refine h.trans_eq ?_
      rw [pow_eq_mul_pow_pred hj1 (r := pSub), mul_pow]; ring) hk1
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp
  · refine hbd.trans_eq ?_
    rw [mul_pow]
    have hp_eq : pSub * pSub ^ (k - 2) = pSub ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    calc 2 * (psiMixingConst μ + 1) * psiError μ w * pSub * ((k - 1 : ℕ) : ℝ) *
          ((ψn + 1) ^ (k - 2) * pSub ^ (k - 2))
        = 2 * (psiMixingConst μ + 1) * psiError μ w * ((k - 1 : ℕ) : ℝ) *
            (ψn + 1) ^ (k - 2) * (pSub * pSub ^ (k - 2)) := by ring
      _ = 2 * (psiMixingConst μ + 1) * psiError μ w * ((k - 1 : ℕ) : ℝ) *
            (ψn + 1) ^ (k - 2) * pSub ^ (k - 1) := by rw [hp_eq]

/-- **Block power factorization (`Proposition \ref{prfat}`(b)-2, general incomplete grammar)**:
under stationary mixing with `n ≥ 1` and `2 * n ≤ fNat`, for `k ≥ 1` and nonempty
`escapingReturnSet μ A`,
`|μ.real (T_A > k * fNat) - μ.real (T_A > fNat)^k| ≤
  (4 * phiError μ w + 2 * φ(n)) * (k - 1) * (μ.real (T_A > fNat - 2n) + φ(n))^(k - 1)`. -/
theorem abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_phi_repaired {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ k| ≤
      (4 * phiError μ w + 2 * φn) * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 1) := by
  intro A fNat φn pSub
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
  have hp_nn : 0 ≤ pSub := measureReal_nonneg
  have herr_nn : 0 ≤ phiError μ w := phiError_nonneg μ w
  have hbd := abs_measureReal_hittingTimeGtReal_mul_sub_pow_of_step μ A
    ((4 * phiError μ w + 2 * φn) * (pSub + φn)) (pSub + φn)
    ((hittingTimeGtReal_fNat_le_sub μ A n).trans (by linarith)) (by positivity)
    (fun j hj1 ↦ by
      have h := abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi_repaired
        hstat hn1 w hne h2nf hj1 (Nat.cast_nonneg fNat)
      dsimp only at h
      refine h.trans_eq ?_
      rw [pow_eq_mul_pow_pred hj1 (r := pSub + φn)]; ring) hk1
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp
  · refine hbd.trans_eq ?_
    have hp_eq : (pSub + φn) * (pSub + φn) ^ (k - 2) = (pSub + φn) ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    calc (4 * phiError μ w + 2 * φn) * (pSub + φn) * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 2)
        = (4 * phiError μ w + 2 * φn) * ((k - 1 : ℕ) : ℝ) *
            ((pSub + φn) * (pSub + φn) ^ (k - 2)) := by ring
      _ = (4 * phiError μ w + 2 * φn) * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 1) := by
          rw [hp_eq]

/-- **Block power factorization (`Proposition \ref{prfat}`(b)-2 with constant `4`)**:
when `secondOrderReturnTime μ A ≤ n + 1` (e.g. under complete grammar),
`|μ.real (T_A > k * fNat) - μ.real (T_A > fNat)^k| ≤
  4 * phiError μ w * (k - 1) * (μ.real (T_A > fNat - 2n) + φ(n))^(k - 1)`. -/
theorem abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_phi {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (hnA_le : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ k| ≤
      4 * phiError μ w * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 1) := by
  intro A fNat φn pSub
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
  have hp_nn : 0 ≤ pSub := measureReal_nonneg
  have herr_nn : 0 ≤ phiError μ w := phiError_nonneg μ w
  have hbd := abs_measureReal_hittingTimeGtReal_mul_sub_pow_of_step μ A
    (4 * phiError μ w * (pSub + φn)) (pSub + φn)
    ((hittingTimeGtReal_fNat_le_sub μ A n).trans (by linarith)) (by positivity)
    (fun j hj1 ↦ by
      have h := abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi
        hstat hn1 w hne hnA_le h2nf hj1 (Nat.cast_nonneg fNat)
      dsimp only at h
      refine h.trans_eq ?_
      rw [pow_eq_mul_pow_pred hj1 (r := pSub + φn)]; ring) hk1
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp
  · refine hbd.trans_eq ?_
    have hp_eq : (pSub + φn) * (pSub + φn) ^ (k - 2) = (pSub + φn) ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    calc 4 * phiError μ w * (pSub + φn) * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 2)
        = 4 * phiError μ w * ((k - 1 : ℕ) : ℝ) * ((pSub + φn) * (pSub + φn) ^ (k - 2)) := by ring
      _ = 4 * phiError μ w * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 1) := by rw [hp_eq]

/-- **Conditional block power factorization (`Proposition \ref{prfat}`(b)-3)**:
under stationary $\psi$-mixing with `n ≥ psiThreshold μ`, `μ A ≠ 0`, and `2 * n ≤ fNat`,
for `k ≥ 1`,
`|(μ[|A]).real (T_A > k * fNat) - (μ[|A]).real (T_A > fNat) * μ.real (T_A > fNat)^(k - 1)| ≤
  2 * (psiMixingConst μ + 1) * psiError μ w * (k - 1) *
    ((ψ(n) + 1) * μ.real (T_A > fNat - 2n))^(k - 2)`. -/
theorem abs_cond_hittingTimeGtReal_mul_sub_pow_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      (μ[|A]).real (hittingTimeGtReal A (fNat : ℝ)) *
        μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ (k - 1)| ≤
      2 * (psiMixingConst μ + 1) * psiError μ w * ((k - 1 : ℕ) : ℝ) *
        ((ψn + 1) * pSub) ^ (k - 2) := by
  intro A fNat ψn pSub
  have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg
  have hp_nn : 0 ≤ pSub := measureReal_nonneg
  have herr_nn : 0 ≤ psiError μ w := psiError_nonneg μ w
  have hM_nn : 0 ≤ psiMixingConst μ := (psiMixingConst_pos μ).le
  refine (abs_cond_hittingTimeGtReal_mul_sub_pow_of_step μ A
    (2 * (psiMixingConst μ + 1) * psiError μ w) ((ψn + 1) * pSub)
    ((hittingTimeGtReal_fNat_le_sub μ A n).trans (le_mul_of_one_le_left hp_nn (by linarith)))
    (by positivity)
    (fun j hj1 ↦ by
      have h := abs_cond_hittingTimeGtReal_add_sub_mul_le_psi
        hstat hψ hn w hA0 h2nf hj1 (Nat.cast_nonneg fNat)
      dsimp only at h
      exact h.trans_eq (by ring)) hk1).trans_eq (by ring)

/-- **Conditional block power factorization (`Proposition \ref{prfat}`(b)-3, $\phi$ general)**:
under stationary mixing with `n ≥ 1`, `μ A ≠ 0`, `escapingReturnSet μ A` nonempty, and
`2 * n ≤ fNat`, for `k ≥ 1`,
`|(μ[|A]).real (T_A > k * fNat) - (μ[|A]).real (T_A > fNat) * μ.real (T_A > fNat)^(k - 1)| ≤
  (4 * phiError μ w + 2 * φ(n)) * (k - 1) * (μ.real (T_A > fNat - 2n) + φ(n))^(k - 2)`. -/
theorem abs_cond_hittingTimeGtReal_mul_sub_pow_le_phi_repaired {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      (μ[|A]).real (hittingTimeGtReal A (fNat : ℝ)) *
        μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ (k - 1)| ≤
      (4 * phiError μ w + 2 * φn) * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 2) := by
  intro A fNat φn pSub
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
  have herr_nn : 0 ≤ phiError μ w := phiError_nonneg μ w
  exact abs_cond_hittingTimeGtReal_mul_sub_pow_of_step μ A
    (4 * phiError μ w + 2 * φn) (pSub + φn)
    ((hittingTimeGtReal_fNat_le_sub μ A n).trans (by linarith)) (by positivity)
    (fun j hj1 ↦ by
      have h := abs_cond_hittingTimeGtReal_add_sub_mul_le_phi_repaired
        hstat hn1 w hA0 hne h2nf hj1 (Nat.cast_nonneg fNat)
      dsimp only at h
      exact h.trans_eq (by ring)) hk1

/-- **Conditional block power factorization (`Proposition \ref{prfat}`(b)-3, $\phi$ `4`-bound)**:
when `secondOrderReturnTime μ A ≤ n + 1` (e.g. under complete grammar),
`|(μ[|A]).real (T_A > k * fNat) - (μ[|A]).real (T_A > fNat) * μ.real (T_A > fNat)^(k - 1)| ≤
  4 * phiError μ w * (k - 1) * (μ.real (T_A > fNat - 2n) + φ(n))^(k - 2)`. -/
theorem abs_cond_hittingTimeGtReal_mul_sub_pow_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (hnA_le : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) -
      (μ[|A]).real (hittingTimeGtReal A (fNat : ℝ)) *
        μ.real (hittingTimeGtReal A (fNat : ℝ)) ^ (k - 1)| ≤
      4 * phiError μ w * ((k - 1 : ℕ) : ℝ) * (pSub + φn) ^ (k - 2) := by
  intro A fNat φn pSub
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
  have herr_nn : 0 ≤ phiError μ w := phiError_nonneg μ w
  exact abs_cond_hittingTimeGtReal_mul_sub_pow_of_step μ A
    (4 * phiError μ w) (pSub + φn)
    ((hittingTimeGtReal_fNat_le_sub μ A n).trans (by linarith)) (by positivity)
    (fun j hj1 ↦ by
      have h := abs_cond_hittingTimeGtReal_add_sub_mul_le_phi
        hstat hn1 w hA0 hne hnA_le h2nf hj1 (Nat.cast_nonneg fNat)
      dsimp only at h
      exact h.trans_eq (by ring)) hk1

end PropositionPrfatB

end Papers.arxiv_2101_12381

end
