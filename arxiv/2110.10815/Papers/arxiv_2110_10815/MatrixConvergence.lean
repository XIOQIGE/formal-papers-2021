module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10815.MatrixDynamics
public import Papers.arxiv_2110_10815.DeepLinearConvergence
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Layer Matrix Feedback Alignment Convergence

This module combines the `L`-layer scalar convergence theorem (`fa_conv_Llayers`), diagonal
decoupling equivalences (`multiLayer_diag_decoupling_isotropic`, `multiLayer_diag_decoupling`),
and left-orthogonal spectral change of variables (`multiLayer_svd_change_of_vars`) to establish
global existence and convergence for the continuous-time `L`-layer matrix Feedback Alignment ODE,
together with a concrete non-constant-width empirical-measure witness.

## Main declarations

- `Papers.arxiv_2110_10815.multiLayer_matrix_fa_conv_isotropic`: global existence and
  convergence `W_{[1:L]}(t) → Λ_xy` for isotropic (`Σ_xx = I`) square diagonal `L`-layer matrix
  Feedback Alignment.
- `Papers.arxiv_2110_10815.multiLayer_matrix_fa_conv`: global existence and convergence
  `W_{[1:L]}(t) Σ_xx → Σ_xy` for general rectangular left-orthogonal `L`-layer matrix Feedback
  Alignment (`L ≥ 2`, `R_kᵀ R_k = I`, positive-diagonal `Λ_xx`).
- `Papers.arxiv_2110_10815.multiLayer_matrix_fa_empirical_witness`: concrete 3-layer
  non-constant-width (`2 → 3 → 2 → 2`) empirical-measure witness realizing `Σ_xx = diag(1, 4)`
  and `Σ_xy = diag(1, -4)`.

## Source correspondence

- `highdim.tex` (`arXiv:2110.10815v1`, ``,
  ``) and `app_FAconv_Prop.tex`:
  `multiLayer_matrix_fa_conv_isotropic`, `multiLayer_matrix_fa_conv`,
  `multiLayer_matrix_fa_empirical_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10815

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators NNReal

private lemma lt_minLayerDim_const_iff {L m i : ℕ} :
    i < minLayerDim L (fun _ ↦ m) ↔ i < m := by
  rw [lt_minLayerDim_iff]
  exact ⟨fun h ↦ h 0 (Nat.zero_le L), fun h _ _ ↦ h⟩

private lemma sandwich_mul_left_orth {a b c d e f : ℕ} {P : Matrix (Fin c) (Fin d) ℝ}
    (hP : Pᵀ * P = 1) (A : Matrix (Fin a) (Fin b) ℝ) (X : Matrix (Fin b) (Fin d) ℝ)
    (Y : Matrix (Fin d) (Fin e) ℝ) (B : Matrix (Fin f) (Fin e) ℝ) :
    (A * X * Pᵀ) * (P * Y * Bᵀ) = A * (X * Y) * Bᵀ := by
  calc (A * X * Pᵀ) * (P * Y * Bᵀ)
      = A * X * (Pᵀ * P) * Y * Bᵀ := by simp only [Matrix.mul_assoc]
    _ = A * (X * Y) * Bᵀ := by
        rw [hP, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

private lemma prefixMatrix_svd_pos {L : ℕ} {dims dims' : ℕ → ℕ}
    (R : ∀ k, Matrix (Fin (dims k)) (Fin (dims' k)) ℝ)
    (hR : ∀ k ≤ L, (R k)ᵀ * R k = 1)
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (Wt : ∀ ℓ : Fin L, Matrix (Fin (dims' (ℓ.val + 1))) (Fin (dims' ℓ.val)) ℝ)
    (hW : ∀ ℓ : Fin L, W ℓ = R (ℓ.val + 1) * Wt ℓ * (R ℓ.val)ᵀ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    prefixMatrix W k hkL = R k * prefixMatrix Wt k hkL * (R 0)ᵀ := by
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          simp only [prefixMatrix_succ, prefixMatrix_zero, Matrix.mul_one]
          exact hW ⟨0, hkL⟩
      | succ n =>
          rw [prefixMatrix_succ W, prefixMatrix_succ Wt, hW ⟨n + 1, hkL⟩,
            ih (Nat.succ_pos n) (Nat.le_of_succ_le hkL)]
          exact sandwich_mul_left_orth (hR (n + 1) (Nat.le_of_succ_le hkL)) (R (n + 2))
            (Wt ⟨n + 1, hkL⟩) (prefixMatrix Wt (n + 1) (Nat.le_of_succ_le hkL)) (R 0)

private lemma prefixMatrix_rectDiag_const {L m : ℕ} (θ : ℕ → Fin L → ℝ)
    (k : ℕ) (hk : k ≤ L) :
    prefixMatrix (dims := fun _ ↦ m) (fun r : Fin L ↦ rectDiag m m (fun i ↦ θ i r)) k hk =
      rectDiag m m (fun i ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k), θ i j) := by
  induction k with
  | zero =>
      rw [prefixMatrix_zero, ← rectDiag_one m]
      congr 1; ext i
      have hemp : Finset.univ.filter (fun j : Fin L ↦ j.val < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.prod_empty]
  | succ n ih =>
      rw [prefixMatrix_succ, ih (Nat.le_of_succ_le hk), rectDiag_mul_rectDiag]
      ext a b
      simp only [rectDiag_apply]
      by_cases hab : (a : ℕ) = (b : ℕ)
      · simp only [hab, b.isLt, ↓reduceIte]
        let j₀ : Fin L := ⟨n, Nat.lt_of_succ_le hk⟩
        have hfilt : Finset.univ.filter (fun j : Fin L ↦ j.val < n + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin L ↦ j.val < n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]
          omega
        have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin L ↦ j.val < n) := by simp [j₀]
        rw [hfilt, Finset.prod_insert hnot]
      · simp only [hab, ↓reduceIte]

private lemma netMatrix_rectDiag_const {L m : ℕ} (θ : ℕ → Fin L → ℝ) :
    netMatrix (dims := fun _ ↦ m) (fun r : Fin L ↦ rectDiag m m (fun i ↦ θ i r)) =
      rectDiag m m (fun i ↦ ∏ j : Fin L, θ i j) := by
  rw [netMatrix_def, prefixMatrix_rectDiag_const θ L le_rfl]
  congr 1; ext i
  have hfilt : Finset.univ.filter (fun j : Fin L ↦ j.val < L) = Finset.univ := by ext j; simp
  rw [hfilt]

private lemma tendsto_rectDiag {m n : ℕ} {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i < min m n, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun t ↦ rectDiag m n (fun i ↦ f i t)) atTop (𝓝 (rectDiag m n g)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  simp only [rectDiag_apply]
  by_cases hab : (a : ℕ) = (b : ℕ)
  · simp only [hab, ↓reduceIte]
    rw [← hab]
    exact hf a.val (Nat.lt_min.mpr ⟨a.isLt, hab ▸ b.isLt⟩)
  · simp only [hab, ↓reduceIte]
    exact tendsto_const_nhds

private lemma tendsto_matrix_const_mul_const {a b c d : ℕ}
    (P : Matrix (Fin a) (Fin b) ℝ) (Q : Matrix (Fin c) (Fin d) ℝ)
    {F : ℝ → Matrix (Fin b) (Fin c) ℝ} {B : Matrix (Fin b) (Fin c) ℝ}
    (hF : Tendsto F atTop (𝓝 B)) :
    Tendsto (fun t ↦ P * F t * Q) atTop (𝓝 (P * B * Q)) :=
  (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).tendsto B).comp hF

/-- Global existence and convergence of isotropic (`Σ_xx = I`) square diagonal `L`-layer matrix
Feedback Alignment: for any `L > 0`, width `m`, target eigenvalues `lam`, positive hidden FA
constants `d₀`, and initial first-layer diagonal weights `θ₀`, power-law initialization yields a
global solution `W` of `isMultiLayerMatrixFASol` with `θ_1^i(t) → multiLayerRoot (d₀ i) (lam i)`
and `W_{[1:L]}(t) → rectDiag m m lam` as `t → ∞`. -/
theorem multiLayer_matrix_fa_conv_isotropic {L : ℕ} (hL : 0 < L) (m : ℕ)
    (lam : ℕ → ℝ) {d₀ : ℕ → Fin (L - 1) → ℝ}
    (hd : ∀ i < m, ∀ r : Fin (L - 1), 0 < d₀ i r) (θ₀ : ℕ → ℝ) :
    ∃ θ : ℕ → Fin L → ℝ → ℝ,
      let W : Fin L → ℝ → Matrix (Fin m) (Fin m) ℝ :=
        fun ℓ t ↦ rectDiag m m (fun i ↦ θ i ℓ t)
      isMultiLayerMatrixFASol (dims := fun _ ↦ m) 1 (rectDiag m m lam)
        (fun ℓ ↦ rectDiag m m (fun i ↦ faLayerConst (d₀ i) ℓ)) W ∧
      (∀ i < m, ∀ ℓ : Fin L, θ i ℓ 0 = layerInitCoeff (d₀ i) ℓ * θ₀ i ^ (2 ^ ℓ.val)) ∧
      (∀ i < m, Tendsto (θ i ⟨0, hL⟩) atTop (𝓝 (multiLayerRoot (d₀ i) (lam i)))) ∧
      Tendsto (fun t ↦ netMatrix (dims := fun _ ↦ m) (fun ℓ ↦ W ℓ t)) atTop
        (𝓝 (rectDiag m m lam)) := by
  have hex : ∀ i, ∃ θᵢ : Fin L → ℝ → ℝ,
      ∀ hi : i < m,
        isMultiLayerFASol (d₀ i) (lam i) θᵢ ∧
        (∀ ℓ : Fin L, θᵢ ℓ 0 = layerInitCoeff (d₀ i) ℓ * θ₀ i ^ (2 ^ ℓ.val)) ∧
        Tendsto (θᵢ ⟨0, hL⟩) atTop (𝓝 (multiLayerRoot (d₀ i) (lam i))) ∧
        Tendsto (fun t ↦ ∏ ℓ : Fin L, θᵢ ℓ t) atTop (𝓝 (lam i)) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨_, θᵢ, hsol, _, hinit, _, _, hlim1, hlimP⟩ :=
        fa_conv_Llayers hL (hd i hi) (lam i) (θ₀ i)
      exact ⟨θᵢ, fun _ ↦ ⟨hsol, hinit, hlim1, hlimP⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun h ↦ absurd h hi⟩
  choose θ hθ using hex
  refine ⟨θ, ?_, fun i hi ℓ ↦ (hθ i hi).2.1 ℓ, fun i hi ↦ (hθ i hi).2.2.1, ?_⟩
  · refine (multiLayer_diag_decoupling_isotropic (L := L) (dims := fun _ ↦ m)
        lam d₀ θ (fun _ _ ↦ rfl)).mpr ⟨fun i hi ↦ ?_, fun ℓ i hge hlt _ _ ↦ ?_⟩
    · exact (hθ i (lt_minLayerDim_const_iff.mp hi)).1
    · exact absurd (lt_minLayerDim_const_iff.mpr (lt_of_lt_of_le hlt (Nat.min_le_left _ _)))
        (Nat.not_lt.mpr hge)
  · have hnet : ∀ t, netMatrix (dims := fun _ ↦ m) (fun ℓ ↦ rectDiag m m (fun i ↦ θ i ℓ t)) =
        rectDiag m m (fun i ↦ ∏ ℓ : Fin L, θ i ℓ t) :=
      fun t ↦ netMatrix_rectDiag_const (fun i ℓ ↦ θ i ℓ t)
    simp_rw [hnet]
    exact tendsto_rectDiag fun i hi ↦ (hθ i (lt_of_lt_of_le hi (Nat.min_le_left _ _))).2.2.2

/-- Global existence and convergence of general rectangular `L`-layer (`L ≥ 2`) matrix Feedback
Alignment: under left-orthogonal frames `R_kᵀ R_k = I` (`0 ≤ k ≤ L`), positive-diagonal input
spectrum `Λ_xx = rectDiag m m σ`, target singular matrix `Σ_xy = R_L Λ_xy R_0ᵀ`, and Feedback
Alignment matrices `M_ℓ = R_{ℓ+1} diag(d_ℓ) R_Lᵀ`, there exists a global solution `W` of
`isMultiLayerMatrixFASol` with initial first-layer diagonal weights `θ₀` satisfying
`W_{[1:L]}(t) Σ_xx → Σ_xy` as `t → ∞`. -/
theorem multiLayer_matrix_fa_conv {L : ℕ} (hL : 2 ≤ L) {dims : ℕ → ℕ} {m : ℕ}
    (R : ∀ k, Matrix (Fin (dims k)) (Fin m) ℝ) (hR : ∀ k ≤ L, (R k)ᵀ * R k = 1)
    {σ : ℕ → ℝ} (hσ : ∀ i < m, 0 < σ i) (lam : ℕ → ℝ)
    {d₀ : ℕ → Fin (L - 1) → ℝ} (hd : ∀ i < m, ∀ r : Fin (L - 1), 0 < d₀ i r)
    (θ₀ : ℕ → ℝ) :
    let Sigma_xx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ := R 0 * rectDiag m m σ * (R 0)ᵀ
    let Sigma_xy : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ := R L * rectDiag m m lam * (R 0)ᵀ
    let M : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims L)) ℝ :=
      fun ℓ ↦ R (ℓ.val + 1) * rectDiag m m (fun i ↦ faLayerConst (d₀ i) ℓ) * (R L)ᵀ
    ∃ θ : ℕ → Fin L → ℝ → ℝ,
      let W : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ :=
        fun ℓ t ↦ R (ℓ.val + 1) * rectDiag m m (fun i ↦ θ i ℓ t) * (R ℓ.val)ᵀ
      isMultiLayerMatrixFASol Sigma_xx Sigma_xy M W ∧
      (∀ i < m, θ i ⟨0, by omega⟩ 0 = θ₀ i) ∧
      Tendsto (fun t ↦ netMatrix (fun ℓ ↦ W ℓ t) * Sigma_xx) atTop (𝓝 Sigma_xy) := by
  intro Sigma_xx Sigma_xy M
  have hd_resc : ∀ i < m, ∀ r : Fin (L - 1), 0 < rescaledLayerFAConst (σ i) (d₀ i) r := by
    intro i hi r
    have hs : 0 < Real.sqrt (σ i) := Real.sqrt_pos.mpr (hσ i hi)
    simp only [rescaledLayerFAConst_apply]
    split_ifs
    · exact mul_pos hs (hd i hi r)
    · exact div_pos (hd i hi r) hs
  have hex : ∀ i, ∃ φᵢ : Fin L → ℝ → ℝ,
      ∀ hi : i < m,
        isMultiLayerFASol (rescaledLayerFAConst (σ i) (d₀ i)) (lam i) φᵢ ∧
        φᵢ ⟨0, by omega⟩ 0 = Real.sqrt (σ i) * θ₀ i ∧
        Tendsto (fun t ↦ ∏ ℓ : Fin L, φᵢ ℓ t) atTop (𝓝 (lam i)) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨_, φᵢ, hsol, h0, _, _, _, _, hlimP⟩ :=
        fa_conv_Llayers (by omega : 0 < L) (hd_resc i hi) (lam i) (Real.sqrt (σ i) * θ₀ i)
      exact ⟨φᵢ, fun _ ↦ ⟨hsol, h0, hlimP⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun h ↦ absurd h hi⟩
  choose φ hφ using hex
  let θ : ℕ → Fin L → ℝ → ℝ := fun i ℓ t ↦
    if ℓ.val = 0 ∨ ℓ.val = L - 1 then (Real.sqrt (σ i))⁻¹ * φ i ℓ t else φ i ℓ t
  have hresc : ∀ i < m, rescaledLayerTrajectory (σ i) (θ i) = φ i := by
    intro i hi
    have hs_ne : Real.sqrt (σ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hσ i hi))
    ext ℓ t
    simp only [rescaledLayerTrajectory_apply, θ]
    split_ifs
    · exact mul_inv_cancel_left₀ hs_ne (φ i ℓ t)
    · rfl
  let Wt : ∀ ℓ : Fin L, ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun ℓ t ↦ rectDiag m m (fun i ↦ θ i ℓ t)
  have hdec := (multiLayer_diag_decoupling hL (dims := fun _ ↦ m)
    (fun i hi ↦ hσ i (lt_minLayerDim_const_iff.mp hi)) lam d₀ θ (fun _ _ ↦ rfl))
  have hmatWt : isMultiLayerMatrixFASol (dims := fun _ ↦ m) (rectDiag m m σ) (rectDiag m m lam)
      (fun ℓ ↦ rectDiag m m (fun i ↦ faLayerConst (d₀ i) ℓ)) Wt := by
    refine hdec.1.mpr ⟨fun i hi ↦ ?_, fun ℓ i hge hlt _ _ ↦ ?_⟩
    · have him : i < m := lt_minLayerDim_const_iff.mp hi
      rw [hresc i him]
      exact (hφ i him).1
    · exact absurd (lt_minLayerDim_const_iff.mpr (lt_of_lt_of_le hlt (Nat.min_le_left _ _)))
        (Nat.not_lt.mpr hge)
  have hsvd : isMultiLayerMatrixFASol Sigma_xx Sigma_xy M
      (fun ℓ t ↦ R (ℓ.val + 1) * Wt ℓ t * (R ℓ.val)ᵀ) :=
    (multiLayer_svd_change_of_vars R hR rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)).mpr hmatWt
  refine ⟨θ, hsvd, fun i hi ↦ ?_, ?_⟩
  · have hs_ne : Real.sqrt (σ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hσ i hi))
    simp only [θ, true_or, ↓reduceIte, (hφ i hi).2.1]
    exact inv_mul_cancel_left₀ hs_ne (θ₀ i)
  · have hprod_eq : ∀ t,
        netMatrix (fun ℓ ↦ R (ℓ.val + 1) * rectDiag m m (fun i ↦ θ i ℓ t) * (R ℓ.val)ᵀ) *
          Sigma_xx =
        R L * (rectDiag m m (fun i ↦ ∏ ℓ : Fin L, φ i ℓ t)) * (R 0)ᵀ := by
      intro t
      have hnetW :
          netMatrix (fun ℓ ↦ R (ℓ.val + 1) * rectDiag m m (fun i ↦ θ i ℓ t) * (R ℓ.val)ᵀ) =
          R L * netMatrix (dims := fun _ ↦ m) (fun ℓ ↦ Wt ℓ t) * (R 0)ᵀ := by
        rw [netMatrix_def, netMatrix_def]
        exact prefixMatrix_svd_pos R hR _ _ (fun _ ↦ rfl) (by omega) le_rfl
      have hdiag : netMatrix (dims := fun _ ↦ m) (fun ℓ ↦ Wt ℓ t) * rectDiag m m σ =
          rectDiag m m (fun i ↦ ∏ ℓ : Fin L, φ i ℓ t) := by
        rw [netMatrix_rectDiag_const (fun i ℓ ↦ θ i ℓ t), rectDiag_mul_rectDiag]
        ext a b
        simp only [rectDiag_apply]
        by_cases hab : (a : ℕ) = (b : ℕ)
        · simp only [hab, b.isLt, ↓reduceIte]
          have hbim : (b : ℕ) < minLayerDim L (fun _ ↦ m) := lt_minLayerDim_const_iff.mpr b.isLt
          have hp := hdec.2 b.val hbim t
          rw [hresc b.val b.isLt] at hp
          rw [mul_comm, hp]
        · simp only [hab, ↓reduceIte]
      rw [hnetW]
      change (R L * netMatrix (dims := fun _ ↦ m) (fun ℓ ↦ Wt ℓ t) * (R 0)ᵀ) *
        (R 0 * rectDiag m m σ * (R 0)ᵀ) = _
      rw [sandwich_mul_left_orth (hR 0 (Nat.zero_le L)) (R L) _ (rectDiag m m σ) (R 0), hdiag]
    simp_rw [hprod_eq]
    exact tendsto_matrix_const_mul_const (R L) (R 0)ᵀ
      (tendsto_rectDiag fun i hi ↦ (hφ i (lt_of_lt_of_le hi (Nat.min_le_left _ _))).2.2)

/-- Concrete 3-layer (`2 → 3 → 2 → 2`) non-constant-width empirical-measure witness for
`multiLayer_matrix_fa_conv`: realizes `Σ_xx = diag(1, 4)` and `Σ_xy = diag(1, -4)` from two
weighted Dirac point masses on `SamplePair 2 2` and establishes global existence and convergence
`W_{[1:3]}(t) Σ_xx → Σ_xy` under a non-square hidden orthogonal frame `R₁ : ℝ^{3 × 2}`. -/
theorem multiLayer_matrix_fa_empirical_witness :
    let dims : ℕ → ℕ := fun k ↦ if k = 1 then 3 else 2
    let pt₀ : SamplePair 2 2 := (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0])
    let pt₁ : SamplePair 2 2 := (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1])
    let μ : Measure (SamplePair 2 2) :=
      Measure.dirac pt₀ + (4 : ℝ≥0) • Measure.dirac pt₁
    let σ : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 4
    let lam : ℕ → ℝ := fun i ↦ if i = 0 then 1 else -4
    let d₀ : ℕ → Fin 2 → ℝ := fun _ ↦ ![2, 5 / 2]
    let R : ∀ k, Matrix (Fin (dims k)) (Fin 2) ℝ :=
      fun k ↦ rectDiag (dims k) 2 (fun _ ↦ 1)
    let M : ∀ ℓ : Fin 3, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims 3)) ℝ :=
      fun ℓ ↦ R (ℓ.val + 1) * rectDiag 2 2 (fun i ↦ faLayerConst (d₀ i) ℓ) * (R 3)ᵀ
    hasFiniteSecondMoments μ ∧
      sigmaXX μ = rectDiag 2 2 σ ∧
      sigmaXY μ = rectDiag 2 2 lam ∧
      ∃ W : ∀ ℓ : Fin 3, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ,
        isMultiLayerMatrixFASol (sigmaXX μ) (sigmaXY μ) M W ∧
        Tendsto (fun t ↦ (show Matrix (Fin 2) (Fin 2) ℝ from netMatrix (fun ℓ ↦ W ℓ t)) *
          sigmaXX μ) atTop (𝓝 (sigmaXY μ)) := by
  intro dims pt₀ pt₁ μ σ lam d₀ R M
  have hμ₀ : hasFiniteSecondMoments (Measure.dirac pt₀) := hasFiniteSecondMoments_dirac pt₀
  have hμ₁ : hasFiniteSecondMoments ((4 : ℝ≥0) • Measure.dirac pt₁) :=
    hasFiniteSecondMoments_smul_nnreal 4 (hasFiniteSecondMoments_dirac pt₁)
  have hμ : hasFiniteSecondMoments μ := hasFiniteSecondMoments_add hμ₀ hμ₁
  have hSxx : sigmaXX μ = rectDiag 2 2 σ := by
    ext i j
    simp only [sigmaXX_apply, μ]
    rw [integral_add_measure (integrable_fst_mul hμ₀ i j) (integrable_fst_mul hμ₁ i j),
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [pt₀, pt₁, σ, NNReal.smul_def]
  have hSxy : sigmaXY μ = rectDiag 2 2 lam := by
    ext i j
    simp only [sigmaXY_apply, μ]
    rw [integral_add_measure (integrable_snd_fst_mul hμ₀ i j) (integrable_snd_fst_mul hμ₁ i j),
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [pt₀, pt₁, lam, NNReal.smul_def]
  have hR : ∀ k ≤ 3, (R k)ᵀ * R k = 1 := by
    intro k _
    simp only [R, rectDiag_transpose, rectDiag_mul_rectDiag, ← rectDiag_one 2]
    ext i j
    simp only [rectDiag_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hk2 : (i : ℕ) < dims k := by
        dsimp only [dims]
        split_ifs <;> omega
      simp only [hij, hij ▸ hk2, ↓reduceIte, mul_one]
    · simp only [hij, ↓reduceIte]
  have hσ : ∀ i < 2, 0 < σ i := by
    intro i _
    dsimp only [σ]
    split_ifs <;> norm_num
  have hd : ∀ i < 2, ∀ r : Fin 2, 0 < d₀ i r := by
    intro i _ r
    fin_cases r <;> simp [d₀]
  obtain ⟨θ, hsol, _, hlim⟩ :=
    multiLayer_matrix_fa_conv (L := 3) (by decide) R hR hσ lam hd (fun _ ↦ -1)
  have hR0 : R 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rectDiag_one 2
  have hR3 : R 3 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rectDiag_one 2
  have hSxx_eq : R 0 * rectDiag 2 2 σ * (R 0)ᵀ = sigmaXX μ := by
    rw [hR0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hSxx]
  have hSxy_eq : R 3 * rectDiag 2 2 lam * (R 0)ᵀ = sigmaXY μ := by
    rw [hR3, hR0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hSxy]
  rw [hSxx_eq, hSxy_eq] at hsol hlim
  exact ⟨hμ, hSxx, hSxy, _, hsol, hlim⟩

end Papers.arxiv_2110_10815
