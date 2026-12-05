module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02280.FixedPointEngine
public import Papers.arxiv_2104_02280.ClampedClampedWoodbury
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Positive Inverse of the Clamped-Clamped Pentadiagonal Matrix

Formalizes Theorem 3.1 (``) of Section `` in
`preprint_fixed_point_iteration_pentadiagonal_matrices.tex`
(`arXiv:2104.02280v1`) under standard Lean axioms:

* Closed-form inverse parameters `clampedClampedAlpha`, `clampedClampedBeta`, `clampedClampedEps`,
  and matrix `clampedClampedInvMat`, with entrywise symmetry and centrosymmetry
  (`Matrix.IsCentrosymmetric`).
* The paper's Woodbury intermediate matrix `clampedClampedY = M * T⁻¹` (with coefficients
  `clampedClampedR0`, `clampedClampedR1`) and the full Woodbury derivation
  `T⁻¹ * M * T⁻¹ = clampedClampedInvMat`.
* Independent direct stencil verification `clampedClampedMat * clampedClampedInvMat = 1`,
  yielding `(clampedClampedMat n)⁻¹ = clampedClampedInvMat n`, symmetry, centrosymmetry, and
  strict entrywise positivity `0 < (clampedClampedMat n)⁻¹ i j`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2104_02280

/-! ### 1. Closed-form inverse parameters, symmetry, and centrosymmetry -/

/-- Auxiliary parameter `α(n, i) = n + 1 - (i + 1) = n - i` in `1`-based indexing. -/
def clampedClampedAlpha (n : ℕ) (i : Fin n) : ℝ :=
  (n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `clampedClampedAlpha`. -/
theorem clampedClampedAlpha_def (n : ℕ) (i : Fin n) :
    clampedClampedAlpha n i = (n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ) := by rfl

/-- Auxiliary prefactor `β(n, i, j) = (j + 1) α(n, i) / (6(n + 1)(n² + 2 n + 3))`. -/
noncomputable def clampedClampedBeta (n : ℕ) (i j : Fin n) : ℝ :=
  (((j.1 + 1 : ℕ) : ℝ) * clampedClampedAlpha n i) /
    (6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))

/-- Definitional unfolding of `clampedClampedBeta`. -/
theorem clampedClampedBeta_def (n : ℕ) (i j : Fin n) :
    clampedClampedBeta n i j =
      (((j.1 + 1 : ℕ) : ℝ) * clampedClampedAlpha n i) /
        (6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by rfl

/-- Auxiliary factor `ε(n, i, j) = 3(1 + α(n, i)(n + 1))(1 + (i - j)(j + 1))`. -/
def clampedClampedEps (n : ℕ) (i j : Fin n) : ℝ :=
  3 * (1 + clampedClampedAlpha n i * ((n : ℝ) + 1)) *
    (1 + (((i.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * ((j.1 + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `clampedClampedEps`. -/
theorem clampedClampedEps_def (n : ℕ) (i j : Fin n) :
    clampedClampedEps n i j =
      3 * (1 + clampedClampedAlpha n i * ((n : ℝ) + 1)) *
        (1 + (((i.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) * ((j.1 + 1 : ℕ) : ℝ)) := by rfl

/-- Explicit closed-form inverse matrix of `clampedClampedMat n` (Theorem `\ref{AccPositive}`). -/
noncomputable def clampedClampedInvMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j ≤ i then
      clampedClampedBeta n i j *
        (clampedClampedEps n i j +
          (((j.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n i) ^ 2 + 1))
    else
      clampedClampedBeta n j i *
        (clampedClampedEps n j i +
          (((i.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n j) ^ 2 + 1))

/-- Definitional unfolding of `clampedClampedInvMat`. -/
theorem clampedClampedInvMat_def (n : ℕ) :
    clampedClampedInvMat n =
      Matrix.of fun i j ↦
        if j ≤ i then
          clampedClampedBeta n i j *
            (clampedClampedEps n i j +
              (((j.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n i) ^ 2 + 1))
        else
          clampedClampedBeta n j i *
            (clampedClampedEps n j i +
              (((i.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n j) ^ 2 + 1)) := by rfl

/-- Entry formula for `clampedClampedInvMat`. -/
@[simp, grind =] theorem clampedClampedInvMat_apply (n : ℕ) (i j : Fin n) :
    clampedClampedInvMat n i j =
      if j ≤ i then
        clampedClampedBeta n i j *
          (clampedClampedEps n i j +
            (((j.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n i) ^ 2 + 1))
      else
        clampedClampedBeta n j i *
          (clampedClampedEps n j i +
            (((i.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n j) ^ 2 + 1)) := by rfl

/-- Lower-triangular entry formula (`j ≤ i`) for `clampedClampedInvMat n`. -/
theorem clampedClampedInvMat_apply_ge (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    clampedClampedInvMat n i j =
      clampedClampedBeta n i j *
        (clampedClampedEps n i j +
          (((j.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n i) ^ 2 + 1)) := by
  rw [clampedClampedInvMat_apply]; simp only [hji, ↓reduceIte]

/-- Symmetry of `clampedClampedInvMat n`. -/
theorem isSymm_clampedClampedInvMat (n : ℕ) : (clampedClampedInvMat n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [clampedClampedInvMat_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.le, not_le.mpr hij]
  · simp
  · simp [hji.le, not_le.mpr hji]

/-- Upper-triangular entry formula (`i ≤ j`) for `clampedClampedInvMat n`. -/
theorem clampedClampedInvMat_apply_le (n : ℕ) {i j : Fin n} (hij : i ≤ j) :
    clampedClampedInvMat n i j =
      clampedClampedBeta n j i *
        (clampedClampedEps n j i +
          (((i.1 + 1 : ℕ) : ℝ) ^ 2 - 1) * (2 * (clampedClampedAlpha n j) ^ 2 + 1)) := by
  rw [← (isSymm_clampedClampedInvMat n).apply, clampedClampedInvMat_apply_ge n hij]

private def ccInvNumGe (N I J : ℝ) : ℝ :=
  J * (N + 1 - I) *
    (3 * (1 + (N + 1 - I) * (N + 1)) * (1 + (I - J) * J) +
      (J ^ 2 - 1) * (2 * (N + 1 - I) ^ 2 + 1))

private def ccInvDen (n : ℕ) : ℝ :=
  6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)

private lemma ccInvDen_pos (n : ℕ) : 0 < ccInvDen n := by
  dsimp [ccInvDen]; positivity

private lemma clampedClampedInvMat_eq_num_div (n : ℕ) (i j : Fin n) :
    clampedClampedInvMat n i j =
      (if j.1 ≤ i.1 then ccInvNumGe (n : ℝ) ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ)
       else ccInvNumGe (n : ℝ) ((j.1 + 1 : ℕ) : ℝ) ((i.1 + 1 : ℕ) : ℝ)) / ccInvDen n := by
  rw [clampedClampedInvMat_apply]
  simp only [Fin.le_def, clampedClampedBeta_def, clampedClampedEps_def, clampedClampedAlpha_def,
    ccInvNumGe, ccInvDen]
  by_cases hji : j.1 ≤ i.1 <;> simp [hji, div_mul_eq_mul_div]

/-- `clampedClampedInvMat n` is centrosymmetric (`Matrix.IsCentrosymmetric`). -/
theorem isCentrosymmetric_clampedClampedInvMat (n : ℕ) :
    (clampedClampedInvMat n).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  rw [clampedClampedInvMat_eq_num_div, clampedClampedInvMat_eq_num_div]; congr 1
  simp only [Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt
  have hrev : ∀ k : Fin n, ((n - (k.1 + 1) + 1 : ℕ) : ℝ) = (n : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ) :=
    fun k ↦ by
      have hk := k.isLt
      rw [show n - (k.1 + 1) + 1 = n - k.1 by omega, Nat.cast_sub hk.le]; push_cast; ring
  by_cases hji : j.1 ≤ i.1
  · by_cases heq : i.1 = j.1
    · rw [heq]; simp only [le_rfl, ↓reduceIte, hrev j, ccInvNumGe]; ring
    · simp only [hji, show ¬ (n - (j.1 + 1) ≤ n - (i.1 + 1)) by omega, ↓reduceIte, hrev i, hrev j,
        ccInvNumGe]; ring
  · simp only [hji, show n - (j.1 + 1) ≤ n - (i.1 + 1) by omega, ↓reduceIte, hrev i, hrev j,
      ccInvNumGe]; ring

/-- Entrywise centrosymmetry of `clampedClampedInvMat n`. -/
theorem clampedClampedInvMat_rev (n : ℕ) (i j : Fin n) :
    clampedClampedInvMat n i.rev j.rev = clampedClampedInvMat n i j :=
  ((isCentrosymmetric_clampedClampedInvMat n).apply i j).symm

/-! ### 2. Tridiagonal stencil helpers and discrete Green's moments -/

private lemma sum_fin_val_eq {n : ℕ} (r : ℕ) (g : Fin n → ℝ) :
    (∑ k : Fin n, if k.1 = r then g k else 0) = if h : r < n then g ⟨r, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩] <;> simp +contextual [Fin.ext_iff]
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ r by omega]

private lemma sum_poissonTridiag_row {n : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hfn : f (n + 1) = 0) (i : Fin n) :
    (∑ k : Fin n, Matrix.poissonTridiag n i k * f (k.1 + 1)) =
      2 * f (i.1 + 1) - f i.1 - f (i.1 + 2) := by
  have hi := i.isLt
  have hsplit : ∀ k : Fin n, Matrix.poissonTridiag n i k * f (k.1 + 1) =
      (if k.1 = i.1 then 2 * f (k.1 + 1) else 0) +
      (if k.1 = i.1 + 1 then -f (k.1 + 1) else 0) +
      (if 0 < i.1 then if k.1 = i.1 - 1 then -f (k.1 + 1) else 0 else 0) :=
    fun k ↦ by rw [Matrix.poissonTridiag_apply]; split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_val_eq]
  have hsub : (∑ k : Fin n, if 0 < i.1 then
      if k.1 = i.1 - 1 then -f (k.1 + 1) else 0 else 0) = -f i.1 := by
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceIte, sum_fin_val_eq, show i.1 - 1 < n by omega, ↓reduceDIte,
        show i.1 - 1 + 1 = i.1 by omega]
    · simp [show i.1 = 0 by omega, hf0]
  rw [hsub]; simp only [hi, ↓reduceDIte]
  by_cases h1 : i.1 + 1 < n
  · simp only [h1, ↓reduceDIte]; ring
  · simp only [h1, ↓reduceDIte, show i.1 + 2 = n + 1 by omega, hfn]; ring

private lemma sum_poissonTridiag_row_gen {n : ℕ} (g : ℕ → ℝ) (i : Fin n) :
    (∑ k : Fin n, Matrix.poissonTridiag n i k * g (k.1 + 1)) =
      2 * g (i.1 + 1) - g i.1 - g (i.1 + 2) +
        (if i.1 = 0 then g 0 else 0) + (if i.1 + 1 = n then g (n + 1) else 0) := by
  let f : ℕ → ℝ := fun r ↦ if r = 0 ∨ r = n + 1 then 0 else g r
  have hfg : ∀ k : Fin n, g (k.1 + 1) = f (k.1 + 1) := fun k ↦ by
    have hk := k.isLt; dsimp [f]; rw [ite_eq_right_iff.mpr (by omega)]
  simp_rw [hfg]
  rw [sum_poissonTridiag_row f (by simp [f]) (by simp [f]) i]
  have hi := i.isLt
  have hmid : f (i.1 + 1) = g (i.1 + 1) := by dsimp [f]; rw [ite_eq_right_iff.mpr (by omega)]
  have hl : f i.1 = if i.1 = 0 then 0 else g i.1 := by
    by_cases h0 : i.1 = 0 <;> simp [f, h0, show i.1 ≠ n + 1 by omega]
  have hr : f (i.1 + 2) = if i.1 + 1 = n then 0 else g (i.1 + 2) := by
    by_cases hn : i.1 + 1 = n
    · simp [f, hn, show i.1 + 2 = n + 1 by omega]
    · simp [f, hn, show i.1 + 2 ≠ n + 1 by omega]
  rw [hmid, hl, hr]
  split_ifs with h0 hn
  · rw [h0, show 0 + 2 = n + 1 by omega]; ring
  · rw [h0]; ring
  · rw [show i.1 + 2 = n + 1 by omega]; ring
  · ring

private lemma sum_poissonTridiagGreen_col (n : ℕ) (j : Fin n) :
    (∑ k : Fin n, Matrix.poissonTridiagGreen n k j) =
      (((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ))) / 2 := by
  have hsymm : ∀ k : Fin n, Matrix.poissonTridiagGreen n k j = Matrix.poissonTridiagGreen n j k :=
    fun k ↦ (Matrix.isSymm_poissonTridiagGreen n).apply j k
  simp_rw [hsymm]
  rw [Matrix.sum_poissonTridiagGreen_row n j, Nat.cast_sub j.isLt.le]
  push_cast; ring

private lemma sum_one_based_mul_poissonTridiagGreen (n : ℕ) (j : Fin n) :
    (∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * Matrix.poissonTridiagGreen n k j) =
      (((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) *
        (((n : ℝ) + 1) + ((j.1 + 1 : ℕ) : ℝ))) / 6 := by
  let D : ℝ := (n : ℝ) + 1
  let v : ℕ → ℝ := fun r ↦ (r : ℝ) * (D ^ 2 - (r : ℝ) ^ 2) / 6
  let vVec : Fin n → ℝ := fun k ↦ v (k.1 + 1)
  let wVec : Fin n → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ)
  have hTv : Matrix.poissonTridiag n *ᵥ vVec = wVec := by
    ext r
    change (∑ k : Fin n, Matrix.poissonTridiag n r k * v (k.1 + 1)) = ((r.1 + 1 : ℕ) : ℝ)
    rw [sum_poissonTridiag_row v (by simp [v]) (by dsimp [v, D]; push_cast; ring) r]
    dsimp [v]; push_cast; ring
  have hGv : (Matrix.poissonTridiagGreen n *ᵥ wVec) j = vVec j := by
    rw [← hTv, Matrix.mulVec_mulVec, Matrix.poissonTridiagGreen_mul_poissonTridiag,
      Matrix.one_mulVec]
  have hlhs : (Matrix.poissonTridiagGreen n *ᵥ wVec) j =
      ∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * Matrix.poissonTridiagGreen n k j := by
    simp only [Matrix.mulVec, dotProduct, wVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(Matrix.isSymm_poissonTridiagGreen n).apply k j, mul_comm]
  rw [← hlhs, hGv]; dsimp [vVec, v, D]; push_cast; ring

private lemma sum_min_mul_poissonTridiagGreen_of_le (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    (∑ k : Fin n, Matrix.poissonTridiagGreen n i k *
        min (((k.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ))) =
      (((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) *
        (3 * ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) + 1 - ((j.1 + 1 : ℕ) : ℝ) ^ 2)) /
        (6 * ((n : ℝ) + 1)) := by
  let D : ℝ := (n : ℝ) + 1
  let J : ℝ := ((j.1 + 1 : ℕ) : ℝ)
  have hD_ne : D ≠ 0 := by dsimp [D]; positivity
  let uLe : ℝ → ℝ := fun r ↦
    r * (D * (D ^ 2 - r ^ 2) - (D - J) * ((D - J) ^ 2 - 1)) / (6 * D)
  let uGe : ℝ → ℝ := fun r ↦ J * (D - r) * (3 * r * D + 1 - J ^ 2) / (6 * D)
  let u : ℕ → ℝ := fun r ↦ if r ≤ j.1 + 1 then uLe (r : ℝ) else uGe (r : ℝ)
  let uVec : Fin n → ℝ := fun k ↦ u (k.1 + 1)
  let mVec : Fin n → ℝ := fun k ↦ min (((k.1 + 1 : ℕ) : ℝ)) J
  have hu0 : u 0 = 0 := by simp [u, uLe]
  have hun : u (n + 1) = 0 := by
    have hjlt := j.isLt
    simp only [u, show ¬ (n + 1 ≤ j.1 + 1) by omega, ↓reduceIte, uGe, D]
    push_cast; field_simp; ring
  have hTu : Matrix.poissonTridiag n *ᵥ uVec = mVec := by
    ext r
    change (∑ k : Fin n, Matrix.poissonTridiag n r k * u (k.1 + 1)) = mVec r
    rw [sum_poissonTridiag_row u hu0 hun r]
    dsimp [mVec]
    rcases lt_trichotomy r.1 j.1 with hrj | hrj | hrj
    · have hmin : min (((r.1 + 1 : ℕ) : ℝ)) J = ((r.1 + 1 : ℕ) : ℝ) :=
        min_eq_left (by dsimp [J]; exact_mod_cast Nat.succ_le_succ hrj.le)
      rw [hmin]
      simp only [u, show r.1 + 1 ≤ j.1 + 1 by omega, show r.1 ≤ j.1 + 1 by omega,
        show r.1 + 2 ≤ j.1 + 1 by omega, ↓reduceIte, uLe]
      push_cast; field_simp; ring
    · have hmin : min (((r.1 + 1 : ℕ) : ℝ)) J = J := by
        rw [hrj]; exact min_self J
      rw [hmin, hrj]
      simp only [u, le_rfl, show j.1 ≤ j.1 + 1 by omega, show ¬ (j.1 + 2 ≤ j.1 + 1) by omega,
        ↓reduceIte, uLe, uGe, J]
      push_cast; field_simp; ring
    · have hmin : min (((r.1 + 1 : ℕ) : ℝ)) J = J :=
        min_eq_right (by dsimp [J]; exact_mod_cast Nat.succ_le_succ hrj.le)
      rw [hmin]
      have hu_ge : ∀ s : ℕ, j.1 + 1 ≤ s → u s = uGe (s : ℝ) := fun s hs ↦ by
        by_cases heq : s = j.1 + 1
        · subst heq; simp only [u, le_rfl, ↓reduceIte, uLe, uGe, J]; push_cast; field_simp; ring
        · simp only [u, show ¬ (s ≤ j.1 + 1) by omega, ↓reduceIte]
      rw [hu_ge (r.1 + 1) (by omega), hu_ge r.1 (by omega), hu_ge (r.1 + 2) (by omega)]
      dsimp [uGe]; push_cast; field_simp; ring
  have hGu : (Matrix.poissonTridiagGreen n *ᵥ mVec) i = uVec i := by
    rw [← hTu, Matrix.mulVec_mulVec, Matrix.poissonTridiagGreen_mul_poissonTridiag,
      Matrix.one_mulVec]
  change (Matrix.poissonTridiagGreen n *ᵥ mVec) i = uGe (((i.1 + 1 : ℕ) : ℝ))
  rw [hGu]
  dsimp [uVec, u]
  by_cases heq : i.1 = j.1
  · rw [heq]; simp only [le_rfl, ↓reduceIte, uLe, uGe, J]; push_cast; field_simp; ring
  · have hnot : ¬ (i.1 + 1 ≤ j.1 + 1) := by have := Fin.le_def.mp hji; omega
    simp only [hnot, ↓reduceIte]

/-! ### 3. Woodbury intermediate matrix `Y = M T⁻¹` and derivation of `T⁻¹ M T⁻¹ = A⁻¹` -/

/-- Constant coefficient `r₀(n, j)` in the Woodbury intermediate matrix `Y = M T⁻¹`. -/
noncomputable def clampedClampedR0 (n : ℕ) (j : Fin n) : ℝ :=
  -(((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) *
      (((n : ℝ) + 1) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) + 1)) /
    ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)

/-- Definitional unfolding of `clampedClampedR0`. -/
theorem clampedClampedR0_def (n : ℕ) (j : Fin n) :
    clampedClampedR0 n j =
      -(((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) *
          (((n : ℝ) + 1) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) + 1)) /
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by rfl

/-- Linear coefficient `r₁(n, j)` in the Woodbury intermediate matrix `Y = M T⁻¹`. -/
noncomputable def clampedClampedR1 (n : ℕ) (j : Fin n) : ℝ :=
  (((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) *
      ((n : ℝ) + 1 - 2 * ((j.1 + 1 : ℕ) : ℝ))) /
    ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)

/-- Definitional unfolding of `clampedClampedR1`. -/
theorem clampedClampedR1_def (n : ℕ) (j : Fin n) :
    clampedClampedR1 n j =
      (((j.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) *
          ((n : ℝ) + 1 - 2 * ((j.1 + 1 : ℕ) : ℝ))) /
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by rfl

/-- Closed-form Woodbury intermediate matrix `Y = M T⁻¹` whose `j`-th column is `y_j = M T_j⁻¹`. -/
noncomputable def clampedClampedY (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (clampedClampedR0 n j +
        (clampedClampedR1 n j - ((j.1 + 1 : ℕ) : ℝ)) * ((i.1 + 1 : ℕ) : ℝ) +
        ((n : ℝ) + 1) * min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ))) /
      ((n : ℝ) + 1)

/-- Definitional unfolding of `clampedClampedY`. -/
theorem clampedClampedY_def (n : ℕ) :
    clampedClampedY n =
      Matrix.of fun i j ↦
        (clampedClampedR0 n j +
            (clampedClampedR1 n j - ((j.1 + 1 : ℕ) : ℝ)) * ((i.1 + 1 : ℕ) : ℝ) +
            ((n : ℝ) + 1) * min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ))) /
          ((n : ℝ) + 1) := by rfl

/-- Entry formula for `clampedClampedY`. -/
@[simp, grind =] theorem clampedClampedY_apply (n : ℕ) (i j : Fin n) :
    clampedClampedY n i j =
      (clampedClampedR0 n j +
          (clampedClampedR1 n j - ((j.1 + 1 : ℕ) : ℝ)) * ((i.1 + 1 : ℕ) : ℝ) +
          ((n : ℝ) + 1) * min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ))) /
        ((n : ℝ) + 1) := by rfl

/-- Upper-triangular entry formula (`i ≤ j`) for `clampedClampedY n`. -/
theorem clampedClampedY_apply_le (n : ℕ) {i j : Fin n} (hij : i ≤ j) :
    clampedClampedY n i j =
      (clampedClampedR0 n j + clampedClampedR1 n j * ((i.1 + 1 : ℕ) : ℝ) +
          ((n : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ)) * ((i.1 + 1 : ℕ) : ℝ)) /
        ((n : ℝ) + 1) := by
  rw [clampedClampedY_apply,
    min_eq_left (show ((i.1 + 1 : ℕ) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.succ_le_succ (Fin.le_def.mp hij))]
  ring

/-- Strictly lower-triangular entry formula (`j < i`) for `clampedClampedY n`. -/
theorem clampedClampedY_apply_gt (n : ℕ) {i j : Fin n} (hji : j < i) :
    clampedClampedY n i j =
      (clampedClampedR0 n j + clampedClampedR1 n j * ((i.1 + 1 : ℕ) : ℝ) +
          ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) * ((j.1 + 1 : ℕ) : ℝ)) /
        ((n : ℝ) + 1) := by
  rw [clampedClampedY_apply,
    min_eq_right (show ((j.1 + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.succ_le_succ (Fin.lt_def.mp hji).le)]
  ring

/-- Entrywise identity
`(clampedClampedM n * (Matrix.poissonTridiag n)⁻¹) i j = clampedClampedY n i j`. -/
theorem clampedClampedM_mul_poissonTridiag_inv_apply (n : ℕ) (i j : Fin n) :
    (clampedClampedM n * (Matrix.poissonTridiag n)⁻¹) i j = clampedClampedY n i j := by
  rw [clampedClampedM_eq_one_add_tildeM, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.inv_poissonTridiag_eq_green, Matrix.mul_apply]
  have hlin : (∑ k : Fin n, clampedClampedTildeM n i k * Matrix.poissonTridiagGreen n k j) =
      (clampedClampedQ0 n + clampedClampedQ1 n * ((i.1 + 1 : ℕ) : ℝ)) *
          (∑ k : Fin n, Matrix.poissonTridiagGreen n k j) +
        (clampedClampedQ1 n + clampedClampedQ2 n * ((i.1 + 1 : ℕ) : ℝ)) *
          (∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * Matrix.poissonTridiagGreen n k j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [clampedClampedTildeM_apply]; ring
  rw [hlin, sum_poissonTridiagGreen_col, sum_one_based_mul_poissonTridiagGreen,
    Matrix.poissonTridiagGreen_apply, clampedClampedY_apply]
  have hmax : ((n - max i.1 j.1 : ℕ) : ℝ) =
      (n : ℝ) + 1 - max (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ)) := by
    have hle : max i.1 j.1 ≤ n := max_le i.isLt.le j.isLt.le
    rw [Nat.cast_sub hle]
    rcases le_total i.1 j.1 with hij | hji
    · rw [max_eq_right hij, max_eq_right (show ((i.1 + 1 : ℕ) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) by
        exact_mod_cast Nat.succ_le_succ hij)]; push_cast; ring
    · rw [max_eq_left hji, max_eq_left (show ((j.1 + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) by
        exact_mod_cast Nat.succ_le_succ hji)]; push_cast; ring
  have hmin_eq : min ((i.1 : ℝ) + 1) ((j.1 : ℝ) + 1) =
      min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ)) := by push_cast; rfl
  have hminmax : min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ)) *
      max (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ)) =
      ((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := min_mul_max _ _
  rw [hmax, hmin_eq]
  have hG : min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ)) *
      ((n : ℝ) + 1 - max (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ))) =
      ((n : ℝ) + 1) * min (((i.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ)) -
        ((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := by
    rw [mul_sub, hminmax]; ring
  rw [hG, clampedClampedQ0_def, clampedClampedQ1_def, clampedClampedQ2_def,
    clampedClampedR0_def, clampedClampedR1_def]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp; ring

/-- Matrix identity `clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ = clampedClampedY n`. -/
theorem clampedClampedM_mul_poissonTridiag_inv (n : ℕ) :
    clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ = clampedClampedY n := by
  ext i j; exact clampedClampedM_mul_poissonTridiag_inv_apply n i j

/-- Lower-triangular entry identity `((Matrix.poissonTridiag n)⁻¹ * clampedClampedY n) i j =
clampedClampedInvMat n i j` for `j ≤ i`, matching the three-term Woodbury expansion. -/
theorem poissonTridiag_inv_mul_clampedClampedY_apply_ge (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    ((Matrix.poissonTridiag n)⁻¹ * clampedClampedY n) i j = clampedClampedInvMat n i j := by
  rw [Matrix.inv_poissonTridiag_eq_green, Matrix.mul_apply]
  have hD_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hQ_ne : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hsplit : (∑ k : Fin n, Matrix.poissonTridiagGreen n i k * clampedClampedY n k j) =
      (clampedClampedR0 n j / ((n : ℝ) + 1)) * (∑ k : Fin n, Matrix.poissonTridiagGreen n i k) +
      ((clampedClampedR1 n j - ((j.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) + 1)) *
        (∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * Matrix.poissonTridiagGreen n k i) +
      (∑ k : Fin n, Matrix.poissonTridiagGreen n i k *
        min (((k.1 + 1 : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [clampedClampedY_apply, (Matrix.isSymm_poissonTridiagGreen n).apply k i]
    field_simp
  have hrow : (∑ k : Fin n, Matrix.poissonTridiagGreen n i k) =
      (((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ))) / 2 := by
    rw [Matrix.sum_poissonTridiagGreen_row n i, Nat.cast_sub i.isLt.le]; push_cast; ring
  rw [hsplit, hrow, sum_one_based_mul_poissonTridiagGreen n i,
    sum_min_mul_poissonTridiagGreen_of_le n hji, clampedClampedInvMat_apply_ge n hji,
    clampedClampedR0_def, clampedClampedR1_def, clampedClampedBeta_def, clampedClampedEps_def,
    clampedClampedAlpha_def]
  field_simp; ring

/-- Matrix identity `(Matrix.poissonTridiag n)⁻¹ * clampedClampedY n = clampedClampedInvMat n`. -/
theorem poissonTridiag_inv_mul_clampedClampedY (n : ℕ) :
    (Matrix.poissonTridiag n)⁻¹ * clampedClampedY n = clampedClampedInvMat n := by
  have hsymm : ((Matrix.poissonTridiag n)⁻¹ * clampedClampedY n).IsSymm := by
    rw [← clampedClampedM_mul_poissonTridiag_inv, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, (isSymm_poissonTridiag_inv n).eq, (isSymm_clampedClampedM n).eq,
      Matrix.mul_assoc]
  ext i j
  rcases le_total j i with hji | hij
  · exact poissonTridiag_inv_mul_clampedClampedY_apply_ge n hji
  · rw [hsymm.apply, (isSymm_clampedClampedInvMat n).apply]
    exact poissonTridiag_inv_mul_clampedClampedY_apply_ge n hij

/-- Woodbury factorization identity
`(Matrix.poissonTridiag n)⁻¹ * clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ =
clampedClampedInvMat n`. -/
theorem poissonTridiag_inv_mul_clampedClampedM_mul_poissonTridiag_inv (n : ℕ) :
    (Matrix.poissonTridiag n)⁻¹ * clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ =
      clampedClampedInvMat n := by
  rw [Matrix.mul_assoc, clampedClampedM_mul_poissonTridiag_inv,
    poissonTridiag_inv_mul_clampedClampedY]

/-! ### 4. Direct stencil verification, exact inverse, symmetry, and centrosymmetry -/

private def ccFirstStencilNum (N I J : ℝ) : ℝ :=
  6 * (N + 1 - J) *
    ((2 - 2 * (N + 1 - J) ^ 2 + 3 * (N + 1 - J) * (N + 1)) * I -
      (1 + (N + 1 - J) * (N + 1)) * J)

private def ccFirstStencilNumGe (N I J : ℝ) : ℝ :=
  6 * J *
    ((3 * (N + 1) * J - 2 * (J ^ 2 - 1)) * (N + 1 - I) -
      (N + 1 - J) * (1 + (N + 1) * J))

private lemma clampedClampedU_mul_transpose_apply (n : ℕ) (i j : Fin n) :
    (clampedClampedU n * (clampedClampedU n)ᵀ) i j =
      if i.1 = j.1 then (if i.1 = 0 then 2 else 0) + (if i.1 + 1 = n then 2 else 0) else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, clampedClampedU_apply, Fin.val_zero, Fin.val_one, one_ne_zero,
    ↓reduceIte]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  split_ifs <;> first | omega | (simp only [mul_zero, zero_mul, add_zero, zero_add, hsq])

private lemma poissonTridiag_mul_clampedClampedInvMat_apply (n : ℕ) (i j : Fin n) :
    (Matrix.poissonTridiag n * clampedClampedInvMat n) i j =
      (if i.1 ≤ j.1 then ccFirstStencilNum (n : ℝ) ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ)
       else ccFirstStencilNumGe (n : ℝ) ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ)) /
        ccInvDen n := by
  rw [Matrix.mul_apply]
  let N : ℝ := (n : ℝ)
  let J : ℝ := ((j.1 + 1 : ℕ) : ℝ)
  let f : ℕ → ℝ := fun r ↦
    (if r ≤ j.1 + 1 then ccInvNumGe N J (r : ℝ) else ccInvNumGe N (r : ℝ) J) / ccInvDen n
  have hf0 : f 0 = 0 := by simp [f, ccInvNumGe]
  have hfn : f (n + 1) = 0 := by
    have hj := j.isLt; simp [f, show ¬ (n + 1 ≤ j.1 + 1) by omega, ccInvNumGe, N]
  have hfk : ∀ k : Fin n, clampedClampedInvMat n k j = f (k.1 + 1) := fun k ↦ by
    rw [clampedClampedInvMat_eq_num_div]; dsimp [f, N, J]
    by_cases hjk : j.1 ≤ k.1
    · by_cases heq : k.1 = j.1
      · rw [heq]; simp
      · simp [hjk, show ¬ (k.1 + 1 ≤ j.1 + 1) by omega]
    · simp [hjk, show k.1 + 1 ≤ j.1 + 1 by omega]
  simp_rw [hfk]
  rw [sum_poissonTridiag_row f hf0 hfn i]
  have hden_ne : ccInvDen n ≠ 0 := (ccInvDen_pos n).ne'
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · simp only [show i.1 ≤ j.1 by omega, ↓reduceIte, f, show i.1 + 1 ≤ j.1 + 1 by omega,
      show i.1 ≤ j.1 + 1 by omega, show i.1 + 2 ≤ j.1 + 1 by omega, ccInvNumGe,
      ccFirstStencilNum, N, J]
    push_cast; field_simp; ring
  · rw [hij]
    simp only [le_rfl, ↓reduceIte, f, show j.1 ≤ j.1 + 1 by omega,
      show ¬ (j.1 + 2 ≤ j.1 + 1) by omega, ccInvNumGe, ccFirstStencilNum, N, J]
    push_cast; field_simp; ring
  · have hf_ge : ∀ r : ℕ, j.1 + 1 ≤ r → f r = ccInvNumGe N (r : ℝ) J / ccInvDen n :=
      fun r hr ↦ by
        by_cases heq : r = j.1 + 1
        · subst heq; simp [f, J]
        · simp [f, show ¬ (r ≤ j.1 + 1) by omega]
    rw [ite_eq_right_iff.mpr (by omega), hf_ge (i.1 + 1) (by omega), hf_ge i.1 (by omega),
      hf_ge (i.1 + 2) (by omega)]
    dsimp [ccInvNumGe, ccFirstStencilNumGe, N, J]; push_cast; field_simp; ring

/-- Direct stencil verification of the right inverse identity
`clampedClampedMat n * clampedClampedInvMat n = 1`. -/
theorem clampedClampedMat_mul_clampedClampedInvMat (n : ℕ) :
    clampedClampedMat n * clampedClampedInvMat n = 1 := by
  rw [clampedClampedMat_eq_poissonTridiag_sq_add, Matrix.add_mul, sq, Matrix.mul_assoc]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  let N : ℝ := (n : ℝ)
  let J : ℝ := ((j.1 + 1 : ℕ) : ℝ)
  let g : ℕ → ℝ := fun r ↦
    (if r ≤ j.1 + 1 then ccFirstStencilNum N (r : ℝ) J
     else ccFirstStencilNumGe N (r : ℝ) J) / ccInvDen n
  have hgk : ∀ k : Fin n,
      (Matrix.poissonTridiag n * clampedClampedInvMat n) k j = g (k.1 + 1) := fun k ↦ by
    rw [poissonTridiag_mul_clampedClampedInvMat_apply]
    dsimp [g, N, J]; simp only [show (k.1 + 1 ≤ j.1 + 1) ↔ (k.1 ≤ j.1) by omega]
  simp_rw [hgk]
  rw [sum_poissonTridiag_row_gen g i]
  have hUU : (∑ k : Fin n,
      (clampedClampedU n * (clampedClampedU n)ᵀ) i k * clampedClampedInvMat n k j) =
      ((if i.1 = 0 then 2 else 0) + (if i.1 + 1 = n then 2 else 0)) *
        clampedClampedInvMat n i j := by
    have hpt : ∀ k : Fin n,
        (clampedClampedU n * (clampedClampedU n)ᵀ) i k * clampedClampedInvMat n k j =
          if k = i then
            ((if i.1 = 0 then 2 else 0) + (if i.1 + 1 = n then 2 else 0)) *
              clampedClampedInvMat n i j
          else 0 := fun k ↦ by
      rw [clampedClampedU_mul_transpose_apply]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    simp_rw [hpt]; simp
  rw [hUU]
  have hden_ne : ccInvDen n ≠ 0 := (ccInvDen_pos n).ne'
  have hi := i.isLt; have hj := j.isLt
  have hbd0 : (if i.1 = 0 then g 0 else 0) +
      (if i.1 = 0 then (2 : ℝ) else 0) * clampedClampedInvMat n i j = 0 := by
    by_cases hi0 : i.1 = 0
    · rw [clampedClampedInvMat_eq_num_div]
      simp only [hi0, zero_le, zero_add, Nat.cast_one, ↓reduceIte, g, ccFirstStencilNum,
        ccInvNumGe, N, J]
      by_cases hj0 : j.1 ≤ 0
      · have hjeq : j.1 = 0 := by omega
        simp only [hjeq, le_rfl, zero_add, Nat.cast_one, ↓reduceIte]; field_simp; ring
      · simp only [hj0, ↓reduceIte]; field_simp; ring
    · simp [hi0]
  have hbdn : (if i.1 + 1 = n then g (n + 1) else 0) +
      (if i.1 + 1 = n then (2 : ℝ) else 0) * clampedClampedInvMat n i j = 0 := by
    by_cases hin : i.1 + 1 = n
    · rw [clampedClampedInvMat_eq_num_div]
      simp only [hin, show j.1 ≤ i.1 by omega, show ¬ (n + 1 ≤ j.1 + 1) by omega, ↓reduceIte, g,
        ccFirstStencilNumGe, ccInvNumGe, N, J]
      push_cast; field_simp; ring
    · simp [hin]
  have hcomb :
      2 * g (i.1 + 1) - g i.1 - g (i.1 + 2) +
          (if i.1 = 0 then g 0 else 0) + (if i.1 + 1 = n then g (n + 1) else 0) +
        ((if i.1 = 0 then 2 else 0) + (if i.1 + 1 = n then 2 else 0)) *
          clampedClampedInvMat n i j =
      2 * g (i.1 + 1) - g i.1 - g (i.1 + 2) := by linarith [hbd0, hbdn]
  rw [hcomb]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte, g, show i.1 + 1 ≤ j.1 + 1 by omega,
      show i.1 ≤ j.1 + 1 by omega, show i.1 + 2 ≤ j.1 + 1 by omega, ccFirstStencilNum, N, J]
    push_cast; field_simp; ring
  · have heq : i = j := Fin.ext hij; subst heq
    simp only [↓reduceIte, g, le_rfl, show i.1 ≤ i.1 + 1 by omega,
      show ¬ (i.1 + 2 ≤ i.1 + 1) by omega, ccFirstStencilNum, ccFirstStencilNumGe, ccInvDen, N, J]
    push_cast; field_simp; ring
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    have hg_ge : ∀ r : ℕ, j.1 + 1 ≤ r → g r = ccFirstStencilNumGe N (r : ℝ) J / ccInvDen n :=
      fun r hr ↦ by
        by_cases heq : r = j.1 + 1
        · subst heq
          simp only [g, le_rfl, ↓reduceIte, ccFirstStencilNum, ccFirstStencilNumGe, J]
          field_simp; ring
        · simp [g, show ¬ (r ≤ j.1 + 1) by omega]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hg_ge (i.1 + 1) (by omega),
      hg_ge i.1 (by omega), hg_ge (i.1 + 2) (by omega)]
    dsimp [ccFirstStencilNumGe, N, J]; push_cast; field_simp; ring

/-- Left inverse identity `clampedClampedInvMat n * clampedClampedMat n = 1`. -/
theorem clampedClampedInvMat_mul_clampedClampedMat (n : ℕ) :
    clampedClampedInvMat n * clampedClampedMat n = 1 := by
  have h := congr_arg Matrix.transpose (clampedClampedMat_mul_clampedClampedInvMat n)
  rwa [Matrix.transpose_mul, (isSymm_clampedClampedInvMat n).eq,
    (isSymm_clampedClampedMat n).eq, Matrix.transpose_one] at h

/-- Exact closed-form inverse `(clampedClampedMat n)⁻¹ = clampedClampedInvMat n`
(Theorem `\ref{AccPositive}`). -/
theorem clampedClampedMat_inv_eq (n : ℕ) :
    (clampedClampedMat n)⁻¹ = clampedClampedInvMat n :=
  Matrix.inv_eq_right_inv (clampedClampedMat_mul_clampedClampedInvMat n)

/-- Equivalence of the Woodbury factorization and the closed-form inverse formula. -/
theorem clampedClampedMat_inv_woodbury_fac_eq_invMat (n : ℕ) :
    (Matrix.poissonTridiag n)⁻¹ * clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ =
      clampedClampedInvMat n := by
  rw [← clampedClampedMat_inv_eq_woodbury_fac, clampedClampedMat_inv_eq]

/-- Symmetry of `(clampedClampedMat n)⁻¹`. -/
theorem isSymm_clampedClampedMat_inv (n : ℕ) : ((clampedClampedMat n)⁻¹).IsSymm := by
  rw [clampedClampedMat_inv_eq]; exact isSymm_clampedClampedInvMat n

/-- `(clampedClampedMat n)⁻¹` is centrosymmetric (`Matrix.IsCentrosymmetric`). -/
theorem isCentrosymmetric_clampedClampedMat_inv (n : ℕ) :
    ((clampedClampedMat n)⁻¹).IsCentrosymmetric := by
  rw [clampedClampedMat_inv_eq]; exact isCentrosymmetric_clampedClampedInvMat n

/-- Entrywise centrosymmetry of `(clampedClampedMat n)⁻¹`. -/
theorem clampedClampedMat_inv_rev (n : ℕ) (i j : Fin n) :
    (clampedClampedMat n)⁻¹ i.rev j.rev = (clampedClampedMat n)⁻¹ i j := by
  rw [clampedClampedMat_inv_eq, clampedClampedInvMat_rev]

/-! ### 5. Strict entrywise positivity of `(clampedClampedMat n)⁻¹` -/

/-- Strict positivity of `clampedClampedAlpha n i` (`α ≥ 1 > 0`). -/
theorem clampedClampedAlpha_pos (n : ℕ) (i : Fin n) : 0 < clampedClampedAlpha n i := by
  rw [clampedClampedAlpha_def]
  have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  linarith

/-- Strict positivity of `clampedClampedBeta n i j`. -/
theorem clampedClampedBeta_pos (n : ℕ) (i j : Fin n) : 0 < clampedClampedBeta n i j := by
  rw [clampedClampedBeta_def]; have hα := clampedClampedAlpha_pos n i; positivity

/-- Strict positivity of `clampedClampedEps n i j` for `j ≤ i`. -/
theorem clampedClampedEps_pos_of_le (n : ℕ) {i j : Fin n} (hji : j ≤ i) :
    0 < clampedClampedEps n i j := by
  rw [clampedClampedEps_def]
  have hα := clampedClampedAlpha_pos n i
  have hij : ((j.1 + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Fin.le_def.mp hji)
  have hdiff : 0 ≤ ((i.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := sub_nonneg.mpr hij
  positivity

/-- Strict entrywise positivity of `clampedClampedInvMat n`. -/
theorem clampedClampedInvMat_pos (n : ℕ) (i j : Fin n) : 0 < clampedClampedInvMat n i j := by
  have hge : ∀ a b : Fin n, b ≤ a → 0 < clampedClampedInvMat n a b := fun a b hba ↦ by
    rw [clampedClampedInvMat_apply_ge n hba]
    have hβ := clampedClampedBeta_pos n a b
    have hε := clampedClampedEps_pos_of_le n hba
    have hb1 : (1 : ℝ) ≤ ((b.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le b.1)
    have hsq : 0 ≤ ((b.1 + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hα2 : 0 ≤ 2 * (clampedClampedAlpha n a) ^ 2 + 1 := by positivity
    exact mul_pos hβ (add_pos_of_pos_of_nonneg hε (mul_nonneg hsq hα2))
  rcases le_total j i with hji | hij
  · exact hge i j hji
  · rw [(isSymm_clampedClampedInvMat n).apply]; exact hge j i hij

/-- Strict entrywise positivity of `(clampedClampedMat n)⁻¹` (Theorem `\ref{AccPositive}`). -/
theorem clampedClampedMat_inv_pos (n : ℕ) (i j : Fin n) : 0 < (clampedClampedMat n)⁻¹ i j := by
  rw [clampedClampedMat_inv_eq]; exact clampedClampedInvMat_pos n i j

end Papers.arxiv_2104_02280
