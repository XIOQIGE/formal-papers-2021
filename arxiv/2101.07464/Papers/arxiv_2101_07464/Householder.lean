module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.HaarFactorization.HaarMeasure

import Mathlib.Tactic.Ring

/-!
# Householder Reflectors, Prefix Products, and Ensemble Invariance

Formalization of vector slicing (`sliceVec`, ``), real and complex Householder
reflectors (`paperRealHouseholder`, `paperComplexHouseholder`, ``,
``) with an explicit counterexample to the literal `0`-for-negative sign
typo (`paperRealHouseholderLiteral_counterexample`), prefix reflector product calculi
(`prefixProdLeft`, `prefixProdRight`, `unitaryPrefixProdLeft`, `unitaryPrefixProdRight`),
suffix-zero invariance (`blockTailMatrix_mulVec_of_suffixZero`,
`genHouseholder_mulVec_of_suffixZero`, `single_dotProduct_of_suffixZero`,
`star_single_dotProduct_of_suffixZero`), and Ginibre/Haar ensemble invariance
(`ginibre_inv_real`, `ginibre_inv_complex`, `eq_haarProb_iff_isMulLeftInvariant`,
`haarProb_map_mul_right`) from `arXiv:2101.07464`, proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix

/-! ### Vector slicing (``) -/

section Slicing

/-- Slice `sliceVec r s v` extracting coordinates `[r, min s n)` of `v : Fin n → 𝕜`. -/
def sliceVec {𝕜 : Type*} {n : ℕ} (r s : ℕ) (v : Fin n → 𝕜) : Fin (min s n - r) → 𝕜 :=
  fun t ↦ v ⟨r + t.1, by omega⟩
/-- Definitional expansion of `sliceVec`. -/
theorem sliceVec_def {𝕜 : Type*} {n : ℕ} (r s : ℕ) (v : Fin n → 𝕜) :
    sliceVec r s v = fun t : Fin (min s n - r) ↦ v ⟨r + t.1, by omega⟩ := (rfl)
/-- Entrywise evaluation of `sliceVec`. -/
@[simp] theorem sliceVec_apply {𝕜 : Type*} {n : ℕ} (r s : ℕ) (v : Fin n → 𝕜)
    (t : Fin (min s n - r)) : sliceVec r s v t = v ⟨r + t.1, by omega⟩ := (rfl)

/-- Full-tail slicing `sliceVec r n v` agrees with `vecTail r v` under `Fin.cast`. -/
theorem sliceVec_eq_vecTail {𝕜 : Type*} {n : ℕ} (r : ℕ) (v : Fin n → 𝕜) (t : Fin (n - r)) :
    sliceVec r n v (t.cast (by simp)) = vecTail r v t := by rw [sliceVec_apply, vecTail_apply]; rfl

/-- Measurability of `sliceVec r s`. -/
theorem measurable_sliceVec {𝕜 : Type*} [MeasurableSpace 𝕜] {n : ℕ} (r s : ℕ) :
    Measurable (sliceVec (𝕜 := 𝕜) (n := n) r s) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (⟨r + t.1, by omega⟩ : Fin n)

end Slicing

/-! ### Real Householder reflector (``) & erratum -/

section RealHouseholder

/-- Sign function `paperSign x = 1` for `x ≥ 0` and `-1` for `x < 0`. -/
def paperSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
/-- Definitional expansion of `paperSign`. -/
theorem paperSign_def (x : ℝ) : paperSign x = if 0 ≤ x then 1 else -1 := (rfl)
/-- `paperSign x = 1` for `0 ≤ x`. -/
@[simp] theorem paperSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : paperSign x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
/-- `paperSign x = -1` for `x < 0`. -/
@[simp] theorem paperSign_of_neg {x : ℝ} (hx : x < 0) : paperSign x = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
/-- `paperSign x * paperSign x = 1`. -/
@[simp] theorem paperSign_mul_self (x : ℝ) : paperSign x * paperSign x = 1 := by
  rw [paperSign_def]; split_ifs <;> norm_num

/-- `paperSign x * x = ‖x‖`. -/
theorem paperSign_mul_eq_norm (x : ℝ) : paperSign x * x = ‖x‖ := by
  rw [paperSign_def, Real.norm_eq_abs]; split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
  · rw [neg_one_mul, abs_of_neg (not_le.mp hx)]

/-- Over `ℝ`, `paperSign x` coincides with `ProbabilityTheory.unitPhase x`. -/
theorem paperSign_eq_unitPhase (x : ℝ) : paperSign x = unitPhase x := by
  rw [unitPhase_def]; by_cases hx0 : x = 0
  · subst hx0; simp
  · simp only [hx0, ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [paperSign_of_neg hlt, abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne]
    · rw [paperSign_of_nonneg hgt.le, abs_of_pos hgt, inv_mul_cancel₀ hgt.ne']

/-- Real Householder reflector from `` (`1` at `v = 0`). -/
def paperRealHouseholder {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  if v = 0 then 1
  else let s := paperSign (v 0)
    let u := v + (s * vecL2Norm v) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)
    (-s) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u)
/-- Definitional expansion of `paperRealHouseholder`. -/
theorem paperRealHouseholder_def {m : ℕ} (v : Fin (m + 1) → ℝ) :
    paperRealHouseholder v = if v = 0 then 1 else let s := paperSign (v 0)
      let u := v + (s * vecL2Norm v) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)
      (-s) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u) := (rfl)
/-- `paperRealHouseholder 0 = 1`. -/
@[simp] theorem paperRealHouseholder_zero {m : ℕ} :
    paperRealHouseholder (0 : Fin (m + 1) → ℝ) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- `paperRealHouseholder v` coincides identically with `ProbabilityTheory.householderUnit v`. -/
theorem paperRealHouseholder_eq_householderUnit {m : ℕ} (v : Fin (m + 1) → ℝ) :
    paperRealHouseholder v = householderUnit v := by
  rw [paperRealHouseholder_def, householderUnit_def]; by_cases hv : v = 0
  · subst hv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    set r := vecL2Norm v; set s := paperSign (v 0)
    set u := v + (s * r) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)
    have hvv : v ⬝ᵥ v = r ^ 2 := by
      rw [vecL2Norm_sq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    have huu : u ⬝ᵥ u = 2 * r * (r + ‖v 0‖) := by
      dsimp only [u]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hvv, dotProduct_single, mul_one, single_dotProduct, one_mul, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_same]
      calc r ^ 2 + s * r * v 0 + s * r * (v 0 + s * r)
          = r ^ 2 + 2 * r * (s * v 0) + (s * s) * (r * r) := by ring
        _ = 2 * r * (r + ‖v 0‖) := by
          rw [paperSign_mul_eq_norm (v 0), paperSign_mul_self (v 0)]; ring
    dsimp only; simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial]
    rw [← paperSign_eq_unitPhase (v 0), huu, smul_smul, div_eq_mul_inv]

/-- Literal transcription of the `0`-for-negative sign typo near ``. -/
def paperRealHouseholderLiteral {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  if v = 0 then 1
  else let s : ℝ := if 0 ≤ v 0 then 1 else 0
    let u := v + (s * vecL2Norm v) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)
    (-s) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u)
/-- Definitional expansion of `paperRealHouseholderLiteral`. -/
theorem paperRealHouseholderLiteral_def {m : ℕ} (v : Fin (m + 1) → ℝ) :
    paperRealHouseholderLiteral v = if v = 0 then 1 else let s : ℝ := if 0 ≤ v 0 then 1 else 0
      let u := v + (s * vecL2Norm v) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)
      (-s) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u) := (rfl)

/-- Counterexample for `README.md#formalization-notes`: on `v = ![-1, 0]`,
`paperRealHouseholderLiteral v` vanishes,
fails orthogonality, and fails `H(v) v = ‖v‖ e₀`. -/
theorem paperRealHouseholderLiteral_counterexample :
    let v : Fin 2 → ℝ := ![(-1 : ℝ), 0]
    paperRealHouseholderLiteral v = 0 ∧
      paperRealHouseholderLiteral v ∉ Matrix.unitaryGroup (Fin 2) ℝ ∧
      paperRealHouseholderLiteral v *ᵥ v ≠ vecL2Norm v • Pi.single (0 : Fin 2) (1 : ℝ) := by
  intro v
  have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h 0
  have hzero : paperRealHouseholderLiteral v = 0 := by
    rw [paperRealHouseholderLiteral_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv0]
    dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [v])]; simp
  refine ⟨hzero, ?_, ?_⟩
  · rw [hzero, Matrix.mem_unitaryGroup_iff]; intro h1; simpa using congr_fun (congr_fun h1 0) 0
  · rw [hzero, Matrix.zero_mulVec, vecL2Norm_def,
      show (∑ i : Fin 2, ‖v i‖ ^ 2) = 1 by simp [Fin.sum_univ_two, v], Real.sqrt_one]
    intro heq; simpa using congr_fun heq 0

end RealHouseholder

/-! ### Complex Householder reflector (``) -/

section ComplexHouseholder

/-- Complex Householder reflector from `` (`1` when `v = 0`). -/
def paperComplexHouseholder {m : ℕ} (v : Fin (m + 1) → ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  if v = 0 then 1
  else let r := ‖v 0‖ / vecL2Norm v; let eθ := unitPhase (v 0)
    let w := ((vecL2Norm v : ℝ)⁻¹ : ℂ) • v + eθ • Pi.single (0 : Fin (m + 1)) (1 : ℂ)
    (-star eθ) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
      (((1 + r : ℝ) : ℂ)⁻¹) • Matrix.vecMulVec w (star w))
/-- Definitional expansion of `paperComplexHouseholder`. -/
theorem paperComplexHouseholder_def {m : ℕ} (v : Fin (m + 1) → ℂ) :
    paperComplexHouseholder v = if v = 0 then 1
      else let r := ‖v 0‖ / vecL2Norm v; let eθ := unitPhase (v 0)
        let w := ((vecL2Norm v : ℝ)⁻¹ : ℂ) • v + eθ • Pi.single (0 : Fin (m + 1)) (1 : ℂ)
        (-star eθ) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
          (((1 + r : ℝ) : ℂ)⁻¹) • Matrix.vecMulVec w (star w)) := (rfl)
/-- `paperComplexHouseholder 0 = 1`. -/
@[simp] theorem paperComplexHouseholder_zero {m : ℕ} :
    paperComplexHouseholder (0 : Fin (m + 1) → ℂ) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- `paperComplexHouseholder v` coincides identically with `ProbabilityTheory.householderUnit v`. -/
theorem paperComplexHouseholder_eq_householderUnit {m : ℕ} (v : Fin (m + 1) → ℂ) :
    paperComplexHouseholder v = householderUnit v := by
  rw [paperComplexHouseholder_def, householderUnit_def]; by_cases hv : v = 0
  · subst hv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    set nrm := vecL2Norm v; set eθ := unitPhase (v 0)
    set w := ((nrm : ℝ)⁻¹ : ℂ) • v + eθ • Pi.single (0 : Fin (m + 1)) (1 : ℂ)
    set u := v + (eθ * (nrm : ℂ)) • Pi.single (0 : Fin (m + 1)) (1 : ℂ)
    have hnrm_pos : 0 < nrm :=
      lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm (mt vecL2Norm_eq_zero.mp hv))
    have hnrm_ne : (nrm : ℂ) ≠ 0 := by exact_mod_cast hnrm_pos.ne'
    have hsum_ne : (nrm : ℂ) + (‖v 0‖ : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos_of_pos_of_nonneg hnrm_pos (norm_nonneg (v 0))).ne'
    have hw_eq : w = ((nrm : ℂ)⁻¹) • u := by
      ext i; simp only [w, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hnrm_ne]
    have hP : Matrix.vecMulVec w (star w) =
        ((nrm : ℂ)⁻¹ * (nrm : ℂ)⁻¹) • Matrix.vecMulVec u (star u) := by
      ext i j; simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hw_eq,
        Pi.star_apply, Pi.smul_apply, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      ring
    have hcoeff : (((1 + ‖v 0‖ / nrm : ℝ) : ℂ)⁻¹) * ((nrm : ℂ)⁻¹ * (nrm : ℂ)⁻¹) =
        (2 : ℂ) * (((2 * nrm * (nrm + ‖v 0‖) : ℝ) : ℂ)⁻¹) := by
      push_cast; field_simp [hnrm_ne, hsum_ne]
    dsimp only; simp only [Complex.coe_algebraMap]; rw [hP, smul_smul, hcoeff, ← smul_smul]

/-- `paperComplexHouseholder v` is unitary. -/
theorem paperComplexHouseholder_mem_unitaryGroup {m : ℕ} (v : Fin (m + 1) → ℂ) :
    paperComplexHouseholder v ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
  rw [paperComplexHouseholder_eq_householderUnit, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose]; exact householderUnit_mul_conjTranspose v

/-- `paperComplexHouseholder v *ᵥ v = ‖v‖₂ • e₀` (``). -/
theorem paperComplexHouseholder_mulVec {m : ℕ} (v : Fin (m + 1) → ℂ) :
    paperComplexHouseholder v *ᵥ v =
      ((vecL2Norm v : ℝ) : ℂ) • Pi.single (0 : Fin (m + 1)) (1 : ℂ) := by
  rw [paperComplexHouseholder_eq_householderUnit]; exact householderUnit_mulVec v

/-- `(paperComplexHouseholder v)ᴴ *ᵥ e₀ = v / ‖v‖₂` for `v ≠ 0`
(``). -/
theorem paperComplexHouseholder_conjTranspose_mulVec_single_zero {m : ℕ} {v : Fin (m + 1) → ℂ}
    (hv : v ≠ 0) : (paperComplexHouseholder v)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ) =
      ((vecL2Norm v : ℝ)⁻¹ : ℂ) • v := by
  rw [paperComplexHouseholder_eq_householderUnit]
  exact conjTranspose_householderUnit_mulVec_single_zero hv

/-- Real vectors `v` specialize `paperComplexHouseholder` to `(paperRealHouseholder v).map (↑)`. -/
theorem paperComplexHouseholder_real_eq {m : ℕ} (v : Fin (m + 1) → ℝ) :
    paperComplexHouseholder (fun i ↦ (v i : ℂ)) = (paperRealHouseholder v).map Complex.ofReal := by
  rw [paperComplexHouseholder_eq_householderUnit, paperRealHouseholder_eq_householderUnit]
  let vc : Fin (m + 1) → ℂ := fun i ↦ (v i : ℂ)
  change householderUnit vc = (householderUnit v).map Complex.ofReal; by_cases hv : v = 0
  · subst hv; have hvc : vc = 0 := funext fun i ↦ by simp [vc]
    rw [hvc]; ext i j; simp only [householderUnit_def, ↓reduceIte, Matrix.map_apply]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hvc : vc ≠ 0 := fun h ↦ hv (funext fun i ↦ Complex.ofReal_injective (congr_fun h i))
    have hnorm : vecL2Norm vc = vecL2Norm v := by simp [vecL2Norm_def, vc]
    have hphase : unitPhase (vc 0) = ((unitPhase (𝕜 := ℝ) (v 0) : ℝ) : ℂ) := by
      by_cases hv0 : v 0 = 0
      · simp [vc, hv0, unitPhase_def]
      · have hvc0 : vc 0 ≠ 0 := by simp [vc, hv0]
        simp only [unitPhase_def, hv0, hvc0, ↓reduceIte, vc, Complex.norm_real,
          RCLike.ofReal_real_eq_id, id_eq, Complex.coe_algebraMap]; push_cast; rfl
    rw [householderUnit_def, householderUnit_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvc,
      ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    have he0 (k : Fin (m + 1)) : (Pi.single (0 : Fin (m + 1)) (1 : ℂ) : Fin (m + 1) → ℂ) k =
        ((Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Fin (m + 1) → ℝ) k : ℂ) := by
      by_cases hk : k = 0 <;> simp [hk]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, hnorm, vc,
      Complex.norm_real, Complex.coe_algebraMap, RCLike.ofReal_real_eq_id, id_eq]
    rw [hphase, he0 i, he0 j]; simp only [RCLike.star_def, Complex.conj_ofReal]
    by_cases hij : i = j <;> simp [hij]

end ComplexHouseholder

/-! ### Prefix products of reflectors and suffix-zero invariance -/

section PrefixProducts

variable {𝕜 : Type*}

section Semiring

variable [Semiring 𝕜]

/-- Left-to-right prefix product `M 0 * M 1 * ... * M (k - 1)`. -/
def prefixProdLeft {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) : ℕ → Matrix (Fin n) (Fin n) 𝕜
  | 0 => 1
  | k + 1 => prefixProdLeft M k * M k
/-- `prefixProdLeft M 0 = 1`. -/
@[simp] theorem prefixProdLeft_zero {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) :
    prefixProdLeft M 0 = 1 := (rfl)
/-- Stepping identity `prefixProdLeft M (k + 1) = prefixProdLeft M k * M k`. -/
@[simp] theorem prefixProdLeft_step {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    prefixProdLeft M (k + 1) = prefixProdLeft M k * M k := (rfl)

/-- Right-to-left prefix product `M (k - 1) * ... * M 1 * M 0`. -/
def prefixProdRight {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) : ℕ → Matrix (Fin n) (Fin n) 𝕜
  | 0 => 1
  | k + 1 => M k * prefixProdRight M k
/-- `prefixProdRight M 0 = 1`. -/
@[simp] theorem prefixProdRight_zero {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) :
    prefixProdRight M 0 = 1 := (rfl)
/-- Stepping identity `prefixProdRight M (k + 1) = M k * prefixProdRight M k`. -/
@[simp] theorem prefixProdRight_step {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    prefixProdRight M (k + 1) = M k * prefixProdRight M k := (rfl)

/-- Congruence for `prefixProdLeft` on the first `k` factors. -/
theorem prefixProdLeft_congr {n : ℕ} {M N : ℕ → Matrix (Fin n) (Fin n) 𝕜} {k : ℕ}
    (h : ∀ j, j < k → M j = N j) : prefixProdLeft M k = prefixProdLeft N k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih fun j hj ↦ h j (by omega), h k (by omega)]

/-- Congruence for `prefixProdRight` on the first `k` factors. -/
theorem prefixProdRight_congr {n : ℕ} {M N : ℕ → Matrix (Fin n) (Fin n) 𝕜} {k : ℕ}
    (h : ∀ j, j < k → M j = N j) : prefixProdRight M k = prefixProdRight N k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih fun j hj ↦ h j (by omega), h k (by omega)]

/-- Splitting `prefixProdLeft M (r + d)` at index `r`. -/
theorem prefixProdLeft_add {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (r d : ℕ) :
    prefixProdLeft M (r + d) =
      prefixProdLeft M r * prefixProdLeft (fun j ↦ M (r + j)) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, prefixProdLeft_step, prefixProdLeft_step, ih, Matrix.mul_assoc]

/-- Splitting `prefixProdRight M (r + d)` at index `r`. -/
theorem prefixProdRight_add {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (r d : ℕ) :
    prefixProdRight M (r + d) =
      prefixProdRight (fun j ↦ M (r + j)) d * prefixProdRight M r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, prefixProdRight_step, prefixProdRight_step, ih, ← Matrix.mul_assoc]

/-- `blockTailMatrix j B` fixes any vector vanishing at indices `≥ r`, for `r ≤ j`. -/
theorem blockTailMatrix_mulVec_of_suffixZero {n r j : ℕ} (hrj : r ≤ j)
    (B : Matrix (Fin (n - j)) (Fin (n - j)) 𝕜) {w : Fin n → 𝕜}
    (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) : blockTailMatrix j B *ᵥ w = w := by
  ext i; rw [Matrix.mulVec, dotProduct]; by_cases hi : j ≤ i.1
  · rw [hw i (le_trans hrj hi)]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : j ≤ k.1
    · rw [hw k (le_trans hrj hk), mul_zero]
    · rw [blockTailMatrix_apply_of_lt_right j B hi (Nat.not_le.mp hk), zero_mul]
  · have hij : i.1 < j := Nat.not_le.mp hi; rw [Finset.sum_eq_single i]
    · simp [blockTailMatrix_apply_of_lt_left j B hij]
    · intro k _ hki; rw [blockTailMatrix_apply_of_lt_left j B hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- `Pi.single k 1 ⬝ᵥ w = 0` when `r ≤ k.1` and `w` vanishes at indices `≥ r`. -/
theorem single_dotProduct_of_suffixZero {n r : ℕ} {k : Fin n} (hrk : r ≤ k.1)
    {w : Fin n → 𝕜} (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) :
    Pi.single k (1 : 𝕜) ⬝ᵥ w = 0 := by simp [hw k hrk]

/-- `suffixProj n s *ᵥ w = 0` when `r ≤ s` and `w` vanishes at indices `≥ r`. -/
theorem suffixProj_mulVec_of_suffixZero {n r s : ℕ} (hrs : r ≤ s) {w : Fin n → 𝕜}
    (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) : suffixProj (𝕜 := 𝕜) n s *ᵥ w = 0 :=
  (suffixProj_mulVec_eq_zero_iff n s w).mpr fun i hi ↦ hw i (le_trans hrs hi)

/-- Extending `prefixProdLeft M k *ᵥ w` beyond `r ≤ k` when each `M j` fixes `w`. -/
theorem prefixProdLeft_mulVec_eq_of_le {n r k : ℕ} (hrk : r ≤ k)
    (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) {w : Fin n → 𝕜}
    (hfix : ∀ j, r ≤ j → j < k → M j *ᵥ w = w) :
    prefixProdLeft M k *ᵥ w = prefixProdLeft M r *ᵥ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk; clear hrk
  rw [prefixProdLeft_add, ← Matrix.mulVec_mulVec]; congr 1
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prefixProdLeft_step, ← Matrix.mulVec_mulVec, hfix (r + d) (by omega) (by omega)]
    exact ih fun j hj1 hj2 ↦ hfix j hj1 (by omega)

/-- Extending `prefixProdRight M k *ᵥ x` beyond `r ≤ k` when each `M j` fixes
`prefixProdRight M r *ᵥ x`. -/
theorem prefixProdRight_mulVec_eq_of_le {n r k : ℕ} (hrk : r ≤ k)
    (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (x : Fin n → 𝕜)
    (hfix : ∀ j, r ≤ j → j < k → M j *ᵥ (prefixProdRight M r *ᵥ x) = prefixProdRight M r *ᵥ x) :
    prefixProdRight M k *ᵥ x = prefixProdRight M r *ᵥ x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk; clear hrk
  rw [prefixProdRight_add, ← Matrix.mulVec_mulVec]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prefixProdRight_step, ← Matrix.mulVec_mulVec, ih fun j hj1 hj2 ↦ hfix j hj1 (by omega)]
    exact hfix (r + d) (by omega) (by omega)

/-- Suffix-zero invariance for `prefixProdLeft`. -/
theorem prefixProdLeft_mulVec_eq_of_suffixZero {n r k : ℕ} (hrk : r ≤ k)
    (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) {w : Fin n → 𝕜} (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0)
    (hM : ∀ j, r ≤ j → j < k → ∀ u : Fin n → 𝕜, (∀ i : Fin n, j ≤ i.1 → u i = 0) → M j *ᵥ u = u) :
    prefixProdLeft M k *ᵥ w = prefixProdLeft M r *ᵥ w :=
  prefixProdLeft_mulVec_eq_of_le hrk M fun j hrj hjk ↦
    hM j hrj hjk w fun i hij ↦ hw i (le_trans hrj hij)

/-- Suffix-zero invariance for `prefixProdRight`. -/
theorem prefixProdRight_mulVec_eq_of_suffixZero {n r k : ℕ} (hrk : r ≤ k)
    (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (x : Fin n → 𝕜)
    (hw : ∀ i : Fin n, r ≤ i.1 → (prefixProdRight M r *ᵥ x) i = 0)
    (hM : ∀ j, r ≤ j → j < k → ∀ u : Fin n → 𝕜, (∀ i : Fin n, j ≤ i.1 → u i = 0) → M j *ᵥ u = u) :
    prefixProdRight M k *ᵥ x = prefixProdRight M r *ᵥ x :=
  prefixProdRight_mulVec_eq_of_le hrk M x fun j hrj hjk ↦
    hM j hrj hjk _ fun i hij ↦ hw i (le_trans hrj hij)

/-- `prefixProdLeft` commutes with `suffixProj n s` whenever every factor does. -/
theorem commute_suffixProj_prefixProdLeft {n s k : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜)
    (hcomm : ∀ j, j < k → suffixProj (𝕜 := 𝕜) n s * M j = M j * suffixProj (𝕜 := 𝕜) n s) :
    suffixProj (𝕜 := 𝕜) n s * prefixProdLeft M k =
      prefixProdLeft M k * suffixProj (𝕜 := 𝕜) n s := by
  induction k with
  | zero => simp
  | succ k ih => rw [prefixProdLeft_step, ← Matrix.mul_assoc, ih fun j hj ↦ hcomm j (by omega),
      Matrix.mul_assoc, hcomm k (by omega), ← Matrix.mul_assoc]

/-- `prefixProdRight` commutes with `suffixProj n s` whenever every factor does. -/
theorem commute_suffixProj_prefixProdRight {n s k : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜)
    (hcomm : ∀ j, j < k → suffixProj (𝕜 := 𝕜) n s * M j = M j * suffixProj (𝕜 := 𝕜) n s) :
    suffixProj (𝕜 := 𝕜) n s * prefixProdRight M k =
      prefixProdRight M k * suffixProj (𝕜 := 𝕜) n s := by
  induction k with
  | zero => simp
  | succ k ih => rw [prefixProdRight_step, ← Matrix.mul_assoc, hcomm k (by omega),
      Matrix.mul_assoc, ih fun j hj ↦ hcomm j (by omega), ← Matrix.mul_assoc]

private lemma measurable_matrix_mul_pair {α : Type*} [MeasurableSpace α] [MeasurableSpace 𝕜]
    [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] {p q r : ℕ}
    {A : α → Matrix (Fin p) (Fin q) 𝕜} (hA : Measurable A)
    {B : α → Matrix (Fin q) (Fin r) 𝕜} (hB : Measurable B) : Measurable fun a ↦ A a * B a := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_matrix_entry i k).comp hA).mul ((measurable_matrix_entry k j).comp hB)

/-- Measurability of `prefixProdLeft`. -/
theorem measurable_prefixProdLeft {α : Type*} [MeasurableSpace α] [MeasurableSpace 𝕜]
    [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] {n : ℕ}
    (M : ℕ → α → Matrix (Fin n) (Fin n) 𝕜) {k : ℕ} (hM : ∀ j, j < k → Measurable (M j)) :
    Measurable fun a ↦ prefixProdLeft (fun j ↦ M j a) k := by
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp_rw [prefixProdLeft_step]
    exact measurable_matrix_mul_pair (ih fun j hj ↦ hM j (by omega)) (hM k (by omega))

/-- Measurability of `prefixProdRight`. -/
theorem measurable_prefixProdRight {α : Type*} [MeasurableSpace α] [MeasurableSpace 𝕜]
    [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] {n : ℕ}
    (M : ℕ → α → Matrix (Fin n) (Fin n) 𝕜) {k : ℕ} (hM : ∀ j, j < k → Measurable (M j)) :
    Measurable fun a ↦ prefixProdRight (fun j ↦ M j a) k := by
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp_rw [prefixProdRight_step]
    exact measurable_matrix_mul_pair (hM k (by omega)) (ih fun j hj ↦ hM j (by omega))

end Semiring

section StarSemiring

variable [Semiring 𝕜] [StarRing 𝕜]

/-- Conjugate transpose of `prefixProdLeft M k` is `prefixProdRight (fun j ↦ (M j)ᴴ) k`. -/
theorem prefixProdLeft_conjTranspose {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    (prefixProdLeft M k)ᴴ = prefixProdRight (fun j ↦ (M j)ᴴ) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [prefixProdLeft_step, Matrix.conjTranspose_mul, ih, prefixProdRight_step]

/-- Conjugate transpose of `prefixProdRight M k` is `prefixProdLeft (fun j ↦ (M j)ᴴ) k`. -/
theorem prefixProdRight_conjTranspose {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    (prefixProdRight M k)ᴴ = prefixProdLeft (fun j ↦ (M j)ᴴ) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [prefixProdRight_step, Matrix.conjTranspose_mul, ih, prefixProdLeft_step]

/-- Hermitian specialization of `prefixProdLeft_conjTranspose`. -/
theorem prefixProdLeft_conjTranspose_of_self {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜)
    {k : ℕ} (hM : ∀ j, j < k → (M j)ᴴ = M j) : (prefixProdLeft M k)ᴴ = prefixProdRight M k := by
  rw [prefixProdLeft_conjTranspose]; exact prefixProdRight_congr hM

/-- Conjugate-transpose version of `blockTailMatrix_mulVec_of_suffixZero`. -/
theorem blockTailMatrix_conjTranspose_mulVec_of_suffixZero {n r j : ℕ} (hrj : r ≤ j)
    (B : Matrix (Fin (n - j)) (Fin (n - j)) 𝕜) {w : Fin n → 𝕜}
    (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) : (blockTailMatrix j B)ᴴ *ᵥ w = w := by
  rw [blockTailMatrix_conjTranspose]; exact blockTailMatrix_mulVec_of_suffixZero hrj Bᴴ hw

/-- `star (Pi.single k 1) ⬝ᵥ w = 0` when `r ≤ k.1` and `w` vanishes at indices `≥ r`. -/
theorem star_single_dotProduct_of_suffixZero {n r : ℕ} {k : Fin n} (hrk : r ≤ k.1)
    {w : Fin n → 𝕜} (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) :
    star (Pi.single k (1 : 𝕜)) ⬝ᵥ w = 0 := by simp [hw k hrk]

end StarSemiring

section Unitary

variable [CommRing 𝕜] [StarRing 𝕜]

/-- Left-to-right prefix product in `Matrix.unitaryGroup (Fin n) 𝕜`. -/
def unitaryPrefixProdLeft {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) :
    ℕ → Matrix.unitaryGroup (Fin n) 𝕜
  | 0 => 1
  | k + 1 => unitaryPrefixProdLeft U k * U k
/-- `unitaryPrefixProdLeft U 0 = 1`. -/
@[simp] theorem unitaryPrefixProdLeft_zero {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) :
    unitaryPrefixProdLeft U 0 = 1 := (rfl)
/-- Stepping identity for `unitaryPrefixProdLeft`. -/
@[simp] theorem unitaryPrefixProdLeft_step {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
    (k : ℕ) : unitaryPrefixProdLeft U (k + 1) = unitaryPrefixProdLeft U k * U k := (rfl)

/-- Right-to-left prefix product in `Matrix.unitaryGroup (Fin n) 𝕜`. -/
def unitaryPrefixProdRight {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) :
    ℕ → Matrix.unitaryGroup (Fin n) 𝕜
  | 0 => 1
  | k + 1 => U k * unitaryPrefixProdRight U k
/-- `unitaryPrefixProdRight U 0 = 1`. -/
@[simp] theorem unitaryPrefixProdRight_zero {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) :
    unitaryPrefixProdRight U 0 = 1 := (rfl)
/-- Stepping identity for `unitaryPrefixProdRight`. -/
@[simp] theorem unitaryPrefixProdRight_step {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
    (k : ℕ) : unitaryPrefixProdRight U (k + 1) = U k * unitaryPrefixProdRight U k := (rfl)

/-- Matrix coercion of `unitaryPrefixProdLeft`. -/
@[simp] theorem coe_unitaryPrefixProdLeft {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) :
    (unitaryPrefixProdLeft U k : Matrix (Fin n) (Fin n) 𝕜) =
      prefixProdLeft (fun j ↦ (U j : Matrix (Fin n) (Fin n) 𝕜)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unitaryPrefixProdLeft_step, Submonoid.coe_mul, ih, prefixProdLeft_step]

/-- Matrix coercion of `unitaryPrefixProdRight`. -/
@[simp] theorem coe_unitaryPrefixProdRight {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
    (k : ℕ) : (unitaryPrefixProdRight U k : Matrix (Fin n) (Fin n) 𝕜) =
      prefixProdRight (fun j ↦ (U j : Matrix (Fin n) (Fin n) 𝕜)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unitaryPrefixProdRight_step, Submonoid.coe_mul, ih, prefixProdRight_step]

/-- Inversion swaps `unitaryPrefixProdRight` and `unitaryPrefixProdLeft`. -/
theorem unitaryPrefixProdRight_inv {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) :
    (unitaryPrefixProdRight U k)⁻¹ = unitaryPrefixProdLeft (fun j ↦ (U j)⁻¹) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [unitaryPrefixProdRight_step, _root_.mul_inv_rev, ih, unitaryPrefixProdLeft_step]

/-- Inversion swaps `unitaryPrefixProdLeft` and `unitaryPrefixProdRight`. -/
theorem unitaryPrefixProdLeft_inv {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) :
    (unitaryPrefixProdLeft U k)⁻¹ = unitaryPrefixProdRight (fun j ↦ (U j)⁻¹) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [unitaryPrefixProdLeft_step, _root_.mul_inv_rev, ih, unitaryPrefixProdRight_step]

/-- Congruence for `unitaryPrefixProdLeft`. -/
theorem unitaryPrefixProdLeft_congr {n : ℕ} {U V : ℕ → Matrix.unitaryGroup (Fin n) 𝕜} {k : ℕ}
    (h : ∀ j, j < k → U j = V j) : unitaryPrefixProdLeft U k = unitaryPrefixProdLeft V k :=
  Subtype.ext <| by simpa only [coe_unitaryPrefixProdLeft] using
    prefixProdLeft_congr fun j hj ↦ congrArg Subtype.val (h j hj)

/-- Congruence for `unitaryPrefixProdRight`. -/
theorem unitaryPrefixProdRight_congr {n : ℕ} {U V : ℕ → Matrix.unitaryGroup (Fin n) 𝕜} {k : ℕ}
    (h : ∀ j, j < k → U j = V j) : unitaryPrefixProdRight U k = unitaryPrefixProdRight V k :=
  Subtype.ext <| by simpa only [coe_unitaryPrefixProdRight] using
    prefixProdRight_congr fun j hj ↦ congrArg Subtype.val (h j hj)

/-- Splitting `unitaryPrefixProdLeft U (r + d)` at index `r`. -/
theorem unitaryPrefixProdLeft_add {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (r d : ℕ) :
    unitaryPrefixProdLeft U (r + d) =
      unitaryPrefixProdLeft U r * unitaryPrefixProdLeft (fun j ↦ U (r + j)) d :=
  Subtype.ext <| by simp only [coe_unitaryPrefixProdLeft, Submonoid.coe_mul, prefixProdLeft_add]

/-- Splitting `unitaryPrefixProdRight U (r + d)` at index `r`. -/
theorem unitaryPrefixProdRight_add {n : ℕ} (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (r d : ℕ) :
    unitaryPrefixProdRight U (r + d) =
      unitaryPrefixProdRight (fun j ↦ U (r + j)) d * unitaryPrefixProdRight U r :=
  Subtype.ext <| by simp only [coe_unitaryPrefixProdRight, Submonoid.coe_mul, prefixProdRight_add]

/-- Unitarity of `prefixProdLeft M k` when every factor `M j` (`j < k`) is unitary. -/
theorem prefixProdLeft_mem_unitaryGroup {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) {k : ℕ}
    (hM : ∀ j, j < k → M j ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    prefixProdLeft M k ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    rw [prefixProdLeft_step]
    exact Submonoid.mul_mem _ (ih fun j hj ↦ hM j (by omega)) (hM k (by omega))

/-- Unitarity of `prefixProdRight M k` when every factor `M j` (`j < k`) is unitary. -/
theorem prefixProdRight_mem_unitaryGroup {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) 𝕜) {k : ℕ}
    (hM : ∀ j, j < k → M j ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    prefixProdRight M k ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    rw [prefixProdRight_step]
    exact Submonoid.mul_mem _ (hM k (by omega)) (ih fun j hj ↦ hM j (by omega))

end Unitary

section RCLikeSuffix

variable [RCLike 𝕜]

/-- Measurability of `unitaryPrefixProdLeft`. -/
theorem measurable_unitaryPrefixProdLeft {α : Type*} [MeasurableSpace α] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (U : ℕ → α → Matrix.unitaryGroup (Fin n) 𝕜) {k : ℕ}
    (hU : ∀ j, j < k → Measurable (U j)) :
    Measurable fun a ↦ unitaryPrefixProdLeft (fun j ↦ U j a) k := by
  refine Measurable.subtype_mk ?_; simp_rw [coe_unitaryPrefixProdLeft]
  exact measurable_prefixProdLeft (fun j a ↦ (U j a : Matrix (Fin n) (Fin n) 𝕜))
    fun j hj ↦ measurable_subtype_coe.comp (hU j hj)

/-- Measurability of `unitaryPrefixProdRight`. -/
theorem measurable_unitaryPrefixProdRight {α : Type*} [MeasurableSpace α] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (U : ℕ → α → Matrix.unitaryGroup (Fin n) 𝕜) {k : ℕ}
    (hU : ∀ j, j < k → Measurable (U j)) :
    Measurable fun a ↦ unitaryPrefixProdRight (fun j ↦ U j a) k := by
  refine Measurable.subtype_mk ?_; simp_rw [coe_unitaryPrefixProdRight]
  exact measurable_prefixProdRight (fun j a ↦ (U j a : Matrix (Fin n) (Fin n) 𝕜))
    fun j hj ↦ measurable_subtype_coe.comp (hU j hj)

/-- `genHouseholder k v` fixes any vector vanishing at indices `≥ r`, for `r ≤ k.1`. -/
theorem genHouseholder_mulVec_of_suffixZero {n r : ℕ} {k : Fin n} (hrk : r ≤ k.1)
    (v : Fin n → 𝕜) {w : Fin n → 𝕜} (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) :
    genHouseholder k v *ᵥ w = w := by
  rw [genHouseholder_def]; exact blockTailMatrix_mulVec_of_suffixZero hrk _ hw

/-- `(genHouseholder k v)ᴴ` fixes any vector vanishing at indices `≥ r`, for `r ≤ k.1`. -/
theorem genHouseholder_conjTranspose_mulVec_of_suffixZero {n r : ℕ} {k : Fin n} (hrk : r ≤ k.1)
    (v : Fin n → 𝕜) {w : Fin n → 𝕜} (hw : ∀ i : Fin n, r ≤ i.1 → w i = 0) :
    (genHouseholder k v)ᴴ *ᵥ w = w := by
  rw [genHouseholder_def]; exact blockTailMatrix_conjTranspose_mulVec_of_suffixZero hrk _ hw

end RCLikeSuffix

end PrefixProducts

/-! ### Ensemble invariance bridges (``, ``) -/

section EnsembleInvariance

private lemma ginibre_inv_det_aux {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ p (Q : Matrix (Fin p) (Fin p) 𝕜), Qᴴ * Q = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map Q.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    {m n : ℕ} {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    {V : Matrix (Fin n) (Fin n) 𝕜} (hV : Vᴴ * V = 1) :
    (matMeasure μ₀ m n).map (fun G ↦ U * G * V) = matMeasure μ₀ m n := by
  have hf1 : Measurable fun G : Matrix (Fin m) (Fin n) 𝕜 ↦ U * G :=
    measurable_matrix_mul_pair measurable_const measurable_id
  have hf2 : Measurable fun G : Matrix (Fin m) (Fin n) 𝕜 ↦ G * V :=
    measurable_matrix_mul_pair measurable_id measurable_const
  rw [show (fun G : Matrix (Fin m) (Fin n) 𝕜 ↦ U * G * V) = (· * V) ∘ (U * ·) from rfl,
    ← Measure.map_map hf2 hf1, map_mul_left_matMeasure hinv hU, map_mul_right_matMeasure hinv hV]

private lemma map_prod_snd_mul_left_right_aux {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {α : Type*} [MeasurableSpace α] (ν : Measure α) {μ₀ : Measure 𝕜}
    [IsProbabilityMeasure μ₀]
    (hinv : ∀ p (Q : Matrix (Fin p) (Fin p) 𝕜), Qᴴ * Q = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map Q.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    {m n : ℕ} {U : α → Matrix (Fin m) (Fin m) 𝕜} (hU_meas : Measurable U)
    (hU_unit : ∀ a, (U a)ᴴ * U a = 1) {V : α → Matrix (Fin n) (Fin n) 𝕜}
    (hV_meas : Measurable V) (hV_unit : ∀ a, (V a)ᴴ * V a = 1) :
    (ν.prod (matMeasure μ₀ m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, U p.1 * p.2 * V p.1)) =
      ν.prod (matMeasure μ₀ m n) := by
  have hL : Measurable fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, U p.1 * p.2) :=
    measurable_fst.prodMk (measurable_matrix_mul_pair (hU_meas.comp measurable_fst) measurable_snd)
  have hR : Measurable fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, p.2 * V p.1) :=
    measurable_fst.prodMk (measurable_matrix_mul_pair measurable_snd (hV_meas.comp measurable_fst))
  rw [show (fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, U p.1 * p.2 * V p.1)) =
      (fun p ↦ (p.1, p.2 * V p.1)) ∘ (fun p ↦ (p.1, U p.1 * p.2)) from rfl,
    ← Measure.map_map hR hL, map_prod_snd_mul_left hinv hU_meas hU_unit,
    map_prod_snd_mul_right hinv hV_meas hV_unit]

private lemma map_snd_of_prod_mul_eq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure 𝕜)
    [IsProbabilityMeasure μ] {m n : ℕ} {U : α → Matrix (Fin m) (Fin m) 𝕜} (hU : Measurable U)
    {V : α → Matrix (Fin n) (Fin n) 𝕜} (hV : Measurable V)
    (hprod : (ν.prod (matMeasure μ m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, U p.1 * p.2 * V p.1)) =
      ν.prod (matMeasure μ m n)) :
    (ν.prod (matMeasure μ m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ U p.1 * p.2 * V p.1) = matMeasure μ m n := by
  have hLR : Measurable fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, U p.1 * p.2 * V p.1) :=
    measurable_fst.prodMk (measurable_matrix_mul_pair
      (measurable_matrix_mul_pair (hU.comp measurable_fst) measurable_snd)
      (hV.comp measurable_fst))
  rw [show (fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ U p.1 * p.2 * V p.1) =
      Prod.snd ∘ fun p : α × Matrix (Fin m) (Fin n) 𝕜 ↦ (p.1, U p.1 * p.2 * V p.1) from rfl,
    ← Measure.map_map measurable_snd hLR, hprod, Measure.map_snd_prod, measure_univ, one_smul]

/-- Deterministic bi-orthogonal invariance of the real Ginibre ensemble
(``). -/
theorem ginibre_inv_real_det {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᴴ * U = 1)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᴴ * V = 1) :
    (stdRealMatrixMeasure m n).map (fun G ↦ U * G * V) = stdRealMatrixMeasure m n :=
  stdRealMatrixMeasure_eq_matMeasure m n ▸ ginibre_inv_det_aux
    (fun _ _ hQ ↦ stdRealVecMeasure_def _ ▸ map_mulVec_stdRealVecMeasure hQ) hU hV

/-- Deterministic bi-unitary invariance of the complex Ginibre ensemble. -/
theorem ginibre_inv_complex_det {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : Uᴴ * U = 1)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : Vᴴ * V = 1) :
    (stdComplexMatrixMeasure m n).map (fun G ↦ U * G * V) = stdComplexMatrixMeasure m n :=
  stdComplexMatrixMeasure_eq_matMeasure m n ▸ ginibre_inv_det_aux
    (fun _ _ hQ ↦ stdComplexVecMeasure_def _ ▸ map_mulVec_stdComplexVecMeasure hQ) hU hV

/-- Conditional bi-orthogonal invariance of the real Ginibre ensemble with independent `(U, V)`. -/
theorem map_prod_snd_mul_left_right_real {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {m n : ℕ} {U : α → Matrix (Fin m) (Fin m) ℝ} (hU_meas : Measurable U)
    (hU_orth : ∀ a, (U a)ᴴ * U a = 1) {V : α → Matrix (Fin n) (Fin n) ℝ}
    (hV_meas : Measurable V) (hV_orth : ∀ a, (V a)ᴴ * V a = 1) :
    (ν.prod (stdRealMatrixMeasure m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) ℝ ↦ (p.1, U p.1 * p.2 * V p.1)) =
      ν.prod (stdRealMatrixMeasure m n) :=
  stdRealMatrixMeasure_eq_matMeasure m n ▸ map_prod_snd_mul_left_right_aux ν
    (fun _ _ hQ ↦ stdRealVecMeasure_def _ ▸ map_mulVec_stdRealVecMeasure hQ)
    hU_meas hU_orth hV_meas hV_orth

/-- Marginal bi-orthogonal invariance of the real Ginibre ensemble (``). -/
theorem ginibre_inv_real {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {m n : ℕ} {U : α → Matrix (Fin m) (Fin m) ℝ} (hU_meas : Measurable U)
    (hU_orth : ∀ a, (U a)ᴴ * U a = 1) {V : α → Matrix (Fin n) (Fin n) ℝ}
    (hV_meas : Measurable V) (hV_orth : ∀ a, (V a)ᴴ * V a = 1) :
    (ν.prod (stdRealMatrixMeasure m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) ℝ ↦ U p.1 * p.2 * V p.1) =
      stdRealMatrixMeasure m n :=
  stdRealMatrixMeasure_eq_matMeasure m n ▸ map_snd_of_prod_mul_eq ν _ hU_meas hV_meas
    (stdRealMatrixMeasure_eq_matMeasure m n ▸
      map_prod_snd_mul_left_right_real ν hU_meas hU_orth hV_meas hV_orth)

/-- Conditional bi-unitary invariance of the complex Ginibre ensemble with independent `(U, V)`. -/
theorem map_prod_snd_mul_left_right_complex {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {m n : ℕ} {U : α → Matrix (Fin m) (Fin m) ℂ} (hU_meas : Measurable U)
    (hU_unit : ∀ a, (U a)ᴴ * U a = 1) {V : α → Matrix (Fin n) (Fin n) ℂ}
    (hV_meas : Measurable V) (hV_unit : ∀ a, (V a)ᴴ * V a = 1) :
    (ν.prod (stdComplexMatrixMeasure m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) ℂ ↦ (p.1, U p.1 * p.2 * V p.1)) =
      ν.prod (stdComplexMatrixMeasure m n) :=
  stdComplexMatrixMeasure_eq_matMeasure m n ▸ map_prod_snd_mul_left_right_aux ν
    (fun _ _ hQ ↦ stdComplexVecMeasure_def _ ▸ map_mulVec_stdComplexVecMeasure hQ)
    hU_meas hU_unit hV_meas hV_unit

/-- Marginal bi-unitary invariance of the complex Ginibre ensemble. -/
theorem ginibre_inv_complex {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {m n : ℕ} {U : α → Matrix (Fin m) (Fin m) ℂ}
    (hU_meas : Measurable U) (hU_unit : ∀ a, (U a)ᴴ * U a = 1)
    {V : α → Matrix (Fin n) (Fin n) ℂ} (hV_meas : Measurable V)
    (hV_unit : ∀ a, (V a)ᴴ * V a = 1) :
    (ν.prod (stdComplexMatrixMeasure m n)).map
        (fun p : α × Matrix (Fin m) (Fin n) ℂ ↦ U p.1 * p.2 * V p.1) =
      stdComplexMatrixMeasure m n :=
  stdComplexMatrixMeasure_eq_matMeasure m n ▸ map_snd_of_prod_mul_eq ν _ hU_meas hV_meas
    (stdComplexMatrixMeasure_eq_matMeasure m n ▸
      map_prod_snd_mul_left_right_complex ν hU_meas hU_unit hV_meas hV_unit)

/-- Left-invariance characterization of Haar measure (``): a probability measure
`μ` on `Matrix.unitaryGroup (Fin n) 𝕜` equals `TauCeti.haarProb` iff it is left-invariant under
multiplication by every `U ∈ unitaryGroup (Fin n) 𝕜`. -/
theorem eq_haarProb_iff_isMulLeftInvariant {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin n) 𝕜))
    [IsProbabilityMeasure μ] :
    μ = TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜) ↔
      ∀ U : Matrix.unitaryGroup (Fin n) 𝕜, μ.map (U * ·) = μ :=
  ⟨fun hμ U ↦ hμ ▸ MeasureTheory.map_mul_left_eq_self _ U, fun hinv ↦ by
    have : μ.IsMulLeftInvariant := ⟨hinv⟩
    exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ _ (by simp)⟩

/-- Right-invariance of `TauCeti.haarProb` on `Matrix.unitaryGroup (Fin n) 𝕜`
(``). -/
theorem haarProb_map_mul_right {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (n : ℕ) (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜)).map (· * U) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) 𝕜) :=
  MeasureTheory.map_mul_right_eq_self _ U

end EnsembleInvariance

end Papers.arxiv_2101_07464
