module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically driven
   no-superposing theorem with a tight error bound", arXiv:2111.02391,
   https://arxiv.org/abs/2111.02391, DOI: https://doi.org/10.22331/q-2025-11-20-1916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02391.VectorTomography
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance

/-!
# Householder State Preparation, Trace-Norm Bounds, and Modified Chart Rule
(`arXiv:2111.02391`, Appendix B.2)

Provides the constructive unitary state-preparation and analytic stability bounds used in the
proof of Theorem 4 (`thm_random_possible`, `RandomSuperposition.lean`):

* `Papers.arxiv_2111_02391.unitaryMappingZeroTo`: explicit Householder unitary `U ∈ U(d)`
  mapping `|0⟩` to any unit vector `ψ ∈ ℂ^d`.
* `Papers.arxiv_2111_02391.norm_inv_smul_sub_le`: renormalization inequality
  `eq:renormalised_vs_not` (`main.tex:894-909`).
* `Papers.arxiv_2111_02391.norm_toEuclideanLin_single_le_traceNorm`: column-norm bound
  `‖M |r⟩‖₂ ≤ ‖M‖_tr`.
* `Papers.arxiv_2111_02391.traceNorm_normalizeDensity_pureState_sub_le` and
  `Papers.arxiv_2111_02391.norm_vecAt_sub_le_of_diag_ge`: normalized pure-state and chart
  stability bounds.
* `Papers.arxiv_2111_02391.secondIndexRule` (`eq:r_xy`) and
  `Papers.arxiv_2111_02391.norm_estimatedSuperpos_ge` (`eq:lower_bound`, `main.tex:871-938`).
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Finset Metric Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Explicit Householder Unitary and Matrix/Vector Inequalities -/

section HouseholderAndBounds

/-- Explicit Householder unitary `U ∈ U(d)` mapping the basis vector `|0⟩` to an arbitrary unit
vector `ψ ∈ ℂ^d` (and hence conjugating `|0⟩⟨0|` to `|ψ⟩⟨ψ|`). -/
noncomputable def unitaryMappingZeroTo {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  let c : ℂ :=
    if ψ.ofLp ⟨0, hd⟩ = 0 then 1
    else -(star (ψ.ofLp ⟨0, hd⟩)) / (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ)
  let w : EuclideanSpace ℂ (Fin d) := e0 - c • ψ
  let H : Matrix (Fin d) (Fin d) ℂ :=
    1 - (((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState w)
  (star c) • H

private theorem norm_householderPhase {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖if ψ.ofLp ⟨0, hd⟩ = 0 then (1 : ℂ)
      else -(star (ψ.ofLp ⟨0, hd⟩)) / (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ)‖ = 1 := by
  by_cases h0 : ψ.ofLp ⟨0, hd⟩ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, norm_div, norm_neg, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr h0), div_self (norm_ne_zero_iff.mpr h0)]

private theorem householderPhase_mul_coord {d : ℕ} (hd : 0 < d) (ψ : EuclideanSpace ℂ (Fin d)) :
    (if ψ.ofLp ⟨0, hd⟩ = 0 then (1 : ℂ)
      else -(star (ψ.ofLp ⟨0, hd⟩)) / (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ)) * ψ.ofLp ⟨0, hd⟩ =
      -((‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) := by
  by_cases h0 : ψ.ofLp ⟨0, hd⟩ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    have hcc : star (ψ.ofLp ⟨0, hd⟩) * ψ.ofLp ⟨0, hd⟩ = ((‖ψ.ofLp ⟨0, hd⟩‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [div_mul_eq_mul_div, neg_mul, hcc]
    push_cast
    field_simp [hpos]

private theorem norm_sq_householderDiff {d : ℕ} (hd : 0 < d) {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) :
    let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
    let c : ℂ :=
      if ψ.ofLp ⟨0, hd⟩ = 0 then 1
      else -(star (ψ.ofLp ⟨0, hd⟩)) / (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ)
    ‖e0 - c • ψ‖ ^ 2 = 2 * (1 + ‖ψ.ofLp ⟨0, hd⟩‖) := by
  intro e0 c
  have hc1 : ‖c‖ = 1 := norm_householderPhase hd ψ
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hce : inner ℂ e0 (c • ψ) = -((‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) := by
    rw [inner_smul_right, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    exact householderPhase_mul_coord hd ψ
  have hce' : inner ℂ (c • ψ) e0 = -((‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hce]
    simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he0, norm_smul, hc1, hψ, mul_one,
    hce, hce']
  simp only [RCLike.re_to_complex, map_one, one_pow, Complex.sub_re, Complex.one_re,
    Complex.neg_re, Complex.ofReal_re]
  ring

/-- `unitaryMappingZeroTo` is a unitary matrix for every unit vector `ψ`. -/
theorem unitaryMappingZeroTo_mem_unitaryGroup {d : ℕ} (hd : 0 < d)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    unitaryMappingZeroTo hd ψ ∈ unitaryGroup (Fin d) ℂ := by
  let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  let c : ℂ :=
    if ψ.ofLp ⟨0, hd⟩ = 0 then 1
    else -(star (ψ.ofLp ⟨0, hd⟩)) / (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ)
  let w : EuclideanSpace ℂ (Fin d) := e0 - c • ψ
  let s : ℝ := 2 / ‖w‖ ^ 2
  let H : Matrix (Fin d) (Fin d) ℂ := 1 - ((s : ℂ) • Cslib.Quantum.pureState w)
  have hc1 : ‖c‖ = 1 := norm_householderPhase hd ψ
  have hw2 : ‖w‖ ^ 2 = 2 * (1 + ‖ψ.ofLp ⟨0, hd⟩‖) := norm_sq_householderDiff hd hψ
  have hw2_pos : 0 < ‖w‖ ^ 2 := by rw [hw2]; positivity
  have hH_herm : Hᴴ = H := by
    dsimp only [H]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (Cslib.Quantum.posSemidef_pureState w).isHermitian.eq]
  have hpure_sq : Cslib.Quantum.pureState w * Cslib.Quantum.pureState w =
      ((‖w‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState w := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pureState_apply]
    have hsum : (∑ k : Fin d, Cslib.Quantum.pureState w i k * Cslib.Quantum.pureState w k j) =
        (∑ k : Fin d, star (w.ofLp k) * w.ofLp k) * (w.ofLp i * star (w.ofLp j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply]
      ring
    rw [hsum]
    congr 1
    have hinner : (∑ k : Fin d, star (w.ofLp k) * w.ofLp k) = inner ℂ w w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Pi.star_apply, mul_comm]
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simp
  have hHH : H * H = 1 := by
    dsimp only [H]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hpure_sq,
      smul_smul]
    have hcoeff : ((s : ℂ) * (s : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) = (s : ℂ) + (s : ℂ) := by
      have hw_ne : (‖w‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hw2_pos.ne'
      dsimp only [s]
      push_cast
      field_simp [hw_ne]
      ring
    rw [hcoeff, add_smul, Matrix.one_mul]
    abel
  have hcc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    simp
  rw [Matrix.mem_unitaryGroup_iff]
  change ((star c) • H) * ((star c) • H)ᴴ = 1
  rw [conjTranspose_smul, star_star, smul_mul_smul_comm, hH_herm, hHH, hcc, one_smul]

/-- `unitaryMappingZeroTo` maps `|0⟩` to `ψ`. -/
theorem unitaryMappingZeroTo_mulVec_zero {d : ℕ} (hd : 0 < d)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    unitaryMappingZeroTo hd ψ *ᵥ (EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)).ofLp = ψ.ofLp := by
  let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  let c : ℂ :=
    if ψ.ofLp ⟨0, hd⟩ = 0 then 1
    else -(star (ψ.ofLp ⟨0, hd⟩)) / (‖ψ.ofLp ⟨0, hd⟩‖ : ℂ)
  let w : EuclideanSpace ℂ (Fin d) := e0 - c • ψ
  have hc1 : ‖c‖ = 1 := norm_householderPhase hd ψ
  have hw2 : ‖w‖ ^ 2 = 2 * (1 + ‖ψ.ofLp ⟨0, hd⟩‖) := norm_sq_householderDiff hd hψ
  have hw2_pos : 0 < ‖w‖ ^ 2 := by rw [hw2]; positivity
  have hinner_we0 : inner ℂ w e0 = ((1 + ‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) := by
    have hce : inner ℂ (c • ψ) e0 = -((‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) := by
      have h1 : inner ℂ e0 (c • ψ) = -((‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) := by
        rw [inner_smul_right, EuclideanSpace.inner_single_left]
        simp only [map_one, one_mul]
        exact householderPhase_mul_coord hd ψ
      rw [← inner_conj_symm, h1]
      simp
    have he0 : ‖e0‖ = 1 := by simp [e0]
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, he0, hce]
    push_cast
    ring
  have hpure_e0 : Cslib.Quantum.pureState w *ᵥ e0.ofLp = (inner ℂ w e0) • w.ofLp := by
    ext i
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Cslib.Quantum.pureState_apply, Pi.star_apply]
    ring
  have hH_e0 : (1 - (((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState w)) *ᵥ e0.ofLp =
      c • ψ.ofLp := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hpure_e0, smul_smul, hinner_we0]
    have hcoeff : ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * ((1 + ‖ψ.ofLp ⟨0, hd⟩‖ : ℝ) : ℂ) = 1 := by
      rw [hw2]
      have hpos : (1 + ‖ψ.ofLp ⟨0, hd⟩‖ : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖ψ.ofLp ⟨0, hd⟩‖).ne'
      push_cast
      field_simp [hpos]
    rw [hcoeff, one_smul]
    ext i
    simp [w]
  have hcc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    simp
  change ((star c) • (1 - (((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState w))) *ᵥ e0.ofLp =
    ψ.ofLp
  rw [smul_mulVec, hH_e0, smul_smul, hcc, one_smul]

/-- `unitaryMappingZeroTo` conjugates `|0⟩⟨0|` to `|ψ⟩⟨ψ|`. -/
theorem unitaryMappingZeroTo_conj_pureState_zero {d : ℕ} (hd : 0 < d)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    unitaryMappingZeroTo hd ψ *
        Cslib.Quantum.pureState (EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)) *
        (unitaryMappingZeroTo hd ψ)ᴴ =
      Cslib.Quantum.pureState ψ := by
  let U := unitaryMappingZeroTo hd ψ
  let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have hUe0 : U *ᵥ e0.ofLp = ψ.ofLp := unitaryMappingZeroTo_mulVec_zero hd hψ
  ext i j
  change (U * Cslib.Quantum.pureState e0 * Uᴴ) i j = Cslib.Quantum.pureState ψ i j
  rw [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
  have hleft : ∀ k : Fin d, (U * Cslib.Quantum.pureState e0) i k = ψ.ofLp i * star (e0.ofLp k) := by
    intro k
    rw [Matrix.mul_apply]
    have : (∑ l : Fin d, U i l * Cslib.Quantum.pureState e0 l k) =
        (∑ l : Fin d, U i l * e0.ofLp l) * star (e0.ofLp k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply]
      ring
    rw [this]
    have hvec : (∑ l : Fin d, U i l * e0.ofLp l) = ψ.ofLp i := by
      simpa [mulVec, dotProduct] using congrFun hUe0 i
    rw [hvec]
  have hright : (∑ k : Fin d, star (e0.ofLp k) * Uᴴ k j) = star (ψ.ofLp j) := by
    have hvec : (∑ k : Fin d, U j k * e0.ofLp k) = ψ.ofLp j := by
      simpa [mulVec, dotProduct] using congrFun hUe0 j
    have hst := congrArg star hvec
    rw [star_sum] at hst
    rw [← hst]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [conjTranspose_apply, star_mul, mul_comm]
  simp_rw [hleft, mul_assoc, ← Finset.mul_sum, hright]

/-- General norm renormalization inequality (`eq:renormalised_vs_not`, `main.tex:894-909`):
`‖a / ‖a‖ - b / ‖b‖‖ ≤ (2 / ‖a‖) * ‖a - b‖` for any nonzero `a, b`. -/
theorem norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖⁻¹ : ℝ) • a - (‖b‖⁻¹ : ℝ) • b‖ ≤ (2 / ‖a‖) * ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : (‖a‖⁻¹ : ℝ) • a - (‖b‖⁻¹ : ℝ) • b =
      (‖a‖⁻¹ : ℝ) • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have h1 : ‖(‖a‖⁻¹ : ℝ) • (a - b)‖ = ‖a‖⁻¹ * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    field_simp [ha_pos.ne', hb_pos.ne']
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le a b
  calc
    ‖(‖a‖⁻¹ : ℝ) • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
        ≤ ‖(‖a‖⁻¹ : ℝ) • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖b‖ - ‖a‖| / ‖a‖ := by rw [h1, h2]
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ :=
      add_le_add le_rfl (div_le_div_of_nonneg_right h3 ha_pos.le)
    _ = (2 / ‖a‖) * ‖a - b‖ := by ring

/-- Column-norm bound by trace norm: `‖M |r⟩‖₂ ≤ ‖M‖_tr` for every matrix `M` and index `r`. -/
theorem norm_toEuclideanLin_single_le_traceNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (r : Fin d) :
    ‖M.toEuclideanLin (EuclideanSpace.single r (1 : ℂ))‖ ≤ M.traceNorm := by
  let v : EuclideanSpace ℂ (Fin d) := M.toEuclideanLin (EuclideanSpace.single r (1 : ℂ))
  by_cases hv : v = 0
  · change ‖v‖ ≤ M.traceNorm
    rw [hv, norm_zero]
    exact Matrix.traceNorm_nonneg M
  · have hd : 0 < d := Fin.pos r
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : EuclideanSpace ℂ (Fin d) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    -- Permute index `r` to `0`, then apply `unitaryMappingZeroTo hd w`.
    let swap : Equiv.Perm (Fin d) := Equiv.swap r ⟨0, hd⟩
    let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ if i = swap j then 1 else 0
    have hP : P ∈ unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (swap.symm i)]
      · by_cases hij : i = j
        · subst hij; simp [P]
        · simp [P, hij, Ne.symm hij]
      · intro k _ hk
        have hne : i ≠ swap k := fun h ↦ hk (swap.eq_symm_apply.mpr h.symm)
        simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let U0 := unitaryMappingZeroTo hd w
    have hU0 : U0 ∈ unitaryGroup (Fin d) ℂ := unitaryMappingZeroTo_mem_unitaryGroup hd hw
    let U : Matrix (Fin d) (Fin d) ℂ := U0 * P
    have hU : U ∈ unitaryGroup (Fin d) ℂ := Submonoid.mul_mem _ hU0 hP
    -- `U` maps `|r⟩` to `w`.
    have hUr : U *ᵥ (EuclideanSpace.single r (1 : ℂ)).ofLp = w.ofLp := by
      have hPr : P *ᵥ (EuclideanSpace.single r (1 : ℂ)).ofLp =
          (EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)).ofLp := by
        ext i
        rw [mulVec, dotProduct, Finset.sum_eq_single r]
        · simp [P, swap, EuclideanSpace.single]
        · intro k _ hk
          simp [EuclideanSpace.single, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← mulVec_mulVec, hPr]
      exact unitaryMappingZeroTo_mulVec_zero hd hw
    -- Sign-flip diagonal unitary `D` isolating entry `(r, r)` of `Uᴴ * M`.
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ if j = r then (1 : ℂ) else -1
    have hD : D ∈ unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change D * Dᴴ = 1
      dsimp only [D]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hir : i = r <;> simp [hir]
      · simp [hij]
    have hUD : U * D ∈ unitaryGroup (Fin d) ℂ := Submonoid.mul_mem _ hU hD
    have hle1 : (Uᴴ * M).trace.re ≤ M.traceNorm :=
      Matrix.re_trace_conjTranspose_mul_le_traceNorm M U hU
    have hle2 : ((U * D)ᴴ * M).trace.re ≤ M.traceNorm :=
      Matrix.re_trace_conjTranspose_mul_le_traceNorm M (U * D) hUD
    have havg : ((Uᴴ * M).trace.re + ((U * D)ᴴ * M).trace.re) / 2 = ((Uᴴ * M) r r).re := by
      have htr2 : ((U * D)ᴴ * M).trace =
          ∑ j : Fin d, (if j = r then (1 : ℂ) else -1) * (Uᴴ * M) j j := by
        rw [conjTranspose_mul, Matrix.mul_assoc]
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, ↓reduceIte]
          by_cases h : j = r <;> simp [h]
        · intro k _ hk
          simp [D, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum : (Uᴴ * M).trace + ((U * D)ᴴ * M).trace = 2 * (Uᴴ * M) r r := by
        rw [htr2]
        simp only [Matrix.trace, Matrix.diag_apply]
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single r]
        · simp [two_mul]
        · intro j _ hj
          simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hre := congrArg Complex.re hsum
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero] at hre
      linarith
    have hent : ((Uᴴ * M) r r).re = ‖v‖ := by
      have h1 : (Uᴴ * M) r r = inner ℂ w v := by
        rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hwk : w.ofLp k = U k r := by
          have := congrFun hUr k
          rw [mulVec, dotProduct, Finset.sum_eq_single r] at this
          · simpa [EuclideanSpace.single] using this.symm
          · intro j _ hj; simp [EuclideanSpace.single, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hvk : v.ofLp k = M k r := by
          change (M *ᵥ (EuclideanSpace.single r (1 : ℂ)).ofLp) k = M k r
          rw [mulVec, dotProduct, Finset.sum_eq_single r]
          · simp [EuclideanSpace.single]
          · intro j _ hj; simp [EuclideanSpace.single, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [conjTranspose_apply, ← hwk, ← hvk, Pi.star_apply, mul_comm]
      rw [h1]
      dsimp only [w]
      have hvv : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [inner_smul_left, hvv]
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hv_pos.ne']
    change ‖v‖ ≤ M.traceNorm
    linarith

/-- Pure-state trace-norm distance is bounded by `2` times the Euclidean distance between unit
representatives. -/
theorem traceNorm_pureState_sub_le_two_mul_norm {d : ℕ}
    {u v : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (Cslib.Quantum.pureState u - Cslib.Quantum.pureState v).traceNorm ≤ 2 * ‖u - v‖ := by
  rw [traceNorm_pureState_sub hu hv]
  have h1 : 1 - ‖inner ℂ u v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hnorm_le : ‖inner ℂ u v‖ ≤ 1 := by
      calc
        ‖inner ℂ u v‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm (𝕜 := ℂ) u v
        _ = 1 := by rw [hu, hv, mul_one]
    have hre_le : (inner ℂ u v).re ≤ ‖inner ℂ u v‖ := Complex.re_le_norm _
    have hsq : ‖u - v‖ ^ 2 = 2 - 2 * (inner ℂ u v).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv, ← inner_conj_symm u v]
      simp only [RCLike.re_to_complex, map_one, one_pow, Complex.sub_re, Complex.one_re,
        Complex.conj_re]
      ring
    nlinarith [norm_nonneg (inner ℂ u v)]
  have hsqrt : Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) ≤ ‖u - v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (u - v))]
    exact Real.sqrt_le_sqrt h1
  linarith

/-- Normalized pure-state trace-norm stability: for nonzero vectors `a, b ∈ ℂ^d`,
`‖|a⟩⟨a|/‖a‖² - |b⟩⟨b|/‖b‖²‖_tr ≤ (4 / ‖a‖) * ‖a - b‖`. -/
theorem traceNorm_normalizeDensity_pureState_sub_le {d : ℕ}
    {a b : EuclideanSpace ℂ (Fin d)} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState a) -
      Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState b)).traceNorm ≤
      (4 / ‖a‖) * ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let u : EuclideanSpace ℂ (Fin d) := (‖a‖⁻¹ : ℝ) • a
  let v : EuclideanSpace ℂ (Fin d) := (‖b‖⁻¹ : ℝ) • b
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos), inv_mul_cancel₀ ha_pos.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos), inv_mul_cancel₀ hb_pos.ne']
  have hna : Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState a) =
      Cslib.Quantum.pureState u := by
    rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.trace_pureState, Complex.ofReal_re]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, Cslib.Quantum.pureState_apply, u,
      WithLp.ofLp_smul, Pi.smul_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hnb : Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState b) =
      Cslib.Quantum.pureState v := by
    rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.trace_pureState, Complex.ofReal_re]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, Cslib.Quantum.pureState_apply, v,
      WithLp.ofLp_smul, Pi.smul_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [hna, hnb]
  calc
    (Cslib.Quantum.pureState u - Cslib.Quantum.pureState v).traceNorm
        ≤ 2 * ‖u - v‖ := traceNorm_pureState_sub_le_two_mul_norm hu hv
    _ ≤ 2 * ((2 / ‖a‖) * ‖a - b‖) :=
      mul_le_mul_of_nonneg_left (norm_inv_smul_sub_le ha hb) (by norm_num)
    _ = (4 / ‖a‖) * ‖a - b‖ := by ring

/-- Vector norm identity `‖x |r⟩‖₂ = √(x_{r,r})` for a pure density matrix `x ∈ D_pure(ℂ^d)`. -/
private theorem norm_pureState_single {d : ℕ} (x : pureStates (Fin d)) (r : Fin d) :
    ‖x.1.toEuclideanLin (EuclideanSpace.single r (1 : ℂ))‖ = Real.sqrt (x.1 r r).re := by
  obtain ⟨w, hw, hxw⟩ := mem_pureStates_iff.mp x.2
  have hmul : x.1.toEuclideanLin (EuclideanSpace.single r (1 : ℂ)) = star (w.ofLp r) • w := by
    ext j
    change (x.1 *ᵥ (EuclideanSpace.single r (1 : ℂ)).ofLp) j = star (w.ofLp r) * w.ofLp j
    rw [mulVec, dotProduct, Finset.sum_eq_single r]
    · simp [← hxw, Cslib.Quantum.pureState_apply, mul_comm]
    · intro k _ hk; simp [EuclideanSpace.single, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiag : (x.1 r r).re = ‖w.ofLp r‖ ^ 2 := by
    rw [← hxw, Cslib.Quantum.pureState_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hmul, norm_smul, norm_star, hw, mul_one, hdiag, Real.sqrt_sq (norm_nonneg _)]

/-- Chart Lipschitz bound from a diagonal lower bound: if `x_{r,r} ≥ 1 / (2d)` and
`‖x - ρ‖_tr < 1 / √(2d)`, then `‖vec_r(x) - vec_r(ρ)‖₂ ≤ 2 √(2d) · ‖x - ρ‖_tr`. -/
theorem norm_vecAt_sub_le_of_diag_ge {d : ℕ} (hd : 0 < d) (r : Fin d)
    (x ρ : pureStates (Fin d)) (hdiag : (1 : ℝ) / (2 * (d : ℝ)) ≤ (x.1 r r).re)
    (htr : (x.1 - ρ.1).traceNorm < 1 / Real.sqrt (2 * (d : ℝ))) :
    ‖vecAt hd r x - vecAt hd r ρ‖ ≤ 2 * Real.sqrt (2 * (d : ℝ)) * (x.1 - ρ.1).traceNorm := by
  let a : EuclideanSpace ℂ (Fin d) := x.1.toEuclideanLin (EuclideanSpace.single r (1 : ℂ))
  let b : EuclideanSpace ℂ (Fin d) := ρ.1.toEuclideanLin (EuclideanSpace.single r (1 : ℂ))
  have ha_norm : ‖a‖ = Real.sqrt (x.1 r r).re := norm_pureState_single x r
  have hb_norm : ‖b‖ = Real.sqrt (ρ.1 r r).re := norm_pureState_single ρ r
  have ha_ge : 1 / Real.sqrt (2 * (d : ℝ)) ≤ ‖a‖ := by
    rw [ha_norm]
    have h1 : (1 / Real.sqrt (2 * (d : ℝ))) ^ 2 ≤ (x.1 r r).re := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      exact hdiag
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha_ge
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  have hab : ‖a - b‖ ≤ (x.1 - ρ.1).traceNorm := by
    have hsub : a - b = (x.1 - ρ.1).toEuclideanLin (EuclideanSpace.single r (1 : ℂ)) := by
      dsimp only [a, b]
      rw [map_sub, LinearMap.sub_apply]
    rw [hsub]
    exact norm_toEuclideanLin_single_le_traceNorm (x.1 - ρ.1) r
  have hb_pos : 0 < ‖b‖ := by
    have := norm_sub_norm_le a b
    linarith
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp hb_pos.ne'
  have hx_pos : 0 < (x.1 r r).re := lt_of_lt_of_le (by positivity) hdiag
  have hρ_pos : 0 < (ρ.1 r r).re := by
    by_contra hle
    push Not at hle
    have h0 : Real.sqrt (ρ.1 r r).re = 0 := Real.sqrt_eq_zero_of_nonpos hle
    rw [hb_norm, h0] at hb_pos
    exact lt_irrefl 0 hb_pos
  have hvx : vecAt hd r x = (‖a‖⁻¹ : ℝ) • a := by
    rw [vecAt_of_diag_pos hd r x hx_pos, ha_norm]
  have hvρ : vecAt hd r ρ = (‖b‖⁻¹ : ℝ) • b := by
    rw [vecAt_of_diag_pos hd r ρ hρ_pos, hb_norm]
  rw [hvx, hvρ]
  have hinv_le : 2 / ‖a‖ ≤ 2 * Real.sqrt (2 * (d : ℝ)) := by
    have h1 : ‖a‖⁻¹ ≤ Real.sqrt (2 * (d : ℝ)) := by
      have := inv_anti₀ (by positivity : 0 < 1 / Real.sqrt (2 * (d : ℝ))) ha_ge
      simpa [one_div] using this
    rw [div_eq_mul_inv]
    linarith
  calc
    ‖(‖a‖⁻¹ : ℝ) • a - (‖b‖⁻¹ : ℝ) • b‖
        ≤ (2 / ‖a‖) * ‖a - b‖ := norm_inv_smul_sub_le ha_ne hb_ne
    _ ≤ (2 * Real.sqrt (2 * (d : ℝ))) * (x.1 - ρ.1).traceNorm :=
      mul_le_mul hinv_le hab (norm_nonneg _) (by positivity)

end HouseholderAndBounds

/-! ### Modified Index Rule (`eq:r_xy`) and Norm Lower Bound (`eq:lower_bound`) -/

section SecondIndexRule

/-- Modified second chart-index rule `r'(x, y)` (`eq:r_xy`, `main.tex:876-880`): when
`‖x - y‖_tr < 1 / (2d)` reuse `r_x = dominantIndex hd x`, otherwise use `dominantIndex hd y`. -/
noncomputable def secondIndexRule {d : ℕ} (hd : 0 < d) (x y : pureStates (Fin d)) : Fin d :=
  if (x.1 - y.1).traceNorm < (1 : ℝ) / (2 * (d : ℝ)) then
    dominantIndex hd x
  else
    dominantIndex hd y

/-- Lower bound on the diagonal entry `y_{r', r'}` under `secondIndexRule`: always `≥ 1 / (2d)`. -/
theorem diag_ge_of_secondIndexRule {d : ℕ} (hd : 0 < d) (x y : pureStates (Fin d)) :
    (1 : ℝ) / (2 * (d : ℝ)) ≤ (y.1 (secondIndexRule hd x y) (secondIndexRule hd x y)).re := by
  unfold secondIndexRule
  split_ifs with hlt
  · let r := dominantIndex hd x
    have hx : (1 : ℝ) / (d : ℝ) ≤ (x.1 r r).re := dominantIndex_spec hd x
    have hdiff : |(x.1 r r).re - (y.1 r r).re| ≤ (x.1 - y.1).traceNorm := by
      have hcoord : ‖(x.1 - y.1) r r‖ ≤
          ‖(x.1 - y.1).toEuclideanLin (EuclideanSpace.single r 1)‖ := by
        have hv : ((x.1 - y.1).toEuclideanLin (EuclideanSpace.single r 1)).ofLp r =
            (x.1 - y.1) r r := by
          change ((x.1 - y.1) *ᵥ (EuclideanSpace.single r (1 : ℂ)).ofLp) r = (x.1 - y.1) r r
          rw [mulVec, dotProduct, Finset.sum_eq_single r]
          · simp [EuclideanSpace.single]
          · intro k _ hk; simp [EuclideanSpace.single, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hv]
        exact PiLp.norm_apply_le _ r
      have hre : |(x.1 r r).re - (y.1 r r).re| ≤ ‖(x.1 - y.1) r r‖ := by
        simpa [Matrix.sub_apply, Complex.sub_re] using Complex.abs_re_le_norm ((x.1 - y.1) r r)
      exact hre.trans (hcoord.trans (norm_toEuclideanLin_single_le_traceNorm (x.1 - y.1) r))
    have hsub : (x.1 r r).re - (y.1 r r).re ≤ (x.1 - y.1).traceNorm :=
      (le_abs_self _).trans hdiff
    have hhalf : (1 : ℝ) / (d : ℝ) - (1 : ℝ) / (2 * (d : ℝ)) = (1 : ℝ) / (2 * (d : ℝ)) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hd_ne]
      ring
    linarith
  · have hy : (1 : ℝ) / (d : ℝ) ≤ (y.1 (dominantIndex hd y) (dominantIndex hd y)).re :=
      dominantIndex_spec hd y
    have hle : (1 : ℝ) / (2 * (d : ℝ)) ≤ (1 : ℝ) / (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      exact one_div_le_one_div_of_le hd_pos (by linarith)
    exact hle.trans hy

/-- Uniform lower bound `eq:lower_bound` (`main.tex:871-938`) on the unnormalized superposition
vector `|α| vec_{r_x}(x) + |β| vec_{r_y}(y)` where `r_x = dominantIndex hd x` and
`r_y = if ‖α‖ = ‖β‖ then secondIndexRule hd x y else dominantIndex hd y`. -/
theorem norm_estimatedSuperpos_ge {d : ℕ} (hd : 0 < d) (α β : ℂ) (x y : pureStates (Fin d)) :
    let r_x := dominantIndex hd x
    let r_y := if ‖α‖ = ‖β‖ then secondIndexRule hd x y else dominantIndex hd y
    (if ‖α‖ = ‖β‖ then ‖α‖ / (4 * (d : ℝ)) else |‖α‖ - ‖β‖|) ≤
      ‖((‖α‖ : ℝ) : ℂ) • vecAt hd r_x x + ((‖β‖ : ℝ) : ℂ) • vecAt hd r_y y‖ := by
  intro r_x r_y
  have ha1 : ‖vecAt hd r_x x‖ = 1 := (isVecMap_vecAt hd r_x).norm_eq_one x
  have hb1 : ‖vecAt hd r_y y‖ = 1 := (isVecMap_vecAt hd r_y).norm_eq_one y
  by_cases heq : ‖α‖ = ‖β‖
  · simp only [heq, ↓reduceIte]
    have hsmul : ((‖β‖ : ℝ) : ℂ) • vecAt hd r_x x + ((‖β‖ : ℝ) : ℂ) • vecAt hd r_y y =
        ((‖β‖ : ℝ) : ℂ) • (vecAt hd r_x x + vecAt hd r_y y) := by
      rw [smul_add]
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg β)]
    have hsum_ge : 1 / (4 * (d : ℝ)) ≤ ‖vecAt hd r_x x + vecAt hd r_y y‖ := by
      by_cases hlt : (x.1 - y.1).traceNorm < (1 : ℝ) / (2 * (d : ℝ))
      · -- Case I (`main.tex:883-916`): `r_y = r_x` and `‖vec_{r_x}(x) - vec_{r_x}(y)‖ ≤ 1`.
        have hry : r_y = r_x := by
          dsimp only [r_y, r_x]
          rw [ite_eq_left heq]
          unfold secondIndexRule
          exact ite_eq_left hlt
        rw [hry]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hdiff_le : ‖vecAt hd r_x x - vecAt hd r_x y‖ ≤ 1 := by
          have hx_dom : (1 : ℝ) / (d : ℝ) ≤ (x.1 r_x r_x).re := dominantIndex_spec hd x
          let a : EuclideanSpace ℂ (Fin d) := x.1.toEuclideanLin (EuclideanSpace.single r_x 1)
          let b : EuclideanSpace ℂ (Fin d) := y.1.toEuclideanLin (EuclideanSpace.single r_x 1)
          have ha_n : ‖a‖ = Real.sqrt (x.1 r_x r_x).re := norm_pureState_single x r_x
          have hb_n : ‖b‖ = Real.sqrt (y.1 r_x r_x).re := norm_pureState_single y r_x
          have ha_ge : 1 / Real.sqrt (d : ℝ) ≤ ‖a‖ := by
            rw [ha_n]
            have hsq : (1 / Real.sqrt (d : ℝ)) ^ 2 ≤ (x.1 r_x r_x).re := by
              rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
              exact hx_dom
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (by positivity)] at this
          have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha_ge
          have hab : ‖a - b‖ ≤ (x.1 - y.1).traceNorm := by
            have : a - b = (x.1 - y.1).toEuclideanLin (EuclideanSpace.single r_x 1) := by
              dsimp only [a, b]; rw [map_sub, LinearMap.sub_apply]
            rw [this]; exact norm_toEuclideanLin_single_le_traceNorm (x.1 - y.1) r_x
          have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
            have : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg d)]; nlinarith
            exact (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg d)).mp this
          have hlt_a : (x.1 - y.1).traceNorm < ‖a‖ := by
            have h1' : (1 : ℝ) / (2 * (d : ℝ)) < 1 / Real.sqrt (d : ℝ) := by
              have : Real.sqrt (d : ℝ) < 2 * (d : ℝ) := by linarith
              exact one_div_lt_one_div_of_lt (by positivity) this
            linarith
          have hb_pos : 0 < ‖b‖ := by linarith [norm_sub_norm_le a b]
          have hx_p : 0 < (x.1 r_x r_x).re := lt_of_lt_of_le (by positivity) hx_dom
          have hy_p : 0 < (y.1 r_x r_x).re := by
            by_contra hle; push Not at hle
            rw [hb_n, Real.sqrt_eq_zero_of_nonpos hle] at hb_pos; exact lt_irrefl 0 hb_pos
          rw [vecAt_of_diag_pos hd r_x x hx_p, vecAt_of_diag_pos hd r_x y hy_p, ← ha_n, ← hb_n]
          have hinv : 2 / ‖a‖ ≤ 2 * Real.sqrt (d : ℝ) := by
            have := inv_anti₀ (by positivity : 0 < 1 / Real.sqrt (d : ℝ)) ha_ge
            rw [div_eq_mul_inv]
            simpa [one_div] using mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
          calc
            ‖(‖a‖⁻¹ : ℝ) • a - (‖b‖⁻¹ : ℝ) • b‖
                ≤ (2 / ‖a‖) * ‖a - b‖ :=
              norm_inv_smul_sub_le (norm_ne_zero_iff.mp ha_pos.ne') (norm_ne_zero_iff.mp hb_pos.ne')
            _ ≤ (2 * Real.sqrt (d : ℝ)) * ((1 : ℝ) / (2 * (d : ℝ))) :=
              mul_le_mul hinv (hab.trans hlt.le) (norm_nonneg _) (by positivity)
            _ = Real.sqrt (d : ℝ) / (d : ℝ) := by
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
              field_simp [hd_ne]
            _ ≤ 1 := by
              rw [div_le_one (by positivity)]; exact hsqrt_le
        have htri : ‖vecAt hd r_x x + vecAt hd r_x y‖ ≥ 1 := by
          have h2 : (2 : ℝ) = ‖(2 : ℝ) • vecAt hd r_x x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ha1, mul_one]
          have hsplit : (2 : ℝ) • vecAt hd r_x x =
              (vecAt hd r_x x + vecAt hd r_x y) + (vecAt hd r_x x - vecAt hd r_x y) := by
            rw [two_smul]; abel
          have hle :=
            norm_add_le (vecAt hd r_x x + vecAt hd r_x y) (vecAt hd r_x x - vecAt hd r_x y)
          rw [← hsplit, ← h2] at hle
          linarith
        have hquarter : 1 / (4 * (d : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      · -- Case II (`main.tex:918-929`): `‖x - y‖_tr ≥ 1 / (2d)`.
        push Not at hlt
        let a := vecAt hd r_x x
        let b := vecAt hd r_y y
        have ha_p : Cslib.Quantum.pureState a = x.1 := isVecMap_vecAt hd r_x x
        have hb_p : Cslib.Quantum.pureState b = y.1 := isVecMap_vecAt hd r_y y
        have htr_id : (x.1 - y.1).traceNorm = 2 * Real.sqrt (1 - ‖inner ℂ a b‖ ^ 2) := by
          rw [← ha_p, ← hb_p, traceNorm_pureState_sub ha1 hb1]
        have hinner_le : ‖inner ℂ a b‖ ≤ 1 := by
          calc
            ‖inner ℂ a b‖ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm (𝕜 := ℂ) a b
            _ = 1 := by rw [ha1, hb1, mul_one]
        have h1_sub_sq : 1 - ‖inner ℂ a b‖ ^ 2 = (1 / 4) * (x.1 - y.1).traceNorm ^ 2 := by
          rw [htr_id, mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg (inner ℂ a b)])]
          ring
        have hnorm_sq : ‖a + b‖ ^ 2 = 2 + 2 * (inner ℂ a b).re := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ha1, hb1, ← inner_conj_symm a b]
          simp only [RCLike.re_to_complex, map_one, one_pow, Complex.add_re, Complex.one_re,
            Complex.conj_re]
          ring
        have hre_ge : -‖inner ℂ a b‖ ≤ (inner ℂ a b).re := by
          have := Complex.abs_re_le_norm (inner ℂ a b)
          exact neg_le_of_abs_le this
        have hsq_ge : (1 / (4 * (d : ℝ))) ^ 2 ≤ ‖a + b‖ ^ 2 := by
          have htr_sq : (1 / (2 * (d : ℝ))) ^ 2 ≤ (x.1 - y.1).traceNorm ^ 2 :=
            sq_le_sq₀ (by positivity) (Matrix.traceNorm_nonneg _) |>.mpr hlt
          have hlin : (1 / 4) * (x.1 - y.1).traceNorm ^ 2 ≥ (1 / (4 * (d : ℝ))) ^ 2 := by
            have hring : (1 / 4 : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 = (1 / (4 * (d : ℝ))) ^ 2 := by ring
            linarith
          nlinarith [norm_nonneg (inner ℂ a b)]
        exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_ge
    calc
      ‖β‖ / (4 * (d : ℝ)) = ‖β‖ * (1 / (4 * (d : ℝ))) := by ring
      _ ≤ ‖β‖ * ‖vecAt hd r_x x + vecAt hd r_y y‖ :=
        mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg β)
  · simp only [heq, ↓reduceIte]
    have hrev := abs_norm_sub_norm_le (((‖α‖ : ℝ) : ℂ) • vecAt hd r_x x)
      (-(((‖β‖ : ℝ) : ℂ) • vecAt hd r_y y))
    rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg α),
      abs_of_nonneg (norm_nonneg β), ha1, hb1, mul_one, mul_one] at hrev
    exact hrev

end SecondIndexRule

end Papers.arxiv_2111_02391
