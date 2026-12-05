module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.PhaseTransition
public import Papers.arxiv_2103_11819.Anisotropic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination

/-!
# Basal-Plane Hadamard Duality and Anisotropic Phase Diagram

This module formalizes Section 5.1 of Nicholas Pomata, *Order, Disorder, and Transitions in
Decorated AKLT States on Bethe Lattices* (`arXiv:2103.11819v1`), proven under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Closed-form rational representation of the continuous-`γ` recurrence map `f_{γ,z}(W)` (`W ≠ 1`).
- The `2 × 2` `SU(2)` Hadamard transformation `H = (1 / sqrt 2) [[1, 1], [1, -1]]`, diagonal-to-
  basal conjugation, and the Hadamard-conjugated recurrence `g̃_{γ,z}(V)` (`eq:fhadamard`).
- Exact `xy`/`z` duality `g_{γ,z}(V) = g̃_{γ̂,z}(V)` with `γ̂ = 1 / (1 + 2 γ)` (`eq:xz-duality`),
  mapping `[0, ∞)` strictly antitonic onto `(0, 1]`, fixing `γ = 1/2`, and sending `γ_x = 3/(z - 4)`
  to `γ_z = (z - 4)/(z + 2)`.
- Exact linear stability slope `g'_{γ,z}(0) = ((z - 1) / 3) * (γ / (1 + γ))` at the disordered
  fixed point `V = 0`, existence of basal-plane (`xy`) ordered fixed points `V₀ ∈ (0, 1)` for
  `γ > γ_x` (`z ≥ 5`), and the 7-regime phase diagram across coordination numbers `z ≥ 3`.

## Source correspondence

- `contRecurMap_closed_form`, `hadamardMat`, `hadamardMat_conj_diag`, `hadamardConjugateMap`,
  `hadamardConjugateMap_def`, `hadamardConjugateMap_closed_form`: Section 5.1, `eq:fhadamard`.
- `dualGamma`, `basalRecurMap_eq_hadamardConjugate`, `dualGamma_mem_Ioc`, `dualGamma_half`,
  `dualGamma_strictAntiOn`, `tendsto_dualGamma_atTop`: Section 5.1, `eq:xz-duality`.
- `critGammaZ`, `critGammaX`, `dualCritGammaZ`, `dualGamma_critGammaX`: Section 5.1, critical
  thresholds `γ_z`, `γ_x`, and `γ_{Az}`.
- `tendsto_basalRecurMap_div_self`, `basalSlope`, `basalSlope_def`,
  `exists_basal_ordered_fixedPoint`: Section 5.1, basal linear instability and ordered fixed
  points.
- `phaseDiagram_z3`, `phaseDiagram_z4`, `phaseDiagram_4_to_7`, `phaseDiagram_z7`,
  `phaseDiagram_7_to_10`, `phaseDiagram_z10`, `phaseDiagram_gt_10`,
  `phaseDiagram_z3_disordered`, `phaseDiagram_z4_disordered`, `phaseDiagram_4_to_7_regimes`,
  `phaseDiagram_z7_regimes`, `phaseDiagram_7_to_10_regimes`, `phaseDiagram_z10_regimes`,
  `phaseDiagram_gt_10_regimes`: Section 5.1, itemized 7-regime phase diagram.
-/

public section

namespace Papers.arxiv_2103_11819

open Filter Finset Matrix Topology

/-! ### Closed-Form Recurrence and Hadamard Conjugacy (`eq:fhadamard`, `eq:xz-duality`) -/

private theorem contRecurNum_closed_form (γ : ℝ) (z : ℕ) (W : ℝ) :
    (1 - W) ^ 2 * contRecurNum γ z W =
      (1 + γ * (z : ℝ)) - γ * ((z : ℝ) + 1) * W - ((z : ℝ) + 1) * W ^ z +
        ((z : ℝ) + γ) * W ^ (z + 1) := by
  have hgeom : ∀ k : ℕ, (1 - W) * ∑ i ∈ range k, W ^ i = 1 - W ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [sum_range_succ, mul_add, ihm]
      ring
  rw [contRecurNum_def]
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hshift :
        ∑ i ∈ range k, (((k : ℝ) + 1 - (i : ℝ)) * γ + ((i : ℝ) + 1)) * W ^ i =
          (∑ i ∈ range k, (((k : ℝ) - (i : ℝ)) * γ + ((i : ℝ) + 1)) * W ^ i) +
            γ * ∑ i ∈ range k, W ^ i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    have hterm_g :
        (1 - W) ^ 2 * (γ * ∑ i ∈ range k, W ^ i) =
          (1 - W) * γ * ((1 - W) * ∑ i ∈ range k, W ^ i) := by ring
    rw [mul_add, hshift, mul_add, ih, hterm_g, hgeom]
    ring

private theorem contRecurDen_closed_form (γ : ℝ) (z : ℕ) (W : ℝ) :
    (1 - W) ^ 2 * contRecurDen γ z W =
      ((z : ℝ) + γ) - ((z : ℝ) + 1) * W - γ * ((z : ℝ) + 1) * W ^ z +
        (1 + γ * (z : ℝ)) * W ^ (z + 1) := by
  have hgeom : ∀ k : ℕ, (1 - W) * ∑ i ∈ range k, W ^ i = 1 - W ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [sum_range_succ, mul_add, ihm]
      ring
  rw [contRecurDen_def]
  induction z with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hshift :
        ∑ i ∈ range k, (((i : ℝ) + 1) * γ + ((k : ℝ) + 1 - (i : ℝ))) * W ^ i =
          (∑ i ∈ range k, (((i : ℝ) + 1) * γ + ((k : ℝ) - (i : ℝ))) * W ^ i) +
            ∑ i ∈ range k, W ^ i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    have hterm_g :
        (1 - W) ^ 2 * ∑ i ∈ range k, W ^ i =
          (1 - W) * ((1 - W) * ∑ i ∈ range k, W ^ i) := by ring
    rw [mul_add, hshift, mul_add, ih, hterm_g, hgeom]
    ring

/-- Closed-form expression for `f_{\gamma,z}(W)` (`W ≠ 1`) in Section 5.1:
`f_{\gamma,z}(W) = ((1 + \gamma z) - \gamma(z+1)W - (z+1)W^z + (z+\gamma)W^{z+1}) /`
`((z+\gamma) - (z+1)W - \gamma(z+1)W^z + (1+\gamma z)W^{z+1})`. -/
theorem contRecurMap_closed_form (γ : ℝ) (z : ℕ) {W : ℝ} (hW : W ≠ 1) :
    contRecurMap γ z W =
      ((1 + γ * (z : ℝ)) - γ * ((z : ℝ) + 1) * W - ((z : ℝ) + 1) * W ^ z +
        ((z : ℝ) + γ) * W ^ (z + 1)) /
      (((z : ℝ) + γ) - ((z : ℝ) + 1) * W - γ * ((z : ℝ) + 1) * W ^ z +
        (1 + γ * (z : ℝ)) * W ^ (z + 1)) := by
  have h1W : 1 - W ≠ 0 := sub_ne_zero.mpr hW.symm
  have h1W2 : (1 - W) ^ 2 ≠ 0 := pow_ne_zero 2 h1W
  rw [contRecurMap_def, ← mul_div_mul_left (contRecurNum γ z W) (contRecurDen γ z W) h1W2,
    contRecurNum_closed_form, contRecurDen_closed_form]

/-- `2 × 2` `SU(2)` Hadamard matrix `H = (1 / sqrt 2) [[1, 1], [1, -1]]` (Section 5.1). -/
@[expose] noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

/-- Hadamard conjugation of a `z`-polarized diagonal transfer matrix `diag(Z, Y)` yields the
`x`-polarized matrix with diagonal `(Y + Z) / 2` and off-diagonal `(Z - Y) / 2` (Section 5.1). -/
theorem hadamardMat_conj_diag (Y Z : ℝ) :
    hadamardMat * !![Z, 0; 0, Y] * hadamardMatᵀ =
      !![(Y + Z) / 2, (Z - Y) / 2;
         (Z - Y) / 2, (Y + Z) / 2] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs_ne] <;>
    rw [hsq] <;>
    ring

/-- Hadamard-transformed recurrence
`g̃_{γ,z}(V) = (1 - f_{γ,z}((1 - V)/(1 + V))) / (1 + f_{γ,z}((1 - V)/(1 + V)))`
(`eq:fhadamard`). -/
@[expose] noncomputable def hadamardConjugateMap (γ : ℝ) (z : ℕ) (V : ℝ) : ℝ :=
  (1 - contRecurMap γ z ((1 - V) / (1 + V))) /
    (1 + contRecurMap γ z ((1 - V) / (1 + V)))

lemma hadamardConjugateMap_def (γ : ℝ) (z : ℕ) (V : ℝ) :
    hadamardConjugateMap γ z V =
      (1 - contRecurMap γ z ((1 - V) / (1 + V))) /
        (1 + contRecurMap γ z ((1 - V) / (1 + V))) :=
  rfl

/-- Closed-form expression for `g̃_{γ,z}(V)` (`eq:fhadamard`, corrected):
`g̃_{γ,z}(V) = ((1 - \gamma) / (1 + \gamma)) *`
`(((V z - 1)(1 + V)^z + (1 + V z)(1 - V)^z) / (V(z + 1)[(1 + V)^z - (1 - V)^z]))`. -/
theorem hadamardConjugateMap_closed_form {γ : ℝ} (hγ : γ ≠ -1) (z : ℕ) {V : ℝ}
    (hV0 : V ≠ 0) (hVp1 : 1 + V ≠ 0)
    (hodd : (1 + V) ^ z - (1 - V) ^ z ≠ 0)
    (hdenW : contRecurDen γ z ((1 - V) / (1 + V)) ≠ 0) :
    hadamardConjugateMap γ z V =
      ((1 - γ) / (1 + γ)) *
        (((V * (z : ℝ) - 1) * (1 + V) ^ z + (1 + V * (z : ℝ)) * (1 - V) ^ z) /
          (V * ((z : ℝ) + 1) * ((1 + V) ^ z - (1 - V) ^ z))) := by
  have hW_ne1 : (1 - V) / (1 + V) ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hVp1] at h1
    apply hV0
    linarith
  have h1γ : 1 + γ ≠ 0 := by
    intro h0
    apply hγ
    linarith
  have hz1 : (z : ℝ) + 1 ≠ 0 := by positivity
  have hVpz : (1 + V) ^ (z + 1) ≠ 0 := pow_ne_zero (z + 1) hVp1
  set N0 : ℝ :=
    (1 + γ * (z : ℝ)) - γ * ((z : ℝ) + 1) * ((1 - V) / (1 + V)) -
      ((z : ℝ) + 1) * ((1 - V) / (1 + V)) ^ z +
      ((z : ℝ) + γ) * ((1 - V) / (1 + V)) ^ (z + 1)
  set D0 : ℝ :=
    ((z : ℝ) + γ) - ((z : ℝ) + 1) * ((1 - V) / (1 + V)) -
      γ * ((z : ℝ) + 1) * ((1 - V) / (1 + V)) ^ z +
      (1 + γ * (z : ℝ)) * ((1 - V) / (1 + V)) ^ (z + 1)
  have hN0_scaled :
      (1 + V) ^ (z + 1) * N0 =
        (1 + γ * (z : ℝ)) * (1 + V) ^ (z + 1) -
          γ * ((z : ℝ) + 1) * (1 - V) * (1 + V) ^ z -
          ((z : ℝ) + 1) * (1 - V) ^ z * (1 + V) +
          ((z : ℝ) + γ) * (1 - V) ^ (z + 1) := by
    dsimp [N0]
    rw [div_pow, div_pow, pow_succ (1 + V) z]
    field_simp [hVp1]
  have hD0_scaled :
      (1 + V) ^ (z + 1) * D0 =
        ((z : ℝ) + γ) * (1 + V) ^ (z + 1) -
          ((z : ℝ) + 1) * (1 - V) * (1 + V) ^ z -
          γ * ((z : ℝ) + 1) * (1 - V) ^ z * (1 + V) +
          (1 + γ * (z : ℝ)) * (1 - V) ^ (z + 1) := by
    dsimp [D0]
    rw [div_pow, div_pow, pow_succ (1 + V) z]
    field_simp [hVp1]
  have hdiff_scaled :
      (1 + V) ^ (z + 1) * (D0 - N0) =
        2 * (1 - γ) * ((V * (z : ℝ) - 1) * (1 + V) ^ z + (1 + V * (z : ℝ)) * (1 - V) ^ z) := by
    rw [mul_sub, hD0_scaled, hN0_scaled, pow_succ (1 + V) z, pow_succ (1 - V) z]
    ring
  have hsum_scaled :
      (1 + V) ^ (z + 1) * (D0 + N0) =
        2 * (1 + γ) * (V * ((z : ℝ) + 1) * ((1 + V) ^ z - (1 - V) ^ z)) := by
    rw [mul_add, hD0_scaled, hN0_scaled, pow_succ (1 + V) z, pow_succ (1 - V) z]
    ring
  have hsum_ne : D0 + N0 ≠ 0 := by
    intro h0
    have hprod : (1 + V) ^ (z + 1) * (D0 + N0) = 0 := by rw [h0, mul_zero]
    rw [hsum_scaled] at hprod
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1γ)
      (mul_ne_zero (mul_ne_zero hV0 hz1) hodd) hprod
  have h1W : 1 - (1 - V) / (1 + V) ≠ 0 := sub_ne_zero.mpr hW_ne1.symm
  have hD0 : D0 ≠ 0 := by
    dsimp [D0]
    rw [← contRecurDen_closed_form γ z ((1 - V) / (1 + V))]
    exact mul_ne_zero (pow_ne_zero 2 h1W) hdenW
  unfold hadamardConjugateMap
  rw [contRecurMap_closed_form γ z hW_ne1]
  change (1 - N0 / D0) / (1 + N0 / D0) = _
  have hq : (1 - N0 / D0) / (1 + N0 / D0) =
      ((1 + V) ^ (z + 1) * (D0 - N0)) / ((1 + V) ^ (z + 1) * (D0 + N0)) := by
    field_simp [hD0, hsum_ne, hVpz]
  rw [hq, hdiff_scaled, hsum_scaled]
  have hden : V * ((z : ℝ) + 1) * ((1 + V) ^ z - (1 - V) ^ z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hV0 hz1) hodd
  field_simp [h1γ, hden]

/-- Dual basal-plane interpolation parameter `γ̂ = 1 / (1 + 2 γ)` (`eq:xz-duality`). -/
@[expose] noncomputable def dualGamma (γ : ℝ) : ℝ :=
  1 / (1 + 2 * γ)

/-- Exact `xy`/`z` duality: `g_{γ,z}(V) = g̃_{γ̂,z}(V)` where `γ̂ = 1 / (1 + 2 γ)`
(`eq:xz-duality`). -/
theorem basalRecurMap_eq_hadamardConjugate {γ : ℝ} (hγ1 : γ ≠ -1) (hγ2 : 1 + 2 * γ ≠ 0)
    (z : ℕ) {V : ℝ} (hV0 : V ≠ 0) (hVp1 : 1 + V ≠ 0)
    (hodd : (1 + V) ^ z - (1 - V) ^ z ≠ 0)
    (hdenW : contRecurDen (dualGamma γ) z ((1 - V) / (1 + V)) ≠ 0) :
    basalRecurMap γ z V = hadamardConjugateMap (dualGamma γ) z V := by
  have h1γ : 1 + γ ≠ 0 := by
    intro h0
    apply hγ1
    linarith
  have hdual_ne : dualGamma γ ≠ -1 := by
    unfold dualGamma
    intro h0
    rw [div_eq_iff hγ2] at h0
    apply h1γ
    linarith
  rw [basalRecurMap_def, hadamardConjugateMap_closed_form hdual_ne z hV0 hVp1 hodd hdenW]
  congr 1
  unfold dualGamma
  have hnum_ne : 1 + 2 * γ + 1 ≠ 0 := by
    intro h0
    apply h1γ
    linarith
  have h1d : 1 + 1 / (1 + 2 * γ) ≠ 0 := by
    rw [one_add_div hγ2]
    exact div_ne_zero hnum_ne hγ2
  have hγ2' : 1 + γ * 2 ≠ 0 := by
    intro h0
    apply hγ2
    linear_combination h0
  have h2γ2 : 2 + γ * 2 ≠ 0 := by
    intro h0
    apply h1γ
    linear_combination (1 / 2 : ℝ) * h0
  have h1g2 : 1 + γ * 2 + 1 ≠ 0 := by
    intro h0
    apply h1γ
    linear_combination (1 / 2 : ℝ) * h0
  have h1d' : 1 + (1 + γ * 2)⁻¹ ≠ 0 := by simpa [mul_comm, one_div] using h1d
  field_simp [h1γ, hγ2, hγ2', h2γ2, h1d, h1d']
  apply mul_right_cancel₀ h2γ2
  apply mul_right_cancel₀ h1g2
  have hinv1 : (2 + γ * 2)⁻¹ * (2 + γ * 2) = 1 := inv_mul_cancel₀ h2γ2
  have hdiv1 : (1 + γ) * (1 + γ * 2 - 1) / (1 + γ * 2 + 1) * (1 + γ * 2 + 1) =
      (1 + γ) * (1 + γ * 2 - 1) := div_mul_cancel₀ _ h1g2
  linear_combination
    (2 * (γ + γ ^ 2) * (1 + γ * 2 + 1)) * hinv1 - (2 + γ * 2) * hdiv1

/-- For `γ ≥ 0`, the dual parameter `γ̂ = 1 / (1 + 2 γ)` lies in `(0, 1]` (Section 5.1). -/
theorem dualGamma_mem_Ioc {γ : ℝ} (hγ : 0 ≤ γ) :
    dualGamma γ ∈ Set.Ioc (0 : ℝ) 1 := by
  unfold dualGamma
  refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- At the isotropic undeformed point `γ = 1/2`, `γ̂ = 1/2` (Section 5.1). -/
theorem dualGamma_half :
    dualGamma (1 / 2) = 1 / 2 := by
  unfold dualGamma
  norm_num

/-- The `xy`/`z` duality map `γ ↦ γ̂ = 1 / (1 + 2 γ)` is strictly antitone on `[0, ∞)`
(Section 5.1). -/
theorem dualGamma_strictAntiOn :
    StrictAntiOn dualGamma (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1 : 0 < 1 + 2 * γ₁ := by linarith [show (0 : ℝ) ≤ γ₁ from hγ₁]
  unfold dualGamma
  exact one_div_lt_one_div_of_lt h1 (by linarith)

/-- As `γ → +∞`, the dual parameter `γ̂ = 1 / (1 + 2 γ)` converges to `0` (Section 5.1). -/
theorem tendsto_dualGamma_atTop :
    Filter.Tendsto dualGamma Filter.atTop (nhds 0) := by
  unfold dualGamma
  have hlin : Tendsto (fun γ : ℝ ↦ 1 + 2 * γ) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop (by norm_num))
  exact tendsto_const_nhds.div_atTop hlin

/-! ### Critical Thresholds and Basal-Plane Linear Stability (Section 5.1) -/

/-- Symmetry-axis critical threshold `γ_z = (z - 4) / (z + 2)` (Section 5.1). -/
@[expose] noncomputable def critGammaZ (z : ℕ) : ℝ :=
  critGamma z

/-- Basal-plane critical threshold `γ_x = 3 / (z - 4)` solving `γ̂(γ_x) = γ_z`
(Section 5.1). -/
@[expose] noncomputable def critGammaX (z : ℕ) : ℝ :=
  3 / ((z : ℝ) - 4)

/-- Dual antiferromagnetic symmetry-axis threshold `γ_{Az} = γ_z⁻¹ = (z + 2) / (z - 4)`
(Section 5.1). -/
@[expose] noncomputable def dualCritGammaZ (z : ℕ) : ℝ :=
  (critGammaZ z)⁻¹

/-- Under the `xy`/`z` duality `γ ↦ γ̂ = 1 / (1 + 2 γ)`, the basal critical threshold `γ_x`
maps directly to `γ_z` for all `z ≥ 5` (`eq:xz-duality`). -/
theorem dualGamma_critGammaX {z : ℕ} (hz : 5 ≤ z) :
    dualGamma (critGammaX z) = critGammaZ z := by
  have hz5 : (5 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz4 : (z : ℝ) - 4 ≠ 0 := by linarith
  have hz2 : (z : ℝ) + 2 ≠ 0 := by linarith
  have hz2' : 2 + (z : ℝ) ≠ 0 := by
    intro h0
    apply hz2
    linear_combination h0
  unfold dualGamma critGammaX critGammaZ
  rw [critGamma_def]
  field_simp [hz4, hz2, hz2']
  rw [div_eq_one_iff_eq (by linarith)]
  ring

private lemma add_pow_sub_sub_pow_ne_zero {z : ℕ} (hz : 1 ≤ z) {V : ℝ}
    (hV_gt : -1 < V) (hV_lt : V < 1) (hV0 : V ≠ 0) :
    (1 + V) ^ z - (1 - V) ^ z ≠ 0 := by
  rcases lt_or_gt_of_ne hV0 with hneg | hpos
  · have hlt : (1 + V) ^ z < (1 - V) ^ z :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.ne_of_gt hz)
    linarith
  · have hlt : (1 - V) ^ z < (1 + V) ^ z :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.ne_of_gt hz)
    linarith

private theorem tendsto_basalRecurMap_one_div_self {z : ℕ} (hz : 1 ≤ z) :
    Filter.Tendsto (fun V ↦ basalRecurMap 1 z V / V) (nhdsWithin 0 {0}ᶜ)
      (nhds ((((z : ℝ) - 1) / 3) * (1 / 2))) := by
  let φ : ℝ → ℝ := fun V ↦ (1 - V) / (1 + V)
  let f : ℝ → ℝ := contRecurMap (1 / 3) z
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hf1 : f 1 = 1 := contRecurMap_one (by norm_num) hz
  have hdφ : HasDerivAt φ (-2) 0 := by
    have h1 : HasDerivAt (fun V : ℝ ↦ 1 - V) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun V : ℝ ↦ 1 + V) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).congr_deriv (by ring)
    refine (h1.div h2 (by norm_num)).congr_deriv ?_
    norm_num
  have hdf_diff : DifferentiableAt ℝ f 1 := by
    have hpoly : ∀ c : ℕ → ℝ, DifferentiableAt ℝ (fun x ↦ ∑ i ∈ range z, c i * x ^ i) 1 := by
      intro c
      have hterm : ∀ i ∈ range z,
          HasDerivAt (fun x : ℝ ↦ c i * x ^ i) (c i * ((i : ℝ) * (1 : ℝ) ^ (i - 1))) 1 :=
        fun i _ ↦ (hasDerivAt_pow i (1 : ℝ)).const_mul (c i)
      convert (HasDerivAt.sum hterm).differentiableAt using 1
      ext x
      simp
    have hnum : DifferentiableAt ℝ (fun x ↦ contRecurNum (1 / 3) z x) 1 := by
      simp only [contRecurNum_def]
      exact hpoly _
    have hden : DifferentiableAt ℝ (fun x ↦ contRecurDen (1 / 3) z x) 1 := by
      simp only [contRecurDen_def]
      exact hpoly _
    have hden_ne : contRecurDen (1 / 3) z 1 ≠ 0 :=
      ne_of_gt (contRecurDen_pos (by norm_num) hz zero_le_one)
    exact hnum.div hden hden_ne
  have hdf : HasDerivAt f (deriv f 1) (φ 0) := hφ0 ▸ hdf_diff.hasDerivAt
  have hcomp : HasDerivAt (f ∘ φ) (deriv f 1 * (-2)) 0 := hdf.comp (0 : ℝ) hdφ
  have hd_had : HasDerivAt (hadamardConjugateMap (1 / 3) z) (deriv f 1) 0 := by
    have h1m : HasDerivAt (fun V ↦ 1 - (f ∘ φ) V) (-(deriv f 1 * (-2))) 0 :=
      (hcomp.const_sub 1).congr_deriv (by ring)
    have h1p : HasDerivAt (fun V ↦ 1 + (f ∘ φ) V) (deriv f 1 * (-2)) 0 :=
      (hcomp.const_add 1).congr_deriv (by ring)
    have hden0 : 1 + (f ∘ φ) 0 ≠ 0 := by simp [Function.comp_apply, hφ0, hf1]
    have hdiv := h1m.div h1p hden0
    refine hdiv.congr_deriv ?_
    simp only [Function.comp_apply, hφ0, hf1]
    ring
  have hhad0 : hadamardConjugateMap (1 / 3) z 0 = 0 := by
    rw [hadamardConjugateMap_def, show (1 - (0 : ℝ)) / (1 + 0) = 1 by norm_num]
    change (1 - f 1) / (1 + f 1) = 0
    rw [hf1]
    norm_num
  have hsl : Tendsto (slope (hadamardConjugateMap (1 / 3) z) 0) (nhdsWithin 0 {0}ᶜ)
      (nhds (deriv f 1)) :=
    hasDerivAt_iff_tendsto_slope.mp hd_had
  have hdual1 : dualGamma 1 = 1 / 3 := by unfold dualGamma; norm_num
  have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  have hev_eq :
      (slope (hadamardConjugateMap (1 / 3) z) 0) =ᶠ[nhdsWithin (0 : ℝ) {0}ᶜ]
        (fun V ↦ basalRecurMap 1 z V / V) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hball] with V hV hV0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hV
    have hV0' : V ≠ 0 := hV0
    have hVp1 : 1 + V ≠ 0 := by linarith
    have hodd : (1 + V) ^ z - (1 - V) ^ z ≠ 0 :=
      add_pow_sub_sub_pow_ne_zero hz hV.1 hV.2 hV0'
    have hW_pos : 0 < (1 - V) / (1 + V) := div_pos (by linarith) (by linarith)
    have hdenW : contRecurDen (dualGamma 1) z ((1 - V) / (1 + V)) ≠ 0 := by
      rw [hdual1]
      exact ne_of_gt (contRecurDen_pos (by norm_num) hz (le_of_lt hW_pos))
    have hbasal := basalRecurMap_eq_hadamardConjugate (by norm_num : (1 : ℝ) ≠ -1)
      (by norm_num : 1 + 2 * (1 : ℝ) ≠ 0) z hV0' hVp1 hodd hdenW
    rw [hdual1] at hbasal
    rw [slope_def_field, hhad0, sub_zero, sub_zero, hbasal]
  have hderiv_val : deriv f 1 = (((z : ℝ) - 1) / 3) * (1 / 2) := by
    dsimp [f]
    rw [deriv_contRecurMap_one (by norm_num : (1 / 3 : ℝ) ≠ -1) hz]
    ring
  rw [← hderiv_val]
  exact hsl.congr' hev_eq

/-- Exact linear stability slope of the basal-plane recurrence `g_{γ,z}(V)` at the disordered
fixed point `V = 0`: `lim_{V → 0} g_{γ,z}(V) / V = ((z - 1) / 3) * (γ / (1 + γ))`
(Section 5.1). -/
theorem tendsto_basalRecurMap_div_self {γ : ℝ} (hγ : γ ≠ -1) {z : ℕ} (hz : 1 ≤ z) :
    Filter.Tendsto (fun V ↦ basalRecurMap γ z V / V) (nhdsWithin 0 {0}ᶜ)
      (nhds ((((z : ℝ) - 1) / 3) * (γ / (1 + γ)))) := by
  have _ := hγ
  have hlim1 := (tendsto_basalRecurMap_one_div_self hz).const_mul (2 * γ / (1 + γ))
  have hev :
      (fun V ↦ (2 * γ / (1 + γ)) * (basalRecurMap 1 z V / V)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun V ↦ basalRecurMap γ z V / V) :=
    Eventually.of_forall fun V ↦ by simp only [basalRecurMap_def]; ring
  rw [show (((z : ℝ) - 1) / 3) * (γ / (1 + γ)) =
      (2 * γ / (1 + γ)) * ((((z : ℝ) - 1) / 3) * (1 / 2)) by ring]
  exact hlim1.congr' hev

/-- Linear stability slope `g'_{γ,z}(0) = ((z - 1) / 3) * (γ / (1 + γ))` of the basal-plane
recurrence map `g_{γ,z}` at the disordered fixed point `V = 0` (Section 5.1). -/
@[expose] noncomputable def basalSlope (γ : ℝ) (z : ℕ) : ℝ :=
  (((z : ℝ) - 1) / 3) * (γ / (1 + γ))

lemma basalSlope_def (γ : ℝ) (z : ℕ) :
    basalSlope γ z = (((z : ℝ) - 1) / 3) * (γ / (1 + γ)) :=
  rfl

/-- Existence of a basal-plane (`xy`) ordered fixed point `V₀ ∈ (0, 1)` for `γ > γ_x` and `z ≥ 5`
(Section 5.1). -/
theorem exists_basal_ordered_fixedPoint {z : ℕ} (hz : 5 ≤ z) {γ : ℝ} (hγ : critGammaX z < γ) :
    ∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ z V₀ = V₀ := by
  have hz5 : (5 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
  have hz1 : 1 ≤ z := by omega
  have hγx_pos : 0 < critGammaX z := by
    unfold critGammaX
    exact div_pos (by norm_num) (by linarith)
  have hγ_pos : 0 < γ := lt_trans hγx_pos hγ
  have hdual_pos : 0 < dualGamma γ := (dualGamma_mem_Ioc (le_of_lt hγ_pos)).1
  have hdual_lt : dualGamma γ < critGamma z := by
    calc
      dualGamma γ < dualGamma (critGammaX z) :=
        dualGamma_strictAntiOn (le_of_lt hγx_pos) (le_of_lt hγ_pos) hγ
      _ = critGammaZ z := dualGamma_critGammaX hz
      _ = critGamma z := rfl
  obtain ⟨W₀, hW₀_mem, hW₀_fix, _⟩ :=
    exists_cont_ordered_fixedPoint hz (le_of_lt hdual_pos) hdual_lt
  set V₀ : ℝ := (1 - W₀) / (1 + W₀)
  have h1pW : 0 < 1 + W₀ := by linarith [hW₀_mem.1]
  have h1mW : 0 < 1 - W₀ := by linarith [hW₀_mem.2]
  have hV₀_pos : 0 < V₀ := div_pos h1mW h1pW
  have hV₀_lt1 : V₀ < 1 := (div_lt_one h1pW).mpr (by linarith [hW₀_mem.1])
  have hW_eq : (1 - V₀) / (1 + V₀) = W₀ := by
    dsimp [V₀]
    field_simp [ne_of_gt h1pW]
    ring
  have hodd : (1 + V₀) ^ z - (1 - V₀) ^ z ≠ 0 :=
    add_pow_sub_sub_pow_ne_zero hz1 (by linarith) hV₀_lt1 (ne_of_gt hV₀_pos)
  have hdenW : contRecurDen (dualGamma γ) z ((1 - V₀) / (1 + V₀)) ≠ 0 := by
    rw [hW_eq]
    exact ne_of_gt (contRecurDen_pos (le_of_lt hdual_pos) hz1 (le_of_lt hW₀_mem.1))
  have hbasal := basalRecurMap_eq_hadamardConjugate (by linarith : γ ≠ -1)
    (by linarith : 1 + 2 * γ ≠ 0) z (ne_of_gt hV₀_pos) (by linarith : 1 + V₀ ≠ 0) hodd hdenW
  refine ⟨V₀, ⟨hV₀_pos, hV₀_lt1⟩, ?_⟩
  rw [hbasal, hadamardConjugateMap_def, hW_eq, hW₀_fix]

/-! ### Phase Diagram Across Coordination Numbers (`z ≥ 3`, Section 5.1) -/

private lemma basalSlope_lt_one_iff {γ : ℝ} (hγ : -1 < γ) {z : ℕ} (hz : 1 ≤ z) :
    basalSlope γ z < 1 ↔ ((z : ℝ) - 4) * γ < 3 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  rw [basalSlope_def, div_mul_div_comm, div_lt_one (by positivity)]
  constructor <;> intro h <;> linarith

private lemma abs_deriv_contRecurMap_one_lt_one_iff {γ : ℝ} (hγ : -1 < γ) {z : ℕ} (hz : 2 ≤ z) :
    |deriv (contRecurMap γ z) 1| < 1 ↔
      (z : ℝ) - 4 < γ * ((z : ℝ) + 2) ∧ ((z : ℝ) - 4) * γ < (z : ℝ) + 2 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hz1 : 1 ≤ z := by omega
  rw [deriv_contRecurMap_one (ne_of_gt hγ) hz1, div_mul_div_comm, abs_lt,
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Phase diagram for `z = 3`: both `γ_z < 0` and `γ_x < 0`, so the system is disordered
for all `γ ≥ 0` (Section 5.1, item 1). -/
theorem phaseDiagram_z3 :
    critGammaZ 3 < 0 ∧ critGammaX 3 < 0 := by
  unfold critGammaZ critGammaX
  rw [critGamma_def]
  norm_num

/-- Phase diagram for `z = 4`: `γ_z = 0` and `γ̂(γ) > γ_z` for every `γ ≥ 0` (Section 5.1,
item 2). -/
theorem phaseDiagram_z4 {γ : ℝ} (hγ : 0 ≤ γ) :
    critGammaZ 4 = 0 ∧ critGammaZ 4 < dualGamma γ := by
  unfold critGammaZ dualGamma
  rw [critGamma_def]
  refine ⟨by norm_num, ?_⟩
  norm_num
  positivity

/-- Phase diagram for `4 < z < 7`: `1 < γ_x < γ_{Az}`, dividing the `z`-antiferromagnetic
region `γ > 1` into fully disordered `(1, γ_x)`, `z`-disordered/`xy`-ordered `(γ_x, γ_{Az})`,
and fully ordered `(γ_{Az}, ∞)` (Section 5.1, item 3). -/
theorem phaseDiagram_4_to_7 {z : ℕ} (hz1 : 4 < z) (hz2 : z < 7) :
    1 < critGammaX z ∧ critGammaX z < dualCritGammaZ z := by
  have hz_ge5 : (5 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 5 ≤ z by omega)
  have hz_le6 : (z : ℝ) ≤ 6 := by exact_mod_cast (show z ≤ 6 by omega)
  unfold critGammaX dualCritGammaZ critGammaZ
  rw [critGamma_def, inv_div]
  refine ⟨?_, ?_⟩
  · rw [one_lt_div (by linarith)]
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Phase diagram for `z = 7`: the basal transition occurs at the self-dual decoupling point
`γ_x = 1` (Section 5.1, item 4). -/
theorem phaseDiagram_z7 :
    critGammaX 7 = 1 := by
  unfold critGammaX
  norm_num

/-- Phase diagram for `7 < z < 10`: `0 < γ_z < γ_x < 1`, giving easy-axis `[0, γ_z)`, fully
disordered `(γ_z, γ_x)`, and easy-plane `(γ_x, 1)` regimes (Section 5.1, item 5). -/
theorem phaseDiagram_7_to_10 {z : ℕ} (hz1 : 7 < z) (hz2 : z < 10) :
    0 < critGammaZ z ∧ critGammaZ z < critGammaX z ∧ critGammaX z < 1 := by
  have hz_ge8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 8 ≤ z by omega)
  have hz_le9 : (z : ℝ) ≤ 9 := by exact_mod_cast (show z ≤ 9 by omega)
  unfold critGammaZ critGammaX
  rw [critGamma_def]
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [div_lt_one (by linarith)]
    linarith

/-- Phase diagram for `z = 10`: isotropic critical point `γ_x = γ_z = 1/2` (Section 5.1,
item 6). -/
theorem phaseDiagram_z10 :
    critGammaX 10 = 1 / 2 ∧ critGammaZ 10 = 1 / 2 := by
  unfold critGammaX critGammaZ
  rw [critGamma_def]
  norm_num

/-- Phase diagram for `z > 10`: `0 < γ_x < 1/2 < γ_z < 1`, giving pure symmetry-axis order
`[0, γ_x)`, coexisting `z` and `xy` order `(γ_x, γ_z)`, and pure basal-plane order `(γ_z, 1)`
(Section 5.1, item 7). -/
theorem phaseDiagram_gt_10 {z : ℕ} (hz : 10 < z) :
    0 < critGammaX z ∧ critGammaX z < 1 / 2 ∧ 1 / 2 < critGammaZ z ∧ critGammaZ z < 1 := by
  have hz_ge11 : (11 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 11 ≤ z by omega)
  unfold critGammaX critGammaZ
  rw [critGamma_def]
  refine ⟨div_pos (by norm_num) (by linarith), ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [div_lt_one (by linarith)]
    linarith

/-- Dynamical stability characterization for `z = 3`: both symmetry-axis and basal-plane
disordered fixed points are linearly stable (`|f'_{γ,3}(1)| < 1` and `g'_{γ,3}(0) < 1`) for all
`γ ≥ 0` (Section 5.1, item 1). -/
theorem phaseDiagram_z3_disordered {γ : ℝ} (hγ : 0 ≤ γ) :
    |deriv (contRecurMap γ 3) 1| < 1 ∧ basalSlope γ 3 < 1 := by
  rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega),
    basalSlope_lt_one_iff (by linarith) (by omega)]
  norm_num
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Dynamical stability characterization for `z = 4`: marginal symmetry-axis slope
`f'_{0,4}(1) = 1` at `γ = 0`, and strict linear stability in both symmetry-axis and basal-plane
channels for all `γ > 0` (Section 5.1, item 2). -/
theorem phaseDiagram_z4_disordered {γ : ℝ} (hγ : 0 < γ) :
    deriv (contRecurMap 0 4) 1 = 1 ∧ |deriv (contRecurMap γ 4) 1| < 1 ∧ basalSlope γ 4 < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_contRecurMap_one (by norm_num) (by omega)]
    norm_num
  · rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
    norm_num
    linarith
  · rw [basalSlope_lt_one_iff (by linarith) (by omega)]
    norm_num

/-- Dynamical 4-regime phase diagram for `4 < z < 7`: basal stability on `[0, 1)`, full linear
stability on `(1, γ_x)`, `z`-disordered/`xy`-ordered regime on `(γ_x, γ_{Az})`, and coexisting
`z`-antiferromagnetic 2-cycle and `xy`-ordered fixed point on `(γ_{Az}, ∞)` (Section 5.1,
item 3). -/
theorem phaseDiagram_4_to_7_regimes {z : ℕ} (hz1 : 4 < z) (hz2 : z < 7) :
    (∀ γ, 0 ≤ γ → γ < 1 → basalSlope γ z < 1) ∧
    (∀ γ, 1 < γ → γ < critGammaX z → |deriv (contRecurMap γ z) 1| < 1 ∧ basalSlope γ z < 1) ∧
    (∀ γ, critGammaX z < γ → γ < dualCritGammaZ z →
      |deriv (contRecurMap γ z) 1| < 1 ∧ ∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ z V₀ = V₀) ∧
    (∀ γ, dualCritGammaZ z < γ →
      (∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, contRecurMap γ z W₀ = W₀⁻¹) ∧
      (∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ z V₀ = V₀)) := by
  have hz_ge5 : (5 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 5 ≤ z by omega)
  have hz_le6 : (z : ℝ) ≤ 6 := by exact_mod_cast (show z ≤ 6 by omega)
  obtain ⟨h1_lt_gx, hgx_lt_dg⟩ := phaseDiagram_4_to_7 hz1 hz2
  have hgz_lt1 : critGammaZ z < 1 := by
    unfold critGammaZ
    rw [critGamma_def, div_lt_one (by linarith)]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ hγ0 hγ1
    rw [basalSlope_lt_one_iff (by linarith) (by omega)]
    nlinarith
  · intro γ hγ_gt1 hγ_lt_gx
    have hγx_def : critGammaX z = 3 / ((z : ℝ) - 4) := rfl
    have hdg_def : dualCritGammaZ z = ((z : ℝ) + 2) / ((z : ℝ) - 4) := by
      unfold dualCritGammaZ critGammaZ
      rw [critGamma_def, inv_div]
    have hlt_dg : γ < ((z : ℝ) + 2) / ((z : ℝ) - 4) := hdg_def ▸ lt_trans hγ_lt_gx hgx_lt_dg
    have hgt_gz : ((z : ℝ) - 4) / ((z : ℝ) + 2) < γ := lt_trans hgz_lt1 hγ_gt1
    refine ⟨?_, ?_⟩
    · rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
      have hmul_dg : γ * ((z : ℝ) - 4) < (z : ℝ) + 2 := (lt_div_iff₀ (by linarith)).mp hlt_dg
      exact ⟨(div_lt_iff₀ (by linarith)).mp hgt_gz, by linarith⟩
    · rw [basalSlope_lt_one_iff (by linarith) (by omega)]
      rw [hγx_def, lt_div_iff₀ (by linarith)] at hγ_lt_gx
      linarith
  · intro γ hγ_gt_gx hγ_lt_dg
    have hdg_def : dualCritGammaZ z = ((z : ℝ) + 2) / ((z : ℝ) - 4) := by
      unfold dualCritGammaZ critGammaZ
      rw [critGamma_def, inv_div]
    have hlt_dg : γ < ((z : ℝ) + 2) / ((z : ℝ) - 4) := hdg_def ▸ hγ_lt_dg
    have hgt_gz : ((z : ℝ) - 4) / ((z : ℝ) + 2) < γ :=
      lt_trans hgz_lt1 (lt_trans h1_lt_gx hγ_gt_gx)
    refine ⟨?_, exists_basal_ordered_fixedPoint (by omega) hγ_gt_gx⟩
    rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
    have hmul_dg : γ * ((z : ℝ) - 4) < (z : ℝ) + 2 := (lt_div_iff₀ (by linarith)).mp hlt_dg
    exact ⟨(div_lt_iff₀ (by linarith)).mp hgt_gz, by linarith⟩
  · intro γ hγ_gt_dg
    have hinv_lt : (critGamma z)⁻¹ < γ := hγ_gt_dg
    exact ⟨⟨(exists_cont_ferro_twoCycle (by omega) hinv_lt).choose,
      (exists_cont_ferro_twoCycle (by omega) hinv_lt).choose_spec.1,
      (exists_cont_ferro_twoCycle (by omega) hinv_lt).choose_spec.2.1⟩,
      exists_basal_ordered_fixedPoint (by omega) (lt_trans hgx_lt_dg hγ_gt_dg)⟩

/-- Dynamical phase diagram for `z = 7`: basal stability on `[0, 1)`, marginal basal slope
`g'_{1,7}(0) = 1` at the self-dual decoupling point `γ = 1`, and basal ordered fixed points
throughout `(1, ∞)` (Section 5.1, item 4). -/
theorem phaseDiagram_z7_regimes :
    (∀ γ, 0 ≤ γ → γ < 1 → basalSlope γ 7 < 1) ∧
    basalSlope 1 7 = 1 ∧
    (∀ γ, 1 < γ → ∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ 7 V₀ = V₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ0 hγ1
    rw [basalSlope_lt_one_iff (by linarith) (by omega)]
    norm_num
    linarith
  · unfold basalSlope
    norm_num
  · intro γ hγ1
    exact exists_basal_ordered_fixedPoint (by omega) (by rwa [phaseDiagram_z7])

/-- Dynamical 3-regime phase diagram for `7 < z < 10`: easy-axis regime `[0, γ_z)`, fully
disordered regime `(γ_z, γ_x)`, and easy-plane regime `(γ_x, 1)` (Section 5.1, item 5). -/
theorem phaseDiagram_7_to_10_regimes {z : ℕ} (hz1 : 7 < z) (hz2 : z < 10) :
    (∀ γ, 0 ≤ γ → γ < critGammaZ z →
      (∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, contRecurMap γ z W₀ = W₀ ∧ 0 < magnetization z W₀) ∧
      basalSlope γ z < 1) ∧
    (∀ γ, critGammaZ z < γ → γ < critGammaX z →
      |deriv (contRecurMap γ z) 1| < 1 ∧ basalSlope γ z < 1) ∧
    (∀ γ, critGammaX z < γ → γ < 1 →
      |deriv (contRecurMap γ z) 1| < 1 ∧ ∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ z V₀ = V₀) := by
  have hz_ge8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 8 ≤ z by omega)
  obtain ⟨hgz_pos, hgz_lt_gx, hgx_lt1⟩ := phaseDiagram_7_to_10 hz1 hz2
  have hγx_def : critGammaX z = 3 / ((z : ℝ) - 4) := rfl
  have hγz_def : critGammaZ z = ((z : ℝ) - 4) / ((z : ℝ) + 2) := critGamma_def z
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ0 hγ_lt_gz
    refine ⟨exists_cont_ordered_fixedPoint (by omega) hγ0 hγ_lt_gz, ?_⟩
    have hlt_gx : γ < 3 / ((z : ℝ) - 4) := hγx_def ▸ lt_trans hγ_lt_gz hgz_lt_gx
    rw [basalSlope_lt_one_iff (by linarith) (by omega), lt_div_iff₀ (by linarith)] at *
    linarith
  · intro γ hγ_gt_gz hγ_lt_gx
    have hgt_gz : ((z : ℝ) - 4) / ((z : ℝ) + 2) < γ := hγz_def ▸ hγ_gt_gz
    have hlt_gx : γ < 3 / ((z : ℝ) - 4) := hγx_def ▸ hγ_lt_gx
    have hlt_1 : γ < 1 := lt_trans hγ_lt_gx hgx_lt1
    refine ⟨?_, ?_⟩
    · rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
      exact ⟨(div_lt_iff₀ (by linarith)).mp hgt_gz, by nlinarith⟩
    · rw [basalSlope_lt_one_iff (by linarith) (by omega)]
      rw [lt_div_iff₀ (by linarith)] at hlt_gx
      linarith
  · intro γ hγ_gt_gx hγ_lt1
    have hgt_gz : ((z : ℝ) - 4) / ((z : ℝ) + 2) < γ :=
      hγz_def ▸ lt_trans hgz_lt_gx hγ_gt_gx
    refine ⟨?_, exists_basal_ordered_fixedPoint (by omega) hγ_gt_gx⟩
    rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
    exact ⟨(div_lt_iff₀ (by linarith)).mp hgt_gz, by nlinarith⟩

/-- Dynamical phase diagram for `z = 10`: symmetry-axis order and basal stability on `[0, 1/2)`,
and basal-plane order and symmetry-axis stability on `(1/2, 1)` (Section 5.1, item 6). -/
theorem phaseDiagram_z10_regimes :
    (∀ γ, 0 ≤ γ → γ < 1 / 2 →
      (∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, contRecurMap γ 10 W₀ = W₀ ∧ 0 < magnetization 10 W₀) ∧
      basalSlope γ 10 < 1) ∧
    (∀ γ, 1 / 2 < γ → γ < 1 →
      |deriv (contRecurMap γ 10) 1| < 1 ∧
        ∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ 10 V₀ = V₀) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ0 hγ_lt
    have hγc : γ < critGamma 10 := by
      change γ < critGammaZ 10
      rwa [phaseDiagram_z10.2]
    refine ⟨exists_cont_ordered_fixedPoint (by omega) hγ0 hγc, ?_⟩
    rw [basalSlope_lt_one_iff (by linarith) (by omega)]
    norm_num
    linarith
  · intro γ hγ_gt hγ_lt1
    refine ⟨?_, exists_basal_ordered_fixedPoint (by omega) (by rwa [phaseDiagram_z10.1])⟩
    rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
    norm_num
    exact ⟨by linarith, by linarith⟩

/-- Dynamical 3-regime phase diagram for `z > 10`: pure symmetry-axis order on `[0, γ_x)`,
coexisting symmetry-axis and basal-plane ordered fixed points on `(γ_x, γ_z)`, and pure
basal-plane order on `(γ_z, 1)` (Section 5.1, item 7). -/
theorem phaseDiagram_gt_10_regimes {z : ℕ} (hz : 10 < z) :
    (∀ γ, 0 ≤ γ → γ < critGammaX z →
      (∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, contRecurMap γ z W₀ = W₀ ∧ 0 < magnetization z W₀) ∧
      basalSlope γ z < 1) ∧
    (∀ γ, critGammaX z < γ → γ < critGammaZ z →
      (∃ W₀ ∈ Set.Ioo (0 : ℝ) 1, contRecurMap γ z W₀ = W₀ ∧ 0 < magnetization z W₀) ∧
      (∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ z V₀ = V₀)) ∧
    (∀ γ, critGammaZ z < γ → γ < 1 →
      |deriv (contRecurMap γ z) 1| < 1 ∧ ∃ V₀ ∈ Set.Ioo (0 : ℝ) 1, basalRecurMap γ z V₀ = V₀) := by
  have hz_ge11 : (11 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 11 ≤ z by omega)
  obtain ⟨hgx_pos, hgx_lt_half, hhalf_lt_gz, hgz_lt1⟩ := phaseDiagram_gt_10 hz
  have hγx_def : critGammaX z = 3 / ((z : ℝ) - 4) := rfl
  have hγz_def : critGammaZ z = ((z : ℝ) - 4) / ((z : ℝ) + 2) := critGamma_def z
  have hgx_lt_gz : critGammaX z < critGammaZ z := lt_trans hgx_lt_half hhalf_lt_gz
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ0 hγ_lt_gx
    refine ⟨exists_cont_ordered_fixedPoint (by omega) hγ0 (lt_trans hγ_lt_gx hgx_lt_gz), ?_⟩
    rw [basalSlope_lt_one_iff (by linarith) (by omega)]
    rw [hγx_def, lt_div_iff₀ (by linarith)] at hγ_lt_gx
    linarith
  · intro γ hγ_gt_gx hγ_lt_gz
    have hγ0 : 0 ≤ γ := le_of_lt (lt_trans hgx_pos hγ_gt_gx)
    exact ⟨exists_cont_ordered_fixedPoint (by omega) hγ0 hγ_lt_gz,
      exists_basal_ordered_fixedPoint (by omega) hγ_gt_gx⟩
  · intro γ hγ_gt_gz hγ_lt1
    have hgt_gz : ((z : ℝ) - 4) / ((z : ℝ) + 2) < γ := hγz_def ▸ hγ_gt_gz
    refine ⟨?_, exists_basal_ordered_fixedPoint (by omega) (lt_trans hgx_lt_gz hγ_gt_gz)⟩
    rw [abs_deriv_contRecurMap_one_lt_one_iff (by linarith) (by omega)]
    exact ⟨(div_lt_iff₀ (by linarith)).mp hgt_gz, by nlinarith⟩

end Papers.arxiv_2103_11819
