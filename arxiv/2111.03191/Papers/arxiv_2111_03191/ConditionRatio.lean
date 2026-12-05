module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A note on using the
   mass matrix as a preconditioner for the Poisson equation", arXiv:2111.03191 (v1),
   https://arxiv.org/abs/2111.03191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03191.ConditionNumber

/-!
# Condition Number Ratios and Asymptotic Speedup Limits

Formalization of Theorem 2.2 (`\label{thm:ratio-results}`, `mass_CG.tex:258-286`) of Greif and He
(`arXiv:2111.03191v1`): the floor-indexed condition-number ratios `r₁, r₂, r₃`, the true
spectral condition-number ratios `κ₂(A_d) / κ₂(T_d)`, non-asymptotic bounds and grid-alignment
identities, and the exact mesh-refinement limits `lim_{h → 0} r₁ = 8/3`, `lim_{h → 0} r₂ = 9/2`,
and `lim_{h → 0} r₃ = 2⁹ / 3⁴`.

## Main declarations

* `Papers.arxiv_2111_03191.precondLaplacian3DEig_two_last_lt_first`: coarse-mesh 3D witness
  (`n = 2`) where mode `(2, 2, 2)` has strictly smaller eigenvalue than `(1, 1, 1)`
  (`README.md#formalization-notes`).
* `Papers.arxiv_2111_03191.paperRatio1`, `Papers.arxiv_2111_03191.paperRatio2`,
  `Papers.arxiv_2111_03191.paperRatio3`: closed-form floor-indexed condition-number ratios
  `r_d = κ(A_d) / κ_{p,d}` (`\label{thm:ratio-results}`, `mass_CG.tex:262, 271, 280`).
* `Papers.arxiv_2111_03191.trueRatio1`, `Papers.arxiv_2111_03191.trueRatio2`,
  `Papers.arxiv_2111_03191.trueRatio3`: true spectral condition-number ratios
  `κ₂(A_d) / κ₂(T_d)` together with non-asymptotic lower and upper bounds.
* `Papers.arxiv_2111_03191.tendsto_paperRatio1`,
  `Papers.arxiv_2111_03191.tendsto_paperRatio2`,
  `Papers.arxiv_2111_03191.tendsto_paperRatio3`,
  `Papers.arxiv_2111_03191.tendsto_trueRatio1`,
  `Papers.arxiv_2111_03191.tendsto_trueRatio2`,
  `Papers.arxiv_2111_03191.tendsto_trueRatio3`:
  exact asymptotic limits `8/3`, `9/2`, and `2⁹ / 3⁴` (`mass_CG.tex:266, 275, 284`).

## Source correspondence

* `mass_CG.tex`, `\label{sec:convergence}`:
  * Theorem 2.2 (`\label{thm:ratio-results}`, `mass_CG.tex:258-286`):
    * 1D ratio `r₁` (`mass_CG.tex:262`) and limit `8/3` (`mass_CG.tex:266`):
      `paperRatio1`, `paperRatio1_eq_div`, `tendsto_paperRatio1`, `tendsto_trueRatio1`.
    * 2D ratio `r₂` (`mass_CG.tex:271`) and limit `9/2` (`mass_CG.tex:275`):
      `paperRatio2`, `paperRatio2_eq_div`, `tendsto_paperRatio2`, `tendsto_trueRatio2`.
    * 3D ratio `r₃` (`mass_CG.tex:280`) and limit `2⁹ / 3⁴` (`mass_CG.tex:284`):
      `paperRatio3`, `paperRatio3_eq_div`, `tendsto_paperRatio3`, `tendsto_trueRatio3`.

## Formalization Notes

* `\label{thm:ratio-results}` (`mass_CG.tex:262, 271, 280`): the closed-form expressions for
  `r₁, r₂, r₃` equal `κ(A_d) / κ_{p,d}` (for `1 ≤ n` in 1D/2D and `2 ≤ n` in 3D), inheriting the
  coarse-grid floor-rounding discrepancy of `\label{eq:kap-1d,eq:kap-2d,eq:kap-3d}`
  (`README.md#formalization-notes`),
  while agreeing identically with `κ₂(A_d) / κ₂(T_d)` on aligned grids (`n % 3 = 2` in 1D, `Odd n`
  in 2D) and sharing the exact limits `8/3`, `9/2`, and `2⁹ / 3⁴` as `n → ∞` (`h → 0`).
-/

public section

open scoped Topology
open Filter

namespace Papers.arxiv_2111_03191

/-! ### Coarse-Mesh 3D Minimum-Eigenvalue Witness (`README.md#formalization-notes`) -/

section Coarse3DWitness

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have hang : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [hang, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Coarse-mesh 3D minimum-eigenvalue witness (`README.md#formalization-notes`, `mass_CG.tex:251`):
at `n = 2`
(`h = 1/3`), mode `(2, 2, 2)` (`cos(2π/3) = -1/2`) has eigenvalue `9/8`, strictly smaller than
mode `(1, 1, 1)` (`cos(π/3) = 1/2`, eigenvalue `125/72`). -/
theorem precondLaplacian3DEig_two_last_lt_first :
    precondLaplacian3DEig 2 ((⟨1, by omega⟩, ⟨1, by omega⟩), ⟨1, by omega⟩) <
      precondLaplacian3DEig 2 ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩) := by
  have hcos1 : modeCos 2 ⟨1, by omega⟩ = -(1 / 2) := by
    rw [modeCos_def]
    have hang : Real.pi * meshStep 2 * (((1 : ℕ) : ℝ) + 1) = 2 * Real.pi / 3 := by
      rw [meshStep_def]; push_cast; ring
    rw [hang, cos_two_pi_div_three]
  have hcos0 : modeCos 2 ⟨0, by omega⟩ = 1 / 2 := by
    rw [modeCos_def]
    have hang : Real.pi * meshStep 2 * (((0 : ℕ) : ℝ) + 1) = Real.pi / 3 := by
      rw [meshStep_def]; push_cast; ring
    rw [hang, Real.cos_pi_div_three]
  rw [precondLaplacian3DEig_apply, precondLaplacian3DEig_apply, hcos1, hcos0]
  norm_num

end Coarse3DWitness

/-! ### Floor-Indexed Condition-Number Ratios `r₁, r₂, r₃` -/

section PaperRatios

/-- Paper's 1D condition-number ratio `r₁` (`\label{thm:ratio-results}`, `mass_CG.tex:262`). -/
noncomputable def paperRatio1 (n : ℕ) : ℝ :=
  ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) * (2 + Real.cos (Real.pi * meshStep n))) /
  ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
   (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))))

/-- Definitional unfolding of `paperRatio1`. -/
theorem paperRatio1_def (n : ℕ) :
    paperRatio1 n =
      ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) * (2 + Real.cos (Real.pi * meshStep n))) /
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) := by
  unfold paperRatio1; rfl

/-- Evaluation lemma for `paperRatio1`. -/
@[simp, grind =]
theorem paperRatio1_apply (n : ℕ) :
    paperRatio1 n =
      ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) * (2 + Real.cos (Real.pi * meshStep n))) /
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) := by
  unfold paperRatio1; rfl

/-- Paper's 2D condition-number ratio `r₂` (`\label{thm:ratio-results}`, `mass_CG.tex:271`). -/
noncomputable def paperRatio2 (n : ℕ) : ℝ :=
  ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) * (2 + Real.cos (Real.pi * meshStep n)) ^ 2) /
  ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
   (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))))

/-- Definitional unfolding of `paperRatio2`. -/
theorem paperRatio2_def (n : ℕ) :
    paperRatio2 n =
      ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
        (2 + Real.cos (Real.pi * meshStep n)) ^ 2) /
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) := by
  unfold paperRatio2; rfl

/-- Evaluation lemma for `paperRatio2`. -/
@[simp, grind =]
theorem paperRatio2_apply (n : ℕ) :
    paperRatio2 n =
      ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
        (2 + Real.cos (Real.pi * meshStep n)) ^ 2) /
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) := by
  unfold paperRatio2; rfl

/-- Paper's 3D condition-number ratio `r₃` (`\label{thm:ratio-results}`, `mass_CG.tex:280`). -/
noncomputable def paperRatio3 (n : ℕ) : ℝ :=
  ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) * (2 + Real.cos (Real.pi * meshStep n)) ^ 3) /
  ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
   (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))))

/-- Definitional unfolding of `paperRatio3`. -/
theorem paperRatio3_def (n : ℕ) :
    paperRatio3 n =
      ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
        (2 + Real.cos (Real.pi * meshStep n)) ^ 3) /
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) := by
  unfold paperRatio3; rfl

/-- Evaluation lemma for `paperRatio3`. -/
@[simp, grind =]
theorem paperRatio3_apply (n : ℕ) :
    paperRatio3 n =
      ((1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
        (2 + Real.cos (Real.pi * meshStep n)) ^ 3) /
      ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
       (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) := by
  unfold paperRatio3; rfl

private lemma floor_div_meshStep_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ}
    (hlow : 1 ≤ c / meshStep n) :
    1 ≤ ⌊c / meshStep n⌋₊ ∧ ⌊c / meshStep n⌋₊ ≤ n := by
  have hh_pos : 0 < meshStep n := meshStep_pos n
  have hfl_ge : 1 ≤ ⌊c / meshStep n⌋₊ := Nat.le_floor (by exact_mod_cast hlow)
  have hfl_le : (⌊c / meshStep n⌋₊ : ℝ) ≤ c / meshStep n := Nat.floor_le (by positivity)
  have hlt_succ : (⌊c / meshStep n⌋₊ : ℝ) < (n : ℝ) + 1 := by
    calc (⌊c / meshStep n⌋₊ : ℝ) ≤ c / meshStep n := hfl_le
      _ = c * ((n : ℝ) + 1) := by rw [meshStep_def, one_div, div_inv_eq_mul]
      _ < 1 * ((n : ℝ) + 1) := mul_lt_mul_of_pos_right hc1 (by positivity)
      _ = (n : ℝ) + 1 := one_mul _
  have hlt_nat : ⌊c / meshStep n⌋₊ < n + 1 := by exact_mod_cast hlt_succ
  exact ⟨hfl_ge, by omega⟩

private lemma one_sub_cos_mul_floor_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ}
    (hlow : 1 ≤ c / meshStep n) :
    0 < 1 - Real.cos (Real.pi * meshStep n * (⌊c / meshStep n⌋₊ : ℝ)) := by
  have hh_pos : 0 < meshStep n := meshStep_pos n
  obtain ⟨hfl_ge, _⟩ := floor_div_meshStep_bounds hc0 hc1 hlow
  have hfl_pos : (0 : ℝ) < (⌊c / meshStep n⌋₊ : ℝ) := by
    exact_mod_cast (by omega : 0 < ⌊c / meshStep n⌋₊)
  have hfl_le : (⌊c / meshStep n⌋₊ : ℝ) ≤ c / meshStep n := Nat.floor_le (by positivity)
  have hang_pos : 0 < Real.pi * meshStep n * (⌊c / meshStep n⌋₊ : ℝ) := by
    have := Real.pi_pos; positivity
  have hang_lt : Real.pi * meshStep n * (⌊c / meshStep n⌋₊ : ℝ) < Real.pi := by
    calc Real.pi * meshStep n * (⌊c / meshStep n⌋₊ : ℝ)
        ≤ Real.pi * meshStep n * (c / meshStep n) :=
          mul_le_mul_of_nonneg_left hfl_le (by have := Real.pi_pos; positivity)
      _ = Real.pi * c := by field_simp [hh_pos.ne']
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hc1 Real.pi_pos
      _ = Real.pi := mul_one _
  have hcos_lt : Real.cos (Real.pi * meshStep n * (⌊c / meshStep n⌋₊ : ℝ)) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hang_pos.le, hang_lt.le⟩ hang_pos
    simpa using h
  linarith

private lemma two_add_cos_pos (θ : ℝ) : 0 < 2 + Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

private lemma one_le_two_thirds_div_meshStep {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (2 / 3 : ℝ) / meshStep n := by
  rw [meshStep_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  calc (1 : ℝ) ≤ 4 / 3 := by norm_num
    _ ≤ (2 / 3) * ((n : ℝ) + 1) := by linarith
    _ = (2 / 3) / (1 / ((n : ℝ) + 1)) := by rw [one_div, div_inv_eq_mul]

private lemma one_le_half_div_meshStep {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (1 / 2 : ℝ) / meshStep n := by
  rw [meshStep_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  calc (1 : ℝ) = (1 / 2) * 2 := by norm_num
    _ ≤ (1 / 2) * ((n : ℝ) + 1) := by linarith
    _ = (1 / 2) / (1 / ((n : ℝ) + 1)) := by
      rw [one_div ((n : ℝ) + 1), div_inv_eq_mul]

private lemma arccos_quarter_div_pi_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.arccos (1 / 4) / Real.pi ∧
      Real.arccos (1 / 4) / Real.pi < 1 ∧
      1 ≤ (Real.arccos (1 / 4) / Real.pi) / meshStep n := by
  have ha_pos : 0 < Real.arccos (1 / 4) := Real.arccos_pos.mpr (by norm_num)
  have ha_lt_pi : Real.arccos (1 / 4) < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hc0 : 0 < Real.arccos (1 / 4) / Real.pi := div_pos ha_pos Real.pi_pos
  have hc1 : Real.arccos (1 / 4) / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr ha_lt_pi
  have hpi3_lt : Real.pi / 3 < Real.arccos (1 / 4) := by
    rw [← Real.arccos_cos (x := Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hlow : 1 ≤ (Real.arccos (1 / 4) / Real.pi) / meshStep n := by
    rw [meshStep_def]
    have hn' : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    have h1 : Real.pi ≤ Real.arccos (1 / 4) * ((n : ℝ) + 1) := by nlinarith
    have h2 : 1 ≤ Real.arccos (1 / 4) * ((n : ℝ) + 1) / Real.pi :=
      (one_le_div Real.pi_pos).mpr h1
    calc (1 : ℝ) ≤ Real.arccos (1 / 4) * ((n : ℝ) + 1) / Real.pi := h2
      _ = (Real.arccos (1 / 4) / Real.pi) / (1 / ((n : ℝ) + 1)) := by
        rw [one_div ((n : ℝ) + 1), div_inv_eq_mul]; ring
  exact ⟨hc0, hc1, hlow⟩

private lemma paperIndex1D_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ paperIndex1D n ∧ paperIndex1D n ≤ n := by
  have hrew : 2 / (3 * meshStep n) = (2 / 3 : ℝ) / meshStep n := by ring
  rw [paperIndex1D_def, hrew]
  exact floor_div_meshStep_bounds (by norm_num) (by norm_num) (one_le_two_thirds_div_meshStep hn)

private lemma paperIndex2D_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ paperIndex2D n ∧ paperIndex2D n ≤ n := by
  have hrew : 1 / (2 * meshStep n) = (1 / 2 : ℝ) / meshStep n := by ring
  rw [paperIndex2D_def, hrew]
  exact floor_div_meshStep_bounds (by norm_num) (by norm_num) (one_le_half_div_meshStep hn)

private lemma paperIndex3D_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ paperIndex3D n ∧ paperIndex3D n ≤ n := by
  obtain ⟨hc0, hc1, hlow⟩ := arccos_quarter_div_pi_bounds hn
  have hrew : Real.arccos (1 / 4) / (Real.pi * meshStep n) =
      (Real.arccos (1 / 4) / Real.pi) / meshStep n := by ring
  rw [paperIndex3D_def, hrew]
  exact floor_div_meshStep_bounds hc0 hc1 hlow

private lemma paperIndex1D_denom_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
      (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) := by
  have hrew : 2 / (3 * meshStep n) = (2 / 3 : ℝ) / meshStep n := by ring
  rw [paperIndex1D_def, hrew]
  exact mul_pos (two_add_cos_pos _)
    (one_sub_cos_mul_floor_pos (by norm_num) (by norm_num) (one_le_two_thirds_div_meshStep hn))

private lemma paperIndex2D_denom_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
      (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) := by
  have hrew : 1 / (2 * meshStep n) = (1 / 2 : ℝ) / meshStep n := by ring
  rw [paperIndex2D_def, hrew]
  exact mul_pos (sq_pos_of_pos (two_add_cos_pos _))
    (one_sub_cos_mul_floor_pos (by norm_num) (by norm_num) (one_le_half_div_meshStep hn))

private lemma paperIndex3D_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
      (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) := by
  obtain ⟨hc0, hc1, hlow⟩ := arccos_quarter_div_pi_bounds hn
  have hrew : Real.arccos (1 / 4) / (Real.pi * meshStep n) =
      (Real.arccos (1 / 4) / Real.pi) / meshStep n := by ring
  rw [paperIndex3D_def, hrew]
  exact mul_pos (pow_pos (two_add_cos_pos _) 3) (one_sub_cos_mul_floor_pos hc0 hc1 hlow)

/-- **Theorem 2.2 (`d = 1`, `mass_CG.tex:259-262`)**:
for every `1 ≤ n`, `r₁ = κ₂(A₁) / κ_{p,1}`. -/
theorem paperRatio1_eq_div {n : ℕ} (hn : 1 ≤ n) :
    paperRatio1 n = (laplacian1D n).l2CondNumber / paperKappaP1 n := by
  rw [(l2CondNumber_laplacian1D hn).2, paperKappaP1_def, paperRatio1_apply]
  have h1 : 0 < 1 - Real.cos (Real.pi * meshStep n) := one_sub_cos_pi_mul_meshStep_pos n
  have h2 : 0 < 2 + Real.cos (Real.pi * meshStep n) := two_add_cos_pos _
  have h3 := paperIndex1D_denom_pos hn
  field_simp [h1.ne', h2.ne', h3.ne']

/-- **Theorem 2.2 (`d = 2`, `mass_CG.tex:259-271`)**:
for every `1 ≤ n`, `r₂ = κ₂(A₂) / κ_{p,2}`. -/
theorem paperRatio2_eq_div {n : ℕ} (hn : 1 ≤ n) :
    paperRatio2 n = (laplacian2D n).l2CondNumber / paperKappaP2 n := by
  rw [(l2CondNumber_laplacian2D hn).2, paperKappaP2_def, paperRatio2_apply]
  have h1 : 0 < 1 - Real.cos (Real.pi * meshStep n) := one_sub_cos_pi_mul_meshStep_pos n
  have h2 : 0 < 2 + Real.cos (Real.pi * meshStep n) := two_add_cos_pos _
  have h3 := paperIndex2D_denom_pos hn
  field_simp [h1.ne', h2.ne', h3.ne']

/-- **Theorem 2.2 (`d = 3`, `mass_CG.tex:259-280`)**:
for every `2 ≤ n`, `r₃ = κ₂(A₃) / κ_{p,3}`. -/
theorem paperRatio3_eq_div {n : ℕ} (hn : 2 ≤ n) :
    paperRatio3 n = (laplacian3D n).l2CondNumber / paperKappaP3 n := by
  rw [(l2CondNumber_laplacian3D (by omega : 1 ≤ n)).2, paperKappaP3_def, paperRatio3_apply]
  have h1 : 0 < 1 - Real.cos (Real.pi * meshStep n) := one_sub_cos_pi_mul_meshStep_pos n
  have h2 : 0 < 2 + Real.cos (Real.pi * meshStep n) := two_add_cos_pos _
  have h3 := paperIndex3D_denom_pos hn
  field_simp [h1.ne', h2.ne', h3.ne']

private lemma tendsto_meshStep_mul_floor {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n ↦ meshStep n * (⌊c / meshStep n⌋₊ : ℝ)) atTop (nhds c) := by
  have hlo : ∀ n : ℕ, c - meshStep n ≤ meshStep n * (⌊c / meshStep n⌋₊ : ℝ) := by
    intro n
    have hh := meshStep_pos n
    have hfl : c / meshStep n - 1 ≤ (⌊c / meshStep n⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    calc c - meshStep n = meshStep n * (c / meshStep n - 1) := by field_simp [hh.ne']
      _ ≤ meshStep n * (⌊c / meshStep n⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hfl hh.le
  have hhi : ∀ n : ℕ, meshStep n * (⌊c / meshStep n⌋₊ : ℝ) ≤ c := by
    intro n
    have hh := meshStep_pos n
    have hfl : (⌊c / meshStep n⌋₊ : ℝ) ≤ c / meshStep n := Nat.floor_le (by positivity)
    calc meshStep n * (⌊c / meshStep n⌋₊ : ℝ)
        ≤ meshStep n * (c / meshStep n) := mul_le_mul_of_nonneg_left hfl hh.le
      _ = c := by field_simp [hh.ne']
  have hlim_lo : Tendsto (fun n ↦ c - meshStep n) atTop (nhds c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub tendsto_meshStep
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
    (Eventually.of_forall hlo) (Eventually.of_forall hhi)

private lemma tendsto_cos_pi_mul_meshStep :
    Tendsto (fun n ↦ Real.cos (Real.pi * meshStep n)) atTop (nhds 1) := by
  have htheta : Tendsto (fun n ↦ Real.pi * meshStep n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.pi)).mul tendsto_meshStep
  simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp htheta

private lemma tendsto_one_sub_cos_pi_mul_meshStep_mul_nat :
    Tendsto (fun n ↦ 1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) atTop (nhds 2) := by
  have hrew : (fun n ↦ 1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) =
      (fun n ↦ 1 + Real.cos (Real.pi * meshStep n)) := by
    ext n; rw [cos_pi_mul_meshStep_mul_nat]; ring
  rw [hrew]
  simpa only [one_add_one_eq_two] using
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_cos_pi_mul_meshStep

/-- **Theorem 2.2 (`d = 1`, `mass_CG.tex:266`)**:
`lim_{h → 0} r₁ = 8 / 3`. -/
theorem tendsto_paperRatio1 : Tendsto paperRatio1 atTop (nhds (8 / 3)) := by
  have hidx_lim : Tendsto (fun n ↦ meshStep n * (paperIndex1D n : ℝ)) atTop (nhds (2 / 3)) := by
    have hrew : (fun n ↦ meshStep n * (paperIndex1D n : ℝ)) =
        (fun n ↦ meshStep n * (⌊(2 / 3 : ℝ) / meshStep n⌋₊ : ℝ)) := by
      ext n; rw [paperIndex1D_def]; ring_nf
    rw [hrew]
    exact tendsto_meshStep_mul_floor (by norm_num)
  have hang : Tendsto (fun n ↦ Real.pi * meshStep n * (paperIndex1D n : ℝ)) atTop
      (nhds (2 * Real.pi / 3)) := by
    have h := (tendsto_const_nhds (x := Real.pi)).mul hidx_lim
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi * (2 / 3) by ring,
      show (fun n ↦ Real.pi * meshStep n * (paperIndex1D n : ℝ)) =
        (fun n ↦ Real.pi * (meshStep n * (paperIndex1D n : ℝ))) from funext fun n ↦ by ring]
    exact h
  have hcos : Tendsto (fun n ↦ Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) atTop
      (nhds (-(1 / 2))) := by
    have h := (Real.continuous_cos.tendsto (2 * Real.pi / 3)).comp hang
    rwa [cos_two_pi_div_three] at h
  have hnum : Tendsto (fun n ↦ (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
      (2 + Real.cos (Real.pi * meshStep n))) atTop (nhds 6) := by
    have h := tendsto_one_sub_cos_pi_mul_meshStep_mul_nat.mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_cos_pi_mul_meshStep)
    rwa [show (2 : ℝ) * (2 + 1) = 6 by norm_num] at h
  have hden : Tendsto (fun n ↦ (2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
      (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) atTop (nhds (9 / 4)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).add hcos).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos)
    rwa [show (2 + -(1 / 2 : ℝ)) * (1 - -(1 / 2)) = 9 / 4 by norm_num] at h
  have hdiv := hnum.div hden (by norm_num)
  rw [show paperRatio1 = _ from funext paperRatio1_apply,
    show (8 / 3 : ℝ) = 6 / (9 / 4) by norm_num]
  exact hdiv

/-- **Theorem 2.2 (`d = 2`, `mass_CG.tex:275`)**:
`lim_{h → 0} r₂ = 9 / 2`. -/
theorem tendsto_paperRatio2 : Tendsto paperRatio2 atTop (nhds (9 / 2)) := by
  have hidx_lim : Tendsto (fun n ↦ meshStep n * (paperIndex2D n : ℝ)) atTop (nhds (1 / 2)) := by
    have hrew : (fun n ↦ meshStep n * (paperIndex2D n : ℝ)) =
        (fun n ↦ meshStep n * (⌊(1 / 2 : ℝ) / meshStep n⌋₊ : ℝ)) := by
      ext n; rw [paperIndex2D_def]; ring_nf
    rw [hrew]
    exact tendsto_meshStep_mul_floor (by norm_num)
  have hang : Tendsto (fun n ↦ Real.pi * meshStep n * (paperIndex2D n : ℝ)) atTop
      (nhds (Real.pi / 2)) := by
    have h := (tendsto_const_nhds (x := Real.pi)).mul hidx_lim
    rw [show (Real.pi / 2 : ℝ) = Real.pi * (1 / 2) by ring,
      show (fun n ↦ Real.pi * meshStep n * (paperIndex2D n : ℝ)) =
        (fun n ↦ Real.pi * (meshStep n * (paperIndex2D n : ℝ))) from funext fun n ↦ by ring]
    exact h
  have hcos : Tendsto (fun n ↦ Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) atTop
      (nhds 0) := by
    have h := (Real.continuous_cos.tendsto (Real.pi / 2)).comp hang
    rwa [Real.cos_pi_div_two] at h
  have hnum : Tendsto (fun n ↦ (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 2) atTop (nhds 18) := by
    have h := tendsto_one_sub_cos_pi_mul_meshStep_mul_nat.mul
      (((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_cos_pi_mul_meshStep).pow 2)
    rwa [show (2 : ℝ) * (2 + 1) ^ 2 = 18 by norm_num] at h
  have hden : Tendsto (fun n ↦ (2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
      (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) atTop (nhds 4) := by
    have h := (((tendsto_const_nhds (x := (2 : ℝ))).add hcos).pow 2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos)
    rwa [show (2 + (0 : ℝ)) ^ 2 * (1 - 0) = 4 by norm_num] at h
  have hdiv := hnum.div hden (by norm_num)
  rw [show paperRatio2 = _ from funext paperRatio2_apply,
    show (9 / 2 : ℝ) = 18 / 4 by norm_num]
  exact hdiv

/-- **Theorem 2.2 (`d = 3`, `mass_CG.tex:284`)**:
`lim_{h → 0} r₃ = 2⁹ / 3⁴`. -/
theorem tendsto_paperRatio3 : Tendsto paperRatio3 atTop (nhds (2 ^ 9 / 3 ^ 4)) := by
  let c : ℝ := Real.arccos (1 / 4) / Real.pi
  have hc : 0 ≤ c := by
    have ha := Real.arccos_nonneg (1 / 4)
    have := Real.pi_pos; dsimp [c]; positivity
  have hidx_lim : Tendsto (fun n ↦ meshStep n * (paperIndex3D n : ℝ)) atTop (nhds c) := by
    have hrew : (fun n ↦ meshStep n * (paperIndex3D n : ℝ)) =
        (fun n ↦ meshStep n * (⌊c / meshStep n⌋₊ : ℝ)) := by
      ext n; rw [paperIndex3D_def]; dsimp [c]; ring_nf
    rw [hrew]
    exact tendsto_meshStep_mul_floor hc
  have hang : Tendsto (fun n ↦ Real.pi * meshStep n * (paperIndex3D n : ℝ)) atTop
      (nhds (Real.arccos (1 / 4))) := by
    have h := (tendsto_const_nhds (x := Real.pi)).mul hidx_lim
    have hlim : Real.pi * c = Real.arccos (1 / 4) := by
      dsimp [c]; field_simp [Real.pi_ne_zero]
    rw [hlim] at h
    rw [show (fun n ↦ Real.pi * meshStep n * (paperIndex3D n : ℝ)) =
      (fun n ↦ Real.pi * (meshStep n * (paperIndex3D n : ℝ))) from funext fun n ↦ by ring]
    exact h
  have hcos : Tendsto (fun n ↦ Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) atTop
      (nhds (1 / 4)) := by
    have h := (Real.continuous_cos.tendsto (Real.arccos (1 / 4))).comp hang
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at h
  have hnum : Tendsto (fun n ↦ (1 - Real.cos (Real.pi * meshStep n * (n : ℝ))) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 3) atTop (nhds 54) := by
    have h := tendsto_one_sub_cos_pi_mul_meshStep_mul_nat.mul
      (((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_cos_pi_mul_meshStep).pow 3)
    rwa [show (2 : ℝ) * (2 + 1) ^ 3 = 54 by norm_num] at h
  have hden : Tendsto (fun n ↦ (2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
      (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) atTop
      (nhds ((9 / 4 : ℝ) ^ 3 * (3 / 4))) := by
    have h := (((tendsto_const_nhds (x := (2 : ℝ))).add hcos).pow 3).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos)
    rwa [show (2 + (1 / 4 : ℝ)) ^ 3 * (1 - 1 / 4) = (9 / 4 : ℝ) ^ 3 * (3 / 4) by norm_num] at h
  have hdiv := hnum.div hden (by norm_num)
  rw [show paperRatio3 = _ from funext paperRatio3_apply,
    show (2 ^ 9 / 3 ^ 4 : ℝ) = 54 / ((9 / 4 : ℝ) ^ 3 * (3 / 4)) by norm_num]
  exact hdiv

end PaperRatios

/-! ### True Spectral Condition-Number Ratios `κ₂(A_d) / κ₂(T_d)` and Bounds -/

section TrueRatios

/-- True 1D spectral condition-number ratio `κ₂(A₁) / κ₂(T₁)`. -/
noncomputable def trueRatio1 (n : ℕ) : ℝ :=
  (laplacian1D n).l2CondNumber / (precondLaplacian1D n).l2CondNumber

/-- Definitional unfolding of `trueRatio1`. -/
theorem trueRatio1_def (n : ℕ) :
    trueRatio1 n = (laplacian1D n).l2CondNumber / (precondLaplacian1D n).l2CondNumber := by
  unfold trueRatio1; rfl

/-- True 2D spectral condition-number ratio `κ₂(A₂) / κ₂(T₂)`. -/
noncomputable def trueRatio2 (n : ℕ) : ℝ :=
  (laplacian2D n).l2CondNumber / (precondLaplacian2D n).l2CondNumber

/-- Definitional unfolding of `trueRatio2`. -/
theorem trueRatio2_def (n : ℕ) :
    trueRatio2 n = (laplacian2D n).l2CondNumber / (precondLaplacian2D n).l2CondNumber := by
  unfold trueRatio2; rfl

/-- True 3D spectral condition-number ratio `κ₂(A₃) / κ₂(T₃)`. -/
noncomputable def trueRatio3 (n : ℕ) : ℝ :=
  (laplacian3D n).l2CondNumber / (precondLaplacian3D n).l2CondNumber

/-- Definitional unfolding of `trueRatio3`. -/
theorem trueRatio3_def (n : ℕ) :
    trueRatio3 n = (laplacian3D n).l2CondNumber / (precondLaplacian3D n).l2CondNumber := by
  unfold trueRatio3; rfl

/-- Exactness `trueRatio1 n = paperRatio1 n` whenever `n % 3 = 2`. -/
theorem trueRatio1_eq_paperRatio1_of_mod_three {n : ℕ} (hmod : n % 3 = 2) :
    trueRatio1 n = paperRatio1 n := by
  rw [trueRatio1_def, paperRatio1_eq_div (by omega),
    l2CondNumber_precondLaplacian1D_eq_paperKappaP1_of_mod_three hmod]

/-- Exactness `trueRatio2 n = paperRatio2 n` whenever `Odd n`. -/
theorem trueRatio2_eq_paperRatio2_of_odd {n : ℕ} (hodd : Odd n) :
    trueRatio2 n = paperRatio2 n := by
  obtain ⟨m, hm⟩ := hodd
  rw [trueRatio2_def, paperRatio2_eq_div (by omega),
    l2CondNumber_precondLaplacian2D_eq_paperKappaP2_of_odd ⟨m, hm⟩]

private lemma l2CondNumber_precondLaplacian1D_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (precondLaplacian1D n).l2CondNumber := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [(l2CondNumber_precondLaplacian1D_eq_ratio hn).2, iInf_precondLaplacian1DEig hn]
  have hsup : 0 < ⨆ k, precondLaplacian1DEig n k :=
    lt_of_lt_of_le (precondLaplacian1DEig_pos n ⟨0, hn⟩)
      (le_ciSup ⟨(2 / 3) * (9 / 4), Set.forall_mem_range.mpr fun k : Fin n ↦ by
        rw [precondLaplacian1DEig_apply, ← poly1D_apply]
        exact mul_le_mul_of_nonneg_left (poly1D_le_nine_fourths _) (by norm_num)⟩ ⟨0, hn⟩)
  have hden : 0 < (2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
      (1 - Real.cos (Real.pi * meshStep n))) :=
    mul_pos (by norm_num) (mul_pos (two_add_cos_pos _) (one_sub_cos_pi_mul_meshStep_pos n))
  exact div_pos hsup hden

private lemma l2CondNumber_precondLaplacian2D_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (precondLaplacian2D n).l2CondNumber := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [(l2CondNumber_precondLaplacian2D_eq_ratio hn).2, iInf_precondLaplacian2DEig hn]
  have hsup : 0 < ⨆ k, precondLaplacian2DEig n k :=
    lt_of_lt_of_le (precondLaplacian2DEig_pos n (⟨0, hn⟩, ⟨0, hn⟩))
      (le_ciSup ⟨(2 / 9) * 8, Set.forall_mem_range.mpr fun k : Fin n × Fin n ↦ by
        rw [precondLaplacian2DEig_apply]
        have h2d := poly2D_le_eight (neg_one_lt_modeCos n k.1).le (modeCos_lt_one n k.1).le
          (neg_one_lt_modeCos n k.2).le (modeCos_lt_one n k.2).le
        rw [poly2D_apply] at h2d
        have hid : ((2 + modeCos n k.1) * (2 + modeCos n k.2)) *
            ((1 - modeCos n k.1) + (1 - modeCos n k.2)) =
            (2 + modeCos n k.1) * (2 + modeCos n k.2) *
              (2 - modeCos n k.1 - modeCos n k.2) := by ring
        rw [hid]; exact mul_le_mul_of_nonneg_left h2d (by norm_num)⟩ (⟨0, hn⟩, ⟨0, hn⟩))
  have hden : 0 < (4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
      (1 - Real.cos (Real.pi * meshStep n))) :=
    mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (two_add_cos_pos _))
      (one_sub_cos_pi_mul_meshStep_pos n))
  exact div_pos hsup hden

private lemma l2CondNumber_precondLaplacian3D_pos {n : ℕ} (hn : 6 ≤ n) :
    0 < (precondLaplacian3D n).l2CondNumber := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩)⟩
  rw [(l2CondNumber_precondLaplacian3D_eq_ratio hn1).2, iInf_precondLaplacian3DEig hn]
  have hsup : 0 < ⨆ k, precondLaplacian3DEig n k :=
    lt_of_lt_of_le (precondLaplacian3DEig_pos n ((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩))
      (le_ciSup ⟨(2 / 27) * (9 / 4 : ℝ) ^ 4,
        Set.forall_mem_range.mpr fun k : (Fin n × Fin n) × Fin n ↦ by
        rw [precondLaplacian3DEig_apply]
        have h3d := poly3D_le_max (neg_one_lt_modeCos n k.1.1).le (modeCos_lt_one n k.1.1).le
          (neg_one_lt_modeCos n k.1.2).le (modeCos_lt_one n k.1.2).le
          (neg_one_lt_modeCos n k.2).le (modeCos_lt_one n k.2).le
        rw [poly3D_apply] at h3d
        have hid : ((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) *
            ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2)) =
            (2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2) *
              (3 - modeCos n k.1.1 - modeCos n k.1.2 - modeCos n k.2) := by ring
        rw [hid]; exact mul_le_mul_of_nonneg_left h3d (by norm_num)⟩
        ((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩))
  have hden : 0 < (2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
      (1 - Real.cos (Real.pi * meshStep n))) :=
    mul_pos (by norm_num) (mul_pos (pow_pos (two_add_cos_pos _) 3)
      (one_sub_cos_pi_mul_meshStep_pos n))
  exact div_pos hsup hden

/-- Lower bound `paperKappaP1 n ≤ κ₂(T₁)` for every `1 ≤ n`. -/
theorem paperKappaP1_le_l2CondNumber {n : ℕ} (hn : 1 ≤ n) :
    paperKappaP1 n ≤ (precondLaplacian1D n).l2CondNumber := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨hlo, hhi⟩ := paperIndex1D_bounds hn
  let kidx : Fin n := ⟨paperIndex1D n - 1, by omega⟩
  have hkval : (kidx.1 : ℝ) + 1 = (paperIndex1D n : ℝ) := by
    dsimp [kidx]
    have : (paperIndex1D n - 1) + 1 = paperIndex1D n := Nat.sub_add_cancel hlo
    exact_mod_cast this
  have heig : precondLaplacian1DEig n kidx =
      (2 / 3) * ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
        (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) := by
    rw [precondLaplacian1DEig_apply, modeCos_def, hkval]
  have hle_sup : precondLaplacian1DEig n kidx ≤ ⨆ k, precondLaplacian1DEig n k :=
    le_ciSup ⟨(2 / 3) * (9 / 4), Set.forall_mem_range.mpr fun k : Fin n ↦ by
      rw [precondLaplacian1DEig_apply, ← poly1D_apply]
      exact mul_le_mul_of_nonneg_left (poly1D_le_nine_fourths _) (by norm_num)⟩ kidx
  have hden : 0 < (2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
      (1 - Real.cos (Real.pi * meshStep n))) :=
    mul_pos (by norm_num) (mul_pos (two_add_cos_pos _) (one_sub_cos_pi_mul_meshStep_pos n))
  rw [(l2CondNumber_precondLaplacian1D_eq_ratio hn).2, iInf_precondLaplacian1DEig hn,
    paperKappaP1_def]
  calc ((2 + Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ))) *
        (1 - Real.cos (Real.pi * meshStep n * (paperIndex1D n : ℝ)))) /
       ((2 + Real.cos (Real.pi * meshStep n)) * (1 - Real.cos (Real.pi * meshStep n)))
      = precondLaplacian1DEig n kidx /
          ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
            (1 - Real.cos (Real.pi * meshStep n)))) := by
        rw [heig, mul_div_mul_left _ _ (by norm_num)]
    _ ≤ (⨆ k, precondLaplacian1DEig n k) /
          ((2 / 3) * ((2 + Real.cos (Real.pi * meshStep n)) *
            (1 - Real.cos (Real.pi * meshStep n)))) :=
        div_le_div_of_nonneg_right hle_sup hden.le

/-- Lower bound `paperKappaP2 n ≤ κ₂(T₂)` for every `1 ≤ n`. -/
theorem paperKappaP2_le_l2CondNumber {n : ℕ} (hn : 1 ≤ n) :
    paperKappaP2 n ≤ (precondLaplacian2D n).l2CondNumber := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  obtain ⟨hlo, hhi⟩ := paperIndex2D_bounds hn
  let kidx : Fin n := ⟨paperIndex2D n - 1, by omega⟩
  have hkval : (kidx.1 : ℝ) + 1 = (paperIndex2D n : ℝ) := by
    dsimp [kidx]
    have : (paperIndex2D n - 1) + 1 = paperIndex2D n := Nat.sub_add_cancel hlo
    exact_mod_cast this
  have heig : precondLaplacian2DEig n (kidx, kidx) =
      (4 / 9) * ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
        (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) := by
    rw [precondLaplacian2DEig_apply, modeCos_def, hkval]; ring
  have hle_sup : precondLaplacian2DEig n (kidx, kidx) ≤ ⨆ k, precondLaplacian2DEig n k :=
    le_ciSup ⟨(2 / 9) * 8, Set.forall_mem_range.mpr fun k : Fin n × Fin n ↦ by
      rw [precondLaplacian2DEig_apply]
      have h2d := poly2D_le_eight (neg_one_lt_modeCos n k.1).le (modeCos_lt_one n k.1).le
        (neg_one_lt_modeCos n k.2).le (modeCos_lt_one n k.2).le
      rw [poly2D_apply] at h2d
      have hid : ((2 + modeCos n k.1) * (2 + modeCos n k.2)) *
          ((1 - modeCos n k.1) + (1 - modeCos n k.2)) =
          (2 + modeCos n k.1) * (2 + modeCos n k.2) *
            (2 - modeCos n k.1 - modeCos n k.2) := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_left h2d (by norm_num)⟩ (kidx, kidx)
  have hden : 0 < (4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
      (1 - Real.cos (Real.pi * meshStep n))) :=
    mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (two_add_cos_pos _))
      (one_sub_cos_pi_mul_meshStep_pos n))
  rw [(l2CondNumber_precondLaplacian2D_eq_ratio hn).2, iInf_precondLaplacian2DEig hn,
    paperKappaP2_def]
  calc ((2 + Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ))) ^ 2 *
        (1 - Real.cos (Real.pi * meshStep n * (paperIndex2D n : ℝ)))) /
       ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 * (1 - Real.cos (Real.pi * meshStep n)))
      = precondLaplacian2DEig n (kidx, kidx) /
          ((4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
            (1 - Real.cos (Real.pi * meshStep n)))) := by
        rw [heig, mul_div_mul_left _ _ (by norm_num)]
    _ ≤ (⨆ k, precondLaplacian2DEig n k) /
          ((4 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
            (1 - Real.cos (Real.pi * meshStep n)))) :=
        div_le_div_of_nonneg_right hle_sup hden.le

/-- Lower bound `paperKappaP3 n ≤ κ₂(T₃)` for every `6 ≤ n`. -/
theorem paperKappaP3_le_l2CondNumber {n : ℕ} (hn : 6 ≤ n) :
    paperKappaP3 n ≤ (precondLaplacian3D n).l2CondNumber := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn1⟩, ⟨0, hn1⟩), ⟨0, hn1⟩)⟩
  obtain ⟨hlo, hhi⟩ := paperIndex3D_bounds hn2
  let kidx : Fin n := ⟨paperIndex3D n - 1, by omega⟩
  have hkval : (kidx.1 : ℝ) + 1 = (paperIndex3D n : ℝ) := by
    dsimp [kidx]
    have : (paperIndex3D n - 1) + 1 = paperIndex3D n := Nat.sub_add_cancel hlo
    exact_mod_cast this
  have heig : precondLaplacian3DEig n ((kidx, kidx), kidx) =
      (2 / 9) * ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
        (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) := by
    rw [precondLaplacian3DEig_apply, modeCos_def, hkval]; ring
  have hle_sup : precondLaplacian3DEig n ((kidx, kidx), kidx) ≤ ⨆ k, precondLaplacian3DEig n k :=
    le_ciSup ⟨(2 / 27) * (9 / 4 : ℝ) ^ 4,
      Set.forall_mem_range.mpr fun k : (Fin n × Fin n) × Fin n ↦ by
      rw [precondLaplacian3DEig_apply]
      have h3d := poly3D_le_max (neg_one_lt_modeCos n k.1.1).le (modeCos_lt_one n k.1.1).le
        (neg_one_lt_modeCos n k.1.2).le (modeCos_lt_one n k.1.2).le
        (neg_one_lt_modeCos n k.2).le (modeCos_lt_one n k.2).le
      rw [poly3D_apply] at h3d
      have hid : ((2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2)) *
          ((1 - modeCos n k.1.1) + (1 - modeCos n k.1.2) + (1 - modeCos n k.2)) =
          (2 + modeCos n k.1.1) * (2 + modeCos n k.1.2) * (2 + modeCos n k.2) *
            (3 - modeCos n k.1.1 - modeCos n k.1.2 - modeCos n k.2) := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_left h3d (by norm_num)⟩ ((kidx, kidx), kidx)
  have hden : 0 < (2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
      (1 - Real.cos (Real.pi * meshStep n))) :=
    mul_pos (by norm_num) (mul_pos (pow_pos (two_add_cos_pos _) 3)
      (one_sub_cos_pi_mul_meshStep_pos n))
  rw [(l2CondNumber_precondLaplacian3D_eq_ratio hn1).2, iInf_precondLaplacian3DEig hn,
    paperKappaP3_def]
  calc ((2 + Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ))) ^ 3 *
        (1 - Real.cos (Real.pi * meshStep n * (paperIndex3D n : ℝ)))) /
       ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 * (1 - Real.cos (Real.pi * meshStep n)))
      = precondLaplacian3DEig n ((kidx, kidx), kidx) /
          ((2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
            (1 - Real.cos (Real.pi * meshStep n)))) := by
        rw [heig, mul_div_mul_left _ _ (by norm_num)]
    _ ≤ (⨆ k, precondLaplacian3DEig n k) /
          ((2 / 9) * ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
            (1 - Real.cos (Real.pi * meshStep n)))) :=
        div_le_div_of_nonneg_right hle_sup hden.le

/-- Sharp non-asymptotic bounds on `κ₂(A₁) / κ₂(T₁)` for every `1 ≤ n`:
`(4/9) (1 + cos(π h)) (2 + cos(π h)) ≤ trueRatio1 n ≤ paperRatio1 n`. -/
theorem trueRatio1_bounds {n : ℕ} (hn : 1 ≤ n) :
    (4 / 9) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ≤ trueRatio1 n ∧
      trueRatio1 n ≤ paperRatio1 n := by
  have h1 : 0 < 1 - Real.cos (Real.pi * meshStep n) := one_sub_cos_pi_mul_meshStep_pos n
  have h2 : 0 < 2 + Real.cos (Real.pi * meshStep n) := two_add_cos_pos _
  have hnum_nonneg : 0 ≤ (laplacian1D n).l2CondNumber := by
    rw [(l2CondNumber_laplacian1D hn).2, cos_pi_mul_meshStep_mul_nat]
    have : 0 ≤ 1 - -Real.cos (Real.pi * meshStep n) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep n)]
    positivity
  have hkap_pos := l2CondNumber_precondLaplacian1D_pos hn
  have hlow : (4 / 9) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ≤ trueRatio1 n := by
    rw [trueRatio1_def]
    have hdiv := div_le_div_of_nonneg_left hnum_nonneg hkap_pos
      (l2CondNumber_precondLaplacian1D_le hn)
    rw [(l2CondNumber_laplacian1D hn).2, cos_pi_mul_meshStep_mul_nat] at hdiv ⊢
    have hsimp : ((1 - -Real.cos (Real.pi * meshStep n)) / (1 - Real.cos (Real.pi * meshStep n))) /
        ((9 / 4) / ((2 + Real.cos (Real.pi * meshStep n)) *
          (1 - Real.cos (Real.pi * meshStep n)))) =
        (4 / 9) * (1 + Real.cos (Real.pi * meshStep n)) *
          (2 + Real.cos (Real.pi * meshStep n)) := by
      field_simp [h1.ne', h2.ne']; ring
    linarith
  have hpk_pos : 0 < paperKappaP1 n := by
    rw [paperKappaP1_def]
    exact div_pos (paperIndex1D_denom_pos hn) (mul_pos h2 h1)
  have hhigh : trueRatio1 n ≤ paperRatio1 n := by
    rw [trueRatio1_def, paperRatio1_eq_div hn]
    exact div_le_div_of_nonneg_left hnum_nonneg hpk_pos (paperKappaP1_le_l2CondNumber hn)
  exact ⟨hlow, hhigh⟩

/-- Sharp non-asymptotic bounds on `κ₂(A₂) / κ₂(T₂)` for every `1 ≤ n`:
`(1/4) (1 + cos(π h)) (2 + cos(π h))² ≤ trueRatio2 n ≤ paperRatio2 n`. -/
theorem trueRatio2_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 4) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 2 ≤ trueRatio2 n ∧
      trueRatio2 n ≤ paperRatio2 n := by
  have h1 : 0 < 1 - Real.cos (Real.pi * meshStep n) := one_sub_cos_pi_mul_meshStep_pos n
  have h2 : 0 < 2 + Real.cos (Real.pi * meshStep n) := two_add_cos_pos _
  have hnum_nonneg : 0 ≤ (laplacian2D n).l2CondNumber := by
    rw [(l2CondNumber_laplacian2D hn).2, cos_pi_mul_meshStep_mul_nat]
    have : 0 ≤ 1 - -Real.cos (Real.pi * meshStep n) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep n)]
    positivity
  have hkap_pos := l2CondNumber_precondLaplacian2D_pos hn
  have hlow : (1 / 4) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 2 ≤ trueRatio2 n := by
    rw [trueRatio2_def]
    have hdiv := div_le_div_of_nonneg_left hnum_nonneg hkap_pos
      (l2CondNumber_precondLaplacian2D_le hn)
    rw [(l2CondNumber_laplacian2D hn).2, cos_pi_mul_meshStep_mul_nat] at hdiv ⊢
    have hsimp : ((1 - -Real.cos (Real.pi * meshStep n)) / (1 - Real.cos (Real.pi * meshStep n))) /
        (4 / ((2 + Real.cos (Real.pi * meshStep n)) ^ 2 *
          (1 - Real.cos (Real.pi * meshStep n)))) =
        (1 / 4) * (1 + Real.cos (Real.pi * meshStep n)) *
          (2 + Real.cos (Real.pi * meshStep n)) ^ 2 := by
      field_simp [h1.ne', h2.ne']; ring
    linarith
  have hpk_pos : 0 < paperKappaP2 n := by
    rw [paperKappaP2_def]
    exact div_pos (paperIndex2D_denom_pos hn) (mul_pos (sq_pos_of_pos h2) h1)
  have hhigh : trueRatio2 n ≤ paperRatio2 n := by
    rw [trueRatio2_def, paperRatio2_eq_div hn]
    exact div_le_div_of_nonneg_left hnum_nonneg hpk_pos (paperKappaP2_le_l2CondNumber hn)
  exact ⟨hlow, hhigh⟩

/-- Sharp non-asymptotic bounds on `κ₂(A₃) / κ₂(T₃)` for every `6 ≤ n`:
`(2⁸ / 3⁷) (1 + cos(π h)) (2 + cos(π h))³ ≤ trueRatio3 n ≤ paperRatio3 n`. -/
theorem trueRatio3_bounds {n : ℕ} (hn : 6 ≤ n) :
    (2 ^ 8 / 3 ^ 7) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 3 ≤ trueRatio3 n ∧
      trueRatio3 n ≤ paperRatio3 n := by
  have hn1 : 1 ≤ n := by omega
  have h1 : 0 < 1 - Real.cos (Real.pi * meshStep n) := one_sub_cos_pi_mul_meshStep_pos n
  have h2 : 0 < 2 + Real.cos (Real.pi * meshStep n) := two_add_cos_pos _
  have hnum_nonneg : 0 ≤ (laplacian3D n).l2CondNumber := by
    rw [(l2CondNumber_laplacian3D hn1).2, cos_pi_mul_meshStep_mul_nat]
    have : 0 ≤ 1 - -Real.cos (Real.pi * meshStep n) := by
      linarith [Real.neg_one_le_cos (Real.pi * meshStep n)]
    positivity
  have hkap_pos := l2CondNumber_precondLaplacian3D_pos hn
  have hlow : (2 ^ 8 / 3 ^ 7) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 3 ≤ trueRatio3 n := by
    rw [trueRatio3_def]
    have hdiv := div_le_div_of_nonneg_left hnum_nonneg hkap_pos
      (l2CondNumber_precondLaplacian3D_le hn)
    rw [(l2CondNumber_laplacian3D hn1).2, cos_pi_mul_meshStep_mul_nat] at hdiv ⊢
    have hsimp : ((1 - -Real.cos (Real.pi * meshStep n)) / (1 - Real.cos (Real.pi * meshStep n))) /
        ((3 ^ 7 / 2 ^ 8) / ((2 + Real.cos (Real.pi * meshStep n)) ^ 3 *
          (1 - Real.cos (Real.pi * meshStep n)))) =
        (2 ^ 8 / 3 ^ 7) * (1 + Real.cos (Real.pi * meshStep n)) *
          (2 + Real.cos (Real.pi * meshStep n)) ^ 3 := by
      field_simp [h1.ne', h2.ne']; ring
    linarith
  have hpk_pos : 0 < paperKappaP3 n := by
    rw [paperKappaP3_def]
    exact div_pos (paperIndex3D_denom_pos (by omega)) (mul_pos (pow_pos h2 3) h1)
  have hhigh : trueRatio3 n ≤ paperRatio3 n := by
    rw [trueRatio3_def, paperRatio3_eq_div (by omega)]
    exact div_le_div_of_nonneg_left hnum_nonneg hpk_pos (paperKappaP3_le_l2CondNumber hn)
  exact ⟨hlow, hhigh⟩

/-- **Theorem 2.2 (`d = 1`, true condition-number limit)**:
`lim_{n → ∞} κ₂(A₁) / κ₂(T₁) = 8 / 3`. -/
theorem tendsto_trueRatio1 : Tendsto trueRatio1 atTop (nhds (8 / 3)) := by
  have hlow : Tendsto (fun n ↦ (4 / 9) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n))) atTop (nhds (8 / 3)) := by
    have h := ((tendsto_const_nhds (x := (4 / 9 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_cos_pi_mul_meshStep)).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_cos_pi_mul_meshStep)
    rwa [show (4 / 9 : ℝ) * (1 + 1) * (2 + 1) = 8 / 3 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_paperRatio1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (trueRatio1_bounds hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (trueRatio1_bounds hn).2

/-- **Theorem 2.2 (`d = 2`, true condition-number limit)**:
`lim_{n → ∞} κ₂(A₂) / κ₂(T₂) = 9 / 2`. -/
theorem tendsto_trueRatio2 : Tendsto trueRatio2 atTop (nhds (9 / 2)) := by
  have hlow : Tendsto (fun n ↦ (1 / 4) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 2) atTop (nhds (9 / 2)) := by
    have h := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_cos_pi_mul_meshStep)).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_cos_pi_mul_meshStep).pow 2)
    rwa [show (1 / 4 : ℝ) * (1 + 1) * (2 + 1) ^ 2 = 9 / 2 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_paperRatio2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (trueRatio2_bounds hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (trueRatio2_bounds hn).2

/-- **Theorem 2.2 (`d = 3`, true condition-number limit)**:
`lim_{n → ∞} κ₂(A₃) / κ₂(T₃) = 2⁹ / 3⁴`. -/
theorem tendsto_trueRatio3 : Tendsto trueRatio3 atTop (nhds (2 ^ 9 / 3 ^ 4)) := by
  have hlow : Tendsto (fun n ↦ (2 ^ 8 / 3 ^ 7) * (1 + Real.cos (Real.pi * meshStep n)) *
      (2 + Real.cos (Real.pi * meshStep n)) ^ 3) atTop (nhds (2 ^ 9 / 3 ^ 4)) := by
    have h := ((tendsto_const_nhds (x := (2 ^ 8 / 3 ^ 7 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_cos_pi_mul_meshStep)).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).add tendsto_cos_pi_mul_meshStep).pow 3)
    rwa [show (2 ^ 8 / 3 ^ 7 : ℝ) * (1 + 1) * (2 + 1) ^ 3 = 2 ^ 9 / 3 ^ 4 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_paperRatio3 ?_ ?_
  · filter_upwards [eventually_ge_atTop 6] with n hn using (trueRatio3_bounds hn).1
  · filter_upwards [eventually_ge_atTop 6] with n hn using (trueRatio3_bounds hn).2

end TrueRatios

end Papers.arxiv_2111_03191
