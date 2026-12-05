module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoko Sasaki, Shun Takagi, Kouichi Takemura, "q-Heun equation and initial-value space of
q-Painlevé equation", arXiv:2110.13860 (v1), https://arxiv.org/abs/2110.13860. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Field.Basic
public import Papers.arxiv_2110_13860.E8Lax
public import Papers.arxiv_2110_13860.RvD

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degeneration of Yamada's $q$-$P(E_8^{(1)})$ Lax Operator to Ruijsenaars–van Diejen

Formalization of the $\varepsilon \to 0$ degeneration limit of Yamada's $q$-$P(E_8^{(1)})$ Lax
operator $L_1$, the algebraic parameter and spectral rescaling identifying the degenerated
$q$-difference equation with the degenerated Ruijsenaars–van Diejen operator, the end-to-end
equivalence and limit theorems over `ℂ`, and a rational counterexample to the denominator
exponent typo in the second fractional term of $B^0(z)$, under standard Lean axioms.

## Main declarations

- **Pointwise $\varepsilon \to 0$ degeneration limits over normed fields**:
  `Papers.arxiv_2110_13860.E8.tendsto_l1CoeffMinus`,
  `Papers.arxiv_2110_13860.E8.tendsto_l1CoeffPlus`,
  `Papers.arxiv_2110_13860.E8.tendsto_l1CoeffZero`,
  `Papers.arxiv_2110_13860.E8.tendsto_l1E8_rescaled_eq_degenerated_rvd`.
- **Algebraic rescaling bridge and equivalence to Ruijsenaars–van Diejen**:
  `Papers.arxiv_2110_13860.E8.rescaledU`,
  `Papers.arxiv_2110_13860.E8.coeffBMinus_rescaled_eq_rvdAlgCoeffMinus`,
  `Papers.arxiv_2110_13860.E8.coeffBPlus_rescaled_eq_rvdAlgCoeffPlus`,
  `Papers.arxiv_2110_13860.E8.coeffBZero_rescaled_eq_rvdAlgCoeffZero`,
  `Papers.arxiv_2110_13860.E8.degenerated_e8_eq_rvdAlgOp`,
  `Papers.arxiv_2110_13860.E8.degenerated_e8_eigen_iff_rvdOp_eigen`,
  `Papers.arxiv_2110_13860.E8.tendsto_l1E8_eq_rvdOp`.
- **Intended-domain rational witness and erratum counterexample**:
  `Papers.arxiv_2110_13860.E8.witnessU`,
  `Papers.arxiv_2110_13860.E8.thm31_nonvacuity_witness`,
  `Papers.arxiv_2110_13860.E8.erratum_thm31_BZeroPaper_not_const_diff`,
  `Papers.arxiv_2110_13860.E8.erratum_thm31_BZeroPaper_no_const_C0'`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`):
- Theorem 3.1,
  `\label{eq:yzqyqzyHz}` (`main.tex` lines 693–828): `tendsto_l1CoeffMinus`,
  `tendsto_l1CoeffPlus`, `tendsto_l1CoeffZero`, `tendsto_l1E8_rescaled_eq_degenerated_rvd`,
  `thm31_nonvacuity_witness`.
- `\label{eq:B0eq}` and Theorem 3.2 (`main.tex` lines 829–862): `rescaledU`,
  `coeffBMinus_rescaled_eq_rvdAlgCoeffMinus`, `coeffBPlus_rescaled_eq_rvdAlgCoeffPlus`,
  `coeffBZero_rescaled_eq_rvdAlgCoeffZero`, `degenerated_e8_eq_rvdAlgOp`,
  `degenerated_e8_eigen_iff_rvdOp_eigen`, `tendsto_l1E8_eq_rvdOp`.

## Formalization Notes

In `main.tex` (`arXiv:2110.13860v1`) line 731, the second
fractional term of $B^0(z)$ is printed with denominator
$2 h_1^{1/2} (z + h_1^{1/2})(z + q h_1^{1/2})$ instead of
$2 h_1^{7/2} (z + h_1^{1/2})(z + q h_1^{1/2})$ (which follows from multiplying the second term
of `\label{eq:Hz03}` on line 821 by $-q / h_1$, and is required for the rescaling in
`\label{eq:B0eq}` on line 838). We prove `coeffBZero_rescaled_eq_rvdAlgCoeffZero` for the
repaired `coeffBZero` and prove `erratum_thm31_BZeroPaper_not_const_diff` and
`erratum_thm31_BZeroPaper_no_const_C0'` showing that no $z$-independent constant $C_0'$ makes
the unedited `coeffBZeroPaper` match the $\varepsilon \to 0$ limit across $z \in \{5, 7\}$.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2110_13860.E8

/-! ### Topological degeneration limits as $\varepsilon \to 0$ -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma fMap_sub_fMap {h₁ w₁ w₂ : 𝕜} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    fMap h₁ w₁ - fMap h₁ w₂ = -(w₂ - w₁) * (w₁ * w₂ - h₁) / (w₁ * w₂) := by
  rw [fMap_def, fMap_def]; field_simp [hw₁, hw₂]; ring

private lemma gMap_sub_gMap {h₂ w₁ w₂ : 𝕜} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    gMap h₂ w₁ - gMap h₂ w₂ = -(w₂ - w₁) * (w₁ * w₂ - h₂) / (w₁ * w₂) := by
  rw [gMap_def, gMap_def]; field_simp [hw₁, hw₂]; ring

private def varphiFactor (h₁ h₂ w₁ w₂ : 𝕜) : 𝕜 :=
  (w₁ * w₂ - h₁) * ((h₁ - h₂) * w₁ * (h₂ - w₂ ^ 2) + (w₁ - w₂) * h₂ * (w₁ * w₂ - h₁)) /
    (h₁ * h₂ * w₁ ^ 2 * w₂ ^ 2)

private lemma varphi_fMap_gMap {h₁ h₂ w₁ w₂ : 𝕜} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    varphi h₁ h₂ (fMap h₁ w₁) (gMap h₂ w₂) = (w₁ - w₂) * varphiFactor h₁ h₂ w₁ w₂ := by
  rw [varphi_def, fMap_def, gMap_def, varphiFactor]; field_simp [hh₁, hh₂, hw₁, hw₂]; ring

private lemma q_mul_psiN_add_psiD_factor {q h₁ h₂ z w₁ w₂ : 𝕜} (hq : q ≠ 0) (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (hz : z ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    q * w₂ ^ 2 * psiN q h₁ h₂ (fBarMap q h₁ (z / q)) (fMap h₁ w₁) (gMap h₂ w₂) +
      h₁ ^ 2 * h₂ * psiD q h₁ h₂ (fBarMap q h₁ (z / q)) (fMap h₁ w₁) (gMap h₂ w₂) =
      (w₁ - w₂) * (w₁ * w₂ - h₁) * (w₂ ^ 2 + h₂) * (z - q * w₂) * (w₂ * z - h₁) /
        (w₁ * w₂ ^ 2 * z) := by
  rw [psiN_def, psiD_def, fBarMap_def, fMap_def, gMap_def]
  field_simp [hq, hh₁, hh₂, hz, hw₁, hw₂]; ring

private def polyVFactor (q h₁ h₂ : 𝕜) (u : Fin 8 → 𝕜) (c₁ c₂ z w₁ w₂ : 𝕜) : 𝕜 :=
  ((c₁ - c₂) * (w₁ * w₂ - h₁) * (w₂ ^ 2 + h₂) * (z - q * w₂) * (w₂ * z - h₁) /
    (w₁ * w₂ ^ 2 * z)) * w₂ ^ 3 * polyU u (h₂ / w₂) / (w₂ - h₂ / w₂) -
  (q * (h₂ / w₂) ^ 5 * psiN q h₁ h₂ (fBarMap q h₁ (z / q)) (fMap h₁ w₁) (gMap h₂ w₂) +
    h₁ ^ 2 * h₂ ^ 4 / w₂ ^ 3 * psiD q h₁ h₂ (fBarMap q h₁ (z / q)) (fMap h₁ w₁) (gMap h₂ w₂)) *
    c₂ * polyU7 u w₂ / (w₂ - h₂ / w₂)

private lemma polyV_eq_eps_mul_factor {q h₁ h₂ : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z ε : 𝕜}
    (hq : q ≠ 0) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hz : z ≠ 0)
    (hw₁ : u 0 + ε * c₁ ≠ 0) (hw₂ : u 0 + ε * c₂ ≠ 0) (hw₂h₂ : (u 0 + ε * c₂) ^ 2 - h₂ ≠ 0) :
    polyV q h₁ h₂ u (fBarMap q h₁ (z / q)) (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) =
      ε * polyVFactor q h₁ h₂ u c₁ c₂ z (u 0 + ε * c₁) (u 0 + ε * c₂) := by
  set w₁ := u 0 + ε * c₁
  set w₂ := u 0 + ε * c₂
  have hden : w₂ - h₂ / w₂ ≠ 0 := by
    have hrew : w₂ - h₂ / w₂ = (w₂ ^ 2 - h₂) / w₂ := by field_simp [hw₂]
    rw [hrew]; exact div_ne_zero hw₂h₂ hw₂
  apply mul_left_cancel₀ hden
  have hPd := polyPd_spec u hh₂ hw₂
  have hPn := polyPn_spec u hh₂ hw₂
  rw [← gMap_def h₂ w₂] at hPd hPn
  rw [polyV_def]
  set pN := psiN q h₁ h₂ (fBarMap q h₁ (z / q)) (fMap h₁ w₁) (gMap h₂ w₂)
  set pD := psiD q h₁ h₂ (fBarMap q h₁ (z / q)) (fMap h₁ w₁) (gMap h₂ w₂)
  have hsplit : (w₂ - h₂ / w₂) * (q * pN * (polyPd u h₂).eval (gMap h₂ w₂) -
        h₁ ^ 2 * h₂ ^ 4 * pD * (polyPn u h₂).eval (gMap h₂ w₂)) =
      (q * w₂ ^ 2 * pN + h₁ ^ 2 * h₂ * pD) * w₂ ^ 3 * polyU u (h₂ / w₂) -
      (q * (h₂ / w₂) ^ 5 * pN + h₁ ^ 2 * h₂ ^ 4 / w₂ ^ 3 * pD) * polyU u w₂ := by
    calc (w₂ - h₂ / w₂) * (q * pN * (polyPd u h₂).eval (gMap h₂ w₂) -
            h₁ ^ 2 * h₂ ^ 4 * pD * (polyPn u h₂).eval (gMap h₂ w₂))
        = q * pN * ((w₂ - h₂ / w₂) * (polyPd u h₂).eval (gMap h₂ w₂)) -
          h₁ ^ 2 * h₂ ^ 4 * pD * ((w₂ - h₂ / w₂) * (polyPn u h₂).eval (gMap h₂ w₂)) := by ring
      _ = _ := by rw [hPd, hPn]; simp only [div_pow]; field_simp [hh₂, hw₂]; ring
  rw [hsplit]
  dsimp only [pN, pD]
  rw [q_mul_psiN_add_psiD_factor hq hh₁ hh₂ hz hw₁ hw₂, polyU_eq_mul_polyU7 u w₂, polyVFactor]
  have hw12 : w₁ - w₂ = ε * (c₁ - c₂) := by simp only [w₁, w₂]; ring
  have hw20 : w₂ - u 0 = ε * c₂ := by simp only [w₂]; ring
  rw [hw12, hw20]; simp only [div_pow]; field_simp [hden, hz, hw₁, hw₂]

private lemma tendsto_affine (a b : 𝕜) :
    Tendsto (fun ε : 𝕜 ↦ a + ε * b) (𝓝[≠] (0 : 𝕜)) (𝓝 a) := by
  simpa using
    (show ContinuousAt (fun ε : 𝕜 ↦ a + ε * b) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_fMap_affine {h₁ u₀ c : 𝕜} (hu₀ : u₀ ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ fMap h₁ (u₀ + ε * c)) (𝓝[≠] (0 : 𝕜)) (𝓝 (fMap h₁ u₀)) := by
  simp only [fMap_def]
  exact (tendsto_affine u₀ c).add (tendsto_const_nhds.div (tendsto_affine u₀ c) hu₀)

private lemma tendsto_gMap_affine {h₂ u₀ c : 𝕜} (hu₀ : u₀ ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ gMap h₂ (u₀ + ε * c)) (𝓝[≠] (0 : 𝕜)) (𝓝 (gMap h₂ u₀)) := by
  simp only [gMap_def]
  exact (tendsto_affine u₀ c).add (tendsto_const_nhds.div (tendsto_affine u₀ c) hu₀)

/-- Pointwise limit of the coefficient of $y(z/q)$ in $L_1 y(z)$ as $\varepsilon \to 0$. -/
theorem tendsto_l1CoeffMinus {q h₁ : 𝕜} {u : Fin 8 → 𝕜} {c₁ z : 𝕜}
    (hq : q ≠ 0) (hu₀ : u 0 ≠ 0) (hz : z ≠ 0) (hzqh₁ : z ^ 2 - h₁ * q ^ 2 ≠ 0)
    (hzqu₀ : z - q * u 0 ≠ 0) (hu₀zqh₁ : u 0 * z - q * h₁ ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ l1CoeffMinus q h₁ u (fMap h₁ (u 0 + ε * c₁)) z) (𝓝[≠] (0 : 𝕜))
      (𝓝 (-q ^ 5 * u 0 * z * polyU7 u (z / q) / ((z ^ 2 - h₁ * q ^ 2) * (u 0 * z - q * h₁)))) := by
  have hlim : fMap h₁ (u 0) - fMap h₁ (z / q) =
      -(z - q * u 0) * (u 0 * z - q * h₁) / (q * u 0 * z) := by
    rw [fMap_sub_fMap hu₀ (div_ne_zero hz hq)]; field_simp [hq, hu₀, hz]
  have hden0 : (z ^ 2 - h₁ * q ^ 2) * (fMap h₁ (u 0) - fMap h₁ (z / q)) ≠ 0 := by
    rw [hlim]
    exact mul_ne_zero hzqh₁ (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hzqu₀) hu₀zqh₁)
      (mul_ne_zero (mul_ne_zero hq hu₀) hz))
  have ht : Tendsto (fun ε : 𝕜 ↦ l1CoeffMinus q h₁ u (fMap h₁ (u 0 + ε * c₁)) z)
      (𝓝[≠] (0 : 𝕜)) (𝓝 (l1CoeffMinus q h₁ u (fMap h₁ (u 0)) z)) := by
    simp only [l1CoeffMinus_def]
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.mul ((tendsto_fMap_affine hu₀).sub tendsto_const_nhds)) hden0
  have hu₀zqh₁' : z * u 0 - q * h₁ ≠ 0 := by rwa [mul_comm]
  have hzqh₁' : z ^ 2 - q ^ 2 * h₁ ≠ 0 := by rwa [mul_comm]
  have heq : l1CoeffMinus q h₁ u (fMap h₁ (u 0)) z =
      -q ^ 5 * u 0 * z * polyU7 u (z / q) / ((z ^ 2 - h₁ * q ^ 2) * (u 0 * z - q * h₁)) := by
    rw [l1CoeffMinus_def, hlim, polyU_eq_mul_polyU7 u (z / q)]
    field_simp [hq, hu₀, hz, hzqh₁, hzqh₁', hzqu₀, hu₀zqh₁, hu₀zqh₁']
  rwa [heq] at ht

/-- Pointwise limit of the coefficient of $y(q z)$ in $L_1 y(z)$ as $\varepsilon \to 0$. -/
theorem tendsto_l1CoeffPlus {h₁ : 𝕜} {u : Fin 8 → 𝕜} {c₁ z : 𝕜}
    (hh₁ : h₁ ≠ 0) (hu₀ : u 0 ≠ 0) (hz : z ≠ 0) (hzh₁ : z ^ 2 - h₁ ≠ 0)
    (hzu₀ : z - u 0 ≠ 0) (hu₀zh₁ : u 0 * z - h₁ ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ l1CoeffPlus h₁ u (fMap h₁ (u 0 + ε * c₁)) z) (𝓝[≠] (0 : 𝕜))
      (𝓝 (z ^ 8 * u 0 * polyU7 u (h₁ / z) / (h₁ ^ 4 * (z ^ 2 - h₁) * (z - u 0)))) := by
  have hlim : fMap h₁ (u 0) - fMap h₁ z = -(z - u 0) * (u 0 * z - h₁) / (u 0 * z) :=
    fMap_sub_fMap hu₀ hz
  have hden0 : h₁ ^ 4 * (z ^ 2 - h₁) * (fMap h₁ (u 0) - fMap h₁ z) ≠ 0 := by
    rw [hlim]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hh₁) hzh₁)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hzu₀) hu₀zh₁) (mul_ne_zero hu₀ hz))
  have ht : Tendsto (fun ε : 𝕜 ↦ l1CoeffPlus h₁ u (fMap h₁ (u 0 + ε * c₁)) z)
      (𝓝[≠] (0 : 𝕜)) (𝓝 (l1CoeffPlus h₁ u (fMap h₁ (u 0)) z)) := by
    simp only [l1CoeffPlus_def]
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.mul ((tendsto_fMap_affine hu₀).sub tendsto_const_nhds)) hden0
  have hu₀zh₁' : z * u 0 - h₁ ≠ 0 := by rwa [mul_comm]
  have heq : l1CoeffPlus h₁ u (fMap h₁ (u 0)) z =
      z ^ 8 * u 0 * polyU7 u (h₁ / z) / (h₁ ^ 4 * (z ^ 2 - h₁) * (z - u 0)) := by
    rw [l1CoeffPlus_def, hlim, polyU_eq_mul_polyU7 u (h₁ / z)]
    field_simp [hh₁, hu₀, hz, hzh₁, hzu₀, hu₀zh₁, hu₀zh₁']; ring
  rwa [heq] at ht

private lemma tendsto_l1CoeffZero_term1 {q h₁ h₂ : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z : 𝕜}
    (hq : q ≠ 0) (hh₁ : h₁ ≠ 0) (hu₀ : u 0 ≠ 0) (hz : z ≠ 0) (hzqh₁ : z ^ 2 - h₁ * q ^ 2 ≠ 0)
    (hzqu₀ : z - q * u 0 ≠ 0) (hu₀zqh₁ : u 0 * z - q * h₁ ≠ 0) (hu₀zqh₂ : u 0 * z - q * h₂ ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ -l1CoeffMinus q h₁ u (fMap h₁ (u 0 + ε * c₁)) z *
      ((gMap h₂ (u 0 + ε * c₂) - gMap h₂ (q * h₁ / z)) /
        (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (z / q)))) (𝓝[≠] (0 : 𝕜))
      (𝓝 (q ^ 5 * u 0 * z * polyU7 u (z / q) * (h₂ * z - q * h₁ * u 0) /
        (h₁ * (z ^ 2 - h₁ * q ^ 2) * (z - q * u 0) * (u 0 * z - q * h₂)))) := by
  have hgden : gMap h₂ (u 0) - gMap h₂ (z / q) =
      -(z - q * u 0) * (u 0 * z - q * h₂) / (q * u 0 * z) := by
    rw [gMap_sub_gMap hu₀ (div_ne_zero hz hq)]; field_simp [hq, hu₀, hz]
  have hgden_ne : gMap h₂ (u 0) - gMap h₂ (z / q) ≠ 0 := by
    rw [hgden]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hzqu₀) hu₀zqh₂)
      (mul_ne_zero (mul_ne_zero hq hu₀) hz)
  have ht1 := (tendsto_l1CoeffMinus (u := u) (c₁ := c₁) hq hu₀ hz hzqh₁ hzqu₀ hu₀zqh₁).neg
  have ht2 := ((tendsto_gMap_affine (h₂ := h₂) (c := c₂) hu₀).sub
    (tendsto_const_nhds (x := gMap h₂ (q * h₁ / z)))).div
    ((tendsto_gMap_affine (h₂ := h₂) (c := c₂) hu₀).sub
      (tendsto_const_nhds (x := gMap h₂ (z / q)))) hgden_ne
  have hu₀zqh₁' : z * u 0 - q * h₁ ≠ 0 := by rwa [mul_comm]
  have hu₀zqh₂' : z * u 0 - q * h₂ ≠ 0 := by rwa [mul_comm]
  have hzqh₁' : z ^ 2 - q ^ 2 * h₁ ≠ 0 := by rwa [mul_comm]
  have heq : -(-q ^ 5 * u 0 * z * polyU7 u (z / q) /
        ((z ^ 2 - h₁ * q ^ 2) * (u 0 * z - q * h₁))) *
      ((gMap h₂ (u 0) - gMap h₂ (q * h₁ / z)) / (gMap h₂ (u 0) - gMap h₂ (z / q))) =
      q ^ 5 * u 0 * z * polyU7 u (z / q) * (h₂ * z - q * h₁ * u 0) /
        (h₁ * (z ^ 2 - h₁ * q ^ 2) * (z - q * u 0) * (u 0 * z - q * h₂)) := by
    rw [hgden, gMap_def, gMap_def]
    field_simp [hq, hh₁, hu₀, hz, hzqh₁, hzqh₁', hzqu₀, hu₀zqh₁, hu₀zqh₁', hu₀zqh₂, hu₀zqh₂']; ring
  rw [← heq]; exact ht1.mul ht2

private lemma tendsto_l1CoeffZero_term2 {h₁ h₂ : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z : 𝕜}
    (hh₁ : h₁ ≠ 0) (hu₀ : u 0 ≠ 0) (hz : z ≠ 0) (hzh₁ : z ^ 2 - h₁ ≠ 0)
    (hzu₀ : z - u 0 ≠ 0) (hu₀zh₁ : u 0 * z - h₁ ≠ 0) (hh₂zh₁u₀ : h₂ * z - h₁ * u 0 ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ l1CoeffPlus h₁ u (fMap h₁ (u 0 + ε * c₁)) z *
      ((gMap h₂ (u 0 + ε * c₂) - gMap h₂ z) / (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (h₁ / z))))
      (𝓝[≠] (0 : 𝕜))
      (𝓝 (z ^ 8 * u 0 * polyU7 u (h₁ / z) * (u 0 * z - h₂) /
        (h₁ ^ 3 * (z ^ 2 - h₁) * (h₂ * z - h₁ * u 0) * (u 0 * z - h₁)))) := by
  have hgden : gMap h₂ (u 0) - gMap h₂ (h₁ / z) =
      -(u 0 * z - h₁) * (h₂ * z - h₁ * u 0) / (h₁ * u 0 * z) := by
    rw [gMap_sub_gMap hu₀ (div_ne_zero hh₁ hz)]; field_simp [hh₁, hu₀, hz]; ring
  have hgden_ne : gMap h₂ (u 0) - gMap h₂ (h₁ / z) ≠ 0 := by
    rw [hgden]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu₀zh₁) hh₂zh₁u₀)
      (mul_ne_zero (mul_ne_zero hh₁ hu₀) hz)
  have ht1 := tendsto_l1CoeffPlus (u := u) (c₁ := c₁) hh₁ hu₀ hz hzh₁ hzu₀ hu₀zh₁
  have ht2 := ((tendsto_gMap_affine (h₂ := h₂) (c := c₂) hu₀).sub
    (tendsto_const_nhds (x := gMap h₂ z))).div
    ((tendsto_gMap_affine (h₂ := h₂) (c := c₂) hu₀).sub
      (tendsto_const_nhds (x := gMap h₂ (h₁ / z)))) hgden_ne
  have hu₀zh₁' : z * u 0 - h₁ ≠ 0 := by rwa [mul_comm]
  have hh₂zh₁u₀' : z * h₂ - h₁ * u 0 ≠ 0 := by rwa [mul_comm]
  have heq : z ^ 8 * u 0 * polyU7 u (h₁ / z) / (h₁ ^ 4 * (z ^ 2 - h₁) * (z - u 0)) *
      ((gMap h₂ (u 0) - gMap h₂ z) / (gMap h₂ (u 0) - gMap h₂ (h₁ / z))) =
      z ^ 8 * u 0 * polyU7 u (h₁ / z) * (u 0 * z - h₂) /
        (h₁ ^ 3 * (z ^ 2 - h₁) * (h₂ * z - h₁ * u 0) * (u 0 * z - h₁)) := by
    rw [hgden, gMap_def, gMap_def]
    field_simp [hh₁, hu₀, hz, hzh₁, hzu₀, hu₀zh₁, hu₀zh₁', hh₂zh₁u₀, hh₂zh₁u₀']; ring
  rw [← heq]; exact ht1.mul ht2

private lemma tendsto_polyVFactor (q h₁ : 𝕜) {h₂ : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z : 𝕜}
    (hu₀ : u 0 ≠ 0) (hz : z ≠ 0) (hh₂u₀ : h₂ - u 0 ^ 2 ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦ polyVFactor q h₁ h₂ u c₁ c₂ z (u 0 + ε * c₁) (u 0 + ε * c₂))
      (𝓝[≠] (0 : 𝕜)) (𝓝 (polyVFactor q h₁ h₂ u c₁ c₂ z (u 0) (u 0))) := by
  have hu₀h₂ : u 0 - h₂ / u 0 ≠ 0 := by
    rw [show u 0 - h₂ / u 0 = -(h₂ - u 0 ^ 2) / u 0 by field_simp [hu₀]; ring]
    exact div_ne_zero (neg_ne_zero.mpr hh₂u₀) hu₀
  have hc0 : ContinuousAt
      (fun ε : 𝕜 ↦ polyVFactor q h₁ h₂ u c₁ c₂ z (u 0 + ε * c₁) (u 0 + ε * c₂)) 0 := by
    simp only [polyVFactor, psiN_def, psiD_def, fBarMap_def, fMap_def, gMap_def, polyU_def,
      polyU7_def]
    fun_prop (disch := simp [hu₀, hz, hu₀h₂])
  simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_l1CoeffZero_term3 {q h₁ h₂ : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z : 𝕜}
    (hq : q ≠ 0) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hu₀ : u 0 ≠ 0) (hz : z ≠ 0)
    (hc : c₁ - c₂ ≠ 0) (hh₁₂ : h₁ - h₂ ≠ 0) (hh₁u₀ : h₁ - u 0 ^ 2 ≠ 0)
    (hh₂u₀ : h₂ - u 0 ^ 2 ≠ 0) (hu₀h₂ : u 0 ^ 2 + h₂ ≠ 0)
    (hzqu₀ : z - q * u 0 ≠ 0) (hu₀zh₁ : u 0 * z - h₁ ≠ 0)
    (hu₀zqh₂ : u 0 * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - h₁ * u 0 ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦
      (h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) *
        polyV q h₁ h₂ u (fBarMap q h₁ (z / q)) (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) /
        (q * h₁ ^ 3 * h₂ ^ 3 * gMap h₂ (u 0 + ε * c₂) *
          varphi h₁ h₂ (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) *
          (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (h₁ / z)) *
          (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (z / q)))) (𝓝[≠] (0 : 𝕜))
      (𝓝 (-(h₁ - h₂) * polyU7 u (u 0) * z ^ 3 * (z ^ 2 - q * h₁) * c₂ /
          (h₁ * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2) * (z - q * u 0) * (u 0 * z - h₁) * (c₁ - c₂)) -
        u 0 ^ 6 * polyU7 u (h₂ / u 0) * z ^ 3 * (z ^ 2 - q * h₁) /
          (h₁ * h₂ ^ 2 * (h₂ - u 0 ^ 2) * (h₂ * z - h₁ * u 0) * (u 0 * z - q * h₂)))) := by
  let F : 𝕜 → 𝕜 := fun ε ↦
    (h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) *
      polyVFactor q h₁ h₂ u c₁ c₂ z (u 0 + ε * c₁) (u 0 + ε * c₂) /
      (q * h₁ ^ 3 * h₂ ^ 3 * gMap h₂ (u 0 + ε * c₂) *
        ((c₁ - c₂) * varphiFactor h₁ h₂ (u 0 + ε * c₁) (u 0 + ε * c₂)) *
        (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (h₁ / z)) *
        (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (z / q)))
  have hev_w1 : ∀ᶠ ε in 𝓝[≠] (0 : 𝕜), u 0 + ε * c₁ ≠ 0 :=
    (tendsto_affine (u 0) c₁).eventually_ne hu₀
  have hev_w2 : ∀ᶠ ε in 𝓝[≠] (0 : 𝕜), u 0 + ε * c₂ ≠ 0 :=
    (tendsto_affine (u 0) c₂).eventually_ne hu₀
  have hev_w2h2 : ∀ᶠ ε in 𝓝[≠] (0 : 𝕜), (u 0 + ε * c₂) ^ 2 - h₂ ≠ 0 :=
    ((tendsto_affine (u 0) c₂).pow 2 |>.sub tendsto_const_nhds).eventually_ne
      (fun h ↦ hh₂u₀ (by linear_combination -h))
  have hev_eq : ∀ᶠ ε in 𝓝[≠] (0 : 𝕜),
      (h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) *
        polyV q h₁ h₂ u (fBarMap q h₁ (z / q)) (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) /
        (q * h₁ ^ 3 * h₂ ^ 3 * gMap h₂ (u 0 + ε * c₂) *
          varphi h₁ h₂ (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) *
          (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (h₁ / z)) *
          (gMap h₂ (u 0 + ε * c₂) - gMap h₂ (z / q))) = F ε := by
    filter_upwards [self_mem_nhdsWithin, hev_w1, hev_w2, hev_w2h2] with ε hε hw₁ hw₂ hw₂h₂
    dsimp only [F]
    rw [polyV_eq_eps_mul_factor hq hh₁ hh₂ hz hw₁ hw₂ hw₂h₂, varphi_fMap_gMap hh₁ hh₂ hw₁ hw₂,
      show u 0 + ε * c₁ - (u 0 + ε * c₂) = ε * (c₁ - c₂) by ring]
    have hε0 : ε ≠ 0 := hε
    field_simp [hε0]
  have hgb := tendsto_gMap_affine (h₂ := h₂) (c := c₂) hu₀
  have hphi0 : varphiFactor h₁ h₂ (u 0) (u 0) =
      -(h₁ - h₂) * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2) / (h₁ * h₂ * u 0 ^ 3) := by
    simp only [varphiFactor]; field_simp [hh₁, hh₂, hu₀]; ring
  have hg0_ne : gMap h₂ (u 0) ≠ 0 := by
    rw [gMap_def, show u 0 + h₂ / u 0 = (u 0 ^ 2 + h₂) / u 0 by field_simp [hu₀]]
    exact div_ne_zero hu₀h₂ hu₀
  have hphi0_ne : varphiFactor h₁ h₂ (u 0) (u 0) ≠ 0 := by
    rw [hphi0]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh₁₂) hh₁u₀) hh₂u₀)
      (mul_ne_zero (mul_ne_zero hh₁ hh₂) (pow_ne_zero 3 hu₀))
  have hg1_eq : gMap h₂ (u 0) - gMap h₂ (h₁ / z) =
      -(u 0 * z - h₁) * (h₂ * z - h₁ * u 0) / (h₁ * u 0 * z) := by
    rw [gMap_sub_gMap hu₀ (div_ne_zero hh₁ hz)]; field_simp [hh₁, hu₀, hz]; ring
  have hg1_ne : gMap h₂ (u 0) - gMap h₂ (h₁ / z) ≠ 0 := by
    rw [hg1_eq]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu₀zh₁) hh₂zh₁u₀)
      (mul_ne_zero (mul_ne_zero hh₁ hu₀) hz)
  have hg2_eq : gMap h₂ (u 0) - gMap h₂ (z / q) =
      -(z - q * u 0) * (u 0 * z - q * h₂) / (q * u 0 * z) := by
    rw [gMap_sub_gMap hu₀ (div_ne_zero hz hq)]; field_simp [hq, hu₀, hz]
  have hg2_ne : gMap h₂ (u 0) - gMap h₂ (z / q) ≠ 0 := by
    rw [hg2_eq]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hzqu₀) hu₀zqh₂)
      (mul_ne_zero (mul_ne_zero hq hu₀) hz)
  have hphi_tend : Tendsto (fun ε : 𝕜 ↦ varphiFactor h₁ h₂ (u 0 + ε * c₁) (u 0 + ε * c₂))
      (𝓝[≠] (0 : 𝕜)) (𝓝 (varphiFactor h₁ h₂ (u 0) (u 0))) := by
    have hc0 : ContinuousAt (fun ε : 𝕜 ↦ varphiFactor h₁ h₂ (u 0 + ε * c₁) (u 0 + ε * c₂)) 0 := by
      simp only [varphiFactor]; fun_prop (disch := simp [hh₁, hh₂, hu₀])
    simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hden_ne : q * h₁ ^ 3 * h₂ ^ 3 * gMap h₂ (u 0) *
      ((c₁ - c₂) * varphiFactor h₁ h₂ (u 0) (u 0)) *
      (gMap h₂ (u 0) - gMap h₂ (h₁ / z)) * (gMap h₂ (u 0) - gMap h₂ (z / q)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hq (pow_ne_zero 3 hh₁)) (pow_ne_zero 3 hh₂)) hg0_ne)
      (mul_ne_zero hc hphi0_ne)) hg1_ne) hg2_ne
  have hlim_aux : Tendsto F (𝓝[≠] (0 : 𝕜))
      (𝓝 ((h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) * polyVFactor q h₁ h₂ u c₁ c₂ z (u 0) (u 0) /
        (q * h₁ ^ 3 * h₂ ^ 3 * gMap h₂ (u 0) * ((c₁ - c₂) * varphiFactor h₁ h₂ (u 0) (u 0)) *
          (gMap h₂ (u 0) - gMap h₂ (h₁ / z)) * (gMap h₂ (u 0) - gMap h₂ (z / q))))) :=
    (tendsto_const_nhds.mul (tendsto_polyVFactor q h₁ hu₀ hz hh₂u₀)).div
      ((((tendsto_const_nhds.mul hgb).mul (tendsto_const_nhds.mul hphi_tend)).mul
        (hgb.sub tendsto_const_nhds)).mul (hgb.sub tendsto_const_nhds)) hden_ne
  have hu₀zh₁' : z * u 0 - h₁ ≠ 0 := by rwa [mul_comm]
  have hu₀zqh₂' : z * u 0 - q * h₂ ≠ 0 := by rwa [mul_comm]
  have hu₀zqh₂'' : z * u 0 - h₂ * q ≠ 0 := fun h ↦ hu₀zqh₂ (by linear_combination h)
  have hh₂zh₁u₀' : z * h₂ - h₁ * u 0 ≠ 0 := by rwa [mul_comm]
  have hu₀h₂' : h₂ + u 0 ^ 2 ≠ 0 := by rwa [add_comm]
  have hval : (h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) * polyVFactor q h₁ h₂ u c₁ c₂ z (u 0) (u 0) /
      (q * h₁ ^ 3 * h₂ ^ 3 * gMap h₂ (u 0) * ((c₁ - c₂) * varphiFactor h₁ h₂ (u 0) (u 0)) *
        (gMap h₂ (u 0) - gMap h₂ (h₁ / z)) * (gMap h₂ (u 0) - gMap h₂ (z / q))) =
      -(h₁ - h₂) * polyU7 u (u 0) * z ^ 3 * (z ^ 2 - q * h₁) * c₂ /
          (h₁ * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2) * (z - q * u 0) * (u 0 * z - h₁) * (c₁ - c₂)) -
        u 0 ^ 6 * polyU7 u (h₂ / u 0) * z ^ 3 * (z ^ 2 - q * h₁) /
          (h₁ * h₂ ^ 2 * (h₂ - u 0 ^ 2) * (h₂ * z - h₁ * u 0) * (u 0 * z - q * h₂)) := by
    have hden_w2 : u 0 - h₂ / u 0 = -(h₂ - u 0 ^ 2) / u 0 := by field_simp [hu₀]; ring
    rw [polyVFactor, hden_w2, polyU_eq_mul_polyU7 u (h₂ / u 0), hphi0, hg1_eq, hg2_eq,
      psiN_def, psiD_def, fBarMap_def, fMap_def, gMap_def]
    simp only [div_pow]
    field_simp [hq, hh₁, hh₂, hu₀, hz, hc, hh₁₂, hh₁u₀, hh₂u₀, hu₀h₂, hu₀h₂', hzqu₀, hu₀zh₁,
      hu₀zh₁', hu₀zqh₂, hu₀zqh₂', hu₀zqh₂'', hh₂zh₁u₀, hh₂zh₁u₀']
    ring
  rw [hval] at hlim_aux
  exact hlim_aux.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Pointwise limit of the coefficient of $y(z)$ in $L_1 y(z)$ as $\varepsilon \to 0$. -/
theorem tendsto_l1CoeffZero {q h₁ h₂ : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z : 𝕜}
    (hq : q ≠ 0) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hu₀ : u 0 ≠ 0) (hz : z ≠ 0)
    (hc : c₁ - c₂ ≠ 0) (hh₁₂ : h₁ - h₂ ≠ 0) (hh₁u₀ : h₁ - u 0 ^ 2 ≠ 0)
    (hh₂u₀ : h₂ - u 0 ^ 2 ≠ 0) (hu₀h₂ : u 0 ^ 2 + h₂ ≠ 0)
    (hzqh₁ : z ^ 2 - h₁ * q ^ 2 ≠ 0) (hzh₁ : z ^ 2 - h₁ ≠ 0)
    (hzu₀ : z - u 0 ≠ 0) (hzqu₀ : z - q * u 0 ≠ 0)
    (hu₀zh₁ : u 0 * z - h₁ ≠ 0) (hu₀zqh₁ : u 0 * z - q * h₁ ≠ 0)
    (hu₀zqh₂ : u 0 * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - h₁ * u 0 ≠ 0) :
    Tendsto (fun ε : 𝕜 ↦
      l1CoeffZero q h₁ h₂ u (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) z) (𝓝[≠] (0 : 𝕜))
      (𝓝 (q ^ 5 * u 0 * z * polyU7 u (z / q) * (h₂ * z - q * h₁ * u 0) /
          (h₁ * (z ^ 2 - h₁ * q ^ 2) * (z - q * u 0) * (u 0 * z - q * h₂)) -
        z ^ 8 * u 0 * polyU7 u (h₁ / z) * (u 0 * z - h₂) /
          (h₁ ^ 3 * (z ^ 2 - h₁) * (h₂ * z - h₁ * u 0) * (u 0 * z - h₁)) -
        (h₁ - h₂) * polyU7 u (u 0) * z ^ 3 * (z ^ 2 - q * h₁) * c₂ /
          (h₁ * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2) * (z - q * u 0) * (u 0 * z - h₁) * (c₁ - c₂)) -
        u 0 ^ 6 * polyU7 u (h₂ / u 0) * z ^ 3 * (z ^ 2 - q * h₁) /
          (h₁ * h₂ ^ 2 * (h₂ - u 0 ^ 2) * (h₂ * z - h₁ * u 0) * (u 0 * z - q * h₂)))) := by
  have ht1 := tendsto_l1CoeffZero_term1 (u := u) (c₁ := c₁) (c₂ := c₂)
    hq hh₁ hu₀ hz hzqh₁ hzqu₀ hu₀zqh₁ hu₀zqh₂
  have ht2 := tendsto_l1CoeffZero_term2 (u := u) (c₁ := c₁) (c₂ := c₂)
    hh₁ hu₀ hz hzh₁ hzu₀ hu₀zh₁ hh₂zh₁u₀
  have ht3 := tendsto_l1CoeffZero_term3 (u := u) (c₁ := c₁) (c₂ := c₂)
    hq hh₁ hh₂ hu₀ hz hc hh₁₂ hh₁u₀ hh₂u₀ hu₀h₂ hzqu₀ hu₀zh₁ hu₀zqh₂ hh₂zh₁u₀
  have h := (ht1.sub ht2).add ht3
  simp only [l1CoeffZero_def]; convert h using 2; ring

/-- Degeneration of Yamada's $q$-$P(E_8^{(1)})$ Lax operator $L_1$ under the gauge substitution
$y(z) = \frac{(z - q u_0)(u_0 z - h_1)}{z} \tilde{y}(z)$ and parameter specialization
$f = f(u_0 + \varepsilon c_1)$, $g = g(u_0 + \varepsilon c_2)$ as $\varepsilon \to 0$ along
$\mathcal{N}_{\neq 0}(0)$, yielding the degenerated $q$-difference operator with explicit
$(z, c_1, c_2)$-independent constant shift $(q / h_1) \cdot \mathrm{constC}$. -/
theorem tendsto_l1E8_rescaled_eq_degenerated_rvd
    {q h₁ h₂ qHalf h₁Half uProdHalf : 𝕜} {u : Fin 8 → 𝕜} {c₁ c₂ z : 𝕜} (yTilde : 𝕜 → 𝕜)
    (hTwo : (2 : 𝕜) ≠ 0) (hq : q = qHalf ^ 2) (hh₁ : h₁ = h₁Half ^ 2)
    (hq_ne : q ≠ 0) (hh₁_ne : h₁ ≠ 0) (hh₂_ne : h₂ ≠ 0) (hu_ne : ∀ i : Fin 8, u i ≠ 0)
    (hRel : h₁ ^ 2 * h₂ ^ 2 = q * ∏ i : Fin 8, u i) (hProd : h₁ * h₂ = qHalf * uProdHalf)
    (hc : c₁ - c₂ ≠ 0) (hh₁₂ : h₁ - h₂ ≠ 0) (hh₁u₀ : h₁ - u 0 ^ 2 ≠ 0)
    (hh₂u₀ : h₂ - u 0 ^ 2 ≠ 0) (hu₀h₂ : u 0 ^ 2 + h₂ ≠ 0)
    (hz : z ≠ 0) (hzqh₁ : z ^ 2 - q * h₁ ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * h₁ ≠ 0)
    (hzh₁ : z ^ 2 - h₁ ≠ 0) (hzu₀ : z - u 0 ≠ 0) (hzqu₀ : z - q * u 0 ≠ 0)
    (hu₀zh₁ : u 0 * z - h₁ ≠ 0) (hu₀zqh₁ : u 0 * z - q * h₁ ≠ 0)
    (hu₀zqh₂ : u 0 * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - h₁ * u 0 ≠ 0) :
    let y : 𝕜 → 𝕜 := fun w ↦ ((w - q * u 0) * (u 0 * w - h₁) / w) * yTilde w
    Tendsto (fun ε : 𝕜 ↦ (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
      l1Eval q h₁ h₂ u (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) y z) (𝓝[≠] (0 : 𝕜))
      (𝓝 (coeffBMinus q h₁ u z * yTilde (z / q) + coeffBPlus q h₁ u z * yTilde (q * z) +
        (coeffBZero q h₁ qHalf h₁Half uProdHalf u z -
          (coeffC0 q h₁ h₂ u * (c₂ / (c₁ - c₂)) + (q / h₁) * constC q h₁ h₂ u)) * yTilde z)) := by
  intro y
  have hu₀ : u 0 ≠ 0 := hu_ne 0
  have hs₁ : h₁Half ≠ 0 := fun h ↦ hh₁_ne (by simp [hh₁, h])
  have hzq₂h₁' : z ^ 2 - h₁ * q ^ 2 ≠ 0 := by simpa [mul_comm] using hzq₂h₁
  have hu₀zh₁' : z * u 0 - h₁ ≠ 0 := by rwa [mul_comm]
  have hu₀zqh₁' : z * u 0 - q * h₁ ≠ 0 := by rwa [mul_comm]
  have hu₀zqh₂' : z * u 0 - q * h₂ ≠ 0 := by rwa [mul_comm]
  have hh₂zh₁u₀' : z * h₂ - h₁ * u 0 ≠ 0 := by rwa [mul_comm]
  let limMinus := -q ^ 5 * u 0 * z * polyU7 u (z / q) / ((z ^ 2 - h₁ * q ^ 2) * (u 0 * z - q * h₁))
  let limPlus := z ^ 8 * u 0 * polyU7 u (h₁ / z) / (h₁ ^ 4 * (z ^ 2 - h₁) * (z - u 0))
  let limZero :=
    q ^ 5 * u 0 * z * polyU7 u (z / q) * (h₂ * z - q * h₁ * u 0) /
        (h₁ * (z ^ 2 - h₁ * q ^ 2) * (z - q * u 0) * (u 0 * z - q * h₂)) -
      z ^ 8 * u 0 * polyU7 u (h₁ / z) * (u 0 * z - h₂) /
        (h₁ ^ 3 * (z ^ 2 - h₁) * (h₂ * z - h₁ * u 0) * (u 0 * z - h₁)) -
      (h₁ - h₂) * polyU7 u (u 0) * z ^ 3 * (z ^ 2 - q * h₁) * c₂ /
        (h₁ * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2) * (z - q * u 0) * (u 0 * z - h₁) * (c₁ - c₂)) -
      u 0 ^ 6 * polyU7 u (h₂ / u 0) * z ^ 3 * (z ^ 2 - q * h₁) /
        (h₁ * h₂ ^ 2 * (h₂ - u 0 ^ 2) * (h₂ * z - h₁ * u 0) * (u 0 * z - q * h₂))
  have hm := tendsto_l1CoeffMinus (u := u) (c₁ := c₁) hq_ne hu₀ hz hzq₂h₁' hzqu₀ hu₀zqh₁
  have hp := tendsto_l1CoeffPlus (u := u) (c₁ := c₁) hh₁_ne hu₀ hz hzh₁ hzu₀ hu₀zh₁
  have hz_lim := tendsto_l1CoeffZero (u := u) (c₁ := c₁) (c₂ := c₂)
    hq_ne hh₁_ne hh₂_ne hu₀ hz hc hh₁₂ hh₁u₀ hh₂u₀ hu₀h₂ hzq₂h₁' hzh₁ hzu₀ hzqu₀
    hu₀zh₁ hu₀zqh₁ hu₀zqh₂ hh₂zh₁u₀
  have hcomb : Tendsto (fun ε : 𝕜 ↦ (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
      l1Eval q h₁ h₂ u (fMap h₁ (u 0 + ε * c₁)) (gMap h₂ (u 0 + ε * c₂)) y z) (𝓝[≠] (0 : 𝕜))
      (𝓝 ((-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
        (limMinus * y (z / q) + limPlus * y (q * z) + limZero * y z))) := by
    simp only [l1Eval_def]
    exact tendsto_const_nhds.mul
      (((hm.mul_const _).add (hp.mul_const _)).add (hz_lim.mul_const _))
  have hBMinus : (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
      (limMinus * ((z / q - q * u 0) * (u 0 * (z / q) - h₁) / (z / q))) = coeffBMinus q h₁ u z := by
    have hU7 : polyU7 u (z / q) = q⁻¹ ^ 7 * ∏ j : Fin 7, (z - q * u j.succ) := by
      simp only [polyU7_def]
      have hfac : ∀ j : Fin 7, z / q - u j.succ = q⁻¹ * (z - q * u j.succ) := fun _ ↦ by
        field_simp [hq_ne]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [limMinus]; rw [coeffBMinus_def, hU7]; simp only [inv_eq_one_div, div_pow]
    field_simp [hq_ne, hh₁_ne, hu₀, hz, hzqh₁, hzq₂h₁, hzq₂h₁', hu₀zqh₁, hu₀zqh₁']
  have hBPlus : (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
      (limPlus * ((q * z - q * u 0) * (u 0 * (q * z) - h₁) / (q * z))) = coeffBPlus q h₁ u z := by
    have hU7 : polyU7 u (h₁ / z) = -(z⁻¹ ^ 7 * ∏ j : Fin 7, (u j.succ * z - h₁)) := by
      simp only [polyU7_def]
      have hfac : ∀ j : Fin 7, h₁ / z - u j.succ = (-z⁻¹) * (u j.succ * z - h₁) := fun _ ↦ by
        simp only [inv_eq_one_div]; field_simp [hz]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    dsimp only [limPlus]; rw [coeffBPlus_def, hU7]; simp only [inv_eq_one_div, div_pow]
    field_simp [hq_ne, hh₁_ne, hu₀, hz, hzqh₁, hzh₁, hzu₀]
  have hHstep := coeffH_eq_rhs_add_constC hTwo hh₁ hq_ne hh₁_ne hh₂_ne hu_ne hRel hz hzqh₁
    hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀
  have hHRhs_eq : -(q / h₁) * coeffHRhs q h₁Half h₂ u z =
      coeffBZero q h₁ qHalf h₁Half uProdHalf u z := by
    have hsum_split : ∑ j : Fin 7, (u j.succ / h₁ + 1 / u j.succ) =
        (∑ j : Fin 7, u j.succ) / h₁ + (∑ j : Fin 7, h₁ / u j.succ) / h₁ := by
      rw [Finset.sum_add_distrib]; congr 1
      · simp only [div_eq_mul_inv, ← Finset.sum_mul]
      · rw [show (∑ j : Fin 7, 1 / u j.succ) = ∑ j : Fin 7, (h₁ / u j.succ) * h₁⁻¹ from
          Finset.sum_congr rfl fun j _ ↦ by field_simp [hh₁_ne, hu_ne j.succ],
          ← Finset.sum_mul, ← div_eq_mul_inv]
    have ht12 : ∀ (s a p : 𝕜),
        -(q / h₁) * (z * a * p / (2 * h₁Half ^ 5 * (z + s) * (z + q * s))) =
          (-q * z * a) / (2 * h₁Half ^ 7 * (z + s) * (z + q * s)) * p := fun s a p ↦ by
      rw [hh₁, ← neg_div, div_mul_div_comm,
        show h₁Half ^ 2 * (2 * h₁Half ^ 5 * (z + s) * (z + q * s)) =
          2 * h₁Half ^ 7 * (z + s) * (z + q * s) by ring,
        show -q * (z * a * p) = (-q * z * a) * p by ring, mul_div_right_comm]
    have ht1 := ht12 (-h₁Half) (h₁Half - q * u 0) (∏ j : Fin 7, (h₁Half - u j.succ))
    have ht2 := ht12 h₁Half (h₁Half + q * u 0) (∏ j : Fin 7, (h₁Half + u j.succ))
    simp only [← sub_eq_add_neg, mul_neg] at ht1
    have hprod' : h₂ = qHalf * uProdHalf / h₁ := by rw [← hProd]; field_simp [hh₁_ne]
    have ht3 : -(q / h₁) *
        (h₁Half ^ 2 * h₂ * (q + 1) * (z ^ 2 / (q * h₁Half ^ 2) ^ 2 + z⁻¹ ^ 2) -
          (z / (q * h₁Half ^ 2) + z⁻¹) * h₂ *
            (q * u 0 + ∑ j : Fin 7, u j.succ + h₁Half ^ 2 / (q * u 0) +
              ∑ j : Fin 7, h₁Half ^ 2 / u j.succ)) =
        -(qHalf ^ 3 / h₁) * uProdHalf *
          ((q + 1) * (z ^ 2 / (q * h₁) ^ 2 + 1 / z ^ 2) - (z / (q * h₁) + 1 / z) *
            (q * u 0 / h₁ + 1 / (q * u 0) +
              ((∑ j : Fin 7, u j.succ) / h₁ + (∑ j : Fin 7, h₁ / u j.succ) / h₁))) := by
      rw [← hh₁, hprod', hq, hh₁]; simp only [inv_eq_one_div, div_pow]
      field_simp [hs₁, show qHalf ≠ 0 from fun h ↦ hq_ne (by simp [hq, h]), hu₀, hz]; ring
    rw [coeffHRhs_def, coeffBZero_def, hsum_split]
    linear_combination (norm := ring) ht1 - ht2 + ht3
  have hBZero : (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
      (limZero * ((z - q * u 0) * (u 0 * z - h₁) / z)) =
      coeffBZero q h₁ qHalf h₁Half uProdHalf u z -
        (coeffC0 q h₁ h₂ u * (c₂ / (c₁ - c₂)) + (q / h₁) * constC q h₁ h₂ u) := by
    have hH_split : (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
        (limZero * ((z - q * u 0) * (u 0 * z - h₁) / z)) =
        -(q / h₁) * coeffH q h₁ h₂ u z - coeffC0 q h₁ h₂ u * (c₂ / (c₁ - c₂)) := by
      dsimp only [limZero]; rw [coeffH_def, coeffC0_def, ← polyU7_def u (u 0)]
      field_simp [hq_ne, hh₁_ne, hh₂_ne, hu₀, hz, hzqh₁, hzq₂h₁, hzq₂h₁', hzh₁, hzqu₀, hu₀zh₁,
        hu₀zh₁', hu₀zqh₂, hu₀zqh₂', hh₂zh₁u₀, hh₂zh₁u₀', hh₁u₀, hh₂u₀, hc]; ring
    rw [hH_split, hHstep]; linear_combination hHRhs_eq
  have htarget : (-q / (h₁ * u 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
      (limMinus * y (z / q) + limPlus * y (q * z) + limZero * y z) =
      coeffBMinus q h₁ u z * yTilde (z / q) + coeffBPlus q h₁ u z * yTilde (q * z) +
        (coeffBZero q h₁ qHalf h₁Half uProdHalf u z -
          (coeffC0 q h₁ h₂ u * (c₂ / (c₁ - c₂)) + (q / h₁) * constC q h₁ h₂ u)) * yTilde z := by
    simp only [y]; rw [← hBMinus, ← hBPlus, ← hBZero]; ring
  simpa only [htarget] using hcomb

end NormedField

/-! ### Algebraic rescaling bridge and equivalence to Ruijsenaars–van Diejen -/

section RescalingBridge

section Field

variable {K : Type*} [Field K]

/-- Parameter rescaling $u_0 = h_1^{1/2} v_0 / q$, $u_{j+1} = h_1^{1/2} v_{j+1}$ relating Yamada's
$q$-$P(E_8^{(1)})$ parameters to the degenerated Ruijsenaars–van Diejen parameters. -/
def rescaledU (qHalf h₁Half : K) (v : Fin 8 → K) : Fin 8 → K :=
  Fin.cons (h₁Half * v 0 / qHalf ^ 2) (fun j ↦ h₁Half * v j.succ)

/-- Explicit formula for `rescaledU`. -/
theorem rescaledU_def (qHalf h₁Half : K) (v : Fin 8 → K) :
    rescaledU qHalf h₁Half v =
      Fin.cons (h₁Half * v 0 / qHalf ^ 2) (fun j ↦ h₁Half * v j.succ) := (rfl)

/-- Zeroth entry of `rescaledU`. -/
@[simp, grind =]
theorem rescaledU_zero (qHalf h₁Half : K) (v : Fin 8 → K) :
    rescaledU qHalf h₁Half v 0 = h₁Half * v 0 / qHalf ^ 2 := (rfl)

/-- Successor entries of `rescaledU`. -/
@[simp, grind =]
theorem rescaledU_succ (qHalf h₁Half : K) (v : Fin 8 → K) (j : Fin 7) :
    rescaledU qHalf h₁Half v j.succ = h₁Half * v j.succ := (rfl)

/-- Under the parameter rescaling `rescaledU` and spectral rescaling $z = q^{1/2} h_1^{1/2} x$,
the backward-shift coefficient $B^-(z)$ matches `RvD.rvdAlgCoeffMinus` identically. -/
theorem coeffBMinus_rescaled_eq_rvdAlgCoeffMinus {qHalf h₁Half x : K} {v : Fin 8 → K}
    (hq : qHalf ≠ 0) (hh₁ : h₁Half ≠ 0) (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) (hxq : x ^ 2 - qHalf ^ 2 ≠ 0) :
    coeffBMinus (qHalf ^ 2) (h₁Half ^ 2) (rescaledU qHalf h₁Half v) (qHalf * h₁Half * x) =
      RvD.rvdAlgCoeffMinus qHalf v x := by
  rw [coeffBMinus_def, RvD.rvdAlgCoeffMinus_def,
    Fin.prod_univ_succ (fun j : Fin 8 ↦ x - qHalf * v j)]
  simp only [rescaledU_zero, rescaledU_succ]
  have hprod : ∏ j : Fin 7, (qHalf * h₁Half * x - qHalf ^ 2 * (h₁Half * v j.succ)) =
      (qHalf * h₁Half) ^ 7 * ∏ j : Fin 7, (x - qHalf * v j.succ) := by
    simp_rw [show ∀ j : Fin 7, qHalf * h₁Half * x - qHalf ^ 2 * (h₁Half * v j.succ) =
      (qHalf * h₁Half) * (x - qHalf * v j.succ) from fun _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hden : (qHalf ^ 2) ^ 2 * h₁Half ^ 2 * (qHalf * h₁Half * x) ^ 2 *
      ((qHalf * h₁Half * x) ^ 2 - qHalf ^ 2 * h₁Half ^ 2) *
      ((qHalf * h₁Half * x) ^ 2 - (qHalf ^ 2) ^ 2 * h₁Half ^ 2) =
      (qHalf * h₁Half) ^ 8 * (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (x ^ 2 - qHalf ^ 2)) := by ring
  rw [hprod, hden]; field_simp [hq, hh₁, hx, hx1, hxq]

/-- Under the parameter rescaling `rescaledU` and spectral rescaling $z = q^{1/2} h_1^{1/2} x$,
the forward-shift coefficient $B^+(z)$ matches `RvD.rvdAlgCoeffPlus` identically. -/
theorem coeffBPlus_rescaled_eq_rvdAlgCoeffPlus {qHalf h₁Half x : K} {v : Fin 8 → K}
    (hq : qHalf ≠ 0) (hh₁ : h₁Half ≠ 0) (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) (hxq : qHalf ^ 2 * x ^ 2 - 1 ≠ 0) :
    coeffBPlus (qHalf ^ 2) (h₁Half ^ 2) (rescaledU qHalf h₁Half v) (qHalf * h₁Half * x) =
      RvD.rvdAlgCoeffPlus qHalf v x := by
  rw [coeffBPlus_def, RvD.rvdAlgCoeffPlus_def,
    Fin.prod_univ_succ (fun j : Fin 8 ↦ qHalf * v j * x - 1)]
  simp only [rescaledU_zero, rescaledU_succ]
  have hprod : ∏ j : Fin 7, (h₁Half * v j.succ * (qHalf * h₁Half * x) - h₁Half ^ 2) =
      h₁Half ^ 14 * ∏ j : Fin 7, (qHalf * v j.succ * x - 1) := by
    simp_rw [show ∀ j : Fin 7, h₁Half * v j.succ * (qHalf * h₁Half * x) - h₁Half ^ 2 =
      h₁Half ^ 2 * (qHalf * v j.succ * x - 1) from fun _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hden : (h₁Half ^ 2) ^ 5 * (qHalf * h₁Half * x) ^ 2 *
      ((qHalf * h₁Half * x) ^ 2 - qHalf ^ 2 * h₁Half ^ 2) *
      ((qHalf * h₁Half * x) ^ 2 - h₁Half ^ 2) =
      qHalf ^ 2 * h₁Half ^ 16 * (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (qHalf ^ 2 * x ^ 2 - 1)) := by
    ring
  have hxq' : x ^ 2 * qHalf ^ 2 - 1 ≠ 0 := by rwa [mul_comm]
  rw [hprod, hden]; field_simp [hq, hh₁, hx, hx1, hxq, hxq']

/-- Under the parameter rescaling `rescaledU`, square-root relation
$u_{\mathrm{prod}}^{1/2} = h_1^2 v_{\mathrm{prod}}^{1/2} / q^{1/2}$, and spectral rescaling
$z = q^{1/2} h_1^{1/2} x$, the potential coefficient $B^0(z)$ matches `RvD.rvdAlgCoeffZero`. -/
theorem coeffBZero_rescaled_eq_rvdAlgCoeffZero {qHalf h₁Half vProdHalf x : K} {v : Fin 8 → K}
    (hTwo : (2 : K) ≠ 0) (hq : qHalf ≠ 0) (hh₁ : h₁Half ≠ 0) (hx : x ≠ 0)
    (hxm1 : x - qHalf⁻¹ ≠ 0) (hxm2 : x - qHalf ≠ 0)
    (hxp1 : x + qHalf⁻¹ ≠ 0) (hxp2 : x + qHalf ≠ 0) (hv : ∀ j : Fin 8, v j ≠ 0) :
    coeffBZero (qHalf ^ 2) (h₁Half ^ 2) qHalf h₁Half (h₁Half ^ 4 * vProdHalf / qHalf)
      (rescaledU qHalf h₁Half v) (qHalf * h₁Half * x) =
      RvD.rvdAlgCoeffZero qHalf v vProdHalf x := by
  rw [coeffBZero_def, RvD.rvdAlgCoeffZero_def, Fin.prod_univ_succ (fun j : Fin 8 ↦ 1 - v j),
    Fin.prod_univ_succ (fun j : Fin 8 ↦ 1 + v j),
    Fin.sum_univ_succ (fun j : Fin 8 ↦ v j + (v j)⁻¹)]
  simp only [rescaledU_zero, rescaledU_succ]
  have hprod1 : ∏ j : Fin 7, (h₁Half - h₁Half * v j.succ) =
      h₁Half ^ 7 * ∏ j : Fin 7, (1 - v j.succ) := by
    simp_rw [show ∀ j : Fin 7, h₁Half - h₁Half * v j.succ = h₁Half * (1 - v j.succ) from
      fun _ ↦ by ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hprod2 : ∏ j : Fin 7, (h₁Half + h₁Half * v j.succ) =
      h₁Half ^ 7 * ∏ j : Fin 7, (1 + v j.succ) := by
    simp_rw [show ∀ j : Fin 7, h₁Half + h₁Half * v j.succ = h₁Half * (1 + v j.succ) from
      fun _ ↦ by ring, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hden1 : 2 * h₁Half ^ 7 * (qHalf * h₁Half * x - h₁Half) *
      (qHalf * h₁Half * x - qHalf ^ 2 * h₁Half) =
      qHalf ^ 2 * h₁Half ^ 9 * (2 * (x - qHalf⁻¹) * (x - qHalf)) := by
    simp only [inv_eq_one_div]; field_simp [hq]
  have hden2 : 2 * h₁Half ^ 7 * (qHalf * h₁Half * x + h₁Half) *
      (qHalf * h₁Half * x + qHalf ^ 2 * h₁Half) =
      qHalf ^ 2 * h₁Half ^ 9 * (2 * (x + qHalf⁻¹) * (x + qHalf)) := by
    simp only [inv_eq_one_div]; field_simp [hq]
  have hsum : ∑ j : Fin 7, (h₁Half * v j.succ / h₁Half ^ 2 + 1 / (h₁Half * v j.succ)) =
      (∑ j : Fin 7, (v j.succ + (v j.succ)⁻¹)) / h₁Half := by
    rw [show (∑ j : Fin 7, (h₁Half * v j.succ / h₁Half ^ 2 + 1 / (h₁Half * v j.succ))) =
      ∑ j : Fin 7, (v j.succ + (v j.succ)⁻¹) * h₁Half⁻¹ from
      Finset.sum_congr rfl fun j _ ↦ by simp only [inv_eq_one_div]; field_simp [hh₁, hv j.succ],
      ← Finset.sum_mul, ← div_eq_mul_inv]
  have hv0 : v 0 ≠ 0 := hv 0
  have hxm1' : x * qHalf - 1 ≠ 0 := fun h ↦ hxm1 (mul_right_cancel₀ hq
    (by rw [sub_mul, inv_mul_cancel₀ hq, zero_mul]; exact h))
  have hxp1' : x * qHalf + 1 ≠ 0 := fun h ↦ hxp1 (mul_right_cancel₀ hq
    (by rw [add_mul, inv_mul_cancel₀ hq, zero_mul]; exact h))
  rw [hprod1, hprod2, hden1, hden2, hsum]; simp only [inv_eq_one_div, div_pow]
  field_simp [hTwo, hq, hh₁, hx, hxm2, hxp2, hxm1', hxp1', hv0]

/-- Operator-level equivalence identifying the degenerated $q$-$P(E_8^{(1)})$ operator acting on
$\tilde{y}(w) = u(w / (q^{1/2} h_1^{1/2}))$ at $z = q^{1/2} h_1^{1/2} x$ with `RvD.rvdAlgOp`. -/
theorem degenerated_e8_eq_rvdAlgOp {qHalf h₁Half vProdHalf x : K} {v : Fin 8 → K}
    (hTwo : (2 : K) ≠ 0) (hq : qHalf ≠ 0) (hh₁ : h₁Half ≠ 0) (hx : x ≠ 0)
    (hx1 : x ^ 2 - 1 ≠ 0) (hxq1 : x ^ 2 - qHalf ^ 2 ≠ 0)
    (hxq2 : qHalf ^ 2 * x ^ 2 - 1 ≠ 0) (hv : ∀ j : Fin 8, v j ≠ 0) (u : K → K) :
    let z : K := qHalf * h₁Half * x
    let yTilde : K → K := fun w ↦ u (w / (qHalf * h₁Half))
    coeffBMinus (qHalf ^ 2) (h₁Half ^ 2) (rescaledU qHalf h₁Half v) z * yTilde (z / qHalf ^ 2) +
      coeffBPlus (qHalf ^ 2) (h₁Half ^ 2) (rescaledU qHalf h₁Half v) z * yTilde (qHalf ^ 2 * z) +
      coeffBZero (qHalf ^ 2) (h₁Half ^ 2) qHalf h₁Half (h₁Half ^ 4 * vProdHalf / qHalf)
        (rescaledU qHalf h₁Half v) z * yTilde z = RvD.rvdAlgOp qHalf v vProdHalf u x := by
  intro z yTilde
  have hxm1 : x - qHalf⁻¹ ≠ 0 := fun h ↦ hxq2 (by
    have h' := mul_eq_zero_of_right qHalf h
    rw [mul_sub, mul_inv_cancel₀ hq] at h'; linear_combination (qHalf * x + 1) * h')
  have hxp1 : x + qHalf⁻¹ ≠ 0 := fun h ↦ hxq2 (by
    have h' := mul_eq_zero_of_right qHalf h
    rw [mul_add, mul_inv_cancel₀ hq] at h'; linear_combination (qHalf * x - 1) * h')
  have hxm2 : x - qHalf ≠ 0 := fun h ↦ hxq1 (by linear_combination (x + qHalf) * h)
  have hxp2 : x + qHalf ≠ 0 := fun h ↦ hxq1 (by linear_combination (x - qHalf) * h)
  have hyMinus : yTilde (z / qHalf ^ 2) = u (x / qHalf ^ 2) := by
    dsimp only [yTilde, z]; congr 1; field_simp [hq, hh₁]
  have hyPlus : yTilde (qHalf ^ 2 * z) = u (qHalf ^ 2 * x) := by
    dsimp only [yTilde, z]; congr 1; field_simp [hq, hh₁]
  have hyZero : yTilde z = u x := by dsimp only [yTilde, z]; congr 1; field_simp [hq, hh₁]
  rw [hyMinus, hyPlus, hyZero]; dsimp only [z]
  rw [coeffBMinus_rescaled_eq_rvdAlgCoeffMinus hq hh₁ hx hx1 hxq1,
    coeffBPlus_rescaled_eq_rvdAlgCoeffPlus hq hh₁ hx hx1 hxq2,
    coeffBZero_rescaled_eq_rvdAlgCoeffZero hTwo hq hh₁ hx hxm1 hxm2 hxp1 hxp2 hv, RvD.rvdAlgOp_def]

end Field

/-- Equivalence over `ℂ` between the degenerated $q$-$P(E_8^{(1)})$ eigenvalue equation and the
eigenvalue equation of the firstly degenerated Ruijsenaars–van Diejen operator `RvD.rvdOp`. -/
theorem degenerated_e8_eigen_iff_rvdOp_eigen
    {aMinus h₁Half ζ E : ℂ} {hTilde : Fin 8 → ℂ} (u : ℂ → ℂ) (hh₁ : h₁Half ≠ 0)
    (hx1 : Complex.exp (2 * Real.pi * Complex.I * ζ) ^ 2 - 1 ≠ 0)
    (hxq1 : Complex.exp (2 * Real.pi * Complex.I * ζ) ^ 2 -
      Complex.exp (-Real.pi * aMinus) ^ 2 ≠ 0)
    (hxq2 : Complex.exp (-Real.pi * aMinus) ^ 2 *
      Complex.exp (2 * Real.pi * Complex.I * ζ) ^ 2 - 1 ≠ 0) :
    let qHalf : ℂ := Complex.exp (-Real.pi * aMinus)
    let v : Fin 8 → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n)
    let vProdHalf : ℂ := ∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n)
    let x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ζ); let z : ℂ := qHalf * h₁Half * x
    let yTilde : ℂ → ℂ := fun w ↦ u (w / (qHalf * h₁Half))
    coeffBMinus (qHalf ^ 2) (h₁Half ^ 2) (rescaledU qHalf h₁Half v) z * yTilde (z / qHalf ^ 2) +
      coeffBPlus (qHalf ^ 2) (h₁Half ^ 2) (rescaledU qHalf h₁Half v) z * yTilde (qHalf ^ 2 * z) +
      coeffBZero (qHalf ^ 2) (h₁Half ^ 2) qHalf h₁Half (h₁Half ^ 4 * vProdHalf / qHalf)
        (rescaledU qHalf h₁Half v) z * yTilde z = E * yTilde z ↔
      RvD.rvdOp aMinus hTilde (fun w ↦ u (Complex.exp (2 * Real.pi * Complex.I * w))) ζ =
        E * u (Complex.exp (2 * Real.pi * Complex.I * ζ)) := by
  intro qHalf v vProdHalf x z yTilde
  have hq : qHalf ≠ 0 := Complex.exp_ne_zero _
  have hop := degenerated_e8_eq_rvdAlgOp (qHalf := qHalf) (h₁Half := h₁Half)
    (vProdHalf := vProdHalf) (x := x) (v := v) two_ne_zero hq hh₁
    (Complex.exp_ne_zero _) hx1 hxq1 hxq2 (fun _ ↦ Complex.exp_ne_zero _) u
  have hy0 : yTilde z = u x := by dsimp only [yTilde, z]; congr 1; field_simp [hq, hh₁]
  dsimp only at hop; rw [hop, hy0]
  exact (RvD.rvdOp_eigen_iff_rvdAlgOp_eigen aMinus hTilde u ζ E).symm

/-- End-to-end degeneration limit over `ℂ`: under the exponential Ruijsenaars–van Diejen
parameterization, the rescaled Yamada $q$-$P(E_8^{(1)})$ operator $L_1 y(z)$ converges as
$\varepsilon \to 0$ along $\mathcal{N}_{\neq 0}(0)$ to `RvD.rvdOp` minus the accessory eigenvalue
shift. -/
theorem tendsto_l1E8_eq_rvdOp {aMinus h₁Half c₁ c₂ ζ : ℂ} {hTilde : Fin 8 → ℂ} (u : ℂ → ℂ) :
    let qHalf : ℂ := Complex.exp (-Real.pi * aMinus)
    let q : ℂ := qHalf ^ 2; let h₁ : ℂ := h₁Half ^ 2
    let v : Fin 8 → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n)
    let vProdHalf : ℂ := ∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n)
    let uParam : Fin 8 → ℂ := rescaledU qHalf h₁Half v; let h₂ : ℂ := h₁Half ^ 2 * vProdHalf
    let x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ζ); let z : ℂ := qHalf * h₁Half * x
    let yTilde : ℂ → ℂ := fun w ↦ u (w / (qHalf * h₁Half))
    let y : ℂ → ℂ := fun w ↦ ((w - q * uParam 0) * (uParam 0 * w - h₁) / w) * yTilde w
    h₁Half ≠ 0 → c₁ - c₂ ≠ 0 → h₁ - h₂ ≠ 0 →
      h₁ - uParam 0 ^ 2 ≠ 0 → h₂ - uParam 0 ^ 2 ≠ 0 → uParam 0 ^ 2 + h₂ ≠ 0 →
      x ^ 2 - 1 ≠ 0 → x ^ 2 - qHalf ^ 2 ≠ 0 → qHalf ^ 2 * x ^ 2 - 1 ≠ 0 →
      z - uParam 0 ≠ 0 → z - q * uParam 0 ≠ 0 →
      uParam 0 * z - h₁ ≠ 0 → uParam 0 * z - q * h₁ ≠ 0 →
      uParam 0 * z - q * h₂ ≠ 0 → h₂ * z - h₁ * uParam 0 ≠ 0 →
      Tendsto (fun ε : ℂ ↦ (-q / (h₁ * uParam 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
        l1Eval q h₁ h₂ uParam (fMap h₁ (uParam 0 + ε * c₁)) (gMap h₂ (uParam 0 + ε * c₂)) y z)
        (𝓝[≠] (0 : ℂ))
        (𝓝 (RvD.rvdOp aMinus hTilde (fun w ↦ u (Complex.exp (2 * Real.pi * Complex.I * w))) ζ -
          (coeffC0 q h₁ h₂ uParam * (c₂ / (c₁ - c₂)) + (q / h₁) * constC q h₁ h₂ uParam) *
            u x)) := by
  intro qHalf q h₁ v vProdHalf uParam h₂ x z yTilde y
    hh₁ hc hh₁₂ hh₁u₀ hh₂u₀ hu₀h₂ hx1 hxq1 hxq2 hzu₀ hzqu₀ hu₀zh₁ hu₀zqh₁ hu₀zqh₂ hh₂zh₁u₀
  have hqHalf : qHalf ≠ 0 := Complex.exp_ne_zero _
  have hq_ne : q ≠ 0 := pow_ne_zero 2 hqHalf
  have hh₁_ne : h₁ ≠ 0 := pow_ne_zero 2 hh₁
  have hv_ne : ∀ j : Fin 8, v j ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hvProd_ne : vProdHalf ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _
  have hh₂_ne : h₂ ≠ 0 := mul_ne_zero hh₁_ne hvProd_ne
  have hu_ne : ∀ i : Fin 8, uParam i ≠ 0 := Fin.cases
    (by simp only [uParam, rescaledU_zero]; exact div_ne_zero (mul_ne_zero hh₁ (hv_ne 0)) hq_ne)
    (fun j ↦ by simp only [uParam, rescaledU_succ]; exact mul_ne_zero hh₁ (hv_ne j.succ))
  have hvProd_sq : vProdHalf ^ 2 = ∏ n : Fin 8, v n := by
    dsimp only [vProdHalf, v]; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [sq, ← Complex.exp_add]; congr 1; ring
  have hRel : h₁ ^ 2 * h₂ ^ 2 = q * ∏ i : Fin 8, uParam i := by
    rw [Fin.prod_univ_succ uParam]; simp only [uParam, rescaledU_zero, rescaledU_succ]
    have hp7 : ∏ i : Fin 7, (h₁Half * v i.succ) = h₁Half ^ 7 * ∏ i : Fin 7, v i.succ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hv8 : v 0 * ∏ i : Fin 7, v i.succ = vProdHalf ^ 2 := by
      rw [hvProd_sq, Fin.prod_univ_succ v]
    dsimp only [q, h₁, h₂]; rw [hp7, show (h₁Half ^ 2) ^ 2 * (h₁Half ^ 2 * vProdHalf) ^ 2 =
      h₁Half ^ 8 * vProdHalf ^ 2 by ring, ← hv8]
    field_simp [hqHalf]
  have hProd : h₁ * h₂ = qHalf * (h₁Half ^ 4 * vProdHalf / qHalf) := by
    dsimp only [h₁, h₂]; field_simp [hqHalf]
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hz_ne : z ≠ 0 := mul_ne_zero (mul_ne_zero hqHalf hh₁) hx
  have hzqh₁ : z ^ 2 - q * h₁ ≠ 0 := by
    rw [show z ^ 2 - q * h₁ = qHalf ^ 2 * h₁Half ^ 2 * (x ^ 2 - 1) by dsimp [z, q, h₁]; ring]
    exact mul_ne_zero (mul_ne_zero hq_ne hh₁_ne) hx1
  have hzq₂h₁ : z ^ 2 - q ^ 2 * h₁ ≠ 0 := by
    rw [show z ^ 2 - q ^ 2 * h₁ = qHalf ^ 2 * h₁Half ^ 2 * (x ^ 2 - qHalf ^ 2) by
      dsimp [z, q, h₁]; ring]
    exact mul_ne_zero (mul_ne_zero hq_ne hh₁_ne) hxq1
  have hzh₁ : z ^ 2 - h₁ ≠ 0 := by
    rw [show z ^ 2 - h₁ = h₁Half ^ 2 * (qHalf ^ 2 * x ^ 2 - 1) by dsimp [z, h₁]; ring]
    exact mul_ne_zero hh₁_ne hxq2
  have hlim := tendsto_l1E8_rescaled_eq_degenerated_rvd yTilde two_ne_zero rfl rfl
    hq_ne hh₁_ne hh₂_ne hu_ne hRel hProd hc hh₁₂ hh₁u₀ hh₂u₀ hu₀h₂
    hz_ne hzqh₁ hzq₂h₁ hzh₁ hzu₀ hzqu₀ hu₀zh₁ hu₀zqh₁ hu₀zqh₂ hh₂zh₁u₀
  have hop := degenerated_e8_eq_rvdAlgOp (qHalf := qHalf) (h₁Half := h₁Half)
    (vProdHalf := vProdHalf) (x := x) (v := v) two_ne_zero hqHalf hh₁ hx hx1 hxq1 hxq2 hv_ne u
  have hy0 : yTilde z = u x := by dsimp only [yTilde, z]; congr 1; field_simp [hqHalf, hh₁]
  dsimp only at hlim hop
  have hrhs : coeffBMinus q h₁ uParam z * yTilde (z / q) +
      coeffBPlus q h₁ uParam z * yTilde (q * z) +
      (coeffBZero q h₁ qHalf h₁Half (h₁Half ^ 4 * vProdHalf / qHalf) uParam z -
        (coeffC0 q h₁ h₂ uParam * (c₂ / (c₁ - c₂)) + (q / h₁) * constC q h₁ h₂ uParam)) *
        yTilde z =
      RvD.rvdOp aMinus hTilde (fun w ↦ u (Complex.exp (2 * Real.pi * Complex.I * w))) ζ -
        (coeffC0 q h₁ h₂ uParam * (c₂ / (c₁ - c₂)) + (q / h₁) * constC q h₁ h₂ uParam) * u x := by
    rw [RvD.rvdOp_eq_rvdAlgOp]; dsimp only [q, h₁, uParam] at hop ⊢
    linear_combination hop -
      (coeffC0 (qHalf ^ 2) (h₁Half ^ 2) h₂ (rescaledU qHalf h₁Half v) * (c₂ / (c₁ - c₂)) +
        (qHalf ^ 2 / h₁Half ^ 2) * constC (qHalf ^ 2) (h₁Half ^ 2) h₂ (rescaledU qHalf h₁Half v)) *
        hy0
  rwa [hrhs] at hlim

end RescalingBridge

/-! ### Intended-domain non-vacuity and erratum counterexample -/

/-- Explicit rational 8-tuple of distinct nonzero parameters satisfying
$4^2 \cdot 9^2 = (1/4) \prod_{i=0}^{7} u_i$. -/
def witnessU : Fin 8 → ℚ := ![1, -1, 3, -3, 4, -4, 6, -6]

/-- Explicit formula for `witnessU`. -/
theorem witnessU_def : witnessU = ![1, -1, 3, -3, 4, -4, 6, -6] := (rfl)

private lemma witnessU_inj : Function.Injective witnessU := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [witnessU_def] <;> norm_num at hij

private lemma witnessU_ne_zero : ∀ i : Fin 8, witnessU i ≠ 0 := by
  intro i; fin_cases i <;> simp [witnessU_def]

private lemma witness_rel : (4 : ℚ) ^ 2 * 9 ^ 2 = (1 / 4 : ℚ) * ∏ i : Fin 8, witnessU i := by
  simp [Fin.prod_univ_eight, witnessU_def]; norm_num

private lemma witness_tendsto_at {z : ℚ} (hz : z = 5 ∨ z = 7) (yTilde : ℚ → ℚ) :
    let y : ℚ → ℚ := fun w ↦ ((w - (1 / 4) * witnessU 0) * (witnessU 0 * w - 4) / w) * yTilde w
    Tendsto (fun ε : ℚ ↦ (-(1 / 4 : ℚ) / (4 * witnessU 0 * z ^ 2 * (z ^ 2 - (1 / 4) * 4))) *
      l1Eval (1 / 4) 4 9 witnessU (fMap 4 (witnessU 0 + ε * 1))
        (gMap 9 (witnessU 0 + ε * 0)) y z) (𝓝[≠] (0 : ℚ))
      (𝓝 (coeffBMinus (1 / 4) 4 witnessU z * yTilde (z / (1 / 4)) +
        coeffBPlus (1 / 4) 4 witnessU z * yTilde ((1 / 4) * z) +
        (coeffBZero (1 / 4) 4 (1 / 2) 2 72 witnessU z -
          (coeffC0 (1 / 4) 4 9 witnessU * ((0 : ℚ) / (1 - 0)) +
            ((1 / 4 : ℚ) / 4) * constC (1 / 4) 4 9 witnessU)) * yTilde z)) := by
  rcases hz with rfl | rfl <;>
    exact tendsto_l1E8_rescaled_eq_degenerated_rvd yTilde
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witnessU_ne_zero witness_rel (by norm_num) (by norm_num) (by norm_num)
      (by simp [witnessU_def]; norm_num) (by simp [witnessU_def]; norm_num)
      (by simp [witnessU_def]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [witnessU_def]; norm_num) (by simp [witnessU_def]; norm_num)
      (by simp [witnessU_def]; norm_num) (by simp [witnessU_def]; norm_num)
      (by simp [witnessU_def]; norm_num) (by simp [witnessU_def]; norm_num)

/-- Intended-domain non-vacuity witness for `tendsto_l1E8_rescaled_eq_degenerated_rvd` over
$\mathbb{Q}$, with eight distinct nonzero parameters `witnessU`. -/
theorem thm31_nonvacuity_witness (yTilde : ℚ → ℚ) :
    let q : ℚ := 1 / 4; let h₁ : ℚ := 4; let h₂ : ℚ := 9
    let qHalf : ℚ := 1 / 2; let h₁Half : ℚ := 2; let uProdHalf : ℚ := 72
    let c₁ : ℚ := 1; let c₂ : ℚ := 0; let z : ℚ := 5
    let y : ℚ → ℚ := fun w ↦ ((w - q * witnessU 0) * (witnessU 0 * w - h₁) / w) * yTilde w
    Function.Injective witnessU ∧ (∀ i : Fin 8, witnessU i ≠ 0) ∧
      h₁ ^ 2 * h₂ ^ 2 = q * ∏ i : Fin 8, witnessU i ∧ h₁ * h₂ = qHalf * uProdHalf ∧
      Tendsto (fun ε : ℚ ↦ (-q / (h₁ * witnessU 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
        l1Eval q h₁ h₂ witnessU (fMap h₁ (witnessU 0 + ε * c₁))
          (gMap h₂ (witnessU 0 + ε * c₂)) y z) (𝓝[≠] (0 : ℚ))
        (𝓝 (coeffBMinus q h₁ witnessU z * yTilde (z / q) +
          coeffBPlus q h₁ witnessU z * yTilde (q * z) +
          (coeffBZero q h₁ qHalf h₁Half uProdHalf witnessU z -
            (coeffC0 q h₁ h₂ witnessU * (c₂ / (c₁ - c₂)) +
              (q / h₁) * constC q h₁ h₂ witnessU)) * yTilde z)) :=
  ⟨witnessU_inj, witnessU_ne_zero, witness_rel, by norm_num, witness_tendsto_at (Or.inl rfl) yTilde⟩

/-- Counterexample showing that `coeffBZeroPaper` (which has denominator $2 h_1^{1/2}$ instead of
$2 h_1^{7/2}$ in its second fractional term) differs from `coeffBZero` by a non-constant rational
function of $z$ on genuine non-degenerate parameters satisfying all standing hypotheses. -/
theorem erratum_thm31_BZeroPaper_not_const_diff :
    ∃ (q h₁ h₂ qHalf h₁Half uProdHalf : ℚ) (u : Fin 8 → ℚ) (c₁ c₂ z₁ z₂ : ℚ),
      q = 1 / 4 ∧ h₁ = 4 ∧ h₁Half = 2 ∧ q = qHalf ^ 2 ∧ h₁ = h₁Half ^ 2 ∧
      q ≠ 0 ∧ h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ Function.Injective u ∧ (∀ i : Fin 8, u i ≠ 0) ∧
      h₁ ^ 2 * h₂ ^ 2 = q * ∏ i : Fin 8, u i ∧ h₁ * h₂ = qHalf * uProdHalf ∧
      c₁ ≠ c₂ ∧ h₁ ≠ h₂ ∧ h₁ ≠ u 0 ^ 2 ∧ h₂ ≠ u 0 ^ 2 ∧ u 0 ^ 2 + h₂ ≠ 0 ∧
      coeffBZeroPaper q h₁ qHalf h₁Half uProdHalf u z₁ -
        coeffBZero q h₁ qHalf h₁Half uProdHalf u z₁ ≠
      coeffBZeroPaper q h₁ qHalf h₁Half uProdHalf u z₂ -
        coeffBZero q h₁ qHalf h₁Half uProdHalf u z₂ := by
  refine ⟨1 / 4, 4, 9, 1 / 2, 2, 72, witnessU, 1, 0, 5, 7,
    rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    witnessU_inj, witnessU_ne_zero, witness_rel, by norm_num,
    by norm_num, by norm_num, by simp [witnessU_def], by simp [witnessU_def],
    by simp [witnessU_def]; norm_num, ?_⟩
  simp only [coeffBZeroPaper_def, coeffBZero_def, Fin.prod_univ_seven, witnessU_def]; norm_num

/-- Consequently, no constant $C_0' \in \mathbb{Q}$ independent of $z$ makes `coeffBZeroPaper`
agree with the $\varepsilon \to 0$ limit of the rescaled $L_1$ operator at both $z = 5$ and
$z = 7$ on the same non-degenerate rational parameter tuple. -/
theorem erratum_thm31_BZeroPaper_no_const_C0' :
    let q : ℚ := 1 / 4; let h₁ : ℚ := 4; let h₂ : ℚ := 9
    let qHalf : ℚ := 1 / 2; let h₁Half : ℚ := 2; let uProdHalf : ℚ := 72
    let c₁ : ℚ := 1; let c₂ : ℚ := 0; let yTilde : ℚ → ℚ := fun _ ↦ 1
    let y : ℚ → ℚ := fun w ↦ ((w - q * witnessU 0) * (witnessU 0 * w - h₁) / w) * yTilde w
    ¬∃ C₀' : ℚ, ∀ z ∈ ({5, 7} : Set ℚ),
      Tendsto (fun ε : ℚ ↦ (-q / (h₁ * witnessU 0 * z ^ 2 * (z ^ 2 - q * h₁))) *
        l1Eval q h₁ h₂ witnessU (fMap h₁ (witnessU 0 + ε * c₁))
          (gMap h₂ (witnessU 0 + ε * c₂)) y z) (𝓝[≠] (0 : ℚ))
        (𝓝 (coeffBMinus q h₁ witnessU z * yTilde (z / q) +
          coeffBPlus q h₁ witnessU z * yTilde (q * z) +
          (coeffBZeroPaper q h₁ qHalf h₁Half uProdHalf witnessU z -
            (coeffC0 q h₁ h₂ witnessU * (c₂ / (c₁ - c₂)) + C₀')) * yTilde z)) := by
  intro q h₁ h₂ qHalf h₁Half uProdHalf c₁ c₂ yTilde y ⟨C₀', hC⟩
  have heq5 := tendsto_nhds_unique (hC 5 (by simp)) (witness_tendsto_at (Or.inl rfl) yTilde)
  have heq7 := tendsto_nhds_unique (hC 7 (by simp)) (witness_tendsto_at (Or.inr rfl) yTilde)
  have hdiff5 : coeffBZeroPaper q h₁ qHalf h₁Half uProdHalf witnessU 5 -
      coeffBZero q h₁ qHalf h₁Half uProdHalf witnessU 5 =
      C₀' - (q / h₁) * constC q h₁ h₂ witnessU := by
    simp only [yTilde, mul_one] at heq5; linear_combination heq5
  have hdiff7 : coeffBZeroPaper q h₁ qHalf h₁Half uProdHalf witnessU 7 -
      coeffBZero q h₁ qHalf h₁Half uProdHalf witnessU 7 =
      C₀' - (q / h₁) * constC q h₁ h₂ witnessU := by
    simp only [yTilde, mul_one] at heq7; linear_combination heq7
  have hcontra := hdiff5.trans hdiff7.symm
  simp only [coeffBZeroPaper_def, coeffBZero_def, Fin.prod_univ_seven, witnessU_def, q, h₁, qHalf,
    h₁Half, uProdHalf] at hcontra
  norm_num at hcontra

end Papers.arxiv_2110_13860.E8
