module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanwen Luo, Xu Xu, "Combinatorial Calabi
   flows on surfaces with boundary", arXiv:2110.01142, https://arxiv.org/abs/2110.01142, DOI:
   https://doi.org/10.1007/s00526-022-02194-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic Right-Angled Hexagons and Single-Hexagon Angle-Variation Jacobian

Hyperbolic right-angled hexagon cosine law, dual cosine law, monotone boundary-arc blowup as an
adjacent interior edge length tends to $0^+$, $C^\infty$ regularity under Guo's vertex scaling,
exact first-order variation matrix
$J_{\mathrm{hex}}(u) = (\partial \theta_a / \partial u_b)_{3 \times 3}$, and strict negative
definiteness of $J_{\mathrm{hex}}(u)$.

## Main declarations

- `Papers.arxiv_2110_01142.hexGramDet`, `Papers.arxiv_2110_01142.hexCosArc`,
  `Papers.arxiv_2110_01142.hexArc`, `Papers.arxiv_2110_01142.hexCosArc_hexCosArc`: hyperbolic
  right-angled hexagon cosine law, dual cosine law, and positive boundary arc lengths
  $\theta_k > 0$.
- `Papers.arxiv_2110_01142.inv_sqrt_lt_hexCosArc_next`,
  `Papers.arxiv_2110_01142.lt_hexArc_of_cosh_lt_next`: uniform blowup
  $\theta_k \to +\infty$ as $l_{\mathrm{next}(k)} \to 0^+$.
- `Papers.arxiv_2110_01142.IsHexAdmissible`, `Papers.arxiv_2110_01142.hexCoshLen`,
  `Papers.arxiv_2110_01142.hexScaledArc`, `Papers.arxiv_2110_01142.hexJacobian`: vertex-scaled
  hexagon arc lengths $\theta_k(u)$, $C^\infty$ smoothness (`contDiffOn_hexScaledArc`,
  `contDiffOn_hexJacobian`), and exact Fréchet derivative (`hasFDerivAt_hexScaledArc`).
- `Papers.arxiv_2110_01142.hexJacobian_isSymm`,
  `Papers.arxiv_2110_01142.neg_hexJacobian_posDef`: symmetry and strict negative definiteness of
  the single-hexagon Jacobian.

## Source correspondence

Read against `main.tex` (`arXiv:2110.01142`):
- Section 1.1 (`main.tex:132-137`): right-angled hexagon geometry from red edge lengths.
- Section 1.2, Theorem `\label{negative definiteness of Laplacian}` (`main.tex:228`):
  `hexJacobian_isSymm`, `neg_hexJacobian_posDef`.
- Section 2.2, Lemma `\label{proper}` (`main.tex:444-456`, equation
  `(\ref{theta tends infinity uniformly})`): `inv_sqrt_lt_hexCosArc_next`,
  `lt_hexArc_of_cosh_lt_next`.

## Formalization Notes

None in this module.
-/

public section

open Set
open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2110_01142

open DiscreteConformal

/-! ### 1. Hyperbolic Right-Angled Hexagon Cosine Law, Dual Cosine Law & Monotone Blowup -/

/-- Hyperbolic right-angled hexagon Gram determinant
$G_{\mathrm{hex}}(c) = c_0^2 + c_1^2 + c_2^2 + 2 c_0 c_1 c_2 - 1$, where $c_k = \cosh l_k > 1$. -/
def hexGramDet (c : Fin 3 → ℝ) : ℝ :=
  c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + 2 * c 0 * c 1 * c 2 - 1

lemma hexGramDet_def (c : Fin 3 → ℝ) :
    hexGramDet c = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + 2 * c 0 * c 1 * c 2 - 1 := by rfl

@[simp, grind =] lemma hexGramDet_perm (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ) :
    hexGramDet (c ∘ σ) = hexGramDet c := by
  have h1 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h2 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h3 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  simp only [hexGramDet_def, Function.comp_apply]
  obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨σ 0, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, σ 1 = b := ⟨σ 1, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, σ 2 = d := ⟨σ 2, rfl⟩
  simp only [ha, hb, hd] at h1 h2 h3 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all <;> ring

lemma four_lt_hexGramDet {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) : 4 < hexGramDet c := by
  have h0 : 0 < c 0 - 1 := by linarith [hc 0]
  have h1 : 0 < c 1 - 1 := by linarith [hc 1]
  have h2 : 0 < c 2 - 1 := by linarith [hc 2]
  have hid : hexGramDet c = 4 + 4 * ((c 0 - 1) + (c 1 - 1) + (c 2 - 1)) +
      ((c 0 - 1) ^ 2 + (c 1 - 1) ^ 2 + (c 2 - 1) ^ 2 +
        2 * (c 0 - 1) * (c 1 - 1) + 2 * (c 1 - 1) * (c 2 - 1) + 2 * (c 2 - 1) * (c 0 - 1) +
        2 * (c 0 - 1) * (c 1 - 1) * (c 2 - 1)) := by
    simp only [hexGramDet_def]; ring
  linarith [show 0 < 4 * ((c 0 - 1) + (c 1 - 1) + (c 2 - 1)) +
      ((c 0 - 1) ^ 2 + (c 1 - 1) ^ 2 + (c 2 - 1) ^ 2 +
        2 * (c 0 - 1) * (c 1 - 1) + 2 * (c 1 - 1) * (c 2 - 1) + 2 * (c 2 - 1) * (c 0 - 1) +
        2 * (c 0 - 1) * (c 1 - 1) * (c 2 - 1)) by positivity]

lemma hexGramDet_pos {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) : 0 < hexGramDet c := by
  linarith [four_lt_hexGramDet hc]

/-- Hyperbolic cosine of the black boundary arc $\theta_k$ opposite red side $k$ in a
right-angled hexagon with red edge hyperbolic cosines $c_m = \cosh l_m > 1$:
$\cosh \theta_k = \frac{c_{\mathrm{next}(k)} c_{\mathrm{prev}(k)} + c_k}
{\sqrt{(c_{\mathrm{next}(k)}^2 - 1)(c_{\mathrm{prev}(k)}^2 - 1)}}$. -/
noncomputable def hexCosArc (c : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  (c (triNext k) * c (triPrev k) + c k) /
    Real.sqrt ((c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1))

lemma hexCosArc_def (c : Fin 3 → ℝ) (k : Fin 3) :
    hexCosArc c k = (c (triNext k) * c (triPrev k) + c k) /
      Real.sqrt ((c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1)) := by rfl

@[simp, grind =] lemma hexCosArc_perm (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ) (k : Fin 3) :
    hexCosArc (c ∘ σ) k = hexCosArc c (σ k) := by
  simp only [hexCosArc_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, mul_comm (c (σ (triPrev k))), mul_comm (c (σ (triPrev k)) ^ 2 - 1)]

lemma hexCosArc_sq_sub_one {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    hexCosArc c k ^ 2 - 1 =
      hexGramDet c / ((c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1)) := by
  have hi : 0 < c (triNext k) ^ 2 - 1 := by nlinarith [hc (triNext k)]
  have hj : 0 < c (triPrev k) ^ 2 - 1 := by nlinarith [hc (triPrev k)]
  have hprod : 0 < (c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1) := mul_pos hi hj
  rw [hexCosArc_def, div_pow, Real.sq_sqrt hprod.le, div_sub_one hprod.ne']
  congr 1
  fin_cases k <;>
    simp only [hexGramDet_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;>
    ring

lemma one_lt_hexCosArc {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    1 < hexCosArc c k := by
  have hi : 0 < c (triNext k) ^ 2 - 1 := by nlinarith [hc (triNext k)]
  have hj : 0 < c (triPrev k) ^ 2 - 1 := by nlinarith [hc (triPrev k)]
  have hden : 0 < Real.sqrt ((c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1)) :=
    Real.sqrt_pos.mpr (mul_pos hi hj)
  have hnum : 0 < c (triNext k) * c (triPrev k) + c k := by
    have := hc (triNext k); have := hc (triPrev k); have := hc k; positivity
  have hpos : 0 < hexCosArc c k := div_pos hnum hden
  have hsq : 1 < hexCosArc c k ^ 2 := by
    have h1 := hexCosArc_sq_sub_one hc k
    have h2 : 0 < hexGramDet c / ((c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1)) :=
      div_pos (hexGramDet_pos hc) (mul_pos hi hj)
    linarith
  nlinarith

/-- **Dual cosine law for hyperbolic right-angled hexagons** (Ratcliffe, Theorem 3.5.14):
applying `hexCosArc` to `hexCosArc c` recovers `c` identically. -/
theorem hexCosArc_hexCosArc {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    hexCosArc (hexCosArc c) k = c k := by
  set i := triNext k
  set j := triPrev k
  have hi : 0 < c i ^ 2 - 1 := by nlinarith [hc i]
  have hj : 0 < c j ^ 2 - 1 := by nlinarith [hc j]
  have hk : 0 < c k ^ 2 - 1 := by nlinarith [hc k]
  have hG : 0 < hexGramDet c := hexGramDet_pos hc
  have hsqG : 0 < Real.sqrt (hexGramDet c) := Real.sqrt_pos.mpr hG
  have hsqi : 0 < Real.sqrt (c i ^ 2 - 1) := Real.sqrt_pos.mpr hi
  have hsqj : 0 < Real.sqrt (c j ^ 2 - 1) := Real.sqrt_pos.mpr hj
  have hsqk : 0 < Real.sqrt (c k ^ 2 - 1) := Real.sqrt_pos.mpr hk
  have hsi_sq : Real.sqrt (c i ^ 2 - 1) ^ 2 = c i ^ 2 - 1 := Real.sq_sqrt hi.le
  have hsj_sq : Real.sqrt (c j ^ 2 - 1) ^ 2 = c j ^ 2 - 1 := Real.sq_sqrt hj.le
  have hsk_sq : Real.sqrt (c k ^ 2 - 1) ^ 2 = c k ^ 2 - 1 := Real.sq_sqrt hk.le
  have hG_sq : Real.sqrt (hexGramDet c) ^ 2 = hexGramDet c := Real.sq_sqrt hG.le
  have hCi_sq : hexCosArc c i ^ 2 - 1 = hexGramDet c / ((c j ^ 2 - 1) * (c k ^ 2 - 1)) := by
    have := hexCosArc_sq_sub_one hc i
    simpa only [i, j, triNext_triNext, triPrev_triNext, mul_comm (c k ^ 2 - 1)] using this
  have hCj_sq : hexCosArc c j ^ 2 - 1 = hexGramDet c / ((c k ^ 2 - 1) * (c i ^ 2 - 1)) := by
    have := hexCosArc_sq_sub_one hc j
    simpa only [i, j, triNext_triPrev, triPrev_triPrev, mul_comm (c i ^ 2 - 1)] using this
  have hden : Real.sqrt ((hexCosArc c i ^ 2 - 1) * (hexCosArc c j ^ 2 - 1)) =
      hexGramDet c / ((c k ^ 2 - 1) * Real.sqrt (c i ^ 2 - 1) * Real.sqrt (c j ^ 2 - 1)) := by
    rw [hCi_sq, hCj_sq,
      show (hexGramDet c / ((c j ^ 2 - 1) * (c k ^ 2 - 1))) *
          (hexGramDet c / ((c k ^ 2 - 1) * (c i ^ 2 - 1))) =
          (hexGramDet c /
            ((c k ^ 2 - 1) * Real.sqrt (c i ^ 2 - 1) * Real.sqrt (c j ^ 2 - 1))) ^ 2 by
        field_simp [hj.ne', hk.ne', hi.ne']
        rw [hsi_sq, hsj_sq]
        ring,
      Real.sqrt_sq (by positivity)]
  have hCi : hexCosArc c i =
      (c j * c k + c i) / (Real.sqrt (c j ^ 2 - 1) * Real.sqrt (c k ^ 2 - 1)) := by
    simp only [hexCosArc_def, i, j, triNext_triNext, triPrev_triNext, Real.sqrt_mul hj.le]
  have hCj : hexCosArc c j =
      (c k * c i + c j) / (Real.sqrt (c k ^ 2 - 1) * Real.sqrt (c i ^ 2 - 1)) := by
    simp only [hexCosArc_def, i, j, triNext_triPrev, triPrev_triPrev, Real.sqrt_mul hk.le]
  have hCk : hexCosArc c k =
      (c i * c j + c k) / (Real.sqrt (c i ^ 2 - 1) * Real.sqrt (c j ^ 2 - 1)) := by
    simp only [hexCosArc_def, i, j, Real.sqrt_mul hi.le]
  rw [hexCosArc_def]
  change (hexCosArc c i * hexCosArc c j + hexCosArc c k) /
    Real.sqrt ((hexCosArc c i ^ 2 - 1) * (hexCosArc c j ^ 2 - 1)) = c k
  rw [hden, hCi, hCj, hCk]
  have hG_ijk : hexGramDet c = c i ^ 2 + c j ^ 2 + c k ^ 2 + 2 * c i * c j * c k - 1 := by
    fin_cases k <;> simp only [hexGramDet_def, i, j, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
  field_simp [hsqi.ne', hsqj.ne', hsqk.ne', hk.ne', hG.ne']
  rw [hsk_sq, hG_ijk]
  ring

/-- Length $\theta_k = \mathrm{arcosh}(\cosh \theta_k) > 0$ of the black boundary arc opposite
red side $k$ in a hyperbolic right-angled hexagon. -/
noncomputable def hexArc (c : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  Real.arcosh (hexCosArc c k)

lemma hexArc_def (c : Fin 3 → ℝ) (k : Fin 3) : hexArc c k = Real.arcosh (hexCosArc c k) := by rfl

lemma hexArc_pos {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) : 0 < hexArc c k :=
  Real.arcosh_pos (one_lt_hexCosArc hc k)

@[simp, grind =] lemma hexArc_perm (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ) (k : Fin 3) :
    hexArc (c ∘ σ) k = hexArc c (σ k) := by
  simp only [hexArc_def, hexCosArc_perm]

lemma cosh_hexArc {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    Real.cosh (hexArc c k) = hexCosArc c k :=
  Real.cosh_arcosh (one_lt_hexCosArc hc k).le

lemma sinh_hexArc {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    Real.sinh (hexArc c k) =
      Real.sqrt (hexGramDet c) / Real.sqrt ((c (triNext k) ^ 2 - 1) * (c (triPrev k) ^ 2 - 1)) := by
  have hi : 0 < c (triNext k) ^ 2 - 1 := by nlinarith [hc (triNext k)]
  have hj : 0 < c (triPrev k) ^ 2 - 1 := by nlinarith [hc (triPrev k)]
  rw [hexArc_def, Real.sinh_arcosh (one_lt_hexCosArc hc k).le, hexCosArc_sq_sub_one hc k,
    Real.sqrt_div (hexGramDet_pos hc).le]

/-- Monotone lower bound in the $\mathrm{next}(k)$ adjacent edge:
$\cosh \theta_k > \frac{c_{\mathrm{next}(k)}}{\sqrt{c_{\mathrm{next}(k)}^2 - 1}} >
\frac{1}{\sqrt{c_{\mathrm{next}(k)}^2 - 1}}$. -/
theorem inv_sqrt_lt_hexCosArc_next {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    1 / Real.sqrt (c (triNext k) ^ 2 - 1) < hexCosArc c k := by
  have hci := hc (triNext k)
  have hcj := hc (triPrev k)
  have hck := hc k
  have hi : 0 < c (triNext k) ^ 2 - 1 := by nlinarith
  have hj : 0 < c (triPrev k) ^ 2 - 1 := by nlinarith
  have hsi : 0 < Real.sqrt (c (triNext k) ^ 2 - 1) := Real.sqrt_pos.mpr hi
  have hsj : 0 < Real.sqrt (c (triPrev k) ^ 2 - 1) := Real.sqrt_pos.mpr hj
  have hsj_lt_cj : Real.sqrt (c (triPrev k) ^ 2 - 1) < c (triPrev k) := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  have hdiff : 0 < c (triNext k) * c (triPrev k) + c k - Real.sqrt (c (triPrev k) ^ 2 - 1) := by
    nlinarith
  rw [hexCosArc_def, Real.sqrt_mul hi.le, div_lt_div_iff₀ hsi (mul_pos hsi hsj)]
  nlinarith [mul_pos hdiff hsi]

/-- Symmetric monotone lower bound in the $\mathrm{prev}(k)$ adjacent edge:
$\cosh \theta_k > \frac{1}{\sqrt{c_{\mathrm{prev}(k)}^2 - 1}}$. -/
theorem inv_sqrt_lt_hexCosArc_prev {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3) :
    1 / Real.sqrt (c (triPrev k) ^ 2 - 1) < hexCosArc c k := by
  have hci := hc (triNext k)
  have hcj := hc (triPrev k)
  have hck := hc k
  have hi : 0 < c (triNext k) ^ 2 - 1 := by nlinarith
  have hj : 0 < c (triPrev k) ^ 2 - 1 := by nlinarith
  have hsi : 0 < Real.sqrt (c (triNext k) ^ 2 - 1) := Real.sqrt_pos.mpr hi
  have hsj : 0 < Real.sqrt (c (triPrev k) ^ 2 - 1) := Real.sqrt_pos.mpr hj
  have hsi_lt_ci : Real.sqrt (c (triNext k) ^ 2 - 1) < c (triNext k) := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  have hdiff : 0 < c (triNext k) * c (triPrev k) + c k - Real.sqrt (c (triNext k) ^ 2 - 1) := by
    nlinarith
  rw [hexCosArc_def, Real.sqrt_mul hi.le, div_lt_div_iff₀ hsj (mul_pos hsi hsj)]
  nlinarith [mul_pos hdiff hsj]

private lemma lt_hexArc_of_c_lt {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k m : Fin 3)
    (hinv : 1 / Real.sqrt (c m ^ 2 - 1) < hexCosArc c k) {M : ℝ} (hM : 0 < M)
    (hcm : c m < 1 + min 1 (1 / (3 * Real.cosh M ^ 2))) : M < hexArc c k := by
  have hm1 : 1 < c m := hc m
  have hmin1 : min 1 (1 / (3 * Real.cosh M ^ 2)) ≤ 1 := min_le_left _ _
  have hmin2 : min 1 (1 / (3 * Real.cosh M ^ 2)) ≤ 1 / (3 * Real.cosh M ^ 2) := min_le_right _ _
  have hcosh_pos : 0 < Real.cosh M := Real.cosh_pos M
  have hsq_lt : c m ^ 2 - 1 < 1 / Real.cosh M ^ 2 := by
    have hdiff : c m - 1 < 1 / (3 * Real.cosh M ^ 2) := by linarith
    have hsum : c m + 1 < 3 := by linarith
    calc c m ^ 2 - 1 = (c m - 1) * (c m + 1) := by ring
      _ < (1 / (3 * Real.cosh M ^ 2)) * 3 := by nlinarith
      _ = 1 / Real.cosh M ^ 2 := by field_simp
  have hsqrt_lt : Real.sqrt (c m ^ 2 - 1) < 1 / Real.cosh M := by
    rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]
    exact hsq_lt
  have hcosh_lt : Real.cosh M < hexCosArc c k := by
    have h1 : Real.cosh M < 1 / Real.sqrt (c m ^ 2 - 1) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by nlinarith))]
      rw [lt_div_iff₀ hcosh_pos] at hsqrt_lt
      linarith
    exact h1.trans hinv
  have harc_lt : Real.arcosh (Real.cosh M) < Real.arcosh (hexCosArc c k) :=
    (Real.arcosh_lt_arcosh (Real.cosh_pos M)
      (by linarith [Real.one_le_cosh M])).mpr hcosh_lt
  rwa [Real.arcosh_cosh hM.le] at harc_lt

/-- Uniform lower bound on `hexArc c k` when the adjacent cosine `c (triNext k)` approaches $1$:
if $c_{\mathrm{next}(k)} < 1 + \min(1, 1 / (3 \cosh^2 M))$ with $M > 0$, then $M < \theta_k$. -/
theorem lt_hexArc_of_cosh_lt_next {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3)
    {M : ℝ} (hM : 0 < M) (hcm : c (triNext k) < 1 + min 1 (1 / (3 * Real.cosh M ^ 2))) :
    M < hexArc c k :=
  lt_hexArc_of_c_lt hc k (triNext k) (inv_sqrt_lt_hexCosArc_next hc k) hM hcm

/-- Uniform lower bound on `hexArc c k` when the adjacent cosine `c (triPrev k)` approaches $1$:
if $c_{\mathrm{prev}(k)} < 1 + \min(1, 1 / (3 \cosh^2 M))$ with $M > 0$, then $M < \theta_k$. -/
theorem lt_hexArc_of_cosh_lt_prev {c : Fin 3 → ℝ} (hc : ∀ k, 1 < c k) (k : Fin 3)
    {M : ℝ} (hM : 0 < M) (hcm : c (triPrev k) < 1 + min 1 (1 / (3 * Real.cosh M ^ 2))) :
    M < hexArc c k :=
  lt_hexArc_of_c_lt hc k (triPrev k) (inv_sqrt_lt_hexCosArc_prev hc k) hM hcm

/-! ### 2. Vertex-Scaled Hexagon Arc Lengths and Exact Jacobian -/

/-- Single-hexagon admissibility for vertex scaling `u : Fin 3 → ℝ` on background red lengths
`l₀ : Fin 3 → ℝ`: each scaled half-edge $\cosh(l_k/2) = e^{u_{\mathrm{next}(k)} +
u_{\mathrm{prev}(k)}} \cosh(l_{0,k}/2)$ strictly exceeds $1$. -/
def IsHexAdmissible (l₀ u : Fin 3 → ℝ) : Prop :=
  ∀ k : Fin 3, 1 < Real.exp (u (triNext k) + u (triPrev k)) * Real.cosh (l₀ k / 2)

lemma isHexAdmissible_def (l₀ u : Fin 3 → ℝ) :
    IsHexAdmissible l₀ u =
      ∀ k : Fin 3, 1 < Real.exp (u (triNext k) + u (triPrev k)) * Real.cosh (l₀ k / 2) := by rfl

@[simp, grind =] lemma isHexAdmissible_perm (σ : Equiv.Perm (Fin 3)) (l₀ u : Fin 3 → ℝ) :
    IsHexAdmissible (l₀ ∘ σ) (u ∘ σ) ↔ IsHexAdmissible l₀ u := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (σ.symm k)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hk
    rcases unordered_triNext_triPrev_perm σ (σ.symm k) with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · simp only [Equiv.apply_symm_apply] at hn hp
      rw [← hn, ← hp] at hk
      exact hk
    · simp only [Equiv.apply_symm_apply] at hn hp
      rw [← hn, ← hp, add_comm] at hk
      exact hk
  · have hk := h (σ k)
    simp only [Function.comp_apply] at hk ⊢
    rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [← hn, ← hp]; exact hk
    · rw [← hn, ← hp, add_comm]; exact hk

/-- The single-hexagon admissible domain $\{u \in \mathbb{R}^3 \mid \mathrm{IsHexAdmissible}\;
l_0\; u\}$ is open. -/
theorem isOpen_isHexAdmissible (l₀ : Fin 3 → ℝ) :
    IsOpen {u : Fin 3 → ℝ | IsHexAdmissible l₀ u} := by
  have heq : {u : Fin 3 → ℝ | IsHexAdmissible l₀ u} =
      ⋂ k : Fin 3, {u : Fin 3 → ℝ |
        1 < Real.exp (u (triNext k) + u (triPrev k)) * Real.cosh (l₀ k / 2)} := by
    ext u; simp [IsHexAdmissible]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const ?_
  fun_prop

/-- Hyperbolic cosine $\cosh l_k = 2 \cosh^2(l_k/2) - 1$ of the vertex-scaled red edge $k$. -/
noncomputable def hexCoshLen (l₀ u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  2 * (Real.exp (u (triNext k) + u (triPrev k)) * Real.cosh (l₀ k / 2)) ^ 2 - 1

lemma hexCoshLen_def (l₀ u : Fin 3 → ℝ) (k : Fin 3) :
    hexCoshLen l₀ u k =
      2 * (Real.exp (u (triNext k) + u (triPrev k)) * Real.cosh (l₀ k / 2)) ^ 2 - 1 := by rfl

@[simp, grind =] lemma hexCoshLen_perm (σ : Equiv.Perm (Fin 3)) (l₀ u : Fin 3 → ℝ) (k : Fin 3) :
    hexCoshLen (l₀ ∘ σ) (u ∘ σ) k = hexCoshLen l₀ u (σ k) := by
  simp only [hexCoshLen_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, add_comm]

lemma one_lt_hexCoshLen {l₀ u : Fin 3 → ℝ} (hu : IsHexAdmissible l₀ u) (k : Fin 3) :
    1 < hexCoshLen l₀ u k := by
  have hk := hu k
  simp only [hexCoshLen_def]; nlinarith

/-- Vertex-scaled black boundary arc length $\theta_k(u)$ opposite red side $k$. -/
noncomputable def hexScaledArc (l₀ u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  hexArc (hexCoshLen l₀ u) k

lemma hexScaledArc_def (l₀ u : Fin 3 → ℝ) (k : Fin 3) :
    hexScaledArc l₀ u k = hexArc (hexCoshLen l₀ u) k := by rfl

lemma hexScaledArc_pos {l₀ u : Fin 3 → ℝ} (hu : IsHexAdmissible l₀ u) (k : Fin 3) :
    0 < hexScaledArc l₀ u k :=
  hexArc_pos (one_lt_hexCoshLen hu) k

@[simp, grind =] lemma hexScaledArc_perm (σ : Equiv.Perm (Fin 3)) (l₀ u : Fin 3 → ℝ) (k : Fin 3) :
    hexScaledArc (l₀ ∘ σ) (u ∘ σ) k = hexScaledArc l₀ u (σ k) := by
  rw [hexScaledArc_def, hexScaledArc_def, ← hexArc_perm σ]
  congr 1; ext m; exact hexCoshLen_perm σ l₀ u m

private lemma contDiff_hexCoshLen (l₀ : Fin 3 → ℝ) (k : Fin 3) :
    ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ hexCoshLen l₀ u k) := by
  unfold hexCoshLen
  fun_prop

private lemma contDiffOn_hexGramDet_scaled (l₀ : Fin 3 → ℝ) :
    ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦ hexGramDet (hexCoshLen l₀ u))
      {u | IsHexAdmissible l₀ u} := by
  simp only [hexGramDet_def]
  have hc0 := (contDiff_hexCoshLen l₀ 0).contDiffOn (s := {u | IsHexAdmissible l₀ u})
  have hc1 := (contDiff_hexCoshLen l₀ 1).contDiffOn (s := {u | IsHexAdmissible l₀ u})
  have hc2 := (contDiff_hexCoshLen l₀ 2).contDiffOn (s := {u | IsHexAdmissible l₀ u})
  exact ((((hc0.pow 2).add (hc1.pow 2)).add (hc2.pow 2)).add
    (((contDiffOn_const (c := (2 : ℝ)).mul hc0).mul hc1).mul hc2)).sub
    (contDiffOn_const (c := (1 : ℝ)))

private lemma contDiffOn_hexCosArc_scaled (l₀ : Fin 3 → ℝ) (k : Fin 3) :
    ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦ hexCosArc (hexCoshLen l₀ u) k)
      {u | IsHexAdmissible l₀ u} := by
  simp only [hexCosArc_def]
  have hci := (contDiff_hexCoshLen l₀ (triNext k)).contDiffOn (s := {u | IsHexAdmissible l₀ u})
  have hcj := (contDiff_hexCoshLen l₀ (triPrev k)).contDiffOn (s := {u | IsHexAdmissible l₀ u})
  have hck := (contDiff_hexCoshLen l₀ k).contDiffOn (s := {u | IsHexAdmissible l₀ u})
  have hden : ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦
      Real.sqrt ((hexCoshLen l₀ u (triNext k) ^ 2 - 1) *
        (hexCoshLen l₀ u (triPrev k) ^ 2 - 1))) {u | IsHexAdmissible l₀ u} :=
    (((hci.pow 2).sub (contDiffOn_const (c := (1 : ℝ)))).mul
      ((hcj.pow 2).sub (contDiffOn_const (c := (1 : ℝ))))).sqrt fun u hu ↦ by
        have hi : 0 < hexCoshLen l₀ u (triNext k) ^ 2 - 1 := by
          nlinarith [one_lt_hexCoshLen hu (triNext k)]
        have hj : 0 < hexCoshLen l₀ u (triPrev k) ^ 2 - 1 := by
          nlinarith [one_lt_hexCoshLen hu (triPrev k)]
        exact mul_ne_zero hi.ne' hj.ne'
  refine ((hci.mul hcj).add hck).div hden fun u hu ↦ ?_
  have hi : 0 < hexCoshLen l₀ u (triNext k) ^ 2 - 1 := by
    nlinarith [one_lt_hexCoshLen hu (triNext k)]
  have hj : 0 < hexCoshLen l₀ u (triPrev k) ^ 2 - 1 := by
    nlinarith [one_lt_hexCoshLen hu (triPrev k)]
  exact (Real.sqrt_pos.mpr (mul_pos hi hj)).ne'

/-- Smoothness ($C^\infty$) of the vertex-scaled boundary arc length $\theta_k(u)$ on the open
admissible set `{u | IsHexAdmissible l₀ u}`. -/
theorem contDiffOn_hexScaledArc (l₀ : Fin 3 → ℝ) (k : Fin 3) :
    ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦ hexScaledArc l₀ u k) {u | IsHexAdmissible l₀ u} := by
  intro u hu
  have hcos := (contDiffOn_hexCosArc_scaled l₀ k u hu).contDiffAt
    ((isOpen_isHexAdmissible l₀).mem_nhds hu)
  have harc := Real.contDiffAt_arcosh (n := ⊤) (one_lt_hexCosArc (one_lt_hexCoshLen hu) k)
  exact (harc.comp u hcos).contDiffWithinAt

/-- Exact $3 \times 3$ angle-variation Jacobian matrix
$J_{\mathrm{hex}}(l_0, u)_{ab} = \frac{\partial \theta_a}{\partial u_b}$ of a vertex-scaled
hyperbolic right-angled hexagon. -/
noncomputable def hexJacobian (l₀ u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := hexCoshLen l₀ u
  let sqG := Real.sqrt (hexGramDet c)
  Matrix.of fun a b ↦
    if a = b then
      -(2 * (c (triPrev a) + c a * c (triNext a)) / ((c (triNext a) - 1) * sqG) +
        2 * (c (triNext a) + c a * c (triPrev a)) / ((c (triPrev a) - 1) * sqG))
    else
      -(2 * (c a + c b - c (triOther a b) + 1) / ((c (triOther a b) - 1) * sqG))

lemma hexJacobian_def (l₀ u : Fin 3 → ℝ) :
    hexJacobian l₀ u =
      let c := hexCoshLen l₀ u
      let sqG := Real.sqrt (hexGramDet c)
      Matrix.of fun a b ↦
        if a = b then
          -(2 * (c (triPrev a) + c a * c (triNext a)) / ((c (triNext a) - 1) * sqG) +
            2 * (c (triNext a) + c a * c (triPrev a)) / ((c (triPrev a) - 1) * sqG))
        else
          -(2 * (c a + c b - c (triOther a b) + 1) / ((c (triOther a b) - 1) * sqG)) := by rfl

lemma hexJacobian_apply (l₀ u : Fin 3 → ℝ) (a b : Fin 3) :
    hexJacobian l₀ u a b =
      let c := hexCoshLen l₀ u
      let sqG := Real.sqrt (hexGramDet c)
      if a = b then
        -(2 * (c (triPrev a) + c a * c (triNext a)) / ((c (triNext a) - 1) * sqG) +
          2 * (c (triNext a) + c a * c (triPrev a)) / ((c (triPrev a) - 1) * sqG))
      else
        -(2 * (c a + c b - c (triOther a b) + 1) / ((c (triOther a b) - 1) * sqG)) := by rfl

/-- Symmetry of the single-hexagon angle-variation Jacobian:
$\frac{\partial \theta_a}{\partial u_b} = \frac{\partial \theta_b}{\partial u_a}$. -/
theorem hexJacobian_isSymm (l₀ u : Fin 3 → ℝ) : (hexJacobian l₀ u).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, hexJacobian_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [triOther_comm b a, add_comm (hexCoshLen l₀ u b) (hexCoshLen l₀ u a)]

@[simp, grind =] lemma hexJacobian_perm (σ : Equiv.Perm (Fin 3)) (l₀ u : Fin 3 → ℝ)
    (a b : Fin 3) :
    hexJacobian (l₀ ∘ σ) (u ∘ σ) a b = hexJacobian l₀ u (σ a) (σ b) := by
  have hc : hexCoshLen (l₀ ∘ σ) (u ∘ σ) = hexCoshLen l₀ u ∘ σ := by
    ext k; exact hexCoshLen_perm σ l₀ u k
  simp only [hexJacobian_apply, hc, hexGramDet_perm, Function.comp_apply]
  split_ifs with hab hσab hσab
  · subst hab
    rcases unordered_triNext_triPrev_perm σ a with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [hn, hp]
    · rw [hn, hp, add_comm]
  · exact absurd (congrArg σ hab) hσab
  · exact absurd (σ.injective hσab) hab
  · rw [triOther_perm σ hab]

/-- Smoothness ($C^\infty$) of `hexJacobian` on `{u | IsHexAdmissible l₀ u}`. -/
theorem contDiffOn_hexJacobian (l₀ : Fin 3 → ℝ) :
    ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦ hexJacobian l₀ u) {u | IsHexAdmissible l₀ u} := by
  refine contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr fun b ↦ ?_
  have hsqG : ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦ Real.sqrt (hexGramDet (hexCoshLen l₀ u)))
      {u | IsHexAdmissible l₀ u} :=
    (contDiffOn_hexGramDet_scaled l₀).sqrt fun u hu ↦
      (hexGramDet_pos (one_lt_hexCoshLen hu)).ne'
  have hc : ∀ k : Fin 3, ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ ↦ hexCoshLen l₀ u k)
      {u | IsHexAdmissible l₀ u} := fun k ↦ (contDiff_hexCoshLen l₀ k).contDiffOn
  simp only [hexJacobian_apply]
  split_ifs with hab
  · refine (((contDiffOn_const.mul ((hc (triPrev a)).add ((hc a).mul (hc (triNext a))))).div
        (((hc (triNext a)).sub contDiffOn_const).mul hsqG) fun u hu ↦
          mul_ne_zero (by linarith [one_lt_hexCoshLen hu (triNext a)])
            (Real.sqrt_pos.mpr (hexGramDet_pos (one_lt_hexCoshLen hu))).ne').add
      ((contDiffOn_const.mul ((hc (triNext a)).add ((hc a).mul (hc (triPrev a))))).div
        (((hc (triPrev a)).sub contDiffOn_const).mul hsqG) fun u hu ↦
          mul_ne_zero (by linarith [one_lt_hexCoshLen hu (triPrev a)])
            (Real.sqrt_pos.mpr (hexGramDet_pos (one_lt_hexCoshLen hu))).ne')).neg
  · set m := triOther a b
    refine ((contDiffOn_const.mul ((((hc a).add (hc b)).sub (hc m)).add contDiffOn_const)).div
        (((hc m).sub contDiffOn_const).mul hsqG) fun u hu ↦
          mul_ne_zero (by linarith [one_lt_hexCoshLen hu m])
            (Real.sqrt_pos.mpr (hexGramDet_pos (one_lt_hexCoshLen hu))).ne').neg

/-- Continuous linear functional $h \mapsto \sum_{b=0}^2 J_{\mathrm{hex}}(l_0, u)_{ab} h_b$
giving the Fréchet derivative of $\theta_a$ at $u$. -/
noncomputable def hexArcFDeriv (l₀ u : Fin 3 → ℝ) (a : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ b : Fin 3, hexJacobian l₀ u a b • ContinuousLinearMap.proj (R := ℝ) b

@[simp, grind =] lemma hexArcFDeriv_apply (l₀ u : Fin 3 → ℝ) (a : Fin 3) (h : Fin 3 → ℝ) :
    hexArcFDeriv l₀ u a h = ∑ b : Fin 3, hexJacobian l₀ u a b * h b := by
  simp [hexArcFDeriv]

private lemma hasFDerivAt_hexCoshLen (l₀ u : Fin 3 → ℝ) (k : Fin 3) :
    let ck := hexCoshLen l₀ u k
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ hexCoshLen l₀ v k)
      ((2 * (ck + 1)) • ContinuousLinearMap.proj (R := ℝ) (triNext k) +
        (2 * (ck + 1)) • ContinuousLinearMap.proj (R := ℝ) (triPrev k)) u := by
  intro ck
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun b ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b
  have hsum : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v (triNext k) + v (triPrev k))
      (proj (triNext k) + proj (triPrev k)) u :=
    (proj (triNext k)).hasFDerivAt.add (proj (triPrev k)).hasFDerivAt
  have hexp : HasFDerivAt (fun v : Fin 3 → ℝ ↦ Real.exp (v (triNext k) + v (triPrev k)))
      (Real.exp (u (triNext k) + u (triPrev k)) • (proj (triNext k) + proj (triPrev k))) u :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt u hsum
  have hmul := (hexp.mul_const (Real.cosh (l₀ k / 2))).pow 2
  have hfull := (hmul.const_mul (2 : ℝ)).sub_const (1 : ℝ)
  change HasFDerivAt (fun v : Fin 3 → ℝ ↦ hexCoshLen l₀ v k) _ u at hfull
  refine hfull.congr_fderiv ?_
  ext h
  simp only [proj, ck, hexCoshLen_def, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of the vertex-scaled boundary arc length $\theta_a$ at any admissible
$u$: $(D\theta_a(u))(h) = \sum_{b=0}^2 J_{\mathrm{hex}}(l_0, u)_{ab} h_b$. -/
theorem hasFDerivAt_hexScaledArc {l₀ u : Fin 3 → ℝ} (hu : IsHexAdmissible l₀ u) (a : Fin 3) :
    HasFDerivAt (fun v ↦ hexScaledArc l₀ v a) (hexArcFDeriv l₀ u a) u := by
  suffices h0 : ∀ {l₀' u' : Fin 3 → ℝ}, IsHexAdmissible l₀' u' →
      HasFDerivAt (fun v ↦ hexScaledArc l₀' v 0) (hexArcFDeriv l₀' u' 0) u' by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 a
    have hσ0 : σ 0 = a := Equiv.swap_apply_left 0 a
    let Lσ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) (σ k)
    have hcomp := (h0 ((isHexAdmissible_perm σ l₀ u).mpr hu)).comp u Lσ.hasFDerivAt
    have hfun : ((fun v ↦ hexScaledArc (l₀ ∘ σ) (v ∘ σ) 0)) =
        (fun v ↦ hexScaledArc l₀ v a) := by
      ext v; rw [hexScaledArc_perm, hσ0]
    change HasFDerivAt ((fun v ↦ hexScaledArc (l₀ ∘ σ) (v ∘ σ) 0)) _ u at hcomp
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [hexArcFDeriv_apply, ContinuousLinearMap.comp_apply, Lσ, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, hexJacobian_perm, hσ0]
    exact Equiv.sum_comp σ fun j ↦ hexJacobian l₀ u a j * h j
  intro l₀' u' hu'
  have hc0 := one_lt_hexCoshLen hu' 0
  have hc1 := one_lt_hexCoshLen hu' 1
  have hc2 := one_lt_hexCoshLen hu' 2
  set c0 := hexCoshLen l₀' u' 0
  set c1 := hexCoshLen l₀' u' 1
  set c2 := hexCoshLen l₀' u' 2
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith
  have hG : 0 < hexGramDet (hexCoshLen l₀' u') := hexGramDet_pos (one_lt_hexCoshLen hu')
  have hsqrtG : 0 < Real.sqrt (hexGramDet (hexCoshLen l₀' u')) := Real.sqrt_pos.mpr hG
  have hdc0 := hasFDerivAt_hexCoshLen l₀' u' 0
  have hdc1 := hasFDerivAt_hexCoshLen l₀' u' 1
  have hdc2 := hasFDerivAt_hexCoshLen l₀' u' 2
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun b ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b
  have hds1 : HasFDerivAt (fun v ↦ Real.sqrt (hexCoshLen l₀' v 1 ^ 2 - 1))
      ((c1 / Real.sqrt (c1 ^ 2 - 1)) •
        ((2 * (c1 + 1)) • proj 2 + (2 * (c1 + 1)) • proj 0)) u' := by
    refine ((Real.hasDerivAt_sqrt hd1.ne').comp_hasFDerivAt u'
      ((hdc1.pow 2).sub_const (1 : ℝ))).congr_fderiv ?_
    ext h
    simp only [proj, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, triNext_one, triPrev_one]
    field_simp
    ring
  have hds2 : HasFDerivAt (fun v ↦ Real.sqrt (hexCoshLen l₀' v 2 ^ 2 - 1))
      ((c2 / Real.sqrt (c2 ^ 2 - 1)) •
        ((2 * (c2 + 1)) • proj 0 + (2 * (c2 + 1)) • proj 1)) u' := by
    refine ((Real.hasDerivAt_sqrt hd2.ne').comp_hasFDerivAt u'
      ((hdc2.pow 2).sub_const (1 : ℝ))).congr_fderiv ?_
    ext h
    simp only [proj, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, triNext_two, triPrev_two]
    field_simp
    ring
  set s1 := Real.sqrt (c1 ^ 2 - 1)
  set s2 := Real.sqrt (c2 ^ 2 - 1)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hd1
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hd2
  have hdiv := ((hdc1.mul hdc2).add hdc0).mul
    ((hasDerivAt_inv (mul_ne_zero hs1_pos.ne' hs2_pos.ne')).comp_hasFDerivAt u' (hds1.mul hds2))
  have hd_cos := hdiv.congr_of_eventuallyEq (f₁ := fun v ↦ hexCosArc (hexCoshLen l₀' v) 0) (by
    filter_upwards [(isOpen_isHexAdmissible l₀').mem_nhds hu'] with v hv
    have hvi : 0 < hexCoshLen l₀' v 1 ^ 2 - 1 := by nlinarith [one_lt_hexCoshLen hv 1]
    have hvj : 0 < hexCoshLen l₀' v 2 ^ 2 - 1 := by nlinarith [one_lt_hexCoshLen hv 2]
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, hexCosArc_def, triNext_zero,
      triPrev_zero, Real.sqrt_mul hvi.le, div_eq_mul_inv])
  have hcos_gt := one_lt_hexCosArc (one_lt_hexCoshLen hu') 0
  have harc := (Real.hasDerivAt_arcosh hcos_gt).comp_hasFDerivAt u' hd_cos
  change HasFDerivAt (fun v ↦ hexScaledArc l₀' v 0) _ u' at harc
  refine harc.congr_fderiv ?_
  ext h
  rw [hexArcFDeriv_apply, Fin.sum_univ_three]
  simp only [proj, smul_apply, add_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hexJacobian_apply,
    triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two,
    Fin.isValue, ↓reduceIte, zero_ne_one, (by decide : (0 : Fin 3) ≠ 2)]
  have hother01 : triOther 0 1 = 2 := by decide
  have hother02 : triOther 0 2 = 1 := by decide
  rw [hother01, hother02]
  have hcos_sq : Real.sqrt (hexCosArc (hexCoshLen l₀' u') 0 ^ 2 - 1) =
      Real.sqrt (hexGramDet (hexCoshLen l₀' u')) / (s1 * s2) := by
    rw [hexCosArc_sq_sub_one (one_lt_hexCoshLen hu') 0, triNext_zero, triPrev_zero,
      Real.sqrt_div (hexGramDet_pos (one_lt_hexCoshLen hu')).le, Real.sqrt_mul hd1.le]
  rw [hcos_sq]
  have hc1_sub : c1 - 1 ≠ 0 := by linarith
  have hc2_sub : c2 - 1 ≠ 0 := by linarith
  have hs1_sq : s1 ^ 2 = c1 ^ 2 - 1 := Real.sq_sqrt hd1.le
  have hs2_sq : s2 ^ 2 = c2 ^ 2 - 1 := Real.sq_sqrt hd2.le
  have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
  have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
  have hsqrtG_ne : Real.sqrt (hexGramDet (hexCoshLen l₀' u')) ≠ 0 := hsqrtG.ne'
  have hr1_eq : Real.sqrt (hexCoshLen l₀' u' 1 ^ 2 - 1) = s1 := rfl
  have hr2_eq : Real.sqrt (hexCoshLen l₀' u' 2 ^ 2 - 1) = s2 := rfl
  have hc0_eq : hexCoshLen l₀' u' 0 = c0 := rfl
  have hc1_eq : hexCoshLen l₀' u' 1 = c1 := rfl
  have hc2_eq : hexCoshLen l₀' u' 2 = c2 := rfl
  rw [hr1_eq, hr2_eq]
  simp only [hc0_eq, hc1_eq, hc2_eq]
  field_simp [hs1_ne, hs2_ne, hsqrtG_ne, hc1_sub, hc2_sub]
  ring_nf
  simp only [hs1_sq, hs2_sq]
  ring

/-! ### 3. Strict Negative Definiteness of `hexJacobian` -/

private lemma sylvester_3x3_pos {a b c d e f x0 x1 x2 : ℝ}
    (ha : 0 < a) (hD : 0 < a * b - d ^ 2)
    (hΔ : 0 < a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2)
    (hx : 0 < x0 ^ 2 + x1 ^ 2 + x2 ^ 2) :
    0 < x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2) := by
  have hid : a * (a * b - d ^ 2) *
      (x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2)) =
      (a * b - d ^ 2) * (a * x0 + d * x1 + e * x2) ^ 2 +
      ((a * b - d ^ 2) * x1 + (a * f - d * e) * x2) ^ 2 +
      a * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) * x2 ^ 2 := by ring
  have ht1 : 0 ≤ (a * b - d ^ 2) * (a * x0 + d * x1 + e * x2) ^ 2 := by positivity
  have ht2 : 0 ≤ ((a * b - d ^ 2) * x1 + (a * f - d * e) * x2) ^ 2 := sq_nonneg _
  have ht3 : 0 ≤ a * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) * x2 ^ 2 := by
    positivity
  by_contra! hle
  have hprod : a * (a * b - d ^ 2) *
      (x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have hz2 : x2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show a *
      (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) * x2 ^ 2 = 0 by linarith))
      |>.resolve_left (mul_pos ha hΔ).ne')
  have hz1 : x1 = 0 := by
    have hlin := sq_eq_zero_iff.mp (show ((a * b - d ^ 2) * x1 + (a * f - d * e) * x2) ^ 2 = 0 by
      linarith)
    rw [hz2, mul_zero, add_zero] at hlin; exact (mul_eq_zero.mp hlin).resolve_left hD.ne'
  have hz0 : x0 = 0 := by
    have hlin := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show (a * b - d ^ 2) *
      (a * x0 + d * x1 + e * x2) ^ 2 = 0 by linarith)).resolve_left hD.ne')
    rw [hz1, hz2, mul_zero, mul_zero, add_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left ha.ne'
  subst hz0 hz1 hz2; norm_num at hx

private lemma hexScaledNegJac_det_pos {c0 c1 c2 : ℝ} (hc0 : 1 < c0) (hc1 : 1 < c1) (hc2 : 1 < c2) :
    let a := (c2 + c0 * c1) / (c1 - 1) + (c1 + c0 * c2) / (c2 - 1)
    let b := (c2 + c1 * c0) / (c0 - 1) + (c0 + c1 * c2) / (c2 - 1)
    let c := (c1 + c2 * c0) / (c0 - 1) + (c0 + c2 * c1) / (c1 - 1)
    let d := (c0 + c1 - c2 + 1) / (c2 - 1)
    let e := (c0 + c2 - c1 + 1) / (c1 - 1)
    let f := (c1 + c2 - c0 + 1) / (c0 - 1)
    0 < a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 := by
  intro a b c d e f
  obtain ⟨d0, rfl⟩ : ∃ d0, c0 = d0 + 1 := ⟨c0 - 1, by ring⟩
  obtain ⟨d1, rfl⟩ : ∃ d1, c1 = d1 + 1 := ⟨c1 - 1, by ring⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, c2 = d2 + 1 := ⟨c2 - 1, by ring⟩
  have hd0 : 0 < d0 := by linarith
  have hd1 : 0 < d1 := by linarith
  have hd2 : 0 < d2 := by linarith
  have hmul : 0 < (d0 * d1 * d2) ^ 2 := by positivity
  rw [← mul_pos_iff_of_pos_left hmul]
  have hid : (d0 * d1 * d2) ^ 2 *
      (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) =
      d2 * d0 * d1 * 32 + d2 * d0 * d1 ^ 2 * 64 + d2 * d0 * d1 ^ 3 * 48 +
      d2 * d0 * d1 ^ 4 * 16 + d2 * d0 * d1 ^ 5 * 2 + d2 * d0 ^ 2 * d1 * 64 +
      d2 * d0 ^ 2 * d1 ^ 2 * 96 + d2 * d0 ^ 2 * d1 ^ 3 * 48 + d2 * d0 ^ 2 * d1 ^ 4 * 8 +
      d2 * d0 ^ 3 * d1 * 48 + d2 * d0 ^ 3 * d1 ^ 2 * 48 + d2 * d0 ^ 3 * d1 ^ 3 * 12 +
      d2 * d0 ^ 4 * d1 * 16 + d2 * d0 ^ 4 * d1 ^ 2 * 8 + d2 * d0 ^ 5 * d1 * 2 +
      d2 ^ 2 * d0 * d1 * 64 + d2 ^ 2 * d0 * d1 ^ 2 * 96 + d2 ^ 2 * d0 * d1 ^ 3 * 48 +
      d2 ^ 2 * d0 * d1 ^ 4 * 8 + d2 ^ 2 * d0 ^ 2 * d1 * 96 + d2 ^ 2 * d0 ^ 2 * d1 ^ 2 * 128 +
      d2 ^ 2 * d0 ^ 2 * d1 ^ 3 * 56 + d2 ^ 2 * d0 ^ 2 * d1 ^ 4 * 8 + d2 ^ 2 * d0 ^ 3 * d1 * 48 +
      d2 ^ 2 * d0 ^ 3 * d1 ^ 2 * 56 + d2 ^ 2 * d0 ^ 3 * d1 ^ 3 * 16 + d2 ^ 2 * d0 ^ 4 * d1 * 8 +
      d2 ^ 2 * d0 ^ 4 * d1 ^ 2 * 8 + d2 ^ 3 * d0 * d1 * 48 + d2 ^ 3 * d0 * d1 ^ 2 * 48 +
      d2 ^ 3 * d0 * d1 ^ 3 * 12 + d2 ^ 3 * d0 ^ 2 * d1 * 48 + d2 ^ 3 * d0 ^ 2 * d1 ^ 2 * 56 +
      d2 ^ 3 * d0 ^ 2 * d1 ^ 3 * 16 + d2 ^ 3 * d0 ^ 3 * d1 * 12 + d2 ^ 3 * d0 ^ 3 * d1 ^ 2 * 16 +
      d2 ^ 3 * d0 ^ 3 * d1 ^ 3 * 8 + d2 ^ 4 * d0 * d1 * 16 + d2 ^ 4 * d0 * d1 ^ 2 * 8 +
      d2 ^ 4 * d0 ^ 2 * d1 * 8 + d2 ^ 4 * d0 ^ 2 * d1 ^ 2 * 8 + d2 ^ 5 * d0 * d1 * 2 := by
    dsimp only [a, b, c, d, e, f]
    field_simp [hd0.ne', hd1.ne', hd2.ne']
    ring
  rw [hid]
  positivity

private lemma hexScaledNegJac_pos {c0 c1 c2 : ℝ} (hc0 : 1 < c0) (hc1 : 1 < c1) (hc2 : 1 < c2)
    {x0 x1 x2 : ℝ} (hx : 0 < x0 ^ 2 + x1 ^ 2 + x2 ^ 2) :
    let a := (c2 + c0 * c1) / (c1 - 1) + (c1 + c0 * c2) / (c2 - 1)
    let b := (c2 + c1 * c0) / (c0 - 1) + (c0 + c1 * c2) / (c2 - 1)
    let c := (c1 + c2 * c0) / (c0 - 1) + (c0 + c2 * c1) / (c1 - 1)
    let d := (c0 + c1 - c2 + 1) / (c2 - 1)
    let e := (c0 + c2 - c1 + 1) / (c1 - 1)
    let f := (c1 + c2 - c0 + 1) / (c0 - 1)
    0 < x0 * (a * x0 + d * x1 + e * x2) + x1 * (d * x0 + b * x1 + f * x2) +
        x2 * (e * x0 + f * x1 + c * x2) := by
  intro a b c d e f
  have hΔ : 0 < a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 :=
    hexScaledNegJac_det_pos hc0 hc1 hc2
  obtain ⟨d0, rfl⟩ : ∃ d0, c0 = d0 + 1 := ⟨c0 - 1, by ring⟩
  obtain ⟨d1, rfl⟩ : ∃ d1, c1 = d1 + 1 := ⟨c1 - 1, by ring⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, c2 = d2 + 1 := ⟨c2 - 1, by ring⟩
  have hd0 : 0 < d0 := by linarith
  have hd1 : 0 < d1 := by linarith
  have hd2 : 0 < d2 := by linarith
  have ha : 0 < a := by
    dsimp only [a]; positivity
  have hD : 0 < a * b - d ^ 2 := by
    have hmul : 0 < d0 * d1 * d2 ^ 2 := by positivity
    rw [← mul_pos_iff_of_pos_left hmul]
    have hid : d0 * d1 * d2 ^ 2 * (a * b - d ^ 2) =
        4 * d2 ^ 2 +
        4 * d2 ^ 3 +
        1 * d2 ^ 4 +
        4 * d1 * d2 +
        8 * d1 * d2 ^ 2 +
        3 * d1 * d2 ^ 3 +
        4 * d1 ^ 2 * d2 +
        3 * d1 ^ 2 * d2 ^ 2 +
        1 * d1 ^ 3 * d2 +
        4 * d0 * d2 +
        8 * d0 * d2 ^ 2 +
        3 * d0 * d2 ^ 3 +
        16 * d0 * d1 * d2 +
        14 * d0 * d1 * d2 ^ 2 +
        4 * d0 * d1 * d2 ^ 3 +
        11 * d0 * d1 ^ 2 * d2 +
        6 * d0 * d1 ^ 2 * d2 ^ 2 +
        2 * d0 * d1 ^ 3 * d2 +
        4 * d0 ^ 2 * d2 +
        3 * d0 ^ 2 * d2 ^ 2 +
        11 * d0 ^ 2 * d1 * d2 +
        6 * d0 ^ 2 * d1 * d2 ^ 2 +
        4 * d0 ^ 2 * d1 ^ 2 * d2 +
        4 * d0 ^ 2 * d1 ^ 2 * d2 ^ 2 +
        1 * d0 ^ 3 * d2 +
        2 * d0 ^ 3 * d1 * d2 := by
      dsimp only [a, b, d]
      field_simp [hd0.ne', hd1.ne', hd2.ne']
      ring
    rw [hid]
    positivity
  revert a b c d e f
  intro a b c d e f hΔ ha hD
  exact sylvester_3x3_pos ha hD hΔ hx

/-- **Strict negative definiteness of the single-hexagon Jacobian**: for every admissible
conformal factor `u : Fin 3 → ℝ`, `-hexJacobian l₀ u` is symmetric positive definite
(`Matrix.PosDef`). -/
theorem neg_hexJacobian_posDef {l₀ u : Fin 3 → ℝ} (hu : IsHexAdmissible l₀ u) :
    (-hexJacobian l₀ u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_neg, hexJacobian_isSymm l₀ u]) fun x hx ↦ ?_
  have hx_sum : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra! hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    apply hx; ext i; fin_cases i <;> assumption
  have hc0 := one_lt_hexCoshLen hu 0
  have hc1 := one_lt_hexCoshLen hu 1
  have hc2 := one_lt_hexCoshLen hu 2
  set c0 := hexCoshLen l₀ u 0
  set c1 := hexCoshLen l₀ u 1
  set c2 := hexCoshLen l₀ u 2
  set sqG := Real.sqrt (hexGramDet (hexCoshLen l₀ u))
  have hsqG : 0 < sqG := Real.sqrt_pos.mpr (hexGramDet_pos (one_lt_hexCoshLen hu))
  have hquad := hexScaledNegJac_pos hc0 hc1 hc2 hx_sum
  have hfactor : 0 < 2 / sqG := by positivity
  have h00 : hexJacobian l₀ u 0 0 =
      -(2 * (c2 + c0 * c1) / ((c1 - 1) * sqG) + 2 * (c1 + c0 * c2) / ((c2 - 1) * sqG)) := by
    simp [hexJacobian_apply, c0, c1, c2, sqG]
  have h01 : hexJacobian l₀ u 0 1 = -(2 * (c0 + c1 - c2 + 1) / ((c2 - 1) * sqG)) := by
    have ho : triOther 0 1 = 2 := by decide
    simp [hexJacobian_apply, ho, c0, c1, c2, sqG]
  have h02 : hexJacobian l₀ u 0 2 = -(2 * (c0 + c2 - c1 + 1) / ((c1 - 1) * sqG)) := by
    have ho : triOther 0 2 = 1 := by decide
    simp [hexJacobian_apply, ho, c0, c1, c2, sqG]
  have h10 : hexJacobian l₀ u 1 0 = -(2 * (c1 + c0 - c2 + 1) / ((c2 - 1) * sqG)) := by
    have ho : triOther 1 0 = 2 := by decide
    simp [hexJacobian_apply, ho, c0, c1, c2, sqG]
  have h11 : hexJacobian l₀ u 1 1 =
      -(2 * (c0 + c1 * c2) / ((c2 - 1) * sqG) + 2 * (c2 + c1 * c0) / ((c0 - 1) * sqG)) := by
    simp [hexJacobian_apply, c0, c1, c2, sqG]
  have h12 : hexJacobian l₀ u 1 2 = -(2 * (c1 + c2 - c0 + 1) / ((c0 - 1) * sqG)) := by
    have ho : triOther 1 2 = 0 := by decide
    simp [hexJacobian_apply, ho, c0, c1, c2, sqG]
  have h20 : hexJacobian l₀ u 2 0 = -(2 * (c2 + c0 - c1 + 1) / ((c1 - 1) * sqG)) := by
    have ho : triOther 2 0 = 1 := by decide
    simp [hexJacobian_apply, ho, c0, c1, c2, sqG]
  have h21 : hexJacobian l₀ u 2 1 = -(2 * (c2 + c1 - c0 + 1) / ((c0 - 1) * sqG)) := by
    have ho : triOther 2 1 = 0 := by decide
    simp [hexJacobian_apply, ho, c0, c1, c2, sqG]
  have h22 : hexJacobian l₀ u 2 2 =
      -(2 * (c1 + c2 * c0) / ((c0 - 1) * sqG) + 2 * (c0 + c2 * c1) / ((c1 - 1) * sqG)) := by
    simp [hexJacobian_apply, c0, c1, c2, sqG]
  have hc0_sub : c0 - 1 ≠ 0 := by linarith
  have hc1_sub : c1 - 1 ≠ 0 := by linarith
  have hc2_sub : c2 - 1 ≠ 0 := by linarith
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_three]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hid :
      x 0 * (-( -(2 * (c2 + c0 * c1) / ((c1 - 1) * sqG) +
        2 * (c1 + c0 * c2) / ((c2 - 1) * sqG))) * x 0 +
        -(-(2 * (c0 + c1 - c2 + 1) / ((c2 - 1) * sqG))) * x 1 +
        -(-(2 * (c0 + c2 - c1 + 1) / ((c1 - 1) * sqG))) * x 2) +
      x 1 * (-(-(2 * (c1 + c0 - c2 + 1) / ((c2 - 1) * sqG))) * x 0 +
        -(-(2 * (c0 + c1 * c2) / ((c2 - 1) * sqG) +
          2 * (c2 + c1 * c0) / ((c0 - 1) * sqG))) * x 1 +
        -(-(2 * (c1 + c2 - c0 + 1) / ((c0 - 1) * sqG))) * x 2) +
      x 2 * (-(-(2 * (c2 + c0 - c1 + 1) / ((c1 - 1) * sqG))) * x 0 +
        -(-(2 * (c2 + c1 - c0 + 1) / ((c0 - 1) * sqG))) * x 1 +
        -(-(2 * (c1 + c2 * c0) / ((c0 - 1) * sqG) +
          2 * (c0 + c2 * c1) / ((c1 - 1) * sqG))) * x 2) =
      (2 / sqG) *
        (x 0 * (((c2 + c0 * c1) / (c1 - 1) + (c1 + c0 * c2) / (c2 - 1)) * x 0 +
          ((c0 + c1 - c2 + 1) / (c2 - 1)) * x 1 +
          ((c0 + c2 - c1 + 1) / (c1 - 1)) * x 2) +
         x 1 * (((c0 + c1 - c2 + 1) / (c2 - 1)) * x 0 +
          ((c2 + c1 * c0) / (c0 - 1) + (c0 + c1 * c2) / (c2 - 1)) * x 1 +
          ((c1 + c2 - c0 + 1) / (c0 - 1)) * x 2) +
         x 2 * (((c0 + c2 - c1 + 1) / (c1 - 1)) * x 0 +
          ((c1 + c2 - c0 + 1) / (c0 - 1)) * x 1 +
          ((c1 + c2 * c0) / (c0 - 1) + (c0 + c2 * c1) / (c1 - 1)) * x 2)) := by
    field_simp [hc0_sub, hc1_sub, hc2_sub, hsqG.ne']
    ring
  rw [hid]
  exact mul_pos hfactor hquad

end Papers.arxiv_2110_01142

end
