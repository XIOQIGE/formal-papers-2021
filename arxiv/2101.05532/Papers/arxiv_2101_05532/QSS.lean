module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2101_05532.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# QSS Parameter Values, Invariant Wedge, and Direct Grönwall Estimate

Formalization of Section 4 of Eilertsen, Roussel, Schnell, and Walcher (`arXiv:2101.05532` v1,
`openMM1.tex`, Sections 4.2, 4.3, and 4.4):

1. **Section 4.2 — Lemma (QSS parameter values for complex)**:
   Using the Lie derivative $L[\psi](s, c) = \dot{s} \partial_s \psi + \dot{c} \partial_c \psi$ of
   $\psi(s, c) = k_1 (e_T - c) s - (k_{-1} + k_2) c$, we prove the exact algebraic identity
   $L[\psi](s, c) = k_1 (e_T - c)(-\psi(s, c) + k_0 - k_2 c) - (k_1 s + k_{-1} + k_2) \psi(s, c)$,
   classify all QSS parameter tuples along the positive QSS variety $c = w(s)$ ($s > 0$),
   analyze the reducible factors of $\psi$, and prove exact forward invariance of $c = w(s)$ on ODE
   solutions in each of the four QSS cases.
2. **Section 4.3 — Lemma (``)**:
   Nullcline sign characterizations ($\dot{c} \ge 0 \iff c \le \mathcal{N}_c(s)$ and
   $\dot{s} \ge 0 \iff c \ge \mathcal{N}_s(s)$), exact difference identity for
   $\mathcal{N}_c(s) - \mathcal{N}_s(s)$, ordering of nullclines for $k_0 > k_2 e_T$ vs
   $k_2 e_T > k_0$ (crossing at $(\widehat{s}, \widehat{c})$ and bounding $W_1$ by
   $s \le \widehat{s}$, $c \le \widehat{c}$), positive invariance of $W_1$ for all forward ODE
   solutions of \eqref{mmo}, and $0 \le \dot{s} \le k_0$ on $W_1$.
3. **Section 4.4 — Direct Grönwall estimate (Proposition, lines 534--550)**:
   For $L(t) = |c(t) - w(s(t))|$ along forward solutions:
   - Factorization $\dot{c} = -(k_1 s + k_{-1} + k_2)(c - w(s))$ and $\tau_0 = k_{-1} + k_2$.
   - Derivative bound $0 \le w'(s) \le \varepsilon_c := k_1 e_T / (k_{-1} + k_2)$ for $s \ge 0$.
   - Grönwall integration via $g(t) = e^{\tau_0 t}((c - w(s))^2 - (\varepsilon_c v / \tau_0)^2)$
     yielding $L(t)^2 \le L(0)^2 e^{-\tau_0 t} + (\varepsilon_c v / \tau_0)^2 (1 - e^{-\tau_0 t})$
     and $L(t)^2 \le L(0)^2 e^{-\tau_0 t} + (\varepsilon^*)^2$ on $W_1$, where
     $\varepsilon^* = k_0 k_1 e_T / (k_{-1} + k_2)^2$.
   - Dimensionless qualifier $\varepsilon_o = k_2 e_T / (K_M (k_{-1} + k_2))$ and the comparison
     $\varepsilon^* / e_T < \varepsilon_o$ when $k_0 < k_2 e_T$.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.qssPoly`,
  `Papers.arxiv_2101_05532.ReactionRates.lieDerivQSSPoly`,
  `Papers.arxiv_2101_05532.ReactionRates.lieDerivQSSPoly_eq`,
  `Papers.arxiv_2101_05532.ReactionRates.printedLieDerivQSSPoly`,
  `Papers.arxiv_2101_05532.ReactionRates.printedLieDerivQSSPoly_ne_actual`,
  `Papers.arxiv_2101_05532.ReactionRates.qss_param_values_iff`: Section 4.2.
* `Papers.arxiv_2101_05532.ReactionRates.cDot_nonneg_iff`,
  `Papers.arxiv_2101_05532.ReactionRates.sDot_nonneg_iff`,
  `Papers.arxiv_2101_05532.ReactionRates.cNullcline_sub_sNullcline_eq`,
  `Papers.arxiv_2101_05532.ReactionRates.sNullcline_lt_cNullcline_of_k0_gt`,
  `Papers.arxiv_2101_05532.ReactionRates.wedge_le_stationaryPt_of_k0_lt`,
  `Papers.arxiv_2101_05532.ReactionRates.sDot_nonneg_le_k0_on_wedge`,
  `Papers.arxiv_2101_05532.ReactionRates.sDot_pos_cDot_pos_on_interior_wedge`,
  `Papers.arxiv_2101_05532.ReactionRates.isPositivelyInvariant_wedge`,
  `Papers.arxiv_2101_05532.ReactionRates.rmk1_small_eT_implies_small_k0`,
  `Papers.arxiv_2101_05532.ReactionRates.rmk1_small_k1_not_implies_small_k0`:
  `` and ``.
* `Papers.arxiv_2101_05532.ReactionRates.tau0`,
  `Papers.arxiv_2101_05532.ReactionRates.epsC`,
  `Papers.arxiv_2101_05532.ReactionRates.epsStar`,
  `Papers.arxiv_2101_05532.ReactionRates.epsO`,
  `Papers.arxiv_2101_05532.ReactionRates.cDot_factorization`,
  `Papers.arxiv_2101_05532.ReactionRates.cNullclineDeriv_nonneg_le_epsC`,
  `Papers.arxiv_2101_05532.ReactionRates.qss_gronwall_estimate`,
  `Papers.arxiv_2101_05532.ReactionRates.qss_gronwall_estimate_k0`,
  `Papers.arxiv_2101_05532.ReactionRates.epsStar_div_eT_lt_epsO`: Section 4.4.

## Source correspondence

* `openMM1.tex` §4.2, Lemma (lines 390--429): `lieDerivQSSPoly_eq`,
  `printedLieDerivQSSPoly_ne_actual`, `qss_param_values_iff`.
* `openMM1.tex` §4.3, `` and `` (lines 456--485):
  `sNullcline_lt_cNullcline_of_k0_gt`, `wedge_le_stationaryPt_of_k0_lt`,
  `isPositivelyInvariant_wedge`, `sDot_nonneg_le_k0_on_wedge`,
  `sDot_pos_cDot_pos_on_interior_wedge`, `rmk1_small_eT_implies_small_k0`,
  `rmk1_small_k1_not_implies_small_k0`.
* `openMM1.tex` §4.4, Proposition (lines 490--561): `qss_gronwall_estimate`,
  `qss_gronwall_estimate_k0`, `epsStar_div_eT_lt_epsO`.

## Formalization Notes

* `openMM1.tex` line 418 prints a leading minus sign (`-k_1 (e_T - c)(-\psi + k_0 - k_2 c)`)
  instead of `+k_1 (e_T - c)(-\psi + k_0 - k_2 c)` in the intermediate identity for $L[\psi]$;
  the sign cancels on line 422 (`\eqref{LieF}`), `lieDerivQSSPoly_eq` records the exact identity,
  and `printedLieDerivQSSPoly_ne_actual` witnesses the discrepancy (`5 / 2` vs. `-5 / 2` at
  $(0, 0)$ for `exSubcritical`).
-/

public section

namespace Papers.arxiv_2101_05532

open Filter ODE Real Set Topology

namespace ReactionRates

/-! ### 1. Section 4.2: QSS Parameter Values via Lie Derivative -/

/-- Defining polynomial $\psi(s, c) = k_1 (e_T - c) s - (k_{-1} + k_2) c$ of the QSS variety
(Section 4.2, line 414). -/
def qssPoly (r : ReactionRates) (s c : ℝ) : ℝ :=
  r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c

theorem qssPoly_def (r : ReactionRates) :
    r.qssPoly = fun s c ↦ r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c := by rfl

@[simp, grind =]
theorem qssPoly_apply (r : ReactionRates) (s c : ℝ) :
    r.qssPoly s c = r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c := by rfl

/-- Lie derivative $L[\psi](s, c) = \dot{s} \frac{\partial \psi}{\partial s} +
\dot{c} \frac{\partial \psi}{\partial c}$ along the open Michaelis--Menten vector field. -/
def lieDerivQSSPoly (r : ReactionRates) (s c : ℝ) : ℝ :=
  r.sDot s c * (r.k1 * (r.eT - c)) + r.cDot s c * (-(r.k1 * s + r.km1 + r.k2))

theorem lieDerivQSSPoly_def (r : ReactionRates) :
    r.lieDerivQSSPoly =
      fun s c ↦ r.sDot s c * (r.k1 * (r.eT - c)) + r.cDot s c * (-(r.k1 * s + r.km1 + r.k2)) := by
  rfl

@[simp, grind =]
theorem lieDerivQSSPoly_apply (r : ReactionRates) (s c : ℝ) :
    r.lieDerivQSSPoly s c =
      r.sDot s c * (r.k1 * (r.eT - c)) + r.cDot s c * (-(r.k1 * s + r.km1 + r.k2)) := by rfl

/-- **Section 4.2, eq. line 418**: Exact algebraic factorization of the Lie derivative:
$L[\psi](s, c) = k_1 (e_T - c)(-\psi(s, c) + k_0 - k_2 c) - (k_1 s + k_{-1} + k_2) \psi(s, c)$. -/
theorem lieDerivQSSPoly_eq (r : ReactionRates) (s c : ℝ) :
    r.lieDerivQSSPoly s c =
      r.k1 * (r.eT - c) * (-r.qssPoly s c + r.k0 - r.k2 * c) -
        (r.k1 * s + r.km1 + r.k2) * r.qssPoly s c := by
  simp only [lieDerivQSSPoly_apply, sDot_apply, cDot_apply, qssPoly_apply]
  ring

/-- Printed right-hand side for $L[\psi](s, c)$ in `openMM1.tex` line 418, with the erroneous
leading minus sign. -/
def printedLieDerivQSSPoly (r : ReactionRates) (s c : ℝ) : ℝ :=
  -r.k1 * (r.eT - c) * (-r.qssPoly s c + r.k0 - r.k2 * c) -
    (r.k1 * s + r.km1 + r.k2) * r.qssPoly s c

theorem printedLieDerivQSSPoly_def (r : ReactionRates) :
    r.printedLieDerivQSSPoly = fun s c ↦
      -r.k1 * (r.eT - c) * (-r.qssPoly s c + r.k0 - r.k2 * c) -
        (r.k1 * s + r.km1 + r.k2) * r.qssPoly s c := by rfl

@[simp, grind =]
theorem printedLieDerivQSSPoly_apply (r : ReactionRates) (s c : ℝ) :
    r.printedLieDerivQSSPoly s c =
      -r.k1 * (r.eT - c) * (-r.qssPoly s c + r.k0 - r.k2 * c) -
        (r.k1 * s + r.km1 + r.k2) * r.qssPoly s c := by rfl

/-- **Source Erratum (`openMM1.tex`, Section 4.2, line 418)**: the printed formula
`printedLieDerivQSSPoly` differs from `lieDerivQSSPoly` by
$2 k_1 (e_T - c)(-\psi(s, c) + k_0 - k_2 c)$, disagreeing whenever $k_1, e_T, k_0 \neq 0$ (e.g., at
$(0, 0)$ for `exSubcritical`, where `lieDerivQSSPoly = 5 / 2` and
`printedLieDerivQSSPoly = -5 / 2`).
-/
theorem printedLieDerivQSSPoly_ne_actual (r : ReactionRates) :
    (∀ s c : ℝ, r.lieDerivQSSPoly s c - r.printedLieDerivQSSPoly s c =
      2 * r.k1 * (r.eT - c) * (-r.qssPoly s c + r.k0 - r.k2 * c)) ∧
    (r.k1 * r.eT * r.k0 ≠ 0 → r.printedLieDerivQSSPoly 0 0 ≠ r.lieDerivQSSPoly 0 0) ∧
    (exSubcritical.lieDerivQSSPoly 0 0 = 5 / 2 ∧
      exSubcritical.printedLieDerivQSSPoly 0 0 = -5 / 2) := by
  refine ⟨fun s c ↦ ?_, fun hne h ↦ ?_, ⟨?_, ?_⟩⟩
  · rw [lieDerivQSSPoly_eq, printedLieDerivQSSPoly_apply]; ring
  · rw [lieDerivQSSPoly_eq, printedLieDerivQSSPoly_apply] at h
    simp only [qssPoly_apply, mul_zero, sub_zero] at h
    exact hne (by linarith)
  · simp only [lieDerivQSSPoly_apply, sDot_apply, cDot_apply, exSubcritical_k0,
      exSubcritical_eT, exSubcritical_k1, exSubcritical_km1, exSubcritical_k2]
    norm_num
  · simp only [printedLieDerivQSSPoly_apply, qssPoly_apply, exSubcritical_k0, exSubcritical_eT,
      exSubcritical_k1, exSubcritical_km1, exSubcritical_k2]
    norm_num

/-- **Section 4.2, eq. \eqref{LieF}**: Whenever $\psi(s, c) = 0$, the Lie derivative reduces to
$L[\psi](s, c) = k_1 (e_T - c)(k_0 - k_2 c)$. -/
theorem lieDerivQSSPoly_of_qssPoly_eq_zero (r : ReactionRates) {s c : ℝ} (hψ : r.qssPoly s c = 0) :
    r.lieDerivQSSPoly s c = r.k1 * (r.eT - c) * (r.k0 - r.k2 * c) := by
  rw [lieDerivQSSPoly_eq, hψ]; ring

/-- Whenever $k_1 s + k_{-1} + k_2 \neq 0$, the point $(s, w(s))$ lies on $\psi = 0$. -/
theorem qssPoly_cNullcline (r : ReactionRates) {s : ℝ} (hden : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    r.qssPoly s (r.cNullcline s) = 0 := by
  simp only [qssPoly_apply, cNullcline_apply]
  field_simp [hden]; ring

/-- When $e_T \neq 0$ and $k_{-1} + k_2 \neq 0$, $\psi(s, c) = 0$ is irreducible over the
non-singular locus and coincides with $c = w(s)$ and $k_1 s + k_{-1} + k_2 \neq 0$. -/
theorem qssPoly_eq_zero_iff_cNullcline (r : ReactionRates) (heT : r.eT ≠ 0)
    (hsum : r.km1 + r.k2 ≠ 0) (s c : ℝ) :
    r.qssPoly s c = 0 ↔ r.k1 * s + r.km1 + r.k2 ≠ 0 ∧ c = r.cNullcline s := by
  constructor
  · intro hψ
    have hden : r.k1 * s + r.km1 + r.k2 ≠ 0 := by
      intro h0
      rw [qssPoly_apply] at hψ
      have h1 : r.k1 * s = -(r.km1 + r.k2) := by linarith
      have h2 : r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c = -(r.km1 + r.k2) * r.eT := by
        calc r.k1 * (r.eT - c) * s - (r.km1 + r.k2) * c
            = (r.k1 * s) * (r.eT - c) - (r.km1 + r.k2) * c := by ring
          _ = -(r.km1 + r.k2) * (r.eT - c) - (r.km1 + r.k2) * c := by rw [h1]
          _ = -(r.km1 + r.k2) * r.eT := by ring
      rw [h2] at hψ
      exact mul_ne_zero (neg_ne_zero.mpr hsum) heT hψ
    refine ⟨hden, ?_⟩
    rw [qssPoly_apply] at hψ
    rw [cNullcline_apply, eq_div_iff hden]
    linarith
  · rintro ⟨hden, rfl⟩
    exact r.qssPoly_cNullcline hden

/-- Reducible factor decomposition of $\psi(s, c)$ when $e_T = 0$: $\psi$ factors as
$-(k_1 s + k_{-1} + k_2) c$, and $L[\psi](s, 0) = 0$ on the invariant factor $c = 0$. -/
theorem qssPoly_factor_eT_zero (r : ReactionRates) (heT : r.eT = 0) (s c : ℝ) :
    (r.qssPoly s c = 0 ↔ r.k1 * s + r.km1 + r.k2 = 0 ∨ c = 0) ∧
    r.lieDerivQSSPoly s 0 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [qssPoly_apply, heT]
    have heq : r.k1 * (0 - c) * s - (r.km1 + r.k2) * c = -(r.k1 * s + r.km1 + r.k2) * c := by ring
    rw [heq, mul_eq_zero, neg_eq_zero]
  · simp only [lieDerivQSSPoly_apply, sDot_apply, cDot_apply, heT, sub_zero, mul_zero, add_zero,
      mul_neg]
    ring

/-- Reducible factor decomposition of $\psi(s, c)$ when $k_{-1} = k_2 = 0$: $\psi$ factors as
$k_1 (e_T - c) s$, and $L[\psi](s, e_T) = 0$ on the invariant factor $c = e_T$. -/
theorem qssPoly_factor_km1_k2_zero (r : ReactionRates) (hkm1 : r.km1 = 0) (hk2 : r.k2 = 0)
    (s c : ℝ) :
    (r.qssPoly s c = 0 ↔ r.k1 = 0 ∨ c = r.eT ∨ s = 0) ∧
    r.lieDerivQSSPoly s r.eT = 0 := by
  refine ⟨?_, ?_⟩
  · rw [qssPoly_apply, hkm1, hk2]
    have heq : r.k1 * (r.eT - c) * s - (0 + 0) * c = r.k1 * (r.eT - c) * s := by ring
    rw [heq]
    simp only [mul_eq_zero, sub_eq_zero]
    tauto
  · simp only [lieDerivQSSPoly_apply, sDot_apply, cDot_apply, hkm1, hk2, sub_self, mul_zero,
      zero_mul, zero_add]

/-- **Section 4.2, Lemma (QSS parameter values for complex)**: Under nonnegative parameters,
$L[\psi](s, w(s)) = 0$ holds along the positive QSS variety $\{s > 0 \mid k_1 s + k_{-1} + k_2
\neq 0\}$ if and only if (i) $e_T = 0$, (ii) $k_1 = 0$, (iii) $k_0 = k_2 = 0$, or
(iv) $k_{-1} = k_2 = 0$. -/
theorem qss_param_values_iff {r : ReactionRates} (hr : r.IsNonneg) :
    (∀ s > 0, r.k1 * s + r.km1 + r.k2 ≠ 0 → r.lieDerivQSSPoly s (r.cNullcline s) = 0) ↔
      r.eT = 0 ∨ r.k1 = 0 ∨ (r.k0 = 0 ∧ r.k2 = 0) ∨ (r.km1 = 0 ∧ r.k2 = 0) := by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  constructor
  · intro hinv
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨heT_ne, hk1_ne, h02, hm12⟩
    have heT_pos : 0 < r.eT := lt_of_le_of_ne heT (Ne.symm heT_ne)
    have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hk1 (Ne.symm hk1_ne)
    have hsum_pos : 0 < r.km1 + r.k2 := by
      by_contra hle
      have h0 : r.km1 + r.k2 = 0 := le_antisymm (not_lt.mp hle) (add_nonneg hkm1 hk2)
      exact hm12 (by linarith) (by linarith)
    have hk0_eq : ∀ s : ℝ, 0 < s → r.k0 - r.k2 * r.cNullcline s = 0 := fun s hs ↦ by
      have hden : 0 < r.k1 * s + r.km1 + r.k2 := by nlinarith
      have hψ := r.qssPoly_cNullcline hden.ne'
      have hL := hinv s hs hden.ne'
      rw [r.lieDerivQSSPoly_of_qssPoly_eq_zero hψ] at hL
      have heTc : 0 < r.eT - r.cNullcline s := by
        rw [cNullcline_apply]
        have heq : r.eT - r.k1 * r.eT * s / (r.k1 * s + r.km1 + r.k2) =
            r.eT * (r.km1 + r.k2) / (r.k1 * s + r.km1 + r.k2) := by
          field_simp [hden.ne']; ring
        rw [heq]
        exact div_pos (mul_pos heT_pos hsum_pos) hden
      have hne : r.k1 * (r.eT - r.cNullcline s) ≠ 0 := by nlinarith
      exact (mul_eq_zero.mp hL).resolve_left hne
    have h1 := hk0_eq 1 zero_lt_one
    have h2 := hk0_eq 2 (by norm_num)
    have hdiff : 0 < r.cNullcline 2 - r.cNullcline 1 := by
      rw [cNullcline_apply, cNullcline_apply]
      have hd1 : 0 < r.k1 * 1 + r.km1 + r.k2 := by nlinarith
      have hd2 : 0 < r.k1 * 2 + r.km1 + r.k2 := by nlinarith
      have heq : r.k1 * r.eT * 2 / (r.k1 * 2 + r.km1 + r.k2) -
          r.k1 * r.eT * 1 / (r.k1 * 1 + r.km1 + r.k2) =
          r.k1 * r.eT * (r.km1 + r.k2) /
            ((r.k1 * 2 + r.km1 + r.k2) * (r.k1 * 1 + r.km1 + r.k2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [heq]
      exact div_pos (mul_pos (mul_pos hk1_pos heT_pos) hsum_pos) (mul_pos hd2 hd1)
    have hk2_zero : r.k2 = 0 := by
      have hmul : r.k2 * (r.cNullcline 2 - r.cNullcline 1) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hdiff.ne'
    have hk0_zero : r.k0 = 0 := by simpa [hk2_zero] using h1
    exact h02 hk0_zero hk2_zero
  · intro hcond s hs hden
    have hψ := r.qssPoly_cNullcline hden
    rw [r.lieDerivQSSPoly_of_qssPoly_eq_zero hψ]
    rcases hcond with heT_0 | hk1_0 | ⟨hk0_0, hk2_0⟩ | ⟨hkm1_0, hk2_0⟩
    · have hc0 : r.cNullcline s = 0 := by rw [cNullcline_apply, heT_0]; simp
      rw [heT_0, hc0]; ring
    · rw [hk1_0]; ring
    · rw [hk0_0, hk2_0]; ring
    · have hceT : r.cNullcline s = r.eT := by
        rw [cNullcline_apply, hkm1_0, hk2_0, add_zero, add_zero]
        have hk1s : r.k1 * s ≠ 0 := by simpa [hkm1_0, hk2_0] using hden
        have hmul : r.k1 * r.eT * s / (r.k1 * s) = r.eT * (r.k1 * s) / (r.k1 * s) := by ring
        rw [hmul, mul_div_cancel_right₀ _ hk1s]
      rw [hceT]; ring

private lemma eq_zero_of_hasDerivAt_linear {u a : ℝ → ℝ} {T : ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 = 0)
    (ha_cont : ContinuousOn a (Icc 0 T))
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (a t * u t) t) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
  have hE : ContinuousOn (fun t ↦ (u t) ^ 2) (Icc 0 T) := hu_cont.pow 2
  have hEd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun t ↦ (u t) ^ 2) t := fun t ht ↦
    ((hu_deriv t ht).pow 2).differentiableAt
  have hE0 : (u 0) ^ 2 = 0 := by rw [hu0]; ring
  have hEn : ∀ t ∈ Icc 0 T, 0 ≤ (u t) ^ 2 := fun t _ ↦ sq_nonneg _
  have hE' : ∀ t ∈ Ioo 0 T, deriv (fun t ↦ (u t) ^ 2) t ≤ (2 * C) * (u t) ^ 2 := fun t ht ↦ by
    have hd : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * a t * (u t) ^ 2) t := by
      convert (hu_deriv t ht).pow 2 using 1; ring
    rw [hd.deriv]
    have haC : a t ≤ C := (le_abs_self (a t)).trans <| by
      simpa [Real.norm_eq_abs] using hC t (Ioo_subset_Icc_self ht)
    nlinarith [sq_nonneg (u t)]
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := 0) (b := T) (C := 2 * C)
    (E := fun t ↦ (u t) ^ 2) hE hEd hE0 hEn hE'
  intro t ht
  exact sq_eq_zero_iff.mp (hzero ht)

private lemma coord_hasDerivAt_of_sol {r : ReactionRates} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ (x τ).1) (r.sDot (x t).1 (x t).2) t ∧
    HasDerivAt (fun τ ↦ (x τ).2) (r.cDot (x t).1 (x t).2) t := by
  have hd := hx.hasDerivAt ht
  rw [field_apply] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩

/-- **Exact invariance of the QSS variety $c = w(s)$ in cases (i) $e_T = 0$ and (ii) $k_1 = 0$**:
every forward ODE solution starting on $c = w(s)$ remains on $c = w(s)$ for all $t \ge 0$. -/
theorem cNullcline_invariant_of_eT_or_k1_zero (r : ReactionRates)
    (hcase : r.eT = 0 ∨ r.k1 = 0) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x)
    (hinit : x₀.2 = r.cNullcline x₀.1) :
    ∀ t ≥ 0, (x t).2 = r.cNullcline (x t).1 := by
  have hw0 : ∀ s : ℝ, r.cNullcline s = 0 := fun s ↦ by
    rw [cNullcline_apply]
    rcases hcase with h | h <;> simp [h]
  intro t ht
  rw [hw0 (x t).1]
  have hcont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
  have ha_cont : ContinuousOn (fun τ ↦ -(r.k1 * (x τ).1 + r.km1 + r.k2)) (Icc 0 t) :=
    (((continuousOn_const.mul (ContinuousOn.fst hcont)).add continuousOn_const).add
      continuousOn_const).neg
  refine eq_zero_of_hasDerivAt_linear (ContinuousOn.snd hcont) ?_ ha_cont
    (fun τ hτ ↦ ?_) t ⟨ht, le_rfl⟩
  · rw [hx.apply_zero, hinit, hw0 x₀.1]
  · have hc := (coord_hasDerivAt_of_sol hx hτ.1).2
    refine hc.congr_deriv ?_
    rw [cDot_apply]
    rcases hcase with h | h <;> simp [h] <;> ring

/-- **Exact invariance of $\psi(s, c) = 0$ and $c = w(s)$ in case (iii) $k_0 = k_2 = 0$**:
along any forward ODE solution with $\psi(s(0), c(0)) = 0$, $\psi(s(t), c(t)) = 0$ holds for all
$t \ge 0$, and hence $c(t) = w(s(t))$ whenever $k_1 s(t) + k_{-1} \neq 0$ (in particular for all
$t \ge 0$ when parameters are nonnegative, $s(0) \ge 0$, and $k_{-1} > 0$). -/
theorem qssPoly_invariant_of_k0_k2_zero (r : ReactionRates) (hk0 : r.k0 = 0) (hk2 : r.k2 = 0)
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x)
    (hinit : r.qssPoly x₀.1 x₀.2 = 0) :
    (∀ t ≥ 0, r.qssPoly (x t).1 (x t).2 = 0) ∧
    (∀ t ≥ 0, r.k1 * (x t).1 + r.km1 ≠ 0 → (x t).2 = r.cNullcline (x t).1) := by
  have hψ : ∀ t ≥ 0, r.qssPoly (x t).1 (x t).2 = 0 := fun t ht ↦ by
    let u : ℝ → ℝ := fun τ ↦ r.qssPoly (x τ).1 (x τ).2
    let a : ℝ → ℝ := fun τ ↦ -(r.k1 * (r.eT - (x τ).2) + (r.k1 * (x τ).1 + r.km1))
    have hs_cont : ContinuousOn (fun τ ↦ (x τ).1) (Icc 0 t) :=
      (ContinuousOn.fst hx.continuousOn).mono Icc_subset_Ici_self
    have hc_cont : ContinuousOn (fun τ ↦ (x τ).2) (Icc 0 t) :=
      (ContinuousOn.snd hx.continuousOn).mono Icc_subset_Ici_self
    have hu_cont : ContinuousOn u (Icc 0 t) := by
      simp only [u, qssPoly_def]
      exact ((continuousOn_const.mul (continuousOn_const.sub hc_cont)).mul hs_cont).sub
        (continuousOn_const.mul hc_cont)
    have ha_cont : ContinuousOn a (Icc 0 t) := by
      simp only [a]
      exact ((continuousOn_const.mul (continuousOn_const.sub hc_cont)).add
        ((continuousOn_const.mul hs_cont).add continuousOn_const)).neg
    refine eq_zero_of_hasDerivAt_linear hu_cont (by simpa [u, hx.apply_zero] using hinit)
      ha_cont (fun τ hτ ↦ ?_) t ⟨ht, le_rfl⟩
    obtain ⟨hsd, hcd⟩ := coord_hasDerivAt_of_sol hx hτ.1
    have hcomp := ((hasDerivAt_const τ r.eT).sub hcd).const_mul r.k1 |>.mul hsd |>.sub
      (hcd.const_mul (r.km1 + r.k2))
    refine hcomp.congr_deriv ?_
    have hlie := r.lieDerivQSSPoly_eq (x τ).1 (x τ).2
    rw [lieDerivQSSPoly_apply, hk0, hk2] at hlie
    rw [hk2]
    dsimp only [a, u]
    simp only [Pi.sub_apply]
    linear_combination hlie
  refine ⟨hψ, fun t ht hden ↦ ?_⟩
  have h := hψ t ht
  rw [qssPoly_apply, hk2, add_zero] at h
  rw [cNullcline_apply, hk2, add_zero, eq_div_iff hden]
  linarith

/-- **Exact invariance of $c = w(s) = e_T$ in case (iv) $k_{-1} = k_2 = 0$**: for a forward ODE
solution starting at $c(0) = w(s(0))$ with $k_1 s(0) \neq 0$, $c(t) = e_T$ holds for all $t \ge 0$,
and hence $c(t) = w(s(t))$ whenever $k_1 s(t) \neq 0$ (in particular for all $t \ge 0$ when
$k_0 \ge 0$, $k_1 > 0$, $s(0) > 0$). -/
theorem cNullcline_invariant_of_km1_k2_zero (r : ReactionRates) (hkm1 : r.km1 = 0)
    (hk2 : r.k2 = 0) {x₀ : ℝ × ℝ} (hs0 : r.k1 * x₀.1 ≠ 0) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) (hinit : x₀.2 = r.cNullcline x₀.1) :
    (∀ t ≥ 0, (x t).2 = r.eT) ∧
    (∀ t ≥ 0, r.k1 * (x t).1 ≠ 0 → (x t).2 = r.cNullcline (x t).1) := by
  have heT0 : x₀.2 = r.eT := by
    rw [hinit, cNullcline_apply, hkm1, hk2, add_zero, add_zero]
    have hmul : r.k1 * r.eT * x₀.1 / (r.k1 * x₀.1) =
        r.eT * (r.k1 * x₀.1) / (r.k1 * x₀.1) := by ring
    rw [hmul, mul_div_cancel_right₀ _ hs0]
  have hc : ∀ t ≥ 0, (x t).2 = r.eT := fun t ht ↦ by
    have hcont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
    let u : ℝ → ℝ := fun τ ↦ (x τ).2 - r.eT
    have hu_cont : ContinuousOn u (Icc 0 t) := (ContinuousOn.snd hcont).sub continuousOn_const
    have ha_cont : ContinuousOn (fun τ ↦ -(r.k1 * (x τ).1)) (Icc 0 t) :=
      (continuousOn_const.mul (ContinuousOn.fst hcont)).neg
    have hzero := eq_zero_of_hasDerivAt_linear hu_cont
      (by simp only [u, hx.apply_zero, heT0, sub_self]) ha_cont
      (fun τ hτ ↦ by
        have hcd := (coord_hasDerivAt_of_sol hx hτ.1).2
        refine (hcd.sub_const r.eT).congr_deriv ?_
        rw [cDot_apply, hkm1, hk2]
        dsimp only [u]
        ring) t ⟨ht, le_rfl⟩
    dsimp only [u] at hzero
    linarith
  refine ⟨hc, fun t ht hk1s ↦ ?_⟩
  rw [hc t ht, cNullcline_apply, hkm1, hk2, add_zero, add_zero]
  have hmul : r.k1 * r.eT * (x t).1 / (r.k1 * (x t).1) =
      r.eT * (r.k1 * (x t).1) / (r.k1 * (x t).1) := by ring
  rw [hmul, mul_div_cancel_right₀ _ hk1s]

/-! ### 2. Section 4.3: Nullclines and Positive Invariance of the Wedge -/

/-- Exact factorization $\dot{c}(s, c) = -(k_1 s + k_{-1} + k_2)(c - w(s))$ (eq. \eqref{fac}). -/
theorem cDot_factorization (r : ReactionRates) {s : ℝ} (hden : r.k1 * s + r.km1 + r.k2 ≠ 0)
    (c : ℝ) :
    r.cDot s c = -(r.k1 * s + r.km1 + r.k2) * (c - r.cNullcline s) := by
  rw [cDot_apply, cNullcline_apply]
  field_simp [hden]; ring

/-- Sign characterization of $\dot{c}$ relative to the $c$-nullcline (eq. \eqref{isoc}). -/
theorem cDot_nonneg_iff (r : ReactionRates) {s : ℝ} (hden : 0 < r.k1 * s + r.km1 + r.k2)
    (c : ℝ) :
    0 ≤ r.cDot s c ↔ c ≤ r.cNullcline s := by
  rw [r.cDot_factorization hden.ne' c]
  constructor <;> intro h <;> nlinarith

/-- Exact factorization $\dot{s}(s, c) = (k_1 s + k_{-1})(c - \mathcal{N}_s(s))$. -/
theorem sDot_factorization (r : ReactionRates) {s : ℝ} (hden : r.k1 * s + r.km1 ≠ 0) (c : ℝ) :
    r.sDot s c = (r.k1 * s + r.km1) * (c - r.sNullcline s) := by
  rw [sDot_apply, sNullcline_apply]
  field_simp [hden]; ring

/-- Sign characterization of $\dot{s}$ relative to the $s$-nullcline (eq. \eqref{isos}). -/
theorem sDot_nonneg_iff (r : ReactionRates) {s : ℝ} (hden : 0 < r.k1 * s + r.km1) (c : ℝ) :
    0 ≤ r.sDot s c ↔ r.sNullcline s ≤ c := by
  rw [r.sDot_factorization hden.ne' c]
  constructor <;> intro h <;> nlinarith

/-- Exact numerator identity for the nullcline gap $\mathcal{N}_c(s) - \mathcal{N}_s(s)$:
$(k_1 s + k_{-1})(k_1 s + k_{-1} + k_2)(w(s) - \mathcal{N}_s(s)) =
k_1 (k_0 - k_2 e_T) s + (k_{-1} + k_2) k_0$. -/
theorem cNullcline_sub_sNullcline_eq (r : ReactionRates) {s : ℝ} (h1 : r.k1 * s + r.km1 ≠ 0)
    (h2 : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    (r.k1 * s + r.km1) * (r.k1 * s + r.km1 + r.k2) * (r.cNullcline s - r.sNullcline s) =
      r.k1 * (r.k0 - r.k2 * r.eT) * s + (r.km1 + r.k2) * r.k0 := by
  rw [cNullcline_apply, sNullcline_apply]
  field_simp [h1, h2]; ring

/-- On $s \ge 0$ under nonnegative parameters, $0 \le \mathcal{N}_c(s) \le e_T$. -/
theorem cNullcline_nonneg_le_eT {r : ReactionRates} (hr : r.IsNonneg) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ r.cNullcline s ∧ r.cNullcline s ≤ r.eT := by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  rw [cNullcline_apply]
  by_cases hden : r.k1 * s + r.km1 + r.k2 = 0
  · rw [hden, div_zero]; exact ⟨le_rfl, heT⟩
  · have hpos : 0 < r.k1 * s + r.km1 + r.k2 := lt_of_le_of_ne (by nlinarith) (Ne.symm hden)
    refine ⟨div_nonneg (by positivity) hpos.le, ?_⟩
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg heT hkm1, mul_nonneg heT hk2]

/-- Monotonicity of $w(s) = \mathcal{N}_c(s)$ on $\{s \mid k_1 s + k_{-1} + k_2 > 0\}$ under
nonnegative parameters. -/
theorem cNullcline_mono {r : ReactionRates} (hr : r.IsNonneg) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (hden : 0 < r.k1 * s₁ + r.km1 + r.k2) :
    r.cNullcline s₁ ≤ r.cNullcline s₂ := by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  have hden2 : 0 < r.k1 * s₂ + r.km1 + r.k2 := by nlinarith
  rw [cNullcline_apply, cNullcline_apply, div_le_div_iff₀ hden hden2]
  have hdiff : r.k1 * r.eT * s₂ * (r.k1 * s₁ + r.km1 + r.k2) -
      r.k1 * r.eT * s₁ * (r.k1 * s₂ + r.km1 + r.k2) =
      r.k1 * r.eT * (r.km1 + r.k2) * (s₂ - s₁) := by ring
  have hnonneg : 0 ≤ r.k1 * r.eT * (r.km1 + r.k2) * (s₂ - s₁) := by
    have h1 : 0 ≤ r.k1 * r.eT := mul_nonneg hk1 heT
    have h2 : 0 ≤ r.km1 + r.k2 := add_nonneg hkm1 hk2
    have h3 : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs
    positivity
  linarith

/-- **Lemma (``), part (a), supercritical ($k_0 > k_2 e_T$)**:
For all $s \ge 0$, the $c$-nullcline lies strictly above the $s$-nullcline, and $(s, w(s)) \in W_1$
for every $s \ge 0$ (so $W_1$ is unbounded as $s \to \infty$). -/
theorem sNullcline_lt_cNullcline_of_k0_gt {r : ReactionRates} (hr : r.IsPos)
    (hcap : r.k2 * r.eT < r.k0) {s : ℝ} (hs : 0 ≤ s) :
    r.sNullcline s < r.cNullcline s := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, _, hk1, hk2, hkm1⟩
  have h1 : 0 < r.k1 * s + r.km1 := by nlinarith
  have h2 : 0 < r.k1 * s + r.km1 + r.k2 := by nlinarith
  have hprod : 0 < (r.k1 * s + r.km1) * (r.k1 * s + r.km1 + r.k2) := mul_pos h1 h2
  have hid := r.cNullcline_sub_sNullcline_eq h1.ne' h2.ne'
  have hrhs : 0 < r.k1 * (r.k0 - r.k2 * r.eT) * s + (r.km1 + r.k2) * r.k0 := by
    have hpos1 : 0 ≤ r.k1 * (r.k0 - r.k2 * r.eT) * s :=
      mul_nonneg (mul_nonneg hk1.le (by linarith)) hs
    have hpos2 : 0 < (r.km1 + r.k2) * r.k0 := mul_pos (add_pos hkm1 hk2) hk0
    linarith
  have hdiff : 0 < r.cNullcline s - r.sNullcline s := by nlinarith
  linarith

/-- In the supercritical regime $k_0 > k_2 e_T$, the upper boundary $(s, w(s))$ lies in $W_1$
for every $s \ge 0$. -/
theorem wedge_unbounded_of_k0_gt {r : ReactionRates} (hr : r.IsPos) (hcap : r.k2 * r.eT < r.k0)
    {s : ℝ} (hs : 0 ≤ s) :
    (s, r.cNullcline s) ∈ r.wedge := by
  rw [mem_wedge_iff]
  refine ⟨hs, max_le (cNullcline_nonneg_le_eT hr.isNonneg hs).1
    (r.sNullcline_lt_cNullcline_of_k0_gt hr hcap hs).le, le_rfl⟩

/-- **Lemma (``), part (a), subcritical ($k_0 < k_2 e_T$), crossing**:
Both nullclines pass through the positive stationary point $P_0 = (\widehat{s}, \widehat{c})$. -/
theorem nullclines_eq_at_stationaryPt {r : ReactionRates} (hr : r.IsPos)
    (hcap : r.k0 < r.k2 * r.eT) :
    r.cNullcline r.stationaryPt.1 = r.stationaryPt.2 ∧
    r.sNullcline r.stationaryPt.1 = r.stationaryPt.2 := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hdiff : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hcap
  have hs_pos : 0 < r.stationaryPt.1 := by
    rw [stationaryPt_fst]
    exact div_pos (mul_pos (by linarith) hk0) (mul_pos hk1 hdiff)
  have h1 : 0 < r.k1 * r.stationaryPt.1 + r.km1 := by nlinarith
  have h2 : 0 < r.k1 * r.stationaryPt.1 + r.km1 + r.k2 := by nlinarith
  rw [cNullcline_apply, sNullcline_apply]
  constructor
  · rw [div_eq_iff h2.ne', stationaryPt_fst, stationaryPt_snd]
    set D : ℝ := r.k2 * r.eT - r.k0
    have hD : D ≠ 0 := hdiff.ne'
    field_simp [hk1.ne', hk2.ne', hD]; dsimp only [D]; ring
  · rw [div_eq_iff h1.ne', stationaryPt_fst, stationaryPt_snd]
    set D : ℝ := r.k2 * r.eT - r.k0
    have hD : D ≠ 0 := hdiff.ne'
    field_simp [hk1.ne', hk2.ne', hD]; dsimp only [D]; ring

/-- **Lemma (``), part (a), subcritical ($k_0 < k_2 e_T$), bounds on $W_1$**:
Every $(s, c) \in W_1$ satisfies $s \le \widehat{s}$ and $c \le \widehat{c}$. -/
theorem wedge_le_stationaryPt_of_k0_lt {r : ReactionRates} (hr : r.IsPos)
    (hcap : r.k0 < r.k2 * r.eT) {x : ℝ × ℝ} (hx : x ∈ r.wedge) :
    x.1 ≤ r.stationaryPt.1 ∧ x.2 ≤ r.stationaryPt.2 := by
  rw [mem_wedge_iff] at hx
  rcases hx with ⟨hs0, hlow, hup⟩
  have hr' := hr
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hdiff : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hcap
  have h1 : 0 < r.k1 * x.1 + r.km1 := by nlinarith
  have h2 : 0 < r.k1 * x.1 + r.km1 + r.k2 := by nlinarith
  have hle_diff : 0 ≤ r.cNullcline x.1 - r.sNullcline x.1 := by
    linarith [le_max_right (0 : ℝ) (r.sNullcline x.1)]
  have hid := r.cNullcline_sub_sNullcline_eq h1.ne' h2.ne'
  have hrhs : 0 ≤ r.k1 * (r.k0 - r.k2 * r.eT) * x.1 + (r.km1 + r.k2) * r.k0 := by
    nlinarith [mul_pos h1 h2]
  have hs_le : x.1 ≤ r.stationaryPt.1 := by
    rw [stationaryPt_fst, le_div_iff₀ (mul_pos hk1 hdiff)]
    linarith
  have hc_le : x.2 ≤ r.stationaryPt.2 := by
    have hmono := cNullcline_mono hr'.isNonneg hs_le (by nlinarith)
    have hcross := (nullclines_eq_at_stationaryPt hr' hcap).1
    linarith
  exact ⟨hs_le, hc_le⟩

/-- **Lemma (``), part (b), rate bounds**: On $W_1$ under nonnegative
parameters, $0 \le \dot{s} \le k_0$ and $0 \le \dot{c}$. -/
theorem sDot_nonneg_le_k0_on_wedge {r : ReactionRates} (hr : r.IsNonneg) {x : ℝ × ℝ}
    (hx : x ∈ r.wedge) :
    0 ≤ r.sDot x.1 x.2 ∧ r.sDot x.1 x.2 ≤ r.k0 := by
  rw [mem_wedge_iff] at hx
  rcases hx with ⟨hs0, hlow, hup⟩
  rw [isNonneg_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hs_nonneg : 0 ≤ r.sDot x.1 x.2 := by
    by_cases h1 : r.k1 * x.1 + r.km1 = 0
    · have hk1x : r.k1 * x.1 = 0 := by nlinarith
      have hkm10 : r.km1 = 0 := by nlinarith
      rw [sDot_apply]
      have hmul : r.k1 * (r.eT - x.2) * x.1 = (r.k1 * x.1) * (r.eT - x.2) := by ring
      rw [hmul, hk1x, hkm10]; linarith
    · have h1pos : 0 < r.k1 * x.1 + r.km1 := lt_of_le_of_ne (by nlinarith) (Ne.symm h1)
      exact (r.sDot_nonneg_iff h1pos x.2).mpr ((le_max_right 0 (r.sNullcline x.1)).trans hlow)
  have hc_nonneg : 0 ≤ r.cDot x.1 x.2 := by
    by_cases h2 : r.k1 * x.1 + r.km1 + r.k2 = 0
    · have hk1x : r.k1 * x.1 = 0 := by nlinarith
      have hkm10 : r.km1 = 0 := by nlinarith
      have hk20 : r.k2 = 0 := by nlinarith
      rw [cDot_apply]
      have hmul : r.k1 * (r.eT - x.2) * x.1 = (r.k1 * x.1) * (r.eT - x.2) := by ring
      rw [hmul, hk1x, hkm10, hk20]; ring_nf; exact le_rfl
    · have h2pos : 0 < r.k1 * x.1 + r.km1 + r.k2 := lt_of_le_of_ne (by nlinarith) (Ne.symm h2)
      exact (r.cDot_nonneg_iff h2pos x.2).mpr hup
  have hc0 : 0 ≤ x.2 := (le_max_left 0 (r.sNullcline x.1)).trans hlow
  have hsum := r.sDot_add_cDot x.1 x.2
  refine ⟨hs_nonneg, ?_⟩
  nlinarith

/-- Nonnegativity of $\dot{c}$ throughout $W_1$ under nonnegative parameters. -/
theorem cDot_nonneg_on_wedge {r : ReactionRates} (hr : r.IsNonneg) {x : ℝ × ℝ}
    (hx : x ∈ r.wedge) : 0 ≤ r.cDot x.1 x.2 := by
  rw [mem_wedge_iff] at hx
  rcases hx with ⟨hs0, _, hup⟩
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, _, hk1, hk2, hkm1⟩
  by_cases h2 : r.k1 * x.1 + r.km1 + r.k2 = 0
  · have hk1x : r.k1 * x.1 = 0 := by nlinarith
    have hkm10 : r.km1 = 0 := by nlinarith
    have hk20 : r.k2 = 0 := by nlinarith
    rw [cDot_apply]
    have hmul : r.k1 * (r.eT - x.2) * x.1 = (r.k1 * x.1) * (r.eT - x.2) := by ring
    rw [hmul, hk1x, hkm10, hk20]; ring_nf; exact le_rfl
  · have h2pos : 0 < r.k1 * x.1 + r.km1 + r.k2 := lt_of_le_of_ne (by nlinarith) (Ne.symm h2)
    exact (r.cDot_nonneg_iff h2pos x.2).mpr hup

/-- **Section 4.3, line 485**: Under positive parameters, everywhere in the strict interior of
the wedge $W_1$ ($s \ge 0$, $\max(0, \mathcal{N}_s(s)) < c < w(s)$), both $\dot{s} > 0$ and
$\dot{c} > 0$. -/
theorem sDot_pos_cDot_pos_on_interior_wedge {r : ReactionRates} (hr : r.IsPos) {s c : ℝ}
    (hs : 0 ≤ s) (hlow : max 0 (r.sNullcline s) < c) (hup : c < r.cNullcline s) :
    0 < r.sDot s c ∧ 0 < r.cDot s c := by
  rw [isPos_iff] at hr
  rcases hr with ⟨_, _, hk1, hk2, hkm1⟩
  have h1 : 0 < r.k1 * s + r.km1 := by nlinarith
  have h2 : 0 < r.k1 * s + r.km1 + r.k2 := by nlinarith
  have hsc : r.sNullcline s < c := lt_of_le_of_lt (le_max_right _ _) hlow
  refine ⟨?_, ?_⟩
  · rw [r.sDot_factorization h1.ne' c]
    exact mul_pos h1 (sub_pos.mpr hsc)
  · rw [r.cDot_factorization h2.ne' c]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr h2) (sub_neg.mpr hup)

private theorem hasDerivAt_sq_min_zero (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[𝓝 u] (fun x : ℝ ↦ x ^ 2) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by simp [min_eq_left (le_of_lt hx)]
    simpa [min_eq_left hlt.le] using ((hasDerivAt_pow 2 u).congr_of_eventuallyEq hev)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, zero_add]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) ?_
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    intro t
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    by_cases ht : t = 0
    · simp [ht]
    · rcases le_or_gt t 0 with hle | hgt
      · rw [min_eq_left hle, sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
      · simp [min_eq_right hgt.le]
  · have hev : (fun x : ℝ ↦ (min x 0) ^ 2) =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by simp [min_eq_right (le_of_lt hx)]
    simpa [min_eq_right hgt.le] using ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)

private theorem continuous_sq_min_zero : Continuous fun x : ℝ ↦ (min x 0) ^ 2 :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_sq_min_zero u).continuousAt

private lemma sol_in_strip_on_Icc {r : ReactionRates} (hr : r.IsNonneg) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ r.invariantStrip) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, x t ∈ r.invariantStrip := by
  rw [isNonneg_iff] at hr
  rw [mem_invariantStrip_iff] at hx₀
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hcont : ContinuousOn x (Icc 0 T) := hx.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  have hbd : ∀ t ∈ Icc 0 T, |(x t).1| ≤ M ∧ |(x t).2| ≤ M := fun t ht ↦ by
    have h := hM t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  let K : ℝ := 2 * (r.k1 * (r.eT + M) + r.km1 + r.k2 + r.k1 * M) + r.km1 + r.k1 * r.eT + 1
  let gQ : ℝ → ℝ := fun t ↦ (min (x t).1 0) ^ 2 + (min (x t).2 0) ^ 2
  have hgQ_zero : ∀ t ∈ Icc 0 T, gQ t = 0 := fun t ht ↦ by
    refine TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := 0) (b := T) (C := K) (E := gQ)
      ?_ ?_ ?_ (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ht
    · exact (continuous_sq_min_zero.comp_continuousOn (ContinuousOn.fst hcont)).add
        (continuous_sq_min_zero.comp_continuousOn (ContinuousOn.snd hcont))
    · intro τ hτ
      obtain ⟨hsd, hcd⟩ := coord_hasDerivAt_of_sol hx hτ.1
      exact (((hasDerivAt_sq_min_zero _).comp τ hsd).add
        ((hasDerivAt_sq_min_zero _).comp τ hcd)).differentiableAt
    · simp only [gQ, hx.apply_zero, min_eq_right hx₀.1, min_eq_right hx₀.2.1]; ring
    · intro τ hτ
      obtain ⟨hsd, hcd⟩ := coord_hasDerivAt_of_sol hx hτ.1
      have hd := ((hasDerivAt_sq_min_zero (x τ).1).comp τ hsd).add
        ((hasDerivAt_sq_min_zero (x τ).2).comp τ hcd)
      have hdg : HasDerivAt gQ
          (2 * min (x τ).1 0 * r.sDot (x τ).1 (x τ).2 +
            2 * min (x τ).2 0 * r.cDot (x τ).1 (x τ).2) τ := hd
      rw [hdg.deriv]
      set s := (x τ).1; set c := (x τ).2
      set sm := min s 0; set cm := min c 0
      have hsm_le0 : sm ≤ 0 := min_le_right s 0
      have hcm_le0 : cm ≤ 0 := min_le_right c 0
      have hsM : |s| ≤ M := (hbd τ (Ioo_subset_Icc_self hτ)).1
      have hcM : |c| ≤ M := (hbd τ (Ioo_subset_Icc_self hτ)).2
      have hterm1 : 2 * sm * r.sDot s c ≤
          2 * (r.k1 * (r.eT + M)) * sm ^ 2 + 2 * r.km1 * (sm * cm) := by
        by_cases hs0 : s ≤ 0
        · have hsm : sm = s := min_eq_left hs0
          rw [sDot_apply]
          have h1 : 2 * sm * r.k0 ≤ 0 := by nlinarith
          have h2 : -(2 * sm * (r.k1 * (r.eT - c) * s)) ≤ 2 * (r.k1 * (r.eT + M)) * sm ^ 2 := by
            have hc_ge : -(r.eT + M) ≤ r.eT - c := by linarith [(abs_le.mp hcM).2]
            have heq : -(2 * sm * (r.k1 * (r.eT - c) * s)) = -2 * r.k1 * (r.eT - c) * sm ^ 2 := by
              rw [hsm]; ring
            rw [heq]; nlinarith [mul_nonneg hk1 (sq_nonneg sm)]
          have h3 : 2 * sm * (r.km1 * c) ≤ 2 * r.km1 * (sm * cm) := by
            have : 2 * r.km1 * sm ≤ 0 := by nlinarith
            nlinarith [min_le_left c 0]
          linarith
        · rw [show sm = 0 from min_eq_right (le_of_not_ge hs0)]; simp
      have hterm2 : 2 * cm * r.cDot s c ≤
          2 * (r.km1 + r.k2 + r.k1 * M) * cm ^ 2 + 2 * (r.k1 * r.eT) * (sm * cm) := by
        by_cases hc0 : c ≤ 0
        · have hcm : cm = c := min_eq_left hc0
          rw [cDot_apply]
          have h1 : 2 * cm * (r.k1 * r.eT * s) ≤ 2 * (r.k1 * r.eT) * (sm * cm) := by
            have : 2 * (r.k1 * r.eT) * cm ≤ 0 := by nlinarith [mul_nonneg hk1 heT]
            nlinarith [min_le_left s 0]
          have h2 : -(2 * cm * (r.k1 * c * s)) ≤ 2 * (r.k1 * M) * cm ^ 2 := by
            have hs_ge : -M ≤ s := (abs_le.mp hsM).1
            have heq : -(2 * cm * (r.k1 * c * s)) = -2 * r.k1 * s * cm ^ 2 := by
              rw [hcm]; ring
            rw [heq]; nlinarith [mul_nonneg hk1 (sq_nonneg cm)]
          have h3 : -(2 * cm * ((r.km1 + r.k2) * c)) ≤ 2 * (r.km1 + r.k2) * cm ^ 2 := by
            have heq : -(2 * cm * ((r.km1 + r.k2) * c)) = -2 * (r.km1 + r.k2) * cm ^ 2 := by
              rw [hcm]; ring
            rw [heq]; nlinarith [mul_nonneg (add_nonneg hkm1 hk2) (sq_nonneg cm)]
          linarith
        · rw [show cm = 0 from min_eq_right (le_of_not_ge hc0)]; simp
      have hcross : 2 * (sm * cm) ≤ sm ^ 2 + cm ^ 2 := by nlinarith [sq_nonneg (sm - cm)]
      have hcomb : 2 * (r.km1 + r.k1 * r.eT) * (sm * cm) ≤
          (r.km1 + r.k1 * r.eT) * (sm ^ 2 + cm ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hcross (add_nonneg hkm1 (mul_nonneg hk1 heT))
        linarith
      have hsm_bd : (2 * (r.k1 * (r.eT + M)) + (r.km1 + r.k1 * r.eT)) * sm ^ 2 ≤ K * sm ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [K]; nlinarith [mul_nonneg hk1 hM0])
          (sq_nonneg sm)
      have hcm_bd : (2 * (r.km1 + r.k2 + r.k1 * M) + (r.km1 + r.k1 * r.eT)) * cm ^ 2 ≤
          K * cm ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by dsimp only [K]; nlinarith [mul_nonneg hk1 hM0, mul_nonneg hk1 heT])
          (sq_nonneg cm)
      dsimp only [gQ]
      linarith
  have hQ : ∀ t ∈ Icc 0 T, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 := fun t ht ↦ by
    have h0 := hgQ_zero t ht
    have h1 : min (x t).1 0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (min (x t).2 0)])
    have h2 : min (x t).2 0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (min (x t).1 0), sq_nonneg (min (x t).2 0)])
    exact ⟨by linarith [min_le_left (x t).1 0], by linarith [min_le_left (x t).2 0]⟩
  let gW : ℝ → ℝ := fun t ↦ (min (r.eT - (x t).2) 0) ^ 2
  have hgW_zero : ∀ t ∈ Icc 0 T, gW t = 0 := fun t ht ↦ by
    refine TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := 0) (b := T) (C := 0) (E := gW)
      ?_ ?_ ?_ (fun _ _ ↦ sq_nonneg _) ?_ ht
    · exact continuous_sq_min_zero.comp_continuousOn
        (continuousOn_const.sub (ContinuousOn.snd hcont))
    · intro τ hτ
      have hcd := (coord_hasDerivAt_of_sol hx hτ.1).2
      exact ((hasDerivAt_sq_min_zero _).comp τ ((hasDerivAt_const τ r.eT).sub hcd)).differentiableAt
    · simp only [gW, hx.apply_zero, min_eq_right (sub_nonneg.mpr hx₀.2.2)]; ring
    · intro τ hτ
      have hcd := (coord_hasDerivAt_of_sol hx hτ.1).2
      have hd := (hasDerivAt_sq_min_zero (r.eT - (x τ).2)).comp τ
        ((hasDerivAt_const τ r.eT).sub hcd)
      have hdw : HasDerivAt gW (2 * min (r.eT - (x τ).2) 0 * (0 - r.cDot (x τ).1 (x τ).2)) τ := hd
      rw [hdw.deriv, zero_mul]
      set d : ℝ := r.eT - (x τ).2
      by_cases hdle : d ≤ 0
      · rw [min_eq_left hdle]
        have hQτ := hQ τ (Ioo_subset_Icc_self hτ)
        have hc_le : r.cDot (x τ).1 (x τ).2 ≤ 0 := by
          rw [cDot_apply]
          have h1 : r.k1 * (r.eT - (x τ).2) * (x τ).1 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk1 hdle) hQτ.1
          nlinarith [mul_nonneg (add_nonneg hkm1 hk2) hQτ.2]
        nlinarith
      · rw [min_eq_right (le_of_not_ge hdle)]; ring_nf; exact le_rfl
  intro t ht
  have hQ_t := hQ t ht
  have hm : min (r.eT - (x t).2) 0 = 0 := sq_eq_zero_iff.mp (hgW_zero t ht)
  exact mem_invariantStrip_iff.mpr ⟨hQ_t.1, hQ_t.2, by linarith [min_le_left (r.eT - (x t).2) 0]⟩

private lemma wedge_boundary_c_le_zero {r : ReactionRates} (hk1 : 0 ≤ r.k1)
    (hkm10 : r.km1 = 0) (hk20 : r.k2 = 0) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {t : ℝ} (ht : 0 ≤ t)
    (hx_nonneg : ∀ τ ∈ Icc 0 t, 0 ≤ (x τ).1)
    (hs_nonneg : ∀ τ ∈ Icc 0 t, 0 ≤ r.sDot (x τ).1 (x τ).2)
    (hk1x : r.k1 * (x t).1 = 0) (hx0_c : (x 0).2 ≤ r.cNullcline (x 0).1) :
    (x t).2 ≤ 0 := by
  rcases eq_or_lt_of_le ht with rfl | h0t
  · have hx0_cw0 : r.cNullcline (x 0).1 = 0 := by
      rw [cNullcline_apply]
      have hmul : r.k1 * r.eT * (x 0).1 = (r.k1 * (x 0).1) * r.eT := by ring
      rw [hmul, hk1x, zero_mul, hkm10, hk20]; simp
    linarith
  have hcont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
  have hs_mono : MonotoneOn (fun τ ↦ (x τ).1) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (ContinuousOn.fst hcont)
      (f' := fun τ ↦ r.sDot (x τ).1 (x τ).2) ?_ ?_
    · intro τ hτ
      have hτ_oo : τ ∈ Ioo 0 t := by rwa [interior_Icc] at hτ
      exact (coord_hasDerivAt_of_sol hx hτ_oo.1).1.hasDerivWithinAt
    · intro τ hτ
      exact hs_nonneg τ (interior_subset hτ)
  have hc_eq0 : (x t).2 = (x 0).2 := by
    have hu_cont : ContinuousOn (fun τ ↦ (x τ).2 - (x 0).2) (Icc 0 t) :=
      (ContinuousOn.snd hcont).sub continuousOn_const
    have ha_cont : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 t) := continuousOn_const
    have hzero := eq_zero_of_hasDerivAt_linear hu_cont (sub_self _) ha_cont
      (fun τ hτ ↦ by
        have hcd := (coord_hasDerivAt_of_sol hx hτ.1).2
        refine (hcd.sub_const (x 0).2).congr_deriv ?_
        have hs_le : (x τ).1 ≤ (x t).1 := hs_mono (Ioo_subset_Icc_self hτ) ⟨ht, le_rfl⟩ hτ.2.le
        have hk1τ : r.k1 * (x τ).1 = 0 :=
          le_antisymm (by nlinarith [hk1]) (mul_nonneg hk1 (hx_nonneg τ (Ioo_subset_Icc_self hτ)))
        rw [cDot_apply]
        have hmul : r.k1 * (r.eT - (x τ).2) * (x τ).1 =
            (r.k1 * (x τ).1) * (r.eT - (x τ).2) := by ring
        rw [hmul, hk1τ, hkm10, hk20]; ring)
      t ⟨ht, le_rfl⟩
    linarith
  have hx0_cw0 : r.cNullcline (x 0).1 = 0 := by
    rw [cNullcline_apply]
    have hk1x0 : r.k1 * (x 0).1 = 0 := by
      have hle := hs_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      exact le_antisymm (by nlinarith [hk1]) (mul_nonneg hk1 (hx_nonneg 0 ⟨le_rfl, ht⟩))
    have hmul : r.k1 * r.eT * (x 0).1 = (r.k1 * (x 0).1) * r.eT := by ring
    rw [hmul, hk1x0, zero_mul, zero_div]
  linarith

private lemma cooperative_deriv_step {a b d u1 u2 C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hab : a + b ≤ C) :
    2 * min u1 0 * (-a * u1 + b * u2) + 2 * min u2 0 * (a * u1 - d * u2) ≤
      C * ((min u1 0) ^ 2 + (min u2 0) ^ 2) := by
  set m1 := min u1 0; set m2 := min u2 0
  have hm1_le0 : m1 ≤ 0 := min_le_right _ _
  have hm2_le0 : m2 ≤ 0 := min_le_right _ _
  have hm1_le : m1 ≤ u1 := min_le_left _ _
  have hm2_le : m2 ≤ u2 := min_le_left _ _
  have hterm1 : 2 * m1 * (-a * u1 + b * u2) ≤ 2 * b * (m1 * m2) := by
    by_cases h : u1 ≤ 0
    · have hm1 : m1 = u1 := min_eq_left h
      have hA : 2 * m1 * (-a * u1) = -2 * a * m1 ^ 2 := by rw [hm1]; ring
      have hA0 : -2 * a * m1 ^ 2 ≤ 0 := by nlinarith [sq_nonneg m1]
      have hB : 2 * m1 * (b * u2) ≤ 2 * m1 * (b * m2) := by
        have hneg : 2 * b * m1 ≤ 0 := by nlinarith
        nlinarith
      linarith
    · rw [show m1 = 0 from min_eq_right (le_of_not_ge h)]; simp
  have hterm2 : 2 * m2 * (a * u1 - d * u2) ≤ 2 * a * (m1 * m2) := by
    by_cases h : u2 ≤ 0
    · have hm2 : m2 = u2 := min_eq_left h
      have hD : 2 * m2 * (-d * u2) = -2 * d * m2 ^ 2 := by rw [hm2]; ring
      have hD0 : -2 * d * m2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg m2]
      have hA : 2 * m2 * (a * u1) ≤ 2 * m2 * (a * m1) := by
        have hneg : 2 * a * m2 ≤ 0 := by nlinarith
        nlinarith
      linarith
    · rw [show m2 = 0 from min_eq_right (le_of_not_ge h)]; simp
  have hcross : 2 * (m1 * m2) ≤ m1 ^ 2 + m2 ^ 2 := by nlinarith [sq_nonneg (m1 - m2)]
  have hcomb : (a + b) * (2 * (m1 * m2)) ≤ (a + b) * (m1 ^ 2 + m2 ^ 2) :=
    mul_le_mul_of_nonneg_left hcross (add_nonneg ha hb)
  have hC_step : (a + b) * (m1 ^ 2 + m2 ^ 2) ≤ C * (m1 ^ 2 + m2 ^ 2) :=
    mul_le_mul_of_nonneg_right hab (add_nonneg (sq_nonneg m1) (sq_nonneg m2))
  nlinarith

private lemma wedge_derivs_nonneg_on_Icc {r : ReactionRates} (hr : r.IsNonneg)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ (x 0) x)
    (hx₀ : x 0 ∈ r.wedge) {t : ℝ}
    (hstrip : ∀ τ ∈ Icc 0 t, x τ ∈ r.invariantStrip) :
    ∀ τ ∈ Icc 0 t, 0 ≤ r.sDot (x τ).1 (x τ).2 ∧ 0 ≤ r.cDot (x τ).1 (x τ).2 := by
  have hr' := hr
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  have hcont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let u1 : ℝ → ℝ := fun τ ↦ r.sDot (x τ).1 (x τ).2
  let u2 : ℝ → ℝ := fun τ ↦ r.cDot (x τ).1 (x τ).2
  let g : ℝ → ℝ := fun τ ↦ (min (u1 τ) 0) ^ 2 + (min (u2 τ) 0) ^ 2
  let C : ℝ := r.k1 * r.eT + r.k1 * M + r.km1
  have hg_zero : ∀ τ ∈ Icc 0 t, g τ = 0 := fun τ hτ ↦ by
    refine TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := 0) (b := t) (C := C) (E := g)
      ?_ ?_ ?_ (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ hτ
    · have hsC : ContinuousOn (fun τ ↦ (x τ).1) (Icc 0 t) := ContinuousOn.fst hcont
      have hcC : ContinuousOn (fun τ ↦ (x τ).2) (Icc 0 t) := ContinuousOn.snd hcont
      have hu1C : ContinuousOn u1 (Icc 0 t) := by
        simp only [u1, sDot_def]
        exact (continuousOn_const.sub ((continuousOn_const.mul
          (continuousOn_const.sub hcC)).mul hsC)).add (continuousOn_const.mul hcC)
      have hu2C : ContinuousOn u2 (Icc 0 t) := by
        simp only [u2, cDot_def]
        exact ((continuousOn_const.mul (continuousOn_const.sub hcC)).mul hsC).sub
          (continuousOn_const.mul hcC)
      exact (continuous_sq_min_zero.comp_continuousOn hu1C).add
        (continuous_sq_min_zero.comp_continuousOn hu2C)
    · intro τ hτ
      obtain ⟨hsd, hcd⟩ := coord_hasDerivAt_of_sol hx hτ.1
      have hu1d : DifferentiableAt ℝ u1 τ := by
        simp only [u1, sDot_def]
        exact (((hasDerivAt_const τ r.k0).sub
          ((((hasDerivAt_const τ r.eT).sub hcd).const_mul r.k1).mul hsd)).add
          (hcd.const_mul r.km1)).differentiableAt
      have hu2d : DifferentiableAt ℝ u2 τ := by
        simp only [u2, cDot_def]
        exact (((((hasDerivAt_const τ r.eT).sub hcd).const_mul r.k1).mul hsd).sub
          (hcd.const_mul (r.km1 + r.k2))).differentiableAt
      exact ((hasDerivAt_sq_min_zero (u1 τ)).differentiableAt.comp τ hu1d).add
        ((hasDerivAt_sq_min_zero (u2 τ)).differentiableAt.comp τ hu2d)
    · have hs0 : 0 ≤ u1 0 := (r.sDot_nonneg_le_k0_on_wedge hr' hx₀).1
      have hc0 : 0 ≤ u2 0 := r.cDot_nonneg_on_wedge hr' hx₀
      simp only [g, min_eq_right hs0, min_eq_right hc0]; ring
    · intro τ hτ
      obtain ⟨hsd, hcd⟩ := coord_hasDerivAt_of_sol hx hτ.1
      have hu1d : HasDerivAt u1
          (-r.k1 * (r.eT - (x τ).2) * u1 τ + (r.k1 * (x τ).1 + r.km1) * u2 τ) τ := by
        have h := ((hasDerivAt_const τ r.k0).sub
          ((((hasDerivAt_const τ r.eT).sub hcd).const_mul r.k1).mul hsd)).add
          (hcd.const_mul r.km1)
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
        · simp only [u1, sDot_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        · simp only [u1, u2, sDot_apply, cDot_apply, Pi.sub_apply]; ring
      have hu2d : HasDerivAt u2
          (r.k1 * (r.eT - (x τ).2) * u1 τ - (r.k1 * (x τ).1 + r.km1 + r.k2) * u2 τ) τ := by
        have h := ((((hasDerivAt_const τ r.eT).sub hcd).const_mul r.k1).mul hsd).sub
          (hcd.const_mul (r.km1 + r.k2))
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
        · simp only [u2, cDot_apply, Pi.sub_apply, Pi.mul_apply]
        · simp only [u1, u2, sDot_apply, cDot_apply, Pi.sub_apply]; ring
      have hd : HasDerivAt g
          (2 * min (u1 τ) 0 *
              (-r.k1 * (r.eT - (x τ).2) * u1 τ + (r.k1 * (x τ).1 + r.km1) * u2 τ) +
            2 * min (u2 τ) 0 *
              (r.k1 * (r.eT - (x τ).2) * u1 τ - (r.k1 * (x τ).1 + r.km1 + r.k2) * u2 τ)) τ :=
        ((hasDerivAt_sq_min_zero (u1 τ)).comp τ hu1d).add
          ((hasDerivAt_sq_min_zero (u2 τ)).comp τ hu2d)
      rw [hd.deriv]
      have hst := mem_invariantStrip_iff.mp (hstrip τ (Ioo_subset_Icc_self hτ))
      have ha_nonneg : 0 ≤ r.k1 * (r.eT - (x τ).2) := mul_nonneg hk1 (by linarith [hst.2.2])
      have hb_nonneg : 0 ≤ r.k1 * (x τ).1 + r.km1 := add_nonneg (mul_nonneg hk1 hst.1) hkm1
      have hd_nonneg : 0 ≤ r.k1 * (x τ).1 + r.km1 + r.k2 := add_nonneg hb_nonneg hk2
      have ha_le : r.k1 * (r.eT - (x τ).2) ≤ r.k1 * r.eT := by nlinarith [hk1, hst.2.1]
      have hsM : (x τ).1 ≤ M := by
        have hnorm := hM τ (Ioo_subset_Icc_self hτ)
        rw [Prod.norm_def, Real.norm_eq_abs] at hnorm
        exact (le_abs_self _).trans ((le_max_left _ _).trans hnorm)
      have hab_le : r.k1 * (r.eT - (x τ).2) + (r.k1 * (x τ).1 + r.km1) ≤ C := by
        dsimp only [C]; nlinarith [hk1]
      simpa only [g, neg_mul] using cooperative_deriv_step
        (u1 := u1 τ) (u2 := u2 τ) ha_nonneg hb_nonneg hd_nonneg hab_le
  intro τ hτ
  have h0 := hg_zero τ hτ
  have h1 : min (u1 τ) 0 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (min (u1 τ) 0), sq_nonneg (min (u2 τ) 0)])
  have h2 : min (u2 τ) 0 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (min (u1 τ) 0), sq_nonneg (min (u2 τ) 0)])
  exact ⟨by linarith [min_le_left (u1 τ) 0], by linarith [min_le_left (u2 τ) 0]⟩

/-- **Lemma (``), part (b)**: The wedge $W_1$ is positively invariant for
system \eqref{mmo} under nonnegative parameters (proved via the cooperative system for
$(u_1, u_2) = (\dot{s}, \dot{c})$). -/
theorem isPositivelyInvariant_wedge {r : ReactionRates} (hr : r.IsNonneg) :
    ODE.IsPositivelyInvariant r.field r.wedge := by
  have hr' := hr
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, _, hk1, hk2, hkm1⟩
  intro x hx hx₀ t ht
  have hx₀_mem : x 0 ∈ r.wedge := hx₀
  rw [mem_wedge_iff] at hx₀_mem
  have hx₀_strip : x 0 ∈ r.invariantStrip := mem_invariantStrip_iff.mpr ⟨hx₀_mem.1,
    (le_max_left 0 (r.sNullcline (x 0).1)).trans hx₀_mem.2.1,
    hx₀_mem.2.2.trans (cNullcline_nonneg_le_eT hr' hx₀_mem.1).2⟩
  have hstrip := sol_in_strip_on_Icc hr' hx₀_strip hx ht
  have hu_nonneg := wedge_derivs_nonneg_on_Icc hr' hx hx₀ hstrip
  have hst_t := mem_invariantStrip_iff.mp (hstrip t ⟨ht, le_rfl⟩)
  have hu_t := hu_nonneg t ⟨ht, le_rfl⟩
  have hk1x_nonneg : 0 ≤ r.k1 * (x t).1 := mul_nonneg hk1 hst_t.1
  rw [mem_wedge_iff]
  refine ⟨hst_t.1, max_le hst_t.2.1 ?_, ?_⟩
  · by_cases h1 : r.k1 * (x t).1 + r.km1 = 0
    · have hsN : r.sNullcline (x t).1 = 0 := by rw [sNullcline_apply, h1, div_zero]
      rw [hsN]; exact hst_t.2.1
    · have h1pos : 0 < r.k1 * (x t).1 + r.km1 :=
        lt_of_le_of_ne (add_nonneg hk1x_nonneg hkm1) (Ne.symm h1)
      exact (r.sDot_nonneg_iff h1pos (x t).2).mp hu_t.1
  · by_cases h2 : r.k1 * (x t).1 + r.km1 + r.k2 = 0
    · have hk1x : r.k1 * (x t).1 = 0 := by linarith
      have hkm10 : r.km1 = 0 := by linarith
      have hk20 : r.k2 = 0 := by linarith
      have hcw0 : r.cNullcline (x t).1 = 0 := by rw [cNullcline_apply, h2, div_zero]
      rw [hcw0]
      exact wedge_boundary_c_le_zero hk1 hkm10 hk20 hx ht
        (fun τ hτ ↦ (mem_invariantStrip_iff.mp (hstrip τ hτ)).1)
        (fun τ hτ ↦ (hu_nonneg τ hτ).1) hk1x hx₀_mem.2.2
    · have h2pos : 0 < r.k1 * (x t).1 + r.km1 + r.k2 :=
        lt_of_le_of_ne (add_nonneg (add_nonneg hk1x_nonneg hkm1) hk2) (Ne.symm h2)
      exact (r.cDot_nonneg_iff h2pos (x t).2).mp hu_t.2

/-- **Remark (``, first assertion)**: Under positive parameters, the existence of
a strictly positive stationary point $x = (s, c)$ forces $k_0 < k_2 e_T$; hence $k_0$ is bounded
by $k_2 e_T$ and vanishes proportionally as $e_T \to 0^+$. -/
theorem rmk1_small_eT_implies_small_k0 {r : ReactionRates} (hr : r.IsPos) {x : ℝ × ℝ}
    (hx : r.field x = 0) (hs : 0 < x.1) (hc : 0 < x.2) :
    r.k0 < r.k2 * r.eT ∧ ∀ ε > 0, r.eT ≤ ε / r.k2 → r.k0 < ε := by
  rw [isPos_iff] at hr
  rcases hr with ⟨_, _, hk1, hk2, hkm1⟩
  have hfx : (r.sDot x.1 x.2, r.cDot x.1 x.2) = (0, 0) := by
    simpa [field_apply] using hx
  have hs0 : r.sDot x.1 x.2 = 0 := congrArg Prod.fst hfx
  have hc0 : r.cDot x.1 x.2 = 0 := congrArg Prod.snd hfx
  have hsum : r.k0 - r.k2 * x.2 = 0 := by
    have := r.sDot_add_cDot x.1 x.2
    linarith
  have hk0_eq : r.k0 = r.k2 * x.2 := by linarith
  have hc_lt : x.2 < r.eT := by
    rw [cDot_apply] at hc0
    have hk1x : 0 < r.k1 * x.1 := mul_pos hk1 hs
    have hprod : 0 < (r.eT - x.2) * (r.k1 * x.1) := by
      have hpos : 0 < (r.km1 + r.k2) * x.2 := mul_pos (add_pos hkm1 hk2) hc
      linarith
    have heT_sub : 0 < r.eT - x.2 := pos_of_mul_pos_left hprod hk1x.le
    linarith
  have hk0_lt : r.k0 < r.k2 * r.eT := by
    rw [hk0_eq]
    exact mul_lt_mul_of_pos_left hc_lt hk2
  refine ⟨hk0_lt, fun ε hε heT_le ↦ ?_⟩
  have hle : r.k2 * r.eT ≤ ε := by
    calc r.k2 * r.eT ≤ r.k2 * (ε / r.k2) := mul_le_mul_of_nonneg_left heT_le hk2.le
      _ = ε := mul_div_cancel₀ ε hk2.ne'
  linarith

/-- **Remark (``, second assertion)**: Unlike smallness of $e_T$, arbitrarily small
$k_1$ together with a positive stationary point does not constrain $k_0$ to be small: for any
$\delta > 0$ and any threshold $K > 0$, there exist positive parameters with $k_1 < \delta$,
$K < k_0$, and a unique stationary point in the open first quadrant. -/
theorem rmk1_small_k1_not_implies_small_k0 {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ r : ReactionRates, r.IsPos ∧ r.k1 < δ ∧ K < r.k0 ∧
      r.field r.stationaryPt = 0 ∧ 0 < r.stationaryPt.1 ∧ 0 < r.stationaryPt.2 := by
  let r : ReactionRates := ⟨K + 1, K + 2, min (δ / 2) 1, 1, 1⟩
  have hr : r.IsPos := by
    rw [isPos_iff]
    exact ⟨by positivity, by positivity, lt_min (half_pos hδ) one_pos, one_pos, one_pos⟩
  have hk1_pos : 0 < r.k1 := (isPos_iff.mp hr).2.2.1
  have hcap : r.k2 * r.eT - r.k0 = 1 := by dsimp [r]; ring
  have hf0 : r.field r.stationaryPt = 0 := by
    rw [field_apply, Prod.mk_eq_zero]
    constructor
    · rw [sDot_apply, stationaryPt_fst, stationaryPt_snd, hcap]
      have hk1_ne : r.k1 ≠ 0 := hk1_pos.ne'
      have hk2_ne : r.k2 ≠ 0 := by dsimp [r]; norm_num
      field_simp [hk1_ne, hk2_ne]; ring
    · rw [cDot_apply, stationaryPt_fst, stationaryPt_snd, hcap]
      have hk1_ne : r.k1 ≠ 0 := hk1_pos.ne'
      have hk2_ne : r.k2 ≠ 0 := by dsimp [r]; norm_num
      field_simp [hk1_ne, hk2_ne]; ring
  have hs_pos : 0 < r.stationaryPt.1 := by
    rw [stationaryPt_fst, hcap, mul_one]
    exact div_pos (by dsimp [r]; positivity) hk1_pos
  have hc_pos : 0 < r.stationaryPt.2 := by
    rw [stationaryPt_snd]
    exact div_pos (by dsimp [r]; positivity) (by dsimp [r]; norm_num)
  exact ⟨r, hr, (min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ), by dsimp [r]; linarith,
    hf0, hs_pos, hc_pos⟩

/-! ### 3. Section 4.4: Direct Grönwall Estimate and Dimensionless Scaling -/

/-- Fast exponential relaxation rate $\tau_0 = k_{-1} + k_2$ (Section 4.4, line 508). -/
def tau0 (r : ReactionRates) : ℝ := r.km1 + r.k2

theorem tau0_def (r : ReactionRates) : r.tau0 = r.km1 + r.k2 := by rfl

/-- Nullcline slope bound $\varepsilon_c = k_1 e_T / (k_{-1} + k_2)$ (Section 4.4, line 515). -/
noncomputable def epsC (r : ReactionRates) : ℝ := r.k1 * r.eT / (r.km1 + r.k2)

theorem epsC_def (r : ReactionRates) : r.epsC = r.k1 * r.eT / (r.km1 + r.k2) := by rfl

/-- Dimensional error parameter $\varepsilon^* = k_0 k_1 e_T / (k_{-1} + k_2)^2$
(eq. \eqref{eq:epsilonstar}). -/
noncomputable def epsStar (r : ReactionRates) : ℝ :=
  r.k0 * r.k1 * r.eT / (r.km1 + r.k2) ^ 2

theorem epsStar_def (r : ReactionRates) :
    r.epsStar = r.k0 * r.k1 * r.eT / (r.km1 + r.k2) ^ 2 := by rfl

/-- Dimensionless validity qualifier $\varepsilon_o = k_2 e_T / (K_M (k_{-1} + k_2))$
(eq. \eqref{epsilon}). -/
noncomputable def epsO (r : ReactionRates) : ℝ :=
  r.k2 * r.eT / (r.km * (r.km1 + r.k2))

theorem epsO_def (r : ReactionRates) : r.epsO = r.k2 * r.eT / (r.km * (r.km1 + r.k2)) := by rfl

private lemma hasDerivAt_cNullcline_of_ne (r : ReactionRates) {s : ℝ}
    (hden : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    HasDerivAt r.cNullcline
      (r.k1 * r.eT * (r.km1 + r.k2) / (r.k1 * s + r.km1 + r.k2) ^ 2) s := by
  rw [cNullcline_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ r.k1 * r.eT * x) (r.k1 * r.eT) s := by
    simpa using (hasDerivAt_id' s).const_mul (r.k1 * r.eT)
  have h2 : HasDerivAt (fun x : ℝ ↦ r.k1 * x + r.km1 + r.k2) r.k1 s := by
    simpa using (((hasDerivAt_id' s).const_mul r.k1).add_const r.km1).add_const r.k2
  refine (h1.div h2 hden).congr_deriv ?_
  field_simp [hden]; ring

/-- **Section 4.4, line 511**: For nonnegative parameters with $\tau_0 = k_{-1} + k_2 > 0$ and
$s \ge 0$, the derivative of the $c$-nullcline satisfies
$0 \le w'(s) \le \varepsilon_c = k_1 e_T / (k_{-1} + k_2)$. -/
theorem cNullclineDeriv_nonneg_le_epsC {r : ReactionRates} (hr : r.IsNonneg) (hτ : 0 < r.tau0)
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv r.cNullcline s ∧ deriv r.cNullcline s ≤ r.epsC := by
  rw [tau0_def] at hτ
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  have hden : 0 < r.k1 * s + r.km1 + r.k2 := by nlinarith
  have hd := r.hasDerivAt_cNullcline_of_ne hden.ne'
  rw [hd.deriv, epsC_def]
  refine ⟨div_nonneg (by positivity) (sq_nonneg _), ?_⟩
  have hsq : (r.km1 + r.k2) ^ 2 ≤ (r.k1 * s + r.km1 + r.k2) ^ 2 :=
    pow_le_pow_left₀ hτ.le (by nlinarith) 2
  rw [div_le_div_iff₀ (pow_pos hden 2) hτ]
  have heq : r.k1 * r.eT * (r.km1 + r.k2) * (r.km1 + r.k2) =
      r.k1 * r.eT * (r.km1 + r.k2) ^ 2 := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hk1 heT)

/-- **Section 4.4, Proposition (lines 534--543), general Grönwall estimate**:
Along any forward solution of \eqref{mmo} remaining in $\{s \ge 0\}$ with $|\dot{s}| \le v$, the
deviation $L(t) = |c(t) - w(s(t))|$ satisfies
$$
  L(t)^2 \le L(0)^2 e^{-\tau_0 t} + \left(\frac{\varepsilon_c v}{\tau_0}\right)^2
    (1 - e^{-\tau_0 t}) \qquad \forall t \ge 0.
$$ -/
theorem qss_gronwall_estimate {r : ReactionRates} (hr : r.IsNonneg) (hτ : 0 < r.tau0)
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x)
    (hpos : ∀ t ≥ 0, 0 ≤ (x t).1) {v : ℝ} (hv : ∀ t ≥ 0, |r.sDot (x t).1 (x t).2| ≤ v)
    {t : ℝ} (ht : 0 ≤ t) :
    ((x t).2 - r.cNullcline (x t).1) ^ 2 ≤
      ((x 0).2 - r.cNullcline (x 0).1) ^ 2 * Real.exp (-r.tau0 * t) +
        (r.epsC * v / r.tau0) ^ 2 * (1 - Real.exp (-r.tau0 * t)) := by
  have hr' := hr
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  have hτ' : 0 < r.km1 + r.k2 := by rwa [← tau0_def]
  let L : ℝ → ℝ := fun τ ↦ (x τ).2 - r.cNullcline (x τ).1
  let B : ℝ := (r.epsC * v / r.tau0) ^ 2
  let g : ℝ → ℝ := fun τ ↦ Real.exp (r.tau0 * τ) * (L τ ^ 2 - B)
  have hL_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt L
        (r.cDot (x τ).1 (x τ).2 - deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2)
        (Ici 0) τ := fun τ hτ_mem ↦ by
    have hden : 0 < r.k1 * (x τ).1 + r.km1 + r.k2 := by
      nlinarith [hk1, hpos τ hτ_mem]
    have hx_d := hx.hasDerivWithinAt hτ_mem
    rw [field_apply] at hx_d
    have hsd : HasDerivWithinAt (fun u ↦ (x u).1) (r.sDot (x τ).1 (x τ).2) (Ici 0) τ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hx_d
    have hcd : HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x τ).1 (x τ).2) (Ici 0) τ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hx_d
    have hw := r.hasDerivAt_cNullcline_of_ne hden.ne'
    have hw' : HasDerivAt r.cNullcline (deriv r.cNullcline (x τ).1) (x τ).1 := by
      rwa [hw.deriv]
    exact hcd.sub (hw'.comp_hasDerivWithinAt τ hsd)
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt g
        (Real.exp (r.tau0 * τ) * (r.tau0 * (L τ ^ 2 - B) +
          2 * L τ *
            (r.cDot (x τ).1 (x τ).2 - deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2)))
        (Ici 0) τ := fun τ hτ_mem ↦ by
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (r.tau0 * u))
        (r.tau0 * Real.exp (r.tau0 * τ)) (Ici 0) τ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ r.tau0 * u) r.tau0 τ := by
        simpa using (hasDerivAt_id' τ).const_mul r.tau0
      simpa [mul_comm] using h1.exp.hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun u ↦ L u ^ 2 - B)
        (2 * L τ *
          (r.cDot (x τ).1 (x τ).2 - deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2))
        (Ici 0) τ := by
      convert ((hL_deriv τ hτ_mem).pow 2).sub_const B using 1; ring
    refine (hexp.mul hsq).congr_deriv ?_; ring
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ_mem ↦ (hg_deriv τ hτ_mem).continuousWithinAt)
      (fun τ hτ_mem ↦ (hg_deriv τ (interior_subset hτ_mem)).mono interior_subset)
      (fun τ hτ_mem ↦ by
        have hmem : τ ∈ Ici (0 : ℝ) := interior_subset hτ_mem
        have hden : 0 < r.k1 * (x τ).1 + r.km1 + r.k2 := by
          nlinarith [hk1, hpos τ hmem]
        have hc_fac := r.cDot_factorization hden.ne' (x τ).2
        have hL_eq : (x τ).2 - r.cNullcline (x τ).1 = L τ := rfl
        rw [hL_eq] at hc_fac
        have hw_bd := r.cNullclineDeriv_nonneg_le_epsC hr' hτ (hpos τ hmem)
        have hs_bd := hv τ hmem
        have hprod_bd : |deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2| ≤ r.epsC * v := by
          rw [abs_mul, abs_of_nonneg hw_bd.1]
          exact mul_le_mul hw_bd.2 hs_bd (abs_nonneg _) (by
            rw [epsC_def]; exact div_nonneg (mul_nonneg hk1 heT) hτ'.le)
        have hneg_prod : -2 * L τ * (deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2) ≤
            r.tau0 * L τ ^ 2 + (r.epsC * v) ^ 2 / r.tau0 := by
          have h1 : -2 * L τ * (deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2) ≤
              2 * |L τ| * (r.epsC * v) := by
            have hle : -(L τ * (deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2)) ≤
                |L τ| * (r.epsC * v) := by
              calc -(L τ * (deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2))
                  ≤ |L τ * (deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2)| :=
                    neg_le_abs _
                _ = |L τ| * |deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2| := abs_mul _ _
                _ ≤ |L τ| * (r.epsC * v) := mul_le_mul_of_nonneg_left hprod_bd (abs_nonneg _)
            linarith
          have hcauchy : 0 ≤ (r.tau0 * |L τ| - r.epsC * v) ^ 2 / r.tau0 := by positivity
          have h2 : 2 * |L τ| * (r.epsC * v) ≤ r.tau0 * L τ ^ 2 + (r.epsC * v) ^ 2 / r.tau0 := by
            have hid : r.tau0 * L τ ^ 2 + (r.epsC * v) ^ 2 / r.tau0 -
                2 * |L τ| * (r.epsC * v) = (r.tau0 * |L τ| - r.epsC * v) ^ 2 / r.tau0 := by
              rw [← sq_abs (L τ)]; field_simp [hτ.ne']; ring
            linarith
          linarith
        have htau_ge : r.tau0 ≤ r.k1 * (x τ).1 + r.km1 + r.k2 := by
          rw [tau0_def]; nlinarith [hk1, hpos τ hmem]
        have hfirst : 2 * L τ * r.cDot (x τ).1 (x τ).2 ≤ -2 * r.tau0 * L τ ^ 2 := by
          rw [hc_fac]
          have : 2 * L τ * (-(r.k1 * (x τ).1 + r.km1 + r.k2) * L τ) =
              -2 * (r.k1 * (x τ).1 + r.km1 + r.k2) * L τ ^ 2 := by ring
          rw [this]
          nlinarith [sq_nonneg (L τ)]
        have hB_eq : r.tau0 * B = (r.epsC * v) ^ 2 / r.tau0 := by
          dsimp only [B]; field_simp [hτ.ne']
        have hbrack : r.tau0 * (L τ ^ 2 - B) +
            2 * L τ *
              (r.cDot (x τ).1 (x τ).2 - deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2) ≤
            0 := by
          have hexp : 2 * L τ *
              (r.cDot (x τ).1 (x τ).2 - deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2) =
              2 * L τ * r.cDot (x τ).1 (x τ).2 +
                (-2 * L τ * (deriv r.cNullcline (x τ).1 * r.sDot (x τ).1 (x τ).2)) := by ring
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbrack)
  have hgt : g t ≤ g 0 := hg_anti le_rfl ht ht
  dsimp only [g, L, B] at hgt
  rw [mul_zero, Real.exp_zero, one_mul] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (-r.tau0 * t)).le
  have hcancel : Real.exp (-r.tau0 * t) * Real.exp (r.tau0 * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hleft : Real.exp (-r.tau0 * t) *
      (Real.exp (r.tau0 * t) * (((x t).2 - r.cNullcline (x t).1) ^ 2 -
        (r.epsC * v / r.tau0) ^ 2)) =
      ((x t).2 - r.cNullcline (x t).1) ^ 2 - (r.epsC * v / r.tau0) ^ 2 := by
    calc Real.exp (-r.tau0 * t) *
          (Real.exp (r.tau0 * t) * (((x t).2 - r.cNullcline (x t).1) ^ 2 -
            (r.epsC * v / r.tau0) ^ 2))
        = (Real.exp (-r.tau0 * t) * Real.exp (r.tau0 * t)) *
            (((x t).2 - r.cNullcline (x t).1) ^ 2 - (r.epsC * v / r.tau0) ^ 2) := by ring
      _ = ((x t).2 - r.cNullcline (x t).1) ^ 2 - (r.epsC * v / r.tau0) ^ 2 := by
          rw [hcancel, one_mul]
  rw [hleft] at hmul
  linarith

/-- **Section 4.4, Proposition (``)**: For every forward ODE solution of
\eqref{mmo} starting in the invariant wedge $W_1$, $0 \le \dot{s} \le k_0$ holds for all $t \ge 0$,
so $L(t) = |c(t) - w(s(t))|$ satisfies both
$L(t)^2 \le L(0)^2 e^{-\tau_0 t} + (\varepsilon^*)^2 (1 - e^{-\tau_0 t})$ and
$L(t)^2 \le L(0)^2 e^{-\tau_0 t} + (\varepsilon^*)^2$. -/
theorem qss_gronwall_estimate_k0 {r : ReactionRates} (hr : r.IsNonneg) (hτ : 0 < r.tau0)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ r.wedge) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    ((x t).2 - r.cNullcline (x t).1) ^ 2 ≤
      ((x 0).2 - r.cNullcline (x 0).1) ^ 2 * Real.exp (-r.tau0 * t) +
        r.epsStar ^ 2 * (1 - Real.exp (-r.tau0 * t)) ∧
    ((x t).2 - r.cNullcline (x t).1) ^ 2 ≤
      ((x 0).2 - r.cNullcline (x 0).1) ^ 2 * Real.exp (-r.tau0 * t) + r.epsStar ^ 2 := by
  have hW : ∀ τ ≥ 0, x τ ∈ r.wedge := fun τ hτ0 ↦
    r.isPositivelyInvariant_wedge hr x (hx.apply_zero ▸ hx) (hx.apply_zero.symm ▸ hx₀) τ hτ0
  have hpos : ∀ τ ≥ 0, 0 ≤ (x τ).1 := fun τ hτ0 ↦ by
    have h := hW τ hτ0
    rw [mem_wedge_iff] at h
    exact h.1
  have hv : ∀ τ ≥ 0, |r.sDot (x τ).1 (x τ).2| ≤ r.k0 := fun τ hτ0 ↦ by
    have hb := r.sDot_nonneg_le_k0_on_wedge hr (hW τ hτ0)
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hest := r.qss_gronwall_estimate hr hτ hx hpos hv ht
  have heps : r.epsC * r.k0 / r.tau0 = r.epsStar := by
    rw [epsC_def, tau0_def, epsStar_def]
    have hτ' : r.km1 + r.k2 ≠ 0 := by rw [← tau0_def]; exact hτ.ne'
    field_simp [hτ']
  rw [heps] at hest
  refine ⟨hest, ?_⟩
  have h1 : 1 - Real.exp (-r.tau0 * t) ≤ 1 := by linarith [Real.exp_pos (-r.tau0 * t)]
  have h2 : r.epsStar ^ 2 * (1 - Real.exp (-r.tau0 * t)) ≤ r.epsStar ^ 2 := by
    nlinarith [sq_nonneg r.epsStar]
  linarith

/-- **Section 4.4, eqs. \eqref{ineq2}--\eqref{epsilon}**: When $k_0 < k_2 e_T$ under positive
parameters, the dimensionless scaled estimate satisfies $\varepsilon^* / e_T < \varepsilon_o$. -/
theorem epsStar_div_eT_lt_epsO {r : ReactionRates} (hr : r.IsPos) (hcap : r.k0 < r.k2 * r.eT) :
    r.epsStar / r.eT < r.epsO ∧ r.epsStar < r.k2 * r.eT ^ 2 / (r.km * (r.km1 + r.k2)) := by
  rw [isPos_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  have hk2m1 : 0 < r.km1 + r.k2 := by linarith
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos hk2m1 hk1
  have hdiv_eq : r.epsStar / r.eT = r.k0 / (r.km * (r.km1 + r.k2)) := by
    rw [epsStar_def, km_def]
    field_simp [heT.ne', hk1.ne', hk2m1.ne']
  have hstar_eq : r.epsStar = r.eT * r.k0 / (r.km * (r.km1 + r.k2)) := by
    rw [epsStar_def, km_def]
    field_simp [hk1.ne', hk2m1.ne']
  have hden : 0 < r.km * (r.km1 + r.k2) := mul_pos hkm hk2m1
  refine ⟨?_, ?_⟩
  · rw [hdiv_eq, epsO_def]
    exact div_lt_div_of_pos_right hcap hden
  · rw [hstar_eq]
    have hlt : r.eT * r.k0 < r.k2 * r.eT ^ 2 := by nlinarith
    exact div_lt_div_of_pos_right hlt hden

end ReactionRates

end Papers.arxiv_2101_05532
