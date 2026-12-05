module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat, Joan-Carles Lario, "A
   problem on concatenated integers", arXiv:2103.05306 (v1), https://arxiv.org/abs/2103.05306v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05306.PellSolutions
public import Papers.arxiv_2103_05306.ExplicitAsymptotics

import Mathlib.Data.ZMod.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2103.05306`

This module contains compiling Lean 4 counterexamples verifying the source discrepancies
documented under `## Formalization Notes` in `Papers/arxiv-2103.05306/README.md` on genuine
canonical carriers satisfying all standing assumptions of Josep M. Brunat and Joan-Carles Lario,
*A problem on concatenated integers* (`arXiv:2103.05306v1`).

## Main declarations

- `Papers.«arxiv-2103.05306».prop1_one_one_counterexample`: verifies that $(a, b) = (1, 1)$ is
  a positive integer solution to $a^2 - 10b^2 = -9$ omitted from the literal positive-exponent
  list $3\varepsilon^{2k+1}$, $-(1 - \sqrt{10})\varepsilon^{2(k+1)}$,
  $(1 + \sqrt{10})\varepsilon^{2(k+1)}$ ($k \in \mathbb{N}$) of Proposition 1 (`main.tex`
  lines 332–339).
- `Papers.«arxiv-2103.05306».prop5_mod_eight_proof_step_counterexample`: verifies that for
  $n = 4$ and $\beta = 3$, $(x_4, y_4) = (175, 55) \in \mathcal{S}$ satisfies $x_4 \equiv 7
  \pmod 8$ and $2 y_4 (y_4 + 1) \equiv 0 \pmod 8$, refuting the intermediate congruence
  $2 y_n (y_n + 1) \equiv 6 \cdot 7 \equiv 2 \pmod 8$ claimed in the proof of Proposition 5
  (`main.tex` line 602).
- `Papers.«arxiv-2103.05306».prop4_ratio_limit_counterexample`: verifies that
  $\lim_{n \to \infty} x_n / y_n = \sqrt{10} \ne 1 / \sqrt{10}$, correcting the typographical
  inversion in the display of Proposition 4 (`main.tex` line 530).
- `Papers.«arxiv-2103.05306».sec2_unit_inv_eq_star_counterexample`: verifies that
  $\varepsilon = 3 + \sqrt{10} \in \mathbb{Z}[\sqrt{10}]$ is a unit with
  $\varepsilon \overline{\varepsilon} \ne 1$, refuting the claim $u^{-1} = \overline{u}$ in
  Section 2 (`main.tex` line 242).
- `Papers.«arxiv-2103.05306».sec2_same_norm_unit_ratio_counterexample`: verifies that
  $1 + \sqrt{10}$ and $1 - \sqrt{10}$ have equal norm $-9$ yet do not differ multiplicatively
  by a unit, refuting the claim in Section 2 (`main.tex` line 250).
- `Papers.«arxiv-2103.05306».prop3_binet_sign_counterexample`: verifies that the first line of
  Equation (6) (`\label{explicita llarga}`, `main.tex` lines 511–514) with
  $+ B_k \sqrt{10}\,\varphi^{-n}$ fails to equal $x_{3n+k}$ for all $k \in \{1, 2, 3\}$ and
  $n \in \mathbb{N}$.
- `Papers.«arxiv-2103.05306».prop4_strictAnti_proof_step_counterexample`: verifies that the
  intermediate expression $\frac{y_{n+1}}{x_{n+1}} - \frac{y_{n+2}}{x_{n+2}} +
  \frac{e_n - e_{n+1}}{x_{n+2} + 1}$ in the proof of Proposition 4 (`main.tex` line 574) is
  strictly negative for every $n \in \mathbb{N}$, refuting the claimed $> 0$ inequality.
- `Papers.«arxiv-2103.05306».coro1_delta_prod_proof_step_counterexample`: verifies that at
  $(x_2, y_2) = (20, 6) \in \mathcal{S}$, $\delta(y_2(y_2 + 1)) = \delta(42) = 1$ lies outside
  $\{2\delta(y_2), 2\delta(y_2) - 1\} = \{0, -1\}$, refuting the intermediate step in the proof
  of Corollary 1 (`main.tex` line 646).

## Source correspondence

- `main.tex`, Section 2 (lines 242, 250), Proposition 1
  (lines 332–339), Equation (6) (lines 511–514), Proposition 4 (lines 530, 574), proof of
  Proposition 5 (line 602), and proof of Corollary 1 (line 646).
-/

@[expose] public section

namespace Papers.arxiv_2103_05306

open Filter Topology

private noncomputable def embReal : Zsqrtd 10 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 10, Real.mul_self_sqrt (by norm_num)⟩

private lemma embReal_apply (z : Zsqrtd 10) :
    embReal z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 10 := rfl

private lemma embReal_eps_gt_six : (6 : ℝ) < embReal eps := by
  rw [embReal_apply, eps_def]
  have hs : (3 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  push_cast; linarith

/-- **Counterexample to literal Proposition 1 (`main.tex` lines 332–339)**:
The positive integers $(a, b) = (1, 1)$ satisfy $a^2 - 10b^2 = -9$, yet $1 + \sqrt{10}$ is not of
the form $3\varepsilon^{2k+1}$, $-(1 - \sqrt{10})\varepsilon^{2(k+1)}$, or
$(1 + \sqrt{10})\varepsilon^{2(k+1)}$ for any $k \in \mathbb{N}$ (it corresponds to $n = 0$ in
family (iii)). -/
theorem prop1_one_one_counterexample :
    (0 : ℤ) < 1 ∧ (1 : ℤ) ^ 2 - 10 * (1 : ℤ) ^ 2 = -9 ∧
      ¬ ((∃ k : ℕ, (⟨1, 1⟩ : Zsqrtd 10) = 3 * eps ^ (2 * k + 1)) ∨
         (∃ k : ℕ, (⟨1, 1⟩ : Zsqrtd 10) = -(⟨1, -1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1))) ∨
         (∃ k : ℕ, (⟨1, 1⟩ : Zsqrtd 10) = (⟨1, 1⟩ : Zsqrtd 10) * eps ^ (2 * (k + 1)))) := by
  refine ⟨by decide, by decide, ?_⟩
  have h1p_pos : (0 : ℝ) < embReal ⟨1, 1⟩ := by
    rw [embReal_apply]; push_cast; positivity
  have h1p_lt5 : embReal ⟨1, 1⟩ < 5 := by
    rw [embReal_apply]
    have hs : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith
  have heps6 := embReal_eps_gt_six
  rintro (⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩)
  · have he := congrArg embReal h
    rw [map_mul, map_ofNat, map_pow] at he
    have hp : (6 : ℝ) ≤ embReal eps ^ (2 * k + 1) := by
      calc (6 : ℝ) ≤ embReal eps := heps6.le
        _ = embReal eps ^ 1 := (pow_one _).symm
        _ ≤ embReal eps ^ (2 * k + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  · have he := congrArg embReal h
    rw [map_mul, map_neg, map_pow] at he
    have h1m_pos : (2 : ℝ) < -embReal ⟨1, -1⟩ := by
      rw [embReal_apply]
      have hs : (3 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      push_cast; linarith
    have hp : (36 : ℝ) ≤ embReal eps ^ (2 * (k + 1)) := by
      calc (36 : ℝ) = 6 ^ 2 := by norm_num
        _ ≤ embReal eps ^ 2 := pow_le_pow_left₀ (by norm_num) heps6.le 2
        _ ≤ embReal eps ^ (2 * (k + 1)) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  · have he := congrArg embReal h
    rw [map_mul, map_pow] at he
    have hp : (36 : ℝ) ≤ embReal eps ^ (2 * (k + 1)) := by
      calc (36 : ℝ) = 6 ^ 2 := by norm_num
        _ ≤ embReal eps ^ 2 := pow_le_pow_left₀ (by norm_num) heps6.le 2
        _ ≤ embReal eps ^ (2 * (k + 1)) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith

/-- **Counterexample to intermediate proof step in Proposition 5 (`main.tex` line 602)**:
At $n = 4$ and $\beta = 3$, $(x_4, y_4) = (175, 55) \in \mathcal{S}$ satisfies
$x_4 \equiv 7 \pmod 8$ and $10^\beta \equiv 0 \pmod 8$, so
$2 y_4 (y_4 + 1) \equiv 0 \not\equiv 2 \pmod 8$. -/
theorem prop5_mod_eight_proof_step_counterexample :
    solSeq 4 ∈ solSet ∧
      (solX 4 : ZMod 8) = 7 ∧
      ((10 : ℤ) ^ 3 : ZMod 8) = 0 ∧
      (2 * (solY 4 : ZMod 8) * ((solY 4 : ZMod 8) + 1)) ≠ 2 := by
  refine ⟨solSeq_mem_solSet (by omega), ?_, ?_, ?_⟩ <;> decide

/-- **Counterexample to display typo in Proposition 4 (`main.tex` line 530)**:
The limit of $x_n / y_n$ as $n \to \infty$ is $\sqrt{10}$, distinct from $1 / \sqrt{10}$. -/
theorem prop4_ratio_limit_counterexample :
    Tendsto (fun n ↦ (solX (n + 1) : ℝ) / (solY (n + 1) : ℝ))
      atTop (nhds (Real.sqrt 10)) ∧
      Real.sqrt 10 ≠ 1 / Real.sqrt 10 := by
  refine ⟨tendsto_solX_div_solY, ?_⟩
  intro h
  have hsq : Real.sqrt 10 * Real.sqrt 10 = 1 := by
    calc Real.sqrt 10 * Real.sqrt 10 = (1 / Real.sqrt 10) * Real.sqrt 10 := by rw [← h]
      _ = 1 := one_div_mul_cancel (by positivity)
  rw [Real.mul_self_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Counterexample to unit-inverse claim in Section 2 (`main.tex` line 242)**:
The fundamental unit $\varepsilon = 3 + \sqrt{10} \in \mathbb{Z}[\sqrt{10}]$ is a unit, yet
$\varepsilon \overline{\varepsilon} = -1 \ne 1$, refuting $u^{-1} = \overline{u}$. -/
theorem sec2_unit_inv_eq_star_counterexample :
    IsUnit eps ∧ eps * star eps ≠ 1 :=
  ⟨isUnit_eps, by decide⟩

/-- **Counterexample to equal-norm unit-ratio claim in Section 2 (`main.tex` line 250)**:
The elements $1 + \sqrt{10}$ and $1 - \sqrt{10}$ in $\mathbb{Z}[\sqrt{10}]$ both have norm $-9$,
yet there is no unit $u \in (\mathbb{Z}[\sqrt{10}])^\times$ satisfying
$1 + \sqrt{10} = (1 - \sqrt{10}) u$. -/
theorem sec2_same_norm_unit_ratio_counterexample :
    (⟨1, 1⟩ : Zsqrtd 10).norm = (⟨1, -1⟩ : Zsqrtd 10).norm ∧
      ¬ ∃ u : (Zsqrtd 10)ˣ,
        (⟨1, 1⟩ : Zsqrtd 10) = (⟨1, -1⟩ : Zsqrtd 10) * (u : Zsqrtd 10) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨u, hu⟩
  have h1 : (⟨1, 1⟩ : Zsqrtd 10) * ⟨1, 1⟩ = ⟨11, 2⟩ := by decide
  have h2 : (⟨1, 1⟩ : Zsqrtd 10) * ⟨1, -1⟩ = ⟨-9, 0⟩ := by decide
  have hmul : (⟨11, 2⟩ : Zsqrtd 10) = (⟨-9, 0⟩ : Zsqrtd 10) * (u : Zsqrtd 10) := by
    rw [← h1, ← h2, mul_assoc, ← hu]
  have him := congrArg Zsqrtd.im hmul
  change (2 : ℤ) = (-9 : ℤ) * (u : Zsqrtd 10).im + (0 : ℤ) * (u : Zsqrtd 10).re at him
  omega

/-- **Counterexample to sign error in Equation (6) (`main.tex` lines 511–514)**:
For every $k \in \{1, 2, 3\}$ and $n \in \mathbb{N}$, writing $+ B_k \sqrt{10}\,\varphi^{-n}$
in place of $- B_k \sqrt{10}\,\varphi^{-n}$ fails to equal $x_{3n+k}$. -/
theorem prop3_binet_sign_counterexample {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    (solX (3 * n + k) : ℝ) ≠
      coeffA k * Real.sqrt 10 * phiReal ^ n +
        coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n - 1 / 2 := by
  rw [solX_three_mul_add_eq hk n]
  have hs_pos : (0 : ℝ) < Real.sqrt 10 := by positivity
  have hs_lo : (3162 / 1000 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hB_pos : 0 < coeffB k * Real.sqrt 10 := by
    have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    have hs_ne : Real.sqrt 10 ≠ 0 := hs_pos.ne'
    have hcoeff : coeffB k * Real.sqrt 10 =
        ((2 * (solY k : ℝ) + 1) * Real.sqrt 10 - (2 * (solX k : ℝ) + 1)) / 4 := by
      rw [coeffB_def]
      field_simp [hs_ne]
      nlinarith
    rw [hcoeff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [solX_one, solY_one, solX_two, solY_two, solX_three, solY_three,
        Int.cast_ofNat] <;>
      linarith
  have hphi_pos : 0 < phiReal := by
    rw [phiReal_def]; positivity
  have hpow_pos : 0 < phiReal⁻¹ ^ n := pow_pos (inv_pos.mpr hphi_pos) n
  have hterm_pos : 0 < coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n := mul_pos hB_pos hpow_pos
  linarith

/-- **Counterexample to intermediate sign error in Proposition 4 (`main.tex` line 574)**:
For every $n \in \mathbb{N}$, with $e_n = 1/\sqrt{10} - y_{n+1}/x_{n+1}$, the expression
$\frac{y_{n+1}}{x_{n+1}} - \frac{y_{n+2}}{x_{n+2}} + \frac{e_n - e_{n+1}}{x_{n+2} + 1}$ is
strictly negative, refuting the claimed $> 0$ inequality. -/
theorem prop4_strictAnti_proof_step_counterexample (n : ℕ) :
    let e : ℕ → ℝ := fun m ↦ 1 / Real.sqrt 10 - (solY (m + 1) : ℝ) / (solX (m + 1) : ℝ)
    (solY (n + 1) : ℝ) / (solX (n + 1) : ℝ) -
      (solY (n + 2) : ℝ) / (solX (n + 2) : ℝ) +
      (e n - e (n + 1)) / ((solX (n + 2) : ℝ) + 1) < 0 := by
  intro e
  have hlt : (solY (n + 1) : ℝ) / (solX (n + 1) : ℝ) <
      (solY (n + 2) : ℝ) / (solX (n + 2) : ℝ) :=
    strictMono_solY_div_solX (Nat.lt_succ_self n)
  have hS : solSeq (n + 2) ∈ solSet := solSeq_mem_solSet (by omega)
  rw [mem_solSet_iff] at hS
  have hx_pos : (0 : ℝ) < (solX (n + 2) : ℝ) := by
    rw [solX_def]
    have hx_int : (0 : ℤ) < (solSeq (n + 2)).1 := by omega
    exact_mod_cast hx_int
  have hdiff_pos : 0 < e n - e (n + 1) := by
    dsimp [e]; linarith
  have hden_pos : (0 : ℝ) < (solX (n + 2) : ℝ) + 1 := by linarith
  have hfrac_lt : (e n - e (n + 1)) / ((solX (n + 2) : ℝ) + 1) < e n - e (n + 1) := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have heq : (solY (n + 1) : ℝ) / (solX (n + 1) : ℝ) -
      (solY (n + 2) : ℝ) / (solX (n + 2) : ℝ) = -(e n - e (n + 1)) := by
    dsimp [e]; ring
  linarith

/-- **Counterexample to digit-count step in Corollary 1 (`main.tex` line 646)**:
For $(x_2, y_2) = (20, 6) \in \mathcal{S}$, we have $s = \delta(y_2) = 0$ and
$\delta(y_2(y_2 + 1)) = \delta(42) = 1 \notin \{2s, 2s - 1\} = \{0, -1\}$. -/
theorem coro1_delta_prod_proof_step_counterexample :
    solSeq 2 ∈ solSet ∧
      delta ((solY 2 * (solY 2 + 1) : ℤ) : ℝ) ≠ 2 * delta (solY 2 : ℝ) ∧
      delta ((solY 2 * (solY 2 + 1) : ℤ) : ℝ) ≠ 2 * delta (solY 2 : ℝ) - 1 := by
  have hd6 : delta ((6 : ℤ) : ℝ) = 0 := by
    rw [delta_eq_iff (by norm_num) 0]; norm_num
  have hd42 : delta (((6 : ℤ) * (6 + 1) : ℤ) : ℝ) = 1 := by
    rw [delta_eq_iff (by norm_num) 1]; norm_num
  refine ⟨solSeq_mem_solSet (by omega), ?_, ?_⟩ <;>
    (rw [solY_two, hd6, hd42]; omega)

end Papers.arxiv_2103_05306
