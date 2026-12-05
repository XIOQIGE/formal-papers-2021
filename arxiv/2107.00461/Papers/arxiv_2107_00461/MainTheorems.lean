module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.MinkowskiQuestionMark
public import Papers.arxiv_2107_00461.Defs
public import Papers.arxiv_2107_00461.IncrementLemmas
public import Papers.arxiv_2107_00461.LowerBounds
public import Papers.arxiv_2107_00461.Superblocks

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Main Theorems (Theorems 1 and 2)

This module assembles the headline results of Dmitry Gayfulin, *On the derivative of the
Minkowski question-mark function* (`arXiv:2107.00461`), combining the local and uniform lower
bounds of Section 6 (`LowerBounds.lean`) with the superblock construction of Section 7
(`Superblocks.lean`) and the symmetric zero-derivative characterization of Section 3.1
(`IncrementLemmas.lean`):

- **Theorem 1** (`\label{maintheor1}`, proved in `LowerBounds.lean` as `theorem_1`):
  for every irrational $x \in (0, 1)$ with $?'(x) = 0$ and every $\varepsilon > 0$, infinitely
  many $t$ satisfy $\varphi^{(1)}_x(t) \ge (2\sqrt{2} - \varepsilon)\kappa_4\sqrt{t\log t}$.
- **Theorem 2(i)** (`\label{maintheor2}` part (i), proved in `LowerBounds.lean` as `theorem_2_i`
  and `theorem_2_i_max`): for every irrational $x \in (0, 1)$ with $?'(x) = 0$ and every
  $\varepsilon > 0$, all sufficiently large $t$ satisfy
  $\max_{u \le t} \varphi^{(1)}_x(u) \ge (\sqrt{2} - \varepsilon)\kappa_4\sqrt{t\log t}$.
- **Theorem 2(ii)** (`\label{maintheor2}` part (ii), `theorem_2_ii` and `theorem_2_ii_max`):
  for every $\varepsilon > 0$, there exists an irrational $x \in (0, 1)$ with $?'(x) = 0$ such
  that infinitely many $t$ satisfy
  $\max_{u \le t} \varphi^{(1)}_x(u) \le (\sqrt{2} + \varepsilon)\kappa_4\sqrt{t\log t}$.
- **Joint non-vacuity witness** (`joint_hypotheses_nonvacuity_witness`): exhibits a genuine
  irrational $x \in (0, 1)$ satisfying $?'(x) = 0$, confirming the hypotheses of Theorems 1
  and 2(i) are jointly satisfiable.

## Main declarations

- `Papers.«arxiv-2107.00461».theorem_2_ii`
- `Papers.«arxiv-2107.00461».theorem_2_ii_max`
- `Papers.«arxiv-2107.00461».theorem_2`
- `Papers.«arxiv-2107.00461».joint_hypotheses_nonvacuity_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 2
(Theorem 1 `\label{maintheor1}`, Theorem 2 `\label{maintheor2}`) and Section 7
(`\label{superbsec}`). See `README.md#formalization-notes` for the missing lower-bound guard on
`c_k` in intermediate Lemmas 4.3 and 4.4.
-/

public section

namespace Papers.arxiv_2107_00461

/-- **Theorem 2(ii)** (`\label{maintheor2}`, `\label{mainineqth22}`): for any `ε > 0`, there
exists an irrational `x ∈ (0, 1)` such that the Minkowski question-mark derivative satisfies
`?'(x) = 0` and for infinitely many `t : ℕ`, every `u ≤ t` obeys
`phi1 x u ≤ (Real.sqrt 2 + ε) * kappa4 * Real.sqrt (t * Real.log t)`. -/
theorem theorem_2_ii {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Irrational x ∧
      HasDerivAt Real.minkowskiQuestionMark 0 x ∧
      ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
        ∀ u ≤ t,
          phi1 x u ≤ (Real.sqrt 2 + ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
  obtain ⟨x, hx0, hx1, hirr, hlim, hinf⟩ := superblock_construction hε
  exact ⟨x, hx0, hx1, hirr, (lemma_derlemsym hx0 hx1 hirr).mpr hlim, hinf⟩

/-- Maximum (`Finset.sup'`) formulation of **Theorem 2(ii)** (`\label{mainineqth22}`):
`(Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (phi1 x) ≤
(Real.sqrt 2 + ε) * kappa4 * Real.sqrt (t * Real.log t)` for infinitely many `t : ℕ`. -/
theorem theorem_2_ii_max {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Irrational x ∧
      HasDerivAt Real.minkowskiQuestionMark 0 x ∧
      ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
        (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (phi1 x) ≤
          (Real.sqrt 2 + ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
  obtain ⟨x, hx0, hx1, hirr, hderiv, hinf⟩ := theorem_2_ii hε
  refine ⟨x, hx0, hx1, hirr, hderiv, fun T ↦ ?_⟩
  obtain ⟨t, htT, hbound⟩ := hinf T
  refine ⟨t, htT, Finset.sup'_le _ _ fun u hu ↦ ?_⟩
  exact hbound u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))

/-- Combined **Theorem 2** (`\label{maintheor2}`): optimal uniform lower and upper bounds for
`max_{u ≤ t} φ⁽¹⁾_x(u)` at irrationals `x ∈ (0, 1)` with `?'(x) = 0`. -/
theorem theorem_2 :
    (∀ {x : ℝ}, 0 < x → x < 1 → Irrational x → HasDerivAt Real.minkowskiQuestionMark 0 x →
      ∀ {ε : ℝ}, 0 < ε → ∃ T : ℕ, ∀ t ≥ T,
        (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤
          (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (phi1 x)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Irrational x ∧
      HasDerivAt Real.minkowskiQuestionMark 0 x ∧
      ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
        (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (phi1 x) ≤
          (Real.sqrt 2 + ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) :=
  ⟨fun {_} hx0 hx1 hirr hderiv {_} hε ↦ theorem_2_i_max hx0 hx1 hirr hderiv hε,
    fun {_} hε ↦ theorem_2_ii_max hε⟩

/-- Joint non-vacuity witness for **Theorem 1** and **Theorem 2(i)**: there exists a genuine
irrational `x ∈ (0, 1)` satisfying `HasDerivAt Real.minkowskiQuestionMark 0 x`. -/
theorem joint_hypotheses_nonvacuity_witness :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Irrational x ∧ HasDerivAt Real.minkowskiQuestionMark 0 x := by
  obtain ⟨x, hx0, hx1, hirr, hderiv, _⟩ := theorem_2_ii zero_lt_one
  exact ⟨x, hx0, hx1, hirr, hderiv⟩

end Papers.arxiv_2107_00461
