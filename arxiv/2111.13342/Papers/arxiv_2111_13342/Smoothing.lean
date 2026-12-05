module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Convex Smoothing Optimization Lemma and Sharp Repaired Hypotheses

Formalization under standard Lean axioms of the discrete convex smoothing lemma
(``) from Sammy Luo, *On connected components with many edges*
(`main.tex`, `arXiv:2111.13342`, lines 286–351, together with the
quadratic reduction on lines 296–298).

## Main declarations

- `smoothingOptProfile`, `smoothingOptProfile_def`,
  `smoothingOptProfile_zero`, `smoothingOptProfile_of_lt_floor`,
  `smoothingOptProfile_floor`, `smoothingOptProfile_of_floor_lt`: candidate maximizing
  profile $v^*$ and its evaluation API.
- `smoothing_omitted_le_counterexample`,
  `smoothing_omitted_sqrt_counterexample`,
  `smoothing_omitted_dim_counterexample`: explicit counterexamples demonstrating the necessity
  of each of the three hypotheses omitted in `main.tex`.
- `smoothingOptProfile_antitone`, `smoothingOptProfile_nonneg`,
  `smoothingOptProfile_sum_eq_one`, `smoothingOptProfile_prefix_sum_le`: feasibility of
  `smoothingOptProfile` under the sharp repaired hypotheses.
- `smoothing_sum_sq_le_optProfile`, `smoothingOptProfile_sum_sq_eq`,
  `smoothing_sum_sq_le`, `smoothing_sum_sq_le_of_floor_succ_le`: majorization and Abel
  summation optimality proof, exact sum-of-squares formula, and quadratic upper bounds.
- `smoothing_nonvacuous_witness`: explicit intended-domain witness with $z = 1/6$, $x = 1/3$,
  and $m = 3$.

## Source correspondence

- `main.tex` (`arXiv:2111.13342`):
  - `` (lines 286–351): `smoothingOptProfile`,
    `smoothingOptProfile_antitone`, `smoothingOptProfile_nonneg`,
    `smoothingOptProfile_sum_eq_one`, `smoothingOptProfile_prefix_sum_le`,
    `smoothing_sum_sq_le_optProfile`, `smoothingOptProfile_sum_sq_eq`.
  - Lines 296–298: `smoothing_sum_sq_le`, `smoothing_sum_sq_le_of_floor_succ_le`.

## Formalization Notes

The literal statement of `` in `main.tex`
(lines 286–293) assumes only $x, z > 0$ along with the constraints on $v : \mathrm{Fin}\,m \to
\mathbb{R}$, omitting three necessary hypotheses:
1. $z \le x$ (`smoothing_omitted_le_counterexample`, $z = 1, x = 1/2, m = 2$): the feasible
   set is nonempty via `![1, 0]`, yet `smoothingOptProfile` sums to $3/2 \ne 1$.
2. $x \le \sqrt{z}$ (`smoothing_omitted_sqrt_counterexample`, $z = 4/9, x = 8/9, m = 3$): the
   feasible set is nonempty via `![1/3, 1/3, 1/3]`, yet `smoothingOptProfile` is
   `![1/3, 2/3, 0]`, which is not antitone.
3. $x / z \le m$ (`smoothing_omitted_dim_counterexample`, $z = 1/25, x = 1/10, m = 2$):
   `v = ![7/10, 3/10]` satisfies every constraint of ``, yet
   $\sum v_i^2 = 29/50 > 11/20 = (1 - x/\sqrt{z} + \sqrt{z})^2 + (x/z - 1)z > 53/100 =
   \sum (v^*_i)^2$.

Adding $z \le x$, $x \le \sqrt{z}$, and $x / z \le m$ repairs the lemma sharply (covering the
boundary equality $x / z = m$, where $\lfloor x / z \rfloor = m$ and the remainder term vanishes,
as well as the stricter variant $\lfloor x / z \rfloor + 1 \le m$).
-/

public section

namespace Papers.arxiv_2111_13342

/-- Candidate maximizing profile $v^*$ for the discrete convex smoothing problem with parameters
$x, z \in \mathbb{R}$ and length $m \in \mathbb{N}$: $v^*_0 = 1 - x / \sqrt{z} + \sqrt{z}$,
$v^*_i = \sqrt{z}$ for $1 \le i < \lfloor x / z \rfloor$,
$v^*_{\lfloor x / z \rfloor} = x / \sqrt{z} - \lfloor x / z \rfloor \sqrt{z}$, and $v^*_i = 0$
for $i > \lfloor x / z \rfloor$. -/
@[expose] noncomputable def smoothingOptProfile (x z : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  if i.1 = 0 then 1 - x / Real.sqrt z + Real.sqrt z
  else if i.1 < Nat.floor (x / z) then Real.sqrt z
  else if i.1 = Nat.floor (x / z) then
    x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z
  else 0

/-- Defining formula for `smoothingOptProfile`. -/
theorem smoothingOptProfile_def (x z : ℝ) (m : ℕ) (i : Fin m) :
    smoothingOptProfile x z m i =
      if i.1 = 0 then 1 - x / Real.sqrt z + Real.sqrt z
      else if i.1 < Nat.floor (x / z) then Real.sqrt z
      else if i.1 = Nat.floor (x / z) then
        x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z
      else 0 :=
  rfl

/-- Evaluation of `smoothingOptProfile` at index `0`. -/
@[simp]
theorem smoothingOptProfile_zero {x z : ℝ} {m : ℕ} [NeZero m] :
    smoothingOptProfile x z m 0 = 1 - x / Real.sqrt z + Real.sqrt z := by
  simp [smoothingOptProfile_def]

/-- Evaluation of `smoothingOptProfile` at nonzero indices strictly below
`Nat.floor (x / z)`. -/
@[simp]
theorem smoothingOptProfile_of_lt_floor {x z : ℝ} {m : ℕ} {i : Fin m}
    (hi0 : i.1 ≠ 0) (hi : i.1 < Nat.floor (x / z)) :
    smoothingOptProfile x z m i = Real.sqrt z := by
  simp [smoothingOptProfile_def, hi0, hi]

/-- Evaluation of `smoothingOptProfile` at index `Nat.floor (x / z)` when `1 ≤ x / z`. -/
@[simp]
theorem smoothingOptProfile_floor {x z : ℝ} {m : ℕ} {i : Fin m}
    (hxz : 1 ≤ x / z) (hi : i.1 = Nat.floor (x / z)) :
    smoothingOptProfile x z m i =
      x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z := by
  have h1q : 1 ≤ Nat.floor (x / z) := Nat.floor_pos.2 hxz
  rw [smoothingOptProfile_def]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `smoothingOptProfile` at indices strictly above `Nat.floor (x / z)`. -/
@[simp]
theorem smoothingOptProfile_of_floor_lt {x z : ℝ} {m : ℕ} {i : Fin m}
    (hi : Nat.floor (x / z) < i.1) :
    smoothingOptProfile x z m i = 0 := by
  rw [smoothingOptProfile_def]
  split_ifs <;> first | rfl | omega

private lemma div_sqrt_eq_div_mul_sqrt {x z : ℝ} (hz : 0 < z) :
    x / Real.sqrt z = (x / z) * Real.sqrt z := by
  have hsq : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  field_simp [hsq, hz.ne']
  rw [Real.sq_sqrt hz.le]

/-- Erratum counterexample for the omitted hypothesis $z \le x$: at $z = 1$, $x = 1/2$, $m = 2$,
all other hypotheses hold and `![1, 0]` is feasible, yet `smoothingOptProfile` does not sum
to $1$. -/
theorem smoothing_omitted_le_counterexample :
    let x : ℝ := 1 / 2
    let z : ℝ := 1
    let m : ℕ := 2
    (0 < z ∧ 0 < x ∧ x ≤ Real.sqrt z ∧ x / z ≤ (m : ℝ)) ∧
      (∃ v : Fin m → ℝ, Antitone v ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        ∀ j : ℕ, 1 ≤ j → j < m →
          (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) ∧
      ∑ i, smoothingOptProfile x z m i ≠ 1 := by
  dsimp only
  refine ⟨by norm_num, ⟨![1, 0], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
  · intro j hj1 hjm
    have hj : j = 1 := by omega
    subst hj
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
    norm_num
  · have hfloor : Nat.floor ((1 / 2 : ℝ) / 1) = 0 := by
      rw [Nat.floor_eq_zero]
      norm_num
    have hgt : Nat.floor ((1 / 2 : ℝ) / 1) < (1 : Fin 2).1 := by
      rw [hfloor]
      decide
    rw [Fin.sum_univ_two, smoothingOptProfile_zero, smoothingOptProfile_of_floor_lt hgt]
    norm_num

/-- Erratum counterexample for the omitted hypothesis $x \le \sqrt{z}$: at $z = 4/9$, $x = 8/9$,
$m = 3$, all other hypotheses hold and `![1/3, 1/3, 1/3]` is feasible, yet
`smoothingOptProfile` is not antitone. -/
theorem smoothing_omitted_sqrt_counterexample :
    let x : ℝ := 8 / 9
    let z : ℝ := 4 / 9
    let m : ℕ := 3
    (0 < z ∧ z ≤ x ∧ (Nat.floor (x / z) + 1 : ℝ) ≤ (m : ℝ) ∧ x / z ≤ (m : ℝ)) ∧
      (∃ v : Fin m → ℝ, Antitone v ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        ∀ j : ℕ, 1 ≤ j → j < m →
          (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) ∧
      ¬ Antitone (smoothingOptProfile x z m) := by
  dsimp only
  have hsq : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfloor : Nat.floor ((8 / 9 : ℝ) / (4 / 9)) = 2 := by
    rw [show (8 / 9 : ℝ) / (4 / 9) = (2 : ℕ) by norm_num, Nat.floor_natCast]
  refine ⟨⟨by norm_num, by norm_num, ?_, by norm_num⟩,
    ⟨![1 / 3, 1 / 3, 1 / 3], ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [hfloor]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · intro j hj1 hjm
    rw [hsq]
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 1) = {0} := by decide
      rw [hfilt, Finset.sum_singleton]
      norm_num
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
      rw [hfilt, Finset.sum_pair (by decide)]
      norm_num
  · intro hanti
    have h01 : smoothingOptProfile (8 / 9) (4 / 9) 3 1 ≤
        smoothingOptProfile (8 / 9) (4 / 9) 3 0 := hanti (by decide)
    rw [smoothingOptProfile_zero,
      smoothingOptProfile_of_lt_floor (by decide) (by simp [hfloor]), hsq] at h01
    norm_num at h01

/-- Erratum counterexample for the omitted hypothesis $x / z \le m$: at $z = 1/25$, $x = 1/10$,
$m = 2$, `v = ![7/10, 3/10]` satisfies every constraint of the smoothing problem, yet
$\sum v_i^2$ strictly exceeds both $\sum (v^*_i)^2$ and the quadratic upper bound. -/
theorem smoothing_omitted_dim_counterexample :
    let x : ℝ := 1 / 10
    let z : ℝ := 1 / 25
    let m : ℕ := 2
    let v : Fin m → ℝ := ![7 / 10, 3 / 10]
    (0 < z ∧ z ≤ x ∧ x ≤ Real.sqrt z) ∧
      (Antitone v ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        ∀ j : ℕ, 1 ≤ j → j < m →
          (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) ∧
      ∑ i, smoothingOptProfile x z m i ^ 2 < ∑ i, v i ^ 2 ∧
      (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z < ∑ i, v i ^ 2 := by
  dsimp only
  have hsq : Real.sqrt (1 / 25 : ℝ) = 1 / 5 := by
    rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfloor : Nat.floor ((1 / 10 : ℝ) / (1 / 25)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · norm_num [hsq]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · intro j hj1 hjm
    have hj : j = 1 := by omega
    subst hj
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, hsq]
    norm_num
  · have hlt : (1 : Fin 2).1 < Nat.floor ((1 / 10 : ℝ) / (1 / 25)) := by
      rw [hfloor]
      decide
    rw [Fin.sum_univ_two, Fin.sum_univ_two, smoothingOptProfile_zero,
      smoothingOptProfile_of_lt_floor (by decide) hlt, hsq]
    norm_num
  · rw [Fin.sum_univ_two, hsq]
    norm_num

private lemma floor_rem_nonneg {x z : ℝ} (hz : 0 < z) (hpos : 0 < Nat.floor (x / z)) :
    0 ≤ x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z := by
  have hxz : 0 ≤ x / z := by
    by_contra hneg
    have hfl0 : Nat.floor (x / z) = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
    omega
  have hle : (Nat.floor (x / z) : ℝ) ≤ x / z := Nat.floor_le hxz
  have hsq : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  rw [div_sqrt_eq_div_mul_sqrt hz]
  nlinarith [hsq]

private lemma floor_rem_le_sqrt {x z : ℝ} (hz : 0 < z) :
    x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z ≤ Real.sqrt z := by
  have hlt : x / z < (Nat.floor (x / z) : ℝ) + 1 := Nat.lt_floor_add_one (x / z)
  have hsq : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  rw [div_sqrt_eq_div_mul_sqrt hz]
  nlinarith [hsq]

/-- Antitonicity of `smoothingOptProfile` when $0 < z$ and $x \le \sqrt{z}$. -/
theorem smoothingOptProfile_antitone {x z : ℝ} {m : ℕ}
    (hz : 0 < z) (hxsqrt : x ≤ Real.sqrt z) :
    Antitone (smoothingOptProfile x z m) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  have hsq : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hxdiv : x / Real.sqrt z ≤ 1 := (div_le_one hsq).2 hxsqrt
  have h0_ge_sqrt : Real.sqrt z ≤ 1 - x / Real.sqrt z + Real.sqrt z := by linarith
  have hfloor_lt := floor_rem_le_sqrt (x := x) hz
  set q := Nat.floor (x / z)
  have hbound : ∀ k : Fin m,
      (k.1 = 0 → smoothingOptProfile x z m k = 1 - x / Real.sqrt z + Real.sqrt z) ∧
      (0 < k.1 → k.1 < q → smoothingOptProfile x z m k = Real.sqrt z) ∧
      (0 < k.1 → k.1 = q → smoothingOptProfile x z m k =
        x / Real.sqrt z - (q : ℝ) * Real.sqrt z) ∧
      (q < k.1 → smoothingOptProfile x z m k = 0) := fun k ↦
    ⟨fun hk ↦ by simp [smoothingOptProfile_def, hk],
     fun hk0 hkq ↦ smoothingOptProfile_of_lt_floor hk0.ne' hkq,
     fun hk0 hkq ↦ smoothingOptProfile_floor (Nat.floor_pos.1 (by omega)) hkq,
     fun hqk ↦ smoothingOptProfile_of_floor_lt hqk⟩
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [(hbound i).1 hi0]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [(hbound j).1 hj0]
    · rcases lt_trichotomy j.1 q with hjlt | hjeq | hjgt
      · rw [(hbound j).2.1 hjpos hjlt]; exact h0_ge_sqrt
      · rw [(hbound j).2.2.1 hjpos hjeq]; exact hfloor_lt.trans h0_ge_sqrt
      · rw [(hbound j).2.2.2 hjgt]; exact hsq.le.trans h0_ge_sqrt
  · rcases lt_trichotomy i.1 q with hilt | hieq | higt
    · rw [(hbound i).2.1 hipos hilt]
      rcases lt_trichotomy j.1 q with hjlt | hjeq | hjgt
      · rw [(hbound j).2.1 (by omega) hjlt]
      · rw [(hbound j).2.2.1 (by omega) hjeq]; exact hfloor_lt
      · rw [(hbound j).2.2.2 hjgt]; exact hsq.le
    · rw [(hbound i).2.2.1 hipos hieq]
      have hqpos : 0 < q := by omega
      have hrem_nn := floor_rem_nonneg hz hqpos
      rcases eq_or_lt_of_le (show q ≤ j.1 by omega) with hjeq | hjgt
      · rw [(hbound j).2.2.1 (by omega) hjeq.symm]
      · rw [(hbound j).2.2.2 hjgt]; exact hrem_nn
    · rw [(hbound i).2.2.2 higt, (hbound j).2.2.2 (by omega)]

/-- Nonnegativity of `smoothingOptProfile` when $0 < z$ and $x \le \sqrt{z}$. -/
theorem smoothingOptProfile_nonneg {x z : ℝ} {m : ℕ}
    (hz : 0 < z) (hxsqrt : x ≤ Real.sqrt z) (i : Fin m) :
    0 ≤ smoothingOptProfile x z m i := by
  have hsq : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hxdiv : x / Real.sqrt z ≤ 1 := (div_le_one hsq).2 hxsqrt
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [smoothingOptProfile_def]; split_ifs; linarith
  · rcases lt_trichotomy i.1 (Nat.floor (x / z)) with hilt | hieq | higt
    · rw [smoothingOptProfile_of_lt_floor hipos.ne' hilt]; exact hsq.le
    · rw [smoothingOptProfile_floor (Nat.floor_pos.1 (by omega)) hieq]
      exact floor_rem_nonneg hz (by omega)
    · rw [smoothingOptProfile_of_floor_lt higt]

private lemma sum_comp_smoothingOptProfile {x z : ℝ} {m : ℕ}
    (hz : 0 < z) (hzx : z ≤ x) (hxm : x / z ≤ (m : ℝ))
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : Fin m, f (smoothingOptProfile x z m i) =
      f (1 - x / Real.sqrt z + Real.sqrt z) +
        ((Nat.floor (x / z) : ℝ) - 1) * f (Real.sqrt z) +
        f (x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z) := by
  set q := Nat.floor (x / z)
  have h1xz : 1 ≤ x / z := (one_le_div hz).2 hzx
  have h1q : 1 ≤ q := Nat.floor_pos.2 h1xz
  have hq_le_xz : (q : ℝ) ≤ x / z := Nat.floor_le (by positivity)
  have hqm : q ≤ m := by exact_mod_cast hq_le_xz.trans hxm
  have h1m : 1 ≤ m := h1q.trans hqm
  let g : ℕ → ℝ := fun k ↦
    f (if k = 0 then 1 - x / Real.sqrt z + Real.sqrt z
      else if k < q then Real.sqrt z
      else if k = q then x / Real.sqrt z - (q : ℝ) * Real.sqrt z
      else 0)
  have hsum_range : ∑ i : Fin m, f (smoothingOptProfile x z m i) = ∑ k ∈ Finset.range m, g k := by
    have hc : (∑ i : Fin m, f (smoothingOptProfile x z m i)) = ∑ i : Fin m, g i.1 :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hc, Fin.sum_univ_eq_sum_range g m]
  rw [hsum_range]
  rcases hqm.eq_or_lt with hq_eq | hq_lt
  · have hxz_eq : x / z = (q : ℝ) := le_antisymm (hq_eq ▸ hxm) hq_le_xz
    have hrem : x / Real.sqrt z - (q : ℝ) * Real.sqrt z = 0 := by
      rw [div_sqrt_eq_div_mul_sqrt hz, hxz_eq, sub_self]
    rw [hrem, hf0, add_zero, Finset.sum_range_eq_add_Ico g h1m]
    have hg0 : g 0 = f (1 - x / Real.sqrt z + Real.sqrt z) := by simp [g]
    have hico : ∑ k ∈ Finset.Ico 1 m, g k = ((q : ℝ) - 1) * f (Real.sqrt z) := by
      have hcongr : ∑ k ∈ Finset.Ico 1 m, g k = ∑ _k ∈ Finset.Ico 1 m, f (Real.sqrt z) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hk0 : k ≠ 0 := by omega
        have hklt : k < q := by omega
        simp [g, hk0, hklt]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hq_eq, Nat.cast_sub h1m,
        Nat.cast_one]
    rw [hg0, hico]
  · have hsplit := Finset.sum_range_add_sum_Ico g (show q + 1 ≤ m by omega)
    have htail : ∑ k ∈ Finset.Ico (q + 1) m, g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      have hknlt : ¬ k < q := by omega
      have hkne : k ≠ q := by omega
      simp [g, hk0, hknlt, hkne, hf0]
    have hhead : ∑ k ∈ Finset.range (q + 1), g k =
        f (1 - x / Real.sqrt z + Real.sqrt z) +
          ((q : ℝ) - 1) * f (Real.sqrt z) +
          f (x / Real.sqrt z - (q : ℝ) * Real.sqrt z) := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico g h1q]
      have hg0 : g 0 = f (1 - x / Real.sqrt z + Real.sqrt z) := by simp [g]
      have hgq : g q = f (x / Real.sqrt z - (q : ℝ) * Real.sqrt z) := by
        have hq0 : q ≠ 0 := by omega
        simp [g, hq0]
      have hico : ∑ k ∈ Finset.Ico 1 q, g k = ((q : ℝ) - 1) * f (Real.sqrt z) := by
        have hcongr : ∑ k ∈ Finset.Ico 1 q, g k = ∑ _k ∈ Finset.Ico 1 q, f (Real.sqrt z) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hk0 : k ≠ 0 := by omega
          simp [g, hk0, hk.2]
        rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1q, Nat.cast_one]
      rw [hg0, hgq, hico]
    rw [← hsplit, htail, add_zero, hhead]

/-- Under the repaired hypotheses $0 < z \le x$ and $x / z \le m$, `smoothingOptProfile`
sums to $1$. -/
theorem smoothingOptProfile_sum_eq_one {x z : ℝ} {m : ℕ}
    (hz : 0 < z) (hzx : z ≤ x) (hxm : x / z ≤ (m : ℝ)) :
    ∑ i : Fin m, smoothingOptProfile x z m i = 1 := by
  change ∑ i : Fin m, id (smoothingOptProfile x z m i) = 1
  rw [sum_comp_smoothingOptProfile hz hzx hxm id rfl]
  dsimp only [id_eq]
  ring

private lemma prefix_sum_smoothingOptProfile_eq_of_le {x z : ℝ} {m n : ℕ}
    (hnpos : 0 < n) (hnm : n ≤ m) (hnq : n ≤ Nat.floor (x / z)) :
    (∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i) =
      1 - x / Real.sqrt z + (n : ℝ) * Real.sqrt z := by
  set q := Nat.floor (x / z)
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 1 - x / Real.sqrt z + Real.sqrt z
    else if k < q then Real.sqrt z
    else if k = q then x / Real.sqrt z - (q : ℝ) * Real.sqrt z
    else 0
  have hrew : (∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i) =
      ∑ k ∈ Finset.range n, g k := by
    have hc : (∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i) =
        ∑ i : Fin m, (if i.1 < n then g i.1 else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hc, Fin.sum_univ_eq_sum_range (fun k ↦ if k < n then g k else 0) m,
      ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hrew, Finset.sum_range_eq_add_Ico g hnpos]
  have hg0 : g 0 = 1 - x / Real.sqrt z + Real.sqrt z := by simp [g]
  have hico : ∑ k ∈ Finset.Ico 1 n, g k = ((n : ℝ) - 1) * Real.sqrt z := by
    have hcongr : ∑ k ∈ Finset.Ico 1 n, g k = ∑ _k ∈ Finset.Ico 1 n, Real.sqrt z := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      have hklt : k < q := by omega
      simp [g, hk0, hklt]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hnpos, Nat.cast_one]
  rw [hg0, hico]
  ring

/-- Every prefix sum of `smoothingOptProfile` is bounded above by $1 - x / \sqrt{z} +
j \sqrt{z}$ when $0 < z$ and $x \le \sqrt{z}$. -/
theorem smoothingOptProfile_prefix_sum_le {x z : ℝ} {m : ℕ}
    (hz : 0 < z) (hxsqrt : x ≤ Real.sqrt z) (j : ℕ) :
    (∑ i : Fin m with i.1 < j, smoothingOptProfile x z m i) ≤
      1 - x / Real.sqrt z + j * Real.sqrt z := by
  have hsq : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hxdiv : x / Real.sqrt z ≤ 1 := (div_le_one hsq).2 hxsqrt
  set q := Nat.floor (x / z)
  set n := min m j
  have hmin : (∑ i : Fin m with i.1 < j, smoothingOptProfile x z m i) =
      ∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i := by
    congr 1
    ext i
    simp [Finset.mem_filter, n]
  rw [hmin]
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.1 < n) = ∅ := by
      ext i; simp [hn0]
    rw [hfilt, Finset.sum_empty]
    have hnn : 0 ≤ (j : ℝ) * Real.sqrt z := by positivity
    linarith
  · have hnj : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast min_le_right m j
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · have hmpos : 0 < m := lt_of_lt_of_le hnpos (min_le_left m j)
      have hsing : (∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i) =
          smoothingOptProfile x z m ⟨0, hmpos⟩ := by
        refine Finset.sum_eq_single_of_mem (⟨0, hmpos⟩ : Fin m)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnpos⟩)
          fun i _ hi ↦ smoothingOptProfile_of_floor_lt (by
            have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
            omega)
      rw [hsing, smoothingOptProfile_def]
      simp only [ite_true]
      have h1j : (1 : ℝ) ≤ (j : ℝ) := by
        have : 1 ≤ j := Nat.lt_of_lt_of_le (by omega) (min_le_right m j)
        exact_mod_cast this
      nlinarith [hsq]
    · rcases le_or_gt n q with hnq | hqn
      · rw [prefix_sum_smoothingOptProfile_eq_of_le hnpos (min_le_left m j) hnq]
        nlinarith [hsq]
      · let g : ℕ → ℝ := fun k ↦
          if k = 0 then 1 - x / Real.sqrt z + Real.sqrt z
          else if k < q then Real.sqrt z
          else if k = q then x / Real.sqrt z - (q : ℝ) * Real.sqrt z
          else 0
        have hrew : (∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i) =
            ∑ k ∈ Finset.range n, g k := by
          have hc : (∑ i : Fin m with i.1 < n, smoothingOptProfile x z m i) =
              ∑ i : Fin m, (if i.1 < n then g i.1 else 0) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
          rw [hc, Fin.sum_univ_eq_sum_range (fun k ↦ if k < n then g k else 0) m,
            ← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hrew]
        have hsplit := Finset.sum_range_add_sum_Ico g (show q + 1 ≤ n by omega)
        have htail : ∑ k ∈ Finset.Ico (q + 1) n, g k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hk0 : k ≠ 0 := by omega
          have hknlt : ¬ k < q := by omega
          have hkne : k ≠ q := by omega
          simp [g, hk0, hknlt, hkne]
        have hhead : ∑ k ∈ Finset.range (q + 1), g k = 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico g hqpos]
          have hg0 : g 0 = 1 - x / Real.sqrt z + Real.sqrt z := by simp [g]
          have hgq : g q = x / Real.sqrt z - (q : ℝ) * Real.sqrt z := by
            have hq0 : q ≠ 0 := by omega
            simp [g, hq0]
          have hico : ∑ k ∈ Finset.Ico 1 q, g k = ((q : ℝ) - 1) * Real.sqrt z := by
            have hcongr : ∑ k ∈ Finset.Ico 1 q, g k = ∑ _k ∈ Finset.Ico 1 q, Real.sqrt z := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_Ico] at hk
              have hk0 : k ≠ 0 := by omega
              simp [g, hk0, hk.2]
            rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hqpos,
              Nat.cast_one]
          rw [hg0, hgq, hico]
          ring
        rw [← hsplit, htail, add_zero, hhead]
        have hlt_xz : x / z < (q : ℝ) + 1 := Nat.lt_floor_add_one (x / z)
        have hq1_le_j : (q : ℝ) + 1 ≤ (j : ℝ) := by
          have : q + 1 ≤ j := le_trans (by omega) (min_le_right m j)
          exact_mod_cast this
        rw [div_sqrt_eq_div_mul_sqrt hz]
        nlinarith [hsq]

private lemma abel_sum_sq_le_of_prefixSum_le {m : ℕ} {v w : Fin m → ℝ}
    (hv : Antitone v) (hw : Antitone w) (hsum : ∑ i, v i = ∑ i, w i)
    (hpref : ∀ k : ℕ, (∑ i : Fin m with i.1 < k, v i) ≤ ∑ i : Fin m with i.1 < k, w i) :
    ∑ i, v i ^ 2 ≤ ∑ i, w i ^ 2 := by
  cases m with
  | zero => simp
  | succ n =>
    let a : Fin (n + 1) → ℝ := fun i ↦ w i + v i
    let d : Fin (n + 1) → ℝ := fun i ↦ w i - v i
    let P : ℕ → ℝ := fun k ↦ TauCeti.prefixSum k d
    have ha : Antitone a := hw.add hv
    have hP0 : P 0 = 0 := TauCeti.prefixSum_zero d
    have hPn : P (n + 1) = 0 := by
      simp [P, TauCeti.prefixSum_of_le le_rfl, d, Finset.sum_sub_distrib, hsum]
    have hP_nn : ∀ k : ℕ, 0 ≤ P k := fun k ↦ by
      rw [show P k = TauCeti.prefixSum k d from rfl, TauCeti.prefixSum_def]
      simp only [d, Finset.sum_sub_distrib, sub_nonneg]
      exact hpref k
    have hdiff : ∀ i : Fin (n + 1), d i = P (i.1 + 1) - P i.1 := fun i ↦ by
      have hsucc := TauCeti.prefixSum_succ i.isLt d
      change P (i.1 + 1) = P i.1 + d i at hsucc
      linarith
    have hid : ∑ i : Fin (n + 1), (w i ^ 2 - v i ^ 2) =
        ∑ j : Fin n, (a j.castSucc - a j.succ) * P (j.1 + 1) := by
      have hmul : ∑ i : Fin (n + 1), (w i ^ 2 - v i ^ 2) =
          ∑ i : Fin (n + 1), (a i * P (i.1 + 1) - a i * P i.1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : w i ^ 2 - v i ^ 2 = a i * d i := by simp [a, d]; ring
        rw [h1, hdiff i, mul_sub]
      rw [hmul, Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, hPn, hP0, mul_zero,
        add_zero, zero_add]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hpos : 0 ≤ ∑ i : Fin (n + 1), (w i ^ 2 - v i ^ 2) := by
      rw [hid]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hP_nn (j.1 + 1))
      exact sub_nonneg.2 (ha (Fin.castSucc_le_succ j))
    rw [Finset.sum_sub_distrib, sub_nonneg] at hpos
    exact hpos

/-- Majorization and Abel summation optimality: under the sharp repaired hypotheses
$0 < z \le x \le \sqrt{z}$ and $x / z \le m$, every feasible antitone nonnegative tuple $v$
satisfies $\sum v_i^2 \le \sum (v^*_i)^2$. -/
theorem smoothing_sum_sq_le_optProfile {m : ℕ} {x z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hxsqrt : x ≤ Real.sqrt z) (hxm : x / z ≤ (m : ℝ))
    {v : Fin m → ℝ} (hv_anti : Antitone v) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_sum : ∑ i, v i = 1)
    (hv_prefix : ∀ j : ℕ, 1 ≤ j → j < m →
      (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) :
    ∑ i, v i ^ 2 ≤ ∑ i, smoothingOptProfile x z m i ^ 2 := by
  have hw_anti : Antitone (smoothingOptProfile x z m) := smoothingOptProfile_antitone hz hxsqrt
  have hw_sum : ∑ i : Fin m, smoothingOptProfile x z m i = 1 :=
    smoothingOptProfile_sum_eq_one hz hzx hxm
  set q := Nat.floor (x / z)
  have h1xz : 1 ≤ x / z := (one_le_div hz).2 hzx
  have h1q : 1 ≤ q := Nat.floor_pos.2 h1xz
  have hpref : ∀ k : ℕ, (∑ i : Fin m with i.1 < k, v i) ≤
      ∑ i : Fin m with i.1 < k, smoothingOptProfile x z m i := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rcases le_or_gt m k with hmk | hkm
      · have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.1 < k) = Finset.univ := by
          ext i
          simp [i.isLt.trans_le hmk]
        rw [hfilt, hv_sum, hw_sum]
      · rcases le_or_gt k q with hkq | hqk
        · rw [prefix_sum_smoothingOptProfile_eq_of_le hk_pos hkm.le hkq]
          exact hv_prefix k hk_pos hkm
        · have hw_tail : (∑ i : Fin m with i.1 < k, smoothingOptProfile x z m i) =
              ∑ i : Fin m, smoothingOptProfile x z m i := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < k)
              (smoothingOptProfile x z m)]
            have hzero : (∑ i : Fin m with ¬ i.1 < k, smoothingOptProfile x z m i) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              rw [Finset.mem_filter] at hi
              exact smoothingOptProfile_of_floor_lt (by omega)
            rw [hzero, add_zero]
          rw [hw_tail, hw_sum, ← hv_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ ↦ hv_nonneg i
  exact abel_sum_sq_le_of_prefixSum_le hv_anti hw_anti (hv_sum.trans hw_sum.symm) hpref

/-- Exact closed-form evaluation of $\sum_{i=0}^{m-1} (v^*_i)^2$ under the repaired hypotheses
$0 < z \le x$ and $x / z \le m$. -/
theorem smoothingOptProfile_sum_sq_eq {x z : ℝ} {m : ℕ}
    (hz : 0 < z) (hzx : z ≤ x) (hxm : x / z ≤ (m : ℝ)) :
    ∑ i : Fin m, smoothingOptProfile x z m i ^ 2 =
      (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 +
        ((Nat.floor (x / z) : ℝ) - 1) * z +
        (x / Real.sqrt z - (Nat.floor (x / z) : ℝ) * Real.sqrt z) ^ 2 := by
  rw [sum_comp_smoothingOptProfile hz hzx hxm (fun t ↦ t ^ 2) (by norm_num), Real.sq_sqrt hz.le]

/-- Sharp quadratic upper bound for the discrete convex smoothing problem: under
$0 < z \le x \le \sqrt{z}$ and $x / z \le m$, any feasible antitone nonnegative tuple $v$ satisfies
$\sum v_i^2 \le (1 - x/\sqrt{z} + \sqrt{z})^2 + (x/z - 1) z$. -/
theorem smoothing_sum_sq_le {m : ℕ} {x z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hxsqrt : x ≤ Real.sqrt z) (hxm : x / z ≤ (m : ℝ))
    {v : Fin m → ℝ} (hv_anti : Antitone v) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_sum : ∑ i, v i = 1)
    (hv_prefix : ∀ j : ℕ, 1 ≤ j → j < m →
      (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) :
    ∑ i, v i ^ 2 ≤ (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z := by
  have hle := smoothing_sum_sq_le_optProfile hz hzx hxsqrt hxm hv_anti hv_nonneg hv_sum hv_prefix
  rw [smoothingOptProfile_sum_sq_eq hz hzx hxm] at hle
  set q := (Nat.floor (x / z) : ℝ)
  set r := x / z - q
  have hxz_nn : 0 ≤ x / z := div_nonneg (hz.le.trans hzx) hz.le
  have hr_nn : 0 ≤ r := sub_nonneg.2 (Nat.floor_le hxz_nn)
  have hr_lt : r < 1 := by
    have := Nat.lt_floor_add_one (x / z)
    linarith
  have hrem : (x / Real.sqrt z - q * Real.sqrt z) ^ 2 = r ^ 2 * z := by
    rw [div_sqrt_eq_div_mul_sqrt hz, ← sub_mul, mul_pow, Real.sq_sqrt hz.le]
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hbound : (q - 1) * z + (x / Real.sqrt z - q * Real.sqrt z) ^ 2 ≤ (x / z - 1) * z := by
    rw [hrem]
    have hxq : x / z - 1 = q - 1 + r := by simp [r]
    rw [hxq]
    nlinarith [hz]
  linarith

/-- Variant of `smoothing_sum_sq_le` replacing $x / z \le m$ by the stricter integer
dimension bound $\lfloor x / z \rfloor + 1 \le m$. -/
theorem smoothing_sum_sq_le_of_floor_succ_le {m : ℕ} {x z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hxsqrt : x ≤ Real.sqrt z)
    (hfloor : Nat.floor (x / z) + 1 ≤ m)
    {v : Fin m → ℝ} (hv_anti : Antitone v) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_sum : ∑ i, v i = 1)
    (hv_prefix : ∀ j : ℕ, 1 ≤ j → j < m →
      (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) :
    ∑ i, v i ^ 2 ≤ (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z := by
  have hxm : x / z ≤ (m : ℝ) := by
    have h1 : x / z < (Nat.floor (x / z) : ℝ) + 1 := Nat.lt_floor_add_one (x / z)
    have h2 : (Nat.floor (x / z) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hfloor
    exact (h1.trans_le h2).le
  exact smoothing_sum_sq_le hz hzx hxsqrt hxm hv_anti hv_nonneg hv_sum hv_prefix

/-- Explicit intended-domain witness ($z = 1/6, x = 1/3, m = 3$): all sharp repaired hypotheses
and $\lfloor x / z \rfloor + 1 \le m$ hold jointly, `smoothingOptProfile` is feasible and
attains the quadratic upper bound, and `![1/2, 1/4, 1/4]` is a strictly suboptimal feasible
vector. -/
theorem smoothing_nonvacuous_witness :
    let x : ℝ := 1 / 3
    let z : ℝ := 1 / 6
    let m : ℕ := 3
    let v : Fin m → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    (0 < z ∧ z ≤ x ∧ x ≤ Real.sqrt z ∧
        x / z ≤ (m : ℝ) ∧ Nat.floor (x / z) + 1 ≤ m) ∧
      (Antitone (smoothingOptProfile x z m) ∧
        (∀ i, 0 ≤ smoothingOptProfile x z m i) ∧
        ∑ i, smoothingOptProfile x z m i = 1 ∧
        (∀ j : ℕ, 1 ≤ j → j < m →
          (∑ i : Fin m with i.1 < j, smoothingOptProfile x z m i) ≤
            1 - x / Real.sqrt z + j * Real.sqrt z) ∧
        ∑ i, smoothingOptProfile x z m i ^ 2 =
          (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z) ∧
      (Antitone v ∧ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        (∀ j : ℕ, 1 ≤ j → j < m →
          (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + j * Real.sqrt z) ∧
        ∑ i, v i ^ 2 < ∑ i, smoothingOptProfile x z m i ^ 2) := by
  dsimp only
  have hz : (0 : ℝ) < 1 / 6 := by norm_num
  have hzx : (1 / 6 : ℝ) ≤ 1 / 3 := by norm_num
  have hxsqrt : (1 / 3 : ℝ) ≤ Real.sqrt (1 / 6) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hfloor : Nat.floor ((1 / 3 : ℝ) / (1 / 6)) = 2 := by
    rw [show (1 / 3 : ℝ) / (1 / 6) = (2 : ℕ) by norm_num, Nat.floor_natCast]
  have hxm : (1 / 3 : ℝ) / (1 / 6) ≤ (3 : ℕ) := by norm_num
  have hsq_val : Real.sqrt (1 / 6 : ℝ) ^ 2 = 1 / 6 := Real.sq_sqrt hz.le
  have hsq_pos : 0 < Real.sqrt (1 / 6 : ℝ) := Real.sqrt_pos.2 hz
  have hopt_sq : ∑ i : Fin 3, smoothingOptProfile (1 / 3) (1 / 6) 3 i ^ 2 =
      (1 - (1 / 3 : ℝ) / Real.sqrt (1 / 6) + Real.sqrt (1 / 6)) ^ 2 +
        ((1 / 3 : ℝ) / (1 / 6) - 1) * (1 / 6) := by
    rw [smoothingOptProfile_sum_sq_eq hz hzx hxm, hfloor]
    rw [div_sqrt_eq_div_mul_sqrt hz]
    norm_num
  refine ⟨⟨hz, hzx, hxsqrt, hxm, by omega⟩,
    ⟨smoothingOptProfile_antitone hz hxsqrt,
      smoothingOptProfile_nonneg hz hxsqrt,
      smoothingOptProfile_sum_eq_one hz hzx hxm,
      fun j _ _ ↦ smoothingOptProfile_prefix_sum_le hz hxsqrt j,
      hopt_sq⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · intro j hj1 hjm
    have hj : j = 1 ∨ j = 2 := by omega
    rw [div_sqrt_eq_div_mul_sqrt hz]
    rcases hj with rfl | rfl
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 1) = {0} := by decide
      rw [hfilt, Finset.sum_singleton]
      have hroot : Real.sqrt (1 / 6 : ℝ) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]
        norm_num
      simp only [Matrix.cons_val_zero]
      linarith
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
      rw [hfilt, Finset.sum_pair (by decide)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hsq_pos]
  · rw [hopt_sq, div_sqrt_eq_div_mul_sqrt hz, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    nlinarith [hsq_val, hsq_pos]

end Papers.arxiv_2111_13342
