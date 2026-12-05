module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Papers.arxiv_2104_13006.Cylinders
public import Papers.arxiv_2104_13006.SequenceExponent

/-!
# Exponent of Convergence and Growth-Rate Sets of Engel Series Digits

This module formalizes under standard Lean axioms the Engel digit exponent of convergence,
polynomial and general $\phi$-growth rate sets, reciprocal duality, and the $e - 2$ benchmark for
Lei Shang and Min Wu, *On the exponent of convergence of Engel series* (`arXiv:2104.13006v1`):

1. **Engel exponent of convergence (`Papers.arxiv_2104_13006.engelConvExp`)**: The infimum in
   `ℝ≥0∞` of exponents `s : ℝ≥0` for which $\sum d_n(x)^{-s}$ converges over active Engel digit
   indices, vanishing on points outside $(0, 1)$, finite Engel expansions, and rational points in
   $(0, 1)$, agreeing with `Papers.arxiv_2104_13006.seqConvExp (fun n ↦ engelDigit n x)` and
   $\limsup_{n \to \infty} \frac{\log n}{\log d_n(x)}$ on irrationals in $(0, 1)$, and invariant
   under eventual digit equality and `Papers.arxiv_2104_13006.engelMap`.
2. **Lower polynomial growth rate (`Papers.arxiv_2104_13006.engelLowerGrowth`) and exact growth
   set (`Papers.arxiv_2104_13006.engelExactGrowthSet`)**: Definition of
   $D(x) = \liminf_{n \to \infty} \frac{\log d_n(x)}{\log n}$ in `ℝ≥0∞`, vanishing on rationals,
   reciprocal duality $\lambda(x) = D(x)^{-1}$ on irrationals in $(0, 1)$, and inclusion of the
   exact limit set into the lower-growth level set.
3. **General $\phi$-growth level set (`Papers.arxiv_2104_13006.engelPhiLevelSet`) and exponential
   base (`Papers.arxiv_2104_13006.engelPhiExpBase`)**: Definition of $\Lambda_\phi$ and the
   extended exponential base $A$ satisfying $\log A = \limsup_{n \to \infty} \frac{\log \phi(n)}{n}$
   and $1 \le A$ whenever $\phi(n) \ge 1$ eventually.
4. **Euler's number benchmark ($e - 2$)**: Exact limit $e - 2 \in \mathrm{engelExactGrowthSet}(1)$,
   $D(e - 2) = 1$, and $\lambda(e - 2) = 1$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- **Engel exponent of convergence**:
  - `engelConvExp`, `engelConvExp_def`.
  - `engelConvExp_of_hasFiniteEngelExpansion`, `engelConvExp_of_not_mem_Ioo`,
    `engelConvExp_of_not_irrational`.
  - `engelConvExp_eq_seqConvExp_of_irrational`, `engelConvExp_eq_limsup_of_irrational`.
  - `engelConvExp_eq_of_eventually_engelDigit_eq`, `engelConvExp_engelMap`.
- **Lower polynomial growth rate and exact polynomial growth set**:
  - `engelLowerGrowth`, `engelLowerGrowth_def`,
    `engelLowerGrowth_of_not_mem_Ioo`, `engelLowerGrowth_of_not_irrational`,
    `engelLowerGrowth_eq_of_eventually_engelDigit_eq`.
  - `engelConvExp_eq_inv_engelLowerGrowth_of_irrational`,
    `engelLowerGrowth_eq_inv_engelConvExp_of_irrational`.
  - `engelExactGrowthSet`, `engelExactGrowthSet_def`, `mem_engelExactGrowthSet_iff`,
    `engelExactGrowthSet_subset_Ioo`, `engelLowerGrowth_eq_of_mem_engelExactGrowthSet`,
    `engelExactGrowthSet_subset_engelLowerGrowth_eq`.
- **General $\phi$-growth level set and exponential base**:
  - `engelPhiLevelSet`, `engelPhiLevelSet_def`, `mem_engelPhiLevelSet_iff`,
    `engelPhiLevelSet_subset_Ioo`.
  - `engelPhiExpBase`, `engelPhiExpBase_def`, `log_engelPhiExpBase`,
    `one_le_engelPhiExpBase`.
- **Euler's number benchmark ($e - 2$)**:
  - `exp_one_sub_two_mem_engelExactGrowthSet`, `engelLowerGrowth_exp_one_sub_two`,
    `engelConvExp_exp_one_sub_two`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 1, lines 86, 129–133,
  150: definition of $\lambda(x)$ in Eq. (4) (`engelConvExp`), vanishing on finite
  expansions and rationals (`engelConvExp_of_hasFiniteEngelExpansion`,
  `engelConvExp_of_not_irrational`), benchmark $\lambda(e - 2) = 1$
  (`engelConvExp_exp_one_sub_two`), and limsup representation on irrationals
  (`engelConvExp_eq_limsup_of_irrational`).
- `main.tex` (`arXiv:2104.13006v1`), Section 4, lines 546–548,
  573–582: lower polynomial growth rate $D(x)$ (`engelLowerGrowth`), reciprocal duality with
  $\lambda(x)$ (`engelConvExp_eq_inv_engelLowerGrowth_of_irrational`,
  `engelLowerGrowth_eq_inv_engelConvExp_of_irrational`), and exact polynomial growth set in
  Eq. (6) (`engelExactGrowthSet`,
  `engelExactGrowthSet_subset_engelLowerGrowth_eq`).
- `main.tex` (`arXiv:2104.13006v1`), Section 4, lines 815–837:
  level set $\Lambda_\phi$ and exponential base $A$ in Theorem 4.4
  (`engelPhiLevelSet`, `engelPhiExpBase`, `log_engelPhiExpBase`,
  `one_le_engelPhiExpBase`).
-/

@[expose] public section

open Real
open scoped NNReal ENNReal

namespace Papers.arxiv_2104_13006

/-! ### 1. Engel exponent of convergence $\lambda(x)$ -/

/-- The exponent of convergence $\lambda(x) \in [0, \infty]$ of the active Engel digits of $x$,
defined as the infimum of $s \ge 0$ such that $\sum d_n(x)^{-s}$ converges over active indices
$n \ge 1$ with $T^{n - 1}(x) \in (0, 1)$. -/
noncomputable def engelConvExp (x : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0)
    (_ : Summable (fun i : {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} ↦
      (engelDigit i.1 x : ℝ) ^ (-(s : ℝ)))),
    (s : ℝ≥0∞)

/-- Definitional unfolding of `Real.engelConvExp`. -/
theorem engelConvExp_def (x : ℝ) :
    engelConvExp x =
      ⨅ (s : ℝ≥0)
        (_ : Summable (fun i : {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} ↦
          (engelDigit i.1 x : ℝ) ^ (-(s : ℝ)))),
        (s : ℝ≥0∞) :=
  rfl

/-- Any real number $x$ with a finite Engel series expansion has `engelConvExp x = 0`. -/
theorem engelConvExp_of_hasFiniteEngelExpansion {x : ℝ} (hfin : HasFiniteEngelExpansion x) :
    engelConvExp x = 0 := by
  obtain ⟨k, _, hk0⟩ := hasFiniteEngelExpansion_iff.mp hfin
  have hfinite : Finite {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} := by
    refine Finite.of_injective
      (fun i : {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} ↦
        (⟨i.1, ?_⟩ : Fin (k + 1)))
      fun i j hij ↦ Subtype.ext (Fin.mk.inj hij)
    by_contra hnot
    have hzero : engelMap^[i.1 - 1] x = 0 :=
      engelMap_iterate_eq_zero_of_eq_zero hk0 (by omega)
    exact (hzero ▸ i.2.2).1.false
  have hs0 : Summable (fun i : {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} ↦
      (engelDigit i.1 x : ℝ) ^ (-((0 : ℝ≥0) : ℝ))) := by
    let _ : Fintype {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} :=
      Fintype.ofFinite _
    exact hasSum_fintype _ |>.summable
  rw [engelConvExp_def, ← nonpos_iff_eq_zero]
  exact iInf₂_le (0 : ℝ≥0) hs0

/-- Outside the open unit interval $(0, 1)$, `Real.engelConvExp` vanishes. -/
theorem engelConvExp_of_not_mem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo 0 1) :
    engelConvExp x = 0 :=
  engelConvExp_of_hasFiniteEngelExpansion
    (hasFiniteEngelExpansion_iff.mpr ⟨1, le_rfl, by simpa using engelMap_of_not_mem_Ioo hx⟩)

/-- Every rational (non-irrational) number $x \in (0, 1)$ has `engelConvExp x = 0`. -/
theorem engelConvExp_of_not_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hrat : ¬ Irrational x) :
    engelConvExp x = 0 :=
  engelConvExp_of_hasFiniteEngelExpansion
    ((hasFiniteEngelExpansion_iff_not_irrational hx).mpr hrat)

/-- For an irrational number $x \in (0, 1)$, `Real.engelConvExp x` agrees with the sequence
exponent of convergence `Real.seqConvExp (fun n ↦ engelDigit n x)`. -/
theorem engelConvExp_eq_seqConvExp_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hirr : Irrational x) :
    engelConvExp x = seqConvExp (fun n ↦ engelDigit n x) := by
  have hall := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  let e : ℕ ≃ {n : ℕ // 1 ≤ n ∧ engelMap^[n - 1] x ∈ Set.Ioo 0 1} :=
    { toFun := fun m ↦
        ⟨m + 1, Nat.le_add_left 1 m,
          (two_le_engelDigit_iff (Nat.le_add_left 1 m)).mp (hall (m + 1) (Nat.le_add_left 1 m))⟩
      invFun := fun i ↦ i.1 - 1
      left_inv := fun _ ↦ rfl
      right_inv := fun i ↦ Subtype.ext (Nat.sub_add_cancel i.2.1) }
  rw [engelConvExp_def, seqConvExp_def]
  exact iInf_congr fun s ↦ iInf_congr_Prop e.summable_iff.symm fun _ ↦ rfl

/-- For an irrational number $x \in (0, 1)$, `Real.engelConvExp x` equals
$\limsup_{n \to \infty} \frac{\log n}{\log d_n(x)}$ in `ℝ≥0∞`. -/
theorem engelConvExp_eq_limsup_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hirr : Irrational x) :
    engelConvExp x =
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (engelDigit n x)))
        Filter.atTop := by
  rw [engelConvExp_eq_seqConvExp_of_irrational hx hirr]
  exact seqConvExp_eq_limsup_log_div_log
    ((irrational_iff_forall_two_le_engelDigit hx).mp hirr)
    (engelDigit_mono_of_irrational hx hirr)

private lemma irrational_of_eventually_engelDigit_eq {x y : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (h : ∀ᶠ n in Filter.atTop, engelDigit n x = engelDigit n y) (hirr : Irrational x) :
    Irrational y := by
  by_contra hnot
  obtain ⟨k, _, hk0⟩ :=
    hasFiniteEngelExpansion_iff.mp ((hasFiniteEngelExpansion_iff_not_irrational hy).mpr hnot)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  set n := max N (k + 1)
  have hn1 : 1 ≤ n := by omega
  have hzero : engelMap^[n - 1] y = 0 :=
    engelMap_iterate_eq_zero_of_eq_zero hk0 (by omega)
  have hy_not : ¬ 2 ≤ engelDigit n y := by
    rw [two_le_engelDigit_iff hn1, hzero]
    exact fun hmem ↦ hmem.1.false
  have hx2 : 2 ≤ engelDigit n x :=
    (irrational_iff_forall_two_le_engelDigit hx).mp hirr n hn1
  exact hy_not (hN n (le_max_left N (k + 1)) ▸ hx2)

/-- If $x, y \in (0, 1)$ have eventually equal Engel digits, then
`engelConvExp x = engelConvExp y`. -/
theorem engelConvExp_eq_of_eventually_engelDigit_eq {x y : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (h : ∀ᶠ n in Filter.atTop, engelDigit n x = engelDigit n y) :
    engelConvExp x = engelConvExp y := by
  by_cases hirr : Irrational x
  · have hirr_y : Irrational y := irrational_of_eventually_engelDigit_eq hx hy h hirr
    rw [engelConvExp_eq_seqConvExp_of_irrational hx hirr,
      engelConvExp_eq_seqConvExp_of_irrational hy hirr_y]
    exact seqConvExp_congr_eventually h
  · have hrat_y : ¬ Irrational y := fun hy_irr ↦
      hirr (irrational_of_eventually_engelDigit_eq hy hx (h.mono fun _ hn ↦ hn.symm) hy_irr)
    rw [engelConvExp_of_not_irrational hx hirr, engelConvExp_of_not_irrational hy hrat_y]

/-- Shift invariance of `Real.engelConvExp` under `Real.engelMap` on $(0, 1)$. -/
theorem engelConvExp_engelMap {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    engelConvExp (engelMap x) = engelConvExp x := by
  by_cases hfin : HasFiniteEngelExpansion x
  · obtain ⟨k, hk1, hk0⟩ := hasFiniteEngelExpansion_iff.mp hfin
    have hfinT : HasFiniteEngelExpansion (engelMap x) := by
      refine hasFiniteEngelExpansion_iff.mpr ⟨k, hk1, ?_⟩
      rw [← Function.iterate_succ_apply engelMap k x, Function.iterate_succ_apply' engelMap k x,
        hk0, engelMap_zero]
    rw [engelConvExp_of_hasFiniteEngelExpansion hfinT,
      engelConvExp_of_hasFiniteEngelExpansion hfin]
  · have hirr : Irrational x := (irrational_iff_not_hasFiniteEngelExpansion hx).mpr hfin
    have hall := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
    have hTx : engelMap x ∈ Set.Ioo 0 1 := by
      simpa using (two_le_engelDigit_iff (by decide : 1 ≤ 2)).mp (hall 2 (by decide))
    have hirrT : Irrational (engelMap x) := by
      rw [irrational_iff_forall_two_le_engelDigit hTx]
      intro n hn
      rw [← engelDigit_succ hn x]
      exact hall (n + 1) (Nat.le_add_left 1 n)
    rw [engelConvExp_eq_seqConvExp_of_irrational hTx hirrT,
      engelConvExp_eq_seqConvExp_of_irrational hx hirr, seqConvExp_def, seqConvExp_def]
    refine iInf_congr fun s ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    have hfun : (fun n : ℕ ↦ (engelDigit (n + 1) (engelMap x) : ℝ) ^ (-(s : ℝ))) =
        fun n : ℕ ↦ (engelDigit (n + 1 + 1) x : ℝ) ^ (-(s : ℝ)) := by
      ext n
      rw [engelDigit_succ (Nat.le_add_left 1 n) x]
    rw [hfun]
    exact summable_nat_add_iff (f := fun k : ℕ ↦ (engelDigit (k + 1) x : ℝ) ^ (-(s : ℝ))) 1

/-! ### 2. Lower polynomial growth rate $D(x)$ and exact polynomial growth set -/

/-- The lower polynomial growth rate $D(x) \in [0, \infty]$ of the Engel digits of $x$, defined as
$\liminf_{n \to \infty} \frac{\log d_n(x)}{\log n}$ in `ℝ≥0∞`. -/
noncomputable def engelLowerGrowth (x : ℝ) : ℝ≥0∞ :=
  Filter.liminf
    (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n)) Filter.atTop

/-- Definitional unfolding of `Real.engelLowerGrowth`. -/
theorem engelLowerGrowth_def (x : ℝ) :
    engelLowerGrowth x =
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n)) Filter.atTop :=
  rfl

private lemma engelLowerGrowth_of_hasFiniteEngelExpansion {x : ℝ}
    (hfin : HasFiniteEngelExpansion x) :
    engelLowerGrowth x = 0 := by
  obtain ⟨k, _, hk0⟩ := hasFiniteEngelExpansion_iff.mp hfin
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hzero : engelMap^[n - 1] x = 0 :=
      engelMap_iterate_eq_zero_of_eq_zero hk0 (by omega)
    have hd0 : engelDigit n x = 0 := by
      by_contra hne
      have hmem := (engelDigit_ne_zero_iff (by omega : 1 ≤ n)).mp hne
      exact (hzero ▸ hmem).1.false
    simp [hd0]
  rw [engelLowerGrowth_def, Filter.liminf_congr hev, Filter.liminf_const]

/-- Outside $(0, 1)$, `Real.engelLowerGrowth` vanishes. -/
theorem engelLowerGrowth_of_not_mem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo 0 1) :
    engelLowerGrowth x = 0 :=
  engelLowerGrowth_of_hasFiniteEngelExpansion
    (hasFiniteEngelExpansion_iff.mpr ⟨1, le_rfl, by simpa using engelMap_of_not_mem_Ioo hx⟩)

/-- Every rational (non-irrational) number $x \in (0, 1)$ has `engelLowerGrowth x = 0`. -/
theorem engelLowerGrowth_of_not_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hrat : ¬ Irrational x) :
    engelLowerGrowth x = 0 :=
  engelLowerGrowth_of_hasFiniteEngelExpansion
    ((hasFiniteEngelExpansion_iff_not_irrational hx).mpr hrat)

/-- If two real numbers have eventually equal Engel digits, then they have the same lower
polynomial growth rate `Real.engelLowerGrowth`. -/
theorem engelLowerGrowth_eq_of_eventually_engelDigit_eq {x y : ℝ}
    (h : ∀ᶠ n in Filter.atTop, engelDigit n x = engelDigit n y) :
    engelLowerGrowth x = engelLowerGrowth y := by
  rw [engelLowerGrowth_def, engelLowerGrowth_def]
  exact Filter.liminf_congr (h.mono fun _ hn ↦ by rw [hn])

/-- Reciprocal duality $\lambda(x) = D(x)^{-1}$ in `ℝ≥0∞` for irrational $x \in (0, 1)$. -/
theorem engelConvExp_eq_inv_engelLowerGrowth_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hirr : Irrational x) :
    engelConvExp x = (engelLowerGrowth x)⁻¹ := by
  let g : ℝ≥0∞ ≃o (ℝ≥0∞)ᵒᵈ :=
    { toFun := fun z ↦ OrderDual.toDual z⁻¹
      invFun := fun z ↦ (OrderDual.ofDual z)⁻¹
      left_inv := inv_inv
      right_inv := fun z ↦ OrderDual.toDual_inj.mpr (inv_inv (OrderDual.ofDual z))
      map_rel_iff' := ENNReal.inv_le_inv }
  have hdual : (engelLowerGrowth x)⁻¹ =
      Filter.limsup
        (fun n : ℕ ↦ (ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n))⁻¹)
        Filter.atTop := by
    rw [engelLowerGrowth_def]
    exact congrArg OrderDual.ofDual
      (g.liminf_apply (f := Filter.atTop)
        (u := fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n)))
  rw [engelConvExp_eq_limsup_of_irrational hx hirr, hdual]
  refine Filter.limsup_congr ?_
  have hall := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hd2 : 2 ≤ engelDigit n x := hall n (by omega)
  have hlog_n_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
  have hlog_d_pos : 0 < Real.log (engelDigit n x : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hd2)
  rw [← ENNReal.ofReal_inv_of_pos (div_pos hlog_d_pos hlog_n_pos), inv_div]

/-- Reciprocal duality $D(x) = \lambda(x)^{-1}$ in `ℝ≥0∞` for irrational $x \in (0, 1)$. -/
theorem engelLowerGrowth_eq_inv_engelConvExp_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hirr : Irrational x) :
    engelLowerGrowth x = (engelConvExp x)⁻¹ := by
  rw [engelConvExp_eq_inv_engelLowerGrowth_of_irrational hx hirr, inv_inv]

/-- The set of points $x \in (0, 1)$ whose Engel digits have exact polynomial growth exponent
$\alpha \in [0, \infty]$, i.e., $\lim_{n \to \infty} \frac{\log d_n(x)}{\log n} = \alpha$. -/
def engelExactGrowthSet (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 |
    Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n))
      Filter.atTop (nhds α)}

/-- Definitional unfolding of `Real.engelExactGrowthSet`. -/
theorem engelExactGrowthSet_def (α : ℝ≥0∞) :
    engelExactGrowthSet α =
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        Filter.Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n))
          Filter.atTop (nhds α)} :=
  rfl

/-- Membership characterization for `Real.engelExactGrowthSet`. -/
@[simp, grind =]
theorem mem_engelExactGrowthSet_iff {α : ℝ≥0∞} {x : ℝ} :
    x ∈ engelExactGrowthSet α ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / Real.log n))
          Filter.atTop (nhds α) :=
  Iff.rfl

/-- Every point of `Real.engelExactGrowthSet α` lies in $(0, 1)$. -/
theorem engelExactGrowthSet_subset_Ioo (α : ℝ≥0∞) :
    engelExactGrowthSet α ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- If $x \in \mathrm{engelExactGrowthSet}(\alpha)$, then `engelLowerGrowth x = α`. -/
theorem engelLowerGrowth_eq_of_mem_engelExactGrowthSet {α : ℝ≥0∞} {x : ℝ}
    (hx : x ∈ engelExactGrowthSet α) :
    engelLowerGrowth x = α := by
  rw [engelLowerGrowth_def]
  exact hx.2.liminf_eq

/-- The exact polynomial growth set `Real.engelExactGrowthSet α` is contained in the lower
polynomial growth level set $\{x \in (0, 1) : D(x) = \alpha\}$. -/
theorem engelExactGrowthSet_subset_engelLowerGrowth_eq (α : ℝ≥0∞) :
    engelExactGrowthSet α ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x = α} :=
  fun _ hx ↦ ⟨hx.1, engelLowerGrowth_eq_of_mem_engelExactGrowthSet hx⟩

/-! ### 3. General $\phi$-growth level set $\Lambda_\phi$ and exponential base $A$ -/

/-- The general growth level set
$\Lambda_\phi = \{x \in (0, 1) : \liminf_{n \to \infty} \frac{\log d_n(x)}{\phi(n)} = 1\}$
associated with a function $\phi : \mathbb{N} \to \mathbb{R}$. -/
def engelPhiLevelSet (ϕ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 |
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / ϕ n)) Filter.atTop = 1}

/-- Definitional unfolding of `Real.engelPhiLevelSet`. -/
theorem engelPhiLevelSet_def (ϕ : ℕ → ℝ) :
    engelPhiLevelSet ϕ =
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        Filter.liminf
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / ϕ n)) Filter.atTop = 1} :=
  rfl

/-- Membership characterization for `Real.engelPhiLevelSet`. -/
@[simp, grind =]
theorem mem_engelPhiLevelSet_iff {ϕ : ℕ → ℝ} {x : ℝ} :
    x ∈ engelPhiLevelSet ϕ ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        Filter.liminf
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x) / ϕ n)) Filter.atTop = 1 :=
  Iff.rfl

/-- Every point of `Real.engelPhiLevelSet ϕ` lies in $(0, 1)$. -/
theorem engelPhiLevelSet_subset_Ioo (ϕ : ℕ → ℝ) :
    engelPhiLevelSet ϕ ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- The exponential growth base $A \in [0, \infty]$ associated with $\phi : \mathbb{N} \to
\mathbb{R}$, defined via $\log A = \limsup_{n \to \infty} \frac{\log \phi(n)}{n}$ in `EReal`. -/
noncomputable def engelPhiExpBase (ϕ : ℕ → ℝ) : ℝ≥0∞ :=
  EReal.exp (Filter.limsup
    (fun n : ℕ ↦ ((Real.log (ϕ n) / (n : ℝ) : ℝ) : EReal)) Filter.atTop)

/-- Definitional unfolding of `Real.engelPhiExpBase`. -/
theorem engelPhiExpBase_def (ϕ : ℕ → ℝ) :
    engelPhiExpBase ϕ =
      EReal.exp (Filter.limsup
        (fun n : ℕ ↦ ((Real.log (ϕ n) / (n : ℝ) : ℝ) : EReal)) Filter.atTop) :=
  rfl

/-- The extended logarithm of `Real.engelPhiExpBase ϕ` recovers
$\limsup_{n \to \infty} \frac{\log \phi(n)}{n}$ in `EReal`. -/
@[simp, grind =]
theorem log_engelPhiExpBase (ϕ : ℕ → ℝ) :
    ENNReal.log (engelPhiExpBase ϕ) =
      Filter.limsup (fun n : ℕ ↦ ((Real.log (ϕ n) / (n : ℝ) : ℝ) : EReal)) Filter.atTop := by
  rw [engelPhiExpBase_def, EReal.log_exp]

/-- If $\phi(n) \ge 1$ eventually as $n \to \infty$, then $1 \le \mathrm{engelPhiExpBase}(\phi)$. -/
theorem one_le_engelPhiExpBase {ϕ : ℕ → ℝ} (hϕ : ∀ᶠ n in Filter.atTop, 1 ≤ ϕ n) :
    1 ≤ engelPhiExpBase ϕ := by
  rw [engelPhiExpBase_def, EReal.one_le_exp_iff]
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (0 : EReal) ≤ ((Real.log (ϕ n) / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hϕ] with n _ hϕn
    exact_mod_cast div_nonneg (Real.log_nonneg hϕn) (Nat.cast_nonneg n)
  simpa using Filter.limsup_le_limsup hev

/-! ### 4. Euler's number benchmark ($e - 2$) -/

/-- The number $e - 2$ belongs to `Real.engelExactGrowthSet 1`. -/
theorem exp_one_sub_two_mem_engelExactGrowthSet :
    Real.exp 1 - 2 ∈ engelExactGrowthSet 1 := by
  refine ⟨exp_one_sub_two_mem_Ioo, ?_⟩
  have hlog_inv : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ Real.log 2 * (Real.log (n : ℝ))⁻¹ + 1) Filter.atTop (nhds 1) := by
    simpa using (hlog_inv.const_mul (Real.log 2)).add tendsto_const_nhds
  have hreal : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (engelDigit n (Real.exp 1 - 2)) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      rw [engelDigit_exp_one_sub_two (by omega : 1 ≤ n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
      have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
      exact (one_le_div hlog_pos).mpr hle
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      rw [engelDigit_exp_one_sub_two (by omega : 1 ≤ n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn2)
      have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
        calc
          Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
            Real.log_le_log (by positivity) h2n
          _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul two_ne_zero hn_pos.ne'
      calc
        Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)
            ≤ (Real.log 2 + Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ = Real.log 2 * (Real.log (n : ℝ))⁻¹ + 1 := by
          rw [add_div, div_self hlog_pos.ne', div_eq_mul_inv]
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal

/-- The lower polynomial growth rate of the Engel digits of $e - 2$ is $D(e - 2) = 1$. -/
theorem engelLowerGrowth_exp_one_sub_two :
    engelLowerGrowth (Real.exp 1 - 2) = 1 :=
  engelLowerGrowth_eq_of_mem_engelExactGrowthSet exp_one_sub_two_mem_engelExactGrowthSet

/-- The exponent of convergence of the Engel digits of $e - 2$ is $\lambda(e - 2) = 1$. -/
theorem engelConvExp_exp_one_sub_two :
    engelConvExp (Real.exp 1 - 2) = 1 := by
  rw [engelConvExp_eq_inv_engelLowerGrowth_of_irrational exp_one_sub_two_mem_Ioo
      irrational_exp_one_sub_two,
    engelLowerGrowth_exp_one_sub_two, inv_one]

end Papers.arxiv_2104_13006

end
