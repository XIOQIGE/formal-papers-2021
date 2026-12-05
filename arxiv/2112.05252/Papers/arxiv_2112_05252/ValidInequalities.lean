module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengqiao Luo, "Polyhedral Analysis of a
   Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer
   Demand", arXiv:2112.05252, https://arxiv.org/abs/2112.05252. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05252.PolytopeFormulation

/-!
# Mixed-Binary Valid Inequalities on Lifted and Projected Service Center Polytopes

This module formalizes the two families of lifted mixed-binary valid inequalities for the service
center location polytope with decision-dependent maximum-attraction customer demand, establishes
their validity on both the lifted polytope $\mathrm{conv}(\chi^L)$ and the projected polytope
$\mathrm{conv}(\chi)$, and proves tightness characterizations together with concrete non-vacuity and
hypothesis-sharpness witnesses, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.05252».singleOutsideFunctionalXY`,
  `Papers.«arxiv-2112.05252».singleOutsideFunctional`: continuous linear functionals on
  `XYSpace m n` and `XYQSpace m n` for the single-outside-facility inequality associated with
  subsets $I \subseteq [m]$, $J \subseteq [n]$, and an outside facility $j' \in [n] \setminus J$.
- `Papers.«arxiv-2112.05252».multiOutsideFunctionalXY`,
  `Papers.«arxiv-2112.05252».multiOutsideFunctional`: continuous linear functionals on
  `XYSpace m n` and `XYQSpace m n` for the multi-outside-facility inequality summing lifting
  terms across all outside facilities $j' \in [n] \setminus J$, together with singleton-complement
  reduction to `singleOutsideFunctionalXY` and `singleOutsideFunctional`.
- `Papers.«arxiv-2112.05252».isValidInequality_singleOutside_chiL`,
  `Papers.«arxiv-2112.05252».singleOutside_le_of_mem_convexHull_chiL`: validity of the
  single-outside-facility inequality on $\mathrm{conv}(\chi^L)$ and its explicit `Finset.sup'`
  coordinate inequality.
- `Papers.«arxiv-2112.05252».isValidInequality_multiOutside_chiL`,
  `Papers.«arxiv-2112.05252».multiOutside_le_of_mem_convexHull_chiL`: validity of the
  multi-outside-facility inequality on $\mathrm{conv}(\chi^L)$ under the demand-dominance condition
  $\sum_{j \in J} c_j \le \sum_{i \in I} \max_{j \in J} d_{ij}$ via the argmax-fiber partition of
  $I$, together with its explicit `Finset.sup'` coordinate inequality for nonempty $J$.
- `Papers.«arxiv-2112.05252».isValidInequality_singleOutside_chi`,
  `Papers.«arxiv-2112.05252».singleOutside_le_of_mem_convexHull_chi`,
  `Papers.«arxiv-2112.05252».isValidInequality_multiOutside_chi`,
  `Papers.«arxiv-2112.05252».multiOutside_le_of_mem_convexHull_chi`: projected validity of both
  inequality families on $\mathrm{conv}(\chi) = \mathrm{proj}_{[x, y]}\,\mathrm{conv}(\chi^L)$.
- `Papers.«arxiv-2112.05252».exists_multiOutside_tight_benchmark`,
  `Papers.«arxiv-2112.05252».not_isValidInequality_multiOutside_chiL_of_cap_gt_demand`:
  non-degenerate benchmark instance ($m = 2, n = 3$, $|[n] \setminus J| = 2$) with active-hyperplane
  points and strict inactivity, and concrete counterexample showing sharpness of
  $\sum_{j \in J} c_j \le \sum_{i \in I} \max_{j \in J} d_{ij}$.

## Source correspondence

Source file: `article.tex` (`arXiv:2112.05252v1`).

- Section 2.2, Theorem 2 (`\label{thm:valid-ineq-Z}`, lines 776–919):
  - Part (a), Eq. `\label{eqn:Z-valid-ineq-1}`: `singleOutsideFunctionalXY`,
    `singleOutsideFunctional`, `isValidInequality_singleOutside_chiL`,
    `singleOutside_le_of_mem_convexHull_chiL`.
  - Part (b), Eq. `\label{eqn:Z-valid-ineq-2}` and Eqs. `\label{eqn:valid-ineq-LHS}`–
    `\label{eqn:valid-ineq-R1-final}`: `multiOutsideFunctionalXY`, `multiOutsideFunctional`,
    `isValidInequality_multiOutside_chiL`, `multiOutside_le_of_mem_convexHull_chiL`.
- Section 2.2, Corollary 1 (lines 1123–1126, valid-inequality claims for $\mathrm{conv}(\chi)$):
  `isValidInequality_singleOutside_chi`, `singleOutside_le_of_mem_convexHull_chi`,
  `isValidInequality_multiOutside_chi`, `multiOutside_le_of_mem_convexHull_chi`.
-/

public section

open Set Finset

namespace Papers.arxiv_2112_05252

/-! ### Finite-sum indicator helpers -/

private lemma sum_ite_mem {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) :
    (∑ a : α, if a ∈ S then f a else 0) = ∑ a ∈ S, f a := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by simp [ha]]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]

private lemma sum_indicator_prod {m n : ℕ} (I : Finset (Fin m)) (S : Finset (Fin n))
    (x : Fin m → Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (if i ∈ I ∧ j ∈ S then (1 : ℝ) else 0) * x i j) =
      ∑ i ∈ I, ∑ j ∈ S, x i j := by
  have hterm : ∀ i j, (if i ∈ I ∧ j ∈ S then (1 : ℝ) else 0) * x i j =
      if i ∈ I then (if j ∈ S then x i j else 0) else 0 := fun i j ↦ by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  simp_rw [hterm]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin n, if i ∈ I then (if j ∈ S then x i j else 0) else 0) =
        if i ∈ I then ∑ j ∈ S, x i j else 0 := fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, sum_ite_mem]
    · simp [hi]
  simp_rw [hinner, sum_ite_mem]

private lemma sum_indicator_fst {m n : ℕ} (I : Finset (Fin m)) (x : Fin m → Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (if i ∈ I then (1 : ℝ) else 0) * x i j) =
      ∑ i ∈ I, ∑ j : Fin n, x i j := by
  have hinner : ∀ i : Fin m,
      (∑ j : Fin n, (if i ∈ I then (1 : ℝ) else 0) * x i j) =
        if i ∈ I then ∑ j : Fin n, x i j else 0 := fun i ↦ by
    by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [hinner, sum_ite_mem]

/-! ### Single-outside-facility linear functionals -/

/-- Continuous linear functional on `XYSpace m n` representing the left-hand side
$$\sum_{i \in I} \sum_{j \in J \cup \{j'\}} x_{ij}
  - \left(\sum_{i \in I} \max_{j \in [n]} d_{ij} - \sum_{j \in J} c_j\right) y_{j'}$$
of the single-outside-facility mixed-binary valid inequality. When $j' \notin J$, the $y$-weight is
$0$ away from $j'$ and $-\left(\sum_{i \in I} \max_{j \in [n]} d_{ij} - \sum_{j \in J} c_j\right)$
at $j'$. -/
noncomputable def singleOutsideFunctionalXY {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) : StrongDual ℝ (XYSpace m n) :=
  xyLinearFunctional
    (fun i j ↦ if i ∈ I ∧ j ∈ insert j' J then 1 else 0)
    (fun j ↦ if j = j' then -((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ k ∈ J, c k) else 0)

/-- Definitional unfolding of `singleOutsideFunctionalXY` in terms of `xyLinearFunctional`. -/
lemma singleOutsideFunctionalXY_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) :
    singleOutsideFunctionalXY c d I J j' =
      xyLinearFunctional
        (fun i j ↦ if i ∈ I ∧ j ∈ insert j' J then 1 else 0)
        (fun j ↦ if j = j' then
          -((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ k ∈ J, c k) else 0) := by
  rfl

/-- Coordinate evaluation of `singleOutsideFunctionalXY` on $p = (x, y) \in \mathrm{XYSpace}(m, n)$.
-/
@[simp, grind =]
theorem singleOutsideFunctionalXY_apply {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) (p : XYSpace m n) :
    singleOutsideFunctionalXY c d I J j' p =
      (∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j) -
        ((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ j ∈ J, c j) * p.2 j' := by
  rw [singleOutsideFunctionalXY_def, xyLinearFunctional_apply, sum_indicator_prod]
  have hy :
      (∑ j : Fin n,
        (if j = j' then -((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ k ∈ J, c k) else 0) *
          p.2 j) =
        -((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ j ∈ J, c j) * p.2 j' := by
    rw [Finset.sum_eq_single j' (fun j _ hne ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ j')))]
    simp
  rw [hy]
  ring

/-- Lifted continuous linear functional on `XYQSpace m n` obtained by composing
`singleOutsideFunctionalXY c d I J j'` with the coordinate projection `projXY m n`. -/
noncomputable def singleOutsideFunctional {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) : StrongDual ℝ (XYQSpace m n) :=
  (singleOutsideFunctionalXY c d I J j').comp (projXY m n)

/-- Definitional unfolding of `singleOutsideFunctional`. -/
lemma singleOutsideFunctional_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) :
    singleOutsideFunctional c d I J j' =
      (singleOutsideFunctionalXY c d I J j').comp (projXY m n) := by
  rfl

/-- Coordinate evaluation of `singleOutsideFunctional` on $p = (x, y, q) \in
\mathrm{XYQSpace}(m, n)$. -/
@[simp, grind =]
theorem singleOutsideFunctional_apply {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) (p : XYQSpace m n) :
    singleOutsideFunctional c d I J j' p =
      (∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j) -
        ((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ j ∈ J, c j) * p.2.1 j' := by
  rw [singleOutsideFunctional_def, ContinuousLinearMap.comp_apply, projXY_apply,
    singleOutsideFunctionalXY_apply]

/-- Representation of `singleOutsideFunctional` as a lifted `xyqLinearFunctional` with zero
$q$-weights. -/
theorem singleOutsideFunctional_eq_xyqLinearFunctional {m n : ℕ} (c : Fin n → ℝ)
    (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n) :
    singleOutsideFunctional c d I J j' =
      xyqLinearFunctional
        (fun i j ↦ if i ∈ I ∧ j ∈ insert j' J then 1 else 0)
        (fun j ↦ if j = j' then
          -((∑ i ∈ I, maxDemandOn d Finset.univ i) - ∑ k ∈ J, c k) else 0)
        0 := by
  rw [singleOutsideFunctional_def, singleOutsideFunctionalXY_def,
    xyqLinearFunctional_zero_eq_comp_projXY]

/-! ### Multi-outside-facility linear functionals -/

/-- Continuous linear functional on `XYSpace m n` representing the left-hand side
$$\sum_{i \in I} \sum_{j \in [n]} x_{ij}
  - \sum_{j' \in [n] \setminus J}
      \left(\sum_{i \in I} \max_{j \in J \cup \{j'\}} d_{ij} - \sum_{j \in J} c_j\right) y_{j'}$$
of the multi-outside-facility mixed-binary valid inequality. -/
noncomputable def multiOutsideFunctionalXY {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : StrongDual ℝ (XYSpace m n) :=
  xyLinearFunctional
    (fun i _ ↦ if i ∈ I then 1 else 0)
    (fun j' ↦ if j' ∈ Finset.univ \ J then
      -((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) else 0)

/-- Definitional unfolding of `multiOutsideFunctionalXY` in terms of `xyLinearFunctional`. -/
lemma multiOutsideFunctionalXY_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    multiOutsideFunctionalXY c d I J =
      xyLinearFunctional
        (fun i _ ↦ if i ∈ I then 1 else 0)
        (fun j' ↦ if j' ∈ Finset.univ \ J then
          -((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) else 0) := by
  rfl

/-- Coordinate evaluation of `multiOutsideFunctionalXY` on $p = (x, y) \in \mathrm{XYSpace}(m, n)$.
-/
@[simp, grind =]
theorem multiOutsideFunctionalXY_apply {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (p : XYSpace m n) :
    multiOutsideFunctionalXY c d I J p =
      (∑ i ∈ I, ∑ j : Fin n, p.1 i j) -
        ∑ j' ∈ Finset.univ \ J,
          ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2 j' := by
  rw [multiOutsideFunctionalXY_def, xyLinearFunctional_apply, sum_indicator_fst]
  have hy :
      (∑ j' : Fin n,
        (if j' ∈ Finset.univ \ J then
          -((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) else 0) * p.2 j') =
        -∑ j' ∈ Finset.univ \ J,
          ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2 j' := by
    have hmul : ∀ j' : Fin n,
        (if j' ∈ Finset.univ \ J then
          -((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) else 0) * p.2 j' =
        if j' ∈ Finset.univ \ J then
          -(((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2 j') else 0 :=
      fun j' ↦ by split_ifs <;> ring
    simp_rw [hmul, sum_ite_mem, Finset.sum_neg_distrib]
  rw [hy, sub_eq_add_neg]

/-- Lifted continuous linear functional on `XYQSpace m n` obtained by composing
`multiOutsideFunctionalXY c d I J` with the coordinate projection `projXY m n`. -/
noncomputable def multiOutsideFunctional {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : StrongDual ℝ (XYQSpace m n) :=
  (multiOutsideFunctionalXY c d I J).comp (projXY m n)

/-- Definitional unfolding of `multiOutsideFunctional`. -/
lemma multiOutsideFunctional_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    multiOutsideFunctional c d I J =
      (multiOutsideFunctionalXY c d I J).comp (projXY m n) := by
  rfl

/-- Coordinate evaluation of `multiOutsideFunctional` on $p = (x, y, q) \in
\mathrm{XYQSpace}(m, n)$. -/
@[simp, grind =]
theorem multiOutsideFunctional_apply {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (p : XYQSpace m n) :
    multiOutsideFunctional c d I J p =
      (∑ i ∈ I, ∑ j : Fin n, p.1 i j) -
        ∑ j' ∈ Finset.univ \ J,
          ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2.1 j' := by
  rw [multiOutsideFunctional_def, ContinuousLinearMap.comp_apply, projXY_apply,
    multiOutsideFunctionalXY_apply]

/-- Representation of `multiOutsideFunctional` as a lifted `xyqLinearFunctional` with zero
$q$-weights. -/
theorem multiOutsideFunctional_eq_xyqLinearFunctional {m n : ℕ} (c : Fin n → ℝ)
    (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    multiOutsideFunctional c d I J =
      xyqLinearFunctional
        (fun i _ ↦ if i ∈ I then 1 else 0)
        (fun j' ↦ if j' ∈ Finset.univ \ J then
          -((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) else 0)
        0 := by
  rw [multiOutsideFunctional_def, multiOutsideFunctionalXY_def,
    xyqLinearFunctional_zero_eq_comp_projXY]

/-- When the complement $[n] \setminus J$ consists of a single facility $\{j'\}$,
`multiOutsideFunctionalXY` coincides with `singleOutsideFunctionalXY`. -/
theorem multiOutsideFunctionalXY_eq_singleOutsideFunctionalXY_of_sdiff_eq_singleton
    {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (I : Finset (Fin m))
    {J : Finset (Fin n)} {j' : Fin n} (hsdiff : Finset.univ \ J = {j'}) :
    multiOutsideFunctionalXY c d I J = singleOutsideFunctionalXY c d I J j' := by
  have hins : insert j' J = Finset.univ := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hk : k ∈ J
    · exact Or.inr hk
    · have hk' : k ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hsdiff, Finset.mem_singleton] at hk'
      exact Or.inl hk'
  apply ContinuousLinearMap.ext
  intro p
  rw [multiOutsideFunctionalXY_apply, singleOutsideFunctionalXY_apply, hsdiff,
    Finset.sum_singleton, hins]

/-- When the complement $[n] \setminus J$ consists of a single facility $\{j'\}$,
`multiOutsideFunctional` coincides with `singleOutsideFunctional`. -/
theorem multiOutsideFunctional_eq_singleOutsideFunctional_of_sdiff_eq_singleton
    {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (I : Finset (Fin m))
    {J : Finset (Fin n)} {j' : Fin n} (hsdiff : Finset.univ \ J = {j'}) :
    multiOutsideFunctional c d I J = singleOutsideFunctional c d I J j' := by
  rw [multiOutsideFunctional_def, singleOutsideFunctional_def,
    multiOutsideFunctionalXY_eq_singleOutsideFunctionalXY_of_sdiff_eq_singleton c d I hsdiff]

/-! ### Auxiliary bounds on lifted feasible points -/

private lemma x_eq_zero_of_mem_chiL_of_y_eq_zero {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} {p : XYQSpace m n} (hp : p ∈ chiL c d) {j : Fin n}
    (hy0 : p.2.1 j = 0) (i : Fin m) : p.1 i j = 0 := by
  obtain ⟨hcap, _, _, _, hxnn, _, _⟩ := mem_chiL_iff.mp hp
  have hsum : ∑ k : Fin m, p.1 k j ≤ 0 := by simpa [hy0] using hcap j
  have hzero : ∑ k : Fin m, p.1 k j = 0 :=
    le_antisymm hsum (Finset.sum_nonneg fun k _ ↦ hxnn k j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hxnn k j).mp hzero i (Finset.mem_univ i)

private lemma q_eq_zero_of_mem_chiL_of_y_eq_zero {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} {p : XYQSpace m n} (hp : p ∈ chiL c d) {j : Fin n}
    (hy0 : p.2.1 j = 0) (i : Fin m) : p.2.2 i j = 0 := by
  obtain ⟨_, _, _, hqy, _, hqnn, _⟩ := mem_chiL_iff.mp hp
  exact le_antisymm ((hqy i j).trans hy0.le) (hqnn i j)

private lemma sum_I_x_le_cap_of_mem_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ chiL c d) (I : Finset (Fin m)) {j : Fin n} (hcj : 0 ≤ c j) :
    ∑ i ∈ I, p.1 i j ≤ c j := by
  obtain ⟨hcap, _, _, _, hxnn, _, hy⟩ := mem_chiL_iff.mp hp
  calc ∑ i ∈ I, p.1 i j
      ≤ ∑ i : Fin m, p.1 i j :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ hxnn i j
    _ ≤ c j * p.2.1 j := hcap j
    _ ≤ c j * 1 := mul_le_mul_of_nonneg_left (hy.le_one j) hcj
    _ = c j := mul_one (c j)

private lemma sum_x_le_sum_dq_subset_of_mem_chiL {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} {p : XYQSpace m n} (hp : p ∈ chiL c d) {S : Finset (Fin n)}
    (hS : ∀ j, j ∉ S → p.2.1 j = 0) (i : Fin m) :
    ∑ j : Fin n, p.1 i j ≤ ∑ j ∈ S, d i j * p.2.2 i j := by
  obtain ⟨_, hdmd, _, _, _, _, _⟩ := mem_chiL_iff.mp hp
  calc ∑ j : Fin n, p.1 i j
      ≤ ∑ j : Fin n, d i j * p.2.2 i j := hdmd i
    _ = ∑ j ∈ S, d i j * p.2.2 i j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        rw [q_eq_zero_of_mem_chiL_of_y_eq_zero hp (hS j hjS) i, mul_zero]

private lemma sum_x_le_maxDemandOn_of_mem_chiL {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hd : ∀ i j, 0 ≤ d i j) {p : XYQSpace m n} (hp : p ∈ chiL c d)
    {S : Finset (Fin n)} (hS : ∀ j, j ∉ S → p.2.1 j = 0) (i : Fin m) :
    ∑ j : Fin n, p.1 i j ≤ maxDemandOn d S i := by
  obtain ⟨_, _, hq1, _, _, hqnn, _⟩ := mem_chiL_iff.mp hp
  have hM_nn : 0 ≤ maxDemandOn d S i := maxDemandOn_nonneg fun j _ ↦ hd i j
  have hqS : ∑ j ∈ S, p.2.2 i j ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hqnn i j).trans (hq1 i)
  calc ∑ j : Fin n, p.1 i j
      ≤ ∑ j ∈ S, d i j * p.2.2 i j := sum_x_le_sum_dq_subset_of_mem_chiL hp hS i
    _ ≤ ∑ j ∈ S, maxDemandOn d S i * p.2.2 i j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (le_maxDemandOn hj) (hqnn i j)
    _ = maxDemandOn d S i * ∑ j ∈ S, p.2.2 i j := (Finset.mul_sum S _ _).symm
    _ ≤ maxDemandOn d S i * 1 := mul_le_mul_of_nonneg_left hqS hM_nn
    _ = maxDemandOn d S i := mul_one _

/-! ### Validity of the single-outside-facility inequality on `convexHull ℝ (chiL c d)` -/

/-- For nonnegative facility capacities $c_j \ge 0$, positive demands $d_{ij} > 0$, any customer
subset $I \subseteq [m]$, facility subset $J \subseteq [n]$, and outside facility
$j' \in [n] \setminus J$, the single-outside-facility inequality is valid for
$\mathrm{conv}(\chi^L)$. -/
theorem isValidInequality_singleOutside_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j) (I : Finset (Fin m))
    {J : Finset (Fin n)} {j' : Fin n} (hj' : j' ∉ J) :
    IsValidInequality (convexHull ℝ (chiL c d)) (singleOutsideFunctional c d I J j')
      (∑ j ∈ J, c j) := by
  rw [isValidInequality_convexHull_iff]
  intro p hp
  rw [singleOutsideFunctional_apply]
  obtain ⟨_, _, _, _, hxnn, _, hy⟩ := mem_chiL_iff.mp hp
  rcases isBinaryVec_iff.mp hy j' with hy0 | hy1
  · rw [hy0, mul_zero, sub_zero]
    have hins_sum : ∀ i ∈ I, ∑ j ∈ insert j' J, p.1 i j = ∑ j ∈ J, p.1 i j := fun i _ ↦ by
      rw [Finset.sum_insert hj', x_eq_zero_of_mem_chiL_of_y_eq_zero hp hy0 i, zero_add]
    calc ∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j
        = ∑ i ∈ I, ∑ j ∈ J, p.1 i j := Finset.sum_congr rfl hins_sum
      _ = ∑ j ∈ J, ∑ i ∈ I, p.1 i j := Finset.sum_comm
      _ ≤ ∑ j ∈ J, c j := Finset.sum_le_sum fun j _ ↦ sum_I_x_le_cap_of_mem_chiL hp I (hc j)
  · rw [hy1, mul_one]
    have hle_univ : ∀ i ∈ I, ∑ j ∈ insert j' J, p.1 i j ≤ maxDemandOn d Finset.univ i :=
      fun i _ ↦ (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hxnn i j).trans
        (sum_x_le_maxDemandOn_of_mem_chiL (fun i' j ↦ (hd i' j).le) hp
          (fun j hj ↦ False.elim (hj (Finset.mem_univ j))) i)
    have hsum_le :
        ∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j ≤ ∑ i ∈ I, maxDemandOn d Finset.univ i :=
      Finset.sum_le_sum hle_univ
    linarith

/-- Pointwise coordinate form of the single-outside-facility inequality on $\mathrm{conv}(\chi^L)$
expressed directly via `Finset.sup'`. -/
theorem singleOutside_le_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j)
    (I : Finset (Fin m)) {J : Finset (Fin n)} {j' : Fin n} (hj' : j' ∉ J)
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) :
    (∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j) -
      ((∑ i ∈ I, Finset.univ.sup' ⟨j', Finset.mem_univ j'⟩ (d i)) - ∑ j ∈ J, c j) *
        p.2.1 j' ≤ ∑ j ∈ J, c j := by
  have hval := isValidInequality_singleOutside_chiL hc hd I hj' p hp
  rw [singleOutsideFunctional_apply] at hval
  simpa [maxDemandOn_of_nonempty d ⟨j', Finset.mem_univ j'⟩] using hval

/-! ### Validity of the multi-outside-facility inequality on `convexHull ℝ (chiL c d)` -/

private lemma sum_outside_openFacilities_eq {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryVec y)
    (J : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ j' ∈ Finset.univ \ J, f j' * y j' = ∑ j' ∈ openFacilities y \ J, f j' := by
  have hsub : openFacilities y \ J ⊆ Finset.univ \ J := fun j' hj' ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j', (Finset.mem_sdiff.mp hj').2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hy1 : y j' = 1 := mem_openFacilities_iff.mp (Finset.mem_sdiff.mp hj').1
    rw [hy1, mul_one]
  · intro j' hj'sdiff hj'not
    have hj'notJ : j' ∉ J := (Finset.mem_sdiff.mp hj'sdiff).2
    have hy_ne1 : y j' ≠ 1 := fun hy1 ↦
      hj'not (Finset.mem_sdiff.mpr ⟨mem_openFacilities_iff.mpr hy1, hj'notJ⟩)
    rw [(isBinaryVec_iff.mp hy j').resolve_right hy_ne1, mul_zero]

private lemma y_eq_zero_of_notMem_union_openFacilities_sdiff {n : ℕ} {y : Fin n → ℝ}
    (hy : IsBinaryVec y) (J : Finset (Fin n)) {j : Fin n}
    (hj : j ∉ J ∪ (openFacilities y \ J)) : y j = 0 := by
  have hjJ : j ∉ J := fun hJ ↦ hj (Finset.mem_union_left _ hJ)
  have hy_ne1 : y j ≠ 1 := fun hy1 ↦
    hj (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨mem_openFacilities_iff.mpr hy1, hjJ⟩))
  exact (isBinaryVec_iff.mp hy j).resolve_right hy_ne1

/-- For nonnegative facility capacities $c_j \ge 0$, positive demands $d_{ij} > 0$, and index
subsets $I \subseteq [m]$ and $J \subseteq [n]$ satisfying the demand-dominance condition
$\sum_{j \in J} c_j \le \sum_{i \in I} \max_{j \in J} d_{ij}$, the multi-outside-facility
inequality is valid for $\mathrm{conv}(\chi^L)$. -/
theorem isValidInequality_multiOutside_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hcd : ∑ j ∈ J, c j ≤ ∑ i ∈ I, maxDemandOn d J i) :
    IsValidInequality (convexHull ℝ (chiL c d)) (multiOutsideFunctional c d I J)
      (∑ j ∈ J, c j) := by
  rw [isValidInequality_convexHull_iff]
  intro p hp
  rw [multiOutsideFunctional_apply]
  obtain ⟨_, _, _, _, _, _, hy⟩ := mem_chiL_iff.mp hp
  have hd_nn : ∀ i j, 0 ≤ d i j := fun i j ↦ (hd i j).le
  let J' : Finset (Fin n) := openFacilities p.2.1 \ J
  have hdisj : Disjoint J J' :=
    Finset.disjoint_left.mpr fun _ hjJ hjJ' ↦ (Finset.mem_sdiff.mp hjJ').2 hjJ
  have hsecond :
      ∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2.1 j' =
      ∑ j' ∈ J', ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) :=
    sum_outside_openFacilities_eq hy J _
  rw [hsecond]
  have hy_out : ∀ j, j ∉ J ∪ J' → p.2.1 j = 0 := fun j hj ↦
    y_eq_zero_of_notMem_union_openFacilities_sdiff hy J hj
  rcases J'.eq_empty_or_nonempty with hJ'0 | hJ'_ne
  · -- Case `J' = ∅`: no facility outside `J` is opened.
    rw [hJ'0, Finset.sum_empty, sub_zero]
    have hx_out : ∀ i ∈ I, ∑ j : Fin n, p.1 i j = ∑ j ∈ J, p.1 i j := fun i _ ↦ by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hjJ ↦ ?_
      have hj_not : j ∉ J ∪ J' := by simp [hJ'0, hjJ]
      exact x_eq_zero_of_mem_chiL_of_y_eq_zero hp (hy_out j hj_not) i
    calc ∑ i ∈ I, ∑ j : Fin n, p.1 i j
        = ∑ i ∈ I, ∑ j ∈ J, p.1 i j := Finset.sum_congr rfl hx_out
      _ = ∑ j ∈ J, ∑ i ∈ I, p.1 i j := Finset.sum_comm
      _ ≤ ∑ j ∈ J, c j := Finset.sum_le_sum fun j _ ↦ sum_I_x_le_cap_of_mem_chiL hp I (hc j)
  · -- Case `J'.Nonempty`: split into `J = ∅` and `J.Nonempty`.
    rcases J.eq_empty_or_nonempty with rfl | hJ_ne
    · -- Subcase `J = ∅`: right-hand side is `0` and each opened `j' ∈ J'` contributes `d i j'`.
      simp only [Finset.sum_empty, sub_zero, Finset.empty_union] at *
      have hrow : ∀ i ∈ I, ∑ j : Fin n, p.1 i j ≤
          ∑ j' ∈ J', maxDemandOn d (insert j' ∅) i := fun i _ ↦ by
        calc ∑ j : Fin n, p.1 i j
            ≤ ∑ j' ∈ J', d i j' * p.2.2 i j' :=
              sum_x_le_sum_dq_subset_of_mem_chiL hp (by simpa using hy_out) i
          _ ≤ ∑ j' ∈ J', maxDemandOn d (insert j' ∅) i := by
              refine Finset.sum_le_sum fun j' hj' ↦ ?_
              have hq_le1 : p.2.2 i j' ≤ 1 :=
                (q_le_y_of_mem_convexHull_chiL (subset_convexHull ℝ _ hp) i j').trans
                  (hy.le_one j')
              calc d i j' * p.2.2 i j'
                  ≤ d i j' * 1 := mul_le_mul_of_nonneg_left hq_le1 (hd_nn i j')
                _ = d i j' := mul_one _
                _ ≤ maxDemandOn d (insert j' ∅) i :=
                    le_maxDemandOn (Finset.mem_insert_self j' ∅)
      have htot : ∑ i ∈ I, ∑ j : Fin n, p.1 i j ≤
          ∑ j' ∈ J', ∑ i ∈ I, maxDemandOn d (insert j' ∅) i :=
        (Finset.sum_le_sum hrow).trans (by rw [Finset.sum_comm])
      linarith
    · -- Subcase `J.Nonempty` and `J'.Nonempty`: argmax-fiber partition of `I` over `J ∪ J'`.
      have hJJ'_ne : (J ∪ J').Nonempty := hJ_ne.mono Finset.subset_union_left
      let π : Fin m → Fin n := fun i ↦ (Finset.exists_max_image (J ∪ J') (d i) hJJ'_ne).choose
      have hπ_mem : ∀ i, π i ∈ J ∪ J' :=
        fun i ↦ (Finset.exists_max_image (J ∪ J') (d i) hJJ'_ne).choose_spec.1
      have hπ_max : ∀ i, ∀ j ∈ J ∪ J', d i j ≤ d i (π i) :=
        fun i ↦ (Finset.exists_max_image (J ∪ J') (d i) hJJ'_ne).choose_spec.2
      have hπ_eq : ∀ i, maxDemandOn d (J ∪ J') i = d i (π i) := fun i ↦
        le_antisymm ((maxDemandOn_le_iff (hd_nn i (π i))).mpr (hπ_max i))
          (le_maxDemandOn (hπ_mem i))
      let Ifiber : Fin n → Finset (Fin m) := fun k ↦ I.filter (fun i ↦ π i = k)
      have hpart : ∀ g : Fin m → ℝ,
          ∑ k ∈ J ∪ J', ∑ i ∈ Ifiber k, g i = ∑ i ∈ I, g i := fun g ↦
        Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hπ_mem i) g
      let A : ℝ := ∑ k ∈ J, ∑ i ∈ Ifiber k, maxDemandOn d J i
      let B : ℝ := ∑ k ∈ J', ∑ i ∈ Ifiber k, d i k
      let B' : ℝ := ∑ k ∈ J', ∑ i ∈ Ifiber k, maxDemandOn d J i
      -- Step 1: bound `∑ i ∈ I, ∑ j, x i j` by `A + B`.
      have hx_le_AB : ∑ i ∈ I, ∑ j : Fin n, p.1 i j ≤ A + B := by
        have hstep1 : ∑ i ∈ I, ∑ j : Fin n, p.1 i j ≤ ∑ i ∈ I, d i (π i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← hπ_eq i]
          exact sum_x_le_maxDemandOn_of_mem_chiL hd_nn hp hy_out i
        have hstep2 : ∑ i ∈ I, d i (π i) =
            (∑ k ∈ J, ∑ i ∈ Ifiber k, d i k) + B := by
          rw [← hpart (fun i ↦ d i (π i)), Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [(Finset.mem_filter.mp hi).2]
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [(Finset.mem_filter.mp hi).2]
        have hstep3 : ∑ k ∈ J, ∑ i ∈ Ifiber k, d i k ≤ A :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun i _ ↦ le_maxDemandOn hk
        linarith
      -- Step 2: notice `A + B' = ∑ i ∈ I, maxDemandOn d J i`.
      have hAB'_eq : A + B' = ∑ i ∈ I, maxDemandOn d J i := by
        dsimp [A, B']
        rw [← Finset.sum_union hdisj, hpart]
      -- Step 3: decompose the double sum into `T₁ + T₂` and evaluate `T₁`.
      let T₁ : ℝ := ∑ j' ∈ J', ∑ k ∈ J, ∑ i ∈ Ifiber k, maxDemandOn d (insert j' J) i
      let T₂ : ℝ := ∑ j' ∈ J', ∑ k ∈ J', ∑ i ∈ Ifiber k, maxDemandOn d (insert j' J) i
      have hS_decomp :
          (∑ j' ∈ J', ∑ i ∈ I, maxDemandOn d (insert j' J) i) = T₁ + T₂ := by
        have hinner : ∀ j' ∈ J',
            ∑ i ∈ I, maxDemandOn d (insert j' J) i =
              (∑ k ∈ J, ∑ i ∈ Ifiber k, maxDemandOn d (insert j' J) i) +
                ∑ k ∈ J', ∑ i ∈ Ifiber k, maxDemandOn d (insert j' J) i := fun j' _ ↦ by
          rw [← hpart (fun i ↦ maxDemandOn d (insert j' J) i), Finset.sum_union hdisj]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hT₁_eq : T₁ = (J'.card : ℝ) * A := by
        have hterm : ∀ j' ∈ J',
            (∑ k ∈ J, ∑ i ∈ Ifiber k, maxDemandOn d (insert j' J) i) = A := fun j' hj' ↦ by
          refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          have hπik : π i = k := (Finset.mem_filter.mp hi).2
          have hins_sub : insert j' J ⊆ J ∪ J' :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right J hj', Finset.subset_union_left⟩
          have hle1 : maxDemandOn d J i ≤ maxDemandOn d (insert j' J) i :=
            maxDemandOn_mono (Finset.subset_insert j' J) fun j _ ↦ hd_nn i j
          have hle2 : maxDemandOn d (insert j' J) i ≤ maxDemandOn d J i := by
            calc maxDemandOn d (insert j' J) i
                ≤ maxDemandOn d (J ∪ J') i :=
                  maxDemandOn_mono hins_sub fun j _ ↦ hd_nn i j
              _ = d i k := by rw [hπ_eq i, hπik]
              _ ≤ maxDemandOn d J i := le_maxDemandOn hk
          exact le_antisymm hle2 hle1
        dsimp [T₁]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      -- Step 4: lower-bound `T₂` by splitting `j' = k` and `j' ∈ J'.erase k`.
      have hT₂_ge : B + ((J'.card : ℝ) - 1) * B' ≤ T₂ := by
        have hswap : T₂ =
            ∑ k ∈ J', ∑ i ∈ Ifiber k, ∑ j' ∈ J', maxDemandOn d (insert j' J) i := by
          dsimp [T₂]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        rw [hswap]
        have hterm : ∀ k ∈ J', ∀ i ∈ Ifiber k,
            d i k + ((J'.card : ℝ) - 1) * maxDemandOn d J i ≤
              ∑ j' ∈ J', maxDemandOn d (insert j' J) i := fun k hk i _ ↦ by
          rw [← Finset.add_sum_erase J' _ hk]
          have hhead : d i k ≤ maxDemandOn d (insert k J) i :=
            le_maxDemandOn (Finset.mem_insert_self k J)
          have htail : ((J'.card : ℝ) - 1) * maxDemandOn d J i ≤
              ∑ j' ∈ J'.erase k, maxDemandOn d (insert j' J) i := by
            have hle_each : ∀ j' ∈ J'.erase k,
                maxDemandOn d J i ≤ maxDemandOn d (insert j' J) i := fun j' _ ↦
              maxDemandOn_mono (Finset.subset_insert j' J) fun j _ ↦ hd_nn i j
            have hcard_erase : ((J'.erase k).card : ℝ) = (J'.card : ℝ) - 1 := by
              have hnat : (J'.erase k).card + 1 = J'.card := Finset.card_erase_add_one hk
              have hcast : ((J'.erase k).card : ℝ) + 1 = (J'.card : ℝ) := by exact_mod_cast hnat
              linarith
            calc ((J'.card : ℝ) - 1) * maxDemandOn d J i
                = ((J'.erase k).card : ℝ) * maxDemandOn d J i := by rw [hcard_erase]
              _ = ∑ _ ∈ J'.erase k, maxDemandOn d J i := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ j' ∈ J'.erase k, maxDemandOn d (insert j' J) i :=
                  Finset.sum_le_sum hle_each
          linarith
        have hsum_k :
            (∑ k ∈ J', ∑ i ∈ Ifiber k,
              (d i k + ((J'.card : ℝ) - 1) * maxDemandOn d J i)) ≤
              ∑ k ∈ J', ∑ i ∈ Ifiber k, ∑ j' ∈ J', maxDemandOn d (insert j' J) i :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun i hi ↦ hterm k hk i hi
        have hlhs_eq :
            (∑ k ∈ J', ∑ i ∈ Ifiber k,
              (d i k + ((J'.card : ℝ) - 1) * maxDemandOn d J i)) =
              B + ((J'.card : ℝ) - 1) * B' := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        linarith
      -- Step 5: combine `T₁ + T₂`, `(J'.card : ℝ) - 1 ≥ 0`, and `hcd`.
      have hcard_pos : (1 : ℝ) ≤ (J'.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hJ'_ne
      have hmul_cd :
          ((J'.card : ℝ) - 1) * (∑ j ∈ J, c j) ≤
            ((J'.card : ℝ) - 1) * (∑ i ∈ I, maxDemandOn d J i) :=
        mul_le_mul_of_nonneg_left hcd (by linarith)
      have hsecond_eval :
          (∑ j' ∈ J', ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j)) =
            (T₁ + T₂) - (J'.card : ℝ) * ∑ j ∈ J, c j := by
        rw [Finset.sum_sub_distrib, hS_decomp, Finset.sum_const, nsmul_eq_mul]
      rw [hsecond_eval]
      nlinarith [hx_le_AB, hT₁_eq, hT₂_ge, hAB'_eq, hmul_cd]

/-- Pointwise coordinate form of the multi-outside-facility inequality on $\mathrm{conv}(\chi^L)$
for a nonempty facility subset $J$, expressed directly via `Finset.sup'`. -/
theorem multiOutside_le_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j)
    (I : Finset (Fin m)) {J : Finset (Fin n)} (hJ : J.Nonempty)
    (hcd : ∑ j ∈ J, c j ≤ ∑ i ∈ I, J.sup' hJ (d i))
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) :
    (∑ i ∈ I, ∑ j : Fin n, p.1 i j) -
      ∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, (insert j' J).sup' (Finset.insert_nonempty j' J) (d i)) - ∑ j ∈ J, c j) *
          p.2.1 j' ≤ ∑ j ∈ J, c j := by
  have hcd' : ∑ j ∈ J, c j ≤ ∑ i ∈ I, maxDemandOn d J i := by
    simpa [maxDemandOn_of_nonempty d hJ] using hcd
  have hval := isValidInequality_multiOutside_chiL hc hd I J hcd' p hp
  rw [multiOutsideFunctional_apply] at hval
  have hterm :
      (∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, (insert j' J).sup' (Finset.insert_nonempty j' J) (d i)) - ∑ j ∈ J, c j) *
          p.2.1 j') =
      ∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2.1 j' :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rwa [hterm]

/-! ### Projected validity on `convexHull ℝ (chi c d)` -/

/-- For nonnegative facility capacities $c_j \ge 0$, positive demands $d_{ij} > 0$, any customer
subset $I \subseteq [m]$, facility subset $J \subseteq [n]$, and outside facility
$j' \in [n] \setminus J$, the single-outside-facility inequality is valid for the projected
polytope $\mathrm{conv}(\chi)$. -/
theorem isValidInequality_singleOutside_chi {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j) (I : Finset (Fin m))
    {J : Finset (Fin n)} {j' : Fin n} (hj' : j' ∉ J) :
    IsValidInequality (convexHull ℝ (chi c d)) (singleOutsideFunctionalXY c d I J j')
      (∑ j ∈ J, c j) := by
  refine isValidInequality_of_projXY
    (convexHull_chi_eq_projXY_convexHull_chiL fun i j ↦ (hd i j).le) ?_
  rw [← singleOutsideFunctional_def]
  exact isValidInequality_singleOutside_chiL hc hd I hj'

/-- Pointwise coordinate form of the single-outside-facility inequality on $\mathrm{conv}(\chi)$
expressed directly via `Finset.sup'`. -/
theorem singleOutside_le_of_mem_convexHull_chi {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j)
    (I : Finset (Fin m)) {J : Finset (Fin n)} {j' : Fin n} (hj' : j' ∉ J)
    {p : XYSpace m n} (hp : p ∈ convexHull ℝ (chi c d)) :
    (∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j) -
      ((∑ i ∈ I, Finset.univ.sup' ⟨j', Finset.mem_univ j'⟩ (d i)) - ∑ j ∈ J, c j) *
        p.2 j' ≤ ∑ j ∈ J, c j := by
  have hval := isValidInequality_singleOutside_chi hc hd I hj' p hp
  rw [singleOutsideFunctionalXY_apply] at hval
  simpa [maxDemandOn_of_nonempty d ⟨j', Finset.mem_univ j'⟩] using hval

/-- For nonnegative facility capacities $c_j \ge 0$, positive demands $d_{ij} > 0$, and index
subsets $I \subseteq [m]$ and $J \subseteq [n]$ satisfying
$\sum_{j \in J} c_j \le \sum_{i \in I} \max_{j \in J} d_{ij}$, the multi-outside-facility
inequality is valid for the projected polytope $\mathrm{conv}(\chi)$. -/
theorem isValidInequality_multiOutside_chi {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hcd : ∑ j ∈ J, c j ≤ ∑ i ∈ I, maxDemandOn d J i) :
    IsValidInequality (convexHull ℝ (chi c d)) (multiOutsideFunctionalXY c d I J)
      (∑ j ∈ J, c j) := by
  refine isValidInequality_of_projXY
    (convexHull_chi_eq_projXY_convexHull_chiL fun i j ↦ (hd i j).le) ?_
  rw [← multiOutsideFunctional_def]
  exact isValidInequality_multiOutside_chiL hc hd I J hcd

/-- Pointwise coordinate form of the multi-outside-facility inequality on $\mathrm{conv}(\chi)$
for a nonempty facility subset $J$, expressed directly via `Finset.sup'`. -/
theorem multiOutside_le_of_mem_convexHull_chi {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) (hd : ∀ i j, 0 < d i j)
    (I : Finset (Fin m)) {J : Finset (Fin n)} (hJ : J.Nonempty)
    (hcd : ∑ j ∈ J, c j ≤ ∑ i ∈ I, J.sup' hJ (d i))
    {p : XYSpace m n} (hp : p ∈ convexHull ℝ (chi c d)) :
    (∑ i ∈ I, ∑ j : Fin n, p.1 i j) -
      ∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, (insert j' J).sup' (Finset.insert_nonempty j' J) (d i)) - ∑ j ∈ J, c j) *
          p.2 j' ≤ ∑ j ∈ J, c j := by
  have hcd' : ∑ j ∈ J, c j ≤ ∑ i ∈ I, maxDemandOn d J i := by
    simpa [maxDemandOn_of_nonempty d hJ] using hcd
  have hval := isValidInequality_multiOutside_chi hc hd I J hcd' p hp
  rw [multiOutsideFunctionalXY_apply] at hval
  have hterm :
      (∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, (insert j' J).sup' (Finset.insert_nonempty j' J) (d i)) - ∑ j ∈ J, c j) *
          p.2 j') =
      ∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2 j' :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rwa [hterm]

/-! ### Active-hyperplane tightness and hypothesis-sharpness witnesses -/

/-- When the outside facility $j' \notin J$ is closed ($y_{j'} = 0$) and allocation on
$I \times J$ saturates total capacity $\sum_{j \in J} c_j$ while $x_{ij'} = 0$, the
single-outside-facility inequality holds with equality. -/
theorem singleOutsideFunctional_eq_cap_of_y_zero {m n : ℕ} (c : Fin n → ℝ)
    (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) {J : Finset (Fin n)} {j' : Fin n}
    (hj' : j' ∉ J) {p : XYQSpace m n} (hy0 : p.2.1 j' = 0)
    (hxj' : ∀ i ∈ I, p.1 i j' = 0) (hsat : ∑ i ∈ I, ∑ j ∈ J, p.1 i j = ∑ j ∈ J, c j) :
    singleOutsideFunctional c d I J j' p = ∑ j ∈ J, c j := by
  rw [singleOutsideFunctional_apply, hy0, mul_zero, sub_zero, ← hsat]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.sum_insert hj', hxj' i hi, zero_add]

/-- When the outside facility $j'$ is opened ($y_{j'} = 1$) and allocation on
$I \times (J \cup \{j'\})$ saturates total maximum demand $\sum_{i \in I} \max_{j \in [n]} d_{ij}$,
the single-outside-facility inequality holds with equality. -/
theorem singleOutsideFunctional_eq_cap_of_y_one {m n : ℕ} (c : Fin n → ℝ)
    (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) (j' : Fin n)
    {p : XYQSpace m n} (hy1 : p.2.1 j' = 1)
    (hsat : ∑ i ∈ I, ∑ j ∈ insert j' J, p.1 i j = ∑ i ∈ I, maxDemandOn d Finset.univ i) :
    singleOutsideFunctional c d I J j' p = ∑ j ∈ J, c j := by
  rw [singleOutsideFunctional_apply, hy1, mul_one, hsat]
  ring

/-- When all facilities outside $J$ are closed and total allocation on $I$ saturates
$\sum_{j \in J} c_j$, the multi-outside-facility inequality holds with equality. -/
theorem multiOutsideFunctional_eq_cap_of_outside_zero {m n : ℕ} (c : Fin n → ℝ)
    (d : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) {p : XYQSpace m n}
    (hy_out : ∀ j' ∈ Finset.univ \ J, p.2.1 j' = 0)
    (hsat : ∑ i ∈ I, ∑ j : Fin n, p.1 i j = ∑ j ∈ J, c j) :
    multiOutsideFunctional c d I J p = ∑ j ∈ J, c j := by
  have hout :
      ∑ j' ∈ Finset.univ \ J,
        ((∑ i ∈ I, maxDemandOn d (insert j' J) i) - ∑ j ∈ J, c j) * p.2.1 j' = 0 :=
    Finset.sum_eq_zero fun j' hj' ↦ by rw [hy_out j' hj', mul_zero]
  rw [multiOutsideFunctional_apply, hsat, hout, sub_zero]

/-- Non-degenerate benchmark instance ($m = 2$, $n = 3$, $|[n] \setminus J| = 2$) jointly
satisfying all hypotheses of `isValidInequality_multiOutside_chiL`, with strict inactivity at the
origin and exact equality on $\chi^L$ both when no outside facility is opened and when an outside
facility is opened. -/
theorem exists_multiOutside_tight_benchmark :
    ∃ (c : Fin 3 → ℝ) (d : Fin 2 → Fin 3 → ℝ) (I : Finset (Fin 2)) (J : Finset (Fin 3))
      (p₀ p₁ p₂ : XYQSpace 2 3),
      (∀ j, 0 < c j) ∧ (∀ i j, 0 < d i j) ∧ J.Nonempty ∧ (Finset.univ \ J).card = 2 ∧
      (∑ j ∈ J, c j ≤ ∑ i ∈ I, maxDemandOn d J i) ∧
      p₀ ∈ chiL c d ∧ multiOutsideFunctional c d I J p₀ < ∑ j ∈ J, c j ∧
      p₁ ∈ chiL c d ∧ (openFacilities p₁.2.1 \ J) = ∅ ∧
        multiOutsideFunctional c d I J p₁ = ∑ j ∈ J, c j ∧
      p₂ ∈ chiL c d ∧ (openFacilities p₂.2.1 \ J).Nonempty ∧
        multiOutsideFunctional c d I J p₂ = ∑ j ∈ J, c j := by
  let c : Fin 3 → ℝ := fun j ↦ if j = 0 then 3 else 10
  let d : Fin 2 → Fin 3 → ℝ := fun _ j ↦ if j = 0 then 2 else 5
  let I : Finset (Fin 2) := Finset.univ
  let J : Finset (Fin 3) := {0}
  let p₀ : XYQSpace 2 3 := 0
  let p₁ : XYQSpace 2 3 :=
    (fun i j ↦ if j = 0 then (if i = 0 then 2 else 1) else 0,
     fun j ↦ if j = 0 then 1 else 0,
     fun _ j ↦ if j = 0 then 1 else 0)
  let p₂ : XYQSpace 2 3 :=
    (fun _ j ↦ if j = 1 then 5 else 0,
     fun j ↦ if j = 1 then 1 else 0,
     fun _ j ↦ if j = 1 then 1 else 0)
  have hmaxJ : ∀ i : Fin 2, maxDemandOn d J i = 2 := fun i ↦ by
    rw [maxDemandOn_of_nonempty d ⟨0, Finset.mem_singleton_self 0⟩]
    simp [d]
  have hsdiff : (Finset.univ \ J : Finset (Fin 3)) = {1, 2} := by decide
  have hmax1 : ∀ i : Fin 2, maxDemandOn d (insert (1 : Fin 3) J) i = 5 := fun i ↦ by
    rw [maxDemandOn_of_nonempty d (Finset.insert_nonempty 1 J)]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> norm_num [d]
    · simp [d]
  refine ⟨c, d, I, J, p₀, p₁, p₂,
    fun j ↦ by fin_cases j <;> norm_num [c],
    fun _ j ↦ by fin_cases j <;> norm_num [d],
    ⟨0, Finset.mem_singleton_self 0⟩,
    by rw [hsdiff]; decide, ?_, zero_mem_chiL c d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [I, J, Finset.sum_singleton, Fin.sum_univ_two, hmaxJ, c, ↓reduceIte]
    norm_num
  · rw [multiOutsideFunctional_apply]
    simp [p₀, J, c]
  · rw [mem_chiL_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
      fun i j ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> norm_num [p₁, c, Fin.sum_univ_two, Fin.isValue]
    · fin_cases i <;> norm_num [p₁, d, Fin.sum_univ_three, Fin.isValue]
    · fin_cases i <;> norm_num [p₁, Fin.sum_univ_three, Fin.isValue]
    · fin_cases i <;> fin_cases j <;> simp [p₁]
    · fin_cases i <;> fin_cases j <;> norm_num [p₁]
    · fin_cases i <;> fin_cases j <;> simp [p₁]
    · fin_cases j <;> simp [p₁]
  · ext j
    simp only [Finset.mem_sdiff, mem_openFacilities_iff, Finset.notMem_empty, iff_false, not_and]
    intro hj1
    fin_cases j <;> simp [p₁, J] at hj1 ⊢
  · refine multiOutsideFunctional_eq_cap_of_outside_zero c d I J (fun j' hj' ↦ ?_) ?_
    · rw [hsdiff] at hj'
      fin_cases j' <;> simp [p₁] at hj' ⊢
    · norm_num [p₁, I, J, c, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
  · rw [mem_chiL_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
      fun i j ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> norm_num [p₂, c, Fin.sum_univ_two, Fin.isValue]
    · fin_cases i <;> norm_num [p₂, d, Fin.sum_univ_three, Fin.isValue]
    · fin_cases i <;> norm_num [p₂, Fin.sum_univ_three, Fin.isValue]
    · fin_cases i <;> fin_cases j <;> simp [p₂]
    · fin_cases i <;> fin_cases j <;> norm_num [p₂]
    · fin_cases i <;> fin_cases j <;> simp [p₂]
    · fin_cases j <;> simp [p₂]
  · refine ⟨1, Finset.mem_sdiff.mpr ⟨mem_openFacilities_iff.mpr ?_, by simp [J]⟩⟩
    simp [p₂]
  · rw [multiOutsideFunctional_apply, hsdiff]
    simp only [I, J, Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue,
      p₂, c]
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hmax1 0, hmax1 1]
    norm_num

/-- Sharpness of the demand-dominance hypothesis $\sum_{j \in J} c_j \le \sum_{i \in I}
\max_{j \in J} d_{ij}$: for $m = 1$, $n = 3$, $J = \{0\}$, $c = (10, 10, 10)$, and
$d_0 = (4, 5, 5)$, all capacities and demands are strictly positive, yet
$\sum_{j \in J} c_j = 10 > 4 = \max_{j \in J} d_{0j}$ and `multiOutsideFunctional` exceeds
$\sum_{j \in J} c_j$ on $\mathrm{conv}(\chi^L)$. -/
theorem not_isValidInequality_multiOutside_chiL_of_cap_gt_demand :
    ∃ (c : Fin 3 → ℝ) (d : Fin 1 → Fin 3 → ℝ) (I : Finset (Fin 1)) (J : Finset (Fin 3)),
      (∀ j, 0 < c j) ∧ (∀ i j, 0 < d i j) ∧ J.Nonempty ∧
      (∑ i ∈ I, maxDemandOn d J i < ∑ j ∈ J, c j) ∧
      ¬ IsValidInequality (convexHull ℝ (chiL c d)) (multiOutsideFunctional c d I J)
          (∑ j ∈ J, c j) := by
  let c : Fin 3 → ℝ := fun _ ↦ 10
  let d : Fin 1 → Fin 3 → ℝ := fun _ j ↦ if j = 0 then 4 else 5
  let I : Finset (Fin 1) := {0}
  let J : Finset (Fin 3) := {0}
  refine ⟨c, d, I, J, fun _ ↦ by norm_num [c], fun _ j ↦ by by_cases hj : j = 0 <;> simp [d, hj],
    ⟨0, Finset.mem_singleton_self 0⟩, ?_, ?_⟩
  · have hmax0 : maxDemandOn d J 0 = 4 := by
      rw [maxDemandOn_of_nonempty d ⟨0, Finset.mem_singleton_self 0⟩]
      norm_num [J, d]
    simp only [I, J, Finset.sum_singleton, hmax0, c]
    norm_num
  · intro hval
    let x : Fin 1 → Fin 3 → ℝ := fun _ j ↦ if j = 1 then 5 else 0
    let y : Fin 3 → ℝ := fun _ ↦ 1
    let q : Fin 1 → Fin 3 → ℝ := fun _ j ↦ if j = 1 then 1 else 0
    have hp : (x, y, q) ∈ chiL c d := by
      rw [mem_chiL_iff]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
        fun i j ↦ ?_, fun i j ↦ ?_, fun j ↦ Or.inr rfl⟩
      · fin_cases j <;> norm_num [x, y, c, Fin.sum_univ_one]
      · fin_cases i
        norm_num [x, d, q, Fin.sum_univ_three, Fin.isValue]
      · fin_cases i
        norm_num [q, Fin.sum_univ_three, Fin.isValue]
      · fin_cases j <;> simp [q, y]
      · fin_cases j <;> simp [x]
      · fin_cases j <;> simp [q]
    have hle := hval (x, y, q) (subset_convexHull ℝ (chiL c d) hp)
    rw [multiOutsideFunctional_apply] at hle
    have hsdiff : (Finset.univ \ J : Finset (Fin 3)) = {1, 2} := by decide
    have hmax1 : maxDemandOn d (insert (1 : Fin 3) J) 0 = 5 := by
      rw [maxDemandOn_of_nonempty d (Finset.insert_nonempty 1 J)]
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> norm_num [d]
      · exact Finset.le_sup' (d 0) (Finset.mem_insert_self 1 J)
    have hmax2 : maxDemandOn d (insert (2 : Fin 3) J) 0 = 5 := by
      rw [maxDemandOn_of_nonempty d (Finset.insert_nonempty 2 J)]
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> norm_num [d]
      · exact Finset.le_sup' (d 0) (Finset.mem_insert_self 2 J)
    rw [hsdiff] at hle
    simp only [I, J, Finset.sum_singleton, Fin.sum_univ_three, Fin.isValue, x, y, c] at hle
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hmax1, hmax2] at hle
    norm_num at hle

end Papers.arxiv_2112_05252
