module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
public import Papers.arxiv_2103_06822.WeightedApproximation

/-!
# Case Analysis for Wang--Wu Exponents and Boundary Weight Continuity

Formalization under standard Lean axioms of the Case 1 and Case 2 constructions of Dirichlet
exponents `(a, t)` and the Wang--Wu dimension lower bound from Demi Allen and Baowei Wang,
*A note on weighted simultaneous Diophantine approximation on manifolds* (`arXiv:2103.06822v1`,
`main.tex`, Subsection 3.3 `\label{proof completion section}`,
lines 496--625, `\label{K definition}`, `\label{5}`, and `\label{subcase 1}`).

## Main declarations

- Case 1: `caseOneA`, `caseOneT`, `one_lt_caseOneA`, `caseOneT_nonneg`,
  `caseOneA_add_caseOneT`, `sum_caseOneA_sub_one_add_eq_one`,
  `wangWuCandidate_caseOneA_eq_dim`, `wangWuCandidate_caseOne_add_eq_dim`,
  `wangWuCandidate_caseOne_add_eq_candidate`, `manifoldApproxDimBound_le_wangWuDim_caseOne`.
- Case 2: `caseTwoThresholdSet`, `caseTwoThreshold`, `caseTwoA`, `caseTwoT`,
  `caseTwoT_eq_zero_of_gt`, `one_lt_caseTwoA`, `caseTwoT_nonneg`,
  `sum_caseTwoA_sub_one_add_eq_one`, `wangWuCandidate_caseTwo_add_eq_candidate`,
  `wangWuCandidate_caseTwo_of_gt`, `wangWuCandidate_caseTwo_of_le`,
  `manifoldApproxDimBound_le_wangWuDim_caseTwo`.
- Combined & boundary: `exists_dirichlet_exponents_le_wangWuDim`, `perturbFirstWeight`,
  `one_lt_sum_perturbFirstWeight`, `tendsto_manifoldApproxDimBound_add_first`.

## Source correspondence

- `main.tex` (`arXiv:2103.06822v1`), Subsection 3.3
  `\label{proof completion section}` (lines 496--625): Case 1 (lines 498--534), Case 2 and
  `\label{K definition}` (lines 535--565), `\label{5}` (`caseTwoT_eq_zero_of_gt`), and
  Subcases (i)--(iii) (`\label{subcase 1}`, lines 570--624).

## Formalization notes

In Subsection 3.3 (line 561), maximality in `\label{K definition}` gives $a_{K+1} \le a_K$
rather than strict $a_K > a_{K+1}$, since equality can hold at $K + 1$; because $t_k = 0$
for $k > K$ (`\label{5}`), Subcase (iii) holds verbatim in both cases.
-/

public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Set
open scoped Topology

/-! ### Auxiliary Summation Identities and Shared Subcase Calculation -/

private lemma sum_ite_val_lt_const {d r : ℕ} (hr : r ≤ d) (c : ℝ) :
    (∑ k : Fin d, if k.val < r then c else 0) = (r : ℝ) * c := by
  have hmap : Finset.map (Fin.castLEEmb hr) (Finset.univ : Finset (Fin r)) =
      Finset.univ.filter fun k : Fin d ↦ k.val < r := by
    ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply,
      Finset.mem_filter]
    exact ⟨by rintro ⟨j, rfl⟩; exact j.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, by ext; rfl⟩⟩
  rw [← Finset.sum_filter, Finset.sum_const, ← hmap, Finset.card_map, Finset.card_fin,
    nsmul_eq_mul]

private lemma sum_ite_val_ge_const {d r : ℕ} (hr : r ≤ d) (c : ℝ) :
    (∑ k : Fin d, if r ≤ k.val then c else 0) = ((d : ℝ) - (r : ℝ)) * c := by
  have hsum : (∑ k : Fin d, if k.val < r then c else 0) +
      (∑ k : Fin d, if r ≤ k.val then c else 0) = (d : ℝ) * c := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _ : Fin d, c
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val < r <;> [simp [hk, not_le.mpr hk]; simp [hk, not_lt.mp hk]]
    · simp [nsmul_eq_mul]
  rw [sum_ite_val_lt_const hr c] at hsum; linarith

private lemma sum_ite_le_const {d : ℕ} (K : Fin d) (c : ℝ) :
    (∑ i : Fin d, if i ≤ K then c else 0) = ((K.val : ℝ) + 1) * c := by
  have hcongr : (∑ i : Fin d, if i ≤ K then c else 0) =
      ∑ i : Fin d, if i.val < K.val + 1 then c else 0 := Finset.sum_congr rfl fun i _ ↦ by
    rw [if_congr (show i ≤ K ↔ i.val < K.val + 1 from Nat.lt_succ_iff.symm) rfl rfl]
  rw [hcongr, sum_ite_val_lt_const K.isLt]; push_cast; rfl

private lemma sum_ite_gt_succ {d : ℕ} (K : Fin d) (hK : K.val + 1 < d) (f : Fin d → ℝ) :
    (∑ i : Fin d, if K.val < i.val then f i else 0) =
      f ⟨K.val + 1, hK⟩ + ∑ i : Fin d, if K.val + 1 < i.val then f i else 0 := by
  let K' : Fin d := ⟨K.val + 1, hK⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if K.val < i.val then f i else 0)
      (Finset.mem_univ K'),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ if K.val + 1 < i.val then f i else 0)
      (Finset.mem_univ K')]
  simp only [K', Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.val ≠ K.val + 1 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
  have hiff : K.val < i.val ↔ K.val + 1 < i.val := by omega
  simp [hiff]

private lemma sum_castAdd_ite_le {d m : ℕ} (i : Fin d) (τ : Fin (d + m) → ℝ) :
    (∑ k : Fin (d + m), if i.val ≤ k.val then τ k else 0) =
      (∑ k : Fin d, if i.val ≤ k.val then τ (Fin.castAdd m k) else 0) +
        ∑ j : Fin m, τ (Fin.natAdd d j) := by
  rw [Fin.sum_univ_add]
  have hr : (∑ j : Fin m, if i.val ≤ (Fin.natAdd d j).val then τ (Fin.natAdd d j) else 0) =
      ∑ j : Fin m, τ (Fin.natAdd d j) := Finset.sum_congr rfl fun j _ ↦ by
    simp [show i.val ≤ d + j.val from i.isLt.le.trans (Nat.le_add_right d j.val)]
  rw [hr]; rfl

private lemma wangWuCandidate_add_eq_manifoldApproxCandidate {d m : ℕ} {τ : Fin (d + m) → ℝ}
    {a t : Fin d → ℝ} {i : Fin d} (hτ_anti : Antitone (fun k : Fin d ↦ τ (Fin.castAdd m k)))
    (ht_nn : ∀ k, 0 ≤ t k) (hat : ∀ k, a k + t k = 1 + τ (Fin.castAdd m k))
    (hsum : (∑ k : Fin d, (a k - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1)
    (hAi_pos : 0 < 1 + τ (Fin.castAdd m i))
    (hle : ∀ k : Fin d, k.val < i.val → a k ≤ 1 + τ (Fin.castAdd m i)) :
    MeasureTheory.wangWuCandidate a t (a i + t i) = manifoldApproxCandidate d m τ i := by
  rw [hat i, MeasureTheory.wangWuCandidate_eq_sum_min_max hAi_pos ht_nn]
  set A : ℝ := 1 + τ (Fin.castAdd m i)
  have hterm : ∀ k : Fin d, min 1 (max (a k / A) (1 - t k / A)) =
      if k.val < i.val then a k / A else 1 - t k / A := fun k ↦ by
    by_cases hk : k.val < i.val
    · have hτ_ki := hτ_anti hk.le
      have hmax : 1 - t k / A ≤ a k / A := by
        rw [sub_le_iff_le_add, ← add_div]
        exact (one_le_div hAi_pos).mpr (by dsimp only [A]; linarith [hat k])
      have ha_le : a k / A ≤ 1 := (div_le_one hAi_pos).mpr (hle k hk)
      simp only [hk, ↓reduceIte, max_eq_left hmax, min_eq_right ha_le]
    · have hτ_ik := hτ_anti (not_lt.mp hk)
      have hmax : a k / A ≤ 1 - t k / A := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hAi_pos]; dsimp only [A]; linarith [hat k]
      simp only [hk, ↓reduceIte, max_eq_right hmax,
        min_eq_right (sub_le_self 1 (div_nonneg (ht_nn k) hAi_pos.le))]
  have hsplit : (∑ k : Fin d, if k.val < i.val then a k / A else 1 - t k / A) =
      (∑ k : Fin d, if i.val ≤ k.val then (1 : ℝ) else 0) +
        ((∑ k : Fin d, a k) - ∑ k : Fin d, if i.val ≤ k.val then a k + t k else 0) / A := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < i.val
    · simp [hk, not_le.mpr hk]
    · simp [hk, not_lt.mp hk, sub_eq_add_neg, neg_div]
  have hsum_a : ∑ k : Fin d, a k = (d : ℝ) + 1 - ∑ j : Fin m, τ (Fin.natAdd d j) := by
    have : ∑ k : Fin d, (a k - 1) = (∑ k : Fin d, a k) - (d : ℝ) := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hsum_at : (∑ k : Fin d, if i.val ≤ k.val then a k + t k else 0) =
      ((d : ℝ) - (i.val : ℝ)) +
        ∑ k : Fin d, if i.val ≤ k.val then τ (Fin.castAdd m k) else 0 := by
    have hc : (∑ k : Fin d, if i.val ≤ k.val then a k + t k else 0) =
        (∑ k : Fin d, if i.val ≤ k.val then (1 : ℝ) else 0) +
          ∑ k : Fin d, if i.val ≤ k.val then τ (Fin.castAdd m k) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : i.val ≤ k.val <;> simp [hk, hat k]
    rw [hc, sum_ite_val_ge_const i.isLt.le, mul_one]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hsplit,
    sum_ite_val_ge_const i.isLt.le, mul_one, hsum_a, hsum_at]
  have hcand := manifoldApproxCandidate_sub_dim (m := m) i
    (by linarith : τ (Fin.castAdd m i) + 1 ≠ 0)
  rw [sum_castAdd_ite_le] at hcand
  have hA_eq : A = τ (Fin.castAdd m i) + 1 := by dsimp only [A]; ring
  have hA_ne : τ (Fin.castAdd m i) + 1 ≠ 0 := by linarith
  rw [hA_eq]
  have halg : ((d : ℝ) - (i.val : ℝ)) + (((d : ℝ) + 1 - ∑ j : Fin m, τ (Fin.natAdd d j)) -
      (((d : ℝ) - (i.val : ℝ)) +
        ∑ k : Fin d, if i.val ≤ k.val then τ (Fin.castAdd m k) else 0)) /
      (τ (Fin.castAdd m i) + 1) - (d : ℝ) = (1 - (i.val : ℝ) * τ (Fin.castAdd m i) -
      ((∑ k : Fin d, if i.val ≤ k.val then τ (Fin.castAdd m k) else 0) +
        ∑ j : Fin m, τ (Fin.natAdd d j))) / (τ (Fin.castAdd m i) + 1) := by
    field_simp [hA_ne]; ring
  linarith

/-! ### Case 1: `(1 - ∑ j, τ_{d+j}) / d ≤ τ_{d-1}` -/

section CaseOne

/-- Case 1 Dirichlet exponent vector `a_i = 1 + (1 - ∑_{j=1}^m τ_{d+j}) / d`. -/
noncomputable def caseOneA (d m : ℕ) (τ : Fin (d + m) → ℝ) : Fin d → ℝ :=
  fun _ ↦ 1 + (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ)

/-- Explicit function formula for `caseOneA`. -/
theorem caseOneA_def (d m : ℕ) (τ : Fin (d + m) → ℝ) :
    caseOneA d m τ = fun _ ↦ 1 + (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) := by rfl

/-- Coordinatewise evaluation of `caseOneA`. -/
@[simp, grind =]
theorem caseOneA_apply (d m : ℕ) (τ : Fin (d + m) → ℝ) (i : Fin d) :
    caseOneA d m τ i = 1 + (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) := by rfl

/-- Case 1 shrinking increment vector `t_i = 1 + τ_i - a_i`. -/
noncomputable def caseOneT (d m : ℕ) (τ : Fin (d + m) → ℝ) : Fin d → ℝ :=
  fun i ↦ 1 + τ (Fin.castAdd m i) - caseOneA d m τ i

/-- Explicit function formula for `caseOneT`. -/
theorem caseOneT_def (d m : ℕ) (τ : Fin (d + m) → ℝ) :
    caseOneT d m τ = fun i ↦ 1 + τ (Fin.castAdd m i) - caseOneA d m τ i := by rfl

/-- Coordinatewise evaluation of `caseOneT` in simplified form. -/
@[simp, grind =]
theorem caseOneT_apply (d m : ℕ) (τ : Fin (d + m) → ℝ) (i : Fin d) :
    caseOneT d m τ i = τ (Fin.castAdd m i) - (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) := by
  rw [caseOneT_def]; dsimp only; rw [caseOneA_apply]; ring

/-- Exact sum identity `a_i + t_i = 1 + τ_i` in Case 1. -/
theorem caseOneA_add_caseOneT (d m : ℕ) (τ : Fin (d + m) → ℝ) (i : Fin d) :
    caseOneA d m τ i + caseOneT d m τ i = 1 + τ (Fin.castAdd m i) := by
  simp only [caseOneA_apply, caseOneT_apply]; ring

/-- In Case 1, `1 < caseOneA d m τ i` whenever `1 ≤ d` and `∑ j, τ_{d+j} < 1`. -/
theorem one_lt_caseOneA {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1) (i : Fin d) :
    1 < caseOneA d m τ i := by
  rw [caseOneA_apply]
  linarith [div_pos (sub_pos.mpr hτ_sum_codim) (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]

/-- In Case 1, `0 ≤ caseOneT d m τ i` for every coordinate `i : Fin d`. -/
theorem caseOneT_nonneg {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hcase1 : (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) ≤
      τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)) (i : Fin d) :
    0 ≤ caseOneT d m τ i := by
  have hτ_le := hτ_anti (Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt) :
    i ≤ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
  rw [caseOneT_apply]; linarith

/-- In Case 1, `(∑ i, (a_i - 1)) + ∑ j, τ_{d+j} = 1`. -/
theorem sum_caseOneA_sub_one_add_eq_one {d m : ℕ} (hd : 1 ≤ d) (τ : Fin (d + m) → ℝ) :
    (∑ i : Fin d, (caseOneA d m τ i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1 := by
  simp only [caseOneA_apply, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)]; ring

/-- Case 1, Subcase (i): at `A = a_i`, `wangWuCandidate` equals `d`. -/
theorem wangWuCandidate_caseOneA_eq_dim {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hcase1 : (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) ≤
      τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)) (i : Fin d) :
    MeasureTheory.wangWuCandidate (caseOneA d m τ) (caseOneT d m τ) (caseOneA d m τ i) =
      (d : ℝ) := by
  have ha_pos : ∀ k, 0 < caseOneA d m τ k :=
    fun k ↦ zero_lt_one.trans (one_lt_caseOneA hd hτ_sum_codim k)
  rw [MeasureTheory.wangWuCandidate_eq_sum_min_max (ha_pos i) (caseOneT_nonneg hd hτ_anti hcase1)]
  have hterm : ∀ k : Fin d, min 1 (max (caseOneA d m τ k / caseOneA d m τ i)
      (1 - caseOneT d m τ k / caseOneA d m τ i)) = 1 := fun k ↦ by
    have hdiv : caseOneA d m τ k / caseOneA d m τ i = 1 := by
      simp only [caseOneA_apply]; exact div_self (ha_pos i).ne'
    rw [hdiv]; exact min_eq_left (le_max_left _ _)
  simp_rw [hterm]; simp

/-- Case 1, Subcase (ii), equal branch: if `a_i + t_i = a_i`, `wangWuCandidate` equals `d`. -/
theorem wangWuCandidate_caseOne_add_eq_dim {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hcase1 : (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) ≤
      τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩))
    {i : Fin d} (heq : caseOneA d m τ i + caseOneT d m τ i = caseOneA d m τ i) :
    MeasureTheory.wangWuCandidate (caseOneA d m τ) (caseOneT d m τ)
      (caseOneA d m τ i + caseOneT d m τ i) = (d : ℝ) := by
  rw [heq]; exact wangWuCandidate_caseOneA_eq_dim hd hτ_anti hτ_sum_codim hcase1 i

/-- Case 1, Subcase (ii), strict branch: `wangWuCandidate` at `a_i + t_i` equals
`manifoldApproxCandidate d m τ i`. -/
theorem wangWuCandidate_caseOne_add_eq_candidate {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hcase1 : (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) ≤
      τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)) (i : Fin d) :
    MeasureTheory.wangWuCandidate (caseOneA d m τ) (caseOneT d m τ)
      (caseOneA d m τ i + caseOneT d m τ i) = manifoldApproxCandidate d m τ i := by
  have ht_nn := caseOneT_nonneg hd hτ_anti hcase1
  have hAi_pos : 0 < 1 + τ (Fin.castAdd m i) := by
    linarith [one_lt_caseOneA hd hτ_sum_codim i, ht_nn i, caseOneA_add_caseOneT d m τ i]
  refine wangWuCandidate_add_eq_manifoldApproxCandidate hτ_anti ht_nn
    (caseOneA_add_caseOneT d m τ) (sum_caseOneA_sub_one_add_eq_one hd τ) hAi_pos fun k _ ↦ ?_
  have hka : caseOneA d m τ k = caseOneA d m τ i := by simp
  linarith [ht_nn i, caseOneA_add_caseOneT d m τ i]

/-- In Case 1 under `1 ≤ ∑ k, τ_k`, `manifoldApproxDimBound d m τ ≤ wangWuDim a t`. -/
theorem manifoldApproxDimBound_le_wangWuDim_caseOne {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_ge : 1 ≤ ∑ k : Fin (d + m), τ k)
    (hcase1 : (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) ≤
      τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)) :
    manifoldApproxDimBound d m τ ≤ MeasureTheory.wangWuDim (caseOneA d m τ) (caseOneT d m τ) := by
  have hd0 : d ≠ 0 := by omega
  have hτ0_pos : 0 < τ (Fin.castAdd m ⟨0, hd⟩) + 1 := by
    linarith [caseOneT_nonneg hd hτ_anti hcase1 ⟨0, hd⟩,
      one_lt_caseOneA hd hτ_sum_codim ⟨0, hd⟩, caseOneA_add_caseOneT d m τ ⟨0, hd⟩]
  have hbound_le_d := manifoldApproxDimBound_le_dim_of_one_le_sum hd hτ0_pos hτ_sum_ge
  rw [MeasureTheory.wangWuDim_def]; simp only [hd0, ↓reduceDIte, Finset.le_inf'_iff]
  intro A hA
  rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_image.mp hA with ⟨i, -, rfl⟩
  · rw [wangWuCandidate_caseOneA_eq_dim hd hτ_anti hτ_sum_codim hcase1 i]; exact hbound_le_d
  · by_cases hzero : caseOneT d m τ i = 0
    · rw [wangWuCandidate_caseOne_add_eq_dim hd hτ_anti hτ_sum_codim hcase1 (by linarith)]
      exact hbound_le_d
    · rw [wangWuCandidate_caseOne_add_eq_candidate hd hτ_anti hτ_sum_codim hcase1 i]
      exact manifoldApproxDimBound_le_apply d m τ i

end CaseOne

/-! ### Case 2: `τ_{d-1} < (1 - ∑ j, τ_{d+j}) / d` with `1 < ∑ k, τ_k` -/

section CaseTwo

/-- Candidate threshold set (`\label{K definition}`): indices `K : Fin d` with
`(1 - ∑ j, τ_{d+j} - ∑_{k > K} τ_k) / (K + 1) < τ_K`. -/
noncomputable def caseTwoThresholdSet (d m : ℕ) (τ : Fin (d + m) → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun K : Fin d ↦ (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
    ∑ i : Fin d, if K.val < i.val then τ (Fin.castAdd m i) else 0) /
      ((K.val : ℝ) + 1) < τ (Fin.castAdd m K)

/-- Definitional unfolding of `caseTwoThresholdSet`. -/
theorem caseTwoThresholdSet_def (d m : ℕ) (τ : Fin (d + m) → ℝ) :
    caseTwoThresholdSet d m τ = Finset.univ.filter fun K : Fin d ↦
      (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
        ∑ i : Fin d, if K.val < i.val then τ (Fin.castAdd m i) else 0) /
          ((K.val : ℝ) + 1) < τ (Fin.castAdd m K) := by rfl

/-- Membership characterization for `caseTwoThresholdSet`. -/
@[simp, grind =]
theorem mem_caseTwoThresholdSet_iff {d m : ℕ} {τ : Fin (d + m) → ℝ} {K : Fin d} :
    K ∈ caseTwoThresholdSet d m τ ↔ (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
      ∑ i : Fin d, if K.val < i.val then τ (Fin.castAdd m i) else 0) /
        ((K.val : ℝ) + 1) < τ (Fin.castAdd m K) := by simp [caseTwoThresholdSet_def]

/-- Under `1 ≤ d` and `1 < ∑ k, τ_k`, `⟨0, hd⟩` lies in `caseTwoThresholdSet d m τ`. -/
theorem zero_mem_caseTwoThresholdSet {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k) : (⟨0, hd⟩ : Fin d) ∈ caseTwoThresholdSet d m τ := by
  rw [mem_caseTwoThresholdSet_iff]
  have hsum_d : ∑ i : Fin d, τ (Fin.castAdd m i) = τ (Fin.castAdd m ⟨0, hd⟩) +
      ∑ i : Fin d, if (⟨0, hd⟩ : Fin d).val < i.val then τ (Fin.castAdd m i) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ τ (Fin.castAdd m i))
      (Finset.mem_univ ⟨0, hd⟩)]
    congr 1; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]) fun _ _ ↦ rfl
  rw [Fin.sum_univ_add, hsum_d] at hτ_sum
  simp only [Nat.cast_zero, zero_add, div_one]; linarith

/-- Nonemptiness of `caseTwoThresholdSet d m τ` under `1 ≤ d` and `1 < ∑ k, τ_k`. -/
theorem caseTwoThresholdSet_nonempty {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k) : (caseTwoThresholdSet d m τ).Nonempty :=
  ⟨⟨0, hd⟩, zero_mem_caseTwoThresholdSet hd hτ_sum⟩

/-- Maximal threshold index `K` (`\label{K definition}`) as `Finset.max'` of
`caseTwoThresholdSet d m τ`. -/
noncomputable def caseTwoThreshold (d m : ℕ) (hd : 1 ≤ d) (τ : Fin (d + m) → ℝ)
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k) : Fin d :=
  (caseTwoThresholdSet d m τ).max' (caseTwoThresholdSet_nonempty hd hτ_sum)

/-- Definitional unfolding of `caseTwoThreshold`. -/
theorem caseTwoThreshold_def (d m : ℕ) (hd : 1 ≤ d) (τ : Fin (d + m) → ℝ)
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k) :
    caseTwoThreshold d m hd τ hτ_sum =
      (caseTwoThresholdSet d m τ).max' (caseTwoThresholdSet_nonempty hd hτ_sum) := by rfl

/-- Strict threshold inequality satisfied by `caseTwoThreshold`. -/
theorem caseTwoThreshold_spec {d m : ℕ} (hd : 1 ≤ d) (τ : Fin (d + m) → ℝ)
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k) :
    (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
      ∑ i : Fin d, if (caseTwoThreshold d m hd τ hτ_sum).val < i.val then
        τ (Fin.castAdd m i) else 0) /
        (((caseTwoThreshold d m hd τ hτ_sum).val : ℝ) + 1) <
      τ (Fin.castAdd m (caseTwoThreshold d m hd τ hτ_sum)) :=
  mem_caseTwoThresholdSet_iff.mp (by rw [caseTwoThreshold_def]; exact Finset.max'_mem _ _)

private lemma not_mem_caseTwoThresholdSet_of_lt {d m : ℕ} (hd : 1 ≤ d) (τ : Fin (d + m) → ℝ)
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k) {K' : Fin d}
    (hlt : caseTwoThreshold d m hd τ hτ_sum < K') : K' ∉ caseTwoThresholdSet d m τ :=
  fun hmem ↦ hlt.not_ge (by rw [caseTwoThreshold_def]; exact Finset.le_max' _ K' hmem)

/-- Under `τ_{d-1} < (1 - ∑ j, τ_{d+j}) / d`, `caseTwoThreshold` satisfies `K.val + 1 < d`. -/
theorem caseTwoThreshold_val_add_one_lt {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum : 1 < ∑ k : Fin (d + m), τ k)
    (hcase2 : τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) <
      (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ)) :
    (caseTwoThreshold d m hd τ hτ_sum).val + 1 < d := by
  by_contra hnot
  have hK_lt := (caseTwoThreshold d m hd τ hτ_sum).isLt
  have hK_eq : caseTwoThreshold d m hd τ hτ_sum = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
    ext; dsimp only; omega
  have hspec := caseTwoThreshold_spec hd τ hτ_sum
  have htail : (∑ i : Fin d, if (caseTwoThreshold d m hd τ hτ_sum).val < i.val then
      τ (Fin.castAdd m i) else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hi : ¬ (caseTwoThreshold d m hd τ hτ_sum).val < i.val := by have := i.isLt; omega
    simp [hi]
  have hden : (((caseTwoThreshold d m hd τ hτ_sum).val : ℝ) + 1) = (d : ℝ) := by
    rw [hK_eq]; dsimp only; rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [htail, sub_zero, hden, hK_eq] at hspec; linarith

/-- Case 2 Dirichlet exponent vector `a`. -/
noncomputable def caseTwoA (d m : ℕ) (τ : Fin (d + m) → ℝ) (K : Fin d) : Fin d → ℝ :=
  fun i ↦ if i ≤ K then (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
    ∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) / ((K.val : ℝ) + 1) + 1
  else τ (Fin.castAdd m i) + 1

/-- Explicit function formula for `caseTwoA`. -/
theorem caseTwoA_def (d m : ℕ) (τ : Fin (d + m) → ℝ) (K : Fin d) :
    caseTwoA d m τ K = fun i ↦ if i ≤ K then (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
      ∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) / ((K.val : ℝ) + 1) + 1
    else τ (Fin.castAdd m i) + 1 := by rfl

/-- Coordinatewise evaluation of `caseTwoA`. -/
@[simp, grind =]
theorem caseTwoA_apply (d m : ℕ) (τ : Fin (d + m) → ℝ) (K i : Fin d) :
    caseTwoA d m τ K i = if i ≤ K then (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
      ∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) / ((K.val : ℝ) + 1) + 1
    else τ (Fin.castAdd m i) + 1 := by rfl

/-- Case 2 shrinking increment vector `t_i = 1 + τ_i - a_i`. -/
noncomputable def caseTwoT (d m : ℕ) (τ : Fin (d + m) → ℝ) (K : Fin d) : Fin d → ℝ :=
  fun i ↦ 1 + τ (Fin.castAdd m i) - caseTwoA d m τ K i

/-- Explicit function formula for `caseTwoT`. -/
theorem caseTwoT_def (d m : ℕ) (τ : Fin (d + m) → ℝ) (K : Fin d) :
    caseTwoT d m τ K = fun i ↦ 1 + τ (Fin.castAdd m i) - caseTwoA d m τ K i := by rfl

/-- Coordinatewise evaluation of `caseTwoT` in simplified form. -/
@[simp, grind =]
theorem caseTwoT_apply (d m : ℕ) (τ : Fin (d + m) → ℝ) (K i : Fin d) :
    caseTwoT d m τ K i = if i ≤ K then τ (Fin.castAdd m i) -
      (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
        ∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) / ((K.val : ℝ) + 1)
    else 0 := by rw [caseTwoT_def]; dsimp only; rw [caseTwoA_apply]; split_ifs <;> ring

/-- Exact sum identity `a_i + t_i = 1 + τ_i` in Case 2. -/
theorem caseTwoA_add_caseTwoT (d m : ℕ) (τ : Fin (d + m) → ℝ) (K i : Fin d) :
    caseTwoA d m τ K i + caseTwoT d m τ K i = 1 + τ (Fin.castAdd m i) := by
  simp only [caseTwoA_apply, caseTwoT_apply]; split_ifs <;> ring

/-- Equation `\label{5}`: `caseTwoT d m τ K i = 0` whenever `K < i`. -/
theorem caseTwoT_eq_zero_of_gt {d m : ℕ} (τ : Fin (d + m) → ℝ) {K i : Fin d} (hKi : K < i) :
    caseTwoT d m τ K i = 0 := by simp [caseTwoT_apply, not_le.mpr hKi]

private lemma tau_succ_le_caseTwoA_sub_one {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k)
    (hK : (caseTwoThreshold d m hd τ hτ_sum_gt).val + 1 < d) :
    let K := caseTwoThreshold d m hd τ hτ_sum_gt
    τ (Fin.castAdd m ⟨K.val + 1, hK⟩) ≤ (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
      ∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) /
        ((K.val : ℝ) + 1) := by
  intro K; let K' : Fin d := ⟨K.val + 1, hK⟩
  have hnot := not_mem_caseTwoThresholdSet_of_lt hd τ hτ_sum_gt
    (Fin.lt_def.mpr (Nat.lt_succ_self K.val) : K < K')
  rw [mem_caseTwoThresholdSet_iff, not_lt] at hnot
  have hmul := (le_div_iff₀' (by positivity : (0 : ℝ) < (K'.val : ℝ) + 1)).mp hnot
  have hsplit := sum_ite_gt_succ K hK (fun k ↦ τ (Fin.castAdd m k))
  have hK'_val : (K'.val : ℝ) = (K.val : ℝ) + 1 := by simp [K']
  rw [le_div_iff₀' (by positivity : (0 : ℝ) < (K.val : ℝ) + 1)]; rw [hK'_val] at hmul
  linarith [hmul, hsplit]

/-- In Case 2, `1 < caseTwoA d m τ K i` for every coordinate `i : Fin d`. -/
theorem one_lt_caseTwoA {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k) (i : Fin d) :
    1 < caseTwoA d m τ (caseTwoThreshold d m hd τ hτ_sum_gt) i := by
  set K := caseTwoThreshold d m hd τ hτ_sum_gt
  rw [caseTwoA_apply]; split_ifs with hiK
  · have hden : (0 : ℝ) < (K.val : ℝ) + 1 := by positivity
    by_cases hKd : K.val + 1 = d
    · have htail : (∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hk : ¬ K.val < k.val := by have := k.isLt; omega
          simp [hk]
      rw [htail, sub_zero]; linarith [div_pos (sub_pos.mpr hτ_sum_codim) hden]
    · have hK_lt : K.val + 1 < d := by have := K.isLt; omega
      linarith [tau_succ_le_caseTwoA_sub_one hd hτ_sum_gt hK_lt,
        hτ_pos (Fin.castAdd m ⟨K.val + 1, hK_lt⟩)]
  · linarith [hτ_pos (Fin.castAdd m i)]

/-- In Case 2, `0 ≤ caseTwoT d m τ K i` for every coordinate `i : Fin d`. -/
theorem caseTwoT_nonneg {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k) (i : Fin d) :
    0 ≤ caseTwoT d m τ (caseTwoThreshold d m hd τ hτ_sum_gt) i := by
  set K := caseTwoThreshold d m hd τ hτ_sum_gt
  rw [caseTwoT_apply]; split_ifs with hiK
  · have hτ_le := hτ_anti hiK; linarith [caseTwoThreshold_spec hd τ hτ_sum_gt]
  · exact le_rfl

/-- In Case 2, `(∑ i, (a_i - 1)) + ∑ j, τ_{d+j} = 1` for every `K : Fin d`. -/
theorem sum_caseTwoA_sub_one_add_eq_one {d m : ℕ} (τ : Fin (d + m) → ℝ) (K : Fin d) :
    (∑ i : Fin d, (caseTwoA d m τ K i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1 := by
  let C : ℝ := (1 - ∑ j : Fin m, τ (Fin.natAdd d j) -
    ∑ k : Fin d, if K.val < k.val then τ (Fin.castAdd m k) else 0) / ((K.val : ℝ) + 1)
  have hcongr : (∑ i : Fin d, (caseTwoA d m τ K i - 1)) =
      (∑ i : Fin d, if i ≤ K then C else 0) +
        ∑ i : Fin d, if K.val < i.val then τ (Fin.castAdd m i) else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [caseTwoA_apply]
    by_cases hi : i ≤ K
    · simp [C, hi, not_lt.mpr hi]
    · simp [hi, not_le.mp hi]
  rw [hcongr, sum_ite_le_const]; dsimp only [C]
  rw [mul_div_cancel₀ _ (by positivity : (K.val : ℝ) + 1 ≠ 0)]; ring

/-- Case 2, Subcase (i) (`\label{subcase 1}`): for `i ≤ K`, `wangWuCandidate` at `a_i + t_i`
equals `manifoldApproxCandidate d m τ i`. -/
theorem wangWuCandidate_caseTwo_add_eq_candidate {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k)
    {i : Fin d} (hiK : i ≤ caseTwoThreshold d m hd τ hτ_sum_gt) :
    let K := caseTwoThreshold d m hd τ hτ_sum_gt
    MeasureTheory.wangWuCandidate (caseTwoA d m τ K) (caseTwoT d m τ K)
      (caseTwoA d m τ K i + caseTwoT d m τ K i) = manifoldApproxCandidate d m τ i := by
  intro K
  refine wangWuCandidate_add_eq_manifoldApproxCandidate hτ_anti
    (caseTwoT_nonneg hd hτ_anti hτ_sum_gt) (caseTwoA_add_caseTwoT d m τ K)
    (sum_caseTwoA_sub_one_add_eq_one τ K) (by linarith [hτ_pos (Fin.castAdd m i)]) fun k hki ↦ ?_
  have hkK : k ≤ K := hki.le.trans hiK
  have hτ_Ki := hτ_anti hiK
  have ha_k : caseTwoA d m τ K k < 1 + τ (Fin.castAdd m K) := by
    rw [caseTwoA_apply]; simp only [hkK, ↓reduceIte]
    linarith [caseTwoThreshold_spec hd τ hτ_sum_gt]
  linarith

/-- Case 2, Subcase (ii): for `K < i`, `wangWuCandidate` at `a_i` equals `d`. -/
theorem wangWuCandidate_caseTwo_of_gt {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k)
    {i : Fin d} (hKi : caseTwoThreshold d m hd τ hτ_sum_gt < i) :
    let K := caseTwoThreshold d m hd τ hτ_sum_gt
    MeasureTheory.wangWuCandidate (caseTwoA d m τ K) (caseTwoT d m τ K)
      (caseTwoA d m τ K i) = (d : ℝ) := by
  intro K; have hnot : ¬ i ≤ K := not_le.mpr hKi
  have hAi_pos : 0 < caseTwoA d m τ K i := by
    rw [caseTwoA_apply]; simp only [hnot, ↓reduceIte]; linarith [hτ_pos (Fin.castAdd m i)]
  rw [MeasureTheory.wangWuCandidate_eq_sum_min_max hAi_pos (caseTwoT_nonneg hd hτ_anti hτ_sum_gt)]
  have hK_lt : K.val + 1 < d := Nat.lt_of_le_of_lt hKi i.isLt
  have hsucc := tau_succ_le_caseTwoA_sub_one hd hτ_sum_gt hK_lt
  have hterm : ∀ k : Fin d, min 1 (max (caseTwoA d m τ K k / caseTwoA d m τ K i)
      (1 - caseTwoT d m τ K k / caseTwoA d m τ K i)) = 1 := fun k ↦ by
    by_cases hk : k ≤ K
    · have hτ_le := hτ_anti (Fin.le_def.mpr (Nat.succ_le_of_lt hKi) :
        (⟨K.val + 1, hK_lt⟩ : Fin d) ≤ i)
      have ha_le : caseTwoA d m τ K i ≤ caseTwoA d m τ K k := by
        rw [caseTwoA_apply, caseTwoA_apply]; simp only [hnot, hk, ↓reduceIte]; linarith
      exact min_eq_left (((one_le_div hAi_pos).mpr ha_le).trans (le_max_left _ _))
    · rw [caseTwoT_eq_zero_of_gt τ (not_le.mp hk), zero_div, sub_zero]
      exact min_eq_left (le_max_right _ _)
  dsimp only [K] at hterm; rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp

/-- Case 2, Subcase (iii): for `i ≤ K`, `wangWuCandidate` at `a_i` equals `d`. -/
theorem wangWuCandidate_caseTwo_of_le {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k)
    {i : Fin d} (hiK : i ≤ caseTwoThreshold d m hd τ hτ_sum_gt) :
    let K := caseTwoThreshold d m hd τ hτ_sum_gt
    MeasureTheory.wangWuCandidate (caseTwoA d m τ K) (caseTwoT d m τ K)
      (caseTwoA d m τ K i) = (d : ℝ) := by
  intro K; have hiK' : i ≤ K := hiK
  have hAi_pos := zero_lt_one.trans (one_lt_caseTwoA hd hτ_pos hτ_sum_codim hτ_sum_gt i)
  rw [MeasureTheory.wangWuCandidate_eq_sum_min_max hAi_pos (caseTwoT_nonneg hd hτ_anti hτ_sum_gt)]
  have hterm : ∀ k : Fin d, min 1 (max (caseTwoA d m τ K k / caseTwoA d m τ K i)
      (1 - caseTwoT d m τ K k / caseTwoA d m τ K i)) = 1 := fun k ↦ by
    by_cases hk : k ≤ K
    · have ha_eq : caseTwoA d m τ K k = caseTwoA d m τ K i := by
        simp only [caseTwoA_apply, hk, hiK', ↓reduceIte]
      rw [ha_eq, div_self hAi_pos.ne']; exact min_eq_left (le_max_left _ _)
    · rw [caseTwoT_eq_zero_of_gt τ (not_le.mp hk), zero_div, sub_zero]
      exact min_eq_left (le_max_right _ _)
  dsimp only [K] at hterm; rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp

/-- In Case 2, `manifoldApproxDimBound d m τ ≤ wangWuDim (caseTwoA ...) (caseTwoT ...)`. -/
theorem manifoldApproxDimBound_le_wangWuDim_caseTwo {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k) :
    let K := caseTwoThreshold d m hd τ hτ_sum_gt
    manifoldApproxDimBound d m τ ≤
      MeasureTheory.wangWuDim (caseTwoA d m τ K) (caseTwoT d m τ K) := by
  intro K; have hd0 : d ≠ 0 := by omega
  have hτ0_pos : 0 < τ (Fin.castAdd m ⟨0, hd⟩) + 1 := by linarith [hτ_pos (Fin.castAdd m ⟨0, hd⟩)]
  have hbound_le_d := manifoldApproxDimBound_le_dim_of_one_le_sum hd hτ0_pos hτ_sum_gt.le
  rw [MeasureTheory.wangWuDim_def]; simp only [hd0, ↓reduceDIte, Finset.le_inf'_iff]
  intro A hA
  rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_image.mp hA with ⟨i, -, rfl⟩
  · by_cases hiK : i ≤ K
    · rw [wangWuCandidate_caseTwo_of_le hd hτ_pos hτ_anti hτ_sum_codim hτ_sum_gt hiK]
      exact hbound_le_d
    · rw [wangWuCandidate_caseTwo_of_gt hd hτ_pos hτ_anti hτ_sum_gt (not_le.mp hiK)]
      exact hbound_le_d
  · by_cases hiK : i ≤ K
    · rw [wangWuCandidate_caseTwo_add_eq_candidate hd hτ_pos hτ_anti hτ_sum_gt hiK]
      exact manifoldApproxDimBound_le_apply d m τ i
    · rw [caseTwoT_eq_zero_of_gt τ (not_le.mp hiK), add_zero,
        wangWuCandidate_caseTwo_of_gt hd hτ_pos hτ_anti hτ_sum_gt (not_le.mp hiK)]
      exact hbound_le_d

end CaseTwo

/-! ### Combined Dirichlet Exponent Existence Theorem -/

/-- Existence of Dirichlet exponents `a, t : Fin d → ℝ` realizing `manifoldApproxDimBound d m τ`
as a lower bound on `MeasureTheory.wangWuDim a t` under `1 ≤ d`, `0 < τ_k`, antitonicity on
`Fin d`, `∑ j, τ_{d+j} < 1`, and `1 < ∑ k, τ_k`. -/
theorem exists_dirichlet_exponents_le_wangWuDim {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_pos : ∀ k, 0 < τ k) (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i)))
    (hτ_sum_codim : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    (hτ_sum_gt : 1 < ∑ k : Fin (d + m), τ k) :
    ∃ a t : Fin d → ℝ,
      (∀ i, 1 < a i) ∧ (∀ i, 0 ≤ t i) ∧ (∀ i, a i + t i = 1 + τ (Fin.castAdd m i)) ∧
      ((∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1) ∧
      manifoldApproxDimBound d m τ ≤ MeasureTheory.wangWuDim a t := by
  by_cases hcase1 : (1 - ∑ j : Fin m, τ (Fin.natAdd d j)) / (d : ℝ) ≤
      τ (Fin.castAdd m ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
  · exact ⟨caseOneA d m τ, caseOneT d m τ, one_lt_caseOneA hd hτ_sum_codim,
      caseOneT_nonneg hd hτ_anti hcase1, caseOneA_add_caseOneT d m τ,
      sum_caseOneA_sub_one_add_eq_one hd τ,
      manifoldApproxDimBound_le_wangWuDim_caseOne hd hτ_anti hτ_sum_codim hτ_sum_gt.le hcase1⟩
  · let K := caseTwoThreshold d m hd τ hτ_sum_gt
    exact ⟨caseTwoA d m τ K, caseTwoT d m τ K, one_lt_caseTwoA hd hτ_pos hτ_sum_codim hτ_sum_gt,
      caseTwoT_nonneg hd hτ_anti hτ_sum_gt, caseTwoA_add_caseTwoT d m τ K,
      sum_caseTwoA_sub_one_add_eq_one τ K,
      manifoldApproxDimBound_le_wangWuDim_caseTwo hd hτ_pos hτ_anti hτ_sum_codim hτ_sum_gt⟩

/-! ### Boundary Weight Perturbation and Continuity -/

section BoundaryPerturbation

/-- Perturbation of `τ : Fin (d + m) → ℝ` increasing coordinate `k = 0` by `η`. -/
noncomputable def perturbFirstWeight {d m : ℕ} (τ : Fin (d + m) → ℝ) (η : ℝ) :
    Fin (d + m) → ℝ := fun k ↦ if k.val = 0 then τ k + η else τ k

/-- Explicit function formula for `perturbFirstWeight`. -/
theorem perturbFirstWeight_def {d m : ℕ} (τ : Fin (d + m) → ℝ) (η : ℝ) :
    perturbFirstWeight τ η = fun k ↦ if k.val = 0 then τ k + η else τ k := by rfl

/-- Coordinatewise evaluation of `perturbFirstWeight`. -/
@[simp, grind =]
theorem perturbFirstWeight_apply {d m : ℕ} (τ : Fin (d + m) → ℝ) (η : ℝ) (k : Fin (d + m)) :
    perturbFirstWeight τ η k = if k.val = 0 then τ k + η else τ k := by rfl

/-- Zero perturbation recovers `τ`. -/
@[simp]
theorem perturbFirstWeight_zero {d m : ℕ} (τ : Fin (d + m) → ℝ) :
    perturbFirstWeight τ 0 = τ := by ext k; simp

/-- Strict positivity is preserved by `perturbFirstWeight` for `0 ≤ η`. -/
theorem perturbFirstWeight_pos {d m : ℕ} {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    {η : ℝ} (hη : 0 ≤ η) (k : Fin (d + m)) : 0 < perturbFirstWeight τ η k := by
  rw [perturbFirstWeight_apply]; split_ifs <;> linarith [hτ_pos k]

/-- Antitonicity on the first `d` coordinates is preserved by `perturbFirstWeight` for `0 ≤ η`. -/
theorem antitone_perturbFirstWeight {d m : ℕ} {τ : Fin (d + m) → ℝ}
    (hτ_anti : Antitone (fun i : Fin d ↦ τ (Fin.castAdd m i))) {η : ℝ} (hη : 0 ≤ η) :
    Antitone (fun i : Fin d ↦ perturbFirstWeight τ η (Fin.castAdd m i)) := by
  intro i₁ i₂ hle; simp only [perturbFirstWeight_apply, Fin.val_castAdd]
  by_cases h1 : i₁.val = 0
  · by_cases h2 : i₂.val = 0 <;> simp only [h1, h2, ↓reduceIte] <;> linarith [hτ_anti hle]
  · have h2 : i₂.val ≠ 0 := by have : i₁.val ≤ i₂.val := hle; omega
    simp only [h1, h2, ↓reduceIte]; exact hτ_anti hle

/-- For `1 ≤ d`, `perturbFirstWeight` leaves codimension weights `Fin.natAdd d j` unchanged. -/
theorem perturbFirstWeight_natAdd {d m : ℕ} (hd : 1 ≤ d) (τ : Fin (d + m) → ℝ) (η : ℝ)
    (j : Fin m) : perturbFirstWeight τ η (Fin.natAdd d j) = τ (Fin.natAdd d j) := by
  rw [perturbFirstWeight_apply, Fin.val_natAdd, ite_eq_right_iff]; intro h; omega

/-- For `1 ≤ d` and `0 ≤ η`, `perturbFirstWeight` preserves `τ_{d+j} ≤ τ_i`. -/
theorem perturbFirstWeight_natAdd_le_castAdd {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_le : ∀ (i : Fin d) (j : Fin m), τ (Fin.natAdd d j) ≤ τ (Fin.castAdd m i))
    {η : ℝ} (hη : 0 ≤ η) (i : Fin d) (j : Fin m) :
    perturbFirstWeight τ η (Fin.natAdd d j) ≤ perturbFirstWeight τ η (Fin.castAdd m i) := by
  rw [perturbFirstWeight_natAdd hd, perturbFirstWeight_apply]
  split_ifs <;> linarith [hτ_le i j]

/-- For `1 ≤ d`, `perturbFirstWeight` preserves `∑ j, τ_{d+j} < 1`. -/
theorem sum_perturbFirstWeight_natAdd_lt_one {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum : ∑ j : Fin m, τ (Fin.natAdd d j) < 1) (η : ℝ) :
    ∑ j : Fin m, perturbFirstWeight τ η (Fin.natAdd d j) < 1 := by
  simp_rw [perturbFirstWeight_natAdd hd]; exact hτ_sum

/-- For `1 ≤ d`, `1 ≤ ∑ k, τ_k`, and `0 < η`, the perturbed sum satisfies `1 < ∑ k, τ'_k`. -/
theorem one_lt_sum_perturbFirstWeight {d m : ℕ} (hd : 1 ≤ d) {τ : Fin (d + m) → ℝ}
    (hτ_sum : 1 ≤ ∑ k : Fin (d + m), τ k) {η : ℝ} (hη : 0 < η) :
    1 < ∑ k : Fin (d + m), perturbFirstWeight τ η k := by
  have hdm : 0 < d + m := by omega
  have hcongr : ∑ k : Fin (d + m), perturbFirstWeight τ η k =
      (∑ k : Fin (d + m), τ k) + ∑ k : Fin (d + m), if k = ⟨0, hdm⟩ then η else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [perturbFirstWeight_apply]
    by_cases hk : k.val = 0
    · have heq : k = ⟨0, hdm⟩ := Fin.ext hk
      simp [heq]
    · simp [hk, show k ≠ ⟨0, hdm⟩ from fun h ↦ hk (congrArg Fin.val h)]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ (⟨0, hdm⟩ : Fin (d + m)) (fun _ ↦ η)]
  simp only [Finset.mem_univ, ↓reduceIte]; linarith

private lemma continuous_finset_sum_fin {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ k, Continuous (f k)) : Continuous (fun x ↦ ∑ k : Fin n, f k x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih (fun k ↦ f k.succ) fun k ↦ hf k.succ)

private lemma continuousAt_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (x₀ : α)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ s.inf' hs (fun i ↦ f i x)) x₀ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hf_a := hf a (Finset.mem_cons_self a s)
    have hf_s := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.inf'_cons hs]; exact hf_a.inf hf_s

private lemma continuousAt_manifoldApproxCandidate_add_first (d m : ℕ) (τ : Fin (d + m) → ℝ)
    (i : Fin d) (hτ : τ (Fin.castAdd m i) + 1 ≠ 0) :
    ContinuousAt (fun η : ℝ ↦ manifoldApproxCandidate d m (perturbFirstWeight τ η) i) 0 := by
  have hcoord : ∀ k : Fin (d + m), Continuous (fun η : ℝ ↦ perturbFirstWeight τ η k) := fun k ↦ by
    simp only [perturbFirstWeight_apply]; split_ifs <;> fun_prop
  have hsum : Continuous (fun η : ℝ ↦ ∑ k : Fin (d + m),
      if i.val ≤ k.val then perturbFirstWeight τ η (Fin.castAdd m i) - perturbFirstWeight τ η k
      else 0) :=
    continuous_finset_sum_fin _ fun k ↦ by
      split_ifs <;> [exact (hcoord _).sub (hcoord _); exact continuous_const]
  have hnum : ContinuousAt (fun η : ℝ ↦ (d + m : ℝ) + 1 + ∑ k : Fin (d + m),
      if i.val ≤ k.val then perturbFirstWeight τ η (Fin.castAdd m i) - perturbFirstWeight τ η k
      else 0) 0 := (continuous_const.add hsum).continuousAt
  have hden : ContinuousAt (fun η : ℝ ↦ perturbFirstWeight τ η (Fin.castAdd m i) + 1) 0 :=
    ((hcoord (Fin.castAdd m i)).add continuous_const).continuousAt
  have hden_ne : perturbFirstWeight τ 0 (Fin.castAdd m i) + 1 ≠ 0 := by simpa using hτ
  simp_rw [manifoldApproxCandidate_def]; exact (hnum.div hden hden_ne).sub continuousAt_const

/-- Continuity at `η = 0` of `η ↦ manifoldApproxDimBound d m (perturbFirstWeight τ η)` whenever
`τ_i + 1 ≠ 0` for all `i : Fin d`. -/
theorem continuousAt_manifoldApproxDimBound_add_first (d m : ℕ) (τ : Fin (d + m) → ℝ)
    (hτ : ∀ i : Fin d, τ (Fin.castAdd m i) + 1 ≠ 0) :
    ContinuousAt (fun η : ℝ ↦ manifoldApproxDimBound d m (perturbFirstWeight τ η)) 0 := by
  by_cases hd : d = 0
  · subst hd; simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0)
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    simp_rw [manifoldApproxDimBound_def]
    have hcongr : (fun η : ℝ ↦ if hd' : d = 0 then (0 : ℝ) else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd')
        Finset.univ.inf' Finset.univ_nonempty
          (manifoldApproxCandidate d m (perturbFirstWeight τ η))) = fun η : ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty
          (manifoldApproxCandidate d m (perturbFirstWeight τ η)) := by ext η; simp [hd]
    rw [hcongr]
    exact continuousAt_finset_inf' Finset.univ Finset.univ_nonempty
      (fun i η ↦ manifoldApproxCandidate d m (perturbFirstWeight τ η) i) 0
      fun i _ ↦ continuousAt_manifoldApproxCandidate_add_first d m τ i (hτ i)

/-- Right-hand limit `η → 0⁺` of `manifoldApproxDimBound d m (perturbFirstWeight τ η)` equals
`manifoldApproxDimBound d m τ` whenever `τ_i + 1 ≠ 0` for all `i : Fin d`. -/
theorem tendsto_manifoldApproxDimBound_add_first (d m : ℕ) (τ : Fin (d + m) → ℝ)
    (hτ : ∀ i : Fin d, τ (Fin.castAdd m i) + 1 ≠ 0) :
    Filter.Tendsto (fun η : ℝ ↦ manifoldApproxDimBound d m (perturbFirstWeight τ η))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (manifoldApproxDimBound d m τ)) := by
  have hcont := (continuousAt_manifoldApproxDimBound_add_first d m τ hτ).tendsto
  simp only [perturbFirstWeight_zero] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

end BoundaryPerturbation

end Papers.arxiv_2103_06822
