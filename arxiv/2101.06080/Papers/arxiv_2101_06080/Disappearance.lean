module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06080.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First-Row Disappearance, Bumped Words, and Letter Restriction

Formalization of the first-row disappearance lemma (Lemma 2), finite-prefix Bernoulli
measure formulas, iterated RSK bumped sequences, and restriction to smaller letters for A. M.
Vershik and N. V. Tsilevich, *Ergodicity and totality of partitions associated with the RSK
correspondence* (`arXiv:2101.06080`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.06080».prevMax`:
  Greatest letter strictly smaller than `ℓ` occurring in a row (or `0` if none).
* `Papers.«arxiv-2101.06080».firstRowCount_append_singleton_of_eq`,
  `Papers.«arxiv-2101.06080».firstRowCount_append_singleton_of_mem_Ico`,
  `Papers.«arxiv-2101.06080».firstRowCount_append_singleton_of_lt_or_gt`,
  `Papers.«arxiv-2101.06080».firstRowCount_append_singleton_of_zero`:
  Exact one-step recurrence for the multiplicity of `ℓ` in row `0` of `P(w)`.
* `Papers.«arxiv-2101.06080».wordWeight`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_prefix_eq_sum`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_prefix_real_eq_sum`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_prefix_and_block`:
  Finite-prefix and independent-block cylinder probability formulas for `bernoulliMeasure p`.
* `Papers.«arxiv-2101.06080».ae_exists_firstRowCount_eq_zero`:
  Almost-sure eventual disappearance of every letter `ℓ > 0` from the first row of `P([x]_N)`
  after any index `q`.
* `Papers.«arxiv-2101.06080».bumpOnce`, `Papers.«arxiv-2101.06080».bumpedWords`,
  `Papers.«arxiv-2101.06080».rskP_bumpedWords`,
  `Papers.«arxiv-2101.06080».rowCount_eq_firstRowCount_bumpedWords`,
  `Papers.«arxiv-2101.06080».count_bumpedWords_add_sum_rowCount`:
  Iterated bumped-letter streams and their exact row-drop and count-conservation identities.
* `Papers.«arxiv-2101.06080».filterLe`, `Papers.«arxiv-2101.06080».rskP_filterLe`,
  `Papers.«arxiv-2101.06080».rowCount_filterLe`:
  Commutation of RSK insertion with restricting a word to letters `≤ ℓ`.

## Source correspondence

* Section 4.2 (Lemma 2, lines 223–253): `prevMax`,
  `firstRowCount_append_singleton_*`, `ae_exists_firstRowCount_eq_zero`.
* Section 4.2 (RSK row-bumping & restriction machinery supporting induction across rows):
  `bumpOnce`, `bumpedWords`, `rskP_bumpedWords`, `filterLe`, `rskP_filterLe`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory Filter

/-! ### Greatest letter below `ℓ` and exact first-row bump recurrence -/

/-- The largest letter strictly smaller than `ℓ` appearing in `row`, or `⟨0, _⟩` if no element of
`row` is strictly smaller than `ℓ`. -/
def prevMax {k : ℕ} (ℓ : Fin k) (row : List (Fin k)) : Fin k :=
  (row.filter (fun z ↦ decide (z < ℓ))).foldr max ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) ℓ.isLt⟩

lemma prevMax_def {k : ℕ} (ℓ : Fin k) (row : List (Fin k)) :
    prevMax ℓ row =
      (row.filter (fun z ↦ decide (z < ℓ))).foldr max
        ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) ℓ.isLt⟩ := by
  rfl

lemma prevMax_lt {k : ℕ} {ℓ : Fin k} (hℓ : 0 < ℓ.val) (row : List (Fin k)) :
    prevMax ℓ row < ℓ := by
  rw [prevMax_def]
  induction row with
  | nil =>
    exact Fin.lt_def.mpr hℓ
  | cons x xs ih =>
    simp only [List.filter_cons]
    split_ifs with hx
    · rw [List.foldr_cons]
      exact max_lt (of_decide_eq_true hx) ih
    · exact ih

lemma prevMax_le_iff {k : ℕ} (ℓ : Fin k) (row : List (Fin k)) (a : Fin k) :
    prevMax ℓ row ≤ a ↔ ∀ z ∈ row, z < ℓ → z ≤ a := by
  rw [prevMax_def]
  induction row with
  | nil =>
    simp only [List.filter_nil, List.foldr_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, iff_true]
    exact Fin.le_def.mpr (Nat.zero_le a.val)
  | cons x xs ih =>
    simp only [List.filter_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with hx
    · rw [List.foldr_cons, max_le_iff, ih]
      exact ⟨fun ⟨hxa, hrest⟩ ↦ ⟨fun _ ↦ hxa, hrest⟩,
        fun ⟨hx', hrest⟩ ↦ ⟨hx' (of_decide_eq_true hx), hrest⟩⟩
    · rw [ih]
      have hnx : ¬ x < ℓ := fun h ↦ hx (decide_eq_true h)
      exact ⟨fun h ↦ ⟨fun hlt ↦ absurd hlt hnx, h⟩, fun ⟨_, h⟩ ↦ h⟩

lemma le_prevMax_of_mem_lt {k : ℕ} {ℓ : Fin k} {row : List (Fin k)} {z : Fin k}
    (hz : z ∈ row) (hzl : z < ℓ) : z ≤ prevMax ℓ row :=
  (prevMax_le_iff ℓ row (prevMax ℓ row)).mp le_rfl z hz hzl

lemma prevMax_le_pred {k : ℕ} {ℓ : Fin k} (hℓ : 0 < ℓ.val) (row : List (Fin k)) :
    prevMax ℓ row ≤ ⟨ℓ.val - 1, by omega⟩ := by
  have hlt : (prevMax ℓ row).val < ℓ.val := prevMax_lt hℓ row
  exact Fin.le_def.mpr (show (prevMax ℓ row).val ≤ ℓ.val - 1 by omega)

private lemma rowBump_count_add_bumped {α : Type*} [LinearOrder α] (a ℓ : α) (row : List α) :
    (TauCeti.rowBump a row).1.count ℓ + (TauCeti.rowBump a row).2.toList.count ℓ =
      (if a = ℓ then 1 else 0) + row.count ℓ := by
  have hperm := TauCeti.rowBump_perm a row
  have hc := hperm.count_eq ℓ
  rw [List.count_append, List.count_cons] at hc
  split_ifs with h
  · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
  · have hbeq : (a == ℓ) = false := beq_false_of_ne h
    rw [hbeq] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc
    omega

private lemma rowBump_snd_eq_none_forall_le {α : Type*} [LinearOrder α] (a : α) (row : List α)
    (hb : (TauCeti.rowBump a row).2 = none) : ∀ z ∈ row, z ≤ a := by
  induction row with
  | nil => simp
  | cons y ys ih =>
    by_cases hay : a < y
    · rw [TauCeti.rowBump_cons_of_lt ys hay] at hb
      simp at hb
    · have hya : y ≤ a := not_lt.mp hay
      rw [TauCeti.rowBump_cons_of_le ys hya] at hb
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hya
      · exact ih hb z hzys

private lemma rowBump_snd_eq_some_iff {k : ℕ} {ℓ : Fin k} {row : List (Fin k)}
    (hrow : row.SortedLE) (hpos : 0 < row.count ℓ) (a : Fin k) :
    (TauCeti.rowBump a row).2 = some ℓ ↔ prevMax ℓ row ≤ a ∧ a < ℓ := by
  constructor
  · intro hb
    have hpair : TauCeti.rowBump a row = ((TauCeti.rowBump a row).1, some ℓ) :=
      Prod.ext rfl hb
    rcases (TauCeti.rowBump_eq_some_iff a ℓ row (TauCeti.rowBump a row).1).mp hpair with
      ⟨before, after, hrow_eq, _, hbefore, hal⟩
    refine ⟨(prevMax_le_iff ℓ row a).mpr fun z hz hzl ↦ ?_, hal⟩
    rw [hrow_eq, List.mem_append, List.mem_cons] at hz
    rcases hz with hzb | rfl | hza
    · exact hbefore z hzb
    · exact absurd hzl (lt_irrefl _)
    · exfalso
      have hpw : (before ++ ℓ :: after).Pairwise (· ≤ ·) := by
        simpa [hrow_eq] using hrow.pairwise
      have hpw' := (List.pairwise_append.mp hpw).2.1
      have hle : ℓ ≤ z := (List.pairwise_cons.mp hpw').1 z hza
      exact not_lt_of_ge hle hzl
  · rintro ⟨hprev, hal⟩
    have hmem : ℓ ∈ row := List.count_pos_iff.mp hpos
    cases hb : (TauCeti.rowBump a row).2 with
    | none =>
      exact absurd (rowBump_snd_eq_none_forall_le a row hb ℓ hmem) (not_le.mpr hal)
    | some y =>
      have hpair : TauCeti.rowBump a row = ((TauCeti.rowBump a row).1, some y) :=
        Prod.ext rfl hb
      rcases (TauCeti.rowBump_eq_some_iff a y row (TauCeti.rowBump a row).1).mp hpair with
        ⟨before, after, hrow_eq, _, hbefore, hay⟩
      congr 1
      apply le_antisymm
      · have hmem' : ℓ ∈ before ++ y :: after := hrow_eq ▸ hmem
        rw [List.mem_append, List.mem_cons] at hmem'
        rcases hmem' with hlb | rfl | hla
        · exact absurd (lt_of_le_of_lt (hbefore ℓ hlb) hal) (lt_irrefl _)
        · exact le_rfl
        · have hpw : (before ++ y :: after).Pairwise (· ≤ ·) := by
            simpa [hrow_eq] using hrow.pairwise
          have hpw' := (List.pairwise_append.mp hpw).2.1
          exact (List.pairwise_cons.mp hpw').1 ℓ hla
      · by_contra hlt
        push Not at hlt
        have hymem : y ∈ row := by rw [hrow_eq]; simp
        have hyle : y ≤ prevMax ℓ row := le_prevMax_of_mem_lt hymem hlt
        exact not_lt_of_ge (le_trans hyle hprev) hay

private lemma getD_zero_rskP_sortedLE {α : Type*} [LinearOrder α] (w : List α) :
    ((rskP w).getD 0 []).SortedLE := by
  have htab := isTableauRows_rskP w
  cases hp : rskP w with
  | nil =>
    simpa using List.sortedLE_iff_pairwise.mpr (List.Pairwise.nil (R := fun x1 x2 : α ↦ x1 ≤ x2))
  | cons row rows =>
    rw [hp] at htab
    simpa using (List.isTableauRows_cons.mp htab).2.1

private lemma getD_zero_rskP_append_singleton {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    (rskP (w ++ [a])).getD 0 [] = (TauCeti.rowBump a ((rskP w).getD 0 [])).1 := by
  have hhead : ∀ L : List (List α), L.getD 0 [] = L.headD [] := fun L ↦ by
    cases L <;> rfl
  rw [hhead, hhead, rskP_append_singleton, TauCeti.headD_rowInsert]

/-- Exact first-row recurrence (zero case): if `ℓ` does not appear in row `0` of `P(w)`, then
appending `a` produces `1` copy of `ℓ` in row `0` when `a = ℓ` and `0` otherwise. -/
theorem firstRowCount_append_singleton_of_zero {k : ℕ} {ℓ : Fin k} {w : List (Fin k)}
    (h0 : firstRowCount ℓ w = 0) (a : Fin k) :
    firstRowCount ℓ (w ++ [a]) = if a = ℓ then 1 else 0 := by
  rw [firstRowCount_def, getD_zero_rskP_append_singleton]
  rw [firstRowCount_def] at h0
  have hsum := rowBump_count_add_bumped a ℓ ((rskP w).getD 0 [])
  have hnone : (TauCeti.rowBump a ((rskP w).getD 0 [])).2.toList.count ℓ = 0 := by
    cases hb : (TauCeti.rowBump a ((rskP w).getD 0 [])).2 with
    | none => simp
    | some y =>
      have hpair : TauCeti.rowBump a ((rskP w).getD 0 []) =
          ((TauCeti.rowBump a ((rskP w).getD 0 [])).1, some y) := Prod.ext rfl hb
      rcases (TauCeti.rowBump_eq_some_iff a y _ _).mp hpair with ⟨before, after, hrow_eq, _, _, _⟩
      have hyn : y ≠ ℓ := by
        intro hEq
        subst hEq
        have hmem : y ∈ (rskP w).getD 0 [] := by rw [hrow_eq]; simp
        exact absurd (List.count_pos_iff.mpr hmem) (by omega)
      simp [Option.toList, hyn]
  omega

/-- Exact first-row recurrence (increment case): inserting `a = ℓ` increases `firstRowCount ℓ` by
`1`. -/
theorem firstRowCount_append_singleton_of_eq {k : ℕ} {ℓ : Fin k} {w : List (Fin k)}
    (hpos : 0 < firstRowCount ℓ w) :
    firstRowCount ℓ (w ++ [ℓ]) = firstRowCount ℓ w + 1 := by
  rw [firstRowCount_def, getD_zero_rskP_append_singleton]
  rw [firstRowCount_def] at hpos ⊢
  have hsum := rowBump_count_add_bumped ℓ ℓ ((rskP w).getD 0 [])
  have hne : (TauCeti.rowBump ℓ ((rskP w).getD 0 [])).2 ≠ some ℓ := by
    intro h
    rw [rowBump_snd_eq_some_iff (getD_zero_rskP_sortedLE w) hpos] at h
    exact lt_irrefl ℓ h.2
  have hb0 : (TauCeti.rowBump ℓ ((rskP w).getD 0 [])).2.toList.count ℓ = 0 := by
    cases hb : (TauCeti.rowBump ℓ ((rskP w).getD 0 [])).2 with
    | none => simp
    | some y =>
      have hyl : y ≠ ℓ := fun h ↦ hne (hb.trans (congrArg some h))
      simp [Option.toList, hyl]
  simp only [↓reduceIte] at hsum
  omega

/-- Exact first-row recurrence (decrement case): when `0 < firstRowCount ℓ w`, inserting any
letter `a` with `prevMax ℓ ((rskP w).getD 0 []) ≤ a < ℓ` bumps one copy of `ℓ` from row `0`. -/
theorem firstRowCount_append_singleton_of_mem_Ico {k : ℕ} {ℓ : Fin k} {w : List (Fin k)}
    (hpos : 0 < firstRowCount ℓ w) {a : Fin k}
    (hlo : prevMax ℓ ((rskP w).getD 0 []) ≤ a) (hhi : a < ℓ) :
    firstRowCount ℓ (w ++ [a]) = firstRowCount ℓ w - 1 := by
  rw [firstRowCount_def, getD_zero_rskP_append_singleton]
  rw [firstRowCount_def] at hpos ⊢
  have hsum := rowBump_count_add_bumped a ℓ ((rskP w).getD 0 [])
  have hsome : (TauCeti.rowBump a ((rskP w).getD 0 [])).2 = some ℓ :=
    (rowBump_snd_eq_some_iff (getD_zero_rskP_sortedLE w) hpos a).mpr ⟨hlo, hhi⟩
  have hne : a ≠ ℓ := ne_of_lt hhi
  rw [hsome] at hsum
  simp only [hne, ↓reduceIte, Option.toList, List.count_singleton, beq_self_eq_true] at hsum
  omega

/-- Exact first-row recurrence (unchanged case): when `0 < firstRowCount ℓ w`, inserting any
letter `a > ℓ` or `a < prevMax ℓ ((rskP w).getD 0 [])` leaves `firstRowCount ℓ` unchanged. -/
theorem firstRowCount_append_singleton_of_lt_or_gt {k : ℕ} {ℓ : Fin k} {w : List (Fin k)}
    (hpos : 0 < firstRowCount ℓ w) {a : Fin k}
    (h : ℓ < a ∨ a < prevMax ℓ ((rskP w).getD 0 [])) :
    firstRowCount ℓ (w ++ [a]) = firstRowCount ℓ w := by
  rw [firstRowCount_def, getD_zero_rskP_append_singleton]
  rw [firstRowCount_def] at hpos ⊢
  have hsum := rowBump_count_add_bumped a ℓ ((rskP w).getD 0 [])
  have hnot : (TauCeti.rowBump a ((rskP w).getD 0 [])).2 ≠ some ℓ := by
    intro hb
    rw [rowBump_snd_eq_some_iff (getD_zero_rskP_sortedLE w) hpos] at hb
    rcases h with hgt | hlt
    · exact not_lt_of_gt hgt hb.2
    · exact not_lt_of_ge hb.1 hlt
  have hne : a ≠ ℓ := by
    rcases h with hgt | hlt
    · exact ne_of_gt hgt
    · intro hEq
      subst hEq
      have hle : prevMax a ((rskP w).getD 0 []) ≤ a := by
        rw [prevMax_le_iff]
        exact fun z _ hz ↦ hz.le
      exact not_lt_of_ge hle hlt
  have hb0 : (TauCeti.rowBump a ((rskP w).getD 0 [])).2.toList.count ℓ = 0 := by
    cases hb : (TauCeti.rowBump a ((rskP w).getD 0 [])).2 with
    | none => simp
    | some y =>
      have hyl : y ≠ ℓ := fun heq ↦ hnot (hb.trans (congrArg some heq))
      simp [Option.toList, hyl]
  simp only [hne, ↓reduceIte] at hsum
  omega

/-! ### Finite-prefix cylinder formulas for `bernoulliMeasure` -/

/-- Product probability weight `∏ i, p (w i)` of a finite word `w : Fin n → Fin k`. -/
def wordWeight {k : ℕ} (p : Fin k → ℝ) {n : ℕ} (w : Fin n → Fin k) : ℝ :=
  ∏ i : Fin n, p (w i)

lemma wordWeight_def {k : ℕ} (p : Fin k → ℝ) {n : ℕ} (w : Fin n → Fin k) :
    wordWeight p w = ∏ i : Fin n, p (w i) := by rfl

lemma wordWeight_nonneg {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) {n : ℕ}
    (w : Fin n → Fin k) : 0 ≤ wordWeight p w :=
  Finset.prod_nonneg fun i _ ↦ hp.nonneg (w i)

lemma sum_wordWeight_eq_one {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    ∑ w : Fin n → Fin k, wordWeight p w = 1 := by
  simp only [wordWeight_def]
  rw [← Fintype.prod_sum]
  simp [hp.sum_eq_one]

lemma wordWeight_snoc {k : ℕ} (p : Fin k → ℝ) {n : ℕ} (w : Fin n → Fin k) (a : Fin k) :
    wordWeight p (Fin.snoc w a) = wordWeight p w * p a := by
  simp [wordWeight_def, Fin.prod_univ_castSucc]

private lemma measurableSet_prefix_eq {k n : ℕ} (w : Fin n → Fin k) :
    MeasurableSet {x : ℕ → Fin k | (fun i : Fin n ↦ x i) = w} := by
  have hmeas : Measurable (fun x : ℕ → Fin k ↦ fun i : Fin n ↦ x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  exact hmeas (measurableSet_singleton w)

lemma bernoulliMeasure_prefix_singleton {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {n : ℕ} (w : Fin n → Fin k) :
    bernoulliMeasure p {x | (fun i : Fin n ↦ x i) = w} = ENNReal.ofReal (wordWeight p w) := by
  have : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  let t : ℕ → Set (Fin k) := fun i ↦ if h : i < n then {w ⟨i, h⟩} else Set.univ
  have hset : {x : ℕ → Fin k | (fun i : Fin n ↦ x i) = w} =
      (Finset.range n : Set ℕ).pi t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    constructor
    · intro hx i hi
      simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
      exact congrFun hx ⟨i, hi⟩
    · intro hx
      funext ⟨i, hi⟩
      have h := hx i hi
      simpa [hi] using h
  rw [hset, bernoulliMeasure_def, Measure.infinitePi_pi]
  · rw [wordWeight_def, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp.nonneg (w i))]
    have hprod : ∏ i : Fin n, ENNReal.ofReal (p (w i)) =
        ∏ i ∈ Finset.range n, if h : i < n then ENNReal.ofReal (p (w ⟨i, h⟩)) else 1 := by
      have h1 := Fin.prod_univ_eq_prod_range
        (fun i ↦ if h : i < n then ENNReal.ofReal (p (w ⟨i, h⟩)) else 1) n
      rw [← h1]
      apply Finset.prod_congr rfl
      intro i _
      simp [i.isLt]
    rw [hprod]
    apply Finset.prod_congr rfl
    intro i hi
    have hlt : i < n := Finset.mem_range.mp hi
    simp [t, hlt]
  · intro i hi
    have hlt : i < n := Finset.mem_range.mp hi
    simp [t, hlt]

lemma bernoulliMeasure_prefix_eq_sum {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {n : ℕ} (S : Finset (Fin n → Fin k)) :
    bernoulliMeasure p {x | (fun i : Fin n ↦ x i) ∈ S} =
      ENNReal.ofReal (∑ w ∈ S, wordWeight p w) := by
  have hset : {x : ℕ → Fin k | (fun i : Fin n ↦ x i) ∈ S} =
      ⋃ w ∈ S, {x : ℕ → Fin k | (fun i : Fin n ↦ x i) = w} := by
    ext x; simp
  rw [hset, measure_biUnion_finset]
  · simp_rw [bernoulliMeasure_prefix_singleton hp]
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ wordWeight_nonneg hp w)]
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  · intro w _
    exact measurableSet_prefix_eq w

lemma bernoulliMeasure_prefix_real_eq_sum {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {n : ℕ} (S : Finset (Fin n → Fin k)) :
    (bernoulliMeasure p).real {x | (fun i : Fin n ↦ x i) ∈ S} = ∑ w ∈ S, wordWeight p w := by
  rw [Measure.real, bernoulliMeasure_prefix_eq_sum hp S,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg hp w)]

private def prefixBlockEquiv {k : ℕ} (n m : ℕ) :
    ((Fin n → Fin k) × (Fin m → Fin k)) ≃ (Fin (n + m) → Fin k) where
  toFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
  invFun w := (fun i ↦ w ⟨i.val, by omega⟩, fun j ↦ w ⟨n + j.val, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have h : ¬ n + j.val < n := by omega
      simp [h]
  right_inv w := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp only
      omega

private lemma wordWeight_prefixBlockEquiv {k : ℕ} (p : Fin k → ℝ) {n m : ℕ}
    (u : Fin n → Fin k) (v : Fin m → Fin k) :
    wordWeight p (prefixBlockEquiv n m (u, v)) = wordWeight p u * wordWeight p v := by
  simp only [wordWeight_def]
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [prefixBlockEquiv, i.isLt]
  · apply Finset.prod_congr rfl
    intro j _
    have h : ¬ n + j.val < n := by omega
    simp [prefixBlockEquiv, h]

lemma bernoulliMeasure_prefix_and_block {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {n m : ℕ} (S : Finset (Fin n → Fin k)) (T : Finset (Fin m → Fin k)) :
    bernoulliMeasure p
        ({x | (fun i : Fin n ↦ x i) ∈ S} ∩ {x | (fun j : Fin m ↦ x (n + j)) ∈ T}) =
      bernoulliMeasure p {x | (fun i : Fin n ↦ x i) ∈ S} *
        ENNReal.ofReal (∑ v ∈ T, wordWeight p v) := by
  let ST : Finset (Fin (n + m) → Fin k) := (S ×ˢ T).map (prefixBlockEquiv n m).toEmbedding
  have hset : ({x : ℕ → Fin k | (fun i : Fin n ↦ x i) ∈ S} ∩
      {x : ℕ → Fin k | (fun j : Fin m ↦ x (n + j)) ∈ T}) =
      {x : ℕ → Fin k | (fun i : Fin (n + m) ↦ x i) ∈ ST} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ST, Finset.mem_map, Finset.mem_product,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨hxS, hxT⟩
      refine ⟨(fun i : Fin n ↦ x i, fun j : Fin m ↦ x (n + j)), ⟨hxS, hxT⟩, ?_⟩
      funext i
      dsimp only [prefixBlockEquiv, Equiv.coe_fn_mk]
      split_ifs with h
      · rfl
      · congr 1; omega
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
      have hu' : (fun i : Fin n ↦ x i) = u := by
        funext i
        have h := congrFun hEq ⟨i.val, by omega⟩
        simpa [prefixBlockEquiv, i.isLt] using h.symm
      have hv' : (fun j : Fin m ↦ x (n + j)) = v := by
        funext j
        have h := congrFun hEq ⟨n + j.val, by omega⟩
        have hnot : ¬ n + j.val < n := by omega
        simpa [prefixBlockEquiv, hnot] using h.symm
      exact ⟨hu' ▸ hu, hv' ▸ hv⟩
  rw [hset, bernoulliMeasure_prefix_eq_sum hp ST, bernoulliMeasure_prefix_eq_sum hp S,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg hp w)]
  congr 1
  simp only [ST, Finset.sum_map, Equiv.toEmbedding_apply]
  rw [Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact wordWeight_prefixBlockEquiv p u v

/-! ### Lemma 2: First-row disappearance via stopped supermartingale -/

private lemma firstRowCount_le_length {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) :
    firstRowCount ℓ w ≤ w.length := by
  rw [firstRowCount_def, ← rowCount_def]
  exact rowCount_le_length 0 ℓ w

private def stoppedCount {k : ℕ} (q M : ℕ) (ℓ : Fin k) : (n : ℕ) → (Fin n → Fin k) → ℕ
  | 0, w => firstRowCount ℓ (List.ofFn w)
  | n + 1, w =>
    if n < q then firstRowCount ℓ (List.ofFn w)
    else
      let prev := stoppedCount q M ℓ n (fun i : Fin n ↦ w i.castSucc)
      if prev = 0 ∨ prev = M then prev else firstRowCount ℓ (List.ofFn w)

private lemma stoppedCount_at_q {k : ℕ} (q M : ℕ) (ℓ : Fin k) (w : Fin q → Fin k) :
    stoppedCount q M ℓ q w = firstRowCount ℓ (List.ofFn w) := by
  cases q with
  | zero => rfl
  | succ q' => simp [stoppedCount]

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (w : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc (α := fun _ ↦ α) w a) = List.ofFn w ++ [a] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · simp [Fin.snoc, h]
    · have heq : i = n := by
        simp only [List.length_ofFn] at hi
        omega
      subst heq
      simp [Fin.snoc]

private lemma stoppedCount_snoc {k : ℕ} {q M n : ℕ} (hqn : q ≤ n) (ℓ : Fin k)
    (w : Fin n → Fin k) (a : Fin k) :
    stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) =
      if stoppedCount q M ℓ n w = 0 ∨ stoppedCount q M ℓ n w = M then
        stoppedCount q M ℓ n w
      else
        firstRowCount ℓ (List.ofFn w ++ [a]) := by
  have hnot : ¬ n < q := not_lt.mpr hqn
  have hcast : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ Fin k) w a i.castSucc) = w := by
    funext i; simp
  simp only [stoppedCount, hnot, ↓reduceIte, hcast, list_ofFn_snoc]

private lemma stoppedCount_le_and_eq {k : ℕ} {q M : ℕ} (hqM : q < M) (ℓ : Fin k) :
    ∀ n ≥ q, ∀ w : Fin n → Fin k,
      stoppedCount q M ℓ n w ≤ M ∧
        (0 < stoppedCount q M ℓ n w → stoppedCount q M ℓ n w < M →
          stoppedCount q M ℓ n w = firstRowCount ℓ (List.ofFn w)) := by
  intro n hqn
  induction n, hqn using Nat.le_induction with
  | base =>
    intro w
    rw [stoppedCount_at_q]
    have hle : firstRowCount ℓ (List.ofFn w) ≤ q := by
      simpa using firstRowCount_le_length ℓ (List.ofFn w)
    exact ⟨le_trans hle hqM.le, fun _ _ ↦ rfl⟩
  | succ n hqn ih =>
    intro w
    have hw_eq : w = Fin.snoc (α := fun _ ↦ Fin k) (fun i : Fin n ↦ w i.castSucc)
        (w (Fin.last n)) := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [hw_eq, stoppedCount_snoc hqn]
    set w0 : Fin n → Fin k := fun i ↦ w i.castSucc
    set a : Fin k := w (Fin.last n)
    set prev := stoppedCount q M ℓ n w0
    have ⟨hprev_le, hprev_eq⟩ := ih w0
    split_ifs with hstop
    · refine ⟨?_, fun hpos hlt ↦ ?_⟩
      · rcases hstop with h0 | hM <;> omega
      · rcases hstop with h0 | hM <;> omega
    · push Not at hstop
      have hpos : 0 < prev := Nat.pos_of_ne_zero hstop.1
      have hlt : prev < M := lt_of_le_of_ne hprev_le hstop.2
      have heq : prev = firstRowCount ℓ (List.ofFn w0) := hprev_eq hpos hlt
      have hpos' : 0 < firstRowCount ℓ (List.ofFn w0) := heq ▸ hpos
      have hstep_le :
          firstRowCount ℓ (List.ofFn w0 ++ [a]) ≤ firstRowCount ℓ (List.ofFn w0) + 1 := by
        rcases lt_trichotomy a ℓ with hlt_a | rfl | hgt_a
        · by_cases hlo : prevMax ℓ ((rskP (List.ofFn w0)).getD 0 []) ≤ a
          · rw [firstRowCount_append_singleton_of_mem_Ico hpos' hlo hlt_a]; omega
          · rw [firstRowCount_append_singleton_of_lt_or_gt hpos' (Or.inr (not_le.mp hlo))]; omega
        · rw [firstRowCount_append_singleton_of_eq hpos']
        · rw [firstRowCount_append_singleton_of_lt_or_gt hpos' (Or.inl hgt_a)]; omega
      refine ⟨by omega, fun _ _ ↦ by rw [list_ofFn_snoc]⟩

private lemma stoppedCount_eq_firstRowCount_of_in_range {k : ℕ} {q M : ℕ} (hqM : q < M)
    (ℓ : Fin k) (x : ℕ → Fin k) :
    ∀ n ≥ q, (∀ j ∈ Finset.Icc q n, 0 < firstRowCount ℓ (initSeg x j)) →
      stoppedCount q M ℓ n (fun i : Fin n ↦ x i) ≠ M →
      ∀ j ∈ Finset.Icc q n, firstRowCount ℓ (initSeg x j) < M := by
  intro n hqn
  induction n, hqn using Nat.le_induction with
  | base =>
    intro _ _ j hj
    have hjq : j = q := by
      have := Finset.mem_Icc.mp hj
      omega
    have hle : firstRowCount ℓ (initSeg x j) ≤ j := by
      simpa using firstRowCount_le_length ℓ (initSeg x j)
    omega
  | succ n hqn ih =>
    intro hpos hneM
    have hsnoc : (fun i : Fin (n + 1) ↦ x i) =
        Fin.snoc (α := fun _ ↦ Fin k) (fun i : Fin n ↦ x i) (x n) := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [hsnoc, stoppedCount_snoc hqn] at hneM
    have hprev_neM : stoppedCount q M ℓ n (fun i : Fin n ↦ x i) ≠ M := by
      intro hM
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hM) h)] at hneM
      exact hneM hM
    have hlt_prev := ih (fun j hj ↦ hpos j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)) hprev_neM
    have hprev_pos : 0 < stoppedCount q M ℓ n (fun i : Fin n ↦ x i) := by
      by_contra h0
      have h0' : stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = 0 := by omega
      have hzero_exists : ∀ m ≥ q, stoppedCount q M ℓ m (fun i : Fin m ↦ x i) = 0 →
          ∃ j ∈ Finset.Icc q m, firstRowCount ℓ (initSeg x j) = 0 := by
        intro m hqm
        induction m, hqm using Nat.le_induction with
        | base =>
          intro hz
          refine ⟨q, Finset.left_mem_Icc.mpr le_rfl, ?_⟩
          simpa [stoppedCount_at_q, initSeg_def] using hz
        | succ m hqm ihm =>
          intro hz
          have hs : (fun i : Fin (m + 1) ↦ x i) =
              Fin.snoc (α := fun _ ↦ Fin k) (fun i : Fin m ↦ x i) (x m) := by
            funext i; cases i using Fin.lastCases <;> simp
          rw [hs, stoppedCount_snoc hqm] at hz
          split_ifs at hz with hst
          · rcases hst with hst0 | hstM
            · rcases ihm hst0 with ⟨j, hj, hfz⟩
              exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
                Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩, hfz⟩
            · omega
          · refine ⟨m + 1, Finset.right_mem_Icc.mpr (Nat.le_succ_of_le hqm), ?_⟩
            simpa [initSeg_succ, initSeg_def] using hz
      rcases hzero_exists n hqn h0' with ⟨j, hj, hfz⟩
      have hjp := hpos j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
      omega
    have hprev_lt : stoppedCount q M ℓ n (fun i : Fin n ↦ x i) < M :=
      lt_of_le_of_ne ((stoppedCount_le_and_eq hqM ℓ n hqn _).1) hprev_neM
    have hnot_stop : ¬ (stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = 0 ∨
        stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_stop)] at hneM
    have hle_next : firstRowCount ℓ (List.ofFn (fun i : Fin n ↦ x i) ++ [x n]) ≤ M := by
      have h := (stoppedCount_le_and_eq hqM ℓ (n + 1) (Nat.le_succ_of_le hqn)
        (fun i : Fin (n + 1) ↦ x i)).1
      rw [hsnoc, stoppedCount_snoc hqn, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnot_stop)] at h
      exact h
    intro j hj
    rcases (Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) with
      hjn | rfl
    · exact hlt_prev j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_of_lt_succ hjn⟩)
    · have hEq : initSeg x (n + 1) = List.ofFn (fun i : Fin n ↦ x i) ++ [x n] := by
        rw [initSeg_succ, initSeg_def]
      rw [hEq]
      omega

private lemma stoppedCount_supermartingale_step {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) {q M n : ℕ} (hqM : q < M) (hqn : q ≤ n)
    (w : Fin n → Fin k) :
    ∑ a : Fin k, p a * (stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ) ≤
      (stoppedCount q M ℓ n w : ℝ) := by
  set prev := stoppedCount q M ℓ n w
  by_cases hstop : prev = 0 ∨ prev = M
  · have hconst : ∀ a : Fin k,
        stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) = prev := fun a ↦ by
      rw [stoppedCount_snoc hqn, ite_eq_left_iff.mpr (fun h ↦ absurd hstop h)]
    simp_rw [hconst, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    exact le_rfl
  · push Not at hstop
    have ⟨hleM, heq_fc⟩ := stoppedCount_le_and_eq hqM ℓ n hqn w
    have hpos : 0 < prev := Nat.pos_of_ne_zero hstop.1
    have hltM : prev < M := lt_of_le_of_ne hleM hstop.2
    have hprev_eq : prev = firstRowCount ℓ (List.ofFn w) := heq_fc hpos hltM
    have hfc_pos : 0 < firstRowCount ℓ (List.ofFn w) := hprev_eq ▸ hpos
    set row := (rskP (List.ofFn w)).getD 0 []
    have hdiff : ∑ a : Fin k,
        p a * ((stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ) - prev) ≤
        0 := by
      have hterm : ∀ a : Fin k,
          p a * ((stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ) - prev) =
            (if a = ℓ then p a else 0) -
              (if prevMax ℓ row ≤ a ∧ a < ℓ then p a else 0) := by
        intro a
        have hnot_s : ¬ (prev = 0 ∨ prev = M) := by omega
        rw [stoppedCount_snoc hqn, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_s)]
        rcases lt_trichotomy a ℓ with hal | rfl | hla
        · by_cases hlo : prevMax ℓ row ≤ a
          · rw [firstRowCount_append_singleton_of_mem_Ico hfc_pos hlo hal]
            have hne : a ≠ ℓ := ne_of_lt hal
            have hcast : ((firstRowCount ℓ (List.ofFn w) - 1 : ℕ) : ℝ) =
                (prev : ℝ) - 1 := by
              rw [Nat.cast_sub hfc_pos, ← hprev_eq, Nat.cast_one]
            rw [hcast]
            simp only [hne, hlo, hal, and_self, ↓reduceIte]
            ring
          · rw [firstRowCount_append_singleton_of_lt_or_gt hfc_pos (Or.inr (not_le.mp hlo))]
            have hne : a ≠ ℓ := ne_of_lt hal
            rw [← hprev_eq]
            simp [hne, hlo]
        · rw [firstRowCount_append_singleton_of_eq hfc_pos, Nat.cast_add, Nat.cast_one,
            ← hprev_eq]
          simp only [↓reduceIte, lt_irrefl, and_false, sub_zero]
          ring
        · rw [firstRowCount_append_singleton_of_lt_or_gt hfc_pos (Or.inl hla)]
          have hne : a ≠ ℓ := ne_of_gt hla
          have hnot : ¬ (prevMax ℓ row ≤ a ∧ a < ℓ) := fun h ↦ not_lt_of_gt hla h.2
          rw [← hprev_eq]
          simp [hne, hnot]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      set pred : Fin k := ⟨ℓ.val - 1, by omega⟩
      have hpred_mem : prevMax ℓ row ≤ pred ∧ pred < ℓ :=
        ⟨prevMax_le_pred hℓ row, Fin.lt_def.mpr (show ℓ.val - 1 < ℓ.val by omega)⟩
      have hle_sum : p pred ≤ ∑ a : Fin k, if prevMax ℓ row ≤ a ∧ a < ℓ then p a else 0 := by
        calc
          p pred = (if prevMax ℓ row ≤ pred ∧ pred < ℓ then p pred else 0) := by
            simp [hpred_mem]
          _ ≤ ∑ a : Fin k, if prevMax ℓ row ≤ a ∧ a < ℓ then p a else 0 :=
            Finset.single_le_sum
              (f := fun a : Fin k ↦ if prevMax ℓ row ≤ a ∧ a < ℓ then p a else 0)
              (fun a _ ↦ by split_ifs <;> linarith [hp.nonneg a])
              (Finset.mem_univ pred)
      have hanti : p ℓ ≤ p pred := hp.antitone (Fin.le_def.mpr (show ℓ.val - 1 ≤ ℓ.val by omega))
      linarith
    have hlin : ∑ a : Fin k,
        p a * ((stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ) - prev) =
        (∑ a : Fin k,
          p a * (stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ)) - prev := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    linarith

private lemma stoppedCount_expectation_le {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) {q M : ℕ} (hqM : q < M) :
    ∀ n ≥ q,
      ∑ w : Fin n → Fin k, wordWeight p w * (stoppedCount q M ℓ n w : ℝ) ≤ (q : ℝ) := by
  intro n hqn
  induction n, hqn using Nat.le_induction with
  | base =>
    calc
      ∑ w : Fin q → Fin k, wordWeight p w * (stoppedCount q M ℓ q w : ℝ)
          ≤ ∑ w : Fin q → Fin k, wordWeight p w * (q : ℝ) := by
            apply Finset.sum_le_sum
            intro w _
            apply mul_le_mul_of_nonneg_left _ (wordWeight_nonneg hp w)
            rw [stoppedCount_at_q]
            exact_mod_cast (by simpa using firstRowCount_le_length ℓ (List.ofFn w) :
              firstRowCount ℓ (List.ofFn w) ≤ q)
      _ = (q : ℝ) := by
            rw [← Finset.sum_mul, sum_wordWeight_eq_one hp q, one_mul]
  | succ n hqn ih =>
    let e : ((Fin n → Fin k) × Fin k) ≃ (Fin (n + 1) → Fin k) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin k) p.1 p.2
        invFun := fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last n))
        left_inv := fun ⟨w, a⟩ ↦ by
          apply Prod.ext
          · funext i; simp
          · simp
        right_inv := fun w ↦ by
          funext i
          cases i using Fin.lastCases <;> simp }
    have hsplit : ∑ w : Fin (n + 1) → Fin k,
        wordWeight p w * (stoppedCount q M ℓ (n + 1) w : ℝ) =
        ∑ w : Fin n → Fin k, wordWeight p w *
          ∑ a : Fin k,
            p a * (stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [e, Equiv.coe_fn_mk, wordWeight_snoc]
      ring
    rw [hsplit]
    calc
      ∑ w : Fin n → Fin k, wordWeight p w *
          ∑ a : Fin k, p a * (stoppedCount q M ℓ (n + 1) (Fin.snoc (α := fun _ ↦ Fin k) w a) : ℝ)
          ≤ ∑ w : Fin n → Fin k, wordWeight p w * (stoppedCount q M ℓ n w : ℝ) := by
            apply Finset.sum_le_sum
            intro w _
            exact mul_le_mul_of_nonneg_left
              (stoppedCount_supermartingale_step hp hℓ hqM hqn w)
              (wordWeight_nonneg hp w)
      _ ≤ (q : ℝ) := ih

/-- **Lemma 2** (Section 4.2): For a monotone probability vector `p` on `Fin k`,
every letter `ℓ` with `0 < ℓ.val`, and every starting index `q : ℕ`, almost surely there exists
`N ≥ q` such that `ℓ` disappears from the first row of `P([x]_N)`. -/
theorem ae_exists_firstRowCount_eq_zero {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (q : ℕ) :
    ∀ᵐ x ∂bernoulliMeasure p, ∃ N ≥ q, firstRowCount ℓ (initSeg x N) = 0 := by
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulliMeasure hp
  rw [ae_iff]
  set Bad : Set (ℕ → Fin k) := {x | ¬ ∃ N ≥ q, firstRowCount ℓ (initSeg x N) = 0}
  have hle_div : ∀ M : ℕ, q < M → bernoulliMeasure p Bad ≤ ENNReal.ofReal ((q : ℝ) / (M : ℝ)) := by
    intro M hqM
    let A : ℕ → Set (ℕ → Fin k) := fun n ↦
      {x | ∀ j ∈ Finset.Icc q n, 0 < firstRowCount ℓ (initSeg x j) ∧
        firstRowCount ℓ (initSeg x j) < M}
    set pred : Fin k := ⟨ℓ.val - 1, by omega⟩
    let r : ℝ := 1 - (p pred) ^ M
    have hr0 : 0 ≤ r := by
      have hp1 : p pred ≤ 1 := hp.le_one pred
      have : (p pred) ^ M ≤ 1 := pow_le_one₀ (hp.nonneg pred) hp1
      linarith
    have hr1 : r < 1 := by
      have hpos : 0 < (p pred) ^ M := pow_pos (hp.pos pred) M
      linarith
    have hA_step : ∀ n ≥ q,
        bernoulliMeasure p (A (n + M)) ≤ bernoulliMeasure p (A n) * ENNReal.ofReal r := by
      intro n hqn
      let S : Finset (Fin n → Fin k) :=
        Finset.univ.filter fun w ↦
          ∀ j (hj : j ∈ Finset.Icc q n),
            0 < firstRowCount ℓ (List.ofFn (fun i : Fin j ↦ w ⟨i.val,
              lt_of_lt_of_le i.isLt (Finset.mem_Icc.mp hj).2⟩)) ∧
            firstRowCount ℓ (List.ofFn (fun i : Fin j ↦ w ⟨i.val,
              lt_of_lt_of_le i.isLt (Finset.mem_Icc.mp hj).2⟩)) < M
      have hAn_eq : A n = {x | (fun i : Fin n ↦ x i) ∈ S} := by
        ext x
        simp only [A, S, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          initSeg_def]
      let T : Finset (Fin M → Fin k) := Finset.univ.erase (fun _ ↦ pred)
      have hsub : A (n + M) ⊆
          {x | (fun i : Fin n ↦ x i) ∈ S} ∩ {x | (fun j : Fin M ↦ x (n + j)) ∈ T} := by
        intro x hx
        refine ⟨?_, ?_⟩
        · rw [← hAn_eq]
          intro j hj
          exact hx j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            le_trans (Finset.mem_Icc.mp hj).2 (Nat.le_add_right n M)⟩)
        · simp only [Set.mem_ofPred_eq, T, Finset.mem_erase, Finset.mem_univ, and_true]
          intro hconst
          have hdec : ∀ m ≤ M,
              firstRowCount ℓ (initSeg x (n + m)) + m = firstRowCount ℓ (initSeg x n) := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              have hm' : m ≤ M := Nat.le_of_succ_le hm
              have hpos_m : 0 < firstRowCount ℓ (initSeg x (n + m)) :=
                (hx (n + m) (Finset.mem_Icc.mpr ⟨le_trans hqn (Nat.le_add_right n m),
                  Nat.add_le_add_left hm' n⟩)).1
              have hx_eq : x (n + m) = pred := congrFun hconst ⟨m, hm⟩
              have hstep : firstRowCount ℓ (initSeg x (n + (m + 1))) =
                  firstRowCount ℓ (initSeg x (n + m)) - 1 := by
                rw [show n + (m + 1) = (n + m) + 1 by omega, initSeg_succ, hx_eq]
                exact firstRowCount_append_singleton_of_mem_Ico hpos_m
                  (prevMax_le_pred hℓ _) (Fin.lt_def.mpr (show ℓ.val - 1 < ℓ.val by omega))
              have := ih hm'
              omega
          have hM_eq := hdec M le_rfl
          have hlt_n := (hx n (Finset.mem_Icc.mpr ⟨hqn, Nat.le_add_right n M⟩)).2
          omega
      have hsumT : ∑ v ∈ T, wordWeight p v = r := by
        have h1 := sum_wordWeight_eq_one hp M
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin M ↦ pred))] at h1
        have hw_pred : wordWeight p (fun _ : Fin M ↦ pred) = (p pred) ^ M := by
          simp [wordWeight_def]
        linarith
      calc
        bernoulliMeasure p (A (n + M))
            ≤ bernoulliMeasure p ({x | (fun i : Fin n ↦ x i) ∈ S} ∩
                {x | (fun j : Fin M ↦ x (n + j)) ∈ T}) := measure_mono hsub
        _ = bernoulliMeasure p (A n) * ENNReal.ofReal r := by
              rw [bernoulliMeasure_prefix_and_block hp S T, ← hAn_eq, hsumT]
    have hA_pow : ∀ t : ℕ, bernoulliMeasure p (A (q + t * M)) ≤ ENNReal.ofReal (r ^ t) := by
      intro t
      induction t with
      | zero =>
        simp only [zero_mul, add_zero, pow_zero, ENNReal.ofReal_one]
        exact prob_le_one
      | succ t ih =>
        calc
          bernoulliMeasure p (A (q + (t + 1) * M))
              = bernoulliMeasure p (A ((q + t * M) + M)) := by
                  congr 2; ring
          _ ≤ bernoulliMeasure p (A (q + t * M)) * ENNReal.ofReal r :=
                hA_step (q + t * M) (Nat.le_add_right q _)
          _ ≤ ENNReal.ofReal (r ^ t) * ENNReal.ofReal r :=
                mul_le_mul' ih le_rfl
          _ = ENNReal.ofReal (r ^ (t + 1)) := by
                rw [← ENNReal.ofReal_mul (pow_nonneg hr0 t), pow_succ]
    have hHit_le : ∀ n ≥ q,
        bernoulliMeasure p {x | stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M} ≤
          ENNReal.ofReal ((q : ℝ) / (M : ℝ)) := by
      intro n hqn
      let S : Finset (Fin n → Fin k) :=
        Finset.univ.filter fun w ↦ stoppedCount q M ℓ n w = M
      have hEq : {x : ℕ → Fin k | stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M} =
          {x | (fun i : Fin n ↦ x i) ∈ S} := by
        ext x; simp [S]
      rw [hEq, bernoulliMeasure_prefix_eq_sum hp S]
      apply ENNReal.ofReal_le_ofReal
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [le_div_iff₀ hM_pos]
      calc
        (∑ w ∈ S, wordWeight p w) * (M : ℝ)
            = ∑ w ∈ S, wordWeight p w * (stoppedCount q M ℓ n w : ℝ) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro w hw
                rw [(Finset.mem_filter.mp hw).2]
        _ ≤ ∑ w : Fin n → Fin k, wordWeight p w * (stoppedCount q M ℓ n w : ℝ) := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro w
              exact mul_nonneg (wordWeight_nonneg hp w) (Nat.cast_nonneg _)
        _ ≤ (q : ℝ) := stoppedCount_expectation_le hp hℓ hqM n hqn
    have hBad_t : ∀ t : ℕ,
        bernoulliMeasure p Bad ≤
          ENNReal.ofReal (r ^ t) + ENNReal.ofReal ((q : ℝ) / (M : ℝ)) := by
      intro t
      set n := q + t * M
      have hsub : Bad ⊆ A n ∪ {x | stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M} := by
        intro x hx
        by_cases hM : stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M
        · exact Or.inr hM
        · left
          have hpos : ∀ j ∈ Finset.Icc q n, 0 < firstRowCount ℓ (initSeg x j) := by
            intro j hj
            have hne : firstRowCount ℓ (initSeg x j) ≠ 0 := by
              intro h0
              exact hx ⟨j, (Finset.mem_Icc.mp hj).1, h0⟩
            exact Nat.pos_of_ne_zero hne
          have hlt := stoppedCount_eq_firstRowCount_of_in_range hqM ℓ x n
            (Nat.le_add_right q _) hpos hM
          exact fun j hj ↦ ⟨hpos j hj, hlt j hj⟩
      calc
        bernoulliMeasure p Bad
            ≤ bernoulliMeasure p (A n ∪ {x | stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M}) :=
              measure_mono hsub
        _ ≤ bernoulliMeasure p (A n) +
              bernoulliMeasure p {x | stoppedCount q M ℓ n (fun i : Fin n ↦ x i) = M} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (r ^ t) + ENNReal.ofReal ((q : ℝ) / (M : ℝ)) :=
            add_le_add (hA_pow t) (hHit_le n (Nat.le_add_right q _))
    have htend : Tendsto (fun t : ℕ ↦ ENNReal.ofReal (r ^ t) + ENNReal.ofReal ((q : ℝ) / (M : ℝ)))
        atTop (nhds (ENNReal.ofReal 0 + ENNReal.ofReal ((q : ℝ) / (M : ℝ)))) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    rw [ENNReal.ofReal_zero, zero_add] at htend
    exact ge_of_tendsto' htend hBad_t
  have hBad_zero : bernoulliMeasure p Bad ≤ 0 := by
    have htend : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((q : ℝ) / (M : ℝ)))
        atTop (nhds (ENNReal.ofReal 0)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using (tendsto_const_nhds (x := (q : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    rw [ENNReal.ofReal_zero] at htend
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨q + 1, fun M hM ↦ hle_div M (by omega)⟩)
  exact le_antisymm hBad_zero bot_le

/-! ### Bumped sequences and row-drop identities -/

private def row0After {α : Type*} [LinearOrder α] : List α → List α → List α
  | row0, [] => row0
  | row0, a :: rest => row0After (TauCeti.rowBump a row0).1 rest

private lemma row0After_append_singleton {α : Type*} [LinearOrder α] (row0 u : List α) (a : α) :
    row0After row0 (u ++ [a]) = (TauCeti.rowBump a (row0After row0 u)).1 := by
  induction u generalizing row0 with
  | nil => rfl
  | cons b u ih => exact ih (TauCeti.rowBump b row0).1

private lemma row0After_nil_eq_headD_rskP {α : Type*} [LinearOrder α] (w : List α) :
    row0After [] w = (rskP w).headD [] := by
  induction w using List.reverseRecOn with
  | nil => simp [row0After]
  | append_singleton u a ih =>
    rw [row0After_append_singleton, ih, rskP_append_singleton, TauCeti.headD_rowInsert]

private def bumpOnceAux {α : Type*} [LinearOrder α] : List α → List α → List α
  | _, [] => []
  | row0, a :: rest =>
    let b := TauCeti.rowBump a row0
    match b.2 with
    | none => bumpOnceAux b.1 rest
    | some y => y :: bumpOnceAux b.1 rest

private lemma bumpOnceAux_append_singleton {α : Type*} [LinearOrder α] (row0 u : List α) (a : α) :
    bumpOnceAux row0 (u ++ [a]) =
      bumpOnceAux row0 u ++ (TauCeti.rowBump a (row0After row0 u)).2.toList := by
  induction u generalizing row0 with
  | nil =>
    simp only [List.nil_append, bumpOnceAux, row0After]
    cases (TauCeti.rowBump a row0).2 <;> rfl
  | cons b u ih =>
    simp only [List.cons_append, bumpOnceAux, row0After]
    cases (TauCeti.rowBump b row0).2 with
    | none => exact ih (TauCeti.rowBump b row0).1
    | some y => simp [ih (TauCeti.rowBump b row0).1]

/-- The sequence of letters bumped out of row `0` during left-to-right RSK insertion of `w`. -/
def bumpOnce {α : Type*} [LinearOrder α] (w : List α) : List α :=
  bumpOnceAux [] w

@[simp]
lemma bumpOnce_nil {α : Type*} [LinearOrder α] : bumpOnce ([] : List α) = [] := by rfl

lemma bumpOnce_append_singleton {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    bumpOnce (w ++ [a]) = bumpOnce w ++ (TauCeti.rowBump a ((rskP w).headD [])).2.toList := by
  simp only [bumpOnce, bumpOnceAux_append_singleton, row0After_nil_eq_headD_rskP]

lemma rskP_bumpOnce {α : Type*} [LinearOrder α] (w : List α) :
    rskP (bumpOnce w) = (rskP w).tail := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [bumpOnce_append_singleton, rskP_append_singleton]
    cases hp : rskP u with
    | nil =>
      simp only [List.headD_nil, TauCeti.rowBump_nil, Option.toList, List.append_nil, ih, hp,
        List.tail_nil, TauCeti.rowInsert_nil]
      rfl
    | cons row rows =>
      simp only [List.headD_cons]
      cases hb : (TauCeti.rowBump a row).2 with
      | none =>
        rw [Option.toList, List.append_nil, TauCeti.rowInsert_cons_of_eq_none rows hb]
        simpa [hp] using ih
      | some y =>
        rw [Option.toList, rskP_append_singleton, TauCeti.rowInsert_cons_of_eq_some rows hb]
        simpa [hp] using congrArg (TauCeti.rowInsert y) ih

/-- The stream of letters bumped into row `r` (0-indexed) during left-to-right RSK insertion of
`w`: `bumpedWords 0 w = w` and `bumpedWords (r + 1) w = bumpOnce (bumpedWords r w)`. -/
def bumpedWords {α : Type*} [LinearOrder α] : ℕ → List α → List α
  | 0, w => w
  | r + 1, w => bumpOnce (bumpedWords r w)

@[simp]
lemma bumpedWords_zero {α : Type*} [LinearOrder α] (w : List α) : bumpedWords 0 w = w := by rfl

@[simp]
lemma bumpedWords_succ {α : Type*} [LinearOrder α] (r : ℕ) (w : List α) :
    bumpedWords (r + 1) w = bumpOnce (bumpedWords r w) := by rfl

@[simp]
lemma bumpedWords_nil {α : Type*} [LinearOrder α] (r : ℕ) :
    bumpedWords r ([] : List α) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => simp [ih]

/-- Fundamental row-drop identity: the RSK insertion tableau of the `r`-times bumped word
`bumpedWords r w` is `(rskP w).drop r`. -/
theorem rskP_bumpedWords {α : Type*} [LinearOrder α] (r : ℕ) (w : List α) :
    rskP (bumpedWords r w) = (rskP w).drop r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [bumpedWords_succ, rskP_bumpOnce, ih, List.tail_drop]

lemma rowCount_eq_firstRowCount_bumpedWords {α : Type*} [LinearOrder α] (r : ℕ) (ℓ : α)
    (w : List α) : rowCount r ℓ w = firstRowCount ℓ (bumpedWords r w) := by
  rw [rowCount_def, firstRowCount_def, rskP_bumpedWords]
  have hget : ∀ (L : List (List α)) (r : ℕ), (L.drop r).getD 0 [] = L.getD r [] := by
    intro L r
    induction r generalizing L with
    | zero => simp
    | succ r ih =>
      cases L with
      | nil => simp
      | cons hd tl => exact ih tl
  rw [hget]

lemma count_bumpedWords_add_sum_rowCount {α : Type*} [LinearOrder α] (r : ℕ) (ℓ : α)
    (w : List α) :
    (bumpedWords r w).count ℓ + ∑ j ∈ Finset.range r, rowCount j ℓ w = w.count ℓ := by
  have hperm := flatten_rskP_perm w
  have hperm_r := flatten_rskP_perm (bumpedWords r w)
  rw [← hperm.count_eq ℓ, ← hperm_r.count_eq ℓ, rskP_bumpedWords]
  have hsplit : (rskP w).flatten.count ℓ =
      ((rskP w).take r).flatten.count ℓ + ((rskP w).drop r).flatten.count ℓ := by
    conv_lhs => rw [← List.take_append_drop r (rskP w)]
    rw [List.flatten_append, List.count_append]
  rw [hsplit, add_comm]
  congr 1
  have htake : ∀ (L : List (List α)) (r : ℕ),
      ∑ j ∈ Finset.range r, (L.getD j []).count ℓ = (L.take r).flatten.count ℓ := by
    intro L r
    induction r generalizing L with
    | zero => simp
    | succ r ih =>
      cases L with
      | nil => simp
      | cons hd tl =>
        rw [Finset.sum_range_succ', List.take_succ_cons, List.flatten_cons, List.count_append]
        simpa [add_comm] using congrArg (fun n ↦ n + hd.count ℓ) (ih tl)
  simpa [rowCount_def] using htake (rskP w) r

lemma bumpedWords_append_singleton_step {α : Type*} [LinearOrder α] (r : ℕ) (w : List α) (a : α) :
    bumpedWords r (w ++ [a]) = bumpedWords r w ∨
      ∃ y, bumpedWords r (w ++ [a]) = bumpedWords r w ++ [y] := by
  induction r with
  | zero => exact Or.inr ⟨a, rfl⟩
  | succ r ih =>
    rcases ih with heq | ⟨y, hy⟩
    · left; simp [heq]
    · rw [bumpedWords_succ, bumpedWords_succ, hy, bumpOnce_append_singleton]
      cases (TauCeti.rowBump y ((rskP (bumpedWords r w)).headD [])).2 with
      | none => exact Or.inl (by simp)
      | some z => exact Or.inr ⟨z, rfl⟩

lemma length_bumpedWords_le {α : Type*} [LinearOrder α] (r : ℕ) (w : List α) :
    (bumpedWords r w).length ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rcases bumpedWords_append_singleton_step r u a with h | ⟨y, hy⟩
    · rw [h, List.length_append]; omega
    · rw [hy, List.length_append, List.length_append, List.length_singleton, List.length_singleton]
      omega

/-! ### Restriction to letters `≤ ℓ` -/

/-- Restriction of a word `w` to letters `≤ ℓ`. -/
def filterLe {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) : List α :=
  w.filter (fun z ↦ decide (z ≤ ℓ))

lemma filterLe_def {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) :
    filterLe ℓ w = w.filter (fun z ↦ decide (z ≤ ℓ)) := by rfl

@[simp]
lemma filterLe_nil {α : Type*} [LinearOrder α] (ℓ : α) : filterLe ℓ ([] : List α) = [] := by rfl

lemma filterLe_append_singleton {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) (a : α) :
    filterLe ℓ (w ++ [a]) = if a ≤ ℓ then filterLe ℓ w ++ [a] else filterLe ℓ w := by
  by_cases h : a ≤ ℓ <;> simp [filterLe_def, h]

private def filterRowsLe {α : Type*} [LinearOrder α] (ℓ : α) (rows : List (List α)) :
    List (List α) :=
  (rows.map (fun row ↦ row.filter (fun z ↦ decide (z ≤ ℓ)))).filter (fun row ↦ decide (row ≠ []))

private lemma filterRowsLe_cons_of_eq_nil {α : Type*} [LinearOrder α] {ℓ : α} {row : List α}
    (rows : List (List α)) (h : row.filter (fun z ↦ decide (z ≤ ℓ)) = []) :
    filterRowsLe ℓ (row :: rows) = filterRowsLe ℓ rows := by
  simp [filterRowsLe, h]

private lemma filterRowsLe_cons_of_ne_nil {α : Type*} [LinearOrder α] {ℓ : α} {row : List α}
    (rows : List (List α)) (h : row.filter (fun z ↦ decide (z ≤ ℓ)) ≠ []) :
    filterRowsLe ℓ (row :: rows) = row.filter (fun z ↦ decide (z ≤ ℓ)) :: filterRowsLe ℓ rows := by
  simp [filterRowsLe, h]

private lemma rowBump_filterLe_of_gt {α : Type*} [LinearOrder α] {ℓ a : α} (ha : ℓ < a)
    (row : List α) :
    (TauCeti.rowBump a row).1.filter (fun z ↦ decide (z ≤ ℓ)) =
      row.filter (fun z ↦ decide (z ≤ ℓ)) ∧
    ∀ y, (TauCeti.rowBump a row).2 = some y → ℓ < y := by
  induction row with
  | nil =>
    simp [TauCeti.rowBump_nil, not_le.mpr ha]
  | cons x xs ih =>
    rw [TauCeti.rowBump_cons]
    split_ifs with hax
    · have hlx : ℓ < x := lt_trans ha hax
      simp [not_le.mpr ha, not_le.mpr hlx, hlx]
    · simp only [List.filter_cons]
      exact ⟨by rw [ih.1], ih.2⟩

private lemma rowInsert_filterRowsLe_of_gt {α : Type*} [LinearOrder α] {ℓ a : α} (ha : ℓ < a)
    (rows : List (List α)) :
    filterRowsLe ℓ (TauCeti.rowInsert a rows) = filterRowsLe ℓ rows := by
  induction rows generalizing a with
  | nil =>
    simp [filterRowsLe, TauCeti.rowInsert_nil, not_le.mpr ha]
  | cons row rest ih =>
    have hb := rowBump_filterLe_of_gt ha row
    cases h2 : (TauCeti.rowBump a row).2 with
    | none =>
      rw [TauCeti.rowInsert_cons_of_eq_none rest h2]
      simp [filterRowsLe, hb.1]
    | some y =>
      rw [TauCeti.rowInsert_cons_of_eq_some rest h2]
      have hly : ℓ < y := hb.2 y h2
      have ih' := ih hly
      simp only [filterRowsLe, List.map_cons, List.filter_cons, hb.1]
      split_ifs
      · exact congrArg _ ih'
      · exact ih'

private lemma filterRowsLe_eq_nil_of_head_filter_nil {α : Type*} [LinearOrder α] {ℓ : α}
    {row : List α} {rows : List (List α)} (htab : (row :: rows).IsTableauRows)
    (hhead : row.filter (fun z ↦ decide (z ≤ ℓ)) = []) :
    filterRowsLe ℓ rows = [] := by
  have hall : ∀ r ∈ rows, r.filter (fun z ↦ decide (z ≤ ℓ)) = [] := by
    induction rows generalizing row with
    | nil => simp
    | cons r2 rest ih =>
      intro r hr
      have hcons := List.isTableauRows_cons.mp htab
      have hr2_nil : r2.filter (fun z ↦ decide (z ≤ ℓ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
        have hab := hcons.2.2.1
        have hj' : j < row.length := lt_of_lt_of_le hj hab.1
        have hlt : row[j]'hj' < r2[j]'hj := hab.2 j hj' hj
        have hgt : ℓ < row[j]'hj' := by
          have h := List.filter_eq_nil_iff.mp hhead (row[j]'hj') (List.getElem_mem hj')
          simpa using h
        simpa using lt_trans hgt hlt
      rcases List.mem_cons.mp hr with rfl | hrest
      · exact hr2_nil
      · exact ih hcons.2.2.2 hr2_nil r hrest
  simp only [filterRowsLe, List.filter_eq_nil_iff]
  intro x hx
  rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
  simp [hall r hr]

private lemma rowBump_filterLe_of_le {α : Type*} [LinearOrder α] {ℓ a : α} (ha : a ≤ ℓ)
    {row : List α} (hrow : row.SortedLE) :
    (TauCeti.rowBump a row).1.filter (fun z ↦ decide (z ≤ ℓ)) =
      (TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).1 ∧
    ((TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).2 = none →
        ∀ y, (TauCeti.rowBump a row).2 = some y → ℓ < y) ∧
    (∀ y, (TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).2 = some y →
        (TauCeti.rowBump a row).2 = some y) := by
  induction row with
  | nil =>
    simp [TauCeti.rowBump_nil, ha]
  | cons x xs ih =>
    by_cases hx : x ≤ ℓ
    · have hxs_sorted : xs.SortedLE :=
        List.sortedLE_iff_pairwise.mpr (List.pairwise_cons.mp hrow.pairwise).2
      rw [List.filter_cons, ite_eq_left_iff.mpr (fun h ↦ absurd (decide_eq_true hx) h),
        TauCeti.rowBump_cons, TauCeti.rowBump_cons]
      split_ifs with hax
      · simp [ha]
      · rcases ih hxs_sorted with ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        simp [hx, h1]
    · have hgt : ℓ < x := not_le.mp hx
      have hxs_nil : xs.filter (fun z ↦ decide (z ≤ ℓ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        have hxz : x ≤ z := (List.pairwise_cons.mp hrow.pairwise).1 z hz
        simpa using lt_of_lt_of_le hgt hxz
      have hdec_false : ¬ decide (x ≤ ℓ) = true := by simp [hx]
      rw [List.filter_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hdec_false),
        hxs_nil, TauCeti.rowBump_nil, TauCeti.rowBump_cons,
        ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_le_of_lt ha hgt) h)]
      simp [ha, hxs_nil, hgt]

private lemma rowInsert_filterRowsLe_of_le {α : Type*} [LinearOrder α] {ℓ a : α} (ha : a ≤ ℓ)
    {rows : List (List α)} (htab : rows.IsTableauRows) :
    filterRowsLe ℓ (TauCeti.rowInsert a rows) = TauCeti.rowInsert a (filterRowsLe ℓ rows) := by
  induction rows generalizing a with
  | nil =>
    simp [filterRowsLe, TauCeti.rowInsert_nil, ha]
  | cons row rest ih =>
    have hcons := List.isTableauRows_cons.mp htab
    rcases rowBump_filterLe_of_le ha hcons.2.1 with ⟨h1, h2, h3⟩
    by_cases hrf : row.filter (fun z ↦ decide (z ≤ ℓ)) = []
    · have hrest_nil := filterRowsLe_eq_nil_of_head_filter_nil htab hrf
      have hhead_res : (TauCeti.rowBump a row).1.filter (fun z ↦ decide (z ≤ ℓ)) = [a] := by
        rw [h1, hrf, TauCeti.rowBump_nil]
      have hhead_ne : (TauCeti.rowBump a row).1.filter (fun z ↦ decide (z ≤ ℓ)) ≠ [] := by
        rw [hhead_res]; simp
      have hLHS : filterRowsLe ℓ (TauCeti.rowInsert a (row :: rest)) = [[a]] := by
        cases hb : (TauCeti.rowBump a row).2 with
        | none =>
          rw [TauCeti.rowInsert_cons_of_eq_none rest hb,
            filterRowsLe_cons_of_ne_nil rest hhead_ne, hhead_res, hrest_nil]
        | some y =>
          have hly : ℓ < y := h2 (by simp [hrf, TauCeti.rowBump_nil]) y hb
          rw [TauCeti.rowInsert_cons_of_eq_some rest hb,
            filterRowsLe_cons_of_ne_nil _ hhead_ne, hhead_res,
            rowInsert_filterRowsLe_of_gt hly, hrest_nil]
      have hRHS : filterRowsLe ℓ (row :: rest) = [] := by
        rw [filterRowsLe_cons_of_eq_nil rest hrf, hrest_nil]
      rw [hLHS, hRHS, TauCeti.rowInsert_nil]
    · have hhead_ne : (TauCeti.rowBump a row).1.filter (fun z ↦ decide (z ≤ ℓ)) ≠ [] := by
        rw [h1]
        intro hnil
        have hlen := (TauCeti.rowBump_perm a (row.filter (fun z ↦ decide (z ≤ ℓ)))).length_eq
        rw [hnil, List.nil_append] at hlen
        have hopt :
            (TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).2.toList.length ≤ 1 := by
          cases (TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).2 <;> simp
        have hpos : 0 < (row.filter (fun z ↦ decide (z ≤ ℓ))).length :=
          List.length_pos_iff.mpr hrf
        simp only [List.length_cons] at hlen
        omega
      rw [filterRowsLe_cons_of_ne_nil rest hrf]
      cases hbf : (TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).2 with
      | none =>
        rw [TauCeti.rowInsert_cons_of_eq_none _ hbf]
        cases hb : (TauCeti.rowBump a row).2 with
        | none =>
          rw [TauCeti.rowInsert_cons_of_eq_none _ hb,
            filterRowsLe_cons_of_ne_nil _ hhead_ne, h1]
        | some y =>
          rw [TauCeti.rowInsert_cons_of_eq_some _ hb,
            filterRowsLe_cons_of_ne_nil _ hhead_ne, h1,
            rowInsert_filterRowsLe_of_gt (h2 hbf y hb) rest]
      | some y =>
        have hby := h3 y hbf
        have hy_le : y ≤ ℓ := by
          have hpair : TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ))) =
              ((TauCeti.rowBump a (row.filter (fun z ↦ decide (z ≤ ℓ)))).1, some y) :=
            Prod.ext rfl hbf
          rcases (TauCeti.rowBump_eq_some_iff a y _ _).mp hpair with ⟨before, after, heq, _, _, _⟩
          have hymem : y ∈ row.filter (fun z ↦ decide (z ≤ ℓ)) := by rw [heq]; simp
          exact of_decide_eq_true (List.mem_filter.mp hymem).2
        rw [TauCeti.rowInsert_cons_of_eq_some _ hby, TauCeti.rowInsert_cons_of_eq_some _ hbf,
          filterRowsLe_cons_of_ne_nil _ hhead_ne, h1, ih hy_le hcons.2.2.2]

/-- Commutation of RSK insertion with restricting a word to letters `≤ ℓ`. -/
theorem rskP_filterLe {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) :
    ((rskP w).map (fun row ↦ row.filter (fun z ↦ decide (z ≤ ℓ)))).filter
      (fun row ↦ decide (row ≠ [])) = rskP (filterLe ℓ w) := by
  change filterRowsLe ℓ (rskP w) = rskP (filterLe ℓ w)
  induction w using List.reverseRecOn with
  | nil => simp [filterRowsLe]
  | append_singleton u a ih =>
    rw [rskP_append_singleton, filterLe_append_singleton]
    split_ifs with ha
    · rw [rskP_append_singleton, rowInsert_filterRowsLe_of_le ha (isTableauRows_rskP u), ih]
    · rw [rowInsert_filterRowsLe_of_gt (not_le.mp ha), ih]

/-- Row-wise letter-restriction identity for RSK insertion tableaux. -/
theorem getD_rskP_filterLe {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) (r : ℕ) :
    ((rskP w).getD r []).filter (fun z ↦ decide (z ≤ ℓ)) =
      (rskP (filterLe ℓ w)).getD r [] := by
  rw [← rskP_filterLe ℓ w]
  change ((rskP w).getD r []).filter (fun z ↦ decide (z ≤ ℓ)) =
    (filterRowsLe ℓ (rskP w)).getD r []
  have htab := isTableauRows_rskP w
  generalize rskP w = rows at htab ⊢
  induction rows generalizing r with
  | nil => simp [filterRowsLe]
  | cons row rest ih =>
    have hcons := List.isTableauRows_cons.mp htab
    by_cases hrf : row.filter (fun z ↦ decide (z ≤ ℓ)) = []
    · have hrest_nil : filterRowsLe ℓ rest = [] :=
        filterRowsLe_eq_nil_of_head_filter_nil htab hrf
      rw [filterRowsLe_cons_of_eq_nil rest hrf, hrest_nil]
      cases r with
      | zero => simp [hrf]
      | succ r =>
        have hih := ih r hcons.2.2.2
        simpa [hrest_nil] using hih
    · rw [filterRowsLe_cons_of_ne_nil rest hrf]
      cases r with
      | zero => simp
      | succ r => exact ih r hcons.2.2.2

/-- For every letter `j ≤ ℓ`, restricting a word to letters `≤ ℓ` preserves the multiplicity of `j`
in every row `r` of its RSK insertion tableau. -/
theorem rowCount_filterLe {α : Type*} [LinearOrder α] {ℓ j : α} (hj : j ≤ ℓ) (r : ℕ)
    (w : List α) : rowCount r j (filterLe ℓ w) = rowCount r j w := by
  rw [rowCount_def, rowCount_def, ← getD_rskP_filterLe ℓ w r, List.count_filter]
  simp [hj]

end Papers.arxiv_2101_06080
