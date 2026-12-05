module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multipartite Container Profiles and Recursive `\Delta_v^x` Bounds

This module formalizes Subsection 5.1 (`Setup`) of Campos, Coulson, Serra, and Wötzel
(`arXiv:2108.06253`), defining the active edge-size profiles `\mathcal{U}`, codegree profiles
`\mathcal{V}(x)`, recursive codegree bounds `\Delta_v^x`, closed-form supremum identity, degree
corollaries, and large-codegree families `M_v^x(G)`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».topProfile`, `Papers.«arxiv-2108.06253».edgeProfiles`,
  `Papers.«arxiv-2108.06253».codegreeProfiles`, `Papers.«arxiv-2108.06253».minPosIndex`:
  active edge-size profiles `\mathcal{U}` and codegree profiles `\mathcal{V}(x)`.
* `Papers.«arxiv-2108.06253».deltaBound`, `Papers.«arxiv-2108.06253».deltaBound_sub_basisVec`,
  `Papers.«arxiv-2108.06253».deltaBound_eq_sup`,
  `Papers.«arxiv-2108.06253».deltaBound_basisVec_lt_last`,
  `Papers.«arxiv-2108.06253».deltaBound_basisVec_last`:
  recursive codegree bounds `\Delta_v^x`, closed-form supremum formula, and degree corollaries.
* `Papers.«arxiv-2108.06253».not_obs_delta_printed_exponents`:
  counterexample to the printed `v_i` exponents in Observation 5.2.
* `Papers.«arxiv-2108.06253».largeCodegreeSets`: large-codegree family `M_v^x(G)`.

## Source correspondence

* `main.tex:888-954` — Definitions 5.1 (`\label{dfn:Delta}`) & 5.3 (`\label{dfn:MDel}`),
  Observation 5.2 (`\label{obs:Delta}`), and Corollaries `(eq:Delta01)`–`(eq:Delta10)`.

## Formalization notes

In `arXiv:2108.06253` (`main.tex:928`, `\label{obs:Delta}`), the closed-form product displays
exponents `1 - v_i - z_i` and `r₀ - v_r - z_r`; on a `1`-partite `2`-bounded hypergraph on `Fin 4`
with `x = (2)` and `v = (1)`, those printed exponents evaluate to `1 / 4` whereas `\Delta_v^x = 1`
(`not_obs_delta_printed_exponents`). Replacing `v` by `x` in the exponents (`1 - x_i - z_i` and
`r₀ - x_r - z_r`) matches Definition 5.1 (`deltaBound_eq_sup`) and Corollaries `(eq:Delta01)` and
`(eq:Delta10)`.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Edge-size profiles, recursive `\Delta_v^x` bounds, and Observation 5.2 -/

/-- The top `(1, …, 1, r₀)` edge-size bound profile on `Fin r`. -/
def topProfile (r r₀ : ℕ) : Fin r → ℕ := fun i ↦ if i.val + 1 < r then 1 else r₀

lemma topProfile_def (r r₀ : ℕ) :
    topProfile r r₀ = fun i ↦ if i.val + 1 < r then 1 else r₀ := by rfl

@[simp] lemma topProfile_apply_of_lt {r r₀ : ℕ} {i : Fin r} (hi : i.val + 1 < r) :
    topProfile r r₀ i = 1 := by simp [topProfile, hi]

@[simp] lemma topProfile_apply_of_eq {r r₀ : ℕ} {i : Fin r} (hi : i.val + 1 = r) :
    topProfile r r₀ i = r₀ := by simp [topProfile, show ¬ (i.val + 1 < r) by omega]

/-- Standard basis profile `e_i` on `Fin r → ℕ`. -/
def basisVec {r : ℕ} (i : Fin r) : Fin r → ℕ := fun j ↦ if j = i then 1 else 0

lemma basisVec_def {r : ℕ} (i : Fin r) : basisVec i = fun j ↦ if j = i then 1 else 0 := by rfl

@[simp] lemma basisVec_self {r : ℕ} (i : Fin r) : basisVec i i = 1 := by simp [basisVec]

@[simp] lemma basisVec_ne {r : ℕ} {i j : Fin r} (h : j ≠ i) : basisVec i j = 0 := by
  simp [basisVec, h]

@[simp] lemma sum_basisVec {r : ℕ} (i : Fin r) : ∑ j : Fin r, basisVec i j = 1 := by
  simp [basisVec]

lemma basisVec_ne_zero {r : ℕ} (i : Fin r) : basisVec i ≠ 0 :=
  fun h ↦ by simpa using congrFun h i

/-- Part weight vector `w = (|V₁|, …, |V_{r-1}|, m)` (`main.tex:891`). -/
def partWeight {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (m : ℕ) (i : Fin r) : ℝ :=
  if i.val + 1 < r then (#(parts i) : ℝ) else (m : ℝ)

lemma partWeight_def {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (m : ℕ) (i : Fin r) :
    partWeight parts m i = if i.val + 1 < r then (#(parts i) : ℝ) else (m : ℝ) := by rfl

@[simp] lemma partWeight_of_lt {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (m : ℕ) {i : Fin r}
    (hi : i.val + 1 < r) : partWeight parts m i = (#(parts i) : ℝ) := by simp [partWeight, hi]

@[simp] lemma partWeight_of_eq {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (m : ℕ) {i : Fin r}
    (hi : i.val + 1 = r) : partWeight parts m i = (m : ℝ) := by
  simp [partWeight, show ¬ (i.val + 1 < r) by omega]

lemma partWeight_nonneg {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (m : ℕ) (i : Fin r) :
    0 ≤ partWeight parts m i := by rw [partWeight]; split_ifs <;> positivity

/-- The family `\mathcal{U}` of active edge-size profiles (`main.tex:896`). -/
def edgeProfiles (r r₀ : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun i : Fin r ↦ range (topProfile r r₀ i + 1)).filter fun x ↦
    x ≠ 0 ∧ (∀ i j : Fin r, i ≤ j → j.val + 1 < r → x i ≤ x j) ∧
      (∀ i j : Fin r, i.val + 1 < r → j.val + 1 = r → r₀ * x i ≤ x j)

lemma edgeProfiles_def (r r₀ : ℕ) :
    edgeProfiles r r₀ =
      (Fintype.piFinset fun i : Fin r ↦ range (topProfile r r₀ i + 1)).filter fun x ↦
        x ≠ 0 ∧ (∀ i j : Fin r, i ≤ j → j.val + 1 < r → x i ≤ x j) ∧
          (∀ i j : Fin r, i.val + 1 < r → j.val + 1 = r → r₀ * x i ≤ x j) := by rfl

@[simp] lemma mem_edgeProfiles_iff {r r₀ : ℕ} {x : Fin r → ℕ} :
    x ∈ edgeProfiles r r₀ ↔ (∀ i : Fin r, x i ≤ topProfile r r₀ i) ∧ x ≠ 0 ∧
      (∀ i j : Fin r, i ≤ j → j.val + 1 < r → x i ≤ x j) ∧
      (∀ i j : Fin r, i.val + 1 < r → j.val + 1 = r → r₀ * x i ≤ x j) := by
  rw [edgeProfiles, mem_filter, Fintype.mem_piFinset]; simp only [mem_range, Nat.lt_succ_iff]

/-- Equivalence with the compiled definition of `\mathcal{U}` in `main.tex:896` for `r, r₀ > 0`. -/
lemma mem_edgeProfiles_iff_of_pos {r r₀ : ℕ} (hr : 0 < r) (hr₀ : 0 < r₀) {x : Fin r → ℕ} :
    x ∈ edgeProfiles r r₀ ↔
      (∀ i : Fin r, i.val + 1 < r → x i ≤ 1) ∧
        1 ≤ x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∧ x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≤ r₀ ∧
        Monotone x ∧
        ∀ i : Fin r, i.val + 1 < r → r₀ * x i ≤ x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast : last.val + 1 = r := Nat.sub_add_cancel hr
  rw [mem_edgeProfiles_iff]
  constructor
  · rintro ⟨htop, hne, hmono, hbound⟩
    have hx_last_pos : 1 ≤ x last := by
      by_contra hlt
      have hx0 : x last = 0 := by omega
      refine hne (funext fun i ↦ ?_)
      by_cases hi : i.val + 1 < r
      · have hmul := hbound i last hi hlast
        rw [hx0, Nat.le_zero, mul_eq_zero] at hmul
        exact hmul.resolve_left hr₀.ne'
      · exact (congrArg x (Fin.ext (show i.val = last.val by dsimp [last]; omega))).trans hx0
    refine ⟨fun i hi ↦ by simpa [topProfile, hi] using htop i, hx_last_pos,
      by simpa [topProfile_apply_of_eq hlast] using htop last, fun i j hij ↦ ?_,
      fun i hi ↦ hbound i last hi hlast⟩
    by_cases hj : j.val + 1 < r
    · exact hmono i j hij hj
    · have hj_eq : j = last := Fin.ext (by dsimp [last]; omega)
      subst hj_eq
      by_cases hi : i.val + 1 < r
      · have hxi : x i ≤ 1 := by simpa [topProfile, hi] using htop i
        exact hxi.trans hx_last_pos
      · rw [show i = last from Fin.ext (by dsimp [last]; omega)]
  · rintro ⟨hle1, h1last, hler₀, hmono, hbound⟩
    refine ⟨fun i ↦ ?_, fun h0 ↦ ?_, fun i j hij _ ↦ hmono hij, fun i j hi hj ↦ ?_⟩
    · by_cases hi : i.val + 1 < r
      · simpa [topProfile, hi] using hle1 i hi
      · rw [show i = last from Fin.ext (by dsimp [last]; omega), topProfile_apply_of_eq hlast]
        exact hler₀
    · have h0last : x last = 0 := congrFun h0 last
      exact absurd (h0last ▸ h1last) (by decide)
    · rw [show j = last from Fin.ext (by dsimp [last]; omega)]; exact hbound i hi

/-- The family `\mathcal{V}(x)` of nonzero codegree profiles bounded by `x` (`main.tex:900`). -/
def codegreeProfiles {r : ℕ} (x : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun i : Fin r ↦ range (x i + 1)).filter (· ≠ 0)

lemma codegreeProfiles_def {r : ℕ} (x : Fin r → ℕ) :
    codegreeProfiles x = (Fintype.piFinset fun i : Fin r ↦ range (x i + 1)).filter (· ≠ 0) := by
  rfl

@[simp] lemma mem_codegreeProfiles_iff {r : ℕ} {x v : Fin r → ℕ} :
    v ∈ codegreeProfiles x ↔ (∀ i : Fin r, v i ≤ x i) ∧ v ≠ 0 := by
  rw [codegreeProfiles, mem_filter, Fintype.mem_piFinset]; simp only [mem_range, Nat.lt_succ_iff]

lemma card_codegreeProfiles_le {r : ℕ} (x : Fin r → ℕ) :
    #(codegreeProfiles x) ≤ 2 ^ (∑ i : Fin r, x i) - 1 := by
  have h0 : (0 : Fin r → ℕ) ∈ Fintype.piFinset fun i : Fin r ↦ range (x i + 1) := by
    simp [Fintype.mem_piFinset]
  have hfilter :
      codegreeProfiles x = (Fintype.piFinset fun i : Fin r ↦ range (x i + 1)).erase 0 := by
    ext v; simp [codegreeProfiles, mem_erase, and_comm]
  rw [hfilter, card_erase_of_mem h0, Fintype.card_piFinset]
  simp only [card_range]
  have hprod : ∏ i : Fin r, (x i + 1) ≤ ∏ i : Fin r, 2 ^ x i :=
    Finset.prod_le_prod fun _ _ ↦ Nat.succ_le_of_lt Nat.lt_two_pow_self
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Nat.sub_le_sub_right hprod 1

private lemma filter_pos_nonempty {r : ℕ} {x : Fin r → ℕ} (hx : x ≠ 0) :
    (univ.filter fun i : Fin r ↦ 0 < x i).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  exact hx (funext fun i ↦ by
    have hi : i ∉ univ.filter fun j : Fin r ↦ 0 < x j := by simp [hemp]
    simpa using hi)

/-- The smallest coordinate `i' = min {i : 0 < x i}` of a nonzero profile `x`. -/
def minPosIndex {r : ℕ} (x : Fin r → ℕ) (hx : x ≠ 0) : Fin r :=
  (univ.filter fun i : Fin r ↦ 0 < x i).min' (filter_pos_nonempty hx)

lemma minPosIndex_pos {r : ℕ} {x : Fin r → ℕ} (hx : x ≠ 0) : 0 < x (minPosIndex x hx) :=
  (mem_filter.mp (min'_mem _ (filter_pos_nonempty hx))).2

lemma eq_zero_of_lt_minPosIndex {r : ℕ} {x : Fin r → ℕ} (hx : x ≠ 0) {j : Fin r}
    (hj : j < minPosIndex x hx) : x j = 0 := by
  by_contra hne
  exact not_le_of_gt hj (min'_le _ j (mem_filter.mpr ⟨mem_univ j, Nat.pos_of_ne_zero hne⟩))

lemma sub_basisVec_mem_edgeProfiles_of_ne_zero {r r₀ : ℕ} {x : Fin r → ℕ}
    (hx : x ∈ edgeProfiles r r₀)
    (hne : x - basisVec (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1) ≠ 0) :
    x - basisVec (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1) ∈ edgeProfiles r r₀ := by
  obtain ⟨htop, hx0, hmono, hbound⟩ := mem_edgeProfiles_iff.mp hx
  set i' := minPosIndex x hx0
  rw [mem_edgeProfiles_iff]
  refine ⟨fun i ↦ (Nat.sub_le _ _).trans (htop i), hne, fun i j hij hjlt ↦ ?_,
    fun i j hilt hjlast ↦ ?_⟩
  · simp only [Pi.sub_apply]
    by_cases hji : j = i'
    · subst hji
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · simp [eq_zero_of_lt_minPosIndex hx0 hlt]
    · rw [basisVec_ne hji, Nat.sub_zero]; exact (Nat.sub_le _ _).trans (hmono i j hij hjlt)
  · simp only [Pi.sub_apply]
    by_cases hji' : j = i'
    · subst hji'
      have hij : i < i' := Fin.lt_def.mpr (by omega)
      simp [eq_zero_of_lt_minPosIndex hx0 hij]
    · rw [basisVec_ne hji', Nat.sub_zero]
      exact (Nat.mul_le_mul_left r₀ (Nat.sub_le _ _)).trans (hbound i j hilt hjlast)

private lemma sum_topProfile_sub_lt {r r₀ : ℕ} {x : Fin r → ℕ} {i' : Fin r}
    (hi' : x i' < topProfile r r₀ i') :
    ∑ j : Fin r, (topProfile r r₀ j - (x + basisVec i') j) <
      ∑ j : Fin r, (topProfile r r₀ j - x j) :=
  sum_lt_sum (fun j _ ↦ by simp only [Pi.add_apply]; omega)
    ⟨i', mem_univ i', by simp only [Pi.add_apply, basisVec_self]; omega⟩

/-- Definition 5.1 (`\label{dfn:Delta}`): recursive upper bound `\Delta_v^x`. -/
noncomputable def deltaBound {V E : Type*} [DecidableEq V] {r : ℕ} (H : MultiHypergraph V E)
    (parts : Fin r → Finset V) (r₀ m b : ℕ) (x v : Fin r → ℕ) : ℝ :=
  if h : (univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).Nonempty then
    max (2 * deltaBound H parts r₀ m b
        (x + basisVec ((univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).max' h))
        (v + basisVec ((univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).max' h)))
      ((b : ℝ) / partWeight parts m
        ((univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).max' h) *
        deltaBound H parts r₀ m b
          (x + basisVec ((univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).max' h)) v)
  else
    (maxCodegree H parts v : ℝ)
termination_by ∑ j : Fin r, (topProfile r r₀ j - x j)
decreasing_by
  all_goals exact sum_topProfile_sub_lt (mem_filter.mp (max'_mem _ h)).2

@[simp] lemma deltaBound_topProfile {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (v : Fin r → ℕ) :
    deltaBound H parts r₀ m b (topProfile r r₀) v = (maxCodegree H parts v : ℝ) := by
  rw [deltaBound]; simp

lemma max_deficit_eq_minPosIndex {r r₀ : ℕ} {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    ∃ h : (univ.filter fun j : Fin r ↦ (x - basisVec i') j < topProfile r r₀ j).Nonempty,
      (univ.filter fun j : Fin r ↦ (x - basisVec i') j < topProfile r r₀ j).max' h = i' := by
  obtain ⟨htop, hx0, hmono, hbound⟩ := mem_edgeProfiles_iff.mp hx
  set i' := minPosIndex x hx0
  have hpos : 0 < x i' := minPosIndex_pos hx0
  have hi'_mem : i' ∈ univ.filter fun j : Fin r ↦ (x - basisVec i') j < topProfile r r₀ j := by
    rw [mem_filter]; refine ⟨mem_univ i', ?_⟩
    have := htop i'; simp only [Pi.sub_apply, basisVec_self]; omega
  refine ⟨⟨i', hi'_mem⟩, le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) (le_max' _ i' hi'_mem)⟩
  rw [mem_filter] at hj
  by_contra hgt
  have hij : i' < j := lt_of_not_ge hgt
  have hsub : (x - basisVec i') j = x j := by simp [ne_of_gt hij]
  rw [hsub] at hj
  by_cases hjlt : j.val + 1 < r
  · have := hmono i' j (le_of_lt hij) hjlt
    have := topProfile_apply_of_lt (r₀ := r₀) hjlt; omega
  · have hjlast : j.val + 1 = r := by omega
    have := hbound i' j (by omega) hjlast
    have := topProfile_apply_of_eq (r₀ := r₀) hjlast; nlinarith

/-- Recursive step of Definition 5.1 (`\label{dfn:Delta}`). -/
lemma deltaBound_sub_basisVec {V E : Type*} [DecidableEq V] {r : ℕ} (H : MultiHypergraph V E)
    (parts : Fin r → Finset V) (r₀ m b : ℕ) {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (u : Fin r → ℕ) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    deltaBound H parts r₀ m b (x - basisVec i') u =
      max (2 * deltaBound H parts r₀ m b x (u + basisVec i'))
        ((b : ℝ) / partWeight parts m i' * deltaBound H parts r₀ m b x u) := by
  dsimp only
  obtain ⟨h, hmax⟩ := max_deficit_eq_minPosIndex hx
  have hpos : 0 < x (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1) :=
    minPosIndex_pos (mem_edgeProfiles_iff.mp hx).2.1
  have hadd : x - basisVec (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1) +
      basisVec (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1) = x := by
    ext j
    by_cases hj : j = minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    · rw [hj]; simp only [Pi.add_apply, Pi.sub_apply, basisVec_self]; omega
    · simp [hj]
  conv_lhs => rw [deltaBound]
  split_ifs
  rw [hmax, hadd]

lemma deltaBound_nonneg {V E : Type*} [DecidableEq V] {r : ℕ} (H : MultiHypergraph V E)
    (parts : Fin r → Finset V) (r₀ m b : ℕ) (x v : Fin r → ℕ) :
    0 ≤ deltaBound H parts r₀ m b x v := by
  generalize hk : (∑ j : Fin r, (topProfile r r₀ j - x j)) = k
  induction k using Nat.strong_induction_on generalizing x v with
  | ind k ih =>
    rw [deltaBound]
    split_ifs with h
    · have hlt : ∑ j : Fin r, (topProfile r r₀ j -
          (x + basisVec ((univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).max' h)) j) < k := by
        rw [← hk]; exact sum_topProfile_sub_lt (mem_filter.mp (max'_mem _ h)).2
      exact le_trans (mul_nonneg (by positivity) (ih _ hlt _ _ rfl)) (le_max_left _ _)
    · positivity

/-- Shift vectors `z` with `0 ≤ z_i ≤ topProfile_i - x_i` (`main.tex:928`). -/
def shiftProfiles (r r₀ : ℕ) (x : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i : Fin r ↦ range (topProfile r r₀ i - x i + 1)

lemma shiftProfiles_def (r r₀ : ℕ) (x : Fin r → ℕ) :
    shiftProfiles r r₀ x =
      Fintype.piFinset fun i : Fin r ↦ range (topProfile r r₀ i - x i + 1) := by rfl

@[simp] lemma mem_shiftProfiles_iff {r r₀ : ℕ} {x z : Fin r → ℕ} :
    z ∈ shiftProfiles r r₀ x ↔ ∀ i : Fin r, z i ≤ topProfile r r₀ i - x i := by
  rw [shiftProfiles, Fintype.mem_piFinset]; simp only [mem_range, Nat.lt_succ_iff]

lemma shiftProfiles_nonempty (r r₀ : ℕ) (x : Fin r → ℕ) : (shiftProfiles r r₀ x).Nonempty :=
  ⟨0, by simp⟩

/-- Closed-form summand for Observation 5.2 (`\label{obs:Delta}`). -/
noncomputable def deltaClosedTerm {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (x v z : Fin r → ℕ) : ℝ :=
  (2 : ℝ) ^ (∑ i : Fin r, z i) *
    (∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^ (topProfile r r₀ i - x i - z i)) *
    (maxCodegree H parts (v + z) : ℝ)

lemma deltaClosedTerm_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (x v z : Fin r → ℕ) :
    deltaClosedTerm H parts r₀ m b x v z =
      (2 : ℝ) ^ (∑ i : Fin r, z i) *
        (∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^ (topProfile r r₀ i - x i - z i)) *
        (maxCodegree H parts (v + z) : ℝ) := by rfl

private lemma mul_sup'_eq {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ)
    {c : ℝ} (hc : 0 ≤ c) : c * S.sup' hS f = S.sup' hS (fun z ↦ c * f z) := by
  apply le_antisymm
  · rcases eq_or_lt_of_le hc with rfl | hpos
    · obtain ⟨z₀, hz₀⟩ := hS; simpa using le_sup' (fun z ↦ (0 : ℝ) * f z) hz₀
    · rw [← le_div_iff₀' hpos, Finset.sup'_le_iff]
      exact fun z hz ↦ (le_div_iff₀' hpos).mpr (le_sup' (fun w ↦ c * f w) hz)
  · exact Finset.sup'_le _ _ fun z hz ↦ mul_le_mul_of_nonneg_left (le_sup' f hz) hc

private lemma deltaClosedTerm_add_basisVec {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    {x v z : Fin r → ℕ} {i' : Fin r} (hi' : x i' < topProfile r r₀ i') :
    2 * deltaClosedTerm H parts r₀ m b (x + basisVec i') (v + basisVec i') z =
      deltaClosedTerm H parts r₀ m b x v (z + basisVec i') := by
  simp only [deltaClosedTerm]
  have hsum : ∑ i : Fin r, (z + basisVec i') i = (∑ i : Fin r, z i) + 1 := by
    rw [Pi.add_def, sum_add_distrib, sum_basisVec]
  have hprod :
      (∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^
          (topProfile r r₀ i - (x + basisVec i') i - z i)) =
        ∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^
          (topProfile r r₀ i - x i - (z + basisVec i') i) := by
    refine prod_congr rfl fun i _ ↦ congrArg _ ?_
    by_cases hi : i = i'
    · subst hi; simp only [Pi.add_apply, basisVec_self]; omega
    · simp [hi]
  have hv : v + basisVec i' + z = v + (z + basisVec i') := funext fun i ↦ by
    simp only [Pi.add_apply]; omega
  rw [hsum, pow_succ', hprod, hv]; ring

private lemma deltaClosedTerm_keep_basisVec {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    {x v z : Fin r → ℕ} {i' : Fin r} (hi' : x i' < topProfile r r₀ i')
    (hzi' : z i' ≤ topProfile r r₀ i' - (x + basisVec i') i') :
    (b : ℝ) / partWeight parts m i' * deltaClosedTerm H parts r₀ m b (x + basisVec i') v z =
      deltaClosedTerm H parts r₀ m b x v z := by
  simp only [deltaClosedTerm]
  have hprod :
      (b : ℝ) / partWeight parts m i' *
          (∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^
            (topProfile r r₀ i - (x + basisVec i') i - z i)) =
        ∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^ (topProfile r r₀ i - x i - z i) := by
    rw [← mul_prod_erase univ _ (mem_univ i')]
    conv_rhs => rw [← mul_prod_erase univ _ (mem_univ i')]
    have hexp : topProfile r r₀ i' - x i' - z i' =
        (topProfile r r₀ i' - (x + basisVec i') i' - z i') + 1 := by
      simp only [Pi.add_apply, basisVec_self] at hzi' ⊢; omega
    have herase :
        (∏ j ∈ univ.erase i', ((b : ℝ) / partWeight parts m j) ^
            (topProfile r r₀ j - (x + basisVec i') j - z j)) =
          ∏ j ∈ univ.erase i', ((b : ℝ) / partWeight parts m j) ^
            (topProfile r r₀ j - x j - z j) :=
      prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
    rw [hexp, pow_succ', herase, ← mul_assoc]
  calc (b : ℝ) / partWeight parts m i' *
        ((2 : ℝ) ^ (∑ i : Fin r, z i) *
          (∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^
            (topProfile r r₀ i - (x + basisVec i') i - z i)) *
          (maxCodegree H parts (v + z) : ℝ))
      = (2 : ℝ) ^ (∑ i : Fin r, z i) *
          ((b : ℝ) / partWeight parts m i' *
            (∏ i : Fin r, ((b : ℝ) / partWeight parts m i) ^
              (topProfile r r₀ i - (x + basisVec i') i - z i))) *
          (maxCodegree H parts (v + z) : ℝ) := by ring
    _ = _ := by rw [hprod]

/-- Observation 5.2 (`\label{obs:Delta}`): closed-form formula for `\Delta_v^x`. -/
theorem deltaBound_eq_sup {V E : Type*} [DecidableEq V] {r : ℕ} (H : MultiHypergraph V E)
    (parts : Fin r → Finset V) (r₀ m b : ℕ) {x : Fin r → ℕ}
    (hx : ∀ i : Fin r, x i ≤ topProfile r r₀ i) (v : Fin r → ℕ) :
    deltaBound H parts r₀ m b x v =
      (shiftProfiles r r₀ x).sup' (shiftProfiles_nonempty r r₀ x)
        (deltaClosedTerm H parts r₀ m b x v) := by
  revert v
  generalize hk : (∑ j : Fin r, (topProfile r r₀ j - x j)) = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    intro v
    rw [deltaBound]
    split_ifs with h
    · set i' := (univ.filter fun j : Fin r ↦ x j < topProfile r r₀ j).max' h
      have hi'_lt : x i' < topProfile r r₀ i' := (mem_filter.mp (max'_mem _ h)).2
      have hx'_le : ∀ j : Fin r, (x + basisVec i') j ≤ topProfile r r₀ j := fun j ↦ by
        by_cases hj : j = i'
        · subst hj; simp only [Pi.add_apply, basisVec_self]; omega
        · simp [hj, hx j]
      have hsum_lt : ∑ j : Fin r, (topProfile r r₀ j - (x + basisVec i') j) < k :=
        hk ▸ sum_topProfile_sub_lt hi'_lt
      rw [ih _ hsum_lt hx'_le rfl (v + basisVec i'), ih _ hsum_lt hx'_le rfl v]
      rw [mul_sup'_eq _ _ (by positivity),
        mul_sup'_eq _ _ (div_nonneg (Nat.cast_nonneg b) (partWeight_nonneg parts m i'))]
      apply le_antisymm
      · refine max_le (Finset.sup'_le _ _ fun z hz ↦ ?_) (Finset.sup'_le _ _ fun z hz ↦ ?_)
        · rw [deltaClosedTerm_add_basisVec H parts r₀ m b hi'_lt]
          refine le_sup' (deltaClosedTerm H parts r₀ m b x v) (mem_shiftProfiles_iff.mpr fun j ↦ ?_)
          have hzj := (mem_shiftProfiles_iff.mp hz) j
          by_cases hj : j = i'
          · subst hj; simp only [Pi.add_apply, basisVec_self] at hzj ⊢; omega
          · simpa [hj] using hzj
        · rw [mem_shiftProfiles_iff] at hz
          rw [deltaClosedTerm_keep_basisVec H parts r₀ m b hi'_lt (hz i')]
          exact le_sup' (deltaClosedTerm H parts r₀ m b x v)
            (mem_shiftProfiles_iff.mpr fun j ↦ (hz j).trans (Nat.sub_le_sub_left (by simp) _))
      · refine Finset.sup'_le _ _ fun z' hz' ↦ ?_
        rw [mem_shiftProfiles_iff] at hz'
        by_cases hz'0 : z' i' = 0
        · have hz'_mem : z' ∈ shiftProfiles r r₀ (x + basisVec i') :=
            mem_shiftProfiles_iff.mpr fun j ↦ by
              by_cases hj : j = i'
              · subst hj; simp [hz'0]
              · simpa [hj] using hz' j
          rw [← deltaClosedTerm_keep_basisVec H parts r₀ m b hi'_lt
            ((mem_shiftProfiles_iff.mp hz'_mem) i')]
          exact (le_sup' (fun z ↦ (b : ℝ) / partWeight parts m i' *
            deltaClosedTerm H parts r₀ m b (x + basisVec i') v z) hz'_mem).trans (le_max_right _ _)
        · set z := z' - basisVec i'
          have hz_add : z + basisVec i' = z' := funext fun j ↦ by
            by_cases hj : j = i'
            · rw [hj]; simp only [z, Pi.add_apply, Pi.sub_apply, basisVec_self]; omega
            · simp [z, hj]
          have hz_mem : z ∈ shiftProfiles r r₀ (x + basisVec i') :=
            mem_shiftProfiles_iff.mpr fun j ↦ by
              by_cases hj : j = i'
              · rw [hj]; have := hz' i'
                simp only [z, Pi.sub_apply, Pi.add_apply, basisVec_self]; omega
              · simpa [z, hj] using hz' j
          rw [← hz_add, ← deltaClosedTerm_add_basisVec H parts r₀ m b hi'_lt]
          exact (le_sup' (fun w ↦ 2 *
            deltaClosedTerm H parts r₀ m b (x + basisVec i') (v + basisVec i') w) hz_mem).trans
            (le_max_left _ _)
    · have hx_eq : ∀ j : Fin r, topProfile r r₀ j - x j = 0 := fun j ↦ by
        have hj : j ∉ univ.filter fun i : Fin r ↦ x i < topProfile r r₀ i := fun hm ↦ h ⟨j, hm⟩
        simp only [mem_filter, mem_univ, true_and, not_lt] at hj; omega
      have hshift : shiftProfiles r r₀ x = {0} := by
        ext z; rw [mem_shiftProfiles_iff, mem_singleton]
        exact ⟨fun hz ↦ funext fun j ↦ by have := hz j; rw [hx_eq j] at this; simpa using this,
          by rintro rfl _; simp⟩
      simp [hshift, deltaClosedTerm, hx_eq]

/-- Counterexample witness hypergraph on `Fin 4` for the printed exponent typo in Observation 5.2
(`main.tex:928`). -/
def obsDeltaCounterexampleHypergraph : MultiHypergraph (Fin 4) Unit where
  verts := univ
  edges := {()}
  inc _ := {0, 1}
  inc_subset_verts _ _ := subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (mem_singleton_self ()))

/-- Compiling disproof of the literal printed exponents `1 - v_i - z_i` and `r₀ - v_r - z_r` in
Observation 5.2 (`arXiv:2108.06253`, `main.tex:928`). -/
theorem not_obs_delta_printed_exponents :
    let H := obsDeltaCounterexampleHypergraph
    let parts : Fin 1 → Finset (Fin 4) := fun _ ↦ univ
    let x : Fin 1 → ℕ := topProfile 1 2
    let v : Fin 1 → ℕ := fun _ ↦ 1
    H.edges.Nonempty ∧ IsPartiteBounded H parts (topProfile 1 2) ∧
      x ∈ edgeProfiles 1 2 ∧ v ∈ codegreeProfiles x ∧
      (∀ y : Fin 1 → ℕ, (∀ i, y i ≤ topProfile 1 2 i) →
        (maxCodegree H parts y : ℝ) ≤
          (4 : ℝ) * ((4 : ℝ) ^ y 0)⁻¹ * (1 : ℝ) ^ ((y 0 : ℤ) - 1) * (#H.edges : ℝ) *
            (if 0 < y 0 then (4 : ℝ) / 1 else 1)) ∧
      deltaBound H parts 2 4 1 x v = 1 ∧
      (shiftProfiles 1 2 x).sup' (shiftProfiles_nonempty 1 2 x)
        (fun z ↦ (2 : ℝ) ^ (z 0) * ((1 : ℝ) / 4) ^ (2 - v 0 - z 0) *
          (maxCodegree H parts (v + z) : ℝ)) = 1 / 4 ∧
      deltaBound H parts 2 4 1 x v ≠
        (shiftProfiles 1 2 x).sup' (shiftProfiles_nonempty 1 2 x)
          (fun z ↦ (2 : ℝ) ^ (z 0) * ((1 : ℝ) / 4) ^ (2 - v 0 - z 0) *
            (maxCodegree H parts (v + z) : ℝ)) := by
  intro H parts x v
  have hmax_le_one : ∀ y : Fin 1 → ℕ, maxCodegree H parts y ≤ 1 := fun y ↦
    maxCodegree_le_iff.mpr fun L _ _ ↦ by
      rw [codegree_def]
      exact (card_filter_le _ _).trans (by simp [H, obsDeltaCounterexampleHypergraph])
  have hmax_v : maxCodegree H parts v = 1 := by
    refine le_antisymm (hmax_le_one v) (le_trans ?_
      (codegree_le_maxCodegree (L := {0}) (subset_univ _) fun i ↦ by
        rw [Subsingleton.elim i 0]; simp [parts, v]))
    rw [codegree_def]
    exact Finset.card_pos.mpr ⟨(), by simp [H, obsDeltaCounterexampleHypergraph]⟩
  have hshift : shiftProfiles 1 2 x = {0} := by
    ext z; rw [mem_shiftProfiles_iff, mem_singleton]
    exact ⟨fun hz ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simpa [x] using hz 0,
      by rintro rfl _; simp [x]⟩
  have hdb : deltaBound H parts 2 4 1 x v = 1 := by
    rw [show x = topProfile 1 2 from rfl, deltaBound_topProfile, hmax_v, Nat.cast_one]
  have hpr : (shiftProfiles 1 2 x).sup' (shiftProfiles_nonempty 1 2 x)
      (fun z ↦ (2 : ℝ) ^ (z 0) * ((1 : ℝ) / 4) ^ (2 - v 0 - z 0) *
        (maxCodegree H parts (v + z) : ℝ)) = 1 / 4 := by
    simp only [hshift, sup'_singleton, add_zero, hmax_v, Nat.cast_one, Pi.zero_apply, v]; norm_num
  refine ⟨⟨(), by simp [H, obsDeltaCounterexampleHypergraph]⟩, ?_, ?_, ?_, ?_, hdb, hpr,
    by rw [hdb, hpr]; norm_num⟩
  · rw [isPartiteBounded_iff, isPartite_def]
    refine ⟨⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by simp [parts, H, obsDeltaCounterexampleHypergraph]⟩, fun e _ i ↦ ?_⟩
    rw [Subsingleton.elim i 0]; simp [H, obsDeltaCounterexampleHypergraph, parts, topProfile]
  · rw [mem_edgeProfiles_iff_of_pos Nat.one_pos (by decide)]
    exact ⟨fun _ hi ↦ by omega, by simp [x], by simp [x],
      fun i j _ ↦ by rw [Subsingleton.elim i j], fun _ hi ↦ by omega⟩
  · rw [mem_codegreeProfiles_iff]
    exact ⟨fun i ↦ by rw [Subsingleton.elim i 0]; simp [v, x],
      fun h0 ↦ by simpa [v] using congrFun h0 0⟩
  · intro y hy
    have hy0 : y 0 ≤ 2 := by simpa [topProfile] using hy 0
    have hmle : (maxCodegree H parts y : ℝ) ≤ 1 := by exact_mod_cast hmax_le_one y
    rw [show (#H.edges : ℝ) = 1 by simp [H, obsDeltaCounterexampleHypergraph]]
    rcases (show y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 2 by omega) with h0 | h1 | h2 <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> exact hmle.trans (by norm_num)

private lemma card_filter_lt_fin {r : ℕ} (i : Fin r) :
    #(univ.filter fun j : Fin r ↦ j < i) = i.val := by
  rw [← card_range i.val]
  refine card_bij (fun (j : Fin r) _ ↦ j.val)
    (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, (mem_range.mp hk).trans i.isLt⟩,
      mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (mem_range.mp hk)⟩, rfl⟩

private lemma prefix_factor_eq {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (r₀ m b : ℕ)
    {x z : Fin r → ℕ} {i j : Fin r} (hjlt : j.val + 1 < r) (hjne : j ≠ i)
    (hxj : x j = 0) (hzj : z j ≤ 1) (hpj : 0 < #(parts j)) :
    ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j) *
      ((partWeight parts m j ^ (basisVec i + z) j)⁻¹ * (b : ℝ) ^ z j) =
      (b : ℝ) / (#(parts j) : ℝ) := by
  have hwj : partWeight parts m j = (#(parts j) : ℝ) := partWeight_of_lt parts m hjlt
  have hwj_ne : (#(parts j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpj.ne'
  simp only [Pi.add_apply, basisVec_ne hjne, zero_add, topProfile_apply_of_lt hjlt, hxj,
    Nat.sub_zero, hwj]
  rcases (show z j = 0 ∨ z j = 1 by omega) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp [div_eq_mul_inv, mul_comm]

/-- Sharp form of Corollary `(eq:Delta01)` (`main.tex:936`). -/
lemma deltaBound_basisVec_lt_last {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b q : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (hparts : ∀ j : Fin r, j.val + 1 < r → 0 < #(parts j))
    (hdeg : ∀ y : Fin r → ℕ, (∀ j : Fin r, y j ≤ topProfile r r₀ j) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R * (∏ j : Fin r, partWeight parts m j ^ y j)⁻¹ *
          (b : ℝ) ^ ((∑ j : Fin r, y j) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1))
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hi : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 < r) :
    let i := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    deltaBound H parts r₀ m b x (basisVec i) ≤
      (2 : ℝ) ^ i.val * R *
        (∏ j ∈ univ.filter (fun j : Fin r ↦ j < i), ((b : ℝ) / (#(parts j) : ℝ))) *
        ((#H.edges : ℝ) / (#(parts i) : ℝ)) := by
  dsimp only
  have htop := (mem_edgeProfiles_iff.mp hx).1
  have hx0 := (mem_edgeProfiles_iff.mp hx).2.1
  have hmono := (mem_edgeProfiles_iff.mp hx).2.2.1
  have hbound := (mem_edgeProfiles_iff.mp hx).2.2.2
  set i := minPosIndex x hx0
  rw [deltaBound_eq_sup H parts r₀ m b htop (basisVec i), Finset.sup'_le_iff]
  intro z hz
  rw [mem_shiftProfiles_iff] at hz
  have hz_ge : ∀ j : Fin r, i ≤ j → topProfile r r₀ j - x j = 0 ∧ z j = 0 := fun j hij ↦ by
    have hsub : topProfile r r₀ j - x j = 0 := by
      have hpos_i : 0 < x i := minPosIndex_pos hx0
      by_cases hjlt : j.val + 1 < r
      · have := (Nat.succ_le_of_lt hpos_i).trans (hmono i j hij hjlt)
        rw [topProfile_apply_of_lt hjlt]; omega
      · have hjlast : j.val + 1 = r := by omega
        have hmul := hbound i j hi hjlast
        rw [topProfile_apply_of_eq hjlast]
        exact Nat.sub_eq_zero_of_le (by nlinarith)
    exact ⟨hsub, Nat.eq_zero_of_le_zero (hsub ▸ hz j)⟩
  have hy_top : ∀ j : Fin r, (basisVec i + z) j ≤ topProfile r r₀ j := fun j ↦ by
    by_cases hj : j < i
    · simpa [ne_of_lt hj] using (hz j).trans (Nat.sub_le _ _)
    · obtain ⟨_, hzj0⟩ := hz_ge j (le_of_not_gt hj)
      by_cases hji : j = i
      · rw [hji]
        have hzi0 : z i = 0 := (hz_ge i le_rfl).2
        simp [hzi0, topProfile_apply_of_lt hi]
      · simp [hji, hzj0]
  have hy_last : ¬ ∃ hr : 0 < r, 0 < (basisVec i + z) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
    rintro ⟨hr, hpos⟩
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hilast : i < last := Fin.lt_def.mpr (by dsimp [last]; omega)
    have hb0 : basisVec i last = 0 := basisVec_ne (ne_of_gt hilast)
    have hz0 : z last = 0 := (hz_ge last (le_of_lt hilast)).2
    change 0 < basisVec i last + z last at hpos
    omega
  have hdeg_y := hdeg (basisVec i + z) hy_top (fun h0 ↦ by simpa using congrFun h0 i)
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy_last h), mul_one,
    show (∑ j : Fin r, (basisVec i + z) j) - 1 = ∑ j, z j by
      rw [Pi.add_def, sum_add_distrib, sum_basisVec]; omega] at hdeg_y
  have hsum_z_le : ∑ j : Fin r, z j ≤ i.val := by
    rw [← sum_subset (filter_subset (fun j : Fin r ↦ j < i) univ) fun j _ hjnot ↦
      (hz_ge j (by simpa using hjnot)).2]
    have hle1 : ∀ j ∈ univ.filter (fun j : Fin r ↦ j < i), z j ≤ 1 := fun j hj ↦ by
      have hjlt : j.val + 1 < r := by have := (mem_filter.mp hj).2; omega
      exact (hz j).trans ((Nat.sub_le _ _).trans (by simp [topProfile_apply_of_lt hjlt]))
    exact (sum_le_card_nsmul _ _ 1 hle1).trans (by simp [card_filter_lt_fin])
  have hprod_id :
      (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j)) *
        ((∏ j : Fin r, partWeight parts m j ^ (basisVec i + z) j)⁻¹ *
          (b : ℝ) ^ (∑ j : Fin r, z j)) =
        (∏ j ∈ univ.filter (fun j : Fin r ↦ j < i), ((b : ℝ) / (#(parts j) : ℝ))) *
          (#(parts i) : ℝ)⁻¹ := by
    rw [← Finset.prod_pow_eq_pow_sum univ z (b : ℝ), ← Finset.prod_inv_distrib,
      ← prod_mul_distrib, ← prod_mul_distrib, ← mul_prod_erase univ _ (mem_univ i)]
    obtain ⟨hsub_i, hzi0⟩ := hz_ge i le_rfl
    rw [hsub_i, partWeight_of_lt parts m hi]
    simp only [Pi.add_apply, basisVec_self, hzi0, Nat.sub_zero, pow_zero, one_mul, add_zero,
      pow_one, mul_one]
    rw [mul_comm ((#(parts i) : ℝ)⁻¹)]
    congr 1
    have hsub : univ.filter (fun j : Fin r ↦ j < i) ⊆ univ.erase i := fun j hj ↦
      mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ j⟩
    rw [← prod_subset hsub]
    · refine prod_congr rfl fun j hj ↦ ?_
      have hjlt_i := (mem_filter.mp hj).2
      have hjlt_r : j.val + 1 < r := by omega
      have hxj := eq_zero_of_lt_minPosIndex hx0 hjlt_i
      exact prefix_factor_eq parts r₀ m b hjlt_r (ne_of_lt hjlt_i) hxj
        (by simpa [topProfile_apply_of_lt hjlt_r, hxj] using hz j) (hparts j hjlt_r)
    · intro j hj hjnot
      have hjne := (mem_erase.mp hj).1
      have hij : i ≤ j := le_of_not_gt (by simpa using hjnot)
      obtain ⟨hs0, hz0⟩ := hz_ge j hij
      simp [hjne, hs0, hz0]
  have h2pow : (2 : ℝ) ^ (∑ j : Fin r, z j) ≤ (2 : ℝ) ^ i.val :=
    pow_le_pow_right₀ (by norm_num) hsum_z_le
  have hnn : 0 ≤ (2 : ℝ) ^ (∑ j : Fin r, z j) *
      ∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
      pow_nonneg (div_nonneg (Nat.cast_nonneg b) (partWeight_nonneg parts m j)) _)
  have hnn_rhs : 0 ≤ R * (∏ j ∈ univ.filter (fun j : Fin r ↦ j < i),
      ((b : ℝ) / (#(parts j) : ℝ))) * ((#H.edges : ℝ) / (#(parts i) : ℝ)) :=
    mul_nonneg (mul_nonneg hR (Finset.prod_nonneg fun _ _ ↦ by positivity)) (by positivity)
  calc deltaClosedTerm H parts r₀ m b x (basisVec i) z
      ≤ (2 : ℝ) ^ (∑ j : Fin r, z j) *
          (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j)) *
          (R * (∏ j : Fin r, partWeight parts m j ^ (basisVec i + z) j)⁻¹ *
            (b : ℝ) ^ (∑ j : Fin r, z j) * (#H.edges : ℝ)) :=
        mul_le_mul_of_nonneg_left hdeg_y hnn
    _ = (2 : ℝ) ^ (∑ j : Fin r, z j) * (R *
          ((∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j)) *
            ((∏ j : Fin r, partWeight parts m j ^ (basisVec i + z) j)⁻¹ *
              (b : ℝ) ^ (∑ j : Fin r, z j))) * (#H.edges : ℝ)) := by ring
    _ = (2 : ℝ) ^ (∑ j : Fin r, z j) *
          (R * (∏ j ∈ univ.filter (fun j : Fin r ↦ j < i), ((b : ℝ) / (#(parts j) : ℝ))) *
            ((#H.edges : ℝ) / (#(parts i) : ℝ))) := by
        rw [hprod_id, div_eq_mul_inv]; ring
    _ ≤ (2 : ℝ) ^ i.val *
          (R * (∏ j ∈ univ.filter (fun j : Fin r ↦ j < i), ((b : ℝ) / (#(parts j) : ℝ))) *
            ((#H.edges : ℝ) / (#(parts i) : ℝ))) :=
        mul_le_mul_of_nonneg_right h2pow hnn_rhs
    _ = _ := by ring

/-- Sharp form of Corollary `(eq:Delta10)` (`main.tex:943`). -/
lemma deltaBound_basisVec_last {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b q : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (hm : 0 < m) (hq : 0 < q)
    (hparts : ∀ j : Fin r, j.val + 1 < r → 0 < #(parts j))
    (hdeg : ∀ y : Fin r → ℕ, (∀ j : Fin r, y j ≤ topProfile r r₀ j) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R * (∏ j : Fin r, partWeight parts m j ^ y j)⁻¹ *
          (b : ℝ) ^ ((∑ j : Fin r, y j) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1))
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hi : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 = r) :
    let i := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    deltaBound H parts r₀ m b x (basisVec i) ≤
      (2 : ℝ) ^ ((r - 1) + (r₀ - x i)) * R *
        (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
        ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i) * ((#H.edges : ℝ) / (q : ℝ)) := by
  dsimp only
  have htop := (mem_edgeProfiles_iff.mp hx).1
  have hx0 := (mem_edgeProfiles_iff.mp hx).2.1
  set i := minPosIndex x hx0
  have hr_pos : 0 < r := by omega
  have hi_val : i.val = r - 1 := by omega
  have hi_eq_last : i = ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := Fin.ext hi_val
  have herase_eq : univ.erase i = univ.filter (fun j : Fin r ↦ j.val + 1 < r) := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
    exact ⟨fun hne ↦ by
      have hj := j.isLt; have hji : j.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega,
      fun hjlt heq ↦ by rw [heq] at hjlt; exact absurd hi (ne_of_lt hjlt)⟩
  rw [deltaBound_eq_sup H parts r₀ m b htop (basisVec i), Finset.sup'_le_iff]
  intro z hz
  rw [mem_shiftProfiles_iff] at hz
  have hzi_le : z i ≤ r₀ - x i := by
    have := hz i; rwa [topProfile_apply_of_eq hi] at this
  have hy_top : ∀ j : Fin r, (basisVec i + z) j ≤ topProfile r r₀ j := fun j ↦ by
    by_cases hji : j = i
    · rw [hji, topProfile_apply_of_eq hi]
      have hpos : 0 < x i := minPosIndex_pos hx0
      have hxi_le : x i ≤ r₀ := by simpa [topProfile_apply_of_eq hi] using htop i
      simp only [Pi.add_apply, basisVec_self]; omega
    · have hjlt : j < i := Fin.lt_def.mpr (by
        have := j.isLt; have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega)
      simpa [hji, eq_zero_of_lt_minPosIndex hx0 hjlt] using hz j
  have hy_last : ∃ hr : 0 < r, 0 < (basisVec i + z) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
    ⟨hr_pos, by rw [← hi_eq_last]; simp⟩
  have hdeg_y := hdeg (basisVec i + z) hy_top (fun h0 ↦ by simpa using congrFun h0 i)
  rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hy_last),
    show (∑ j : Fin r, (basisVec i + z) j) - 1 = ∑ j, z j by
      rw [Pi.add_def, sum_add_distrib, sum_basisVec]; omega] at hdeg_y
  have hsum_z_le : ∑ j : Fin r, z j ≤ (r - 1) + (r₀ - x i) := by
    rw [← add_sum_erase univ z (mem_univ i), add_comm (z i), herase_eq]
    refine add_le_add ?_ hzi_le
    have hle1 : ∀ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), z j ≤ 1 := fun j hj ↦
      (hz j).trans ((Nat.sub_le _ _).trans (by simp [topProfile_apply_of_lt (mem_filter.mp hj).2]))
    have hfilt_eq : univ.filter (fun j : Fin r ↦ j.val + 1 < r) =
        univ.filter (fun j : Fin r ↦ j < i) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
      have := j.isLt; omega
    exact (sum_le_card_nsmul _ _ 1 hle1).trans (by simp [hfilt_eq, card_filter_lt_fin, hi_val])
  have hprod_id :
      (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j)) *
        ((∏ j : Fin r, partWeight parts m j ^ (basisVec i + z) j)⁻¹ *
          (b : ℝ) ^ (∑ j : Fin r, z j)) * ((m : ℝ) / (q : ℝ)) =
        (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
          ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i) * (q : ℝ)⁻¹ := by
    rw [← Finset.prod_pow_eq_pow_sum univ z (b : ℝ), ← Finset.prod_inv_distrib,
      ← prod_mul_distrib, ← prod_mul_distrib, ← mul_prod_erase univ _ (mem_univ i), herase_eq]
    have herase_prod :
        (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r),
          ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j) *
            ((partWeight parts m j ^ (basisVec i + z) j)⁻¹ * (b : ℝ) ^ z j)) =
          ∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ)) := by
      refine prod_congr rfl fun j hj ↦ ?_
      have hjlt := (mem_filter.mp hj).2
      have hjlt_i : j < i := Fin.lt_def.mpr (by omega)
      have hxj := eq_zero_of_lt_minPosIndex hx0 hjlt_i
      exact prefix_factor_eq parts r₀ m b hjlt (ne_of_lt hjlt_i) hxj
        (by simpa [topProfile_apply_of_lt hjlt, hxj] using hz j) (hparts j hjlt)
    rw [herase_prod]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hlast_term :
        ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i - z i) *
          (((m : ℝ) ^ (1 + z i))⁻¹ * (b : ℝ) ^ z i) * ((m : ℝ) / (q : ℝ)) =
        ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i) * (q : ℝ)⁻¹ := by
      conv_rhs => rw [← Nat.sub_add_cancel hzi_le, pow_add]
      rw [div_pow, div_pow, pow_add, pow_one]; field_simp [hm_ne, hq_ne]
    simp only [Pi.add_apply, basisVec_self, topProfile_apply_of_eq hi, partWeight_of_eq parts m hi]
    calc (((b : ℝ) / (m : ℝ)) ^ (r₀ - x i - z i) * (((m : ℝ) ^ (1 + z i))⁻¹ * (b : ℝ) ^ z i) *
          ∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
          ((m : ℝ) / (q : ℝ))
        = (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
            (((b : ℝ) / (m : ℝ)) ^ (r₀ - x i - z i) *
              (((m : ℝ) ^ (1 + z i))⁻¹ * (b : ℝ) ^ z i) * ((m : ℝ) / (q : ℝ))) := by ring
      _ = _ := by rw [hlast_term]; ring
  have h2pow : (2 : ℝ) ^ (∑ j : Fin r, z j) ≤ (2 : ℝ) ^ ((r - 1) + (r₀ - x i)) :=
    pow_le_pow_right₀ (by norm_num) hsum_z_le
  have hnn : 0 ≤ (2 : ℝ) ^ (∑ j : Fin r, z j) *
      ∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
      pow_nonneg (div_nonneg (Nat.cast_nonneg b) (partWeight_nonneg parts m j)) _)
  have hnn_rhs : 0 ≤ R * (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r),
      ((b : ℝ) / (#(parts j) : ℝ))) * ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i) *
      ((#H.edges : ℝ) / (q : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hR (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (by positivity)) (by positivity)
  calc deltaClosedTerm H parts r₀ m b x (basisVec i) z
      ≤ (2 : ℝ) ^ (∑ j : Fin r, z j) *
          (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j)) *
          (R * (∏ j : Fin r, partWeight parts m j ^ (basisVec i + z) j)⁻¹ *
            (b : ℝ) ^ (∑ j : Fin r, z j) * (#H.edges : ℝ) * ((m : ℝ) / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hdeg_y hnn
    _ = (2 : ℝ) ^ (∑ j : Fin r, z j) * (R *
          ((∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j - z j)) *
            ((∏ j : Fin r, partWeight parts m j ^ (basisVec i + z) j)⁻¹ *
              (b : ℝ) ^ (∑ j : Fin r, z j)) * ((m : ℝ) / (q : ℝ))) * (#H.edges : ℝ)) := by ring
    _ = (2 : ℝ) ^ (∑ j : Fin r, z j) *
          (R * (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
            ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i) * ((#H.edges : ℝ) / (q : ℝ))) := by
        rw [hprod_id, div_eq_mul_inv]; ring
    _ ≤ (2 : ℝ) ^ ((r - 1) + (r₀ - x i)) *
          (R * (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
            ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i) * ((#H.edges : ℝ) / (q : ℝ))) :=
        mul_le_mul_of_nonneg_right h2pow hnn_rhs
    _ = _ := by ring

/-- Definition 5.3 (`\label{dfn:MDel}`): the family `M_v^x(G)` of vertex subsets `L` of profile `v`
whose codegree in `G` is at least `\Delta_v^x / 2`. -/
noncomputable def largeCodegreeSets {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x v : Fin r → ℕ) : Finset (Finset V) :=
  (profileSubsets G parts v).filter fun L ↦ deltaBound H parts r₀ m b x v / 2 ≤ (codegree G L : ℝ)

lemma largeCodegreeSets_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x v : Fin r → ℕ) :
    largeCodegreeSets H G parts r₀ m b x v =
      (profileSubsets G parts v).filter fun L ↦
        deltaBound H parts r₀ m b x v / 2 ≤ (codegree G L : ℝ) := by rfl

@[simp] lemma mem_largeCodegreeSets_iff {V E : Type*} [DecidableEq V] {r : ℕ}
    {H G : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {x v : Fin r → ℕ} {L : Finset V} :
    L ∈ largeCodegreeSets H G parts r₀ m b x v ↔
      L ∈ profileSubsets G parts v ∧ deltaBound H parts r₀ m b x v / 2 ≤ (codegree G L : ℝ) := by
  rw [largeCodegreeSets, mem_filter]

end Papers.arxiv_2108_06253
