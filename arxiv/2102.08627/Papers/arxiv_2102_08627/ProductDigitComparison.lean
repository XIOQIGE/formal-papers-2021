/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2102_08627.AllowableDigitSet
public import Papers.arxiv_2102_08627.AlternateBase

/-!
# Comparison Between Alternate-Base and Product-Base Digit-Set Expansions

This module formalizes Section 7.2 ("Comparison between $\boldsymbol{\beta}$-expansions and
$(\beta_{p-1}\cdots\beta_0, \Delta_{\boldsymbol{\beta}})$-expansions") of
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*,
`arXiv:2102.08627v1` (`Charlier-Cisternino-Dajani.tex`).

## Main declarations

1. **Product base, digit box, evaluation map $f_{\boldsymbol{\beta}}$, and digit set
   $\Delta_{\boldsymbol{\beta}}$**: `Papers.«arxiv-2102.08627».altBaseProd`,
   `Papers.«arxiv-2102.08627».altBaseProd_eq_baseProd`,
   `Papers.«arxiv-2102.08627».one_lt_altBaseProd`, `Papers.«arxiv-2102.08627».altDigitBox`,
   `Papers.«arxiv-2102.08627».altDigitEval`, `Papers.«arxiv-2102.08627».altDigitSet`,
   `Papers.«arxiv-2102.08627».card_altDigitSet_le`,
   `Papers.«arxiv-2102.08627».zero_mem_altDigitSet`,
   `Papers.«arxiv-2102.08627».one_mem_altDigitSet`,
   `Papers.«arxiv-2102.08627».one_le_of_mem_altDigitSet_pos`,
   `Papers.«arxiv-2102.08627».nonneg_of_mem_altDigitSet`,
   `Papers.«arxiv-2102.08627».digitMax_altDigitSet`,
   `Papers.«arxiv-2102.08627».digitBound_altDigitSet_eq_altMaxValue`,
   `Papers.«arxiv-2102.08627».dualDigitSet_altDigitSet`.
2. **Core comparison theorems**: `Papers.«arxiv-2102.08627».isAllowableDigitSet_altDigitSet`,
   `Papers.«arxiv-2102.08627».extAltBetaMap_iterate_p_snd_eq_of_isGreatest`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_le_extAltBetaMap_iterate_p`,
   `Papers.«arxiv-2102.08627».lazyAltBetaMap_iterate_p_le_lazyDigitMap`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_eq_extAltBetaMap_iff_lazy`,
   `Papers.«arxiv-2102.08627».IsLexMonotoneAltDigitEval`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_eq_extAltBetaMap_of_monotone`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_eq_lazyAltBetaMap_of_monotone`,
   `Papers.«arxiv-2102.08627».isLexMonotoneAltDigitEval_iff`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_eq_extAltBetaMap_finTwo`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_eq_comp_betaMap_finTwo`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_eq_lazyAltBetaMap_finTwo`.
3. **Worked examples and witnesses**: `Papers.«arxiv-2102.08627».goldenSqTripleBase`,
   `Papers.«arxiv-2102.08627».goldenSqrt5Base`, `Papers.«arxiv-2102.08627».threeHalvesFourBase`,
   `Papers.«arxiv-2102.08627».sqrt567Base` (non-monotonicity and coincidence/separation results),
   `Papers.«arxiv-2102.08627».altDigitSet_racine13Base`,
   `Papers.«arxiv-2102.08627».exists_isLexMonotoneAltDigitEval`, and
   `Papers.«arxiv-2102.08627».exists_not_isLexMonotoneAltDigitEval`.

## Source correspondence

Anchored to `Charlier-Cisternino-Dajani.tex` (Section 7.2,
lines 1737–2132):
* Digit set $\Delta_{\boldsymbol{\beta}} = \mathrm{im}(f_{\boldsymbol{\beta}})$:
  `Papers.«arxiv-2102.08627».altBaseProd`, `Papers.«arxiv-2102.08627».altDigitBox`,
  `Papers.«arxiv-2102.08627».altDigitEval`, `Papers.«arxiv-2102.08627».altDigitSet`,
  `Papers.«arxiv-2102.08627».card_altDigitSet_le`,
  `Papers.«arxiv-2102.08627».one_mem_altDigitSet`,
  `Papers.«arxiv-2102.08627».one_le_of_mem_altDigitSet_pos`,
  `Papers.«arxiv-2102.08627».dualDigitSet_altDigitSet`.
* Lemma 41: `Papers.«arxiv-2102.08627».isAllowableDigitSet_altDigitSet`.
* Lemma 42: `Papers.«arxiv-2102.08627».extAltBetaMap_iterate_p_snd_eq_of_isGreatest`.
* Proposition 43: `Papers.«arxiv-2102.08627».greedyDigitMap_le_extAltBetaMap_iterate_p`,
  `Papers.«arxiv-2102.08627».lazyAltBetaMap_iterate_p_le_lazyDigitMap`.
* Proposition 44:
  `Papers.«arxiv-2102.08627».greedyDigitMap_eq_extAltBetaMap_iff_lazy`.
* Theorem 45: `Papers.«arxiv-2102.08627».IsLexMonotoneAltDigitEval`,
  `Papers.«arxiv-2102.08627».greedyDigitMap_eq_extAltBetaMap_of_monotone`,
  `Papers.«arxiv-2102.08627».lazyDigitMap_eq_lazyAltBetaMap_of_monotone`.
* Proposition 50: `Papers.«arxiv-2102.08627».isLexMonotoneAltDigitEval_iff`.
* Corollary 51: `Papers.«arxiv-2102.08627».greedyDigitMap_eq_extAltBetaMap_finTwo`,
  `Papers.«arxiv-2102.08627».greedyDigitMap_eq_comp_betaMap_finTwo`,
  `Papers.«arxiv-2102.08627».lazyDigitMap_eq_lazyAltBetaMap_finTwo`.
* Worked examples (lines 1863, 1870, $(3/2, 3/2, 4)$ counterexample at line 1991, line 2031,
  `racine13Base` example at line 2080): `Papers.«arxiv-2102.08627».goldenSqTripleBase_greedy_ne`,
  `Papers.«arxiv-2102.08627».goldenSqrt5Base_greedy_ne_three_fourths`,
  `Papers.«arxiv-2102.08627».threeHalvesFourBase_greedy_eq`,
  `Papers.«arxiv-2102.08627».threeHalvesFourBase_lazy_eq`,
  `Papers.«arxiv-2102.08627».sqrt567Base_greedy_eq_on_unit`,
  `Papers.«arxiv-2102.08627».sqrt567Base_greedy_ne`,
  `Papers.«arxiv-2102.08627».altDigitSet_racine13Base`,
  `Papers.«arxiv-2102.08627».racine13Base_greedy_eq`,
  `Papers.«arxiv-2102.08627».racine13Base_lazy_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Dynamics

open Set
open scoped BigOperators

section ProductDigitSet

section BasicProdAndBox

variable {p : ℕ}

/-- Product base $\prod_{i=0}^{p-1} \beta_i$ associated to a length-$p$ alternate base `β`. -/
def altBaseProd (β : Fin p → ℝ) : ℝ := ∏ i : Fin p, β i

lemma altBaseProd_def (β : Fin p → ℝ) : altBaseProd β = ∏ i : Fin p, β i := rfl

/-- Digit box $\prod_{i=0}^{p-1} [\![0, \lceil \beta_i \rceil - 1]\!]$ of admissible $p$-tuples
for an alternate base `β`. -/
noncomputable def altDigitBox (β : Fin p → ℝ) : Finset (Fin p → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (Nat.ceil (β i))

lemma altDigitBox_def (β : Fin p → ℝ) :
    altDigitBox β = Fintype.piFinset fun i ↦ Finset.range (Nat.ceil (β i)) := rfl

@[simp, grind =] lemma mem_altDigitBox {β : Fin p → ℝ} {c : Fin p → ℕ} :
    c ∈ altDigitBox β ↔ ∀ i : Fin p, c i < Nat.ceil (β i) := by
  simp [altDigitBox_def]

lemma card_altDigitBox (β : Fin p → ℝ) :
    (altDigitBox β).card = ∏ i : Fin p, Nat.ceil (β i) := by
  simp [altDigitBox_def]

lemma zero_mem_altDigitBox {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    (0 : Fin p → ℕ) ∈ altDigitBox β :=
  mem_altDigitBox.mpr fun i ↦ Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))

private lemma maxTuple_mem_altDigitBox {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    (fun i : Fin p ↦ Nat.ceil (β i) - 1) ∈ altDigitBox β :=
  mem_altDigitBox.mpr fun i ↦
    Nat.sub_lt (Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))) zero_lt_one

end BasicProdAndBox

variable {p : ℕ} [NeZero p]

lemma altBaseProd_eq_baseProd (β : Fin p → ℝ) :
    altBaseProd β = baseProd (cyclicBase β) 0 p := by
  rw [altBaseProd_def, baseProd_def, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ (cyclicBase_fin_val β i).symm

lemma one_lt_altBaseProd {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) : 1 < altBaseProd β := by
  rw [altBaseProd_def]
  have h0 : (0 : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ 0
  rw [← Finset.mul_prod_erase _ _ h0]
  have hge : 1 ≤ ∏ i ∈ Finset.univ.erase (0 : Fin p), β i :=
    Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ (hβ i).le
  nlinarith [hβ 0]

lemma altBaseProd_pos {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) : 0 < altBaseProd β :=
  zero_lt_one.trans (one_lt_altBaseProd hβ)

/-- Digit evaluation map $f_{\boldsymbol{\beta}}(c_0, \ldots, c_{p-1}) =
\sum_{i=0}^{p-1} \beta_{p-1} \cdots \beta_{i+1} c_i$. -/
noncomputable def altDigitEval (β : Fin p → ℝ) (c : Fin p → ℕ) : ℝ :=
  ∑ i : Fin p, baseProd (cyclicBase β) (i.1 + 1) p * (c i : ℝ)

lemma altDigitEval_def (β : Fin p → ℝ) (c : Fin p → ℕ) :
    altDigitEval β c = ∑ i : Fin p, baseProd (cyclicBase β) (i.1 + 1) p * (c i : ℝ) := rfl

@[simp, grind =] lemma altDigitEval_zero (β : Fin p → ℝ) : altDigitEval β 0 = 0 := by
  simp [altDigitEval_def]

lemma altDigitEval_nonneg {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (c : Fin p → ℕ) :
    0 ≤ altDigitEval β c :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (baseProd_pos (cyclicBase_pos hβ) _ _).le (Nat.cast_nonneg _)

private lemma altDigitEval_mono_pointwise {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {c c' : Fin p → ℕ} (h : ∀ i, c i ≤ c' i) :
    altDigitEval β c ≤ altDigitEval β c' :=
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (baseProd_pos (cyclicBase_pos hβ) _ _).le

private lemma altDigitEval_sub_of_le (β : Fin p → ℝ) {c c' : Fin p → ℕ} (h : ∀ i, c i ≤ c' i) :
    altDigitEval β (fun i ↦ c' i - c i) = altDigitEval β c' - altDigitEval β c := by
  simp only [altDigitEval_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sub (h i), mul_sub]

/-- Associated real digit set $\Delta_{\boldsymbol{\beta}} = \mathrm{im}(f_{\boldsymbol{\beta}})$
for an alternate base `β`. -/
noncomputable def altDigitSet (β : Fin p → ℝ) : Finset ℝ :=
  (altDigitBox β).image (altDigitEval β)

lemma altDigitSet_def (β : Fin p → ℝ) :
    altDigitSet β = (altDigitBox β).image (altDigitEval β) := rfl

@[simp, grind =] lemma mem_altDigitSet {β : Fin p → ℝ} {d : ℝ} :
    d ∈ altDigitSet β ↔ ∃ c ∈ altDigitBox β, altDigitEval β c = d :=
  Finset.mem_image

lemma card_altDigitSet_le (β : Fin p → ℝ) :
    (altDigitSet β).card ≤ ∏ i : Fin p, Nat.ceil (β i) :=
  Finset.card_image_le.trans_eq (card_altDigitBox β)

lemma zero_mem_altDigitSet {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) : 0 ∈ altDigitSet β :=
  mem_altDigitSet.mpr ⟨0, zero_mem_altDigitBox hβ, altDigitEval_zero β⟩

lemma one_mem_altDigitSet {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) : 1 ∈ altDigitSet β := by
  let last : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) zero_lt_one⟩
  let c : Fin p → ℕ := Function.update 0 last 1
  refine mem_altDigitSet.mpr ⟨c, mem_altDigitBox.mpr fun i ↦ ?_, ?_⟩
  · by_cases hi : i = last
    · subst hi; simp only [c, Function.update_self]
      exact Nat.lt_ceil.mpr (by simpa using hβ last)
    · simp only [c, Function.update_of_ne hi, Pi.zero_apply]
      exact Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))
  · rw [altDigitEval_def, Finset.sum_eq_single last]
    · have hlast : last.1 + 1 = p := Nat.sub_add_cancel (NeZero.pos p)
      simp [c, hlast]
    · intro i _ hi; simp [c, hi]
    · intro h; exact absurd (Finset.mem_univ last) h

lemma one_le_of_mem_altDigitSet_pos {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {d : ℝ} (hd : d ∈ altDigitSet β) (hpos : 0 < d) : 1 ≤ d := by
  obtain ⟨c, _, rfl⟩ := mem_altDigitSet.mp hd
  obtain ⟨i, hi⟩ : ∃ i : Fin p, 1 ≤ c i := by
    by_contra h; push Not at h
    have hc : c = 0 := funext fun i ↦ Nat.lt_one_iff.mp (h i)
    exact hpos.ne' (by rw [hc, altDigitEval_zero])
  have hbp : 1 ≤ baseProd (cyclicBase β) (i.1 + 1) p := by
    rw [baseProd_def]
    exact Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k hk ↦ by
        rw [cyclicBase_fin_val β ⟨k, (Finset.mem_Ico.mp hk).2⟩]; exact (hβ _).le
  exact le_trans (by nlinarith [show (1 : ℝ) ≤ c i by exact_mod_cast hi])
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (baseProd_pos (cyclicBase_pos hβ) _ _).le
      (Nat.cast_nonneg _)) (Finset.mem_univ i))

lemma nonneg_of_mem_altDigitSet {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {d : ℝ} (hd : d ∈ altDigitSet β) : 0 ≤ d := by
  obtain ⟨c, _, rfl⟩ := mem_altDigitSet.mp hd
  exact altDigitEval_nonneg hβ c

lemma digitMax_altDigitSet {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    digitMax (altDigitSet β) = altDigitEval β (fun i ↦ Nat.ceil (β i) - 1) := by
  have hne : (altDigitSet β).Nonempty := ⟨0, zero_mem_altDigitSet hβ⟩
  rw [digitMax_of_nonempty hne]
  refine le_antisymm (Finset.max'_le _ _ _ fun d hd ↦ ?_)
    (Finset.le_max' _ _ (mem_altDigitSet.mpr ⟨_, maxTuple_mem_altDigitBox hβ, rfl⟩))
  obtain ⟨c, hc, rfl⟩ := mem_altDigitSet.mp hd
  exact altDigitEval_mono_pointwise hβ fun i ↦ Nat.le_sub_one_of_lt (mem_altDigitBox.mp hc i)

private lemma baseProd_cyclicBase_eq_prod_Ioi (β : Fin p → ℝ) (i : Fin p) :
    baseProd (cyclicBase β) (i.1 + 1) p = ∏ k ∈ Finset.Ioi i, β k := by
  rw [baseProd_def]
  refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩)
    (fun k hk ↦ Finset.mem_Ioi.mpr (Finset.mem_Ico.mp hk).1)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun k hk ↦ ⟨k.1, Finset.mem_Ico.mpr ⟨Finset.mem_Ioi.mp hk, k.2⟩, rfl⟩)
    (fun k hk ↦ ?_)
  exact cyclicBase_fin_val β ⟨k, (Finset.mem_Ico.mp hk).2⟩

/-- The upper endpoint $d_m / (\prod_i \beta_i - 1)$ of the $(\prod_i \beta_i,
\Delta_{\boldsymbol{\beta}})$-system coincides with $x_{\boldsymbol{\beta}}$. -/
theorem digitBound_altDigitSet_eq_altMaxValue {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    digitBound (altBaseProd β) (altDigitSet β) = altMaxValue β := by
  rw [digitBound_def, digitMax_altDigitSet hβ, altBaseProd_def, altMaxValue_eq_div hβ,
    altDigitEval_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [baseProd_cyclicBase_eq_prod_Ioi]

/-- The digit set $\Delta_{\boldsymbol{\beta}}$ is self-dual:
$\widetilde{\Delta_{\boldsymbol{\beta}}} = \Delta_{\boldsymbol{\beta}}$. -/
theorem dualDigitSet_altDigitSet {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    dualDigitSet (altDigitSet β) = altDigitSet β := by
  ext x
  rw [mem_dualDigitSet, mem_altDigitSet, digitMax_altDigitSet hβ]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_altDigitSet.mp hd
    have hle : ∀ i : Fin p, c i ≤ Nat.ceil (β i) - 1 :=
      fun i ↦ Nat.le_sub_one_of_lt (mem_altDigitBox.mp hc i)
    refine ⟨fun i ↦ (Nat.ceil (β i) - 1) - c i, mem_altDigitBox.mpr fun i ↦ ?_,
      altDigitEval_sub_of_le β hle⟩
    exact lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))) zero_lt_one)
  · rintro ⟨c, hc, rfl⟩
    have hle : ∀ i : Fin p, c i ≤ Nat.ceil (β i) - 1 :=
      fun i ↦ Nat.le_sub_one_of_lt (mem_altDigitBox.mp hc i)
    let c' : Fin p → ℕ := fun i ↦ (Nat.ceil (β i) - 1) - c i
    have hc' : c' ∈ altDigitBox β := mem_altDigitBox.mpr fun i ↦
      lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))) zero_lt_one)
    refine ⟨altDigitEval β c', mem_altDigitSet.mpr ⟨c', hc', rfl⟩, ?_⟩
    rw [altDigitEval_sub_of_le β hle, sub_sub_cancel]

end ProductDigitSet

section CoreComparisonTheorems

variable {p : ℕ} [NeZero p]

private lemma baseProd_cons (β : ℕ → ℝ) {k n : ℕ} (hk : k < n) :
    baseProd β k n = β k * baseProd β (k + 1) n := by
  have h1 := baseProd_mul_baseProd β (Nat.le_succ k) hk
  have h2 : baseProd β k (k + 1) = β k := by
    rw [baseProd_def, Nat.Ico_succ_singleton, Finset.prod_singleton]
  rw [h2] at h1
  exact h1.symm

private lemma baseProd_sub_tail_max_le_one {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    ∀ k : ℕ, k ≤ p →
      baseProd (cyclicBase β) k p -
        ∑ i ∈ Finset.Ico k p,
          baseProd (cyclicBase β) (i + 1) p * ((Nat.ceil (cyclicBase β i) - 1 : ℕ) : ℝ) ≤ 1 := by
  intro k hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing k with
  | zero =>
    have hkp : k = p := by omega
    subst hkp; simp
  | succ m ih =>
    have hlt : k < p := by omega
    have hle : k + 1 ≤ p := by omega
    have hstep := ih (k + 1) hle (by omega)
    have hsum : ∑ i ∈ Finset.Ico k p,
          baseProd (cyclicBase β) (i + 1) p * ((Nat.ceil (cyclicBase β i) - 1 : ℕ) : ℝ) =
        baseProd (cyclicBase β) (k + 1) p * ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) +
          ∑ i ∈ Finset.Ico (k + 1) p,
            baseProd (cyclicBase β) (i + 1) p * ((Nat.ceil (cyclicBase β i) - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ k) hle,
        Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hbp := baseProd_cons (cyclicBase β) hlt
    have hpos : 0 < baseProd (cyclicBase β) (k + 1) p := baseProd_pos (cyclicBase_pos hβ) _ _
    have hceil : cyclicBase β k - ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) ≤ 1 := by
      have hc := real_ceil_sub_one_add_one (cyclicBase_pos hβ k)
      linarith [Nat.le_ceil (cyclicBase β k)]
    have hmul : baseProd (cyclicBase β) k p -
        baseProd (cyclicBase β) (k + 1) p * ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) ≤
        baseProd (cyclicBase β) (k + 1) p := by
      rw [hbp]
      nlinarith
    linarith

/-- For any alternate base `β`, the digit set $\Delta_{\boldsymbol{\beta}}$ is an allowable
digit set for the product base $\prod_{i=0}^{p-1} \beta_i$. -/
theorem isAllowableDigitSet_altDigitSet {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsAllowableDigitSet (altBaseProd β) (altDigitSet β) := by
  have hne : (altDigitSet β).Nonempty := ⟨0, zero_mem_altDigitSet hβ⟩
  have hmin : (altDigitSet β).min' hne = 0 :=
    le_antisymm (Finset.min'_le _ 0 (zero_mem_altDigitSet hβ))
      (Finset.le_min' _ _ _ fun _ hd ↦ nonneg_of_mem_altDigitSet hβ hd)
  have hmax_pos : 0 < (altDigitSet β).max' hne :=
    zero_lt_one.trans_le (Finset.le_max' _ 1 (one_mem_altDigitSet hβ))
  refine ⟨one_lt_altBaseProd hβ, hne, hmin, hmax_pos, fun a ha b hb hab hgap ↦ ?_⟩
  have hbound_ge : (1 : ℝ) ≤ (altDigitSet β).max' hne / (altBaseProd β - 1) := by
    rw [← digitMax_of_nonempty hne, ← digitBound_def, digitBound_altDigitSet_eq_altMaxValue hβ]
    exact one_le_altMaxValue hβ
  suffices hba : b - a ≤ 1 from hba.trans hbound_ge
  let S : Finset (Lex (Fin p → ℕ)) :=
    ((altDigitBox β).filter fun c ↦ altDigitEval β c ≤ a).image toLex
  obtain ⟨c₀, hc₀_box, hc₀_eq⟩ := mem_altDigitSet.mp ha
  have hS : S.Nonempty := ⟨toLex c₀, Finset.mem_image.mpr
    ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_box, hc₀_eq.le⟩, rfl⟩⟩
  set cl := S.max' hS
  have hcl_mem := Finset.max'_mem S hS
  obtain ⟨c, hc_filt, hcl_eq⟩ := Finset.mem_image.mp hcl_mem
  have hc_box : c ∈ altDigitBox β := (Finset.mem_filter.mp hc_filt).1
  have hc_le_a : altDigitEval β c ≤ a := (Finset.mem_filter.mp hc_filt).2
  have hex_lt : ∃ i : Fin p, c i < Nat.ceil (β i) - 1 := by
    by_contra hno; push Not at hno
    have hmax_eq : c = fun i ↦ Nat.ceil (β i) - 1 := funext fun i ↦
      le_antisymm (Nat.le_sub_one_of_lt (mem_altDigitBox.mp hc_box i)) (hno i)
    have hmax_ge_b : b ≤ altDigitEval β c := by
      rw [hmax_eq, ← digitMax_altDigitSet hβ]
      exact le_digitMax hb
    linarith
  let J : Finset (Fin p) := Finset.univ.filter fun i ↦ c i < Nat.ceil (β i) - 1
  have hJ : J.Nonempty := let ⟨i, hi⟩ := hex_lt; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set j := J.max' hJ
  have hj_lt : c j < Nat.ceil (β j) - 1 := (Finset.mem_filter.mp (Finset.max'_mem J hJ)).2
  have hgt_j : ∀ i : Fin p, j < i → c i = Nat.ceil (β i) - 1 := fun i hi ↦ by
    refine le_antisymm (Nat.le_sub_one_of_lt (mem_altDigitBox.mp hc_box i)) ?_
    by_contra hlt
    exact (Finset.le_max' J i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩)).not_gt hi
  let c' : Fin p → ℕ := fun i ↦ if i < j then c i else if i = j then c j + 1 else 0
  have hc'_box : c' ∈ altDigitBox β := mem_altDigitBox.mpr fun i ↦ by
    dsimp only [c']
    split_ifs with h1 h2
    · exact mem_altDigitBox.mp hc_box i
    · subst h2; omega
    · exact Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))
  have hlex_lt : toLex c < toLex c' := by
    refine ⟨j, fun i hi ↦ ?_, ?_⟩
    · simp [c', hi]
    · simp [c']
  have ha_lt_c' : a < altDigitEval β c' := by
    by_contra hle; push Not at hle
    have hmem : toLex c' ∈ S := Finset.mem_image.mpr
      ⟨c', Finset.mem_filter.mpr ⟨hc'_box, hle⟩, rfl⟩
    have hle_max : toLex c' ≤ toLex c := hcl_eq ▸ Finset.le_max' S (toLex c') hmem
    exact hlex_lt.not_ge hle_max
  have hb_le_c' : b ≤ altDigitEval β c' := by
    by_contra hlt
    exact hgap (altDigitEval β c') (mem_altDigitSet.mpr ⟨c', hc'_box, rfl⟩)
      ⟨ha_lt_c', not_le.mp hlt⟩
  have hdiff : altDigitEval β c' - altDigitEval β c =
      baseProd (cyclicBase β) (j.1 + 1) p -
        ∑ i ∈ Finset.Ico (j.1 + 1) p,
          baseProd (cyclicBase β) (i + 1) p * ((Nat.ceil (cyclicBase β i) - 1 : ℕ) : ℝ) := by
    rw [altDigitEval_def, altDigitEval_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin p,
        baseProd (cyclicBase β) (i.1 + 1) p * (c' i : ℝ) -
          baseProd (cyclicBase β) (i.1 + 1) p * (c i : ℝ) =
        if i = j then baseProd (cyclicBase β) (j.1 + 1) p
        else if j < i then
          -(baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ))
        else 0 := fun i ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [c', hij, hij.ne, hij.not_gt]
      · simp [c', Nat.cast_add]; ring
      · simp [c', hji, hji.ne', hji.not_gt, hgt_j i hji]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase j,
          (if i = j then baseProd (cyclicBase β) (j.1 + 1) p
            else if j < i then
              -(baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ))
            else 0) =
        -(∑ i ∈ Finset.Ico (j.1 + 1) p,
          baseProd (cyclicBase β) (i + 1) p * ((Nat.ceil (cyclicBase β i) - 1 : ℕ) : ℝ)) := by
      have h1 : ∑ i ∈ Finset.univ.erase j,
            (if i = j then baseProd (cyclicBase β) (j.1 + 1) p
              else if j < i then
                -(baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ))
              else 0) =
          ∑ i ∈ Finset.Ioi j,
            -(baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_Ioi.mp hi).ne', Finset.mem_univ i⟩)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hji := Finset.mem_Ioi.mp hi
          simp [hji.ne', hji]
        · intro i hi hnot
          have hne_j := (Finset.mem_erase.mp hi).1
          have hnot_gt : ¬ j < i := fun h ↦ hnot (Finset.mem_Ioi.mpr h)
          simp [hne_j, hnot_gt]
      rw [h1, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨Finset.mem_Ioi.mp hi, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_Ioi.mpr (Finset.mem_Ico.mp hk).1, rfl⟩)
        (fun i _ ↦ by rw [cyclicBase_fin_val])
    rw [hrest, sub_eq_add_neg]
  have htele := baseProd_sub_tail_max_le_one hβ (j.1 + 1) j.2
  linarith

private lemma greedyTuple_isGreatest_altDigitBox {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : 0 ≤ x) :
    IsGreatest
      {c : Lex (Fin p → ℕ) |
        ofLex c ∈ altDigitBox β ∧ altDigitEval β (ofLex c) / altBaseProd β ≤ x}
      (toLex fun k : Fin p ↦ greedyDigit (cyclicBase β) x k.1) := by
  have hgt := greedyTuple_isGreatest (cyclicBase_one_lt hβ) hx p
  have hset : {c : Lex (Fin p → ℕ) |
      ofLex c ∈ altDigitBox β ∧ altDigitEval β (ofLex c) / altBaseProd β ≤ x} =
      {c : Lex (Fin p → ℕ) | (∀ k, c k < Nat.ceil (cyclicBase β k.1)) ∧
        (∑ k : Fin p, baseProd (cyclicBase β) (k.1 + 1) p * (c k : ℝ)) /
          baseProd (cyclicBase β) 0 p ≤ x} := by
    ext c
    simp only [Set.mem_ofPred_eq, mem_altDigitBox, altDigitEval_def, altBaseProd_eq_baseProd,
      cyclicBase_fin_val]
    rfl
  rw [hset]
  exact hgt

/-- Lexicographic characterization of the $p$-th iterate of the extended greedy alternate-base
transformation in terms of $f_{\boldsymbol{\beta}}$ and the product base. -/
theorem extAltBetaMap_iterate_p_snd_eq_of_isGreatest {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) {c : Lex (Fin p → ℕ)}
    (hc : IsGreatest
      {c : Lex (Fin p → ℕ) |
        ofLex c ∈ altDigitBox β ∧ altDigitEval β (ofLex c) / altBaseProd β ≤ x} c) :
    ((extAltBetaMap β)^[p] (0, x)).2 = altBaseProd β * x - altDigitEval β (ofLex c) := by
  rw [altBaseProd_eq_baseProd, altDigitEval_def]
  have hset : {c' : Lex (Fin p → ℕ) | (∀ k, c' k < Nat.ceil (cyclicBase β k.1)) ∧
      (∑ k : Fin p, baseProd (cyclicBase β) (k.1 + 1) p * (c' k : ℝ)) /
        baseProd (cyclicBase β) 0 p ≤ x} =
      {c' : Lex (Fin p → ℕ) |
        ofLex c' ∈ altDigitBox β ∧ altDigitEval β (ofLex c') / altBaseProd β ≤ x} := by
    ext c'
    simp only [Set.mem_ofPred_eq, mem_altDigitBox, altDigitEval_def, altBaseProd_eq_baseProd,
      cyclicBase_fin_val]
    rfl
  exact extAltBetaMap_iterate_snd_eq_of_isGreatest hβ hx p (hset ▸ hc)

/-- For every $x \in [0, x_{\boldsymbol{\beta}})$, the greedy product-base digit-set
transformation is bounded above by the $p$-th iterate of the extended greedy alternate-base
transformation. -/
theorem greedyDigitMap_le_extAltBetaMap_iterate_p {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) :
    greedyDigitMap (altBaseProd β) (altDigitSet β) x ≤ ((extAltBetaMap β)^[p] (0, x)).2 := by
  let c : Lex (Fin p → ℕ) := toLex fun k : Fin p ↦ greedyDigit (cyclicBase β) x k.1
  have hc : IsGreatest
      {c : Lex (Fin p → ℕ) |
        ofLex c ∈ altDigitBox β ∧ altDigitEval β (ofLex c) / altBaseProd β ≤ x} c :=
    greedyTuple_isGreatest_altDigitBox hβ hx.1
  rw [extAltBetaMap_iterate_p_snd_eq_of_isGreatest hβ hx hc, greedyDigitMap_apply]
  have hle : altDigitEval β (ofLex c) ≤ greedySetDigit (altBaseProd β) (altDigitSet β) x :=
    le_greedySetDigit (mem_altDigitSet.mpr ⟨ofLex c, hc.1.1, rfl⟩) hc.1.2
  linarith

private lemma nat_ceil_sub_floor_eq {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htm : t < (m : ℝ) + 1) :
    Nat.ceil ((m : ℝ) - t) = m - Nat.floor t := by
  set k := Nat.floor t
  have hk_le_t : (k : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt_k : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hk_lt : k < m + 1 := by
    have hkr : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hkr
  have hk_le_m : k ≤ m := by omega
  refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
  · rw [Nat.cast_sub hk_le_m]; linarith
  · by_cases hkm : m - k = 0
    · omega
    · have hsub : m - k = (m - k - 1) + 1 := by omega
      rw [hsub, Nat.add_one_le_iff, Nat.lt_ceil]
      have hcast : ((m - k - 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hk_le_m, Nat.cast_one]
      rw [hcast]; linarith

private lemma lazyAltBetaMap_conj_extAltBetaMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ extGreedyAltDomain β) :
    lazyAltBetaMap β (z.1, altMaxValue (shiftBase β z.1.1) - z.2) =
      ((extAltBetaMap β z).1,
        altMaxValue (shiftBase β (extAltBetaMap β z).1.1) - (extAltBetaMap β z).2) := by
  rcases z with ⟨i, y⟩
  rw [mem_extGreedyAltDomain_iff] at hz; dsimp only at hz
  have hbi0 : 0 < β i := zero_lt_one.trans (hβ i)
  have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ i.1
  rw [cyclicBase_fin_val] at hrec
  have hsh : shiftBase β (i + 1).1 = shiftBase β (i.1 + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, shiftBase_mod]
  rw [extAltBetaMap_apply]; dsimp only
  by_cases hy1 : y < 1
  · have hlt : altMaxValue (shiftBase β i.1) - 1 < altMaxValue (shiftBase β i.1) - y := by linarith
    rw [lazyAltBetaMap_of_lt β (z := (i, altMaxValue (shiftBase β i.1) - y)) hlt,
      extBetaMap_of_lt_one (β i) hy1, betaMap_apply, Int.fract]
    dsimp only; rw [hsh]
    have hnn : 0 ≤ β i * y := mul_nonneg hbi0.le hz.1
    have hfl : (⌊β i * y⌋ : ℝ) = (Nat.floor (β i * y) : ℝ) := by
      rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
        by exact_mod_cast Nat.lt_floor_add_one (β i * y)⟩, Int.cast_natCast]
    have harg : β i * (altMaxValue (shiftBase β i.1) - y) - altMaxValue (shiftBase β (i.1 + 1)) =
        ((Nat.ceil (β i) - 1 : ℕ) : ℝ) - β i * y := by linarith
    have hlt_m : β i * y < ((Nat.ceil (β i) - 1 : ℕ) : ℝ) + 1 := by
      rw [real_ceil_sub_one_add_one hbi0]
      exact (mul_lt_of_lt_one_right hbi0 hy1).trans_le (Nat.le_ceil (β i))
    have hceil := nat_ceil_sub_floor_eq hnn hlt_m
    have hfl_lt : Nat.floor (β i * y) < (Nat.ceil (β i) - 1) + 1 := by
      have hkr : (Nat.floor (β i * y) : ℝ) < (((Nat.ceil (β i) - 1) + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.floor_le hnn).trans_lt hlt_m
      exact_mod_cast hkr
    have hfl_le : Nat.floor (β i * y) ≤ Nat.ceil (β i) - 1 := by omega
    refine Prod.ext rfl ?_
    rw [harg, hceil, Nat.cast_sub hfl_le, hfl]
    linarith
  · have hle : altMaxValue (shiftBase β i.1) - y ≤ altMaxValue (shiftBase β i.1) - 1 := by
      linarith [not_lt.mp hy1]
    rw [lazyAltBetaMap_of_le β hle, extBetaMap_of_one_le _ (not_lt.mp hy1), hsh]
    refine Prod.ext rfl ?_
    linarith

private lemma lazyAltBetaMap_iterate_conj_extAltBetaMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ extGreedyAltDomain β) (n : ℕ) :
    (lazyAltBetaMap β)^[n] (z.1, altMaxValue (shiftBase β z.1.1) - z.2) =
      (((extAltBetaMap β)^[n] z).1,
        altMaxValue (shiftBase β ((extAltBetaMap β)^[n] z).1.1) -
          ((extAltBetaMap β)^[n] z).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact lazyAltBetaMap_conj_extAltBetaMap hβ
      ((mapsTo_extAltBetaMap_extGreedyAltDomain hβ).iterate n hz)

private lemma lazyAltBetaMap_iterate_p_snd_conj {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) :
    ((lazyAltBetaMap β)^[p] (0, x)).2 =
      altMaxValue β - ((extAltBetaMap β)^[p] (0, altMaxValue β - x)).2 := by
  have hy : ((0 : Fin p), altMaxValue β - x) ∈ extGreedyAltDomain β := by
    rw [mem_extGreedyAltDomain_iff]; dsimp only
    rw [Fin.val_zero, shiftBase_zero]
    exact ⟨sub_nonneg.mpr hx.2, sub_lt_self _ hx.1⟩
  have hconj := congrArg Prod.snd (lazyAltBetaMap_iterate_conj_extAltBetaMap hβ hy p)
  dsimp only at hconj
  have hfst : ((extAltBetaMap β)^[p] (0, altMaxValue β - x)).1 = 0 := by
    rw [extAltBetaMap_iterate_fst]; exact Fin.ext (by simp)
  rw [Fin.val_zero, shiftBase_zero, sub_sub_cancel, hfst, Fin.val_zero, shiftBase_zero] at hconj
  exact hconj

private lemma lazyDigitMap_altDigitSet_conj {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) :
    lazyDigitMap (altBaseProd β) (altDigitSet β) x =
      altMaxValue β - greedyDigitMap (altBaseProd β) (altDigitSet β) (altMaxValue β - x) := by
  have hallow := isAllowableDigitSet_altDigitSet hβ
  have hbd := digitBound_altDigitSet_eq_altMaxValue hβ
  have hy : altMaxValue β - x ∈ Ico 0 (digitBound (altBaseProd β) (altDigitSet β)) := by
    rw [hbd]; exact ⟨sub_nonneg.mpr hx.2, sub_lt_self _ hx.1⟩
  have hconj := lazyDigitMap_conj_greedyDigitMap hallow hy
  rw [dualDigitSet_altDigitSet hβ, digitConjMap_apply, digitConjMap_apply, hbd,
    sub_sub_cancel] at hconj
  exact hconj

private lemma lazyAltBetaMap_iterate_zero {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) :
    ((lazyAltBetaMap β)^[n] (0, 0)).2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hle : ((lazyAltBetaMap β)^[n] (0, 0)).2 ≤
        altMaxValue (shiftBase β ((lazyAltBetaMap β)^[n] (0, 0)).1.1) - 1 := by
      rw [ih]
      linarith [one_le_altMaxValue (shiftBase_one_lt hβ ((lazyAltBetaMap β)^[n] (0, 0)).1.1)]
    rw [lazyAltBetaMap_of_le β hle]; dsimp only; rw [ih, mul_zero]

/-- For every $x \in [0, x_{\boldsymbol{\beta}}]$, the $p$-th iterate of the lazy alternate-base
transformation is bounded above by the lazy product-base digit-set transformation. -/
theorem lazyAltBetaMap_iterate_p_le_lazyDigitMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Icc 0 (altMaxValue β)) :
    ((lazyAltBetaMap β)^[p] (0, x)).2 ≤ lazyDigitMap (altBaseProd β) (altDigitSet β) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [lazyAltBetaMap_iterate_zero hβ p, lazyDigitMap_apply, mul_zero, zero_sub]
    have h0 : lazySetDigit (altBaseProd β) (altDigitSet β) 0 = 0 := by
      rw [lazySetDigit_eq_iff ⟨0, zero_mem_altDigitSet hβ⟩ (one_lt_altBaseProd hβ)
        (by rw [digitBound_altDigitSet_eq_altMaxValue hβ]; exact hx.2)]
      refine ⟨zero_mem_altDigitSet hβ, ?_, fun e he _ ↦ nonneg_of_mem_altDigitSet hβ he⟩
      rw [zero_add, digitBound_altDigitSet_eq_altMaxValue hβ]
      exact div_nonneg hx.2 (altBaseProd_pos hβ).le
    rw [h0, neg_zero]
  · have hxIoc : x ∈ Ioc 0 (altMaxValue β) := ⟨hxpos, hx.2⟩
    rw [lazyAltBetaMap_iterate_p_snd_conj hβ hxIoc, lazyDigitMap_altDigitSet_conj hβ hxIoc]
    have hy : altMaxValue β - x ∈ Ico 0 (altMaxValue β) :=
      ⟨sub_nonneg.mpr hx.2, sub_lt_self _ hxpos⟩
    linarith [greedyDigitMap_le_extAltBetaMap_iterate_p hβ hy]

/-- The greedy transformations $T_{\prod \beta_i, \Delta_{\boldsymbol{\beta}}}$ and
$\pi_2 \circ T_{\boldsymbol{\beta}}^p \circ \delta_0$ coincide on $[0, x_{\boldsymbol{\beta}})$
if and only if the lazy transformations $L_{\prod \beta_i, \Delta_{\boldsymbol{\beta}}}$ and
$\pi_2 \circ L_{\boldsymbol{\beta}}^p \circ \delta_0$ coincide on
$(0, x_{\boldsymbol{\beta}}]$. -/
theorem greedyDigitMap_eq_extAltBetaMap_iff_lazy {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    (∀ x ∈ Ico 0 (altMaxValue β),
      greedyDigitMap (altBaseProd β) (altDigitSet β) x = ((extAltBetaMap β)^[p] (0, x)).2) ↔
    (∀ x ∈ Ioc 0 (altMaxValue β),
      lazyDigitMap (altBaseProd β) (altDigitSet β) x = ((lazyAltBetaMap β)^[p] (0, x)).2) := by
  constructor
  · intro hg x hx
    rw [lazyDigitMap_altDigitSet_conj hβ hx, lazyAltBetaMap_iterate_p_snd_conj hβ hx]
    have hy : altMaxValue β - x ∈ Ico 0 (altMaxValue β) := ⟨sub_nonneg.mpr hx.2, sub_lt_self _ hx.1⟩
    rw [hg _ hy]
  · intro hl y hy
    have hx : altMaxValue β - y ∈ Ioc 0 (altMaxValue β) := ⟨sub_pos.mpr hy.2, sub_le_self _ hy.1⟩
    have heq := hl _ hx
    rw [lazyDigitMap_altDigitSet_conj hβ hx, lazyAltBetaMap_iterate_p_snd_conj hβ hx,
      sub_sub_cancel] at heq
    linarith

/-- Predicate stating that the digit evaluation map $f_{\boldsymbol{\beta}}$ is non-decreasing
with respect to the lexicographic order on
$\prod_{i=0}^{p-1} [\![0, \lceil \beta_i \rceil - 1]\!]$. -/
def IsLexMonotoneAltDigitEval (β : Fin p → ℝ) : Prop :=
  ∀ c ∈ altDigitBox β, ∀ c' ∈ altDigitBox β,
    toLex c < toLex c' → altDigitEval β c ≤ altDigitEval β c'

lemma isLexMonotoneAltDigitEval_def (β : Fin p → ℝ) :
    IsLexMonotoneAltDigitEval β =
      (∀ c ∈ altDigitBox β, ∀ c' ∈ altDigitBox β,
        toLex c < toLex c' → altDigitEval β c ≤ altDigitEval β c') := rfl

@[simp, grind =] lemma isLexMonotoneAltDigitEval_forall_iff {β : Fin p → ℝ} :
    IsLexMonotoneAltDigitEval β ↔
      ∀ c : Fin p → ℕ, (∀ i, c i < Nat.ceil (β i)) →
        ∀ c' : Fin p → ℕ, (∀ i, c' i < Nat.ceil (β i)) →
          toLex c < toLex c' → altDigitEval β c ≤ altDigitEval β c' := by
  simp [IsLexMonotoneAltDigitEval]

lemma IsLexMonotoneAltDigitEval.le_of_le {β : Fin p → ℝ} (h : IsLexMonotoneAltDigitEval β)
    {c c' : Fin p → ℕ} (hc : c ∈ altDigitBox β) (hc' : c' ∈ altDigitBox β)
    (hle : toLex c ≤ toLex c') : altDigitEval β c ≤ altDigitEval β c' := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : c = c' := Equiv.injective toLex heq; rw [this]
  · exact h c hc c' hc' hlt

/-- If $f_{\boldsymbol{\beta}}$ is lexicographically non-decreasing, then the greedy
product-base digit-set transformation coincides with the $p$-th iterate of the extended greedy
alternate-base transformation on $[0, x_{\boldsymbol{\beta}})$. -/
theorem greedyDigitMap_eq_extAltBetaMap_of_monotone {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    (hmono : IsLexMonotoneAltDigitEval β) {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) :
    greedyDigitMap (altBaseProd β) (altDigitSet β) x = ((extAltBetaMap β)^[p] (0, x)).2 := by
  refine le_antisymm (greedyDigitMap_le_extAltBetaMap_iterate_p hβ hx) ?_
  let c : Lex (Fin p → ℕ) := toLex fun k : Fin p ↦ greedyDigit (cyclicBase β) x k.1
  have hc := greedyTuple_isGreatest_altDigitBox hβ hx.1
  rw [extAltBetaMap_iterate_p_snd_eq_of_isGreatest hβ hx hc, greedyDigitMap_apply]
  have hd_mem := greedySetDigit_mem (β := altBaseProd β) (zero_mem_altDigitSet hβ) hx.1
  have hd_le := greedySetDigit_div_le (β := altBaseProd β) (zero_mem_altDigitSet hβ) hx.1
  obtain ⟨c', hc'_box, hc'_eq⟩ := mem_altDigitSet.mp hd_mem
  have hlex : toLex c' ≤ c := hc.2 ⟨hc'_box, hc'_eq.symm ▸ hd_le⟩
  have hval : altDigitEval β c' ≤ altDigitEval β (ofLex c) :=
    hmono.le_of_le hc'_box hc.1.1 hlex
  linarith

/-- Lazy counterpart of `greedyDigitMap_eq_extAltBetaMap_of_monotone`: if
$f_{\boldsymbol{\beta}}$ is lexicographically non-decreasing, then the lazy transformations
coincide on $(0, x_{\boldsymbol{\beta}}]$. -/
theorem lazyDigitMap_eq_lazyAltBetaMap_of_monotone {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    (hmono : IsLexMonotoneAltDigitEval β) {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) :
    lazyDigitMap (altBaseProd β) (altDigitSet β) x = ((lazyAltBetaMap β)^[p] (0, x)).2 :=
  (greedyDigitMap_eq_extAltBetaMap_iff_lazy hβ).mp
    (fun _ hy ↦ greedyDigitMap_eq_extAltBetaMap_of_monotone hβ hmono hy) x hx

/-- Characterization of lexicographic monotonicity of $f_{\boldsymbol{\beta}}$: it is
non-decreasing if and only if for every $j \in [\![1, p - 2]\!]$,
$\sum_{i=j}^{p-1} \beta_{p-1}\cdots\beta_{i+1}(\lceil \beta_i \rceil - 1) \le
\beta_{p-1}\cdots\beta_j$. -/
theorem isLexMonotoneAltDigitEval_iff {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsLexMonotoneAltDigitEval β ↔
      ∀ j : Fin p, 1 ≤ j.1 → j.1 + 1 < p →
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1),
          baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ) ≤
            baseProd (cyclicBase β) j.1 p := by
  constructor
  · intro hmono j hj1 hj2
    let c : Fin p → ℕ := fun i ↦ if j.1 ≤ i.1 then Nat.ceil (β i) - 1 else 0
    let c' : Fin p → ℕ := fun i ↦ if i.1 = j.1 - 1 then 1 else 0
    have hc : c ∈ altDigitBox β := mem_altDigitBox.mpr fun i ↦ by
      dsimp only [c]; split_ifs
      · exact Nat.sub_lt (Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))) zero_lt_one
      · exact Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))
    have hc' : c' ∈ altDigitBox β := mem_altDigitBox.mpr fun i ↦ by
      dsimp only [c']; split_ifs
      · exact Nat.lt_ceil.mpr (by simpa using hβ i)
      · exact Nat.ceil_pos.mpr (zero_lt_one.trans (hβ i))
    have hlt : toLex c < toLex c' := by
      refine ⟨⟨j.1 - 1, by omega⟩, fun i hi ↦ ?_, ?_⟩
      · have hi' : i.1 < j.1 - 1 := hi
        simp only [Pi.toLex_apply, c, c', show ¬ j.1 ≤ i.1 by omega, show i.1 ≠ j.1 - 1 by omega,
          ↓reduceIte]
      · simp only [Pi.toLex_apply, c, c', show ¬ j.1 ≤ j.1 - 1 by omega, ↓reduceIte, zero_lt_one]
    have hle := hmono c hc c' hc' hlt
    have heval_c : altDigitEval β c =
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1),
          baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ) := by
      rw [altDigitEval_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; split_ifs <;> simp
    have heval_c' : altDigitEval β c' = baseProd (cyclicBase β) j.1 p := by
      rw [altDigitEval_def, Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin p)]
      · have hjj : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel hj1
        simp [c', hjj]
      · intro i _ hi
        have hne : i.1 ≠ j.1 - 1 := fun h ↦ hi (Fin.ext h)
        simp [c', hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [heval_c, heval_c'] at hle
  · intro hcond c hc c' hc' hlt
    obtain ⟨k, hk_eq, hk_lt⟩ := hlt
    by_cases hlast : k.1 + 1 = p
    · refine altDigitEval_mono_pointwise hβ fun i ↦ ?_
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact (hk_eq i hik).le
      · exact hk_lt.le
      · omega
    · have hk1 : k.1 + 1 < p := by omega
      let j : Fin p := ⟨k.1 + 1, hk1⟩
      have htail_le : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1),
            baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ) ≤
          baseProd (cyclicBase β) j.1 p := by
        by_cases hj2 : j.1 + 1 < p
        · exact hcond j (by dsimp [j]; omega) hj2
        · have hjp : j.1 = p - 1 := by omega
          have hfilt : Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1) = {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; exact le_rfl⟩
          rw [hfilt, Finset.sum_singleton]
          have hj_succ : j.1 + 1 = p := by omega
          rw [hj_succ, baseProd_self, one_mul,
            baseProd_cons (cyclicBase β) (show j.1 < p from j.2), hj_succ, baseProd_self,
            mul_one, cyclicBase_fin_val]
          have hc_lt : ((Nat.ceil (β j) - 1 : ℕ) : ℝ) < β j :=
            Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (zero_lt_one.trans (hβ j))) zero_lt_one)
          exact hc_lt.le
      have hsplit : ∀ f : Fin p → ℝ,
          ∑ i : Fin p, f i =
            (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 ≤ k.1), f i) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1), f i) := fun f ↦ by
        have hcomp : Finset.univ.filter (fun i : Fin p ↦ ¬ i.1 ≤ k.1) =
            Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega
        rw [← hcomp, Finset.sum_filter_add_sum_filter_not]
      rw [altDigitEval_def, altDigitEval_def, hsplit, hsplit]
      have hpref_diff :
          (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 ≤ k.1),
              baseProd (cyclicBase β) (i.1 + 1) p * (c i : ℝ)) +
            baseProd (cyclicBase β) j.1 p ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 ≤ k.1),
            baseProd (cyclicBase β) (i.1 + 1) p * (c' i : ℝ) := by
        have hk_mem : k ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 ≤ k.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem]
        have hEq : ∑ i ∈ (Finset.univ.filter (fun i : Fin p ↦ i.1 ≤ k.1)).erase k,
              baseProd (cyclicBase β) (i.1 + 1) p * (c i : ℝ) =
            ∑ i ∈ (Finset.univ.filter (fun i : Fin p ↦ i.1 ≤ k.1)).erase k,
              baseProd (cyclicBase β) (i.1 + 1) p * (c' i : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne := (Finset.mem_erase.mp hi).1
          have hle := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hik : i < k := lt_of_le_of_ne hle hne
          have hci : c i = c' i := hk_eq i hik
          rw [hci]
        have hck : (c k : ℝ) + 1 ≤ (c' k : ℝ) := by exact_mod_cast hk_lt
        have hbp_pos : 0 < baseProd (cyclicBase β) (k.1 + 1) p :=
          baseProd_pos (cyclicBase_pos hβ) _ _
        have hkj : j.1 = k.1 + 1 := rfl
        rw [hkj, hEq]; nlinarith
      have htail_c :
          ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1),
            baseProd (cyclicBase β) (i.1 + 1) p * (c i : ℝ) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1),
            baseProd (cyclicBase β) (i.1 + 1) p * ((Nat.ceil (β i) - 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (mem_altDigitBox.mp hc i)))
          (baseProd_pos (cyclicBase_pos hβ) _ _).le
      have htail_c'_nn :
          0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ j.1 ≤ i.1),
            baseProd (cyclicBase β) (i.1 + 1) p * (c' i : ℝ) :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (baseProd_pos (cyclicBase_pos hβ) _ _).le (Nat.cast_nonneg _)
      linarith

/-- Every length-`2` alternate base has a lexicographically non-decreasing digit evaluation map. -/
theorem isLexMonotoneAltDigitEval_finTwo {β : Fin 2 → ℝ} (hβ : ∀ i, 1 < β i) :
    IsLexMonotoneAltDigitEval β :=
  (isLexMonotoneAltDigitEval_iff hβ).mpr fun j hj1 hj2 ↦ by omega

/-- For any length-`2` alternate base, the greedy product-base digit-set transformation coincides
with the second iterate of the extended greedy alternate-base transformation on
$[0, x_{\boldsymbol{\beta}})$. -/
theorem greedyDigitMap_eq_extAltBetaMap_finTwo {β : Fin 2 → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) :
    greedyDigitMap (altBaseProd β) (altDigitSet β) x = ((extAltBetaMap β)^[2] (0, x)).2 :=
  greedyDigitMap_eq_extAltBetaMap_of_monotone hβ (isLexMonotoneAltDigitEval_finTwo hβ) hx

/-- For any length-`2` alternate base, the restriction of the greedy product-base digit-set
transformation to $[0, 1)$ equals the composition $T_{\beta_1} \circ T_{\beta_0}$. -/
theorem greedyDigitMap_eq_comp_betaMap_finTwo {β : Fin 2 → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ico 0 1) :
    greedyDigitMap (altBaseProd β) (altDigitSet β) x = betaMap (β 1) (betaMap (β 0) x) := by
  have hx' : x ∈ Ico 0 (altMaxValue β) := ⟨hx.1, hx.2.trans_le (one_le_altMaxValue hβ)⟩
  rw [greedyDigitMap_eq_extAltBetaMap_finTwo hβ hx',
    extAltBetaMap_iterate_eq_altBetaMap_iterate β (mem_greedyAltDomain_iff.mpr hx) 2]
  simp [Function.iterate_succ_apply']

/-- For any length-`2` alternate base, the lazy product-base digit-set transformation coincides
with the second iterate of the lazy alternate-base transformation on
$(0, x_{\boldsymbol{\beta}}]$. -/
theorem lazyDigitMap_eq_lazyAltBetaMap_finTwo {β : Fin 2 → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) :
    lazyDigitMap (altBaseProd β) (altDigitSet β) x = ((lazyAltBetaMap β)^[2] (0, x)).2 :=
  lazyDigitMap_eq_lazyAltBetaMap_of_monotone hβ (isLexMonotoneAltDigitEval_finTwo hβ) hx

end CoreComparisonTheorems

section WorkedExamples

private lemma altBaseProd_finThree (β : Fin 3 → ℝ) : altBaseProd β = β 0 * β 1 * β 2 := by
  rw [altBaseProd_def, Fin.prod_univ_three]

private lemma altDigitEval_finTwo (β : Fin 2 → ℝ) (c : Fin 2 → ℕ) :
    altDigitEval β c = β 1 * (c 0 : ℝ) + (c 1 : ℝ) := by
  rw [altDigitEval_def, Fin.sum_univ_two]
  have h1 : baseProd (cyclicBase β) 1 2 = β 1 := by
    rw [baseProd_def, Nat.Ico_succ_singleton, Finset.prod_singleton]; exact cyclicBase_fin_val β 1
  simp [h1]

private lemma altDigitEval_finThree (β : Fin 3 → ℝ) (c : Fin 3 → ℕ) :
    altDigitEval β c = β 1 * β 2 * (c 0 : ℝ) + β 2 * (c 1 : ℝ) + (c 2 : ℝ) := by
  rw [altDigitEval_def, Fin.sum_univ_three]
  have h1 : baseProd (cyclicBase β) 1 3 = β 1 * β 2 := by
    rw [baseProd_cons (cyclicBase β) (by norm_num : 1 < 3),
      baseProd_def, Nat.Ico_succ_singleton, Finset.prod_singleton]
    exact congrArg₂ (· * ·) (cyclicBase_fin_val β 1) (cyclicBase_fin_val β 2)
  have h2 : baseProd (cyclicBase β) 2 3 = β 2 := by
    rw [baseProd_def, Nat.Ico_succ_singleton, Finset.prod_singleton]; exact cyclicBase_fin_val β 2
  simp [h1, h2]

private lemma altDigitEval_div_mem_Ico {p : ℕ} [NeZero p] {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {c : Fin p → ℕ} (hc : c ∈ altDigitBox β) :
    altDigitEval β c / altBaseProd β ∈ Ico 0 (altMaxValue β) := by
  have hpos := altBaseProd_pos hβ
  refine ⟨div_nonneg (altDigitEval_nonneg hβ c) hpos.le, ?_⟩
  rw [← digitBound_altDigitSet_eq_altMaxValue hβ]
  have hmem : altDigitEval β c ∈ altDigitSet β := mem_altDigitSet.mpr ⟨c, hc, rfl⟩
  exact (div_le_div_of_nonneg_right (le_digitMax hmem) hpos.le).trans_lt
    (digitMax_div_lt_digitBound (one_lt_altBaseProd hβ)
      (isAllowableDigitSet_altDigitSet hβ).digitMax_pos)

private lemma greedyDigitMap_ne_extAltBetaMap_of_witness {p : ℕ} [NeZero p]
    {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β))
    {c₀ c₁ : Fin p → ℕ}
    (hc₀ : IsGreatest
      {c : Lex (Fin p → ℕ) |
        ofLex c ∈ altDigitBox β ∧ altDigitEval β (ofLex c) / altBaseProd β ≤ x} (toLex c₀))
    (hc₁_box : c₁ ∈ altDigitBox β) (hc₁_le : altDigitEval β c₁ / altBaseProd β ≤ x)
    (hlt : altDigitEval β c₀ < altDigitEval β c₁) :
    greedyDigitMap (altBaseProd β) (altDigitSet β) x ≠ ((extAltBetaMap β)^[p] (0, x)).2 := by
  rw [extAltBetaMap_iterate_p_snd_eq_of_isGreatest hβ hx hc₀, ofLex_toLex, greedyDigitMap_apply]
  have hge := le_greedySetDigit (mem_altDigitSet.mpr ⟨c₁, hc₁_box, rfl⟩) hc₁_le
  linarith

private lemma isGreatest_one_zero_zero_finThree {β : Fin 3 → ℝ} (hβ : ∀ i, 1 < β i) {x : ℝ}
    (hle : altDigitEval β ![1, 0, 0] ≤ x * altBaseProd β)
    (h2 : 2 < Nat.ceil (β 0) → x * altBaseProd β < 2 * (β 1 * β 2))
    (h1 : x * altBaseProd β < β 1 * β 2 + β 2) (h0 : x * altBaseProd β < β 1 * β 2 + 1) :
    IsGreatest
      {c : Lex (Fin 3 → ℕ) |
        ofLex c ∈ altDigitBox β ∧ altDigitEval β (ofLex c) / altBaseProd β ≤ x}
      (toLex ![1, 0, 0]) := by
  have hpos := altBaseProd_pos hβ
  have hb1 : 0 < β 1 := zero_lt_one.trans (hβ 1)
  have hb2 : 0 < β 2 := zero_lt_one.trans (hβ 2)
  have hbox : (![1, 0, 0] : Fin 3 → ℕ) ∈ altDigitBox β := mem_altDigitBox.mpr fun i ↦ by
    fin_cases i
    · exact Nat.lt_ceil.mpr (by simpa using hβ 0)
    · exact Nat.ceil_pos.mpr hb1
    · exact Nat.ceil_pos.mpr hb2
  refine ⟨⟨hbox, (div_le_iff₀ hpos).mpr hle⟩, fun c ⟨hc_box, hc_le⟩ ↦ not_lt.mp fun hlt ↦ ?_⟩
  have hval := (div_le_iff₀ hpos).mp hc_le
  rw [altDigitEval_finThree] at hval
  have hnn1 : (0 : ℝ) ≤ (ofLex c 1 : ℕ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ (ofLex c 2 : ℕ) := Nat.cast_nonneg _
  obtain ⟨m, hm_eq, hm_lt⟩ := hlt
  fin_cases m
  · have hlt0 : ofLex c 0 < Nat.ceil (β 0) := mem_altDigitBox.mp hc_box 0
    have hge2 : 2 ≤ ofLex c 0 := hm_lt
    have hge2r : (2 : ℝ) ≤ (ofLex c 0 : ℕ) := by exact_mod_cast hge2
    have hb12 : 0 < β 1 * β 2 := mul_pos hb1 hb2
    have := h2 (by omega); nlinarith
  · have h0' : ofLex c 0 = 1 := (hm_eq 0 (by decide)).symm
    have hge1 : (1 : ℝ) ≤ (ofLex c 1 : ℕ) := by exact_mod_cast hm_lt
    rw [h0'] at hval; push_cast at hval; nlinarith
  · have h0' : ofLex c 0 = 1 := (hm_eq 0 (by decide)).symm
    have h1' : ofLex c 1 = 0 := (hm_eq 1 (by decide)).symm
    have hge1 : (1 : ℝ) ≤ (ofLex c 2 : ℕ) := by exact_mod_cast hm_lt
    rw [h0', h1'] at hval; push_cast at hval; nlinarith

private lemma nat_ceil_eq_of_Ioc {x : ℝ} {n : ℕ} (h1 : ((n - 1 : ℕ) : ℝ) < x) (h2 : x ≤ (n : ℝ))
    (hn : 0 < n) : Nat.ceil x = n := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_
  have hsucc : n = (n - 1) + 1 := by omega
  rw [hsucc, Nat.add_one_le_iff, Nat.lt_ceil]; exact h1

private lemma lex_lt_finThree_zero {c c' : Fin 3 → ℕ} (h : c 0 < c' 0) : toLex c < toLex c' :=
  ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), h⟩

/-! ### Worked Example 1: $\boldsymbol{\beta} = (\varphi^2, \varphi^2, \varphi^2)$ -/

/-- The constant length-`3` alternate base $(\varphi^2, \varphi^2, \varphi^2)$. -/
noncomputable def goldenSqTripleBase : Fin 3 → ℝ :=
  ![Real.goldenRatio ^ 2, Real.goldenRatio ^ 2, Real.goldenRatio ^ 2]

lemma goldenSqTripleBase_def :
    goldenSqTripleBase = ![Real.goldenRatio ^ 2, Real.goldenRatio ^ 2, Real.goldenRatio ^ 2] := rfl

lemma isAlternateBase_goldenSqTripleBase : IsAlternateBase goldenSqTripleBase := by
  have hsq := Real.goldenRatio_sq; have h1 := Real.one_lt_goldenRatio
  exact ⟨by norm_num, fun i ↦ by fin_cases i <;> change 1 < Real.goldenRatio ^ 2 <;> linarith⟩

private lemma goldenSqTripleBase_ceil (i : Fin 3) : Nat.ceil (goldenSqTripleBase i) = 3 := by
  have hsq := Real.goldenRatio_sq
  have h3 : Nat.ceil (Real.goldenRatio ^ 2) = 3 :=
    nat_ceil_eq_of_Ioc (n := 3) (by norm_num; linarith [Real.one_lt_goldenRatio])
      (by norm_num; linarith [Real.goldenRatio_lt_two]) (by norm_num)
  fin_cases i <;> exact h3

/-- For $\boldsymbol{\beta} = (\varphi^2, \varphi^2, \varphi^2)$, we have
$f_{\boldsymbol{\beta}}(0, 2, 2) > f_{\boldsymbol{\beta}}(1, 0, 0)$. -/
theorem goldenSqTripleBase_eval_lt :
    altDigitEval goldenSqTripleBase ![1, 0, 0] < altDigitEval goldenSqTripleBase ![0, 2, 2] := by
  rw [altDigitEval_finThree, altDigitEval_finThree]
  simp only [goldenSqTripleBase_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]

/-- For $\boldsymbol{\beta} = (\varphi^2, \varphi^2, \varphi^2)$, $f_{\boldsymbol{\beta}}$ is not
lexicographically non-decreasing. -/
theorem not_isLexMonotoneAltDigitEval_goldenSqTripleBase :
    ¬ IsLexMonotoneAltDigitEval goldenSqTripleBase := fun h ↦ by
  have hc0 : (![0, 2, 2] : Fin 3 → ℕ) ∈ altDigitBox goldenSqTripleBase :=
    mem_altDigitBox.mpr fun i ↦ by rw [goldenSqTripleBase_ceil]; fin_cases i <;> norm_num
  have hc1 : (![1, 0, 0] : Fin 3 → ℕ) ∈ altDigitBox goldenSqTripleBase :=
    mem_altDigitBox.mpr fun i ↦ by rw [goldenSqTripleBase_ceil]; fin_cases i <;> norm_num
  linarith [h ![0, 2, 2] hc0 ![1, 0, 0] hc1 (lex_lt_finThree_zero (by norm_num)),
    goldenSqTripleBase_eval_lt]

/-- For $\boldsymbol{\beta} = (\varphi^2, \varphi^2, \varphi^2)$, the greedy product-base
transformation and $\pi_2 \circ T_{\boldsymbol{\beta}}^3 \circ \delta_0$ differ on
$[0, x_{\boldsymbol{\beta}})$. -/
theorem goldenSqTripleBase_greedy_ne :
    ∃ x ∈ Ico 0 (altMaxValue goldenSqTripleBase),
      greedyDigitMap (altBaseProd goldenSqTripleBase) (altDigitSet goldenSqTripleBase) x ≠
        ((extAltBetaMap goldenSqTripleBase)^[3] (0, x)).2 := by
  have hβ := isAlternateBase_goldenSqTripleBase.2
  have hpos := altBaseProd_pos hβ
  have hc1 : (![0, 2, 2] : Fin 3 → ℕ) ∈ altDigitBox goldenSqTripleBase :=
    mem_altDigitBox.mpr fun i ↦ by rw [goldenSqTripleBase_ceil]; fin_cases i <;> norm_num
  let x : ℝ := altDigitEval goldenSqTripleBase ![0, 2, 2] / altBaseProd goldenSqTripleBase
  have hx : x ∈ Ico 0 (altMaxValue goldenSqTripleBase) := altDigitEval_div_mem_Ico hβ hc1
  have hxm : x * altBaseProd goldenSqTripleBase = altDigitEval goldenSqTripleBase ![0, 2, 2] :=
    div_mul_cancel₀ _ hpos.ne'
  have hval : altDigitEval goldenSqTripleBase ![0, 2, 2] = 2 * Real.goldenRatio ^ 2 + 2 := by
    rw [altDigitEval_finThree]; simp [goldenSqTripleBase_def]; ring
  have hsq := Real.goldenRatio_sq; have h1 := Real.one_lt_goldenRatio
  refine ⟨x, hx, greedyDigitMap_ne_extAltBetaMap_of_witness hβ hx (c₀ := ![1, 0, 0])
    (c₁ := ![0, 2, 2]) ?_ hc1 le_rfl goldenSqTripleBase_eval_lt⟩
  refine isGreatest_one_zero_zero_finThree hβ (hxm ▸ goldenSqTripleBase_eval_lt.le)
    (fun _ ↦ ?_) ?_ ?_ <;>
    (rw [hxm, hval]; simp only [goldenSqTripleBase_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; nlinarith)

/-! ### Worked Example 2: $\boldsymbol{\beta} = (\varphi, \varphi, \sqrt{5})$ -/

/-- The length-`3` alternate base $(\varphi, \varphi, \sqrt{5})$. -/
noncomputable def goldenSqrt5Base : Fin 3 → ℝ := ![Real.goldenRatio, Real.goldenRatio, Real.sqrt 5]

lemma goldenSqrt5Base_def :
    goldenSqrt5Base = ![Real.goldenRatio, Real.goldenRatio, Real.sqrt 5] := rfl

private lemma sqrt5_tight_bounds : (2.23 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.24 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

lemma isAlternateBase_goldenSqrt5Base : IsAlternateBase goldenSqrt5Base := by
  refine ⟨by norm_num, fun i ↦ ?_⟩
  fin_cases i
  · exact Real.one_lt_goldenRatio
  · exact Real.one_lt_goldenRatio
  · simp [goldenSqrt5Base_def]; linarith [sqrt5_tight_bounds.1]

private lemma goldenSqrt5Base_ceils :
    Nat.ceil (goldenSqrt5Base 0) = 2 ∧
    Nat.ceil (goldenSqrt5Base 1) = 2 ∧
    Nat.ceil (goldenSqrt5Base 2) = 3 := by
  have hφ : Nat.ceil Real.goldenRatio = 2 :=
    nat_ceil_eq_of_Ioc (n := 2) (by norm_num; exact Real.one_lt_goldenRatio)
      (by norm_num; exact Real.goldenRatio_lt_two.le) (by norm_num)
  have hs : Nat.ceil (Real.sqrt 5) = 3 :=
    nat_ceil_eq_of_Ioc (n := 3) (by norm_num; linarith [sqrt5_tight_bounds.1])
      (by norm_num; linarith [sqrt5_tight_bounds.2]) (by norm_num)
  exact ⟨hφ, hφ, hs⟩

/-- For $\boldsymbol{\beta} = (\varphi, \varphi, \sqrt{5})$, we have
$f_{\boldsymbol{\beta}}(0, 1, 2) > f_{\boldsymbol{\beta}}(1, 0, 0)$. -/
theorem goldenSqrt5Base_eval_lt :
    altDigitEval goldenSqrt5Base ![1, 0, 0] < altDigitEval goldenSqrt5Base ![0, 1, 2] := by
  rw [altDigitEval_finThree, altDigitEval_finThree]
  simp only [goldenSqrt5Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hφ : 2 * Real.goldenRatio = 1 + Real.sqrt 5 := by rw [Real.goldenRatio]; ring
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith [sqrt5_tight_bounds.1]

/-- For $\boldsymbol{\beta} = (\varphi, \varphi, \sqrt{5})$, we have
$3 / 4 \in [0, x_{\boldsymbol{\beta}})$ and the two greedy transformations differ at $3 / 4$. -/
theorem goldenSqrt5Base_greedy_ne_three_fourths :
    (3 / 4 : ℝ) ∈ Ico 0 (altMaxValue goldenSqrt5Base) ∧
      greedyDigitMap (altBaseProd goldenSqrt5Base) (altDigitSet goldenSqrt5Base) (3 / 4) ≠
        ((extAltBetaMap goldenSqrt5Base)^[3] (0, 3 / 4)).2 := by
  have hβ := isAlternateBase_goldenSqrt5Base.2
  have hpos := altBaseProd_pos hβ
  have hx : (3 / 4 : ℝ) ∈ Ico 0 (altMaxValue goldenSqrt5Base) :=
    ⟨by norm_num, lt_of_lt_of_le (by norm_num) (one_le_altMaxValue hβ)⟩
  obtain ⟨hc0_eq, hc1_eq, hc2_eq⟩ := goldenSqrt5Base_ceils
  have hc1 : (![0, 1, 2] : Fin 3 → ℕ) ∈ altDigitBox goldenSqrt5Base :=
    mem_altDigitBox.mpr fun i ↦ by fin_cases i <;> simp [hc0_eq, hc1_eq, hc2_eq]
  have hφ : 2 * Real.goldenRatio = 1 + Real.sqrt 5 := by rw [Real.goldenRatio]; ring
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hprod : altBaseProd goldenSqrt5Base = (3 * Real.sqrt 5 + 5) / 2 := by
    rw [altBaseProd_finThree]
    simp only [goldenSqrt5Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsqφ : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
      rw [← sq, Real.goldenRatio_sq]
    rw [hsqφ]; nlinarith
  have hbd := sqrt5_tight_bounds
  have hc1_mul : altDigitEval goldenSqrt5Base ![0, 1, 2] ≤
      (3 / 4 : ℝ) * altBaseProd goldenSqrt5Base := by
    rw [altDigitEval_finThree, hprod]
    simp only [goldenSqrt5Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    linarith
  refine ⟨hx, greedyDigitMap_ne_extAltBetaMap_of_witness hβ hx (c₀ := ![1, 0, 0]) (c₁ := ![0, 1, 2])
    ?_ hc1 ((div_le_iff₀ hpos).mpr hc1_mul) goldenSqrt5Base_eval_lt⟩
  refine isGreatest_one_zero_zero_finThree hβ (goldenSqrt5Base_eval_lt.le.trans hc1_mul)
    (fun h ↦ by omega) ?_ ?_ <;>
    (rw [hprod]; simp only [goldenSqrt5Base_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; nlinarith)

/-! ### Worked Example 3 (`Ex : counterex`): $\boldsymbol{\beta} = (3 / 2, 3 / 2, 4)$ -/

/-- The length-`3` alternate base $(3 / 2, 3 / 2, 4)$. -/
noncomputable def threeHalvesFourBase : Fin 3 → ℝ := ![3 / 2, 3 / 2, 4]

lemma threeHalvesFourBase_def : threeHalvesFourBase = ![3 / 2, 3 / 2, 4] := rfl

lemma isAlternateBase_threeHalvesFourBase : IsAlternateBase threeHalvesFourBase :=
  ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [threeHalvesFourBase_def] <;> norm_num⟩

lemma altBaseProd_threeHalvesFourBase : altBaseProd threeHalvesFourBase = 9 := by
  rw [altBaseProd_finThree]; simp [threeHalvesFourBase_def]; norm_num

private lemma threeHalvesFourBase_ceils :
    Nat.ceil (threeHalvesFourBase 0) = 2 ∧
    Nat.ceil (threeHalvesFourBase 1) = 2 ∧
    Nat.ceil (threeHalvesFourBase 2) = 4 :=
  ⟨nat_ceil_eq_of_Ioc (n := 2) (by simp [threeHalvesFourBase_def]; norm_num)
      (by simp [threeHalvesFourBase_def]; norm_num) (by norm_num),
    nat_ceil_eq_of_Ioc (n := 2) (by simp [threeHalvesFourBase_def]; norm_num)
      (by simp [threeHalvesFourBase_def]; norm_num) (by norm_num),
    nat_ceil_eq_of_Ioc (n := 4) (by simp [threeHalvesFourBase_def]; norm_num)
      (by simp [threeHalvesFourBase_def]) (by norm_num)⟩

private lemma altDigitEval_threeHalvesFourBase (c : Fin 3 → ℕ) :
    altDigitEval threeHalvesFourBase c = ((6 * c 0 + 4 * c 1 + c 2 : ℕ) : ℝ) := by
  rw [altDigitEval_finThree]
  simp only [threeHalvesFourBase_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

private def threeHalvesCanonTuple (n : ℕ) : Fin 3 → ℕ :=
  if n < 4 then ![0, 0, n] else if n < 6 then ![0, 1, n - 4]
  else if n < 10 then ![1, 0, n - 6] else ![1, 1, n - 10]

private lemma threeHalvesCanonTuple_mem {n : ℕ} (hn : n < 14) :
    threeHalvesCanonTuple n ∈ altDigitBox threeHalvesFourBase := by
  obtain ⟨hc0, hc1, hc2⟩ := threeHalvesFourBase_ceils
  refine mem_altDigitBox.mpr fun i ↦ ?_
  dsimp only [threeHalvesCanonTuple]
  split_ifs <;> fin_cases i <;> simp [hc0, hc1, hc2] <;> omega

private lemma threeHalvesCanonTuple_eval {n : ℕ} (hn : n < 14) :
    altDigitEval threeHalvesFourBase (threeHalvesCanonTuple n) = (n : ℝ) := by
  rw [altDigitEval_threeHalvesFourBase]; dsimp only [threeHalvesCanonTuple]
  split_ifs <;> simp <;> norm_cast <;> omega

/-- For $\boldsymbol{\beta} = (3 / 2, 3 / 2, 4)$, the digit set is
$\Delta_{\boldsymbol{\beta}} = \{0, 1, \ldots, 13\}$. -/
theorem altDigitSet_threeHalvesFourBase :
    altDigitSet threeHalvesFourBase = (Finset.range 14).image Nat.cast := by
  obtain ⟨hc0, hc1, hc2⟩ := threeHalvesFourBase_ceils
  ext d; simp only [mem_altDigitSet, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨c, hc, hce⟩ ↦ ?_, fun ⟨n, hn, hne⟩ ↦
    ⟨threeHalvesCanonTuple n, threeHalvesCanonTuple_mem hn,
      (threeHalvesCanonTuple_eval hn).trans hne⟩⟩
  have h0 : c 0 < 2 := by simpa [hc0] using mem_altDigitBox.mp hc 0
  have h1 : c 1 < 2 := by simpa [hc1] using mem_altDigitBox.mp hc 1
  have h2 : c 2 < 4 := by simpa [hc2] using mem_altDigitBox.mp hc 2
  exact ⟨6 * c 0 + 4 * c 1 + c 2, by omega, hce ▸ (altDigitEval_threeHalvesFourBase c).symm⟩

/-- For $\boldsymbol{\beta} = (3 / 2, 3 / 2, 4)$, $f_{\boldsymbol{\beta}}(0, 1, 3) = 7 > 6 =
f_{\boldsymbol{\beta}}(1, 0, 0)$, so $f_{\boldsymbol{\beta}}$ is not non-decreasing. -/
theorem threeHalvesFourBase_not_monotone :
    altDigitEval threeHalvesFourBase ![0, 1, 3] = 7 ∧
    altDigitEval threeHalvesFourBase ![1, 0, 0] = 6 ∧
    ¬ IsLexMonotoneAltDigitEval threeHalvesFourBase := by
  obtain ⟨hc0, hc1, hc2⟩ := threeHalvesFourBase_ceils
  have h7 : altDigitEval threeHalvesFourBase ![0, 1, 3] = 7 := by
    rw [altDigitEval_threeHalvesFourBase]; norm_num
  have h6 : altDigitEval threeHalvesFourBase ![1, 0, 0] = 6 := by
    rw [altDigitEval_threeHalvesFourBase]; norm_num
  refine ⟨h7, h6, fun hmono ↦ ?_⟩
  have hm0 : (![0, 1, 3] : Fin 3 → ℕ) ∈ altDigitBox threeHalvesFourBase :=
    mem_altDigitBox.mpr fun i ↦ by fin_cases i <;> simp [hc0, hc1, hc2]
  have hm1 : (![1, 0, 0] : Fin 3 → ℕ) ∈ altDigitBox threeHalvesFourBase :=
    mem_altDigitBox.mpr fun i ↦ by fin_cases i <;> simp [hc0, hc1, hc2]
  linarith [hmono ![0, 1, 3] hm0 ![1, 0, 0] hm1 (lex_lt_finThree_zero (by norm_num))]

/-- Despite $f_{\boldsymbol{\beta}}$ not being non-decreasing, for
$\boldsymbol{\beta} = (3 / 2, 3 / 2, 4)$ the greedy transformations coincide on
$[0, x_{\boldsymbol{\beta}})$. -/
theorem threeHalvesFourBase_greedy_eq {x : ℝ}
    (hx : x ∈ Ico 0 (altMaxValue threeHalvesFourBase)) :
    greedyDigitMap (altBaseProd threeHalvesFourBase) (altDigitSet threeHalvesFourBase) x =
      ((extAltBetaMap threeHalvesFourBase)^[3] (0, x)).2 := by
  have hβ := isAlternateBase_threeHalvesFourBase.2
  obtain ⟨hc0, hc1, hc2⟩ := threeHalvesFourBase_ceils
  have hd_mem' : greedySetDigit (altBaseProd threeHalvesFourBase)
      (altDigitSet threeHalvesFourBase) x ∈ (Finset.range 14).image Nat.cast :=
    altDigitSet_threeHalvesFourBase ▸
      greedySetDigit_mem (β := altBaseProd threeHalvesFourBase) (zero_mem_altDigitSet hβ) hx.1
  have hd_le := greedySetDigit_div_le (β := altBaseProd threeHalvesFourBase)
    (zero_mem_altDigitSet hβ) hx.1
  obtain ⟨n, hn_mem, hn_eq⟩ := Finset.mem_image.mp hd_mem'
  have hn : n < 14 := Finset.mem_range.mp hn_mem
  have hc_gt : IsGreatest
      {c : Lex (Fin 3 → ℕ) |
        ofLex c ∈ altDigitBox threeHalvesFourBase ∧
          altDigitEval threeHalvesFourBase (ofLex c) / altBaseProd threeHalvesFourBase ≤ x}
      (toLex (threeHalvesCanonTuple n)) := by
    refine ⟨⟨threeHalvesCanonTuple_mem hn,
        by rw [ofLex_toLex, threeHalvesCanonTuple_eval hn, hn_eq]; exact hd_le⟩,
      fun c ⟨hc_box, hc_le⟩ ↦ not_lt.mp fun hlt ↦ ?_⟩
    set d := ofLex c
    have hle_d : altDigitEval threeHalvesFourBase d ≤ (n : ℝ) := by
      rw [hn_eq]; exact le_greedySetDigit (mem_altDigitSet.mpr ⟨d, hc_box, rfl⟩) hc_le
    rw [altDigitEval_threeHalvesFourBase] at hle_d
    have hnat : 6 * d 0 + 4 * d 1 + d 2 ≤ n := by exact_mod_cast hle_d
    have h0 : d 0 < 2 := by simpa [hc0] using mem_altDigitBox.mp hc_box 0
    have h1 : d 1 < 2 := by simpa [hc1] using mem_altDigitBox.mp hc_box 1
    have h2 : d 2 < 4 := by simpa [hc2] using mem_altDigitBox.mp hc_box 2
    obtain ⟨m, hm_eq, hm_lt⟩ := hlt
    have hm0 : ∀ h : (0 : Fin 3) < m, threeHalvesCanonTuple n 0 = d 0 := fun h ↦ hm_eq 0 h
    have hm1 : ∀ h : (1 : Fin 3) < m, threeHalvesCanonTuple n 1 = d 1 := fun h ↦ hm_eq 1 h
    have hm_lt' : threeHalvesCanonTuple n m < d m := hm_lt
    dsimp only [threeHalvesCanonTuple] at hm0 hm1 hm_lt'
    split_ifs at hm0 hm1 hm_lt' <;>
      (fin_cases m <;>
        [ (simp at hm_lt'; omega);
          (have h0e := hm0 (by decide); simp at h0e hm_lt'; omega);
          (have h0e := hm0 (by decide); have h1e := hm1 (by decide);
            simp at h0e h1e hm_lt'; omega) ])
  rw [extAltBetaMap_iterate_p_snd_eq_of_isGreatest hβ hx hc_gt, ofLex_toLex, greedyDigitMap_apply,
    threeHalvesCanonTuple_eval hn, hn_eq]

/-- For $\boldsymbol{\beta} = (3 / 2, 3 / 2, 4)$, the lazy transformations also coincide on
$(0, x_{\boldsymbol{\beta}}]$. -/
theorem threeHalvesFourBase_lazy_eq {x : ℝ}
    (hx : x ∈ Ioc 0 (altMaxValue threeHalvesFourBase)) :
    lazyDigitMap (altBaseProd threeHalvesFourBase) (altDigitSet threeHalvesFourBase) x =
      ((lazyAltBetaMap threeHalvesFourBase)^[3] (0, x)).2 :=
  (greedyDigitMap_eq_extAltBetaMap_iff_lazy isAlternateBase_threeHalvesFourBase.2).mp
    (fun _ hy ↦ threeHalvesFourBase_greedy_eq hy) x hx

/-! ### Worked Example 4: $\boldsymbol{\beta} = (\sqrt{5}/2, \sqrt{6}/2, \sqrt{7}/2)$ -/

/-- The length-`3` alternate base $(\sqrt{5}/2, \sqrt{6}/2, \sqrt{7}/2)$. -/
noncomputable def sqrt567Base : Fin 3 → ℝ :=
  ![Real.sqrt 5 / 2, Real.sqrt 6 / 2, Real.sqrt 7 / 2]

lemma sqrt567Base_def :
    sqrt567Base = ![Real.sqrt 5 / 2, Real.sqrt 6 / 2, Real.sqrt 7 / 2] := rfl

private lemma sqrt567_bounds :
    (2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3) ∧
    (2 < Real.sqrt 6 ∧ Real.sqrt 6 < 3) ∧
    (2 < Real.sqrt 7 ∧ Real.sqrt 7 < 3) :=
  ⟨⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩,
   ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩,
   ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩⟩

lemma isAlternateBase_sqrt567Base : IsAlternateBase sqrt567Base := by
  obtain ⟨⟨h5, _⟩, ⟨h6, _⟩, ⟨h7, _⟩⟩ := sqrt567_bounds
  exact ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [sqrt567Base_def] <;> linarith⟩

private lemma sqrt567Base_ceil (i : Fin 3) : Nat.ceil (sqrt567Base i) = 2 := by
  obtain ⟨⟨h5l, h5u⟩, ⟨h6l, h6u⟩, ⟨h7l, h7u⟩⟩ := sqrt567_bounds
  fin_cases i <;>
    exact nat_ceil_eq_of_Ioc (n := 2) (by simp [sqrt567Base_def]; linarith)
      (by simp [sqrt567Base_def]; linarith) (by norm_num)

private lemma sqrt567Base_prod_lt_two : altBaseProd sqrt567Base < 2 := by
  rw [altBaseProd_finThree]
  simp only [sqrt567Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : (Real.sqrt 5 * Real.sqrt 6 * Real.sqrt 7) ^ 2 = 210 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 ≤ Real.sqrt 5 * Real.sqrt 6 * Real.sqrt 7 := by positivity
  nlinarith

/-- For $\boldsymbol{\beta} = (\sqrt{5}/2, \sqrt{6}/2, \sqrt{7}/2)$, we have
$f_{\boldsymbol{\beta}}(0, 1, 1) > f_{\boldsymbol{\beta}}(1, 0, 0)$. -/
theorem sqrt567Base_eval_lt :
    altDigitEval sqrt567Base ![1, 0, 0] < altDigitEval sqrt567Base ![0, 1, 1] := by
  rw [altDigitEval_finThree, altDigitEval_finThree]
  simp only [sqrt567Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_zero, Nat.cast_one]
  have hsq : (Real.sqrt 6 * Real.sqrt 7) ^ 2 = 42 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [sqrt567_bounds.2.1.1, sqrt567_bounds.2.2.1]

/-- For $\boldsymbol{\beta} = (\sqrt{5}/2, \sqrt{6}/2, \sqrt{7}/2)$, the two greedy
transformations coincide on $[0, 1)$. -/
theorem sqrt567Base_greedy_eq_on_unit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    greedyDigitMap (altBaseProd sqrt567Base) (altDigitSet sqrt567Base) x =
      ((extAltBetaMap sqrt567Base)^[3] (0, x)).2 := by
  have hβ := isAlternateBase_sqrt567Base.2
  have hpos := altBaseProd_pos hβ
  have hx' : x ∈ Ico 0 (altMaxValue sqrt567Base) := ⟨hx.1, hx.2.trans_le (one_le_altMaxValue hβ)⟩
  refine le_antisymm (greedyDigitMap_le_extAltBetaMap_iterate_p hβ hx') ?_
  let c : Lex (Fin 3 → ℕ) := toLex fun k : Fin 3 ↦ greedyDigit (cyclicBase sqrt567Base) x k.1
  have hc := greedyTuple_isGreatest_altDigitBox hβ hx.1
  rw [extAltBetaMap_iterate_p_snd_eq_of_isGreatest hβ hx' hc, greedyDigitMap_apply]
  have hd_mem := greedySetDigit_mem (β := altBaseProd sqrt567Base) (zero_mem_altDigitSet hβ) hx.1
  have hd_le := greedySetDigit_div_le (β := altBaseProd sqrt567Base) (zero_mem_altDigitSet hβ) hx.1
  obtain ⟨c', hc'_box, hc'_eq⟩ := mem_altDigitSet.mp hd_mem
  have hlex : toLex c' ≤ c := hc.2 ⟨hc'_box, hc'_eq.symm ▸ hd_le⟩
  have hc'_lt2 : altDigitEval sqrt567Base c' < 2 := by
    have h1 := (div_le_iff₀ hpos).mp (hc'_eq.symm ▸ hd_le)
    nlinarith [hx.2, sqrt567Base_prod_lt_two]
  have hval : altDigitEval sqrt567Base c' ≤ altDigitEval sqrt567Base (ofLex c) := by
    set d := ofLex c
    rcases eq_or_lt_of_le hlex with heq | ⟨m, hm_eq, hm_lt⟩
    · have : c' = d := Equiv.injective toLex heq; rw [this]
    · have hc'_lt : ∀ i : Fin 3, c' i < 2 := fun i ↦ by
        rw [← sqrt567Base_ceil i]; exact mem_altDigitBox.mp hc'_box i
      have hd_lt : ∀ i : Fin 3, d i < 2 := fun i ↦ by
        rw [← sqrt567Base_ceil i]; exact mem_altDigitBox.mp hc.1.1 i
      obtain ⟨_, ⟨h6l, _⟩, ⟨h7l, _⟩⟩ := sqrt567_bounds
      have heval : ∀ t : Fin 3 → ℕ, altDigitEval sqrt567Base t =
          (Real.sqrt 6 / 2) * (Real.sqrt 7 / 2) * (t 0 : ℝ) +
            (Real.sqrt 7 / 2) * (t 1 : ℝ) + (t 2 : ℝ) := fun t ↦ by
        rw [altDigitEval_finThree]
        simp only [sqrt567Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [heval] at hc'_lt2 ⊢; rw [heval]
      have hd1_nn : (0 : ℝ) ≤ (d 1 : ℕ) := Nat.cast_nonneg _
      have hd2_nn : (0 : ℝ) ≤ (d 2 : ℕ) := Nat.cast_nonneg _
      have h0' := hc'_lt 0; have h1' := hc'_lt 1; have h2' := hc'_lt 2
      have h0 := hd_lt 0; have h1 := hd_lt 1; have h2 := hd_lt 2
      have hm_lt' : c' m < d m := hm_lt
      fin_cases m
      · have hc'0 : c' 0 = 0 := by change c' 0 < d 0 at hm_lt'; omega
        have hd0 : d 0 = 1 := by change c' 0 < d 0 at hm_lt'; omega
        have hnot11 : c' 1 = 0 ∨ c' 2 = 0 := by
          by_contra h; push Not at h
          have : c' 1 = 1 := by omega
          have : c' 2 = 1 := by omega
          rw [hc'0, ‹c' 1 = 1›, ‹c' 2 = 1›] at hc'_lt2; push_cast at hc'_lt2; linarith
        rcases hnot11 with h10 | h20
        · have hc'2_le : (c' 2 : ℝ) ≤ 1 := by exact_mod_cast (show c' 2 ≤ 1 by omega)
          rw [hc'0, h10, hd0]; push_cast; nlinarith
        · have hc'1_le : (c' 1 : ℝ) ≤ 1 := by exact_mod_cast (show c' 1 ≤ 1 by omega)
          rw [hc'0, h20, hd0]; push_cast; nlinarith
      · have h0eq : c' 0 = d 0 := hm_eq 0 (by decide)
        have hc'1 : c' 1 = 0 := by change c' 1 < d 1 at hm_lt'; omega
        have hd1 : d 1 = 1 := by change c' 1 < d 1 at hm_lt'; omega
        have hc'2_le : (c' 2 : ℝ) ≤ 1 := by exact_mod_cast (show c' 2 ≤ 1 by omega)
        rw [h0eq, hc'1, hd1]; push_cast; nlinarith
      · have h0eq : c' 0 = d 0 := hm_eq 0 (by decide)
        have h1eq : c' 1 = d 1 := hm_eq 1 (by decide)
        have hc'2 : (c' 2 : ℝ) ≤ (d 2 : ℝ) := by exact_mod_cast (le_of_lt hm_lt')
        rw [h0eq, h1eq]; linarith
  linarith

/-- For $\boldsymbol{\beta} = (\sqrt{5}/2, \sqrt{6}/2, \sqrt{7}/2)$, the two greedy
transformations differ on the entire interval
$[f_{\boldsymbol{\beta}}(0, 1, 1) / \prod \beta_i,
  f_{\boldsymbol{\beta}}(1, 0, 1) / \prod \beta_i)
\subseteq [0, x_{\boldsymbol{\beta}})$. -/
theorem sqrt567Base_greedy_ne {x : ℝ}
    (hx : x ∈ Ico (altDigitEval sqrt567Base ![0, 1, 1] / altBaseProd sqrt567Base)
        (altDigitEval sqrt567Base ![1, 0, 1] / altBaseProd sqrt567Base)) :
    x ∈ Ico 0 (altMaxValue sqrt567Base) ∧
      greedyDigitMap (altBaseProd sqrt567Base) (altDigitSet sqrt567Base) x ≠
        ((extAltBetaMap sqrt567Base)^[3] (0, x)).2 := by
  have hβ := isAlternateBase_sqrt567Base.2
  have hpos := altBaseProd_pos hβ
  have hc1 : (![0, 1, 1] : Fin 3 → ℕ) ∈ altDigitBox sqrt567Base :=
    mem_altDigitBox.mpr fun i ↦ by rw [sqrt567Base_ceil]; fin_cases i <;> norm_num
  have hc2 : (![1, 0, 1] : Fin 3 → ℕ) ∈ altDigitBox sqrt567Base :=
    mem_altDigitBox.mpr fun i ↦ by rw [sqrt567Base_ceil]; fin_cases i <;> norm_num
  have hx_mem : x ∈ Ico 0 (altMaxValue sqrt567Base) :=
    ⟨(altDigitEval_div_mem_Ico hβ hc1).1.trans hx.1,
      hx.2.trans (altDigitEval_div_mem_Ico hβ hc2).2⟩
  obtain ⟨_, _, ⟨h7l, _⟩⟩ := sqrt567_bounds
  have hx_lo : altDigitEval sqrt567Base ![0, 1, 1] ≤ x * altBaseProd sqrt567Base :=
    (div_le_iff₀ hpos).mp hx.1
  have hx_hi : x * altBaseProd sqrt567Base < altDigitEval sqrt567Base ![1, 0, 1] :=
    (lt_div_iff₀ hpos).mp hx.2
  rw [altDigitEval_finThree] at hx_hi
  simp only [sqrt567Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_zero, Nat.cast_one] at hx_hi
  refine ⟨hx_mem, greedyDigitMap_ne_extAltBetaMap_of_witness hβ hx_mem (c₀ := ![1, 0, 0])
    (c₁ := ![0, 1, 1]) ?_ hc1 hx.1 sqrt567Base_eval_lt⟩
  refine isGreatest_one_zero_zero_finThree hβ (sqrt567Base_eval_lt.le.trans hx_lo)
    (fun h ↦ by rw [sqrt567Base_ceil 0] at h; omega) ?_ ?_ <;>
    (simp only [sqrt567Base_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
      linarith)

/-! ### Worked Example 5 (`Ex : TBsquared13`): `racine13Base` -/

private lemma racine13Base_ceils' :
    Nat.ceil (racine13Base 0) = 3 ∧ Nat.ceil (racine13Base 1) = 2 := by
  have h3 : (3 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h4 : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨nat_ceil_eq_of_Ioc (n := 3) (by simp [racine13Base_def]; linarith)
      (by simp [racine13Base_def]; linarith) (by norm_num),
    nat_ceil_eq_of_Ioc (n := 2) (by simp [racine13Base_def]; linarith)
      (by simp [racine13Base_def]; linarith) (by norm_num)⟩

/-- For `racine13Base`, the digit set is
$\Delta_{\boldsymbol{\beta}} = \{0, 1, \beta_1, \beta_1 + 1, 2\beta_1, 2\beta_1 + 1\}$. -/
theorem altDigitSet_racine13Base :
    altDigitSet racine13Base =
      {0, 1, racine13Base 1, racine13Base 1 + 1,
        2 * racine13Base 1, 2 * racine13Base 1 + 1} := by
  obtain ⟨hc0, hc1⟩ := racine13Base_ceils'
  ext d; simp only [mem_altDigitSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [altDigitEval_finTwo]
    have h0 : c 0 < 3 := by simpa [hc0] using mem_altDigitBox.mp hc 0
    have h1 : c 1 < 2 := by simpa [hc1] using mem_altDigitBox.mp hc 1
    interval_cases c 0 <;> interval_cases c 1 <;> push_cast <;> ring_nf <;> tauto
  · have hbox : ∀ a b, a < 3 → b < 2 → (![a, b] : Fin 2 → ℕ) ∈ altDigitBox racine13Base :=
      fun a b ha hb ↦ mem_altDigitBox.mpr fun i ↦ by fin_cases i <;> simp [hc0, hc1, ha, hb]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨![0, 0], hbox 0 0 (by omega) (by omega), by rw [altDigitEval_finTwo]; simp⟩
    · exact ⟨![0, 1], hbox 0 1 (by omega) (by omega), by rw [altDigitEval_finTwo]; simp⟩
    · exact ⟨![1, 0], hbox 1 0 (by omega) (by omega), by rw [altDigitEval_finTwo]; simp⟩
    · exact ⟨![1, 1], hbox 1 1 (by omega) (by omega), by rw [altDigitEval_finTwo]; simp⟩
    · exact ⟨![2, 0], hbox 2 0 (by omega) (by omega), by rw [altDigitEval_finTwo]; simp; ring⟩
    · exact ⟨![2, 1], hbox 2 1 (by omega) (by omega), by rw [altDigitEval_finTwo]; simp; ring⟩

/-- For `racine13Base`, the greedy product-base transformation coincides with
$\pi_2 \circ T_{\boldsymbol{\beta}}^2 \circ \delta_0$ on $[0, x_{\boldsymbol{\beta}})$. -/
theorem racine13Base_greedy_eq {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue racine13Base)) :
    greedyDigitMap (altBaseProd racine13Base) (altDigitSet racine13Base) x =
      ((extAltBetaMap racine13Base)^[2] (0, x)).2 :=
  greedyDigitMap_eq_extAltBetaMap_finTwo isAlternateBase_racine13Base.2 hx

/-- For `racine13Base`, the lazy product-base transformation coincides with
$\pi_2 \circ L_{\boldsymbol{\beta}}^2 \circ \delta_0$ on $(0, x_{\boldsymbol{\beta}}]$. -/
theorem racine13Base_lazy_eq {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue racine13Base)) :
    lazyDigitMap (altBaseProd racine13Base) (altDigitSet racine13Base) x =
      ((lazyAltBetaMap racine13Base)^[2] (0, x)).2 :=
  lazyDigitMap_eq_lazyAltBetaMap_finTwo isAlternateBase_racine13Base.2 hx

/-! ### Non-vacuity and Non-tautology Witnesses -/

/-- Non-vacuity witness: there exists a nontrivial alternate base whose digit evaluation map is
lexicographically non-decreasing. -/
theorem exists_isLexMonotoneAltDigitEval :
    ∃ β : Fin 2 → ℝ, IsAlternateBase β ∧ IsLexMonotoneAltDigitEval β :=
  ⟨![2, 3], isAlternateBase_two_three,
    isLexMonotoneAltDigitEval_finTwo isAlternateBase_two_three.2⟩

/-- Non-vacuity `Fin 3` witness: for $\boldsymbol{\beta} = (2, 2, 2)$,
$f_{\boldsymbol{\beta}}$ is lexicographically non-decreasing, exercising the $p \ge 3$
characterization condition at $j = 1$ ($2 + 1 \le 4$). -/
theorem isLexMonotoneAltDigitEval_two_two_two :
    IsLexMonotoneAltDigitEval (![(2 : ℝ), 2, 2]) := by
  let β : Fin 3 → ℝ := ![2, 2, 2]
  change IsLexMonotoneAltDigitEval β
  have hβ : ∀ i, 1 < β i := fun i ↦ by fin_cases i <;> simp [β]
  refine (isLexMonotoneAltDigitEval_iff hβ).mpr fun j hj1 hj2 ↦ ?_
  have hj : j = 1 := Fin.ext (by simp; omega)
  subst hj
  have hceil : ∀ i : Fin 3, Nat.ceil (β i) = 2 := fun i ↦
    nat_ceil_eq_of_Ioc (n := 2) (by fin_cases i <;> simp [β])
      (by fin_cases i <;> simp [β]) (by norm_num)
  have hb1 : baseProd (cyclicBase β) 1 3 = 4 := by
    rw [baseProd_cons _ (by norm_num), baseProd_def, Nat.Ico_succ_singleton,
      Finset.prod_singleton, show cyclicBase β 1 = β 1 from cyclicBase_fin_val β 1,
      show cyclicBase β (1 + 1) = β 2 from cyclicBase_fin_val β 2]; simp [β]; norm_num
  have hb2 : baseProd (cyclicBase β) 2 3 = 2 := by
    rw [baseProd_def, Nat.Ico_succ_singleton, Finset.prod_singleton,
      show cyclicBase β 2 = β 2 from cyclicBase_fin_val β 2]; simp [β]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [hb1, hb2, hceil, baseProd_self]; norm_num

/-- Non-vacuity `Fin 3` witness: there exists a length-`3` alternate base whose digit evaluation
map is lexicographically non-decreasing. -/
theorem exists_isLexMonotoneAltDigitEval_finThree :
    ∃ β : Fin 3 → ℝ, IsAlternateBase β ∧ IsLexMonotoneAltDigitEval β :=
  ⟨![2, 2, 2], ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
    isLexMonotoneAltDigitEval_two_two_two⟩

/-- Non-tautology witness: there exists a nontrivial alternate base whose digit evaluation map
fails to be lexicographically non-decreasing. -/
theorem exists_not_isLexMonotoneAltDigitEval :
    ∃ β : Fin 3 → ℝ, IsAlternateBase β ∧ ¬ IsLexMonotoneAltDigitEval β :=
  ⟨goldenSqTripleBase, isAlternateBase_goldenSqTripleBase,
    not_isLexMonotoneAltDigitEval_goldenSqTripleBase⟩

end WorkedExamples

end Papers.arxiv_2102_08627
