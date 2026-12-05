module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A multiplicative measure on
   the positive real axis", arXiv:2106.02784, https://arxiv.org/abs/2106.02784. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Preliminaries on Single and Double Infinite Products of Real Numbers ≥ 1

This module formalizes Section 2 (Preliminaries) of Pablo Rocha, *A multiplicative measure on the
positive real axis* (`arXiv:2106.02784`, `main.tex`, lines
100–296), developing the elementary convergence, monotonicity, rearrangement, logarithm, and
iterated-product theory for single and double infinite products of real numbers `≥ 1` (and
extended products in `ℝ≥0∞`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2106_02784`:

- **Single partial products and sequential convergence**:
  - `partialProd`, `partialProd_def`, `partialProd_zero`, `partialProd_succ`, `partialProd_pos`,
    `one_le_partialProd`, `monotone_partialProd_of_one_le`.
  - `ConvergesSeqProd`, `convergesSeqProd_def`, `convergesSeqProd_iff`,
    `ConvergesSeqProd.unique`, `ConvergesSeqProd.tendsto_one`.
  - `IsConvergentSeqProd`, `isConvergentSeqProd_def`, `isConvergentSeqProd_iff`,
    `exists_tendsto_one_not_isConvergentSeqProd`, `exists_strict_one_lt_convergesSeqProd`.
  - `isConvergentSeqProd_iff_bddAbove_of_one_le`, `convergesSeqProd_iSup_of_bddAbove_of_one_le`,
    `isConvergentSeqProd_or_tendsto_atTop_of_one_le`.
- **Extended products in `ℝ≥0∞`, unconditional products, and rearrangements**:
  - `ennSeqProd`, `ennSeqProd_def`, `one_le_ennSeqProd`, `ennSeqProd_le_ennSeqProd`,
    `ennSeqProd_eq_tprod_of_one_le`, `ennSeqProd_comp_bijective`, `ennSeqProd_mul_distrib`,
    `ennSeqProd_ofReal_eq_seqProd`.
  - `seqProd`, `seqProd_def`, `one_le_seqProd`, `seqProd_le_seqProd`, `seqProd_eq_ofReal`,
    `isConvergentSeqProd_iff_seqProd_ne_top`, `seqProd_mul_distrib`,
    `seqProd_eq_tprod_of_one_le`, `seqProd_eq_exp_tsum_log`, `seqProd_eq_exp_tsum_coe_log`,
    `convergesSeqProd_iff_hasProd_of_one_le`.
  - `seqProd_comp_bijective`, `convergesSeqProd_comp_bijective_iff`,
    `isConvergentSeqProd_comp_bijective_iff`, `isConvergentSeqProd_iff_summable_log`.
- **Double finite products, unordered infinite products, and iterated products**:
  - `doubleFinsetProd`, `doubleFinsetProd_def`, `doubleFinsetProd_empty`,
    `doubleFinsetProd_singleton`, `one_le_doubleFinsetProd`, `doubleFinsetProd_mono`,
    `doubleFinsetProd_product`.
  - `unorderedDoubleProd`, `unorderedDoubleProd_def`, `one_le_unorderedDoubleProd`,
    `doubleFinsetProd_ofReal_le_unorderedDoubleProd`, `unorderedDoubleProd_eq_tprod_of_one_le`,
    `unorderedDoubleProd_eq_ofReal`.
  - `ConvergesUnorderedDoubleProd`, `convergesUnorderedDoubleProd_def`,
    `convergesUnorderedDoubleProd_iff`, `ConvergesUnorderedDoubleProd.unique`,
    `IsConvergentUnorderedDoubleProd`, `isConvergentUnorderedDoubleProd_def`,
    `isConvergentUnorderedDoubleProd_iff`,
    `isConvergentUnorderedDoubleProd_iff_unorderedDoubleProd_ne_top`,
    `convergesUnorderedDoubleProd_sSup_of_bddAbove`,
    `exists_strict_one_lt_convergesUnorderedDoubleProd`.
  - `seqProd_comp_bijective_prod`,
    `convergesSeqProd_rearrangement_of_convergesUnorderedDoubleProd`,
    `unorderedDoubleProd_eq_iter_fst`, `unorderedDoubleProd_eq_iter_snd`,
    `isConvergentUnorderedDoubleProd_iff_iter_fst`,
    `isConvergentUnorderedDoubleProd_iff_iter_snd`,
    `convergesUnorderedDoubleProd_iff_iter_fst`, `convergesUnorderedDoubleProd_iff_iter_snd`,
    `isConvergentUnorderedDoubleProd_iff_exists_iter_fst`,
    `isConvergentUnorderedDoubleProd_iff_exists_iter_snd`,
    `convergesUnorderedDoubleProd_iff_exists_iter_fst`,
    `convergesUnorderedDoubleProd_iff_exists_iter_snd`,
    `ConvergesUnorderedDoubleProd.iSup_iter_fst_eq`,
    `ConvergesUnorderedDoubleProd.iSup_iter_snd_eq`.

## Source correspondence

- `main.tex` Section 2.1 (`lines 110–148`):
  - Partial products (`lines 110–114`): `partialProd`.
  - Definition 1 (`lines 116–122`): `ConvergesSeqProd`, `IsConvergentSeqProd`.
  - Remark 2 (`lines 124–126`): `ConvergesSeqProd.tendsto_one`,
    `exists_tendsto_one_not_isConvergentSeqProd`.
  - Remark 3 (``, `lines 128–131`):
    `one_le_partialProd`, `monotone_partialProd_of_one_le`,
    `isConvergentSeqProd_iff_bddAbove_of_one_le`,
    `convergesSeqProd_iSup_of_bddAbove_of_one_le`,
    `isConvergentSeqProd_or_tendsto_atTop_of_one_le`, `seqProd`.
  - Theorem 4 (``, `lines 136–148`):
    `seqProd_eq_exp_tsum_log`, `seqProd_comp_bijective`,
    `convergesSeqProd_comp_bijective_iff`, `isConvergentSeqProd_iff_summable_log`.
- `main.tex` Section 2.2 (`lines 150–296`):
  - Finite double products (`lines 168–172`): `doubleFinsetProd`.
  - Definition 5 (`lines 174–182`): `unorderedDoubleProd`, `ConvergesUnorderedDoubleProd`,
    `IsConvergentUnorderedDoubleProd`,
    `isConvergentUnorderedDoubleProd_iff_unorderedDoubleProd_ne_top`,
    `convergesUnorderedDoubleProd_sSup_of_bddAbove`.
  - Definition 6 & Theorem 7 (``, `lines 191–244`):
    `seqProd_comp_bijective_prod`,
    `convergesSeqProd_rearrangement_of_convergesUnorderedDoubleProd`.
  - Theorem 8 (``, `lines 250–296`):
    `unorderedDoubleProd_eq_iter_fst`, `unorderedDoubleProd_eq_iter_snd`,
    `isConvergentUnorderedDoubleProd_iff_iter_fst`,
    `isConvergentUnorderedDoubleProd_iff_iter_snd`,
    `convergesUnorderedDoubleProd_iff_iter_fst`,
    `convergesUnorderedDoubleProd_iff_iter_snd`,
    `convergesUnorderedDoubleProd_iff_exists_iter_fst`,
    `convergesUnorderedDoubleProd_iff_exists_iter_snd`.

## Formalization Notes

None; minor index typographical slips in display formulas on lines 147 and 257 of `main.tex`
do not affect any theorem statement.
-/

@[expose] public section

namespace Papers.arxiv_2106_02784

open Filter Topology
open scoped ENNReal

section SingleProducts

/-- The `N`-th partial product `∏ j ∈ Finset.range N, a j` of a real sequence `a`. -/
def partialProd (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N, a j

theorem partialProd_def (a : ℕ → ℝ) (N : ℕ) :
    partialProd a N = ∏ j ∈ Finset.range N, a j :=
  rfl

@[simp]
theorem partialProd_zero (a : ℕ → ℝ) : partialProd a 0 = 1 := by
  simp [partialProd_def]

@[simp]
theorem partialProd_succ (a : ℕ → ℝ) (N : ℕ) :
    partialProd a (N + 1) = partialProd a N * a N := by
  rw [partialProd_def, Finset.prod_range_succ, partialProd_def]

/-- Every partial product of a strictly positive real sequence is strictly positive. -/
theorem partialProd_pos {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (N : ℕ) : 0 < partialProd a N := by
  rw [partialProd_def]
  exact Finset.prod_pos fun j _ ↦ ha j

/-- Every partial product of a sequence of real numbers `≥ 1` is at least `1`. -/
theorem one_le_partialProd {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) (N : ℕ) : 1 ≤ partialProd a N := by
  rw [partialProd_def]
  exact Finset.one_le_prod₀ fun j _ ↦ ha j

/-- The partial products of a sequence of real numbers `≥ 1` form a monotone sequence. -/
theorem monotone_partialProd_of_one_le {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    Monotone (partialProd a) := by
  intro m n hmn
  rw [partialProd_def, partialProd_def]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hmn)
    (fun j _ ↦ zero_le_one.trans (ha j)) fun j _ _ ↦ ha j

/-- A sequence `a : ℕ → ℝ` of positive real numbers converges as a sequential infinite product to
`p` when `0 < p` and its partial products converge to `p` along `Filter.atTop`. -/
def ConvergesSeqProd (a : ℕ → ℝ) (p : ℝ) : Prop :=
  (∀ j, 0 < a j) ∧ 0 < p ∧ Filter.Tendsto (partialProd a) Filter.atTop (𝓝 p)

theorem convergesSeqProd_def (a : ℕ → ℝ) (p : ℝ) :
    ConvergesSeqProd a p ↔
      (∀ j, 0 < a j) ∧ 0 < p ∧ Filter.Tendsto (partialProd a) Filter.atTop (𝓝 p) :=
  Iff.rfl

@[simp, grind =]
theorem convergesSeqProd_iff (a : ℕ → ℝ) (p : ℝ) :
    ConvergesSeqProd a p ↔
      (∀ j, 0 < a j) ∧ 0 < p ∧ Filter.Tendsto (partialProd a) Filter.atTop (𝓝 p) :=
  Iff.rfl

/-- Limits of convergent sequential infinite products are unique. -/
theorem ConvergesSeqProd.unique {a : ℕ → ℝ} {p q : ℝ}
    (hp : ConvergesSeqProd a p) (hq : ConvergesSeqProd a q) : p = q :=
  tendsto_nhds_unique hp.2.2 hq.2.2

/-- If a sequential infinite product converges to a positive limit, its factors tend to `1`. -/
theorem ConvergesSeqProd.tendsto_one {a : ℕ → ℝ} {p : ℝ} (hp : ConvergesSeqProd a p) :
    Filter.Tendsto a Filter.atTop (𝓝 1) := by
  have hp_ne : p ≠ 0 := hp.2.1.ne'
  have hev : ∀ᶠ N in Filter.atTop, partialProd a N ≠ 0 := hp.2.2.eventually_ne hp_ne
  have hdiv : Filter.Tendsto (fun N ↦ partialProd a (N + 1) / partialProd a N)
      Filter.atTop (𝓝 (p / p)) :=
    (hp.2.2.comp (Filter.tendsto_add_atTop_nat 1)).div hp.2.2 hp_ne
  rw [div_self hp_ne] at hdiv
  refine hdiv.congr' (hev.mono fun N hN ↦ ?_)
  rw [partialProd_succ, mul_div_cancel_left₀ _ hN]

/-- A real sequence of positive terms has a convergent sequential infinite product if its partial
products converge to some strictly positive real number. -/
def IsConvergentSeqProd (a : ℕ → ℝ) : Prop :=
  ∃ p, ConvergesSeqProd a p

theorem isConvergentSeqProd_def (a : ℕ → ℝ) :
    IsConvergentSeqProd a ↔ ∃ p, ConvergesSeqProd a p :=
  Iff.rfl

@[simp, grind =]
theorem isConvergentSeqProd_iff (a : ℕ → ℝ) :
    IsConvergentSeqProd a ↔
      ∃ p, (∀ j, 0 < a j) ∧ 0 < p ∧ Filter.Tendsto (partialProd a) Filter.atTop (𝓝 p) :=
  Iff.rfl

/-- Witnessing convergence to `p` implies convergence of the sequential infinite product. -/
theorem ConvergesSeqProd.isConvergentSeqProd {a : ℕ → ℝ} {p : ℝ}
    (hp : ConvergesSeqProd a p) : IsConvergentSeqProd a :=
  ⟨p, hp⟩

/-- Factors tending to `1` do not guarantee convergence of the sequential infinite product, even
for factors `≥ 1`. -/
theorem exists_tendsto_one_not_isConvergentSeqProd :
    ∃ a : ℕ → ℝ, (∀ j, 1 ≤ a j) ∧ Filter.Tendsto a Filter.atTop (𝓝 1) ∧
      ¬ IsConvergentSeqProd a := by
  let a : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2) / ((j : ℝ) + 1)
  have ha_ge : ∀ j, 1 ≤ a j := fun j ↦ by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [one_le_div hpos]
    linarith
  have ha_lim : Filter.Tendsto a Filter.atTop (𝓝 1) := by
    have hadd : Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Filter.Tendsto (fun j : ℕ ↦ 1 + 1 / ((j : ℝ) + 1)) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hadd)
    rw [add_zero] at hdiv
    refine hdiv.congr fun j ↦ ?_
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [a]
    field_simp
    ring
  have hpart : ∀ N : ℕ, partialProd a N = (N : ℝ) + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [partialProd_succ, ih]
      have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [a]
      rw [mul_div_cancel₀ _ hne]
      push_cast
      ring
  have htop : Filter.Tendsto (partialProd a) Filter.atTop Filter.atTop := by
    have hfun : partialProd a = fun N : ℕ ↦ (N : ℝ) + 1 := funext hpart
    rw [hfun]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨a, ha_ge, ha_lim, fun ⟨p, _, _, hp⟩ ↦ ?_⟩
  exact not_tendsto_atTop_of_tendsto_nhds hp htop

/-- Non-degenerate witness of a convergent sequential infinite product with all factors strictly
greater than `1`: `∏_{j=0}^∞ (j + 2)^2 / ((j + 1)(j + 3)) = 2`. -/
theorem exists_strict_one_lt_convergesSeqProd :
    ∃ (a : ℕ → ℝ) (p : ℝ), (∀ j, 1 < a j) ∧ 1 < p ∧ ConvergesSeqProd a p := by
  let a : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2) ^ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 3))
  have ha_gt : ∀ j, 1 < a j := fun j ↦ by
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) * ((j : ℝ) + 3) := by positivity
    rw [one_lt_div hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hpart : ∀ N : ℕ, 1 ≤ N → partialProd a N = 2 * ((N : ℝ) + 1) / ((N : ℝ) + 2) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [partialProd_succ, partialProd_zero]
      dsimp only [a]
      norm_num
    | succ N _ ih =>
      rw [partialProd_succ, ih]
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
      dsimp only [a]
      push_cast
      field_simp
      ring
  have hlim : Filter.Tendsto (partialProd a) Filter.atTop (𝓝 2) := by
    have hadd : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + 2) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsub : Filter.Tendsto (fun N : ℕ ↦ 2 - 2 / ((N : ℝ) + 2)) Filter.atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hadd)
    rw [sub_zero] at hsub
    refine hsub.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    rw [hpart N hN]
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨a, 2, ha_gt, by norm_num, ?_⟩
  exact ⟨fun j ↦ zero_lt_one.trans (ha_gt j), by norm_num, hlim⟩

/-- For a sequence of real numbers `≥ 1` whose partial products are bounded above, the
sequential infinite product converges to the supremum of its partial products. -/
theorem convergesSeqProd_iSup_of_bddAbove_of_one_le {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j)
    (hbdd : BddAbove (Set.range (partialProd a))) :
    ConvergesSeqProd a (⨆ N, partialProd a N) := by
  refine ⟨fun j ↦ zero_lt_one.trans_le (ha j), ?_,
    tendsto_atTop_ciSup (monotone_partialProd_of_one_le ha) hbdd⟩
  have h1 : 1 ≤ ⨆ N, partialProd a N := (one_le_partialProd ha 0).trans (le_ciSup hbdd 0)
  exact lt_of_lt_of_le zero_lt_one h1

/-- A sequence of real numbers `≥ 1` converges as a sequential infinite product if and only if
its partial products are bounded above. -/
theorem isConvergentSeqProd_iff_bddAbove_of_one_le {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    IsConvergentSeqProd a ↔ BddAbove (Set.range (partialProd a)) := by
  refine ⟨fun ⟨p, _, _, hlim⟩ ↦ ?_,
    fun hbdd ↦ ⟨_, convergesSeqProd_iSup_of_bddAbove_of_one_le ha hbdd⟩⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact ge_of_tendsto hlim
    (eventually_atTop.2 ⟨N, fun M hNM ↦ monotone_partialProd_of_one_le ha hNM⟩)

/-- The sequential infinite product of a sequence of real numbers `≥ 1` either converges to a
positive real number or its partial products diverge to `+∞`. -/
theorem isConvergentSeqProd_or_tendsto_atTop_of_one_le {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    IsConvergentSeqProd a ∨ Filter.Tendsto (partialProd a) Filter.atTop Filter.atTop := by
  by_cases hbdd : BddAbove (Set.range (partialProd a))
  · exact Or.inl ((isConvergentSeqProd_iff_bddAbove_of_one_le ha).2 hbdd)
  · refine Or.inr ((monotone_partialProd_of_one_le ha).tendsto_atTop_atTop fun b ↦ ?_)
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := not_bddAbove_iff.1 hbdd b
    exact ⟨N, hN.le⟩

end SingleProducts

section ExtendedProducts

/-- The extended sequential infinite product `⨆ N, ∏ j ∈ Finset.range N, c j` in `ℝ≥0∞`. -/
noncomputable def ennSeqProd (c : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ N : ℕ, ∏ j ∈ Finset.range N, c j

theorem ennSeqProd_def (c : ℕ → ℝ≥0∞) :
    ennSeqProd c = ⨆ N : ℕ, ∏ j ∈ Finset.range N, c j :=
  rfl

/-- Any finite prefix product `∏ j ∈ Finset.range N, c j` is at most `ennSeqProd c`. -/
theorem prod_range_le_ennSeqProd (c : ℕ → ℝ≥0∞) (N : ℕ) :
    ∏ j ∈ Finset.range N, c j ≤ ennSeqProd c :=
  le_iSup (fun n ↦ ∏ j ∈ Finset.range n, c j) N

/-- Every extended sequential infinite product in `ℝ≥0∞` is at least `1` (from the empty
partial product at `N = 0`). -/
theorem one_le_ennSeqProd (c : ℕ → ℝ≥0∞) : 1 ≤ ennSeqProd c := by
  simpa using prod_range_le_ennSeqProd c 0

/-- Monotonicity of `ennSeqProd` under pointwise comparison of factors in `ℝ≥0∞`. -/
theorem ennSeqProd_le_ennSeqProd {c d : ℕ → ℝ≥0∞} (h : ∀ j, c j ≤ d j) :
    ennSeqProd c ≤ ennSeqProd d :=
  iSup_mono fun _ ↦ Finset.prod_le_prod fun j _ ↦ h j

private theorem ennSeqProd_eq_iSup_finset_of_one_le {c : ℕ → ℝ≥0∞} (hc : ∀ j, 1 ≤ c j) :
    ennSeqProd c = ⨆ s : Finset ℕ, ∏ j ∈ s, c j := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun N ↦ le_iSup (fun s : Finset ℕ ↦ ∏ j ∈ s, c j) (Finset.range N)
  · refine iSup_le fun s ↦ ?_
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    exact (Finset.prod_le_prod_of_subset_of_one_le hN fun j _ _ ↦ hc j).trans
      (prod_range_le_ennSeqProd c N)

private theorem hasProd_ennSeqProd_of_one_le {c : ℕ → ℝ≥0∞} (hc : ∀ j, 1 ≤ c j) :
    HasProd c (ennSeqProd c) := by
  rw [ennSeqProd_eq_iSup_finset_of_one_le hc]
  exact hasProd_of_isLUB_of_one_le _ hc isLUB_iSup

/-- For factors `≥ 1` in `ℝ≥0∞`, the extended sequential infinite product equals the
unconditional topological product `∏' j, c j`. -/
theorem ennSeqProd_eq_tprod_of_one_le {c : ℕ → ℝ≥0∞} (hc : ∀ j, 1 ≤ c j) :
    ennSeqProd c = ∏' j, c j :=
  (hasProd_ennSeqProd_of_one_le hc).tprod_eq.symm

/-- Rearrangement invariance of `ennSeqProd` for sequences in `ℝ≥0∞` with all factors `≥ 1`. -/
theorem ennSeqProd_comp_bijective {c : ℕ → ℝ≥0∞} {σ : ℕ → ℕ}
    (hc : ∀ j, 1 ≤ c j) (hσ : Function.Bijective σ) :
    ennSeqProd (c ∘ σ) = ennSeqProd c := by
  dsimp only [Function.comp_def]
  rw [ennSeqProd_eq_tprod_of_one_le (fun k ↦ hc (σ k)), ennSeqProd_eq_tprod_of_one_le hc]
  exact (Equiv.ofBijective σ hσ).tprod_eq c

/-- Multiplicativity of `ennSeqProd` for two sequences in `ℝ≥0∞` with all factors `≥ 1`. -/
theorem ennSeqProd_mul_distrib {c d : ℕ → ℝ≥0∞}
    (hc : ∀ j, 1 ≤ c j) (hd : ∀ j, 1 ≤ d j) :
    ennSeqProd (fun j ↦ c j * d j) = ennSeqProd c * ennSeqProd d := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N ↦ ?_
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul' (prod_range_le_ennSeqProd c N) (prod_range_le_ennSeqProd d N)
  · rw [ennSeqProd_def, ennSeqProd_def, ENNReal.iSup_mul]
    refine iSup_le fun N ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun M ↦ ?_
    let K := max N M
    have hN : ∏ j ∈ Finset.range N, c j ≤ ∏ j ∈ Finset.range K, c j :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (le_max_left N M))
        fun j _ _ ↦ hc j
    have hM : ∏ j ∈ Finset.range M, d j ≤ ∏ j ∈ Finset.range K, d j :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (le_max_right N M))
        fun j _ _ ↦ hd j
    calc
      (∏ j ∈ Finset.range N, c j) * (∏ j ∈ Finset.range M, d j) ≤
          (∏ j ∈ Finset.range K, c j) * (∏ j ∈ Finset.range K, d j) := mul_le_mul' hN hM
      _ = ∏ j ∈ Finset.range K, (c j * d j) := (Finset.prod_mul_distrib).symm
      _ ≤ ennSeqProd (fun j ↦ c j * d j) := prod_range_le_ennSeqProd (fun j ↦ c j * d j) K

/-- The extended sequential infinite product of a real sequence `a : ℕ → ℝ` in `ℝ≥0∞`, defined
as the supremum of `ENNReal.ofReal (partialProd a N)`. -/
noncomputable def seqProd (a : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (partialProd a N)

theorem seqProd_def (a : ℕ → ℝ) :
    seqProd a = ⨆ N : ℕ, ENNReal.ofReal (partialProd a N) :=
  rfl

/-- Every partial product mapped into `ℝ≥0∞` is at most `seqProd a`. -/
theorem partialProd_ofReal_le_seqProd (a : ℕ → ℝ) (N : ℕ) :
    ENNReal.ofReal (partialProd a N) ≤ seqProd a :=
  le_iSup (fun n ↦ ENNReal.ofReal (partialProd a n)) N

/-- Every extended sequential infinite product `seqProd a` is at least `1`. -/
theorem one_le_seqProd (a : ℕ → ℝ) : 1 ≤ seqProd a := by
  simpa using partialProd_ofReal_le_seqProd a 0

/-- For a nonnegative real sequence `a`, `ennSeqProd (fun j ↦ ENNReal.ofReal (a j))` coincides
with `seqProd a`. -/
theorem ennSeqProd_ofReal_eq_seqProd {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ennSeqProd (fun j ↦ ENNReal.ofReal (a j)) = seqProd a := by
  rw [ennSeqProd_def, seqProd_def]
  refine iSup_congr fun N ↦ ?_
  rw [partialProd_def, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ ha j]

/-- Pointwise monotonicity of `seqProd` for nonnegative real sequences. -/
theorem seqProd_le_seqProd {a b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
    seqProd a ≤ seqProd b := by
  rw [← ennSeqProd_ofReal_eq_seqProd ha,
    ← ennSeqProd_ofReal_eq_seqProd (fun j ↦ (ha j).trans (hab j))]
  exact ennSeqProd_le_ennSeqProd fun j ↦ ENNReal.ofReal_le_ofReal (hab j)

/-- When a sequence of real numbers `≥ 1` converges sequentially to `p`, its extended product
`seqProd a` equals `ENNReal.ofReal p`. -/
theorem seqProd_eq_ofReal {a : ℕ → ℝ} {p : ℝ} (ha : ∀ j, 1 ≤ a j) (hp : ConvergesSeqProd a p) :
    seqProd a = ENNReal.ofReal p := by
  have htend : Filter.Tendsto (fun N ↦ ENNReal.ofReal (partialProd a N))
      Filter.atTop (𝓝 (ENNReal.ofReal p)) :=
    ENNReal.tendsto_ofReal hp.2.2
  have hmono : Monotone fun N ↦ ENNReal.ofReal (partialProd a N) :=
    fun _ _ hmn ↦ ENNReal.ofReal_le_ofReal (monotone_partialProd_of_one_le ha hmn)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend

/-- A sequence of real numbers `≥ 1` has a convergent sequential infinite product if and only
if `seqProd a ≠ ⊤`. -/
theorem isConvergentSeqProd_iff_seqProd_ne_top {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    IsConvergentSeqProd a ↔ seqProd a ≠ ⊤ := by
  refine ⟨fun ⟨p, hp⟩ ↦ (seqProd_eq_ofReal ha hp).symm ▸ ENNReal.ofReal_ne_top, fun htop ↦ ?_⟩
  refine (isConvergentSeqProd_iff_bddAbove_of_one_le ha).2 ⟨(seqProd a).toReal, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (partialProd_ofReal_le_seqProd a N)

/-- Multiplicativity of `seqProd` for two sequences of real numbers `≥ 1`. -/
theorem seqProd_mul_distrib {a b : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) (hb : ∀ j, 1 ≤ b j) :
    seqProd (fun j ↦ a j * b j) = seqProd a * seqProd b := by
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ zero_le_one.trans (ha j)
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ zero_le_one.trans (hb j)
  have hab0 : ∀ j, 0 ≤ a j * b j := fun j ↦ mul_nonneg (ha0 j) (hb0 j)
  rw [← ennSeqProd_ofReal_eq_seqProd hab0, ← ennSeqProd_ofReal_eq_seqProd ha0,
    ← ennSeqProd_ofReal_eq_seqProd hb0]
  have hmul : (fun j ↦ ENNReal.ofReal (a j * b j)) =
      fun j ↦ ENNReal.ofReal (a j) * ENNReal.ofReal (b j) :=
    funext fun j ↦ ENNReal.ofReal_mul (ha0 j)
  rw [hmul]
  exact ennSeqProd_mul_distrib (fun j ↦ ENNReal.one_le_ofReal.mpr (ha j))
    (fun j ↦ ENNReal.one_le_ofReal.mpr (hb j))

/-- For a sequence of real numbers `≥ 1`, `seqProd a` equals the unconditional product
`∏' j, ENNReal.ofReal (a j)` in `ℝ≥0∞`. -/
theorem seqProd_eq_tprod_of_one_le {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    seqProd a = ∏' j, ENNReal.ofReal (a j) := by
  rw [← ennSeqProd_ofReal_eq_seqProd (fun j ↦ zero_le_one.trans (ha j))]
  exact ennSeqProd_eq_tprod_of_one_le (fun j ↦ ENNReal.one_le_ofReal.mpr (ha j))

/-- For a sequence of real numbers `≥ 1`, `seqProd a` equals the extended exponential of the
sum of `ENNReal.ofReal (Real.log (a j))`. -/
theorem seqProd_eq_exp_tsum_log {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    seqProd a = EReal.exp ((∑' j, ENNReal.ofReal (Real.log (a j)) : ℝ≥0∞) : EReal) := by
  let S : ℝ≥0∞ := ∑' j, ENNReal.ofReal (Real.log (a j))
  have hlog_nn : ∀ j, 0 ≤ Real.log (a j) := fun j ↦ Real.log_nonneg (ha j)
  have ha_pos : ∀ j, 0 < a j := fun j ↦ zero_lt_one.trans_le (ha j)
  by_cases hS : S = ⊤
  · have htop : seqProd a = ⊤ := by
      by_contra hne
      have hb : ∀ N, ∑ j ∈ Finset.range N, ENNReal.ofReal (Real.log (a j)) ≤
          ENNReal.ofReal (Real.log (seqProd a).toReal) := by
        intro N
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hlog_nn j]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos_p : 0 < partialProd a N := partialProd_pos ha_pos N
        have hle : partialProd a N ≤ (seqProd a).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hne).1 (partialProd_ofReal_le_seqProd a N)
        calc
          ∑ j ∈ Finset.range N, Real.log (a j) = Real.log (partialProd a N) := by
            rw [partialProd_def, Real.log_prod fun j _ ↦ (ha_pos j).ne']
          _ ≤ Real.log (seqProd a).toReal := Real.log_le_log hpos_p hle
      have hS_le : S ≤ ENNReal.ofReal (Real.log (seqProd a).toReal) :=
        ENNReal.tsum_le_of_sum_range_le hb
      rw [hS] at hS_le
      exact ENNReal.ofReal_ne_top (top_unique hS_le)
    change seqProd a = EReal.exp (S : EReal)
    rw [htop, hS, EReal.coe_ennreal_top, EReal.exp_top]
  · have hsum_nn : Summable fun j ↦ (Real.log (a j)).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa [S, ENNReal.ofReal] using hS)
    have hsum : Summable fun j ↦ Real.log (a j) := by
      have hcoe := NNReal.summable_coe.2 hsum_nn
      refine hcoe.congr fun j ↦ ?_
      exact Real.coe_toNNReal _ (hlog_nn j)
    have htsum : ∑' j, Real.log (a j) = S.toReal := by
      have hof := ENNReal.ofReal_tsum_of_nonneg hlog_nn hsum
      have hnonneg : 0 ≤ ∑' j, Real.log (a j) := tsum_nonneg hlog_nn
      calc
        ∑' j, Real.log (a j) = (ENNReal.ofReal (∑' j, Real.log (a j))).toReal :=
          (ENNReal.toReal_ofReal hnonneg).symm
        _ = S.toReal := by rw [hof]
    have hprod : HasProd a (Real.exp S.toReal) :=
      Real.hasProd_of_hasSum_log ha_pos (htsum ▸ hsum.hasSum)
    have hconv : ConvergesSeqProd a (Real.exp S.toReal) :=
      ⟨ha_pos, Real.exp_pos _, hprod.tendsto_prod_nat⟩
    rw [seqProd_eq_ofReal ha hconv, ← EReal.coe_ennreal_toReal hS, EReal.exp_coe]

/-- Variant of `seqProd_eq_exp_tsum_log` with the `EReal` coercion inside `∑'`. -/
theorem seqProd_eq_exp_tsum_coe_log {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    seqProd a = EReal.exp (∑' j, (ENNReal.ofReal (Real.log (a j)) : EReal)) := by
  let g : ℝ≥0∞ →+ EReal := ⟨⟨ENNReal.toEReal, EReal.coe_ennreal_zero⟩, EReal.coe_ennreal_add⟩
  have hmap : ((∑' j, ENNReal.ofReal (Real.log (a j)) : ℝ≥0∞) : EReal) =
      ∑' j, (ENNReal.ofReal (Real.log (a j)) : EReal) :=
    EReal.isClosedEmbedding_coe_ennreal.map_tsum (L := .unconditional ℕ)
      (fun j ↦ ENNReal.ofReal (Real.log (a j))) (g := g)
  rw [seqProd_eq_exp_tsum_log ha, hmap]

/-- For a sequence of real numbers `≥ 1`, sequential convergence of the infinite product to `p`
is equivalent to unconditional convergence `HasProd a p`. -/
theorem convergesSeqProd_iff_hasProd_of_one_le {a : ℕ → ℝ} {p : ℝ} (ha : ∀ j, 1 ≤ a j) :
    ConvergesSeqProd a p ↔ HasProd a p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · refine tendsto_atTop_isLUB (fun s t hst ↦ ?_) ⟨?_, ?_⟩
    · exact Finset.prod_le_prod_of_subset_of_one_le₀ hst
        (fun j _ ↦ zero_le_one.trans (ha j)) fun j _ _ ↦ ha j
    · rintro _ ⟨s, rfl⟩
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      have hle : ∏ j ∈ s, a j ≤ partialProd a N :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hN
          (fun j _ ↦ zero_le_one.trans (ha j)) fun j _ _ ↦ ha j
      exact hle.trans (ge_of_tendsto hp.2.2
        (eventually_atTop.2 ⟨N, fun M hNM ↦ monotone_partialProd_of_one_le ha hNM⟩))
    · intro u hu
      refine le_of_tendsto hp.2.2 (Eventually.of_forall fun N ↦ ?_)
      exact hu ⟨Finset.range N, rfl⟩
  · have h1 : 1 ≤ p := ge_of_tendsto' hp.tendsto_prod_nat fun N ↦ one_le_partialProd ha N
    exact ⟨fun j ↦ zero_lt_one.trans_le (ha j), lt_of_lt_of_le zero_lt_one h1, hp.tendsto_prod_nat⟩

/-- Rearrangement invariance of `seqProd` for sequences of real numbers `≥ 1`. -/
theorem seqProd_comp_bijective {a : ℕ → ℝ} {σ : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ a j) (hσ : Function.Bijective σ) :
    seqProd (a ∘ σ) = seqProd a := by
  dsimp only [Function.comp_def]
  rw [seqProd_eq_tprod_of_one_le (fun k ↦ ha (σ k)), seqProd_eq_tprod_of_one_le ha]
  exact (Equiv.ofBijective σ hσ).tprod_eq fun j ↦ ENNReal.ofReal (a j)

/-- Rearrangement invariance of sequential infinite product convergence to `p` for sequences of
real numbers `≥ 1`. -/
theorem convergesSeqProd_comp_bijective_iff {a : ℕ → ℝ} {σ : ℕ → ℕ} {p : ℝ}
    (ha : ∀ j, 1 ≤ a j) (hσ : Function.Bijective σ) :
    ConvergesSeqProd (a ∘ σ) p ↔ ConvergesSeqProd a p := by
  dsimp only [Function.comp_def]
  rw [convergesSeqProd_iff_hasProd_of_one_le (fun k ↦ ha (σ k)),
    convergesSeqProd_iff_hasProd_of_one_le ha]
  exact (Equiv.ofBijective σ hσ).hasProd_iff

/-- Rearrangement invariance of `IsConvergentSeqProd` for sequences of real numbers `≥ 1`. -/
theorem isConvergentSeqProd_comp_bijective_iff {a : ℕ → ℝ} {σ : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ a j) (hσ : Function.Bijective σ) :
    IsConvergentSeqProd (a ∘ σ) ↔ IsConvergentSeqProd a :=
  exists_congr fun _ ↦ convergesSeqProd_comp_bijective_iff ha hσ

/-- A sequential infinite product of real numbers `≥ 1` converges if and only if the series
of its logarithms is summable. -/
theorem isConvergentSeqProd_iff_summable_log {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ a j) :
    IsConvergentSeqProd a ↔ Summable (fun j ↦ Real.log (a j)) := by
  refine ⟨fun hconv ↦ ?_, fun hsum ↦ ?_⟩
  · have hne : seqProd a ≠ ⊤ := (isConvergentSeqProd_iff_seqProd_ne_top ha).1 hconv
    rw [seqProd_eq_exp_tsum_log ha] at hne
    have htsum_ne : ∑' j, ENNReal.ofReal (Real.log (a j)) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.exp_top] at hne
      exact hne rfl
    have hsum_nn : Summable fun j ↦ (Real.log (a j)).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa [ENNReal.ofReal] using htsum_ne)
    exact (NNReal.summable_coe.2 hsum_nn).congr fun j ↦ Real.coe_toNNReal _ (Real.log_nonneg (ha j))
  · have ha_pos : ∀ j, 0 < a j := fun j ↦ zero_lt_one.trans_le (ha j)
    have hprod : HasProd a (Real.exp (∑' j, Real.log (a j))) :=
      Real.hasProd_of_hasSum_log ha_pos hsum.hasSum
    exact ⟨_, (convergesSeqProd_iff_hasProd_of_one_le ha).2 hprod⟩

end ExtendedProducts

section DoubleProducts

/-- Finite partial product of a double sequence `a : ℕ → ℕ → ℝ` over a finite subset
`F : Finset (ℕ × ℕ)`. -/
def doubleFinsetProd (a : ℕ → ℕ → ℝ) (F : Finset (ℕ × ℕ)) : ℝ :=
  ∏ p ∈ F, a p.1 p.2

theorem doubleFinsetProd_def (a : ℕ → ℕ → ℝ) (F : Finset (ℕ × ℕ)) :
    doubleFinsetProd a F = ∏ p ∈ F, a p.1 p.2 :=
  rfl

@[simp]
theorem doubleFinsetProd_empty (a : ℕ → ℕ → ℝ) : doubleFinsetProd a ∅ = 1 := by
  simp [doubleFinsetProd_def]

@[simp]
theorem doubleFinsetProd_singleton (a : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    doubleFinsetProd a {p} = a p.1 p.2 := by
  simp [doubleFinsetProd_def]

/-- Every finite partial product of a double sequence of real numbers `≥ 1` is at least `1`. -/
theorem one_le_doubleFinsetProd {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j)
    (F : Finset (ℕ × ℕ)) : 1 ≤ doubleFinsetProd a F := by
  rw [doubleFinsetProd_def]
  exact Finset.one_le_prod₀ fun p _ ↦ ha p.1 p.2

/-- Monotonicity of finite double partial products under finset inclusion when all factors
are `≥ 1`. -/
theorem doubleFinsetProd_mono {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j)
    {F G : Finset (ℕ × ℕ)} (hFG : F ⊆ G) :
    doubleFinsetProd a F ≤ doubleFinsetProd a G := by
  rw [doubleFinsetProd_def, doubleFinsetProd_def]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hFG
    (fun p _ ↦ zero_le_one.trans (ha p.1 p.2)) fun p _ _ ↦ ha p.1 p.2

/-- Factoring `doubleFinsetProd` over a Cartesian product of finite sets `s ×ˢ t`. -/
theorem doubleFinsetProd_product (a : ℕ → ℕ → ℝ) (s t : Finset ℕ) :
    doubleFinsetProd a (s ×ˢ t) = ∏ i ∈ s, ∏ j ∈ t, a i j := by
  rw [doubleFinsetProd_def, Finset.prod_product]

/-- The extended unordered double infinite product `⨆ F : Finset (ℕ × ℕ), ENNReal.ofReal
(doubleFinsetProd a F)` in `ℝ≥0∞`. -/
noncomputable def unorderedDoubleProd (a : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ F : Finset (ℕ × ℕ), ENNReal.ofReal (doubleFinsetProd a F)

theorem unorderedDoubleProd_def (a : ℕ → ℕ → ℝ) :
    unorderedDoubleProd a = ⨆ F : Finset (ℕ × ℕ), ENNReal.ofReal (doubleFinsetProd a F) :=
  rfl

/-- Every finite double partial product mapped into `ℝ≥0∞` is at most `unorderedDoubleProd a`. -/
theorem doubleFinsetProd_ofReal_le_unorderedDoubleProd (a : ℕ → ℕ → ℝ) (F : Finset (ℕ × ℕ)) :
    ENNReal.ofReal (doubleFinsetProd a F) ≤ unorderedDoubleProd a :=
  le_iSup (fun G ↦ ENNReal.ofReal (doubleFinsetProd a G)) F

/-- Every unordered double infinite product is at least `1` (from the empty finset `∅`). -/
theorem one_le_unorderedDoubleProd (a : ℕ → ℕ → ℝ) : 1 ≤ unorderedDoubleProd a := by
  simpa using doubleFinsetProd_ofReal_le_unorderedDoubleProd a ∅

/-- For a double sequence of real numbers `≥ 1`, the unordered double product in `ℝ≥0∞` equals
the unconditional topological product over `ℕ × ℕ`. -/
theorem unorderedDoubleProd_eq_tprod_of_one_le {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j) :
    unorderedDoubleProd a = ∏' p : ℕ × ℕ, ENNReal.ofReal (a p.1 p.2) := by
  have ha0 : ∀ p : ℕ × ℕ, 0 ≤ a p.1 p.2 := fun p ↦ zero_le_one.trans (ha p.1 p.2)
  have h1 : ∀ p : ℕ × ℕ, 1 ≤ ENNReal.ofReal (a p.1 p.2) :=
    fun p ↦ ENNReal.one_le_ofReal.mpr (ha p.1 p.2)
  have heq : (fun F : Finset (ℕ × ℕ) ↦ ENNReal.ofReal (doubleFinsetProd a F)) =
      fun F : Finset (ℕ × ℕ) ↦ ∏ p ∈ F, ENNReal.ofReal (a p.1 p.2) :=
    funext fun F ↦ by rw [doubleFinsetProd_def, ENNReal.ofReal_prod_of_nonneg fun p _ ↦ ha0 p]
  have hlub : IsLUB (Set.range fun F : Finset (ℕ × ℕ) ↦ ∏ p ∈ F, ENNReal.ofReal (a p.1 p.2))
      (unorderedDoubleProd a) := by
    rw [unorderedDoubleProd_def, heq]
    exact isLUB_iSup
  exact (hasProd_of_isLUB_of_one_le _ h1 hlub).tprod_eq.symm

/-- A double sequence `a : ℕ → ℕ → ℝ` has unordered product `s : ℝ` when `1 ≤ a i j` for all
`i, j`, `1 ≤ s`, and `s` is the least upper bound of all finite partial products
`doubleFinsetProd a F`. -/
def ConvergesUnorderedDoubleProd (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  (∀ i j, 1 ≤ a i j) ∧ 1 ≤ s ∧ IsLUB (Set.range (doubleFinsetProd a)) s

theorem convergesUnorderedDoubleProd_def (a : ℕ → ℕ → ℝ) (s : ℝ) :
    ConvergesUnorderedDoubleProd a s ↔
      (∀ i j, 1 ≤ a i j) ∧ 1 ≤ s ∧ IsLUB (Set.range (doubleFinsetProd a)) s :=
  Iff.rfl

@[simp, grind =]
theorem convergesUnorderedDoubleProd_iff (a : ℕ → ℕ → ℝ) (s : ℝ) :
    ConvergesUnorderedDoubleProd a s ↔
      (∀ i j, 1 ≤ a i j) ∧ 1 ≤ s ∧ IsLUB (Set.range (doubleFinsetProd a)) s :=
  Iff.rfl

/-- Limits of convergent unordered double infinite products are unique. -/
theorem ConvergesUnorderedDoubleProd.unique {a : ℕ → ℕ → ℝ} {s₁ s₂ : ℝ}
    (h₁ : ConvergesUnorderedDoubleProd a s₁) (h₂ : ConvergesUnorderedDoubleProd a s₂) : s₁ = s₂ :=
  h₁.2.2.unique h₂.2.2

/-- A double sequence `a : ℕ → ℕ → ℝ` of real numbers `≥ 1` has a convergent unordered double
infinite product if its finite partial products are bounded above (equivalently, it converges to
some `s : ℝ`). -/
def IsConvergentUnorderedDoubleProd (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ s, ConvergesUnorderedDoubleProd a s

theorem isConvergentUnorderedDoubleProd_def (a : ℕ → ℕ → ℝ) :
    IsConvergentUnorderedDoubleProd a ↔ ∃ s, ConvergesUnorderedDoubleProd a s :=
  Iff.rfl

@[simp, grind =]
theorem isConvergentUnorderedDoubleProd_iff (a : ℕ → ℕ → ℝ) :
    IsConvergentUnorderedDoubleProd a ↔
      (∀ i j, 1 ≤ a i j) ∧ BddAbove (Set.range (doubleFinsetProd a)) := by
  refine ⟨fun ⟨s, ha, _, hs⟩ ↦ ⟨ha, hs.bddAbove⟩, fun ⟨ha, hbdd⟩ ↦ ?_⟩
  have hne : (Set.range (doubleFinsetProd a)).Nonempty := ⟨1, ⟨∅, doubleFinsetProd_empty a⟩⟩
  have h1 : 1 ≤ sSup (Set.range (doubleFinsetProd a)) :=
    (doubleFinsetProd_empty a).symm.le.trans (le_csSup hbdd ⟨∅, rfl⟩)
  exact ⟨sSup (Set.range (doubleFinsetProd a)), ha, h1, isLUB_csSup hne hbdd⟩

/-- Witnessing convergence of an unordered double product implies
`IsConvergentUnorderedDoubleProd`. -/
theorem ConvergesUnorderedDoubleProd.isConvergentUnorderedDoubleProd {a : ℕ → ℕ → ℝ} {s : ℝ}
    (hs : ConvergesUnorderedDoubleProd a s) : IsConvergentUnorderedDoubleProd a :=
  ⟨s, hs⟩

/-- When the unordered double product converges to `s`, `unorderedDoubleProd a` equals
`ENNReal.ofReal s`. -/
theorem unorderedDoubleProd_eq_ofReal {a : ℕ → ℕ → ℝ} {s : ℝ}
    (hs : ConvergesUnorderedDoubleProd a s) :
    unorderedDoubleProd a = ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · rw [unorderedDoubleProd_def]
    refine iSup_le fun F ↦ ENNReal.ofReal_le_ofReal ?_
    exact hs.2.2.1 ⟨F, rfl⟩
  · refine le_of_forall_lt fun r hr ↦ ?_
    have hr_lt : r.toReal < s := ENNReal.toReal_lt_of_lt_ofReal hr
    obtain ⟨_, ⟨F, rfl⟩, hF⟩ := hs.2.2.exists_between hr_lt
    have hr_eq : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hr.ne_top
    have hpos : 0 < doubleFinsetProd a F := lt_of_le_of_lt ENNReal.toReal_nonneg hF.1
    have hlt : ENNReal.ofReal r.toReal < ENNReal.ofReal (doubleFinsetProd a F) :=
      ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hF.1, hpos⟩
    calc
      r = ENNReal.ofReal r.toReal := hr_eq.symm
      _ < ENNReal.ofReal (doubleFinsetProd a F) := hlt
      _ ≤ unorderedDoubleProd a := doubleFinsetProd_ofReal_le_unorderedDoubleProd a F

/-- An unordered double infinite product of real numbers `≥ 1` converges if and only if
`unorderedDoubleProd a ≠ ⊤`. -/
theorem isConvergentUnorderedDoubleProd_iff_unorderedDoubleProd_ne_top {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    IsConvergentUnorderedDoubleProd a ↔ unorderedDoubleProd a ≠ ⊤ := by
  refine ⟨fun ⟨s, hs⟩ ↦ (unorderedDoubleProd_eq_ofReal hs).symm ▸ ENNReal.ofReal_ne_top,
    fun htop ↦ ?_⟩
  refine (isConvergentUnorderedDoubleProd_iff a).2 ⟨ha, (unorderedDoubleProd a).toReal, ?_⟩
  rintro _ ⟨F, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1
    (doubleFinsetProd_ofReal_le_unorderedDoubleProd a F)

/-- If the finite partial products of a double sequence of real numbers `≥ 1` are bounded above,
the unordered double product converges to their supremum. -/
theorem convergesUnorderedDoubleProd_sSup_of_bddAbove {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 1 ≤ a i j) (hbdd : BddAbove (Set.range (doubleFinsetProd a))) :
    ConvergesUnorderedDoubleProd a (sSup (Set.range (doubleFinsetProd a))) := by
  have hne : (Set.range (doubleFinsetProd a)).Nonempty := ⟨1, ⟨∅, doubleFinsetProd_empty a⟩⟩
  have h1 : 1 ≤ sSup (Set.range (doubleFinsetProd a)) :=
    (doubleFinsetProd_empty a).symm.le.trans (le_csSup hbdd ⟨∅, rfl⟩)
  exact ⟨ha, h1, isLUB_csSup hne hbdd⟩

/-- For a double sequence of real numbers `≥ 1`, every bijection `σ : ℕ → ℕ × ℕ` produces a
rearrangement whose extended product `seqProd` equals `unorderedDoubleProd a`. -/
theorem seqProd_comp_bijective_prod {a : ℕ → ℕ → ℝ} {σ : ℕ → ℕ × ℕ}
    (ha : ∀ i j, 1 ≤ a i j) (hσ : Function.Bijective σ) :
    seqProd (fun k ↦ a (σ k).1 (σ k).2) = unorderedDoubleProd a := by
  rw [seqProd_eq_tprod_of_one_le (fun k ↦ ha (σ k).1 (σ k).2),
    unorderedDoubleProd_eq_tprod_of_one_le ha]
  exact (Equiv.ofBijective σ hσ).tprod_eq fun p : ℕ × ℕ ↦ ENNReal.ofReal (a p.1 p.2)

/-- Every rearrangement of a convergent unordered double infinite product of real numbers `≥ 1`
converges sequentially to the same value `s`. -/
theorem convergesSeqProd_rearrangement_of_convergesUnorderedDoubleProd
    {a : ℕ → ℕ → ℝ} {s : ℝ} {σ : ℕ → ℕ × ℕ}
    (ha : ∀ i j, 1 ≤ a i j) (hs : ConvergesUnorderedDoubleProd a s)
    (hσ : Function.Bijective σ) :
    ConvergesSeqProd (fun k ↦ a (σ k).1 (σ k).2) s := by
  have hprod : HasProd (fun p : ℕ × ℕ ↦ a p.1 p.2) s := by
    refine tendsto_atTop_isLUB (fun F G hFG ↦ ?_) hs.2.2
    exact doubleFinsetProd_mono ha hFG
  have hrearr : HasProd (fun k : ℕ ↦ a (σ k).1 (σ k).2) s :=
    (Equiv.ofBijective σ hσ).hasProd_iff.2 hprod
  exact (convergesSeqProd_iff_hasProd_of_one_le (fun k ↦ ha (σ k).1 (σ k).2)).2 hrearr

private theorem prod_range_iSup_eq_iSup_prod_range {f : ℕ → ℕ → ℝ≥0∞}
    (hf : ∀ i, Monotone (f i)) (N : ℕ) :
    (∏ i ∈ Finset.range N, ⨆ M, f i M) = ⨆ M, ∏ i ∈ Finset.range N, f i M := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    refine le_antisymm ?_ ?_
    · rw [ENNReal.iSup_mul]
      refine iSup_le fun M₁ ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun M₂ ↦ ?_
      have h1 : ∏ i ∈ Finset.range N, f i M₁ ≤ ∏ i ∈ Finset.range N, f i (max M₁ M₂) :=
        Finset.prod_le_prod fun i _ ↦ hf i (le_max_left M₁ M₂)
      have h2 : f N M₂ ≤ f N (max M₁ M₂) := hf N (le_max_right M₁ M₂)
      calc
        (∏ i ∈ Finset.range N, f i M₁) * f N M₂ ≤
            (∏ i ∈ Finset.range N, f i (max M₁ M₂)) * f N (max M₁ M₂) := mul_le_mul' h1 h2
        _ = ∏ i ∈ Finset.range (N + 1), f i (max M₁ M₂) := (Finset.prod_range_succ _ _).symm
        _ ≤ ⨆ M, ∏ i ∈ Finset.range (N + 1), f i M :=
          le_iSup (fun M ↦ ∏ i ∈ Finset.range (N + 1), f i M) (max M₁ M₂)
    · refine iSup_le fun M ↦ ?_
      rw [Finset.prod_range_succ]
      exact mul_le_mul' (le_iSup (fun m ↦ ∏ i ∈ Finset.range N, f i m) M) (le_iSup (f N) M)

/-- Iterated extended product over the first coordinate followed by the second agrees with
`unorderedDoubleProd a` for double sequences of real numbers `≥ 1`. -/
theorem unorderedDoubleProd_eq_iter_fst {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j) :
    unorderedDoubleProd a = ennSeqProd (fun i ↦ seqProd (fun j ↦ a i j)) := by
  have hmono : ∀ i, Monotone fun M ↦ ENNReal.ofReal (partialProd (fun j ↦ a i j) M) :=
    fun i _ _ hmn ↦ ENNReal.ofReal_le_ofReal (monotone_partialProd_of_one_le (ha i) hmn)
  have hprod_eq : ∀ N M,
      (∏ i ∈ Finset.range N, ENNReal.ofReal (partialProd (fun j ↦ a i j) M)) =
        ENNReal.ofReal (doubleFinsetProd a (Finset.range N ×ˢ Finset.range M)) := by
    intro N M
    have ha0 : ∀ i, 0 ≤ partialProd (fun j ↦ a i j) M :=
      fun i ↦ zero_le_one.trans (one_le_partialProd (ha i) M)
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ha0 i]
    congr 1
    simp only [partialProd_def, doubleFinsetProd_product]
  have hiter : ennSeqProd (fun i ↦ seqProd (fun j ↦ a i j)) =
      ⨆ N : ℕ, ⨆ M : ℕ, ENNReal.ofReal (doubleFinsetProd a (Finset.range N ×ˢ Finset.range M)) := by
    rw [ennSeqProd_def]
    refine iSup_congr fun N ↦ ?_
    simp_rw [seqProd_def]
    rw [prod_range_iSup_eq_iSup_prod_range hmono N]
    exact iSup_congr fun M ↦ hprod_eq N M
  rw [hiter]
  refine le_antisymm ?_ ?_
  · rw [unorderedDoubleProd_def]
    refine iSup_le fun F ↦ ?_
    let N : ℕ := F.sup Prod.fst + 1
    let M : ℕ := F.sup Prod.snd + 1
    have hsub : F ⊆ Finset.range N ×ˢ Finset.range M := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp),
        Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)⟩
    have hle : ENNReal.ofReal (doubleFinsetProd a F) ≤
        ENNReal.ofReal (doubleFinsetProd a (Finset.range N ×ˢ Finset.range M)) :=
      ENNReal.ofReal_le_ofReal (doubleFinsetProd_mono ha hsub)
    exact hle.trans (le_iSup_of_le N (le_iSup
      (fun M' ↦ ENNReal.ofReal (doubleFinsetProd a (Finset.range N ×ˢ Finset.range M'))) M))
  · exact iSup_le fun N ↦ iSup_le fun M ↦ doubleFinsetProd_ofReal_le_unorderedDoubleProd a _

private theorem unorderedDoubleProd_swap (a : ℕ → ℕ → ℝ) :
    unorderedDoubleProd (fun j i ↦ a i j) = unorderedDoubleProd a := by
  rw [unorderedDoubleProd_def, unorderedDoubleProd_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun F ↦ ?_
    have hprod : doubleFinsetProd (fun j i ↦ a i j) F =
        doubleFinsetProd a (F.map (Equiv.prodComm ℕ ℕ).toEmbedding) := by
      simp [doubleFinsetProd_def]
    rw [hprod]
    exact doubleFinsetProd_ofReal_le_unorderedDoubleProd a _
  · refine iSup_le fun F ↦ ?_
    have hprod : doubleFinsetProd a F =
        doubleFinsetProd (fun j i ↦ a i j) (F.map (Equiv.prodComm ℕ ℕ).toEmbedding) := by
      simp [doubleFinsetProd_def]
    rw [hprod]
    exact le_iSup (fun G ↦ ENNReal.ofReal (doubleFinsetProd (fun j i ↦ a i j) G)) _

/-- Iterated extended product over the second coordinate followed by the first agrees with
`unorderedDoubleProd a` for double sequences of real numbers `≥ 1`. -/
theorem unorderedDoubleProd_eq_iter_snd {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j) :
    unorderedDoubleProd a = ennSeqProd (fun j ↦ seqProd (fun i ↦ a i j)) := by
  rw [← unorderedDoubleProd_swap a]
  exact unorderedDoubleProd_eq_iter_fst fun j i ↦ ha i j

private theorem ennSeqProd_eq_seqProd_toReal {c : ℕ → ℝ≥0∞} (hc : ∀ i, c i ≠ ⊤) :
    ennSeqProd c = seqProd (fun i ↦ (c i).toReal) := by
  have hc0 : ∀ i, 0 ≤ (c i).toReal := fun _ ↦ ENNReal.toReal_nonneg
  rw [← ennSeqProd_ofReal_eq_seqProd hc0]
  congr 1
  ext i
  exact (ENNReal.ofReal_toReal (hc i)).symm

private theorem factor_ne_top_of_ennSeqProd_ne_top {c : ℕ → ℝ≥0∞}
    (hc1 : ∀ i, 1 ≤ c i) (htop : ennSeqProd c ≠ ⊤) (i : ℕ) : c i ≠ ⊤ := by
  have hle : c i ≤ ∏ k ∈ Finset.range (i + 1), c k := by
    have hsub : {i} ⊆ Finset.range (i + 1) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_range.2 (Nat.lt_succ_self i))
    simpa using Finset.prod_le_prod_of_subset_of_one_le hsub fun k _ _ ↦ hc1 k
  have hlt : c i < ⊤ := (hle.trans (prod_range_le_ennSeqProd c (i + 1))).trans_lt htop.lt_top
  exact hlt.ne

/-- Convergence of the unordered double product of real numbers `≥ 1` is equivalent to
convergence of every row product `fun j ↦ a i j` together with convergence of the outer
product of their real limits. -/
theorem isConvergentUnorderedDoubleProd_iff_iter_fst {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j) :
    IsConvergentUnorderedDoubleProd a ↔
      (∀ i, IsConvergentSeqProd (fun j ↦ a i j)) ∧
        IsConvergentSeqProd (fun i ↦ (seqProd (fun j ↦ a i j)).toReal) := by
  rw [isConvergentUnorderedDoubleProd_iff_unorderedDoubleProd_ne_top ha,
    unorderedDoubleProd_eq_iter_fst ha]
  refine ⟨fun htop ↦ ?_, fun ⟨hinner, houter⟩ ↦ ?_⟩
  · have hrow_ne : ∀ i, seqProd (fun j ↦ a i j) ≠ ⊤ :=
      factor_ne_top_of_ennSeqProd_ne_top (fun i ↦ one_le_seqProd _) htop
    have hinner : ∀ i, IsConvergentSeqProd (fun j ↦ a i j) :=
      fun i ↦ (isConvergentSeqProd_iff_seqProd_ne_top (ha i)).2 (hrow_ne i)
    have hrow_ge : ∀ i, 1 ≤ (seqProd (fun j ↦ a i j)).toReal :=
      fun i ↦ by simpa using ENNReal.toReal_mono (hrow_ne i) (one_le_seqProd _)
    rw [ennSeqProd_eq_seqProd_toReal hrow_ne] at htop
    exact ⟨hinner, (isConvergentSeqProd_iff_seqProd_ne_top hrow_ge).2 htop⟩
  · have hrow_ne : ∀ i, seqProd (fun j ↦ a i j) ≠ ⊤ :=
      fun i ↦ (isConvergentSeqProd_iff_seqProd_ne_top (ha i)).1 (hinner i)
    have hrow_ge : ∀ i, 1 ≤ (seqProd (fun j ↦ a i j)).toReal :=
      fun i ↦ by simpa using ENNReal.toReal_mono (hrow_ne i) (one_le_seqProd _)
    rw [ennSeqProd_eq_seqProd_toReal hrow_ne]
    exact (isConvergentSeqProd_iff_seqProd_ne_top hrow_ge).1 houter

/-- Convergence of the unordered double product of real numbers `≥ 1` is equivalent to
convergence of every column product `fun i ↦ a i j` together with convergence of the outer
product of their real limits. -/
theorem isConvergentUnorderedDoubleProd_iff_iter_snd {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 1 ≤ a i j) :
    IsConvergentUnorderedDoubleProd a ↔
      (∀ j, IsConvergentSeqProd (fun i ↦ a i j)) ∧
        IsConvergentSeqProd (fun j ↦ (seqProd (fun i ↦ a i j)).toReal) := by
  have hswap : IsConvergentUnorderedDoubleProd (fun j i ↦ a i j) ↔
      IsConvergentUnorderedDoubleProd a := by
    rw [isConvergentUnorderedDoubleProd_iff_unorderedDoubleProd_ne_top fun j i ↦ ha i j,
      isConvergentUnorderedDoubleProd_iff_unorderedDoubleProd_ne_top ha,
      unorderedDoubleProd_swap]
  rw [← hswap]
  exact isConvergentUnorderedDoubleProd_iff_iter_fst fun j i ↦ ha i j

/-- For a double sequence of real numbers `≥ 1`, the unordered double product converges to `s`
if and only if every row product converges and the outer product of the row limits converges
to `s`. -/
theorem convergesUnorderedDoubleProd_iff_iter_fst {a : ℕ → ℕ → ℝ} {s : ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    ConvergesUnorderedDoubleProd a s ↔
      (∀ i, IsConvergentSeqProd (fun j ↦ a i j)) ∧
        ConvergesSeqProd (fun i ↦ (seqProd (fun j ↦ a i j)).toReal) s := by
  refine ⟨fun hs ↦ ?_, fun ⟨hinner, houter⟩ ↦ ?_⟩
  · have hconv : IsConvergentUnorderedDoubleProd a := hs.isConvergentUnorderedDoubleProd
    obtain ⟨hinner, ⟨p, hp⟩⟩ := (isConvergentUnorderedDoubleProd_iff_iter_fst ha).1 hconv
    have hrow_ne : ∀ i, seqProd (fun j ↦ a i j) ≠ ⊤ :=
      fun i ↦ (isConvergentSeqProd_iff_seqProd_ne_top (ha i)).1 (hinner i)
    have hrow_ge : ∀ i, 1 ≤ (seqProd (fun j ↦ a i j)).toReal :=
      fun i ↦ by simpa using ENNReal.toReal_mono (hrow_ne i) (one_le_seqProd _)
    have heq : ENNReal.ofReal p = ENNReal.ofReal s := by
      calc
        ENNReal.ofReal p = seqProd (fun i ↦ (seqProd (fun j ↦ a i j)).toReal) :=
          (seqProd_eq_ofReal hrow_ge hp).symm
        _ = ennSeqProd (fun i ↦ seqProd (fun j ↦ a i j)) :=
          (ennSeqProd_eq_seqProd_toReal hrow_ne).symm
        _ = unorderedDoubleProd a := (unorderedDoubleProd_eq_iter_fst ha).symm
        _ = ENNReal.ofReal s := unorderedDoubleProd_eq_ofReal hs
    have hps : p = s := (ENNReal.ofReal_eq_ofReal_iff hp.2.1.le (zero_le_one.trans hs.2.1)).1 heq
    exact ⟨hinner, hps ▸ hp⟩
  · obtain ⟨s', hs'⟩ :=
      (isConvergentUnorderedDoubleProd_iff_iter_fst ha).2 ⟨hinner, houter.isConvergentSeqProd⟩
    have hrow_ne : ∀ i, seqProd (fun j ↦ a i j) ≠ ⊤ :=
      fun i ↦ (isConvergentSeqProd_iff_seqProd_ne_top (ha i)).1 (hinner i)
    have hrow_ge : ∀ i, 1 ≤ (seqProd (fun j ↦ a i j)).toReal :=
      fun i ↦ by simpa using ENNReal.toReal_mono (hrow_ne i) (one_le_seqProd _)
    have heq : ENNReal.ofReal s' = ENNReal.ofReal s := by
      calc
        ENNReal.ofReal s' = unorderedDoubleProd a := (unorderedDoubleProd_eq_ofReal hs').symm
        _ = ennSeqProd (fun i ↦ seqProd (fun j ↦ a i j)) := unorderedDoubleProd_eq_iter_fst ha
        _ = seqProd (fun i ↦ (seqProd (fun j ↦ a i j)).toReal) :=
          ennSeqProd_eq_seqProd_toReal hrow_ne
        _ = ENNReal.ofReal s := seqProd_eq_ofReal hrow_ge houter
    have hseq : s' = s :=
      (ENNReal.ofReal_eq_ofReal_iff (zero_le_one.trans hs'.2.1) houter.2.1.le).1 heq
    exact hseq ▸ hs'

/-- For a double sequence of real numbers `≥ 1`, the unordered double product converges to `s`
if and only if every column product converges and the outer product of the column limits
converges to `s`. -/
theorem convergesUnorderedDoubleProd_iff_iter_snd {a : ℕ → ℕ → ℝ} {s : ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    ConvergesUnorderedDoubleProd a s ↔
      (∀ j, IsConvergentSeqProd (fun i ↦ a i j)) ∧
        ConvergesSeqProd (fun j ↦ (seqProd (fun i ↦ a i j)).toReal) s := by
  have hswap : ConvergesUnorderedDoubleProd (fun j i ↦ a i j) s ↔
      ConvergesUnorderedDoubleProd a s := by
    have hrange : Set.range (doubleFinsetProd fun j i ↦ a i j) =
        Set.range (doubleFinsetProd a) := by
      ext r
      constructor
      · rintro ⟨F, rfl⟩
        refine ⟨F.map (Equiv.prodComm ℕ ℕ).toEmbedding, ?_⟩
        simp [doubleFinsetProd_def]
      · rintro ⟨F, rfl⟩
        refine ⟨F.map (Equiv.prodComm ℕ ℕ).toEmbedding, ?_⟩
        simp [doubleFinsetProd_def]
    simp only [convergesUnorderedDoubleProd_iff, hrange]
    rw [forall_comm]
  rw [← hswap]
  exact convergesUnorderedDoubleProd_iff_iter_fst fun j i ↦ ha i j

/-- Existential formulation of `isConvergentUnorderedDoubleProd_iff_iter_fst`: convergence of the
unordered double product is equivalent to existence of real row-product limits forming a
convergent outer sequential product. -/
theorem isConvergentUnorderedDoubleProd_iff_exists_iter_fst {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    IsConvergentUnorderedDoubleProd a ↔
      ∃ b : ℕ → ℝ, (∀ i, ConvergesSeqProd (fun j ↦ a i j) (b i)) ∧ IsConvergentSeqProd b := by
  rw [isConvergentUnorderedDoubleProd_iff_iter_fst ha]
  refine ⟨fun ⟨hinner, houter⟩ ↦ ⟨fun i ↦ (seqProd (fun j ↦ a i j)).toReal, fun i ↦ ?_, houter⟩,
    fun ⟨b, hb, houter⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hinner i
    have heq : (seqProd (fun j ↦ a i j)).toReal = p := by
      rw [seqProd_eq_ofReal (ha i) hp, ENNReal.toReal_ofReal hp.2.1.le]
    simpa [heq] using hp
  · have hcongr : ∀ i, (seqProd (fun j ↦ a i j)).toReal = b i := fun i ↦ by
      rw [seqProd_eq_ofReal (ha i) (hb i), ENNReal.toReal_ofReal (hb i).2.1.le]
    refine ⟨fun i ↦ (hb i).isConvergentSeqProd, ?_⟩
    simpa [funext hcongr] using houter

/-- Existential formulation of `isConvergentUnorderedDoubleProd_iff_iter_snd`: convergence of the
unordered double product is equivalent to existence of real column-product limits forming a
convergent outer sequential product. -/
theorem isConvergentUnorderedDoubleProd_iff_exists_iter_snd {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    IsConvergentUnorderedDoubleProd a ↔
      ∃ b : ℕ → ℝ, (∀ j, ConvergesSeqProd (fun i ↦ a i j) (b j)) ∧ IsConvergentSeqProd b := by
  rw [isConvergentUnorderedDoubleProd_iff_iter_snd ha]
  refine ⟨fun ⟨hinner, houter⟩ ↦ ⟨fun j ↦ (seqProd (fun i ↦ a i j)).toReal, fun j ↦ ?_, houter⟩,
    fun ⟨b, hb, houter⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hinner j
    have heq : (seqProd (fun i ↦ a i j)).toReal = p := by
      rw [seqProd_eq_ofReal (fun i ↦ ha i j) hp, ENNReal.toReal_ofReal hp.2.1.le]
    simpa [heq] using hp
  · have hcongr : ∀ j, (seqProd (fun i ↦ a i j)).toReal = b j := fun j ↦ by
      rw [seqProd_eq_ofReal (fun i ↦ ha i j) (hb j), ENNReal.toReal_ofReal (hb j).2.1.le]
    refine ⟨fun j ↦ (hb j).isConvergentSeqProd, ?_⟩
    simpa [funext hcongr] using houter

/-- Pure-real existential formulation of `convergesUnorderedDoubleProd_iff_iter_fst`: convergence
of the unordered double product to `s` is equivalent to existence of real row-product limits `b i`
whose sequential product converges to `s`. -/
theorem convergesUnorderedDoubleProd_iff_exists_iter_fst {a : ℕ → ℕ → ℝ} {s : ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    ConvergesUnorderedDoubleProd a s ↔
      ∃ b : ℕ → ℝ, (∀ i, ConvergesSeqProd (fun j ↦ a i j) (b i)) ∧ ConvergesSeqProd b s := by
  rw [convergesUnorderedDoubleProd_iff_iter_fst ha]
  refine ⟨fun ⟨hinner, houter⟩ ↦ ⟨fun i ↦ (seqProd (fun j ↦ a i j)).toReal, fun i ↦ ?_, houter⟩,
    fun ⟨b, hb, houter⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hinner i
    have heq : (seqProd (fun j ↦ a i j)).toReal = p := by
      rw [seqProd_eq_ofReal (ha i) hp, ENNReal.toReal_ofReal hp.2.1.le]
    simpa [heq] using hp
  · have hcongr : ∀ i, (seqProd (fun j ↦ a i j)).toReal = b i := fun i ↦ by
      rw [seqProd_eq_ofReal (ha i) (hb i), ENNReal.toReal_ofReal (hb i).2.1.le]
    refine ⟨fun i ↦ (hb i).isConvergentSeqProd, ?_⟩
    simpa [funext hcongr] using houter

/-- Pure-real existential formulation of `convergesUnorderedDoubleProd_iff_iter_snd`: convergence
of the unordered double product to `s` is equivalent to existence of real column-product limits
`b j` whose sequential product converges to `s`. -/
theorem convergesUnorderedDoubleProd_iff_exists_iter_snd {a : ℕ → ℕ → ℝ} {s : ℝ}
    (ha : ∀ i j, 1 ≤ a i j) :
    ConvergesUnorderedDoubleProd a s ↔
      ∃ b : ℕ → ℝ, (∀ j, ConvergesSeqProd (fun i ↦ a i j) (b j)) ∧ ConvergesSeqProd b s := by
  rw [convergesUnorderedDoubleProd_iff_iter_snd ha]
  refine ⟨fun ⟨hinner, houter⟩ ↦ ⟨fun j ↦ (seqProd (fun i ↦ a i j)).toReal, fun j ↦ ?_, houter⟩,
    fun ⟨b, hb, houter⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hinner j
    have heq : (seqProd (fun i ↦ a i j)).toReal = p := by
      rw [seqProd_eq_ofReal (fun i ↦ ha i j) hp, ENNReal.toReal_ofReal hp.2.1.le]
    simpa [heq] using hp
  · have hcongr : ∀ j, (seqProd (fun i ↦ a i j)).toReal = b j := fun j ↦ by
      rw [seqProd_eq_ofReal (fun i ↦ ha i j) (hb j), ENNReal.toReal_ofReal (hb j).2.1.le]
    refine ⟨fun j ↦ (hb j).isConvergentSeqProd, ?_⟩
    simpa [funext hcongr] using houter

/-- Exact equality of the row-iterated supremum of real partial products with the unordered
double product limit `s`. -/
theorem ConvergesUnorderedDoubleProd.iSup_iter_fst_eq {a : ℕ → ℕ → ℝ} {s : ℝ}
    (ha : ∀ i j, 1 ≤ a i j) (hs : ConvergesUnorderedDoubleProd a s) :
    (⨆ N, partialProd (fun i ↦ ⨆ M, partialProd (fun j ↦ a i j) M) N) = s := by
  obtain ⟨hinner, houter⟩ := (convergesUnorderedDoubleProd_iff_iter_fst ha).1 hs
  have hrow_eq : ∀ i, (seqProd (fun j ↦ a i j)).toReal = ⨆ M, partialProd (fun j ↦ a i j) M := by
    intro i
    have hbdd : BddAbove (Set.range (partialProd fun j ↦ a i j)) :=
      (isConvergentSeqProd_iff_bddAbove_of_one_le (ha i)).1 (hinner i)
    have hsup := convergesSeqProd_iSup_of_bddAbove_of_one_le (ha i) hbdd
    rw [seqProd_eq_ofReal (ha i) hsup, ENNReal.toReal_ofReal hsup.2.1.le]
  have houter' : ConvergesSeqProd (fun i ↦ ⨆ M, partialProd (fun j ↦ a i j) M) s := by
    simpa [funext hrow_eq] using houter
  have hge : ∀ i, 1 ≤ ⨆ M, partialProd (fun j ↦ a i j) M := by
    intro i
    have hbdd : BddAbove (Set.range (partialProd fun j ↦ a i j)) :=
      (isConvergentSeqProd_iff_bddAbove_of_one_le (ha i)).1 (hinner i)
    exact (one_le_partialProd (ha i) 0).trans (le_ciSup hbdd 0)
  have hbdd_outer : BddAbove (Set.range (partialProd fun i ↦ ⨆ M, partialProd (fun j ↦ a i j) M)) :=
    (isConvergentSeqProd_iff_bddAbove_of_one_le hge).1 houter'.isConvergentSeqProd
  exact (convergesSeqProd_iSup_of_bddAbove_of_one_le hge hbdd_outer).unique houter'

/-- Exact equality of the column-iterated supremum of real partial products with the unordered
double product limit `s`. -/
theorem ConvergesUnorderedDoubleProd.iSup_iter_snd_eq {a : ℕ → ℕ → ℝ} {s : ℝ}
    (ha : ∀ i j, 1 ≤ a i j) (hs : ConvergesUnorderedDoubleProd a s) :
    (⨆ M, partialProd (fun j ↦ ⨆ N, partialProd (fun i ↦ a i j) N) M) = s := by
  obtain ⟨hinner, houter⟩ := (convergesUnorderedDoubleProd_iff_iter_snd ha).1 hs
  have hcol_eq : ∀ j, (seqProd (fun i ↦ a i j)).toReal = ⨆ N, partialProd (fun i ↦ a i j) N := by
    intro j
    have hbdd : BddAbove (Set.range (partialProd fun i ↦ a i j)) :=
      (isConvergentSeqProd_iff_bddAbove_of_one_le fun i ↦ ha i j).1 (hinner j)
    have hsup := convergesSeqProd_iSup_of_bddAbove_of_one_le (fun i ↦ ha i j) hbdd
    rw [seqProd_eq_ofReal (fun i ↦ ha i j) hsup, ENNReal.toReal_ofReal hsup.2.1.le]
  have houter' : ConvergesSeqProd (fun j ↦ ⨆ N, partialProd (fun i ↦ a i j) N) s := by
    simpa [funext hcol_eq] using houter
  have hge : ∀ j, 1 ≤ ⨆ N, partialProd (fun i ↦ a i j) N := by
    intro j
    have hbdd : BddAbove (Set.range (partialProd fun i ↦ a i j)) :=
      (isConvergentSeqProd_iff_bddAbove_of_one_le fun i ↦ ha i j).1 (hinner j)
    exact (one_le_partialProd (fun i ↦ ha i j) 0).trans (le_ciSup hbdd 0)
  have hbdd_outer : BddAbove (Set.range (partialProd fun j ↦ ⨆ N, partialProd (fun i ↦ a i j) N)) :=
    (isConvergentSeqProd_iff_bddAbove_of_one_le hge).1 houter'.isConvergentSeqProd
  exact (convergesSeqProd_iSup_of_bddAbove_of_one_le hge hbdd_outer).unique houter'

/-- Non-degenerate witness of a convergent unordered double infinite product with all factors
strictly greater than `1`: `∏_{i, j ≥ 0} exp((1/2)^(i + j + 2)) = exp 1`. -/
theorem exists_strict_one_lt_convergesUnorderedDoubleProd :
    ∃ (a : ℕ → ℕ → ℝ) (s : ℝ), (∀ i j, 1 < a i j) ∧ 1 < s ∧ ConvergesUnorderedDoubleProd a s := by
  let a : ℕ → ℕ → ℝ := fun i j ↦ Real.exp ((1 / 2 : ℝ) ^ (i + j + 2))
  let b : ℕ → ℝ := fun i ↦ Real.exp ((1 / 2 : ℝ) ^ (i + 1))
  have ha_gt : ∀ i j, 1 < a i j := fun i j ↦ Real.one_lt_exp_iff.2 (by positivity)
  have ha_ge : ∀ i j, 1 ≤ a i j := fun i j ↦ (ha_gt i j).le
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ((1 - (1 / 2 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb_conv : ∀ i, ConvergesSeqProd (fun j ↦ a i j) (b i) := by
    intro i
    have hsum_row : HasSum (fun j ↦ Real.log (a i j)) ((1 / 2 : ℝ) ^ (i + 1)) := by
      have hmul : HasSum (fun j ↦ (1 / 2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ j)
          ((1 / 2 : ℝ) ^ (i + 2) * ((1 - (1 / 2 : ℝ))⁻¹)) :=
        hgeom.mul_left ((1 / 2 : ℝ) ^ (i + 2))
      have heq_val : (1 / 2 : ℝ) ^ (i + 2) * ((1 - (1 / 2 : ℝ))⁻¹) = (1 / 2 : ℝ) ^ (i + 1) := by
        rw [pow_succ]
        ring
      rw [heq_val] at hmul
      refine hmul.congr fun s ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]
      rw [Real.log_exp, show i + j + 2 = (i + 2) + j by omega, ← pow_add]
    have hprod_row : HasProd (fun j ↦ a i j) (b i) :=
      Real.hasProd_of_hasSum_log (fun j ↦ zero_lt_one.trans (ha_gt i j)) hsum_row
    exact (convergesSeqProd_iff_hasProd_of_one_le (ha_ge i)).2 hprod_row
  have hb_ge : ∀ i, 1 ≤ b i := fun i ↦ Real.one_le_exp (by positivity)
  have houter : ConvergesSeqProd b (Real.exp 1) := by
    have hsum_outer : HasSum (fun i ↦ Real.log (b i)) 1 := by
      have hmul : HasSum (fun i ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i)
          ((1 / 2 : ℝ) * ((1 - (1 / 2 : ℝ))⁻¹)) :=
        hgeom.mul_left (1 / 2 : ℝ)
      have heq_val : (1 / 2 : ℝ) * ((1 - (1 / 2 : ℝ))⁻¹) = 1 := by norm_num
      rw [heq_val] at hmul
      refine hmul.congr fun s ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      rw [Real.log_exp, pow_succ']
    have hprod_outer : HasProd b (Real.exp 1) :=
      Real.hasProd_of_hasSum_log (fun i ↦ zero_lt_one.trans_le (hb_ge i)) hsum_outer
    exact (convergesSeqProd_iff_hasProd_of_one_le hb_ge).2 hprod_outer
  refine ⟨a, Real.exp 1, ha_gt, Real.one_lt_exp_iff.2 zero_lt_one, ?_⟩
  exact (convergesUnorderedDoubleProd_iff_exists_iter_fst ha_ge).2 ⟨b, hb_conv, houter⟩

end DoubleProducts

end Papers.arxiv_2106_02784
