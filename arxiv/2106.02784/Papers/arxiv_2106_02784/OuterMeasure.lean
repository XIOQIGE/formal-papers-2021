module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A multiplicative measure on
   the positive real axis", arXiv:2106.02784, https://arxiv.org/abs/2106.02784. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
public import Papers.arxiv_2106_02784.InfiniteProducts
public import Papers.arxiv_2106_02784.IntervalCover

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Multiplicative Exterior Measure on $(0, \infty)$

This module formalizes the first half of Section 3 of Pablo Rocha,
*A multiplicative measure on the positive real axis* (`arXiv:2106.02784`,
`main.tex`, lines 324–401), constructing the multiplicative
exterior measure `multOuterMeasure` on `Set.Ioi (0 : ℝ)`, evaluating it on intervals and
singletons, proving countable submultiplicativity and $G_\delta$ / open-set approximation, and
bridging it to an additive Mathlib `MeasureTheory.OuterMeasure` via `ENNReal.log`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2106_02784`:

- **Multiplicative exterior measure and covering estimates**:
  - `multOuterMeasure`, `multOuterMeasure_def`, `one_le_multOuterMeasure`,
    `multOuterMeasure_mono`, `multOuterMeasure_le_of_cover`, `multOuterMeasure_le_of_cover_le`,
    `multOuterMeasure_le_of_countable_cover`, `multOuterMeasure_le_of_finset_cover`,
    `multOuterMeasure_empty`, `multOuterMeasure_Icc_le`.
- **Interval and singleton evaluations**:
  - `multOuterMeasure_Icc`, `multOuterMeasure_singleton`, `multOuterMeasure_Ioo`,
    `multOuterMeasure_Ico`, `multOuterMeasure_Ioc`, `multOuterMeasure_univ`,
    `multOuterMeasure_Ioo_zero_one`, `multOuterMeasure_Ioi`, `multOuterMeasure_Ici`,
    `multOuterMeasure_Iic`, `multOuterMeasure_Iio`.
- **Countable submultiplicativity**:
  - `multOuterMeasure_iUnion_le`, `multOuterMeasure_iUnion_le_tprod`,
    `multOuterMeasure_union_le`.
- **Open and $G_\delta$ approximation**:
  - `exists_isOpen_multOuterMeasure_le`, `exists_isGDelta_multOuterMeasure_eq`,
    `multOuterMeasure_eq_iInf_isOpen`.
- **Additive `log` outer-measure bridge**:
  - `logMultOuterMeasure`, `logMultOuterMeasure_apply`, `exp_logMultOuterMeasure_eq`,
    `logMultOuterMeasure_eq_zero_iff`, `isCaratheodory_logMultOuterMeasure_iff`.

## Source correspondence

- `main.tex` Section 3 (`lines 324–339`):
  - Exterior measure $\mu_e$: `multOuterMeasure`, `one_le_multOuterMeasure`,
    `multOuterMeasure_mono`, `multOuterMeasure_le_of_cover`.
- `main.tex` Section 3 (``, `lines 341–353`):
  - Interval and singleton evaluations: `multOuterMeasure_Icc`, `multOuterMeasure_singleton`,
    `multOuterMeasure_Ioo`, `multOuterMeasure_Ico`, `multOuterMeasure_Ioc`,
    `multOuterMeasure_univ`, `multOuterMeasure_Ioo_zero_one`, `multOuterMeasure_Ioi`,
    `multOuterMeasure_Ici`, `multOuterMeasure_Iic`, `multOuterMeasure_Iio`.
- `main.tex` Section 3 (``, `lines 355–375`):
  - Countable submultiplicativity: `multOuterMeasure_iUnion_le`,
    `multOuterMeasure_iUnion_le_tprod`, `multOuterMeasure_union_le`.
- `main.tex` Section 3 (`` and Corollary,
  `lines 380–401`):
  - Open and $G_\delta$ approximation: `exists_isOpen_multOuterMeasure_le`,
    `exists_isGDelta_multOuterMeasure_eq`, `multOuterMeasure_eq_iInf_isOpen`.
- Mathlib bridge (`log` outer measure): `logMultOuterMeasure`, `logMultOuterMeasure_apply`,
  `exp_logMultOuterMeasure_eq`, `logMultOuterMeasure_eq_zero_iff`,
  `isCaratheodory_logMultOuterMeasure_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_02784

open Filter MeasureTheory Set Topology
open scoped ENNReal

section Helpers

private lemma partialProd_div_succ {g : ℕ → ℝ} (hg : ∀ j, g j ≠ 0) (N : ℕ) :
    partialProd (fun j ↦ g j / g (j + 1)) N = g 0 / g N := by
  induction N with
  | zero => simp [div_self (hg 0)]
  | succ N ih =>
    rw [partialProd_succ, ih, div_mul_div_cancel₀ (hg N)]

private lemma seqProd_div_succ_le {g : ℕ → ℝ} (hg1 : ∀ j, 1 ≤ g j) :
    seqProd (fun j ↦ g j / g (j + 1)) ≤ ENNReal.ofReal (g 0) := by
  rw [seqProd_def]
  refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
  rw [partialProd_div_succ fun j ↦ (zero_lt_one.trans_le (hg1 j)).ne']
  exact div_le_self (zero_le_one.trans (hg1 0)) (hg1 N)

private lemma one_lt_one_add_pow_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    1 < (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2)) := by
  have hpow : ε ^ (j + 2) < ε ^ (j + 1) := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hε0 _) hε1
  have hden : 0 < 1 + ε ^ (j + 2) := by positivity
  rw [one_lt_div hden]
  linarith

private lemma one_lt_sqrt_one_add_pow_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    1 < Real.sqrt (1 + ε ^ (j + 1)) / Real.sqrt (1 + ε ^ (j + 2)) := by
  have hpow : ε ^ (j + 2) < ε ^ (j + 1) := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hε0 _) hε1
  have hden_pos : 0 < 1 + ε ^ (j + 2) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + ε ^ (j + 2)) := Real.sqrt_pos.mpr hden_pos
  rw [one_lt_div hsqrt_pos]
  exact Real.sqrt_lt_sqrt hden_pos.le (by linarith)

private lemma le_of_forall_one_add_mul_le {x c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → x ≤ ENNReal.ofReal (1 + ε) * c) : x ≤ c := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 2)) * c)
      Filter.atTop (𝓝 (ENNReal.ofReal (1 + 0) * c)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hc)
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [add_zero, ENNReal.ofReal_one, one_mul] at htend
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ h _ ?_ ?_)
  · positivity
  · have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_one (by positivity)]
    linarith

private lemma exists_Ioo_cover_seqProd_le
    {a b : ℕ → Set.Ioi (0 : ℝ)} (hab : ∀ j, a j ≤ b j)
    {r : ℕ → ℝ} (hr : ∀ j, 1 < r j) :
    ∃ a' b' : ℕ → Set.Ioi (0 : ℝ),
      (∀ j, a' j < b' j) ∧
      (∀ j, Set.Icc (a j) (b j) ⊆ Set.Ioo (a' j) (b' j)) ∧
      (∀ j, intervalLength (a' j) (b' j) ≤ r j * intervalLength (a j) (b j)) ∧
      seqProd (fun j ↦ intervalLength (a' j) (b' j)) ≤
        seqProd r * seqProd (fun j ↦ intervalLength (a j) (b j)) := by
  have hex : ∀ j, ∃ a' b' : Set.Ioi (0 : ℝ),
      a' < a j ∧ b j < b' ∧ a' < b' ∧
        intervalLength a' b' ≤ r j * intervalLength (a j) (b j) :=
    fun j ↦ exists_Icc_subset_Ioo_intervalLength_le (hab j) (hr j)
  choose a' b' ha' hb' hab' hlen using hex
  refine ⟨a', b', hab', fun j x hx ↦ ⟨(ha' j).trans_le hx.1, hx.2.trans_lt (hb' j)⟩, hlen, ?_⟩
  have h1 : ∀ j, 1 ≤ r j := fun j ↦ (hr j).le
  have h2 : ∀ j, 1 ≤ intervalLength (a j) (b j) := fun j ↦ one_le_intervalLength (hab j)
  have h0 : ∀ j, 0 ≤ intervalLength (a' j) (b' j) :=
    fun j ↦ (intervalLength_pos (a' j) (b' j)).le
  calc
    seqProd (fun j ↦ intervalLength (a' j) (b' j)) ≤
        seqProd (fun j ↦ r j * intervalLength (a j) (b j)) := seqProd_le_seqProd h0 hlen
    _ = seqProd r * seqProd (fun j ↦ intervalLength (a j) (b j)) := seqProd_mul_distrib h1 h2

private lemma lt_ofReal_mul_of_one_lt {x : ℝ≥0∞} {r : ℝ} (hx1 : 1 ≤ x) (hx_top : x ≠ ⊤)
    (hr : 1 < r) : x < ENNReal.ofReal r * x := by
  have h1r : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hr, zero_lt_one.trans hr⟩
  have hpos : x ≠ 0 := (zero_lt_one.trans_le hx1).ne'
  simpa only [mul_one, mul_comm] using ENNReal.mul_lt_mul_right hpos hx_top h1r

end Helpers

section ExteriorMeasure

/-- The multiplicative exterior measure $\mu_e(E)$ of a subset `E` of `Set.Ioi (0 : ℝ)`, defined
as the infimum of `seqProd (fun j ↦ intervalLength (a j) (b j))` over all countable coverings of
`E` by nondegenerate closed intervals `[a j, b j]` (`a j < b j`) in `Set.Ioi (0 : ℝ)`. -/
noncomputable def multOuterMeasure (E : Set (Set.Ioi (0 : ℝ))) : ℝ≥0∞ :=
  ⨅ (a : ℕ → Set.Ioi (0 : ℝ)) (b : ℕ → Set.Ioi (0 : ℝ)) (_ : ∀ j, a j < b j)
    (_ : E ⊆ ⋃ j, Set.Icc (a j) (b j)), seqProd (fun j ↦ intervalLength (a j) (b j))

/-- Definitional unfolding of `multOuterMeasure`. -/
theorem multOuterMeasure_def (E : Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure E =
      ⨅ (a : ℕ → Set.Ioi (0 : ℝ)) (b : ℕ → Set.Ioi (0 : ℝ)) (_ : ∀ j, a j < b j)
        (_ : E ⊆ ⋃ j, Set.Icc (a j) (b j)), seqProd (fun j ↦ intervalLength (a j) (b j)) :=
  rfl

/-- Every set in `Set.Ioi (0 : ℝ)` has multiplicative exterior measure at least `1`. -/
theorem one_le_multOuterMeasure (E : Set (Set.Ioi (0 : ℝ))) : 1 ≤ multOuterMeasure E := by
  rw [multOuterMeasure_def]
  exact le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ one_le_seqProd _

/-- Monotonicity of `multOuterMeasure` under set inclusion. -/
@[gcongr]
theorem multOuterMeasure_mono {E₁ E₂ : Set (Set.Ioi (0 : ℝ))} (h : E₁ ⊆ E₂) :
    multOuterMeasure E₁ ≤ multOuterMeasure E₂ := by
  rw [multOuterMeasure_def, multOuterMeasure_def]
  exact iInf_mono fun a ↦ iInf_mono fun b ↦ iInf_mono fun hab ↦
    iInf_mono' fun hcov ↦ ⟨h.trans hcov, le_rfl⟩

/-- Any countable covering of `E` by nondegenerate closed intervals `[a j, b j]` (`a j < b j`)
bounds `multOuterMeasure E` from above by `seqProd (fun j ↦ intervalLength (a j) (b j))`. -/
theorem multOuterMeasure_le_of_cover {E : Set (Set.Ioi (0 : ℝ))}
    {a b : ℕ → Set.Ioi (0 : ℝ)} (hab : ∀ j, a j < b j)
    (hcov : E ⊆ ⋃ j, Set.Icc (a j) (b j)) :
    multOuterMeasure E ≤ seqProd (fun j ↦ intervalLength (a j) (b j)) := by
  rw [multOuterMeasure_def]
  exact iInf_le_of_le a <| iInf_le_of_le b <| iInf_le_of_le hab <| iInf_le _ hcov

/-- Any countable covering of `E` by possibly degenerate closed intervals `[a j, b j]` (`a j ≤ b j`)
bounds `multOuterMeasure E` from above by `seqProd (fun j ↦ intervalLength (a j) (b j))`. -/
theorem multOuterMeasure_le_of_cover_le {E : Set (Set.Ioi (0 : ℝ))}
    {a b : ℕ → Set.Ioi (0 : ℝ)} (hab : ∀ j, a j ≤ b j)
    (hcov : E ⊆ ⋃ j, Set.Icc (a j) (b j)) :
    multOuterMeasure E ≤ seqProd (fun j ↦ intervalLength (a j) (b j)) := by
  by_cases htop : seqProd (fun j ↦ intervalLength (a j) (b j)) = ⊤
  · rw [htop]
    exact le_top
  refine le_of_forall_one_add_mul_le htop fun ε hε0 hε1 ↦ ?_
  let r : ℕ → ℝ := fun j ↦ (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))
  have hr : ∀ j, 1 < r j := fun j ↦ one_lt_one_add_pow_div hε0 hε1 j
  obtain ⟨a', b', ha'b', hsub, _, hprod⟩ := exists_Ioo_cover_seqProd_le hab hr
  have hcov' : E ⊆ ⋃ j, Set.Icc (a' j) (b' j) :=
    hcov.trans (Set.iUnion_mono fun j ↦ (hsub j).trans Set.Ioo_subset_Icc_self)
  have hr_le : seqProd r ≤ ENNReal.ofReal (1 + ε) := by
    have hpow : (fun j ↦ (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) =
        fun j ↦ (1 + ε ^ (j + 1)) / (1 + ε ^ ((j + 1) + 1)) := rfl
    simpa [r, pow_one] using seqProd_div_succ_le (g := fun j ↦ 1 + ε ^ (j + 1))
      fun j ↦ le_add_of_nonneg_right (pow_nonneg hε0.le _)
  calc
    multOuterMeasure E ≤ seqProd (fun j ↦ intervalLength (a' j) (b' j)) :=
      multOuterMeasure_le_of_cover ha'b' hcov'
    _ ≤ seqProd r * seqProd (fun j ↦ intervalLength (a j) (b j)) := hprod
    _ ≤ ENNReal.ofReal (1 + ε) * seqProd (fun j ↦ intervalLength (a j) (b j)) :=
      mul_le_mul' hr_le le_rfl

/-- Any countable covering of `E` indexed by `[Countable ι]` with closed intervals `[a j, b j]`
(`a j ≤ b j`) bounds `multOuterMeasure E` from above by the unconditional product of
`ENNReal.ofReal (intervalLength (a j) (b j))`. -/
theorem multOuterMeasure_le_of_countable_cover {ι : Type*} [Countable ι]
    {E : Set (Set.Ioi (0 : ℝ))} {a b : ι → Set.Ioi (0 : ℝ)}
    (hab : ∀ j, a j ≤ b j) (hcov : E ⊆ ⋃ j : ι, Set.Icc (a j) (b j)) :
    multOuterMeasure E ≤ ∏' j : ι, ENNReal.ofReal (intervalLength (a j) (b j)) := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  let one : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let a' : ℕ → Set.Ioi (0 : ℝ) := fun n ↦ if h : ∃ j : ι, g j = n then a h.choose else one
  let b' : ℕ → Set.Ioi (0 : ℝ) := fun n ↦ if h : ∃ j : ι, g j = n then b h.choose else one
  have ha'b' : ∀ n, a' n ≤ b' n := fun n ↦ by
    dsimp only [a', b']
    split_ifs with h
    · exact hab h.choose
    · exact le_rfl
  have hcomp_a : ∀ j : ι, a' (g j) = a j := fun j ↦ by
    have hex : ∃ k : ι, g k = g j := ⟨j, rfl⟩
    dsimp only [a']
    rw [dite_eq_left hex, hg hex.choose_spec]
  have hcomp_b : ∀ j : ι, b' (g j) = b j := fun j ↦ by
    have hex : ∃ k : ι, g k = g j := ⟨j, rfl⟩
    dsimp only [b']
    rw [dite_eq_left hex, hg hex.choose_spec]
  have hcov' : E ⊆ ⋃ n : ℕ, Set.Icc (a' n) (b' n) := by
    refine hcov.trans (Set.iUnion_subset fun j ↦ ?_)
    rw [← hcomp_a j, ← hcomp_b j]
    exact Set.subset_iUnion (fun n ↦ Set.Icc (a' n) (b' n)) (g j)
  have hmul_supp :
      Function.mulSupport (fun n ↦ ENNReal.ofReal (intervalLength (a' n) (b' n))) ⊆
        Set.range g := by
    refine Function.mulSupport_subset_iff'.mpr fun n hn ↦ ?_
    have hnot : ¬ ∃ j : ι, g j = n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj⟩
    dsimp only [a', b']
    rw [dite_eq_right hnot, dite_eq_right hnot, intervalLength_self, ENNReal.ofReal_one]
  have htprod :
      (∏' j : ι, ENNReal.ofReal (intervalLength (a j) (b j))) =
        ∏' n : ℕ, ENNReal.ofReal (intervalLength (a' n) (b' n)) := by
    have hcongr : (fun j : ι ↦ ENNReal.ofReal (intervalLength (a j) (b j))) =
        fun j : ι ↦ ENNReal.ofReal (intervalLength (a' (g j)) (b' (g j))) :=
      funext fun j ↦ by rw [hcomp_a j, hcomp_b j]
    rw [hcongr]
    exact hg.tprod_eq hmul_supp
  calc
    multOuterMeasure E ≤ seqProd (fun n ↦ intervalLength (a' n) (b' n)) :=
      multOuterMeasure_le_of_cover_le ha'b' hcov'
    _ = ∏' n : ℕ, ENNReal.ofReal (intervalLength (a' n) (b' n)) :=
      seqProd_eq_tprod_of_one_le fun n ↦ one_le_intervalLength (ha'b' n)
    _ = ∏' j : ι, ENNReal.ofReal (intervalLength (a j) (b j)) := htprod.symm

/-- Any finite covering of `E` indexed by `s : Finset ι` with closed intervals `[a j, b j]`
(`a j ≤ b j` for `j ∈ s`) bounds `multOuterMeasure E` from above by the finite product of
`ENNReal.ofReal (intervalLength (a j) (b j))`. -/
theorem multOuterMeasure_le_of_finset_cover {ι : Type*} {s : Finset ι}
    {E : Set (Set.Ioi (0 : ℝ))} {a b : ι → Set.Ioi (0 : ℝ)}
    (hab : ∀ j ∈ s, a j ≤ b j) (hcov : E ⊆ ⋃ j ∈ s, Set.Icc (a j) (b j)) :
    multOuterMeasure E ≤ ∏ j ∈ s, ENNReal.ofReal (intervalLength (a j) (b j)) := by
  have hcov' : E ⊆ ⋃ j : s, Set.Icc (a j.1) (b j.1) := fun x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  calc
    multOuterMeasure E ≤ ∏' j : s, ENNReal.ofReal (intervalLength (a j.1) (b j.1)) :=
      multOuterMeasure_le_of_countable_cover (fun j ↦ hab j.1 j.2) hcov'
    _ = ∏ j : s, ENNReal.ofReal (intervalLength (a j.1) (b j.1)) :=
      tprod_fintype _
    _ = ∏ j ∈ s, ENNReal.ofReal (intervalLength (a j) (b j)) :=
      Finset.prod_coe_sort s fun j ↦ ENNReal.ofReal (intervalLength (a j) (b j))

/-- The multiplicative exterior measure of the empty set is `1`. -/
@[simp]
theorem multOuterMeasure_empty : multOuterMeasure ∅ = 1 := by
  refine le_antisymm ?_ (one_le_multOuterMeasure ∅)
  let one : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hle : multOuterMeasure ∅ ≤ ∏' j : Empty, ENNReal.ofReal (intervalLength one one) :=
    multOuterMeasure_le_of_countable_cover (fun j ↦ j.elim) (Set.empty_subset _)
  simpa using hle

/-- The multiplicative exterior measure of a nonempty closed interval `[a, b]` is at most
`ENNReal.ofReal (intervalLength a b)`. -/
theorem multOuterMeasure_Icc_le {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Icc a b) ≤ ENNReal.ofReal (intervalLength a b) := by
  have hle := multOuterMeasure_le_of_finset_cover (s := ({()} : Finset Unit))
    (E := Set.Icc a b) (a := fun _ ↦ a) (b := fun _ ↦ b) (fun _ _ ↦ hab)
    fun x hx ↦ Set.mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self (), hx⟩
  simpa using hle

end ExteriorMeasure

section IntervalEvaluations

private lemma isCompact_Icc_Ioi (a b : Set.Ioi (0 : ℝ)) : IsCompact (Set.Icc a b) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Set.Icc a b) = Set.Icc (a : ℝ) (b : ℝ) := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le a.2 hx.1
      exact ⟨⟨x, hx_pos⟩, hx, rfl⟩
  rw [himg]
  exact isCompact_Icc

/-- The multiplicative exterior measure of a nonempty closed interval `[a, b]` in `Set.Ioi (0 : ℝ)`
equals `ENNReal.ofReal (intervalLength a b)`. -/
theorem multOuterMeasure_Icc {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Icc a b) = ENNReal.ofReal (intervalLength a b) := by
  refine le_antisymm (multOuterMeasure_Icc_le hab) ?_
  rw [multOuterMeasure_def]
  refine le_iInf fun c ↦ le_iInf fun d ↦ le_iInf fun hcd ↦ le_iInf fun hcov ↦ ?_
  by_cases htop : seqProd (fun j ↦ intervalLength (c j) (d j)) = ⊤
  · rw [htop]
    exact le_top
  refine le_of_forall_one_add_mul_le htop fun ε hε0 hε1 ↦ ?_
  let r : ℕ → ℝ := fun j ↦ (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))
  have hr : ∀ j, 1 < r j := fun j ↦ one_lt_one_add_pow_div hε0 hε1 j
  obtain ⟨c', d', hc'd', hsub, hlen, _⟩ :=
    exists_Ioo_cover_seqProd_le (fun j ↦ (hcd j).le) hr
  have hcov_open : Set.Icc a b ⊆ ⋃ j, Set.Ioo (c' j) (d' j) :=
    hcov.trans (Set.iUnion_mono hsub)
  obtain ⟨t, ht⟩ := (isCompact_Icc_Ioi a b).elim_finite_subcover
    (fun j ↦ Set.Ioo (c' j) (d' j)) (fun _ ↦ isOpen_Ioo) hcov_open
  obtain ⟨N, hN⟩ := t.exists_nat_subset_range
  have hcov_fin : Set.Icc a b ⊆ ⋃ j ∈ Finset.range N, Set.Icc (c' j) (d' j) := by
    refine ht.trans (Set.iUnion₂_subset fun j hj ↦ ?_)
    exact Set.Ioo_subset_Icc_self.trans
      (Set.subset_biUnion_of_mem (u := fun k ↦ Set.Icc (c' k) (d' k)) (hN hj))
  have hlen_ab : intervalLength a b ≤ ∏ j ∈ Finset.range N, intervalLength (c' j) (d' j) :=
    intervalLength_le_prod_of_Icc_subset_biUnion hab (fun j _ ↦ (hc'd' j).le) hcov_fin
  have hprod_le : (∏ j ∈ Finset.range N, intervalLength (c' j) (d' j)) ≤
      (1 + ε) * partialProd (fun j ↦ intervalLength (c j) (d j)) N := by
    calc
      ∏ j ∈ Finset.range N, intervalLength (c' j) (d' j) ≤
          ∏ j ∈ Finset.range N, (r j * intervalLength (c j) (d j)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (intervalLength_pos (c' j) (d' j)).le)
          (fun j _ ↦ hlen j)
      _ = partialProd r N * partialProd (fun j ↦ intervalLength (c j) (d j)) N := by
        rw [Finset.prod_mul_distrib, partialProd_def, partialProd_def]
      _ ≤ (1 + ε) * partialProd (fun j ↦ intervalLength (c j) (d j)) N := by
        refine mul_le_mul_of_nonneg_right ?_
          (partialProd_pos (fun j ↦ intervalLength_pos (c j) (d j)) N).le
        rw [partialProd_div_succ (g := fun j ↦ 1 + ε ^ (j + 1))
          (fun j ↦ (by positivity : (0 : ℝ) < 1 + ε ^ (j + 1)).ne')]
        simpa [pow_one] using div_le_self (by positivity : (0 : ℝ) ≤ 1 + ε ^ (0 + 1))
          (by linarith [pow_nonneg hε0.le (N + 1)] : (1 : ℝ) ≤ 1 + ε ^ (N + 1))
  calc
    ENNReal.ofReal (intervalLength a b) ≤
        ENNReal.ofReal ((1 + ε) * partialProd (fun j ↦ intervalLength (c j) (d j)) N) :=
      ENNReal.ofReal_le_ofReal (hlen_ab.trans hprod_le)
    _ = ENNReal.ofReal (1 + ε) *
          ENNReal.ofReal (partialProd (fun j ↦ intervalLength (c j) (d j)) N) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (1 + ε) * seqProd (fun j ↦ intervalLength (c j) (d j)) :=
      mul_le_mul' le_rfl (partialProd_ofReal_le_seqProd _ N)

/-- Every singleton `{a}` in `Set.Ioi (0 : ℝ)` has multiplicative exterior measure `1`. -/
@[simp]
theorem multOuterMeasure_singleton (a : Set.Ioi (0 : ℝ)) :
    multOuterMeasure ({a} : Set (Set.Ioi (0 : ℝ))) = 1 := by
  rw [← Set.Icc_self a, multOuterMeasure_Icc le_rfl, intervalLength_self, ENNReal.ofReal_one]

/-- The multiplicative exterior measure of an open interval `(a, b)` with `a ≤ b` in
`Set.Ioi (0 : ℝ)` equals `ENNReal.ofReal (intervalLength a b)`. -/
theorem multOuterMeasure_Ioo {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Ioo a b) = ENNReal.ofReal (intervalLength a b) := by
  refine le_antisymm ?_ ?_
  · exact (multOuterMeasure_mono Set.Ioo_subset_Icc_self).trans (multOuterMeasure_Icc hab).le
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [intervalLength_self, ENNReal.ofReal_one]
      exact one_le_multOuterMeasure _
    · let d : ℕ → ℝ := fun n ↦ ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 3)
      have hd_pos : ∀ n, 0 < d n := fun n ↦ div_pos (sub_pos.mpr hlt) (by positivity)
      have hd_small : ∀ n, 2 * d n < (b : ℝ) - (a : ℝ) := fun n ↦ by
        dsimp only [d]
        have hn : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc
          2 * (((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 3)) =
              ((b : ℝ) - (a : ℝ)) * (2 / ((n : ℝ) + 3)) := by ring
          _ < ((b : ℝ) - (a : ℝ)) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hn) (sub_pos.mpr hlt)
          _ = (b : ℝ) - (a : ℝ) := mul_one _
      have ha_pos : (0 : ℝ) < (a : ℝ) := a.2
      let c : ℕ → Set.Ioi (0 : ℝ) := fun n ↦ ⟨(a : ℝ) + d n, add_pos ha_pos (hd_pos n)⟩
      let e : ℕ → Set.Ioi (0 : ℝ) := fun n ↦
        ⟨(b : ℝ) - d n, Set.mem_Ioi.mpr (by linarith [ha_pos, hd_small n, hd_pos n])⟩
      have hce : ∀ n, c n ≤ e n := fun n ↦ by
        change (a : ℝ) + d n ≤ (b : ℝ) - d n
        linarith [hd_small n]
      have hsub : ∀ n, Set.Icc (c n) (e n) ⊆ Set.Ioo a b := fun n x hx ↦
        ⟨lt_of_lt_of_le (by change (a : ℝ) < (a : ℝ) + d n; linarith [hd_pos n]) hx.1,
         lt_of_le_of_lt hx.2 (by change (b : ℝ) - d n < (b : ℝ); linarith [hd_pos n])⟩
      have hle_seq : ∀ n : ℕ,
          ENNReal.ofReal (intervalLength (c n) (e n)) ≤ multOuterMeasure (Set.Ioo a b) := by
        intro n
        rw [← multOuterMeasure_Icc (hce n)]
        exact multOuterMeasure_mono (hsub n)
      have hd_lim : Filter.Tendsto d Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc_lim : Filter.Tendsto (fun n ↦ (c n : ℝ)) Filter.atTop (𝓝 (a : ℝ)) := by
        simpa using tendsto_const_nhds.add hd_lim
      have he_lim : Filter.Tendsto (fun n ↦ (e n : ℝ)) Filter.atTop (𝓝 (b : ℝ)) := by
        simpa using tendsto_const_nhds.sub hd_lim
      have hlen_lim : Filter.Tendsto (fun n ↦ intervalLength (c n) (e n))
          Filter.atTop (𝓝 (intervalLength a b)) := by
        simp_rw [intervalLength_def]
        exact he_lim.mul (hc_lim.inv₀ a.2.ne')
      exact le_of_tendsto (ENNReal.tendsto_ofReal hlen_lim) (Filter.Eventually.of_forall hle_seq)

/-- The multiplicative exterior measure of a half-open interval `[a, b)` with `a ≤ b` in
`Set.Ioi (0 : ℝ)` equals `ENNReal.ofReal (intervalLength a b)`. -/
theorem multOuterMeasure_Ico {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Ico a b) = ENNReal.ofReal (intervalLength a b) := by
  refine le_antisymm ?_ ?_
  · exact (multOuterMeasure_mono Set.Ico_subset_Icc_self).trans (multOuterMeasure_Icc hab).le
  · exact (multOuterMeasure_Ioo hab).symm.le.trans (multOuterMeasure_mono Set.Ioo_subset_Ico_self)

/-- The multiplicative exterior measure of a half-open interval `(a, b]` with `a ≤ b` in
`Set.Ioi (0 : ℝ)` equals `ENNReal.ofReal (intervalLength a b)`. -/
theorem multOuterMeasure_Ioc {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Ioc a b) = ENNReal.ofReal (intervalLength a b) := by
  refine le_antisymm ?_ ?_
  · exact (multOuterMeasure_mono Set.Ioc_subset_Icc_self).trans (multOuterMeasure_Icc hab).le
  · exact (multOuterMeasure_Ioo hab).symm.le.trans (multOuterMeasure_mono Set.Ioo_subset_Ioc_self)

/-- Any open ray `Set.Ioi a` in `Set.Ioi (0 : ℝ)` has infinite multiplicative exterior measure. -/
theorem multOuterMeasure_Ioi (a : Set.Ioi (0 : ℝ)) : multOuterMeasure (Set.Ioi a) = ⊤ := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := a.2
  let c : Set.Ioi (0 : ℝ) := ⟨(a : ℝ) * 2, Set.mem_Ioi.mpr (by positivity)⟩
  let b : ℕ → Set.Ioi (0 : ℝ) := fun n ↦
    ⟨(a : ℝ) * ((n : ℝ) + 2), Set.mem_Ioi.mpr (by positivity)⟩
  have hcb : ∀ n : ℕ, c ≤ b n := fun n ↦ by
    change (a : ℝ) * 2 ≤ (a : ℝ) * ((n : ℝ) + 2)
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_left hn ha_pos.le
  have hsub : ∀ n : ℕ, Set.Icc c (b n) ⊆ Set.Ioi a := fun n x hx ↦
    lt_of_lt_of_le (by change (a : ℝ) < (a : ℝ) * 2; linarith [ha_pos]) hx.1
  have hlen : ∀ n : ℕ, intervalLength c (b n) = ((n : ℝ) + 2) / 2 := fun n ↦ by
    rw [intervalLength_def]
    dsimp only [c, b]
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
    field_simp [ha_ne]
  have hle : ∀ n : ℕ, ENNReal.ofReal (((n : ℝ) + 2) / 2) ≤ multOuterMeasure (Set.Ioi a) := by
    intro n
    rw [← hlen n, ← multOuterMeasure_Icc (hcb n)]
    exact multOuterMeasure_mono (hsub n)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 2) / 2))
      Filter.atTop (𝓝 ⊤) := by
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
      zero_lt_two
  exact top_unique (le_of_tendsto htend (Filter.Eventually.of_forall hle))

/-- Any closed ray `Set.Ici a` in `Set.Ioi (0 : ℝ)` has infinite multiplicative exterior
measure. -/
theorem multOuterMeasure_Ici (a : Set.Ioi (0 : ℝ)) : multOuterMeasure (Set.Ici a) = ⊤ :=
  eq_top_mono (multOuterMeasure_mono Set.Ioi_subset_Ici_self) (multOuterMeasure_Ioi a)

/-- Any open downward ray `Set.Iio a` in `Set.Ioi (0 : ℝ)` has infinite multiplicative exterior
measure. -/
theorem multOuterMeasure_Iio (a : Set.Ioi (0 : ℝ)) : multOuterMeasure (Set.Iio a) = ⊤ := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := a.2
  let c : ℕ → Set.Ioi (0 : ℝ) := fun n ↦
    ⟨(a : ℝ) / (2 * ((n : ℝ) + 2)), Set.mem_Ioi.mpr (by positivity)⟩
  let d : Set.Ioi (0 : ℝ) := ⟨(a : ℝ) / 2, Set.mem_Ioi.mpr (by positivity)⟩
  have hcd : ∀ n : ℕ, c n ≤ d := fun n ↦ by
    change (a : ℝ) / (2 * ((n : ℝ) + 2)) ≤ (a : ℝ) / 2
    have hn : (2 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_left ha_pos.le zero_lt_two hn
  have hsub : ∀ n : ℕ, Set.Icc (c n) d ⊆ Set.Iio a := fun n x hx ↦
    lt_of_le_of_lt hx.2 (by change (a : ℝ) / 2 < (a : ℝ); linarith [ha_pos])
  have hlen : ∀ n : ℕ, intervalLength (c n) d = (n : ℝ) + 2 := fun n ↦ by
    rw [intervalLength_def]
    dsimp only [c, d]
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
    field_simp [ha_ne]
  have hle : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 2) ≤ multOuterMeasure (Set.Iio a) := by
    intro n
    rw [← hlen n, ← multOuterMeasure_Icc (hcd n)]
    exact multOuterMeasure_mono (hsub n)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 2)) Filter.atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact top_unique (le_of_tendsto htend (Filter.Eventually.of_forall hle))

/-- Any closed downward ray `Set.Iic a` in `Set.Ioi (0 : ℝ)` has infinite multiplicative exterior
measure. -/
theorem multOuterMeasure_Iic (a : Set.Ioi (0 : ℝ)) : multOuterMeasure (Set.Iic a) = ⊤ :=
  eq_top_mono (multOuterMeasure_mono Set.Iio_subset_Iic_self) (multOuterMeasure_Iio a)

/-- The subset `{x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}` corresponding to `(0, 1)` has infinite
multiplicative exterior measure. -/
theorem multOuterMeasure_Ioo_zero_one :
    multOuterMeasure {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} = ⊤ :=
  multOuterMeasure_Iio ⟨1, zero_lt_one⟩

/-- The whole space `Set.Ioi (0 : ℝ)` has infinite multiplicative exterior measure. -/
@[simp]
theorem multOuterMeasure_univ : multOuterMeasure Set.univ = ⊤ :=
  eq_top_mono (multOuterMeasure_mono (Set.subset_univ _)) multOuterMeasure_Ioo_zero_one

end IntervalEvaluations

section Submultiplicativity

/-- Countable submultiplicativity of `multOuterMeasure` over `ℕ`-indexed families of sets. -/
theorem multOuterMeasure_iUnion_le (E : ℕ → Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure (⋃ j, E j) ≤ ennSeqProd (fun j ↦ multOuterMeasure (E j)) := by
  by_cases htop : ennSeqProd (fun j ↦ multOuterMeasure (E j)) = ⊤
  · rw [htop]
    exact le_top
  have h1 : ∀ j, 1 ≤ multOuterMeasure (E j) := fun j ↦ one_le_multOuterMeasure (E j)
  have hne : ∀ j, multOuterMeasure (E j) ≠ ⊤ := fun j hj ↦ by
    have hle : multOuterMeasure (E j) ≤ ∏ k ∈ Finset.range (j + 1), multOuterMeasure (E k) := by
      have hsub : {j} ⊆ Finset.range (j + 1) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_range.2 (Nat.lt_succ_self j))
      simpa using Finset.prod_le_prod_of_subset_of_one_le hsub fun k _ _ ↦ h1 k
    have htop' : ennSeqProd (fun k ↦ multOuterMeasure (E k)) = ⊤ :=
      top_unique ((hj ▸ hle).trans (prod_range_le_ennSeqProd _ (j + 1)))
    exact htop htop'
  refine le_of_forall_one_add_mul_le htop fun ε hε0 hε1 ↦ ?_
  let r : ℕ → ℝ := fun j ↦ (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))
  have hr : ∀ j, 1 < r j := fun j ↦ one_lt_one_add_pow_div hε0 hε1 j
  have hex : ∀ j, ∃ a b : ℕ → Set.Ioi (0 : ℝ),
      (∀ i, a i < b i) ∧
      (E j ⊆ ⋃ i, Set.Icc (a i) (b i)) ∧
      seqProd (fun i ↦ intervalLength (a i) (b i)) <
        ENNReal.ofReal (r j) * multOuterMeasure (E j) := by
    intro j
    have hlt_mul := lt_ofReal_mul_of_one_lt (h1 j) (hne j) (hr j)
    rw [multOuterMeasure_def] at hlt_mul
    obtain ⟨a, ha⟩ := iInf_lt_iff.mp hlt_mul
    obtain ⟨b, hb⟩ := iInf_lt_iff.mp ha
    obtain ⟨hab, hcov_lt⟩ := iInf_lt_iff.mp hb
    obtain ⟨hcov, hseq⟩ := iInf_lt_iff.mp hcov_lt
    exact ⟨a, b, hab, hcov, hseq⟩
  choose a b hab hcov hseq using hex
  let σ : ℕ → ℕ × ℕ := Nat.pairEquiv.symm
  let A : ℕ → Set.Ioi (0 : ℝ) := fun k ↦ a (σ k).1 (σ k).2
  let B : ℕ → Set.Ioi (0 : ℝ) := fun k ↦ b (σ k).1 (σ k).2
  have hAB : ∀ k, A k < B k := fun k ↦ hab (σ k).1 (σ k).2
  have hcov_union : (⋃ j, E j) ⊆ ⋃ k, Set.Icc (A k) (B k) := by
    refine Set.iUnion_subset fun j x hx ↦ ?_
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov j hx)
    refine Set.mem_iUnion.mpr ⟨Nat.pairEquiv (j, i), ?_⟩
    simpa [A, B, σ] using hxi
  let L : ℕ → ℕ → ℝ := fun j i ↦ intervalLength (a j i) (b j i)
  have hL : ∀ j i, 1 ≤ L j i := fun j i ↦ one_le_intervalLength (hab j i).le
  have hr_le : ennSeqProd (fun j ↦ ENNReal.ofReal (r j)) ≤ ENNReal.ofReal (1 + ε) := by
    rw [ennSeqProd_ofReal_eq_seqProd fun j ↦ (zero_lt_one.trans (hr j)).le]
    simpa [r, pow_one] using seqProd_div_succ_le (g := fun j ↦ 1 + ε ^ (j + 1))
      fun j ↦ le_add_of_nonneg_right (pow_nonneg hε0.le _)
  calc
    multOuterMeasure (⋃ j, E j) ≤ seqProd (fun k ↦ L (σ k).1 (σ k).2) :=
      multOuterMeasure_le_of_cover hAB hcov_union
    _ = unorderedDoubleProd L :=
      seqProd_comp_bijective_prod hL Nat.pairEquiv.symm.bijective
    _ = ennSeqProd (fun j ↦ seqProd (fun i ↦ L j i)) :=
      unorderedDoubleProd_eq_iter_fst hL
    _ ≤ ennSeqProd (fun j ↦ ENNReal.ofReal (r j) * multOuterMeasure (E j)) :=
      ennSeqProd_le_ennSeqProd fun j ↦ (hseq j).le
    _ = ennSeqProd (fun j ↦ ENNReal.ofReal (r j)) *
          ennSeqProd (fun j ↦ multOuterMeasure (E j)) :=
      ennSeqProd_mul_distrib (fun j ↦ ENNReal.one_le_ofReal.mpr (hr j).le) h1
    _ ≤ ENNReal.ofReal (1 + ε) * ennSeqProd (fun j ↦ multOuterMeasure (E j)) :=
      mul_le_mul' hr_le le_rfl

/-- Countable submultiplicativity of `multOuterMeasure` over an arbitrary `[Countable ι]` index
type, expressed as an unconditional product `∏' j : ι, multOuterMeasure (E j)`. -/
theorem multOuterMeasure_iUnion_le_tprod {ι : Type*} [Countable ι]
    (E : ι → Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure (⋃ j : ι, E j) ≤ ∏' j : ι, multOuterMeasure (E j) := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  let F : ℕ → Set (Set.Ioi (0 : ℝ)) := fun n ↦ if h : ∃ j : ι, g j = n then E h.choose else ∅
  have hcomp : ∀ j : ι, F (g j) = E j := fun j ↦ by
    have hex : ∃ k : ι, g k = g j := ⟨j, rfl⟩
    dsimp only [F]
    rw [dite_eq_left hex, hg hex.choose_spec]
  have hsub : (⋃ j : ι, E j) ⊆ ⋃ n : ℕ, F n := by
    refine Set.iUnion_subset fun j ↦ ?_
    rw [← hcomp j]
    exact Set.subset_iUnion F (g j)
  have hmul_supp : Function.mulSupport (fun n ↦ multOuterMeasure (F n)) ⊆ Set.range g := by
    refine Function.mulSupport_subset_iff'.mpr fun n hn ↦ ?_
    have hnot : ¬ ∃ j : ι, g j = n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj⟩
    dsimp only [F]
    rw [dite_eq_right hnot, multOuterMeasure_empty]
  have htprod : (∏' j : ι, multOuterMeasure (E j)) = ∏' n : ℕ, multOuterMeasure (F n) := by
    have hcongr : (fun j : ι ↦ multOuterMeasure (E j)) = fun j : ι ↦ multOuterMeasure (F (g j)) :=
      funext fun j ↦ by rw [hcomp j]
    rw [hcongr]
    exact hg.tprod_eq hmul_supp
  calc
    multOuterMeasure (⋃ j : ι, E j) ≤ multOuterMeasure (⋃ n : ℕ, F n) :=
      multOuterMeasure_mono hsub
    _ ≤ ennSeqProd (fun n ↦ multOuterMeasure (F n)) :=
      multOuterMeasure_iUnion_le F
    _ = ∏' n : ℕ, multOuterMeasure (F n) :=
      ennSeqProd_eq_tprod_of_one_le fun n ↦ one_le_multOuterMeasure (F n)
    _ = ∏' j : ι, multOuterMeasure (E j) := htprod.symm

/-- Binary submultiplicativity of `multOuterMeasure`. -/
theorem multOuterMeasure_union_le (E₁ E₂ : Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure (E₁ ∪ E₂) ≤ multOuterMeasure E₁ * multOuterMeasure E₂ := by
  have hunion : E₁ ∪ E₂ = ⋃ b : Bool, cond b E₁ E₂ := by
    ext x
    simp [Bool.exists_bool, or_comm]
  have htprod : (∏' b : Bool, multOuterMeasure (cond b E₁ E₂)) =
      multOuterMeasure E₁ * multOuterMeasure E₂ := by
    rw [tprod_fintype, Fintype.prod_bool]
    rfl
  rw [hunion, ← htprod]
  exact multOuterMeasure_iUnion_le_tprod (fun b ↦ cond b E₁ E₂)

end Submultiplicativity

section GDeltaApproximation

/-- For every subset `E` of `Set.Ioi (0 : ℝ)` and every `ε > 0`, there exists an open set `G`
containing `E` with `multOuterMeasure G ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure E`. -/
theorem exists_isOpen_multOuterMeasure_le (E : Set (Set.Ioi (0 : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set (Set.Ioi (0 : ℝ)),
      IsOpen G ∧ E ⊆ G ∧ multOuterMeasure G ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure E := by
  by_cases htop : multOuterMeasure E = ⊤
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ E, ?_⟩
    have hpos : ENNReal.ofReal (1 + ε) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    rw [htop, ENNReal.mul_top hpos, multOuterMeasure_univ]
  let δ : ℝ := min (1 / 2) ε
  have hδ0 : 0 < δ := lt_min (by norm_num) hε
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le : δ ≤ ε := min_le_right _ _
  let s : ℝ := Real.sqrt (1 + δ)
  have hs_gt : 1 < s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hlt_mul : multOuterMeasure E < ENNReal.ofReal s * multOuterMeasure E :=
    lt_ofReal_mul_of_one_lt (one_le_multOuterMeasure E) htop hs_gt
  rw [multOuterMeasure_def] at hlt_mul
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hlt_mul
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp ha
  obtain ⟨hab, hcov_lt⟩ := iInf_lt_iff.mp hb
  obtain ⟨hcov, hseq⟩ := iInf_lt_iff.mp hcov_lt
  let r : ℕ → ℝ := fun j ↦ Real.sqrt (1 + δ ^ (j + 1)) / Real.sqrt (1 + δ ^ (j + 2))
  have hr : ∀ j, 1 < r j := fun j ↦ one_lt_sqrt_one_add_pow_div hδ0 hδ1 j
  obtain ⟨a', b', ha'b', hsub, _, hprod⟩ :=
    exists_Ioo_cover_seqProd_le (fun j ↦ (hab j).le) hr
  let G : Set (Set.Ioi (0 : ℝ)) := ⋃ j, Set.Ioo (a' j) (b' j)
  refine ⟨G, isOpen_iUnion fun _ ↦ isOpen_Ioo, hcov.trans (Set.iUnion_mono hsub), ?_⟩
  have hG_cov : G ⊆ ⋃ j, Set.Icc (a' j) (b' j) :=
    Set.iUnion_mono fun _ ↦ Set.Ioo_subset_Icc_self
  have hr_le : seqProd r ≤ ENNReal.ofReal s := by
    simpa [r, s, pow_one] using seqProd_div_succ_le (g := fun j ↦ Real.sqrt (1 + δ ^ (j + 1)))
      fun j ↦ Real.one_le_sqrt.mpr (le_add_of_nonneg_right (pow_nonneg hδ0.le _))
  have hss : ENNReal.ofReal s * ENNReal.ofReal s = ENNReal.ofReal (1 + δ) := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hs_gt.le)]
    congr 1
    exact Real.mul_self_sqrt (by positivity)
  calc
    multOuterMeasure G ≤ seqProd (fun j ↦ intervalLength (a' j) (b' j)) :=
      multOuterMeasure_le_of_cover ha'b' hG_cov
    _ ≤ seqProd r * seqProd (fun j ↦ intervalLength (a j) (b j)) := hprod
    _ ≤ ENNReal.ofReal s * (ENNReal.ofReal s * multOuterMeasure E) :=
      mul_le_mul' hr_le hseq.le
    _ = (ENNReal.ofReal s * ENNReal.ofReal s) * multOuterMeasure E := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (1 + δ) * multOuterMeasure E := by rw [hss]
    _ ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure E :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- Every subset `E` of `Set.Ioi (0 : ℝ)` is contained in a $G_\delta$ set `H` having the same
multiplicative exterior measure as `E`. -/
theorem exists_isGDelta_multOuterMeasure_eq (E : Set (Set.Ioi (0 : ℝ))) :
    ∃ H : Set (Set.Ioi (0 : ℝ)), IsGδ H ∧ E ⊆ H ∧ multOuterMeasure H = multOuterMeasure E := by
  have hex : ∀ n : ℕ, ∃ G : Set (Set.Ioi (0 : ℝ)),
      IsOpen G ∧ E ⊆ G ∧
        multOuterMeasure G ≤ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) * multOuterMeasure E :=
    fun n ↦ exists_isOpen_multOuterMeasure_le E (by positivity)
  choose G hG_open hEG hG_le using hex
  let H : Set (Set.Ioi (0 : ℝ)) := ⋂ n : ℕ, G n
  have hEH : E ⊆ H := Set.subset_iInter hEG
  refine ⟨H, IsGδ.iInter_of_isOpen hG_open, hEH, le_antisymm ?_ (multOuterMeasure_mono hEH)⟩
  by_cases htop : multOuterMeasure E = ⊤
  · rw [htop]
    exact le_top
  have hG_lim : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) * multOuterMeasure E)
      Filter.atTop (𝓝 (ENNReal.ofReal (1 + 0) * multOuterMeasure E)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr htop)
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [add_zero, ENNReal.ofReal_one, one_mul] at hG_lim
  refine ge_of_tendsto hG_lim (Filter.Eventually.of_forall fun n ↦ ?_)
  exact (multOuterMeasure_mono (Set.iInter_subset G n)).trans (hG_le n)

/-- For every subset `E` of `Set.Ioi (0 : ℝ)`, `multOuterMeasure E` equals the infimum of
`multOuterMeasure G` over all open sets `G` containing `E`. -/
theorem multOuterMeasure_eq_iInf_isOpen (E : Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure E =
      ⨅ (G : Set (Set.Ioi (0 : ℝ))) (_ : IsOpen G) (_ : E ⊆ G), multOuterMeasure G := by
  refine le_antisymm
    (le_iInf fun G ↦ le_iInf fun _ ↦ le_iInf fun hEG ↦ multOuterMeasure_mono hEG) ?_
  by_cases htop : multOuterMeasure E = ⊤
  · rw [htop]
    exact le_top
  refine le_of_forall_one_add_mul_le htop fun ε hε0 _ ↦ ?_
  obtain ⟨G, hG_open, hEG, hG_le⟩ := exists_isOpen_multOuterMeasure_le E hε0
  exact (iInf_le_of_le G <| iInf_le_of_le hG_open <| iInf_le _ hEG).trans hG_le

end GDeltaApproximation

section LogOuterMeasureBridge

private lemma ennreal_log_prod_range (c : ℕ → ℝ≥0∞) (N : ℕ) :
    ENNReal.log (∏ j ∈ Finset.range N, c j) = ∑ j ∈ Finset.range N, ENNReal.log (c j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ENNReal.log_mul_add, ih]

private lemma coe_ennreal_sum_range (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ((∑ j ∈ Finset.range N, f j : ℝ≥0∞) : EReal) = ∑ j ∈ Finset.range N, (f j : EReal) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, EReal.coe_ennreal_add, ih]

private lemma coe_ennreal_log_toENNReal_multOuterMeasure (E : Set (Set.Ioi (0 : ℝ))) :
    (((ENNReal.log (multOuterMeasure E)).toENNReal : ℝ≥0∞) : EReal) =
      ENNReal.log (multOuterMeasure E) :=
  EReal.coe_toENNReal (ENNReal.zero_le_log_iff.mpr (one_le_multOuterMeasure E))

/-- The additive `MeasureTheory.OuterMeasure` on `Set.Ioi (0 : ℝ)` associated to
`multOuterMeasure` via `ENNReal.log`. -/
noncomputable def logMultOuterMeasure : OuterMeasure (Set.Ioi (0 : ℝ)) where
  measureOf E := (ENNReal.log (multOuterMeasure E)).toENNReal
  empty := by simp
  mono {s₁ s₂} h := EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (multOuterMeasure_mono h))
  iUnion_nat s _ := by
    let S : ℝ≥0∞ := ∑' j, (ENNReal.log (multOuterMeasure (s j))).toENNReal
    have hfin : ∀ N : ℕ, ∏ j ∈ Finset.range N, multOuterMeasure (s j) ≤ EReal.exp (S : EReal) := by
      intro N
      have hlog : ENNReal.log (∏ j ∈ Finset.range N, multOuterMeasure (s j)) ≤ (S : EReal) := by
        rw [ennreal_log_prod_range]
        have hcongr : ∑ j ∈ Finset.range N, ENNReal.log (multOuterMeasure (s j)) =
            ∑ j ∈ Finset.range N, (((ENNReal.log (multOuterMeasure (s j))).toENNReal : ℝ≥0∞) :
              EReal) :=
          Finset.sum_congr rfl fun j _ ↦ (coe_ennreal_log_toENNReal_multOuterMeasure (s j)).symm
        rw [hcongr, ← coe_ennreal_sum_range, EReal.coe_ennreal_le_coe_ennreal_iff]
        exact sum_le_tsum (Finset.range N)
      calc
        ∏ j ∈ Finset.range N, multOuterMeasure (s j) =
            EReal.exp (ENNReal.log (∏ j ∈ Finset.range N, multOuterMeasure (s j))) :=
          (ENNReal.exp_log _).symm
        _ ≤ EReal.exp (S : EReal) := EReal.expOrderIso.monotone hlog
    have henn : ennSeqProd (fun j ↦ multOuterMeasure (s j)) ≤ EReal.exp (S : EReal) := by
      rw [ennSeqProd_def]
      exact iSup_le hfin
    have hlog_union : ENNReal.log (multOuterMeasure (⋃ j, s j)) ≤ (S : EReal) := by
      calc
        ENNReal.log (multOuterMeasure (⋃ j, s j)) ≤
            ENNReal.log (EReal.exp (S : EReal)) :=
          ENNReal.log_le_log ((multOuterMeasure_iUnion_le s).trans henn)
        _ = (S : EReal) := EReal.log_exp (S : EReal)
    calc
      (ENNReal.log (multOuterMeasure (⋃ j, s j))).toENNReal ≤ (S : EReal).toENNReal :=
        EReal.toENNReal_le_toENNReal hlog_union
      _ = S := EReal.toENNReal_coe

/-- Evaluation formula for `logMultOuterMeasure`. -/
theorem logMultOuterMeasure_apply (E : Set (Set.Ioi (0 : ℝ))) :
    logMultOuterMeasure E = (ENNReal.log (multOuterMeasure E)).toENNReal :=
  rfl

/-- Recovering `multOuterMeasure` from `logMultOuterMeasure` via `EReal.exp`. -/
@[simp]
theorem exp_logMultOuterMeasure_eq (E : Set (Set.Ioi (0 : ℝ))) :
    EReal.exp (logMultOuterMeasure E : EReal) = multOuterMeasure E := by
  rw [logMultOuterMeasure_apply, coe_ennreal_log_toENNReal_multOuterMeasure, ENNReal.exp_log]

/-- A subset of `Set.Ioi (0 : ℝ)` has zero `logMultOuterMeasure` if and only if its
multiplicative exterior measure equals `1`. -/
@[simp]
theorem logMultOuterMeasure_eq_zero_iff (E : Set (Set.Ioi (0 : ℝ))) :
    logMultOuterMeasure E = 0 ↔ multOuterMeasure E = 1 := by
  rw [logMultOuterMeasure_apply, EReal.toENNReal_eq_zero_iff, ENNReal.log_le_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (one_le_multOuterMeasure E), fun h ↦ h.le⟩

/-- Carathéodory measurability for `logMultOuterMeasure` is equivalent to multiplicative
Carathéodory splitting for `multOuterMeasure`. -/
theorem isCaratheodory_logMultOuterMeasure_iff (E : Set (Set.Ioi (0 : ℝ))) :
    logMultOuterMeasure.IsCaratheodory E ↔
      ∀ A : Set (Set.Ioi (0 : ℝ)),
        multOuterMeasure A = multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E) := by
  refine forall_congr' fun A ↦ ?_
  have h1 : (logMultOuterMeasure A : EReal) = ENNReal.log (multOuterMeasure A) := by
    rw [logMultOuterMeasure_apply, coe_ennreal_log_toENNReal_multOuterMeasure]
  have h2 : ((logMultOuterMeasure (A ∩ E) + logMultOuterMeasure (A \ E) : ℝ≥0∞) : EReal) =
      ENNReal.log (multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E)) := by
    rw [EReal.coe_ennreal_add, logMultOuterMeasure_apply, logMultOuterMeasure_apply,
      coe_ennreal_log_toENNReal_multOuterMeasure, coe_ennreal_log_toENNReal_multOuterMeasure,
      ENNReal.log_mul_add]
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, h1, h2, ENNReal.log_eq_iff]

end LogOuterMeasureBridge

end Papers.arxiv_2106_02784
