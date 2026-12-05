module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A multiplicative measure on
   the positive real axis", arXiv:2106.02784, https://arxiv.org/abs/2106.02784. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2106_02784.OuterMeasure

/-!
# $\mu$-Measurable Sets, Carathéodory Characterization, and the Multiplicative Measure

This module formalizes the second half of Section 3 of Pablo Rocha,
*A multiplicative measure on the positive real axis* (`arXiv:2106.02784`,
`main.tex`, lines 403–587; CC0 1.0), defining $\mu$-measurability
on `Set.Ioi (0 : ℝ)`, proving Properties 1)–10), establishing the $\sigma$-algebra of
$\mu$-measurable sets containing all Borel sets, proving countable multiplicativity and
Carathéodory's characterization, constructing `logMultMeasure` via `OuterMeasure.toMeasure`, and
summarizing the main existence theorem.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2106_02784`:

- **Measurability predicate and basic properties (`1)`–`3)`)**:
  - `IsMultMeasurable`, `isMultMeasurable_def`, `isMultMeasurable_iff`.
  - `isMultMeasurable_of_isOpen`, `isMultMeasurable_empty`, `isMultMeasurable_univ`,
    `isMultMeasurable_Ioo_zero_one`.
  - `isMultMeasurable_of_multOuterMeasure_eq_one`, `isMultMeasurable_singleton`,
    `multOuterMeasure_eq_one_of_countable`, `isMultMeasurable_of_countable`.
  - `isMultMeasurable_iUnion`, `isMultMeasurable_iUnion_countable`, `isMultMeasurable_union`.
- **Intervals and `OrdConnected` sets (`4)`)**:
  - `isMultMeasurable_of_ordConnected`, `multOuterMeasure_of_ordConnected`,
    `isMultMeasurable_Icc`, `isMultMeasurable_Ioo`, `isMultMeasurable_Ico`,
    `isMultMeasurable_Ioc`, `isMultMeasurable_Ioi`, `isMultMeasurable_Ici`,
    `isMultMeasurable_Iio`, `isMultMeasurable_Iic`.
- **Positive-distance splitting and finite nonoverlapping interval unions (`6)`, `5)`)**:
  - `multOuterMeasure_union_eq_of_pos_dist`, `multOuterMeasure_union_eq_of_sInf_dist_pos`,
    `multOuterMeasure_biUnion_eq_prod_of_disjoint_compact`.
  - `isMultMeasurable_biUnion_ordConnected`,
    `multOuterMeasure_biUnion_of_pairwise_disjoint_interior`.
- **Compact, closed, complement, intersection, and inner-closed approximation (`7)`–`10)`)**:
  - `isMultMeasurable_of_isCompact`, `isMultMeasurable_of_isClosed`.
  - `IsMultMeasurable.compl`, `isMultMeasurable_compl_iff`, `isMultMeasurable_iInter`,
    `isMultMeasurable_iInter_countable`, `isMultMeasurable_inter`, `isMultMeasurable_sdiff`,
    `isMultMeasurable_iff_forall_isClosed`.
- **$\sigma$-algebra, countable multiplicativity, Carathéodory, and summary theorem**:
  - `multMeasurableSpace`, `measurableSet_multMeasurableSpace_iff`,
    `borel_le_multMeasurableSpace`, `isMultMeasurable_of_measurableSet`.
  - `multOuterMeasure_iUnion_of_pairwise_disjoint`,
    `multOuterMeasure_iUnion_eq_tprod_of_pairwise_disjoint`,
    `multOuterMeasure_union_eq_of_disjoint`.
  - `isMultMeasurable_iff_caratheodory`, `multMeasurableSpace_eq_caratheodory`,
    `logMultMeasure`, `logMultMeasure_apply`, `exp_logMultMeasure_eq`,
    `sigmaFinite_logMultMeasure`, `exists_multiplicative_measure`,
    `exists_multiplicative_measure_countable`.

## Source correspondence

- `main.tex` Section 3 (`lines 403–444`, def & `1)`–`3)`):
  `IsMultMeasurable`, `isMultMeasurable_of_isOpen`, `isMultMeasurable_empty`,
  `isMultMeasurable_univ`, `isMultMeasurable_Ioo_zero_one`,
  `isMultMeasurable_of_multOuterMeasure_eq_one`, `isMultMeasurable_singleton`,
  `multOuterMeasure_eq_one_of_countable`, `isMultMeasurable_of_countable`,
  `isMultMeasurable_iUnion`, `isMultMeasurable_iUnion_countable`, `isMultMeasurable_union`.
- `main.tex` Section 3 (`lines 448–474`, `4)`–`6)`):
  `isMultMeasurable_of_ordConnected`, `multOuterMeasure_of_ordConnected`,
  `isMultMeasurable_biUnion_ordConnected`,
  `multOuterMeasure_biUnion_of_pairwise_disjoint_interior`,
  `multOuterMeasure_union_eq_of_pos_dist`, `multOuterMeasure_union_eq_of_sInf_dist_pos`.
- `main.tex` Section 3 (`lines 478–520`, `7)`–`10)`):
  `isMultMeasurable_of_isCompact`, `isMultMeasurable_of_isClosed`,
  `IsMultMeasurable.compl`, `isMultMeasurable_compl_iff`, `isMultMeasurable_iInter`,
  `isMultMeasurable_iInter_countable`, `isMultMeasurable_inter`, `isMultMeasurable_sdiff`,
  `isMultMeasurable_iff_forall_isClosed`.
- `main.tex` Section 3 (`lines 525–587`, theorems):
  `multMeasurableSpace`, `borel_le_multMeasurableSpace`,
  `multOuterMeasure_iUnion_of_pairwise_disjoint`,
  `multOuterMeasure_iUnion_eq_tprod_of_pairwise_disjoint`,
  `multOuterMeasure_union_eq_of_disjoint`, `isMultMeasurable_iff_caratheodory`,
  `multMeasurableSpace_eq_caratheodory`, `logMultMeasure`, `sigmaFinite_logMultMeasure`,
  `exists_multiplicative_measure`, `exists_multiplicative_measure_countable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_02784

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

section Helpers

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

private lemma one_lt_one_add_pow_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) :
    1 < (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2)) := by
  have hpow : ε ^ (j + 2) < ε ^ (j + 1) := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hε0 _) hε1
  have hden : 0 < 1 + ε ^ (j + 2) := by positivity
  rw [one_lt_div hden]
  linarith

private lemma prod_range_one_add_pow_div_of_pos {ε : ℝ} (hε0 : 0 < ε) (N : ℕ) :
    ∏ j ∈ Finset.range N, ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) =
      (1 + ε) / (1 + ε ^ (N + 1)) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, pow_one, div_self (by positivity)]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have hne : 1 + ε ^ (N + 1) ≠ 0 := by positivity
    rw [div_mul_div_cancel₀ hne]

private lemma ennSeqProd_one_add_pow_div_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ennSeqProd (fun j ↦ ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2)))) ≤
      ENNReal.ofReal (1 + ε) := by
  rw [ennSeqProd_ofReal_eq_seqProd fun j ↦
    (zero_lt_one.trans (one_lt_one_add_pow_div hε0 hε1 j)).le]
  rw [seqProd_def]
  refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
  rw [partialProd_def, prod_range_one_add_pow_div_of_pos hε0 N]
  exact div_le_self (by positivity) (by linarith [pow_nonneg hε0.le (N + 1)])

private lemma isCompact_Icc_Ioi (a b : Set.Ioi (0 : ℝ)) : IsCompact (Set.Icc a b) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Set.Icc a b) = Set.Icc (a : ℝ) (b : ℝ) := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact ⟨⟨x, lt_of_lt_of_le a.2 hx.1⟩, hx, rfl⟩
  rw [himg]
  exact isCompact_Icc

private noncomputable def shellLeft (k : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨((k : ℝ) + 1)⁻¹, Set.mem_Ioi.mpr (by positivity)⟩

private noncomputable def shellRight (k : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨(k : ℝ) + 1, Set.mem_Ioi.mpr (by positivity)⟩

private noncomputable def shellIcc (k : ℕ) : Set (Set.Ioi (0 : ℝ)) :=
  Set.Icc (shellLeft k) (shellRight k)

private lemma shellLeft_le_shellRight (k : ℕ) : shellLeft k ≤ shellRight k := by
  change ((k : ℝ) + 1)⁻¹ ≤ (k : ℝ) + 1
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (inv_le_one_of_one_le₀ hk).trans hk

private lemma isCompact_shellIcc (k : ℕ) : IsCompact (shellIcc k) :=
  isCompact_Icc_Ioi (shellLeft k) (shellRight k)

private lemma shellIcc_mono : Monotone shellIcc := by
  intro m n hmn x hx
  have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact ⟨(inv_anti₀ hm_pos hm_le).trans hx.1, hx.2.trans hm_le⟩

private lemma iUnion_shellIcc : (⋃ k : ℕ, shellIcc k) = Set.univ := by
  ext x
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (x : ℝ) (x : ℝ)⁻¹)
  have hx_lt : (x : ℝ) < (k : ℝ) + 1 :=
    (le_max_left _ _).trans_lt (hk.trans (lt_add_one _))
  have hinv_lt : (x : ℝ)⁻¹ < (k : ℝ) + 1 :=
    (le_max_right _ _).trans_lt (hk.trans (lt_add_one _))
  have hleft : shellLeft k ≤ x := by
    change ((k : ℝ) + 1)⁻¹ ≤ (x : ℝ)
    rw [← inv_inv (x : ℝ)]
    exact inv_anti₀ (inv_pos.mpr x.2) hinv_lt.le
  exact Set.mem_iUnion.mpr ⟨k, hleft, hx_lt.le⟩

private lemma tprod_eq_iSup_finset_of_one_le {α : Type*} {f : α → ℝ≥0∞} (hf : ∀ x, 1 ≤ f x) :
    (∏' x, f x) = ⨆ s : Finset α, ∏ x ∈ s, f x :=
  (hasProd_of_isLUB_of_one_le _ hf isLUB_iSup).tprod_eq

end Helpers

section Measurability

/-- A subset `E` of `Set.Ioi (0 : ℝ)` is `μ`-measurable (`IsMultMeasurable E`) if for every
`ε > 0` there exists an open set `G` containing `E` with
`multOuterMeasure (G \ E) < ENNReal.ofReal (1 + ε)`. -/
def IsMultMeasurable (E : Set (Set.Ioi (0 : ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : Set (Set.Ioi (0 : ℝ)),
    IsOpen G ∧ E ⊆ G ∧ multOuterMeasure (G \ E) < ENNReal.ofReal (1 + ε)

theorem isMultMeasurable_def (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔ ∀ ε : ℝ, 0 < ε → ∃ G : Set (Set.Ioi (0 : ℝ)),
      IsOpen G ∧ E ⊆ G ∧ multOuterMeasure (G \ E) < ENNReal.ofReal (1 + ε) :=
  Iff.rfl

theorem isMultMeasurable_iff (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔ ∀ ε : ℝ, 0 < ε → ∃ G : Set (Set.Ioi (0 : ℝ)),
      IsOpen G ∧ E ⊆ G ∧ multOuterMeasure (G \ E) < ENNReal.ofReal (1 + ε) :=
  Iff.rfl

private lemma isMultMeasurable_of_le {E : Set (Set.Ioi (0 : ℝ))}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : Set (Set.Ioi (0 : ℝ)),
      IsOpen G ∧ E ⊆ G ∧ multOuterMeasure (G \ E) ≤ ENNReal.ofReal (1 + ε)) :
    IsMultMeasurable E := by
  intro ε hε
  obtain ⟨G, hG_open, hEG, hle⟩ := h (ε / 2) (half_pos hε)
  refine ⟨G, hG_open, hEG, hle.trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- Every open subset of `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_of_isOpen {G : Set (Set.Ioi (0 : ℝ))} (hG : IsOpen G) :
    IsMultMeasurable G := by
  intro ε hε
  refine ⟨G, hG, Subset.rfl, ?_⟩
  rw [sdiff_self, multOuterMeasure_empty, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- The empty set is `μ`-measurable. -/
@[simp]
theorem isMultMeasurable_empty : IsMultMeasurable (∅ : Set (Set.Ioi (0 : ℝ))) :=
  isMultMeasurable_of_isOpen isOpen_empty

/-- The whole space `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
@[simp]
theorem isMultMeasurable_univ : IsMultMeasurable (Set.univ : Set (Set.Ioi (0 : ℝ))) :=
  isMultMeasurable_of_isOpen isOpen_univ

/-- The open interval `{x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}` corresponding to `(0, 1)` is
`μ`-measurable. -/
theorem isMultMeasurable_Ioo_zero_one :
    IsMultMeasurable {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} :=
  isMultMeasurable_of_isOpen (isOpen_lt continuous_subtype_val continuous_const)

/-- Every subset of `Set.Ioi (0 : ℝ)` with multiplicative exterior measure `1` is `μ`-measurable. -/
theorem isMultMeasurable_of_multOuterMeasure_eq_one {E : Set (Set.Ioi (0 : ℝ))}
    (hE : multOuterMeasure E = 1) : IsMultMeasurable E := by
  refine isMultMeasurable_of_le fun ε hε ↦ ?_
  obtain ⟨G, hG_open, hEG, hG_le⟩ := exists_isOpen_multOuterMeasure_le E hε
  refine ⟨G, hG_open, hEG, ?_⟩
  calc
    multOuterMeasure (G \ E) ≤ multOuterMeasure G := multOuterMeasure_mono sdiff_subset
    _ ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure E := hG_le
    _ = ENNReal.ofReal (1 + ε) := by rw [hE, mul_one]

/-- Every singleton `{a}` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
@[simp]
theorem isMultMeasurable_singleton (a : Set.Ioi (0 : ℝ)) :
    IsMultMeasurable ({a} : Set (Set.Ioi (0 : ℝ))) :=
  isMultMeasurable_of_multOuterMeasure_eq_one (multOuterMeasure_singleton a)

/-- Every countable subset of `Set.Ioi (0 : ℝ)` has multiplicative exterior measure `1`. -/
theorem multOuterMeasure_eq_one_of_countable {E : Set (Set.Ioi (0 : ℝ))} (hE : E.Countable) :
    multOuterMeasure E = 1 := by
  refine le_antisymm ?_ (one_le_multOuterMeasure E)
  let _ : Countable E := hE.to_subtype
  have hcov : E ⊆ ⋃ x : E, Set.Icc x.1 x.1 := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Set.left_mem_Icc.mpr le_rfl⟩
  have hle := multOuterMeasure_le_of_countable_cover (fun x : E ↦ le_rfl) hcov
  simpa [intervalLength_self] using hle

/-- Every countable subset of `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_of_countable {E : Set (Set.Ioi (0 : ℝ))} (hE : E.Countable) :
    IsMultMeasurable E :=
  isMultMeasurable_of_multOuterMeasure_eq_one (multOuterMeasure_eq_one_of_countable hE)

/-- A `ℕ`-indexed countable union of `μ`-measurable sets is `μ`-measurable. -/
theorem isMultMeasurable_iUnion {E : ℕ → Set (Set.Ioi (0 : ℝ))}
    (hE : ∀ j, IsMultMeasurable (E j)) : IsMultMeasurable (⋃ j, E j) := by
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let η : ℕ → ℝ := fun j ↦ (1 + δ ^ (j + 1)) / (1 + δ ^ (j + 2)) - 1
  have hη_pos : ∀ j, 0 < η j := fun j ↦ sub_pos.mpr (one_lt_one_add_pow_div hδ0 hδ1 j)
  have hex : ∀ j, ∃ G : Set (Set.Ioi (0 : ℝ)), IsOpen G ∧ E j ⊆ G ∧
      multOuterMeasure (G \ E j) < ENNReal.ofReal ((1 + δ ^ (j + 1)) / (1 + δ ^ (j + 2))) := by
    intro j
    obtain ⟨G, hG_open, hEG, hlt⟩ := hE j (η j) (hη_pos j)
    refine ⟨G, hG_open, hEG, ?_⟩
    simpa [η] using hlt
  choose G hG_open hEG hG_lt using hex
  refine ⟨⋃ j, G j, isOpen_iUnion hG_open, Set.iUnion_mono hEG, ?_⟩
  have hsdiff : (⋃ j, G j) \ (⋃ j, E j) ⊆ ⋃ j, (G j \ E j) := by
    intro x ⟨hxG, hxE⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxG
    exact Set.mem_iUnion.mpr ⟨j, hxj, fun h ↦ hxE (Set.mem_iUnion.mpr ⟨j, h⟩)⟩
  calc
    multOuterMeasure ((⋃ j, G j) \ (⋃ j, E j)) ≤ multOuterMeasure (⋃ j, (G j \ E j)) :=
      multOuterMeasure_mono hsdiff
    _ ≤ ennSeqProd (fun j ↦ multOuterMeasure (G j \ E j)) := multOuterMeasure_iUnion_le _
    _ ≤ ennSeqProd (fun j ↦ ENNReal.ofReal ((1 + δ ^ (j + 1)) / (1 + δ ^ (j + 2)))) :=
      ennSeqProd_le_ennSeqProd fun j ↦ (hG_lt j).le
    _ ≤ ENNReal.ofReal (1 + δ) := ennSeqProd_one_add_pow_div_le hδ0 hδ1
    _ < ENNReal.ofReal (1 + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- Any countable union of `μ`-measurable sets indexed by `[Countable ι]` is `μ`-measurable. -/
theorem isMultMeasurable_iUnion_countable {ι : Type*} [Countable ι]
    {E : ι → Set (Set.Ioi (0 : ℝ))} (hE : ∀ j, IsMultMeasurable (E j)) :
    IsMultMeasurable (⋃ j, E j) := by
  by_cases hι : IsEmpty ι
  · rw [Set.iUnion_of_empty]
    exact isMultMeasurable_empty
  · rw [not_isEmpty_iff] at hι
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have heq : (⋃ j : ι, E j) = ⋃ n : ℕ, E (f n) := by
      ext x
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨f n, hn⟩⟩
      obtain ⟨n, rfl⟩ := hf j
      exact ⟨n, hj⟩
    rw [heq]
    exact isMultMeasurable_iUnion fun n ↦ hE (f n)

/-- The binary union of two `μ`-measurable sets is `μ`-measurable. -/
theorem isMultMeasurable_union {E₁ E₂ : Set (Set.Ioi (0 : ℝ))}
    (h₁ : IsMultMeasurable E₁) (h₂ : IsMultMeasurable E₂) : IsMultMeasurable (E₁ ∪ E₂) := by
  have hunion : E₁ ∪ E₂ = ⋃ b : Bool, cond b E₁ E₂ := by
    ext x
    simp [Bool.exists_bool, or_comm]
  rw [hunion]
  exact isMultMeasurable_iUnion_countable fun b ↦ by cases b <;> assumption

end Measurability

section OrdConnectedIntervals

/-- Every order-connected subset (i.e., every interval) of `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_of_ordConnected {I : Set (Set.Ioi (0 : ℝ))} (hI : I.OrdConnected) :
    IsMultMeasurable I := by
  let u : Set (Set.Ioi (0 : ℝ)) := ⋃ x ∈ I, ⋃ y ∈ I, Set.Ioo x y
  have hu_open : IsOpen u := isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hu_sub : u ⊆ I :=
    Set.iUnion₂_subset fun x hx ↦ Set.iUnion₂_subset fun y hy ↦
      Set.Ioo_subset_Icc_self.trans (hI.out hx hy)
  have hfin : (I \ u).Finite := I.finite_sdiff_iUnion_Ioo
  rw [← Set.union_sdiff_cancel hu_sub]
  exact isMultMeasurable_union (isMultMeasurable_of_isOpen hu_open)
    (isMultMeasurable_of_countable hfin.countable)

private lemma bddBelow_coe_image (I : Set (Set.Ioi (0 : ℝ))) :
    BddBelow ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I) :=
  ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2.le⟩

private lemma Ioo_sInf_sSup_subset_of_ordConnected {I : Set (Set.Ioi (0 : ℝ))}
    (hI : I.OrdConnected) (hne : I.Nonempty)
    (hbdd : Bornology.IsBounded ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I))
    (ha_pos : 0 < sInf ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I)) :
    let S := (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I
    ∃ hle : sInf S ≤ sSup S,
      Set.Ioo ⟨sInf S, ha_pos⟩ ⟨sSup S, ha_pos.trans_le hle⟩ ⊆ I := by
  let S := (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I
  have hS_ne : S.Nonempty := hne.image _
  have hbdd_pair := isBounded_iff_bddBelow_bddAbove.mp hbdd
  have hle : sInf S ≤ sSup S := csInf_le_csSup hS_ne hbdd_pair.1 hbdd_pair.2
  refine ⟨hle, fun z hz ↦ ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := exists_lt_of_csInf_lt hS_ne hz.1
  obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := exists_lt_of_lt_csSup hS_ne hz.2
  exact hI.out hx hy ⟨hxz.le, hzy.le⟩

private lemma Ici_subset_of_ordConnected_not_bddAbove {I : Set (Set.Ioi (0 : ℝ))}
    (hI : I.OrdConnected) {x₀ : Set.Ioi (0 : ℝ)} (hx₀ : x₀ ∈ I)
    (hnbdd : ¬ BddAbove ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I)) :
    Set.Ici x₀ ⊆ I := by
  intro z hz
  obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := not_bddAbove_iff.mp hnbdd (z : ℝ)
  exact hI.out hx₀ hy ⟨hz, hzy.le⟩

private lemma Iic_subset_of_ordConnected_sInf_eq_zero {I : Set (Set.Ioi (0 : ℝ))}
    (hI : I.OrdConnected) {x₀ : Set.Ioi (0 : ℝ)} (hx₀ : x₀ ∈ I)
    (hinf : sInf ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I) = 0) :
    Set.Iic x₀ ⊆ I := by
  intro z hz
  have hS_ne : ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I).Nonempty := ⟨(x₀ : ℝ), x₀, hx₀, rfl⟩
  have hlt : sInf ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' I) < (z : ℝ) :=
    hinf.symm ▸ Set.mem_Ioi.mp z.2
  obtain ⟨_, ⟨y, hy, rfl⟩, hyz⟩ := exists_lt_of_csInf_lt hS_ne hlt
  exact hI.out hy hx₀ ⟨hyz.le, hz⟩

/-- Evaluation of `multOuterMeasure` on any nonempty order-connected subset (interval) of
`Set.Ioi (0 : ℝ)`: it equals
`ENNReal.ofReal (sSup (Subtype.val '' I) * (sInf (Subtype.val '' I))⁻¹)`
when bounded and bounded away from `0`, and `⊤` otherwise. -/
theorem multOuterMeasure_of_ordConnected {I : Set (Set.Ioi (0 : ℝ))}
    (hI : I.OrdConnected) (hne : I.Nonempty) :
    multOuterMeasure I =
      @ite ℝ≥0∞
        (Bornology.IsBounded (Subtype.val '' I) ∧ 0 < sInf (Subtype.val '' I))
        (Classical.propDecidable _)
        (ENNReal.ofReal (sSup (Subtype.val '' I) * (sInf (Subtype.val '' I))⁻¹)) ⊤ := by
  let S : Set ℝ := Subtype.val '' I
  have hS_bb : BddBelow S := bddBelow_coe_image I
  split_ifs with hcond
  · have hba : BddAbove S := (isBounded_iff_bddBelow_bddAbove.mp hcond.1).2
    obtain ⟨hle, hIoo⟩ := Ioo_sInf_sSup_subset_of_ordConnected hI hne hcond.1 hcond.2
    let a : Set.Ioi (0 : ℝ) := ⟨sInf S, hcond.2⟩
    let b : Set.Ioi (0 : ℝ) := ⟨sSup S, hcond.2.trans_le hle⟩
    have hab : a ≤ b := hle
    have hIcc : I ⊆ Set.Icc a b := fun x hx ↦
      ⟨csInf_le hS_bb ⟨x, hx, rfl⟩, le_csSup hba ⟨x, hx, rfl⟩⟩
    have hlen : intervalLength a b = sSup S * (sInf S)⁻¹ := by
      rw [intervalLength_def]
    refine le_antisymm ?_ ?_
    · exact (multOuterMeasure_mono hIcc).trans
        ((multOuterMeasure_Icc hab).le.trans_eq (by rw [hlen]))
    · exact ((multOuterMeasure_Ioo hab).trans (by rw [hlen])).symm.le.trans
        (multOuterMeasure_mono hIoo)
  · obtain ⟨x₀, hx₀⟩ := hne
    by_cases hbdd : Bornology.IsBounded S
    · have hinf_nonpos : ¬ 0 < sInf S := fun hpos ↦ hcond ⟨hbdd, hpos⟩
      have hinf_nonneg : 0 ≤ sInf S := Real.sInf_nonneg fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2.le
      have hinf_zero : sInf S = 0 := le_antisymm (not_lt.mp hinf_nonpos) hinf_nonneg
      exact eq_top_mono (multOuterMeasure_mono (Iic_subset_of_ordConnected_sInf_eq_zero hI hx₀
        hinf_zero)) (multOuterMeasure_Iic x₀)
    · have hnbdd : ¬ BddAbove S := fun hba ↦
        hbdd (isBounded_iff_bddBelow_bddAbove.mpr ⟨hS_bb, hba⟩)
      exact eq_top_mono (multOuterMeasure_mono (Ici_subset_of_ordConnected_not_bddAbove hI hx₀
        hnbdd)) (multOuterMeasure_Ici x₀)

/-- Every closed interval `Set.Icc a b` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Icc (a b : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Icc a b) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Icc

/-- Every open interval `Set.Ioo a b` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Ioo (a b : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Ioo a b) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Ioo

/-- Every half-open interval `Set.Ico a b` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Ico (a b : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Ico a b) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Ico

/-- Every half-open interval `Set.Ioc a b` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Ioc (a b : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Ioc a b) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Ioc

/-- Every open upward ray `Set.Ioi a` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Ioi (a : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Ioi a) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Ioi

/-- Every closed upward ray `Set.Ici a` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Ici (a : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Ici a) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Ici

/-- Every open downward ray `Set.Iio a` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Iio (a : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Iio a) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Iio

/-- Every closed downward ray `Set.Iic a` in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_Iic (a : Set.Ioi (0 : ℝ)) : IsMultMeasurable (Set.Iic a) :=
  isMultMeasurable_of_ordConnected Set.ordConnected_Iic

end OrdConnectedIntervals

section PositiveDistanceAndFiniteUnions

private lemma tprod_sigma_le_ennSeqProd {n : ℕ → ℕ} {f : (Σ j : ℕ, Fin (n j)) → ℝ≥0∞}
    (hf : ∀ p, 1 ≤ f p) :
    (∏' p : (Σ j : ℕ, Fin (n j)), f p) ≤ ennSeqProd (fun j ↦ ∏ i : Fin (n j), f ⟨j, i⟩) := by
  rw [tprod_eq_iSup_finset_of_one_le hf]
  refine iSup_le fun s ↦ ?_
  let N : ℕ := s.sup Sigma.fst + 1
  let B : Finset (Σ j : ℕ, Fin (n j)) := (Finset.range N).sigma fun _ ↦ Finset.univ
  have hsub : s ⊆ B := fun p hp ↦ Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp)), Finset.mem_univ _⟩
  calc
    ∏ p ∈ s, f p ≤ ∏ p ∈ B, f p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p _ _ ↦ hf p
    _ = ∏ j ∈ Finset.range N, ∏ i : Fin (n j), f ⟨j, i⟩ := Finset.prod_sigma _ _ _
    _ ≤ ennSeqProd (fun j ↦ ∏ i : Fin (n j), f ⟨j, i⟩) := prod_range_le_ennSeqProd _ N

/-- If `E₁` and `E₂` are separated by a strictly positive distance `δ > 0`, then `multOuterMeasure`
splits multiplicatively across `E₁ ∪ E₂`. -/
theorem multOuterMeasure_union_eq_of_pos_dist {E₁ E₂ : Set (Set.Ioi (0 : ℝ))}
    (hdist : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E₁, ∀ y ∈ E₂, δ ≤ |(x : ℝ) - (y : ℝ)|) :
    multOuterMeasure (E₁ ∪ E₂) = multOuterMeasure E₁ * multOuterMeasure E₂ := by
  classical
  refine le_antisymm (multOuterMeasure_union_le E₁ E₂) ?_
  obtain ⟨δ, hδ, hsep⟩ := hdist
  rw [multOuterMeasure_def]
  refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hab ↦ le_iInf fun hcov ↦ ?_
  have hsubdiv : ∀ j, ∃ (n : ℕ) (p : Fin (n + 1) → Set.Ioi (0 : ℝ)),
      Monotone p ∧
      (∀ i : Fin n, (p i.succ : ℝ) - (p i.castSucc : ℝ) < δ) ∧
      Set.Icc (a j) (b j) = (⋃ i : Fin n, Set.Icc (p i.castSucc) (p i.succ)) ∧
      ∏ i : Fin n, intervalLength (p i.castSucc) (p i.succ) = intervalLength (a j) (b j) := by
    intro j
    obtain ⟨n, p, hp, _, _, hmesh, hucov, hprod⟩ :=
      exists_subdivision_intervalLength_eq (hab j).le hδ
    exact ⟨n, p, hp, hmesh, hucov, hprod⟩
  choose n p hp_mono hmesh hucov hprod using hsubdiv
  let endpt : Set (Set.Ioi (0 : ℝ)) → ∀ j, Fin (n j) → Set.Ioi (0 : ℝ) := fun E j i ↦
    if (Set.Icc (p j i.castSucc) (p j i.succ) ∩ E).Nonempty then p j i.succ else p j i.castSucc
  have hle_p : ∀ j (i : Fin (n j)), p j i.castSucc ≤ p j i.succ :=
    fun j i ↦ hp_mono j (Nat.le_succ i.1)
  have hbound : ∀ E : Set (Set.Ioi (0 : ℝ)), E ⊆ E₁ ∪ E₂ → multOuterMeasure E ≤
      ennSeqProd (fun j ↦ ∏ i : Fin (n j),
        ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E j i))) := by
    intro E hE_sub
    have hle : ∀ k : Σ j : ℕ, Fin (n j), p k.1 k.2.castSucc ≤ endpt E k.1 k.2 := fun k ↦ by
      dsimp only [endpt]
      split_ifs <;> [exact hle_p k.1 k.2; exact le_rfl]
    have hcovE : E ⊆ ⋃ k : Σ j : ℕ, Fin (n j), Set.Icc (p k.1 k.2.castSucc) (endpt E k.1 k.2) := by
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcov (hE_sub hx))
      rw [hucov j] at hxj
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxj
      have hne : (Set.Icc (p j i.castSucc) (p j i.succ) ∩ E).Nonempty := ⟨x, hxi, hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨j, i⟩, by simpa [endpt, hne] using hxi⟩
    exact (multOuterMeasure_le_of_countable_cover hle hcovE).trans
      (tprod_sigma_le_ennSeqProd fun k ↦
        ENNReal.one_le_ofReal.mpr (one_le_intervalLength (hle k)))
  have hnot_both : ∀ j (i : Fin (n j)),
      ¬ ((Set.Icc (p j i.castSucc) (p j i.succ) ∩ E₁).Nonempty ∧
         (Set.Icc (p j i.castSucc) (p j i.succ) ∩ E₂).Nonempty) := by
    intro j i ⟨⟨x, hx_I, hx_E⟩, ⟨y, hy_I, hy_E⟩⟩
    have h1 : (p j i.castSucc : ℝ) ≤ (x : ℝ) := hx_I.1
    have h2 : (x : ℝ) ≤ (p j i.succ : ℝ) := hx_I.2
    have h3 : (p j i.castSucc : ℝ) ≤ (y : ℝ) := hy_I.1
    have h4 : (y : ℝ) ≤ (p j i.succ : ℝ) := hy_I.2
    have habs : |(x : ℝ) - (y : ℝ)| ≤ (p j i.succ : ℝ) - (p j i.castSucc : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [hsep x hx_E y hy_E, hmesh j i]
  have hmul_sub : ∀ j (i : Fin (n j)),
      ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₁ j i)) *
        ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₂ j i)) ≤
        ENNReal.ofReal (intervalLength (p j i.castSucc) (p j i.succ)) := by
    intro j i
    dsimp only [endpt]
    by_cases h1 : (Set.Icc (p j i.castSucc) (p j i.succ) ∩ E₁).Nonempty
    · have h2 : ¬ (Set.Icc (p j i.castSucc) (p j i.succ) ∩ E₂).Nonempty :=
        fun h2 ↦ hnot_both j i ⟨h1, h2⟩
      simp [h1, h2, intervalLength_self]
    · by_cases h2 : (Set.Icc (p j i.castSucc) (p j i.succ) ∩ E₂).Nonempty
      · simp [h1, h2, intervalLength_self]
      · simp only [h1, h2, ↓reduceIte, intervalLength_self, ENNReal.ofReal_one, mul_one]
        exact ENNReal.one_le_ofReal.mpr (one_le_intervalLength (hle_p j i))
  have hc : ∀ E j, 1 ≤ ∏ i : Fin (n j),
      ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E j i)) := by
    intro E j
    refine Finset.one_le_prod fun i _ ↦ ENNReal.one_le_ofReal.mpr (one_le_intervalLength ?_)
    dsimp only [endpt]
    split_ifs <;> [exact hle_p j i; exact le_rfl]
  calc
    multOuterMeasure E₁ * multOuterMeasure E₂ ≤
        ennSeqProd (fun j ↦ ∏ i : Fin (n j),
          ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₁ j i))) *
        ennSeqProd (fun j ↦ ∏ i : Fin (n j),
          ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₂ j i))) :=
      mul_le_mul' (hbound E₁ Set.subset_union_left) (hbound E₂ Set.subset_union_right)
    _ = ennSeqProd (fun j ↦
          (∏ i : Fin (n j), ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₁ j i))) *
          (∏ i : Fin (n j), ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₂ j i)))) :=
      (ennSeqProd_mul_distrib (hc E₁) (hc E₂)).symm
    _ ≤ ennSeqProd (fun j ↦ ENNReal.ofReal (intervalLength (a j) (b j))) := by
      refine ennSeqProd_le_ennSeqProd fun j ↦ ?_
      rw [← Finset.prod_mul_distrib]
      calc
        ∏ i : Fin (n j), (ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₁ j i)) *
            ENNReal.ofReal (intervalLength (p j i.castSucc) (endpt E₂ j i))) ≤
            ∏ i : Fin (n j), ENNReal.ofReal (intervalLength (p j i.castSucc) (p j i.succ)) :=
          Finset.prod_le_prod fun i _ ↦ hmul_sub j i
        _ = ENNReal.ofReal (∏ i : Fin (n j), intervalLength (p j i.castSucc) (p j i.succ)) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (intervalLength_pos _ _).le]
        _ = ENNReal.ofReal (intervalLength (a j) (b j)) := by rw [hprod j]
    _ = seqProd (fun j ↦ intervalLength (a j) (b j)) :=
      ennSeqProd_ofReal_eq_seqProd fun j ↦ (intervalLength_pos _ _).le

/-- If `E₁` and `E₂` are nonempty sets in `Set.Ioi (0 : ℝ)` with positive infimal distance, then
`multOuterMeasure (E₁ ∪ E₂) = multOuterMeasure E₁ * multOuterMeasure E₂`. -/
theorem multOuterMeasure_union_eq_of_sInf_dist_pos {E₁ E₂ : Set (Set.Ioi (0 : ℝ))}
    (h₁ : E₁.Nonempty) (h₂ : E₂.Nonempty)
    (hdist : 0 < sInf {r : ℝ | ∃ x ∈ E₁, ∃ y ∈ E₂, r = |(x : ℝ) - (y : ℝ)|}) :
    multOuterMeasure (E₁ ∪ E₂) = multOuterMeasure E₁ * multOuterMeasure E₂ := by
  let S : Set ℝ := {r : ℝ | ∃ x ∈ E₁, ∃ y ∈ E₂, r = |(x : ℝ) - (y : ℝ)|}
  obtain ⟨x₀, hx₀⟩ := h₁
  obtain ⟨y₀, hy₀⟩ := h₂
  have hS_ne : S.Nonempty := ⟨|(x₀ : ℝ) - (y₀ : ℝ)|, x₀, hx₀, y₀, hy₀, rfl⟩
  have hbb : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩
  have hglb : IsGLB S (sInf S) := isGLB_csInf hS_ne hbb
  exact multOuterMeasure_union_eq_of_pos_dist
    ⟨sInf S, hdist, fun x hx y hy ↦ hglb.1 ⟨x, hx, y, hy, rfl⟩⟩

private lemma multOuterMeasure_union_eq_of_disjoint_compact {K₁ K₂ : Set (Set.Ioi (0 : ℝ))}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hd : Disjoint K₁ K₂) :
    multOuterMeasure (K₁ ∪ K₂) = multOuterMeasure K₁ * multOuterMeasure K₂ := by
  have hC₁ : IsCompact ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' K₁) :=
    hK₁.image continuous_subtype_val
  have hC₂ : IsClosed ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' K₂) :=
    (hK₂.image continuous_subtype_val).isClosed
  have hd' : Disjoint ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' K₁)
      ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' K₂) :=
    hd.image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _)
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hC₁ hC₂ hd'
  refine multOuterMeasure_union_eq_of_pos_dist ⟨(r : ℝ), NNReal.coe_pos.mpr hr, fun x hx y hy ↦ ?_⟩
  have hed : (r : ℝ≥0∞) < edist (x : ℝ) (y : ℝ) :=
    hsep (x : ℝ) ⟨x, hx, rfl⟩ (y : ℝ) ⟨y, hy, rfl⟩
  rw [edist_dist, ENNReal.coe_lt_ofReal, Real.dist_eq] at hed
  exact hed.le

/-- Finite multiplicativity of `multOuterMeasure` over pairwise disjoint compact subsets of
`Set.Ioi (0 : ℝ)`. -/
theorem multOuterMeasure_biUnion_eq_prod_of_disjoint_compact
    {ι : Type*} (s : Finset ι) {K : ι → Set (Set.Ioi (0 : ℝ))}
    (hK : ∀ j ∈ s, IsCompact (K j)) (hd : (s : Set ι).Pairwise (Disjoint on K)) :
    multOuterMeasure (⋃ j ∈ s, K j) = ∏ j ∈ s, multOuterMeasure (K j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hd
    have ha_K : IsCompact (K a) := hK a (Finset.mem_insert_self a t)
    have ht_K : ∀ j ∈ t, IsCompact (K j) := fun j hj ↦ hK j (Finset.mem_insert_of_mem hj)
    have hU_K : IsCompact (⋃ j ∈ t, K j) := t.finite_toSet.isCompact_biUnion ht_K
    have hdisj : Disjoint (K a) (⋃ j ∈ t, K j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦ (hd.2 j hj (ne_of_mem_of_not_mem hj ha).symm).1
    rw [Finset.set_biUnion_insert, Finset.prod_insert ha,
      multOuterMeasure_union_eq_of_disjoint_compact ha_K hU_K hdisj, ih ht_K hd.1]

private lemma exists_compact_subset_Ioi_of_lt {x₀ : Set.Ioi (0 : ℝ)} {I : Set (Set.Ioi (0 : ℝ))}
    (hsub : Set.Ioi x₀ ⊆ interior I) {r : ℝ≥0∞} (hr : r < ⊤) :
    ∃ K : Set (Set.Ioi (0 : ℝ)), IsCompact K ∧ K ⊆ interior I ∧ r ≤ multOuterMeasure K := by
  have hx₀_pos : 0 < (x₀ : ℝ) := Set.mem_Ioi.mp x₀.2
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)) Filter.atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_nhds hr)).exists
  let c : Set.Ioi (0 : ℝ) := ⟨(x₀ : ℝ) * 2, Set.mem_Ioi.mpr (by positivity)⟩
  let d : Set.Ioi (0 : ℝ) := ⟨(x₀ : ℝ) * (2 * ((n : ℝ) + 1)), Set.mem_Ioi.mpr (by positivity)⟩
  have hcd : c ≤ d := by
    change (x₀ : ℝ) * 2 ≤ (x₀ : ℝ) * (2 * ((n : ℝ) + 1))
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hK_sub : Set.Icc c d ⊆ interior I := fun x hx ↦
    hsub (lt_of_lt_of_le (by change (x₀ : ℝ) < (x₀ : ℝ) * 2; linarith [hx₀_pos]) hx.1)
  have hlen : intervalLength c d = (n : ℝ) + 1 := by
    rw [intervalLength_def]; dsimp only [c, d]; field_simp [hx₀_pos.ne']
  refine ⟨Set.Icc c d, isCompact_Icc_Ioi c d, hK_sub, ?_⟩
  rw [multOuterMeasure_Icc hcd, hlen]
  exact hn.le

private lemma exists_compact_subset_Iio_of_lt {x₀ : Set.Ioi (0 : ℝ)} {I : Set (Set.Ioi (0 : ℝ))}
    (hsub : Set.Iio x₀ ⊆ interior I) {r : ℝ≥0∞} (hr : r < ⊤) :
    ∃ K : Set (Set.Ioi (0 : ℝ)), IsCompact K ∧ K ⊆ interior I ∧ r ≤ multOuterMeasure K := by
  have hx₀_pos : 0 < (x₀ : ℝ) := Set.mem_Ioi.mp x₀.2
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)) Filter.atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_nhds hr)).exists
  let c : Set.Ioi (0 : ℝ) := ⟨(x₀ : ℝ) / (2 * ((n : ℝ) + 1)), Set.mem_Ioi.mpr (by positivity)⟩
  let d : Set.Ioi (0 : ℝ) := ⟨(x₀ : ℝ) / 2, Set.mem_Ioi.mpr (by positivity)⟩
  have hcd : c ≤ d := by
    change (x₀ : ℝ) / (2 * ((n : ℝ) + 1)) ≤ (x₀ : ℝ) / 2
    exact div_le_div_of_nonneg_left hx₀_pos.le zero_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hK_sub : Set.Icc c d ⊆ interior I := fun x hx ↦
    hsub (lt_of_le_of_lt hx.2 (by change (x₀ : ℝ) / 2 < (x₀ : ℝ); linarith [hx₀_pos]))
  have hlen : intervalLength c d = (n : ℝ) + 1 := by
    rw [intervalLength_def]; dsimp only [c, d]; field_simp [hx₀_pos.ne']
  refine ⟨Set.Icc c d, isCompact_Icc_Ioi c d, hK_sub, ?_⟩
  rw [multOuterMeasure_Icc hcd, hlen]
  exact hn.le

private lemma exists_compact_subset_interior_lt {I : Set (Set.Ioi (0 : ℝ))}
    (hI : I.OrdConnected) {r : ℝ≥0∞} (hr : r < multOuterMeasure I) :
    ∃ K : Set (Set.Ioi (0 : ℝ)), IsCompact K ∧ K ⊆ interior I ∧ r ≤ multOuterMeasure K := by
  by_cases h1 : multOuterMeasure I = 1
  · rw [h1] at hr
    exact ⟨∅, isCompact_empty, Set.empty_subset _, (hr.trans_eq multOuterMeasure_empty.symm).le⟩
  have hne : I.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact h1 multOuterMeasure_empty
  let S : Set ℝ := Subtype.val '' I
  have hS_bb : BddBelow S := bddBelow_coe_image I
  by_cases hcond : Bornology.IsBounded S ∧ 0 < sInf S
  · obtain ⟨hle, hIoo⟩ := Ioo_sInf_sSup_subset_of_ordConnected hI hne hcond.1 hcond.2
    let a : Set.Ioi (0 : ℝ) := ⟨sInf S, hcond.2⟩
    let b : Set.Ioi (0 : ℝ) := ⟨sSup S, hcond.2.trans_le hle⟩
    have hlt : a < b := lt_of_le_of_ne hle fun heq ↦ h1 <| by
      rw [multOuterMeasure_of_ordConnected hI hne]
      split_ifs
      · have heq' : sInf S = sSup S := congrArg Subtype.val heq
        rw [heq', mul_inv_cancel₀ (hcond.2.trans_le hle).ne', ENNReal.ofReal_one]
      · exact absurd hcond ‹_›
    have hsub_int : Set.Ioo a b ⊆ interior I := interior_maximal hIoo isOpen_Ioo
    have hr_lt : r < ENNReal.ofReal (intervalLength a b) := by
      have hI_eq : multOuterMeasure I = ENNReal.ofReal (intervalLength a b) := by
        rw [multOuterMeasure_of_ordConnected hI hne, intervalLength_def]
        split_ifs
        · rfl
        · exact absurd hcond ‹_›
      exact hI_eq ▸ hr
    let d : ℕ → ℝ := fun n ↦ ((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 3)
    have hd_pos : ∀ n, 0 < d n := fun n ↦ div_pos (sub_pos.mpr hlt) (by positivity)
    have hd_small : ∀ n, 2 * d n < (b : ℝ) - (a : ℝ) := fun n ↦ by
      have hn : (2 : ℝ) / ((n : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc 2 * d n = ((b : ℝ) - (a : ℝ)) * (2 / ((n : ℝ) + 3)) := by dsimp only [d]; ring
        _ < ((b : ℝ) - (a : ℝ)) * 1 := mul_lt_mul_of_pos_left hn (sub_pos.mpr hlt)
        _ = (b : ℝ) - (a : ℝ) := mul_one _
    let c : ℕ → Set.Ioi (0 : ℝ) := fun n ↦ ⟨(a : ℝ) + d n, add_pos a.2 (hd_pos n)⟩
    let e : ℕ → Set.Ioi (0 : ℝ) := fun n ↦
      ⟨(b : ℝ) - d n, Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp a.2, hd_small n, hd_pos n])⟩
    have hd_lim : Filter.Tendsto d Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlen_lim : Filter.Tendsto (fun n ↦ ENNReal.ofReal (intervalLength (c n) (e n)))
        Filter.atTop (𝓝 (ENNReal.ofReal (intervalLength a b))) := by
      refine ENNReal.tendsto_ofReal ?_
      simp_rw [intervalLength_def]
      exact (by simpa using tendsto_const_nhds.sub hd_lim :
        Filter.Tendsto (fun n ↦ (e n : ℝ)) Filter.atTop (𝓝 (b : ℝ))).mul
        ((by simpa using tendsto_const_nhds.add hd_lim :
          Filter.Tendsto (fun n ↦ (c n : ℝ)) Filter.atTop (𝓝 (a : ℝ))).inv₀ a.2.ne')
    obtain ⟨N, hN⟩ := (hlen_lim.eventually (eventually_gt_nhds hr_lt)).exists
    have hce : c N ≤ e N := by change (a : ℝ) + d N ≤ (b : ℝ) - d N; linarith [hd_small N]
    have hsub : Set.Icc (c N) (e N) ⊆ interior I := fun x hx ↦ hsub_int
      ⟨lt_of_lt_of_le (by change (a : ℝ) < (a : ℝ) + d N; linarith [hd_pos N]) hx.1,
       lt_of_le_of_lt hx.2 (by change (b : ℝ) - d N < (b : ℝ); linarith [hd_pos N])⟩
    exact ⟨Set.Icc (c N) (e N), isCompact_Icc_Ioi _ _, hsub,
      by rw [multOuterMeasure_Icc hce]; exact hN.le⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    by_cases hbdd : Bornology.IsBounded S
    · have hinf_zero : sInf S = 0 := le_antisymm (not_lt.mp fun hp ↦ hcond ⟨hbdd, hp⟩)
        (Real.sInf_nonneg fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2.le)
      exact exists_compact_subset_Iio_of_lt (interior_maximal
        (Set.Iio_subset_Iic_self.trans (Iic_subset_of_ordConnected_sInf_eq_zero hI hx₀ hinf_zero))
        isOpen_Iio) (hr.trans_le le_top)
    · have hnbdd : ¬ BddAbove S := fun hba ↦
        hbdd (isBounded_iff_bddBelow_bddAbove.mpr ⟨hS_bb, hba⟩)
      exact exists_compact_subset_Ioi_of_lt (interior_maximal
        (Set.Ioi_subset_Ici_self.trans (Ici_subset_of_ordConnected_not_bddAbove hI hx₀ hnbdd))
        isOpen_Ioi) (hr.trans_le le_top)

private lemma multOuterMeasure_ordConnected_eq_iSup_compact_interior
    {I : Set (Set.Ioi (0 : ℝ))} (hI : I.OrdConnected) :
    multOuterMeasure I =
      ⨆ K : {K : Set (Set.Ioi (0 : ℝ)) // IsCompact K ∧ K ⊆ interior I},
        multOuterMeasure K.1 := by
  refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_)
    (iSup_le fun K ↦ multOuterMeasure_mono (K.2.2.trans interior_subset))
  obtain ⟨r', hr_lt, hr'_lt⟩ := exists_between hr
  obtain ⟨K, hKc, hKi, hrK⟩ := exists_compact_subset_interior_lt hI hr'_lt
  exact hr_lt.trans_le (hrK.trans (le_iSup
    (fun K' : {K : Set (Set.Ioi (0 : ℝ)) // IsCompact K ∧ K ⊆ interior I} ↦
      multOuterMeasure K'.1) ⟨K, hKc, hKi⟩))

/-- Every finite union of order-connected subsets (intervals) of `Set.Ioi (0 : ℝ)` is
`μ`-measurable. -/
theorem isMultMeasurable_biUnion_ordConnected {ι : Type*} (s : Finset ι)
    {I : ι → Set (Set.Ioi (0 : ℝ))} (hI : ∀ j ∈ s, (I j).OrdConnected) :
    IsMultMeasurable (⋃ j ∈ s, I j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isMultMeasurable_union
      (isMultMeasurable_of_ordConnected (hI a (Finset.mem_insert_self a t)))
      (ih fun j hj ↦ hI j (Finset.mem_insert_of_mem hj))

private lemma prod_ordConnected_le_biUnion_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {I : ι → Set (Set.Ioi (0 : ℝ))} (hI : ∀ j ∈ s, (I j).OrdConnected)
    (hd : (s : Set ι).Pairwise (Disjoint on fun j ↦ interior (I j))) :
    ∀ t : Finset ι, t ⊆ s →
      ∀ K : ι → Set (Set.Ioi (0 : ℝ)),
        (∀ j ∈ s \ t, IsCompact (K j) ∧ K j ⊆ interior (I j)) →
        (∏ j ∈ t, multOuterMeasure (I j)) * (∏ j ∈ s \ t, multOuterMeasure (K j)) ≤
          multOuterMeasure (⋃ j ∈ s, I j) := by
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ K hK
    rw [Finset.sdiff_empty] at hK
    rw [Finset.prod_empty, one_mul, Finset.sdiff_empty]
    have hdisj : (s : Set ι).Pairwise (Disjoint on K) :=
      fun i hi j hj hij ↦ (hd hi hj hij).mono (hK i hi).2 (hK j hj).2
    calc
      ∏ j ∈ s, multOuterMeasure (K j) = multOuterMeasure (⋃ j ∈ s, K j) :=
        (multOuterMeasure_biUnion_eq_prod_of_disjoint_compact s (fun j hj ↦ (hK j hj).1) hdisj).symm
      _ ≤ multOuterMeasure (⋃ j ∈ s, I j) :=
        multOuterMeasure_mono (Set.iUnion₂_mono fun j hj ↦ (hK j hj).2.trans interior_subset)
  | @insert a t ha ih =>
    intro hats K hK
    have has : a ∈ s := hats (Finset.mem_insert_self a t)
    have ht_sub : t ⊆ s := Finset.Subset.trans (Finset.subset_insert a t) hats
    have ha_sdiff : a ∈ s \ t := Finset.mem_sdiff.mpr ⟨has, ha⟩
    have herase : (s \ t).erase a = s \ insert a t := by
      ext j; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    rw [Finset.prod_insert ha,
      multOuterMeasure_ordConnected_eq_iSup_compact_interior (hI a has),
      ENNReal.iSup_mul, ENNReal.iSup_mul]
    refine iSup_le fun K₀ ↦ ?_
    let K' : ι → Set (Set.Ioi (0 : ℝ)) := Function.update K a K₀.1
    have hK' : ∀ j ∈ s \ t, IsCompact (K' j) ∧ K' j ⊆ interior (I j) := by
      intro j hj
      by_cases hja : j = a
      · subst hja; simpa [K'] using K₀.2
      · have hj' : j ∈ s \ insert a t := by rw [← herase]; exact Finset.mem_erase.mpr ⟨hja, hj⟩
        simpa [K', hja] using hK j hj'
    have hprod_K' : multOuterMeasure K₀.1 * (∏ j ∈ s \ insert a t, multOuterMeasure (K j)) =
        ∏ j ∈ s \ t, multOuterMeasure (K' j) := by
      rw [← herase, ← Finset.mul_prod_erase (s \ t) (fun j ↦ multOuterMeasure (K' j)) ha_sdiff]
      congr 1
      · simp [K']
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [K', (Finset.mem_erase.mp hj).1]
    calc
      (multOuterMeasure K₀.1 * ∏ j ∈ t, multOuterMeasure (I j)) *
          ∏ j ∈ s \ insert a t, multOuterMeasure (K j) =
          (∏ j ∈ t, multOuterMeasure (I j)) *
            (multOuterMeasure K₀.1 * ∏ j ∈ s \ insert a t, multOuterMeasure (K j)) := by ring
      _ = (∏ j ∈ t, multOuterMeasure (I j)) * ∏ j ∈ s \ t, multOuterMeasure (K' j) := by
          rw [hprod_K']
      _ ≤ multOuterMeasure (⋃ j ∈ s, I j) := ih ht_sub K' hK'

/-- Multiplicativity of `multOuterMeasure` over finite collections of order-connected sets
(intervals) with pairwise disjoint interiors. -/
theorem multOuterMeasure_biUnion_of_pairwise_disjoint_interior {ι : Type*} (s : Finset ι)
    {I : ι → Set (Set.Ioi (0 : ℝ))} (hI : ∀ j ∈ s, (I j).OrdConnected)
    (hd : (s : Set ι).Pairwise (Disjoint on fun j ↦ interior (I j))) :
    multOuterMeasure (⋃ j ∈ s, I j) = ∏ j ∈ s, multOuterMeasure (I j) := by
  classical
  refine le_antisymm ?_ ?_
  · clear hI hd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.prod_insert ha]
      exact (multOuterMeasure_union_le _ _).trans (mul_le_mul' le_rfl ih)
  · have h := prod_ordConnected_le_biUnion_aux s hI hd s Subset.rfl (fun _ ↦ ∅) (fun _ hj ↦ by
      simp at hj)
    simpa using h

end PositiveDistanceAndFiniteUnions

section ClosedComplementAndApproximation

/-- Every compact subset of `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_of_isCompact {F : Set (Set.Ioi (0 : ℝ))} (hF : IsCompact F) :
    IsMultMeasurable F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact isMultMeasurable_empty
  obtain ⟨a, haF, ha_min⟩ := hF.exists_isMinOn hne continuous_subtype_val.continuousOn
  obtain ⟨b, hbF, hb_max⟩ := hF.exists_isMaxOn hne continuous_subtype_val.continuousOn
  have hab : a ≤ b := ha_min hbF
  have hF_sub : F ⊆ Set.Icc a b := fun x hx ↦ ⟨ha_min hx, hb_max hx⟩
  have hF_ne_top : multOuterMeasure F ≠ ⊤ :=
    ((multOuterMeasure_mono hF_sub).trans (multOuterMeasure_Icc hab).le).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have hF_pos : multOuterMeasure F ≠ 0 :=
    (zero_lt_one.trans_le (one_le_multOuterMeasure F)).ne'
  refine isMultMeasurable_of_le fun ε hε ↦ ?_
  obtain ⟨G, hG_open, hFG, hG_le⟩ := exists_isOpen_multOuterMeasure_le F hε
  refine ⟨G, hG_open, hFG, ?_⟩
  have hGF_open : IsOpen (G \ F) := hG_open.sdiff hF.isClosed
  obtain ⟨ι, hι, c, d, hcd, hGF_eq, hdisj⟩ := exists_countable_Icc_eq_of_isOpen hGF_open
  have hcov : G \ F ⊆ ⋃ j : ι, Set.Icc (c j) (d j) := hGF_eq.subset
  have hle_tprod : multOuterMeasure (G \ F) ≤
      ∏' j : ι, multOuterMeasure (Set.Icc (c j) (d j)) := by
    refine (multOuterMeasure_le_of_countable_cover (fun j ↦ (hcd j).le) hcov).trans_eq ?_
    congr 1
    ext j
    exact (multOuterMeasure_Icc (hcd j).le).symm
  rw [tprod_eq_iSup_finset_of_one_le fun j ↦ one_le_multOuterMeasure _] at hle_tprod
  refine hle_tprod.trans (iSup_le fun s ↦ ?_)
  let K : Set (Set.Ioi (0 : ℝ)) := ⋃ j ∈ s, Set.Icc (c j) (d j)
  have hK_comp : IsCompact K :=
    s.finite_toSet.isCompact_biUnion fun j _ ↦ isCompact_Icc_Ioi (c j) (d j)
  have hK_sub : K ⊆ G \ F :=
    Set.iUnion₂_subset fun j _ ↦ hGF_eq ▸ Set.subset_iUnion (fun i ↦ Set.Icc (c i) (d i)) j
  have hFK_disj : Disjoint F K := disjoint_sdiff_self_right.mono_right hK_sub
  have hFK_sub : F ∪ K ⊆ G := Set.union_subset hFG (hK_sub.trans Set.sdiff_subset)
  have hdisj_int : (s : Set ι).Pairwise (Disjoint on fun j ↦ interior (Set.Icc (c j) (d j))) := by
    intro i _ j _ hij
    simpa only [onFun, interior_Icc] using hdisj hij
  have hK_eq : multOuterMeasure K = ∏ j ∈ s, multOuterMeasure (Set.Icc (c j) (d j)) :=
    multOuterMeasure_biUnion_of_pairwise_disjoint_interior s
      (fun _ _ ↦ Set.ordConnected_Icc) hdisj_int
  have hmul : multOuterMeasure F * ∏ j ∈ s, multOuterMeasure (Set.Icc (c j) (d j)) ≤
      multOuterMeasure F * ENNReal.ofReal (1 + ε) := by
    calc
      multOuterMeasure F * ∏ j ∈ s, multOuterMeasure (Set.Icc (c j) (d j)) =
          multOuterMeasure F * multOuterMeasure K := by rw [hK_eq]
      _ = multOuterMeasure (F ∪ K) :=
          (multOuterMeasure_union_eq_of_disjoint_compact hF hK_comp hFK_disj).symm
      _ ≤ multOuterMeasure G := multOuterMeasure_mono hFK_sub
      _ ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure F := hG_le
      _ = multOuterMeasure F * ENNReal.ofReal (1 + ε) := mul_comm _ _
  exact (ENNReal.mul_le_mul_iff_right hF_pos hF_ne_top).mp hmul

/-- Every closed subset of `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_of_isClosed {F : Set (Set.Ioi (0 : ℝ))} (hF : IsClosed F) :
    IsMultMeasurable F := by
  have heq : F = ⋃ k : ℕ, (F ∩ shellIcc k) := by
    rw [← Set.inter_iUnion, iUnion_shellIcc, Set.inter_univ]
  rw [heq]
  exact isMultMeasurable_iUnion fun k ↦
    isMultMeasurable_of_isCompact ((isCompact_shellIcc k).inter_left hF)

private lemma isMultMeasurable_of_forall_isClosed {E : Set (Set.Ioi (0 : ℝ))}
    (h : ∀ ε : ℝ, 0 < ε → ∃ F : Set (Set.Ioi (0 : ℝ)),
      IsClosed F ∧ F ⊆ E ∧ multOuterMeasure (E \ F) < ENNReal.ofReal (1 + ε)) :
    IsMultMeasurable E := by
  have hex : ∀ n : ℕ, ∃ F : Set (Set.Ioi (0 : ℝ)), IsClosed F ∧ F ⊆ E ∧
      multOuterMeasure (E \ F) < ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) :=
    fun n ↦ h _ (by positivity)
  choose F hF_closed hFE hF_lt using hex
  let U : Set (Set.Ioi (0 : ℝ)) := ⋃ n : ℕ, F n
  have hU_meas : IsMultMeasurable U :=
    isMultMeasurable_iUnion fun n ↦ isMultMeasurable_of_isClosed (hF_closed n)
  have hUE : U ⊆ E := Set.iUnion_subset hFE
  have h_le : multOuterMeasure (E \ U) ≤ 1 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))
        Filter.atTop (𝓝 (ENNReal.ofReal (1 + 0))) := by
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_))
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    rw [add_zero, ENNReal.ofReal_one] at htend
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hsub : E \ U ⊆ E \ F n := Set.sdiff_subset_sdiff_right (Set.subset_iUnion F n)
    exact (multOuterMeasure_mono hsub).trans (hF_lt n).le
  have h_eq_one : multOuterMeasure (E \ U) = 1 :=
    le_antisymm h_le (one_le_multOuterMeasure _)
  rw [← Set.union_sdiff_cancel hUE]
  exact isMultMeasurable_union hU_meas (isMultMeasurable_of_multOuterMeasure_eq_one h_eq_one)

/-- The complement of a `μ`-measurable set is `μ`-measurable. -/
theorem IsMultMeasurable.compl {E : Set (Set.Ioi (0 : ℝ))} (hE : IsMultMeasurable E) :
    IsMultMeasurable Eᶜ := by
  refine isMultMeasurable_of_forall_isClosed fun ε hε ↦ ?_
  obtain ⟨G, hG_open, hEG, hlt⟩ := hE ε hε
  refine ⟨Gᶜ, hG_open.isClosed_compl, Set.compl_subset_compl.mpr hEG, ?_⟩
  have hsdiff : Eᶜ \ Gᶜ = G \ E := by
    ext x
    simp [and_comm]
  rwa [hsdiff]

/-- Complement preserves and reflects `μ`-measurability. -/
@[simp]
theorem isMultMeasurable_compl_iff (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable Eᶜ ↔ IsMultMeasurable E :=
  ⟨fun h ↦ by simpa using h.compl, IsMultMeasurable.compl⟩

/-- A `ℕ`-indexed countable intersection of `μ`-measurable sets is `μ`-measurable. -/
theorem isMultMeasurable_iInter {E : ℕ → Set (Set.Ioi (0 : ℝ))}
    (hE : ∀ j, IsMultMeasurable (E j)) : IsMultMeasurable (⋂ j, E j) := by
  rw [← isMultMeasurable_compl_iff, Set.compl_iInter]
  exact isMultMeasurable_iUnion fun j ↦ (hE j).compl

/-- Any countable intersection of `μ`-measurable sets indexed by `[Countable ι]` is
`μ`-measurable. -/
theorem isMultMeasurable_iInter_countable {ι : Type*} [Countable ι]
    {E : ι → Set (Set.Ioi (0 : ℝ))} (hE : ∀ j, IsMultMeasurable (E j)) :
    IsMultMeasurable (⋂ j, E j) := by
  rw [← isMultMeasurable_compl_iff, Set.compl_iInter]
  exact isMultMeasurable_iUnion_countable fun j ↦ (hE j).compl

/-- The binary intersection of two `μ`-measurable sets is `μ`-measurable. -/
theorem isMultMeasurable_inter {E₁ E₂ : Set (Set.Ioi (0 : ℝ))}
    (h₁ : IsMultMeasurable E₁) (h₂ : IsMultMeasurable E₂) : IsMultMeasurable (E₁ ∩ E₂) := by
  rw [← isMultMeasurable_compl_iff, Set.compl_inter]
  exact isMultMeasurable_union h₁.compl h₂.compl

/-- The set difference of two `μ`-measurable sets is `μ`-measurable. -/
theorem isMultMeasurable_sdiff {E₁ E₂ : Set (Set.Ioi (0 : ℝ))}
    (h₁ : IsMultMeasurable E₁) (h₂ : IsMultMeasurable E₂) : IsMultMeasurable (E₁ \ E₂) :=
  isMultMeasurable_inter h₁ h₂.compl

/-- Inner closed approximation characterization of `μ`-measurability: `E` is `μ`-measurable if
and only if for every `ε > 0` there is a closed set `F ⊆ E` with
`multOuterMeasure (E \ F) < ENNReal.ofReal (1 + ε)`. -/
theorem isMultMeasurable_iff_forall_isClosed (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔ ∀ ε : ℝ, 0 < ε → ∃ F : Set (Set.Ioi (0 : ℝ)),
      IsClosed F ∧ F ⊆ E ∧ multOuterMeasure (E \ F) < ENNReal.ofReal (1 + ε) := by
  refine ⟨fun hE ε hε ↦ ?_, isMultMeasurable_of_forall_isClosed⟩
  obtain ⟨G, hG_open, hEG, hlt⟩ := hE.compl ε hε
  refine ⟨Gᶜ, hG_open.isClosed_compl, Set.compl_subset_compl.mp (by simpa using hEG), ?_⟩
  have hsdiff : E \ Gᶜ = G \ Eᶜ := by
    ext x
    simp [and_comm]
  rwa [hsdiff]

end ClosedComplementAndApproximation

section SigmaAlgebraAndMeasure

/-- The `σ`-algebra of `μ`-measurable subsets of `Set.Ioi (0 : ℝ)`. -/
@[instance_reducible]
def multMeasurableSpace : MeasurableSpace (Set.Ioi (0 : ℝ)) where
  MeasurableSet' := IsMultMeasurable
  measurableSet_empty := isMultMeasurable_empty
  measurableSet_compl _ h := h.compl
  measurableSet_iUnion _ h := isMultMeasurable_iUnion h

/-- A set is measurable in `multMeasurableSpace` if and only if it satisfies `IsMultMeasurable`. -/
@[simp, grind =]
theorem measurableSet_multMeasurableSpace_iff (E : Set (Set.Ioi (0 : ℝ))) :
    MeasurableSet[multMeasurableSpace] E ↔ IsMultMeasurable E :=
  Iff.rfl

/-- Every Borel set of `Set.Ioi (0 : ℝ)` belongs to `multMeasurableSpace`. -/
theorem borel_le_multMeasurableSpace : borel (Set.Ioi (0 : ℝ)) ≤ multMeasurableSpace :=
  MeasurableSpace.generateFrom_le fun _ hG ↦ isMultMeasurable_of_isOpen hG

/-- Every Borel-measurable set in `Set.Ioi (0 : ℝ)` is `μ`-measurable. -/
theorem isMultMeasurable_of_measurableSet {E : Set (Set.Ioi (0 : ℝ))} (hE : MeasurableSet E) :
    IsMultMeasurable E := by
  rw [BorelSpace.measurable_eq (α := Set.Ioi (0 : ℝ))] at hE
  exact borel_le_multMeasurableSpace E hE

private lemma multOuterMeasure_iUnion_of_pairwise_disjoint_bounded
    {E : ℕ → Set (Set.Ioi (0 : ℝ))} (hE : ∀ j, IsMultMeasurable (E j))
    (hd : Pairwise (Disjoint on E)) (hbdd : ∀ j, ∃ a b : Set.Ioi (0 : ℝ), E j ⊆ Set.Icc a b) :
    multOuterMeasure (⋃ j, E j) = ennSeqProd (fun j ↦ multOuterMeasure (E j)) := by
  refine le_antisymm (multOuterMeasure_iUnion_le E) ?_
  by_cases htop : multOuterMeasure (⋃ j, E j) = ⊤
  · rw [htop]
    exact le_top
  refine le_of_forall_one_add_mul_le htop fun ε hε0 hε1 ↦ ?_
  let η : ℕ → ℝ := fun j ↦ (1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2)) - 1
  have hη_pos : ∀ j, 0 < η j := fun j ↦ sub_pos.mpr (one_lt_one_add_pow_div hε0 hε1 j)
  have hex : ∀ j, ∃ F : Set (Set.Ioi (0 : ℝ)), IsClosed F ∧ F ⊆ E j ∧
      multOuterMeasure (E j \ F) < ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) := by
    intro j
    obtain ⟨F, hF_closed, hFE, hlt⟩ := (isMultMeasurable_iff_forall_isClosed (E j)).1 (hE j)
      (η j) (hη_pos j)
    refine ⟨F, hF_closed, hFE, ?_⟩
    simpa [η] using hlt
  choose F hF_closed hFE hF_lt using hex
  have hF_comp : ∀ j, IsCompact (F j) := fun j ↦ by
    obtain ⟨a, b, hab⟩ := hbdd j
    exact (isCompact_Icc_Ioi a b).of_isClosed_subset (hF_closed j) ((hFE j).trans hab)
  have hF_disj : Pairwise (Disjoint on F) :=
    fun i j hij ↦ (hd hij).mono (hFE i) (hFE j)
  have hEj_le : ∀ j, multOuterMeasure (E j) ≤
      ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) * multOuterMeasure (F j) := by
    intro j
    calc
      multOuterMeasure (E j) = multOuterMeasure (F j ∪ (E j \ F j)) := by
        rw [Set.union_sdiff_cancel (hFE j)]
      _ ≤ multOuterMeasure (F j) * multOuterMeasure (E j \ F j) := multOuterMeasure_union_le _ _
      _ ≤ multOuterMeasure (F j) * ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) :=
        mul_le_mul' le_rfl (hF_lt j).le
      _ = ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) * multOuterMeasure (F j) :=
        mul_comm _ _
  rw [ennSeqProd_def]
  refine iSup_le fun N ↦ ?_
  have hr_prod : ∏ j ∈ Finset.range N, ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) ≤
      ENNReal.ofReal (1 + ε) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      (zero_lt_one.trans (one_lt_one_add_pow_div hε0 hε1 j)).le,
      prod_range_one_add_pow_div_of_pos hε0 N]
    exact ENNReal.ofReal_le_ofReal (div_le_self (by positivity)
      (by linarith [pow_nonneg hε0.le (N + 1)]))
  calc
    ∏ j ∈ Finset.range N, multOuterMeasure (E j) ≤
        ∏ j ∈ Finset.range N,
          (ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2))) * multOuterMeasure (F j)) :=
      Finset.prod_le_prod fun j _ ↦ hEj_le j
    _ = (∏ j ∈ Finset.range N, ENNReal.ofReal ((1 + ε ^ (j + 1)) / (1 + ε ^ (j + 2)))) *
          ∏ j ∈ Finset.range N, multOuterMeasure (F j) := Finset.prod_mul_distrib
    _ ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure (⋃ j ∈ Finset.range N, F j) := by
      refine mul_le_mul' hr_prod ?_
      exact (multOuterMeasure_biUnion_eq_prod_of_disjoint_compact (Finset.range N)
        (fun j _ ↦ hF_comp j) (hF_disj.set_pairwise _)).symm.le
    _ ≤ ENNReal.ofReal (1 + ε) * multOuterMeasure (⋃ j, E j) := by
      refine mul_le_mul' le_rfl (multOuterMeasure_mono ?_)
      exact Set.iUnion₂_subset fun j _ ↦ (hFE j).trans (Set.subset_iUnion E j)

private noncomputable def shellDiff : ℕ → Set (Set.Ioi (0 : ℝ))
  | 0 => shellIcc 0
  | k + 1 => shellIcc (k + 1) \ shellIcc k

private lemma shellDiff_subset_shellIcc (k : ℕ) : shellDiff k ⊆ shellIcc k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k => exact Set.sdiff_subset

private lemma isMultMeasurable_shellDiff (k : ℕ) : IsMultMeasurable (shellDiff k) := by
  cases k with
  | zero => exact isMultMeasurable_of_isCompact (isCompact_shellIcc 0)
  | succ k =>
    exact isMultMeasurable_sdiff (isMultMeasurable_of_isCompact (isCompact_shellIcc (k + 1)))
      (isMultMeasurable_of_isCompact (isCompact_shellIcc k))

private lemma pairwise_disjoint_shellDiff : Pairwise (Disjoint on shellDiff) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => exact absurd hlt (Nat.not_lt_zero i)
  | succ m =>
    have him : i ≤ m := Nat.lt_succ_iff.mp hlt
    have hsub : shellDiff i ⊆ shellIcc m := (shellDiff_subset_shellIcc i).trans (shellIcc_mono him)
    exact disjoint_sdiff_self_right.mono_left hsub

private lemma iUnion_shellDiff : (⋃ k : ℕ, shellDiff k) = Set.univ := by
  classical
  ext x
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  have hex : ∃ k : ℕ, x ∈ shellIcc k := by
    have hmem : x ∈ ⋃ k : ℕ, shellIcc k := iUnion_shellIcc ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp hmem
  have hk_spec : x ∈ shellIcc (Nat.find hex) := Nat.find_spec hex
  rcases hk_eq : Nat.find hex with _ | m
  · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simpa [shellDiff] using hk_eq ▸ hk_spec
  · have hk_mem : x ∈ shellIcc (m + 1) := hk_eq ▸ hk_spec
    have hlt : m < Nat.find hex := hk_eq.symm ▸ Nat.lt_succ_self m
    have hnot : x ∉ shellIcc m := Nat.find_min hex hlt
    exact Set.mem_iUnion.mpr ⟨m + 1, hk_mem, hnot⟩

private lemma ennSeqProd_ofReal_double {A : ℕ → ℕ → Set (Set.Ioi (0 : ℝ))}
    (hA_ne : ∀ j k, multOuterMeasure (A j k) ≠ ⊤) :
    ennSeqProd (fun n ↦ multOuterMeasure (A (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2)) =
      ennSeqProd (fun j ↦ ennSeqProd (fun k ↦ multOuterMeasure (A j k))) := by
  let c : ℕ → ℕ → ℝ := fun j k ↦ (multOuterMeasure (A j k)).toReal
  have hc1 : ∀ j k, 1 ≤ c j k := fun j k ↦ by
    simpa [c] using ENNReal.toReal_mono (hA_ne j k) (one_le_multOuterMeasure (A j k))
  have hc_ofReal : ∀ j k, ENNReal.ofReal (c j k) = multOuterMeasure (A j k) :=
    fun j k ↦ ENNReal.ofReal_toReal (hA_ne j k)
  have h1 : ennSeqProd (fun n ↦ multOuterMeasure (A (Nat.pairEquiv.symm n).1
      (Nat.pairEquiv.symm n).2)) = seqProd (fun n ↦ c (Nat.pairEquiv.symm n).1
      (Nat.pairEquiv.symm n).2) := by
    rw [← ennSeqProd_ofReal_eq_seqProd fun n ↦ zero_le_one.trans (hc1 _ _)]
    exact congrArg ennSeqProd (funext fun n ↦ (hc_ofReal _ _).symm)
  have h2 : ennSeqProd (fun j ↦ ennSeqProd (fun k ↦ multOuterMeasure (A j k))) =
      ennSeqProd (fun j ↦ seqProd (fun k ↦ c j k)) := by
    refine congrArg ennSeqProd (funext fun j ↦ ?_)
    rw [← ennSeqProd_ofReal_eq_seqProd fun k ↦ zero_le_one.trans (hc1 j k)]
    exact congrArg ennSeqProd (funext fun k ↦ (hc_ofReal j k).symm)
  rw [h1, h2, seqProd_comp_bijective_prod hc1 Nat.pairEquiv.symm.bijective,
    unorderedDoubleProd_eq_iter_fst hc1]

/-- Countable multiplicativity of `multOuterMeasure` on `ℕ`-indexed pairwise disjoint
`μ`-measurable sets. -/
theorem multOuterMeasure_iUnion_of_pairwise_disjoint {E : ℕ → Set (Set.Ioi (0 : ℝ))}
    (hE : ∀ j, IsMultMeasurable (E j)) (hd : Pairwise (Disjoint on E)) :
    multOuterMeasure (⋃ j, E j) = ennSeqProd (fun j ↦ multOuterMeasure (E j)) := by
  let A : ℕ → ℕ → Set (Set.Ioi (0 : ℝ)) := fun j k ↦ E j ∩ shellDiff k
  have hA_meas : ∀ j k, IsMultMeasurable (A j k) :=
    fun j k ↦ isMultMeasurable_inter (hE j) (isMultMeasurable_shellDiff k)
  have hA_bdd : ∀ j k, ∃ a b : Set.Ioi (0 : ℝ), A j k ⊆ Set.Icc a b := fun j k ↦
    ⟨shellLeft k, shellRight k, Set.inter_subset_right.trans (shellDiff_subset_shellIcc k)⟩
  have hA_ne_top : ∀ j k, multOuterMeasure (A j k) ≠ ⊤ := fun j k ↦
    ((multOuterMeasure_mono (Set.inter_subset_right.trans (shellDiff_subset_shellIcc k))).trans
      (multOuterMeasure_Icc (shellLeft_le_shellRight k)).le).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  have hA_disj_row : ∀ j, Pairwise (Disjoint on fun k ↦ A j k) := fun j k₁ k₂ hk ↦
    (pairwise_disjoint_shellDiff hk).mono Set.inter_subset_right Set.inter_subset_right
  have hA_eq_row : ∀ j, (⋃ k, A j k) = E j := fun j ↦ by
    rw [← Set.inter_iUnion, iUnion_shellDiff, Set.inter_univ]
  have hrow : ∀ j, multOuterMeasure (E j) = ennSeqProd (fun k ↦ multOuterMeasure (A j k)) :=
    fun j ↦ by
      rw [← hA_eq_row j]
      exact multOuterMeasure_iUnion_of_pairwise_disjoint_bounded (hA_meas j) (hA_disj_row j)
        (hA_bdd j)
  let σ : ℕ → ℕ × ℕ := Nat.pairEquiv.symm
  have hA_disj_all : Pairwise (Disjoint on fun n ↦ A (σ n).1 (σ n).2) := by
    intro m n hmn
    have hne : σ m ≠ σ n := fun h ↦ hmn (Nat.pairEquiv.symm.injective h)
    by_cases h1 : (σ m).1 = (σ n).1
    · have h2 : (σ m).2 ≠ (σ n).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (pairwise_disjoint_shellDiff h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hd h1).mono Set.inter_subset_left Set.inter_subset_left
  have hunion_all : (⋃ j, E j) = ⋃ n, A (σ n).1 (σ n).2 := by
    ext x
    simp only [Set.mem_iUnion, A]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨(σ n).1, hn.1⟩⟩
    have hx_u : x ∈ ⋃ k, shellDiff k := iUnion_shellDiff ▸ Set.mem_univ x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx_u
    exact ⟨Nat.pairEquiv (j, k), by simpa [σ] using And.intro hj hk⟩
  have hsingle : multOuterMeasure (⋃ n, A (σ n).1 (σ n).2) =
      ennSeqProd (fun n ↦ multOuterMeasure (A (σ n).1 (σ n).2)) :=
    multOuterMeasure_iUnion_of_pairwise_disjoint_bounded
      (fun n ↦ hA_meas (σ n).1 (σ n).2) hA_disj_all (fun n ↦ hA_bdd (σ n).1 (σ n).2)
  rw [hunion_all, hsingle, ennSeqProd_ofReal_double hA_ne_top]
  exact congrArg ennSeqProd (funext fun j ↦ (hrow j).symm)

/-- Countable multiplicativity of `multOuterMeasure` over an arbitrary `[Countable ι]` index
type, expressed as an unconditional product `∏' j : ι, multOuterMeasure (E j)`. -/
theorem multOuterMeasure_iUnion_eq_tprod_of_pairwise_disjoint {ι : Type*} [Countable ι]
    {E : ι → Set (Set.Ioi (0 : ℝ))} (hE : ∀ j, IsMultMeasurable (E j))
    (hd : Pairwise (Disjoint on E)) :
    multOuterMeasure (⋃ j, E j) = ∏' j : ι, multOuterMeasure (E j) := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  let F : ℕ → Set (Set.Ioi (0 : ℝ)) := fun n ↦ if h : ∃ j : ι, g j = n then E h.choose else ∅
  have hcomp : ∀ j : ι, F (g j) = E j := fun j ↦ by
    have hex : ∃ k : ι, g k = g j := ⟨j, rfl⟩
    dsimp only [F]
    rw [dite_eq_left hex, hg hex.choose_spec]
  have hF_meas : ∀ n : ℕ, IsMultMeasurable (F n) := fun n ↦ by
    dsimp only [F]
    split_ifs with h
    · exact hE h.choose
    · exact isMultMeasurable_empty
  have hF_disj : Pairwise (Disjoint on F) := by
    intro m n hmn
    dsimp only [onFun, F]
    split_ifs with hm hn hn
    · have hne : hm.choose ≠ hn.choose := fun heq ↦ hmn (hm.choose_spec.symm.trans
        (heq ▸ hn.choose_spec))
      exact hd hne
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hunion : (⋃ j : ι, E j) = ⋃ n : ℕ, F n := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ ?_) (Set.iUnion_subset fun n ↦ ?_)
    · rw [← hcomp j]
      exact Set.subset_iUnion F (g j)
    · dsimp only [F]
      split_ifs with h
      · exact Set.subset_iUnion E h.choose
      · exact Set.empty_subset _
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
  rw [hunion, multOuterMeasure_iUnion_of_pairwise_disjoint hF_meas hF_disj,
    ennSeqProd_eq_tprod_of_one_le fun n ↦ one_le_multOuterMeasure (F n), htprod]

/-- Binary multiplicativity of `multOuterMeasure` on disjoint `μ`-measurable sets. -/
theorem multOuterMeasure_union_eq_of_disjoint {E₁ E₂ : Set (Set.Ioi (0 : ℝ))}
    (h₁ : IsMultMeasurable E₁) (h₂ : IsMultMeasurable E₂) (hd : Disjoint E₁ E₂) :
    multOuterMeasure (E₁ ∪ E₂) = multOuterMeasure E₁ * multOuterMeasure E₂ := by
  have hunion : E₁ ∪ E₂ = ⋃ b : Bool, cond b E₁ E₂ := by
    ext x
    simp [Bool.exists_bool, or_comm]
  have hd_bool : Pairwise (Disjoint on fun b : Bool ↦ cond b E₁ E₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hd.symm
    · exact hd
    · exact absurd rfl hne
  have htprod : (∏' b : Bool, multOuterMeasure (cond b E₁ E₂)) =
      multOuterMeasure E₁ * multOuterMeasure E₂ := by
    rw [tprod_fintype, Fintype.prod_bool]
    rfl
  rw [hunion, multOuterMeasure_iUnion_eq_tprod_of_pairwise_disjoint
    (fun b ↦ by cases b <;> assumption) hd_bool, htprod]

private lemma isMultMeasurable_of_caratheodory_ne_top {E : Set (Set.Ioi (0 : ℝ))}
    (hne : multOuterMeasure E ≠ ⊤)
    (hC : ∀ A : Set (Set.Ioi (0 : ℝ)),
      multOuterMeasure A = multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E)) :
    IsMultMeasurable E := by
  have hE_pos : multOuterMeasure E ≠ 0 := (zero_lt_one.trans_le (one_le_multOuterMeasure E)).ne'
  refine isMultMeasurable_of_le fun ε hε ↦ ?_
  obtain ⟨G, hG_open, hEG, hG_le⟩ := exists_isOpen_multOuterMeasure_le E hε
  refine ⟨G, hG_open, hEG, ?_⟩
  have hG_eq := hC G
  rw [Set.inter_eq_self_of_subset_right hEG] at hG_eq
  have hmul : multOuterMeasure E * multOuterMeasure (G \ E) ≤
      multOuterMeasure E * ENNReal.ofReal (1 + ε) := by
    rw [← hG_eq, mul_comm (multOuterMeasure E)]
    exact hG_le
  exact (ENNReal.mul_le_mul_iff_right hE_pos hne).mp hmul

private lemma multOuterMeasure_split_of_isMultMeasurable {E : Set (Set.Ioi (0 : ℝ))}
    (hE : IsMultMeasurable E) (A : Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure A = multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E) := by
  refine le_antisymm ?_ ?_
  · calc
      multOuterMeasure A = multOuterMeasure ((A ∩ E) ∪ (A \ E)) := by rw [Set.inter_union_sdiff]
      _ ≤ multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E) := multOuterMeasure_union_le _ _
  · obtain ⟨H, hH_gdelta, hAH, hH_eq⟩ := exists_isGDelta_multOuterMeasure_eq A
    obtain ⟨f, hf_open, rfl⟩ := hH_gdelta.eq_iInter_nat
    have hH_meas : IsMultMeasurable (⋂ n, f n) :=
      isMultMeasurable_iInter fun n ↦ isMultMeasurable_of_isOpen (hf_open n)
    have hHE : IsMultMeasurable ((⋂ n, f n) ∩ E) := isMultMeasurable_inter hH_meas hE
    have hHdiff : IsMultMeasurable ((⋂ n, f n) \ E) := isMultMeasurable_sdiff hH_meas hE
    have hdisj : Disjoint ((⋂ n, f n) ∩ E) ((⋂ n, f n) \ E) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    calc
      multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E) ≤
          multOuterMeasure ((⋂ n, f n) ∩ E) * multOuterMeasure ((⋂ n, f n) \ E) :=
        mul_le_mul' (multOuterMeasure_mono (Set.inter_subset_inter_left E hAH))
          (multOuterMeasure_mono (Set.sdiff_subset_sdiff_left hAH))
      _ = multOuterMeasure (((⋂ n, f n) ∩ E) ∪ ((⋂ n, f n) \ E)) :=
        (multOuterMeasure_union_eq_of_disjoint hHE hHdiff hdisj).symm
      _ = multOuterMeasure (⋂ n, f n) := by rw [Set.inter_union_sdiff]
      _ = multOuterMeasure A := hH_eq

/-- Carathéodory characterization of `μ`-measurability: `E` is `μ`-measurable if and only if
`multOuterMeasure` splits multiplicatively across `E` on every test set `A`. -/
theorem isMultMeasurable_iff_caratheodory (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔
      ∀ A : Set (Set.Ioi (0 : ℝ)),
        multOuterMeasure A = multOuterMeasure (A ∩ E) * multOuterMeasure (A \ E) := by
  refine ⟨fun hE A ↦ multOuterMeasure_split_of_isMultMeasurable hE A, fun hC ↦ ?_⟩
  have hE_car : logMultOuterMeasure.IsCaratheodory E :=
    (isCaratheodory_logMultOuterMeasure_iff E).2 hC
  have hk_car : ∀ k : ℕ, logMultOuterMeasure.IsCaratheodory (shellIcc k) := fun k ↦
    (isCaratheodory_logMultOuterMeasure_iff (shellIcc k)).2
      (multOuterMeasure_split_of_isMultMeasurable
        (isMultMeasurable_of_isCompact (isCompact_shellIcc k)))
  have hEk_meas : ∀ k : ℕ, IsMultMeasurable (E ∩ shellIcc k) := by
    intro k
    have hEk_car : logMultOuterMeasure.IsCaratheodory (E ∩ shellIcc k) :=
      logMultOuterMeasure.isCaratheodory_inter hE_car (hk_car k)
    have hEk_ne_top : multOuterMeasure (E ∩ shellIcc k) ≠ ⊤ :=
      ((multOuterMeasure_mono Set.inter_subset_right).trans
        (multOuterMeasure_Icc (shellLeft_le_shellRight k)).le).trans_lt
        ENNReal.ofReal_lt_top |>.ne
    exact isMultMeasurable_of_caratheodory_ne_top hEk_ne_top
      ((isCaratheodory_logMultOuterMeasure_iff (E ∩ shellIcc k)).1 hEk_car)
  have hE_eq : E = ⋃ k : ℕ, (E ∩ shellIcc k) := by
    rw [← Set.inter_iUnion, iUnion_shellIcc, Set.inter_univ]
  rw [hE_eq]
  exact isMultMeasurable_iUnion hEk_meas

/-- The `σ`-algebra `multMeasurableSpace` equals the Carathéodory `σ`-algebra of
`logMultOuterMeasure`. -/
theorem multMeasurableSpace_eq_caratheodory :
    multMeasurableSpace = logMultOuterMeasure.caratheodory := by
  ext E
  exact (isMultMeasurable_iff_caratheodory E).trans (isCaratheodory_logMultOuterMeasure_iff E).symm

/-- The additive measure `logMultMeasure` on `(Set.Ioi (0 : ℝ), multMeasurableSpace)` obtained by
applying Carathéodory's theorem (`OuterMeasure.toMeasure`) to `logMultOuterMeasure`. -/
noncomputable def logMultMeasure : @Measure (Set.Ioi (0 : ℝ)) multMeasurableSpace :=
  @OuterMeasure.toMeasure (Set.Ioi (0 : ℝ)) multMeasurableSpace logMultOuterMeasure
    (le_of_eq multMeasurableSpace_eq_caratheodory)

/-- Evaluation of `logMultMeasure` on `multMeasurableSpace`-measurable sets. -/
theorem logMultMeasure_apply {E : Set (Set.Ioi (0 : ℝ))}
    (hE : MeasurableSet[multMeasurableSpace] E) :
    logMultMeasure E = logMultOuterMeasure E :=
  @MeasureTheory.toMeasure_apply (Set.Ioi (0 : ℝ)) multMeasurableSpace logMultOuterMeasure
    (le_of_eq multMeasurableSpace_eq_caratheodory) E hE

/-- Recovering `multOuterMeasure` on `μ`-measurable sets by exponentiating `logMultMeasure`. -/
@[simp]
theorem exp_logMultMeasure_eq {E : Set (Set.Ioi (0 : ℝ))}
    (hE : MeasurableSet[multMeasurableSpace] E) :
    EReal.exp ((logMultMeasure E : ℝ≥0∞) : EReal) = multOuterMeasure E := by
  rw [logMultMeasure_apply hE, exp_logMultOuterMeasure_eq]

/-- The additive measure `logMultMeasure` is `σ`-finite. -/
theorem sigmaFinite_logMultMeasure : SigmaFinite logMultMeasure := by
  refine ⟨⟨⟨shellDiff, fun _ ↦ Set.mem_univ _, fun k ↦ ?_, iUnion_shellDiff⟩⟩⟩
  calc
    logMultMeasure (shellDiff k) = logMultOuterMeasure (shellDiff k) :=
      logMultMeasure_apply (isMultMeasurable_shellDiff k)
    _ ≤ logMultOuterMeasure (shellIcc k) :=
      logMultOuterMeasure.mono (shellDiff_subset_shellIcc k)
    _ < ⊤ := by
      rw [logMultOuterMeasure_apply, ← EReal.toENNReal_top]
      refine EReal.toENNReal_lt_toENNReal
        (ENNReal.zero_le_log_iff.mpr (one_le_multOuterMeasure _)) ?_
      rw [ENNReal.log_lt_top_iff]
      dsimp only [shellIcc]
      rw [multOuterMeasure_Icc (shellLeft_le_shellRight k)]
      exact ENNReal.ofReal_lt_top

/-- Existence of a multiplicative measure `μ` on a `σ`-algebra `M` on `Set.Ioi (0 : ℝ)` containing
all Borel sets, sending `∅` to `1`, agreeing with multiplicative interval length on bounded
intervals bounded away from `0` (and `⊤` otherwise), satisfying countable multiplicativity, and
represented as `EReal.exp ∘ mLog` for a genuine Mathlib `Measure` `mLog` on `M`. -/
theorem exists_multiplicative_measure :
    ∃ (M : MeasurableSpace (Set.Ioi (0 : ℝ))) (μ : Set (Set.Ioi (0 : ℝ)) → ℝ≥0∞)
      (mLog : @Measure (Set.Ioi (0 : ℝ)) M),
      borel (Set.Ioi (0 : ℝ)) ≤ M ∧
      (∀ E, 1 ≤ μ E) ∧
      μ ∅ = 1 ∧
      (∀ {I : Set (Set.Ioi (0 : ℝ))}, I.OrdConnected → I.Nonempty →
        μ I = @ite ℝ≥0∞ (Bornology.IsBounded (Subtype.val '' I) ∧ 0 < sInf (Subtype.val '' I))
          (Classical.propDecidable _)
          (ENNReal.ofReal (sSup (Subtype.val '' I) * (sInf (Subtype.val '' I))⁻¹)) ⊤) ∧
      (∀ {E : ℕ → Set (Set.Ioi (0 : ℝ))}, (∀ j, MeasurableSet[M] (E j)) →
        Pairwise (Disjoint on E) → μ (⋃ j, E j) = ennSeqProd (fun j ↦ μ (E j))) ∧
      (∀ {E : Set (Set.Ioi (0 : ℝ))}, MeasurableSet[M] E →
        μ E = EReal.exp ((mLog E : ℝ≥0∞) : EReal)) :=
  ⟨multMeasurableSpace, multOuterMeasure, logMultMeasure,
    borel_le_multMeasurableSpace,
    one_le_multOuterMeasure,
    multOuterMeasure_empty,
    fun hI hne ↦ multOuterMeasure_of_ordConnected hI hne,
    fun hE hd ↦ multOuterMeasure_iUnion_of_pairwise_disjoint
      (fun j ↦ (measurableSet_multMeasurableSpace_iff _).1 (hE j)) hd,
    fun hE ↦ (exp_logMultMeasure_eq hE).symm⟩

/-- Existence of a multiplicative measure `μ` on a `σ`-algebra `M` on `Set.Ioi (0 : ℝ)` containing
all Borel sets, sending `∅` to `1`, agreeing with multiplicative interval length on bounded
intervals bounded away from `0` (and `⊤` otherwise), satisfying `[Countable ι]`-indexed countable
multiplicativity, and represented as `EReal.exp ∘ mLog` for a `σ`-finite Mathlib `Measure` `mLog`
on `M`. -/
theorem exists_multiplicative_measure_countable :
    ∃ (M : MeasurableSpace (Set.Ioi (0 : ℝ))) (μ : Set (Set.Ioi (0 : ℝ)) → ℝ≥0∞)
      (mLog : @Measure (Set.Ioi (0 : ℝ)) M),
      borel (Set.Ioi (0 : ℝ)) ≤ M ∧
      @SigmaFinite (Set.Ioi (0 : ℝ)) M mLog ∧
      (∀ E, 1 ≤ μ E) ∧
      μ ∅ = 1 ∧
      (∀ {I : Set (Set.Ioi (0 : ℝ))}, I.OrdConnected → I.Nonempty →
        μ I = @ite ℝ≥0∞ (Bornology.IsBounded (Subtype.val '' I) ∧ 0 < sInf (Subtype.val '' I))
          (Classical.propDecidable _)
          (ENNReal.ofReal (sSup (Subtype.val '' I) * (sInf (Subtype.val '' I))⁻¹)) ⊤) ∧
      (∀ {ι : Type} [Countable ι] {E : ι → Set (Set.Ioi (0 : ℝ))},
        (∀ j, MeasurableSet[M] (E j)) → Pairwise (Disjoint on E) →
        μ (⋃ j, E j) = ∏' j : ι, μ (E j)) ∧
      (∀ {E : Set (Set.Ioi (0 : ℝ))}, MeasurableSet[M] E →
        μ E = EReal.exp ((mLog E : ℝ≥0∞) : EReal)) :=
  ⟨multMeasurableSpace, multOuterMeasure, logMultMeasure,
    borel_le_multMeasurableSpace,
    sigmaFinite_logMultMeasure,
    one_le_multOuterMeasure,
    multOuterMeasure_empty,
    fun hI hne ↦ multOuterMeasure_of_ordConnected hI hne,
    fun hE hd ↦ multOuterMeasure_iUnion_eq_tprod_of_pairwise_disjoint
      (fun j ↦ (measurableSet_multMeasurableSpace_iff _).1 (hE j)) hd,
    fun hE ↦ (exp_logMultMeasure_eq hE).symm⟩

end SigmaAlgebraAndMeasure

end Papers.arxiv_2106_02784
