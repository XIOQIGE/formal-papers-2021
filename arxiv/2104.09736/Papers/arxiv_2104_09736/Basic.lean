module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang
   Nan, Weiduo Liao, "Hypervolume-Optimal $\mu$-Distributions on Line/Plane-based Pareto Fronts
   in Three Dimensions", arXiv:2104.09736 (v1), https://arxiv.org/abs/2104.09736, DOI:
   https://doi.org/10.1109/TEVC.2021.3093114. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypervolume Maximization Framework and 3D Pareto Fronts

This module establishes the core definitions and measure-theoretic API for maximization-sense
hypervolume indicators, hypervolume contributions, optimal $\mu$-distributions, local optimality
with respect to the $(\mu + 1)$ selection scheme, and the line- and plane-based Pareto fronts in
three dimensions from Shang et al. (`arXiv:2104.09736v1`).

## Main declarations

- `Papers.arxiv_2104_09736.paretoDomMax`, `Papers.arxiv_2104_09736.dominatedRegionMax`,
  `Papers.arxiv_2104_09736.dominatedRegionMaxBox`, `Papers.arxiv_2104_09736.hvMax`,
  `Papers.arxiv_2104_09736.hvcMax`, `Papers.arxiv_2104_09736.IsHvOptimal`,
  `Papers.arxiv_2104_09736.IsLocallyHvOptimal`: maximization hypervolume bridged directly to
  `Multiobjective.hypervolume`.
- `Papers.arxiv_2104_09736.hvMax_insert_sub_eq_volume_sdiff`,
  `Papers.arxiv_2104_09736.volume_real_prism_piFinSuccAbove_Ioc`: measure-splitting and
  orthogonal slice lemmas.
- `Papers.arxiv_2104_09736.linearFront2D`, `typeIParetoFront`, `typeIIParetoFront`,
  `typeIIIParetoFront`, `typeIVParetoFront`, `typeVParetoFront`, `typeVIParetoFront`,
  `typeVIIParetoFront`, `typeVIIIParetoFront`, `dasSet`, `invDasSet`.
- `Papers.arxiv_2104_09736.typeII_uniform_not_optimal`: Section II-C three-point counterexample.

## Source correspondence

- `journal_version.tex:145-160` (Eqs. (1)-(3)): `paretoDomMax`, `dominatedRegionMax`, `hvMax`,
  `hvcMax`, `IsHvOptimal`.
- `journal_version.tex:175-213`: `typeIParetoFront`, `typeIIParetoFront`,
  `typeII_uniform_not_optimal`.
- `journal_version.tex:215-248` (Eqs. (3)-(4)): `dasSet`, `card_dasSet`.
- `journal_version.tex:251-283`, `521-548`, `739`: `typeIIIParetoFront` through
  `typeVIIIParetoFront`, `invDasSet`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09736

/-! ### Maximization Pareto dominance and hypervolume indicator -/

section HypervolumeMax

/-- Maximization Pareto dominance `a ⪰ b` on `ι → ℝ`: every coordinate satisfies `b i ≤ a i`,
with at least one strict inequality `b j < a j`. -/
def paretoDomMax {ι : Type*} (a b : ι → ℝ) : Prop :=
  (∀ i, b i ≤ a i) ∧ ∃ j, b j < a j

/-- Definitional equality for `paretoDomMax`. -/
theorem paretoDomMax_def {ι : Type*} (a b : ι → ℝ) :
    paretoDomMax a b = ((∀ i, b i ≤ a i) ∧ ∃ j, b j < a j) := rfl

/-- Characterization of `paretoDomMax`. -/
@[simp, grind =]
theorem paretoDomMax_iff {ι : Type*} {a b : ι → ℝ} :
    paretoDomMax a b ↔ (∀ i, b i ≤ a i) ∧ ∃ j, b j < a j := Iff.rfl

/-- `paretoDomMax a b` is equivalent to strict product inequality `b < a`. -/
theorem paretoDomMax_iff_lt {ι : Type*} {a b : ι → ℝ} :
    paretoDomMax a b ↔ b < a := by
  simp only [paretoDomMax_iff, Pi.lt_def, Pi.le_def]

/-- Exact dominated region `⋃ a ∈ A, {b | a ⪰ b ∧ b ≥ r}` from Eq. (1) in maximization form. -/
def dominatedRegionMax {ι : Type*} (A : Finset (ι → ℝ)) (r : ι → ℝ) : Set (ι → ℝ) :=
  ⋃ a ∈ A, {b | paretoDomMax a b ∧ ∀ i, r i ≤ b i}

/-- Definitional equality for `dominatedRegionMax`. -/
theorem dominatedRegionMax_def {ι : Type*} (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegionMax A r = ⋃ a ∈ A, {b | paretoDomMax a b ∧ ∀ i, r i ≤ b i} := rfl

/-- Membership characterization for `dominatedRegionMax`. -/
@[simp, grind =]
theorem mem_dominatedRegionMax_iff {ι : Type*} {A : Finset (ι → ℝ)} {r b : ι → ℝ} :
    b ∈ dominatedRegionMax A r ↔ ∃ a ∈ A, paretoDomMax a b ∧ ∀ i, r i ≤ b i := by
  simp only [dominatedRegionMax_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Closed box union `⋃ a ∈ A, Set.Icc r a` for maximization hypervolume. -/
def dominatedRegionMaxBox {ι : Type*} (A : Finset (ι → ℝ)) (r : ι → ℝ) : Set (ι → ℝ) :=
  ⋃ a ∈ A, Set.Icc r a

/-- Definitional equality for `dominatedRegionMaxBox`. -/
theorem dominatedRegionMaxBox_def {ι : Type*} (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegionMaxBox A r = ⋃ a ∈ A, Set.Icc r a := rfl

/-- Membership characterization for `dominatedRegionMaxBox`. -/
@[simp, grind =]
theorem mem_dominatedRegionMaxBox_iff {ι : Type*} {A : Finset (ι → ℝ)} {r b : ι → ℝ} :
    b ∈ dominatedRegionMaxBox A r ↔ ∃ a ∈ A, r ≤ b ∧ b ≤ a := by
  simp only [dominatedRegionMaxBox_def, Set.mem_iUnion, Set.mem_Icc, exists_prop]

@[simp]
theorem dominatedRegionMaxBox_empty {ι : Type*} (r : ι → ℝ) :
    dominatedRegionMaxBox (∅ : Finset (ι → ℝ)) r = ∅ := by
  ext b; simp

@[simp]
theorem dominatedRegionMaxBox_singleton {ι : Type*} (a r : ι → ℝ) :
    dominatedRegionMaxBox ({a} : Finset (ι → ℝ)) r = Set.Icc r a := by
  ext b; simp

theorem dominatedRegionMaxBox_insert {ι : Type*} [DecidableEq (ι → ℝ)]
    (a : ι → ℝ) (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegionMaxBox (insert a A) r = Set.Icc r a ∪ dominatedRegionMaxBox A r := by
  ext b
  simp only [mem_dominatedRegionMaxBox_iff, Finset.mem_insert, Set.mem_union, Set.mem_Icc]
  aesop

theorem dominatedRegionMaxBox_subset_of_forall_exists_le {ι : Type*} {A B : Finset (ι → ℝ)}
    (h : ∀ a ∈ A, ∃ b ∈ B, a ≤ b) (r : ι → ℝ) :
    dominatedRegionMaxBox A r ⊆ dominatedRegionMaxBox B r := by
  intro z hz
  obtain ⟨a, ha, hr, hza⟩ := mem_dominatedRegionMaxBox_iff.mp hz
  obtain ⟨b, hb, hab⟩ := h a ha
  exact mem_dominatedRegionMaxBox_iff.mpr ⟨b, hb, hr, hza.trans hab⟩

theorem dominatedRegionMaxBox_mono_subset {ι : Type*} {A B : Finset (ι → ℝ)} (h : A ⊆ B)
    (r : ι → ℝ) : dominatedRegionMaxBox A r ⊆ dominatedRegionMaxBox B r :=
  dominatedRegionMaxBox_subset_of_forall_exists_le (fun a ha ↦ ⟨a, h ha, le_rfl⟩) r

theorem measurableSet_dominatedRegionMaxBox {ι : Type*} [Countable ι]
    (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    MeasurableSet (dominatedRegionMaxBox A r) := by
  rw [dominatedRegionMaxBox_def]
  refine Finset.measurableSet_biUnion A fun a _ ↦ ?_
  rw [← Set.pi_univ_Icc]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem dominatedRegionMaxBox_eq_preimage_neg {ι : Type*} (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegionMaxBox A r =
      (- ·) ⁻¹' Multiobjective.dominatedRegion (Multiobjective.objImageFinset A (- ·)) (-r) := by
  ext z
  simp only [mem_dominatedRegionMaxBox_iff, Set.mem_preimage,
    Multiobjective.mem_dominatedRegion_iff, Multiobjective.mem_objImageFinset_iff]
  constructor
  · rintro ⟨a, ha, hrz, hza⟩
    exact ⟨-a, ⟨a, ha, rfl⟩, fun i ↦ neg_le_neg (hza i), fun i ↦ neg_le_neg (hrz i)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, haz, hzr⟩
    exact ⟨a, ha, fun i ↦ neg_le_neg_iff.mp (hzr i), fun i ↦ neg_le_neg_iff.mp (haz i)⟩

/-- Maximization-sense hypervolume indicator of a finite set `A ⊂ ι → ℝ` relative to reference
point `r`, defined via canonical negation-duality on `Multiobjective.hypervolume`. -/
noncomputable def hvMax {ι : Type*} [Fintype ι] (A : Finset (ι → ℝ)) (r : ι → ℝ) : ℝ :=
  Multiobjective.hypervolume (Multiobjective.objImageFinset A (- ·)) (-r)

/-- Definitional equality for `hvMax`. -/
theorem hvMax_def {ι : Type*} [Fintype ι] (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hvMax A r = Multiobjective.hypervolume (Multiobjective.objImageFinset A (- ·)) (-r) := rfl

section HVProperties

variable {ι : Type*} [Fintype ι]

theorem volume_dominatedRegionMaxBox_lt_top (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    MeasureTheory.volume (dominatedRegionMaxBox A r) < ⊤ := by
  rw [dominatedRegionMaxBox_def]
  refine (MeasureTheory.measure_biUnion_finset_le A fun a ↦ Set.Icc r a).trans_lt ?_
  refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma volume_preimage_neg_eq (S : Set (ι → ℝ)) (hS : MeasurableSet S) :
    MeasureTheory.volume ((- ·) ⁻¹' S) = MeasureTheory.volume S := by
  classical
  let M : Matrix ι ι ℝ := Matrix.diagonal fun _ ↦ (-1 : ℝ)
  have hM_lin : ∀ z : ι → ℝ, Matrix.toLin' M z = -z := by
    intro z; ext i
    simp [M, Matrix.diagonal_toLin']
  have hdet : M.det = (-1 : ℝ) ^ Fintype.card ι := by
    simp [M, Matrix.det_diagonal]
  have hdet_ne : M.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (by norm_num)
  have habs : |M.det⁻¹| = 1 := by
    rw [abs_inv, hdet, abs_pow, abs_neg, abs_one, one_pow, inv_one]
  have hmeas : Measurable (Matrix.toLin' M) := Continuous.measurable (LinearMap.continuous_on_pi _)
  have hpre : (- ·) ⁻¹' S = Matrix.toLin' M ⁻¹' S := by ext z; simp [hM_lin z]
  rw [hpre, ← MeasureTheory.Measure.map_apply hmeas hS,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, habs, ENNReal.ofReal_one, one_smul]

theorem volume_dominatedRegionMaxBox_eq (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    MeasureTheory.volume (dominatedRegionMaxBox A r) =
      MeasureTheory.volume
        (Multiobjective.dominatedRegion (Multiobjective.objImageFinset A (- ·)) (-r)) := by
  rw [dominatedRegionMaxBox_eq_preimage_neg]
  exact volume_preimage_neg_eq _ (Multiobjective.measurableSet_dominatedRegion _ _)

theorem hvMax_eq_volume_box (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hvMax A r = MeasureTheory.volume.real (dominatedRegionMaxBox A r) := by
  rw [hvMax_def, Multiobjective.hypervolume_def, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, volume_dominatedRegionMaxBox_eq]

/-- Exact equivalence with Eq. (1): for nonempty `ι`, `hvMax A r` equals the Lebesgue measure
of `dominatedRegionMax A r` (defined with strict Pareto dominance `a ⪰ b`). -/
theorem hvMax_eq_volume_dominatedRegionMax [Nonempty ι] (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hvMax A r = MeasureTheory.volume.real (dominatedRegionMax A r) := by
  rw [hvMax_eq_volume_box, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  congr 1
  have hsub : dominatedRegionMax A r ⊆ dominatedRegionMaxBox A r := by
    intro b hb
    obtain ⟨a, ha, hdom, hrb⟩ := mem_dominatedRegionMax_iff.mp hb
    exact mem_dominatedRegionMaxBox_iff.mpr ⟨a, ha, hrb, hdom.1⟩
  have hdiff : dominatedRegionMaxBox A r \ dominatedRegionMax A r ⊆ (A : Set (ι → ℝ)) := by
    intro b hb
    obtain ⟨a, ha, hrb, hba⟩ := mem_dominatedRegionMaxBox_iff.mp hb.1
    by_cases hne : b = a
    · exact hne ▸ ha
    · exfalso
      apply hb.2
      refine mem_dominatedRegionMax_iff.mpr ⟨a, ha, ?_, hrb⟩
      exact paretoDomMax_iff_lt.mpr (lt_of_le_of_ne hba hne)
  have hzero : MeasureTheory.volume (dominatedRegionMaxBox A r \ dominatedRegionMax A r) = 0 :=
    MeasureTheory.measure_mono_null hdiff (A.finite_toSet.measure_zero MeasureTheory.volume)
  exact (MeasureTheory.measure_eq_measure_of_null_sdiff hsub hzero).symm

@[simp]
theorem hvMax_nonneg (A : Finset (ι → ℝ)) (r : ι → ℝ) : 0 ≤ hvMax A r :=
  Multiobjective.hypervolume_nonneg _ _

@[simp]
theorem hvMax_empty (r : ι → ℝ) : hvMax (∅ : Finset (ι → ℝ)) r = 0 := by
  simp [hvMax_def]

theorem hvMax_singleton (a r : ι → ℝ) :
    hvMax ({a} : Finset (ι → ℝ)) r = ∏ i, max 0 (a i - r i) := by
  rw [hvMax_def, Multiobjective.objImageFinset_singleton, Multiobjective.hypervolume_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, sub_neg_eq_add]
  ring_nf

theorem hvMax_singleton_of_le {a r : ι → ℝ} (h : ∀ i, r i ≤ a i) :
    hvMax ({a} : Finset (ι → ℝ)) r = ∏ i, (a i - r i) := by
  rw [hvMax_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ max_eq_right (sub_nonneg.mpr (h i))

theorem hvMax_le_of_forall_exists_le {A B : Finset (ι → ℝ)}
    (h : ∀ a ∈ A, ∃ b ∈ B, a ≤ b) (r : ι → ℝ) :
    hvMax A r ≤ hvMax B r := by
  rw [hvMax_def, hvMax_def]
  refine Multiobjective.hypervolume_le_of_forall_exists_le (fun y hy ↦ ?_) (-r)
  obtain ⟨a, ha, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hy
  obtain ⟨b, hb, hab⟩ := h a ha
  exact ⟨-b, Multiobjective.mem_objImageFinset_iff.mpr ⟨b, hb, rfl⟩, fun i ↦ neg_le_neg (hab i)⟩

theorem hvMax_mono_subset {A B : Finset (ι → ℝ)} (h : A ⊆ B) (r : ι → ℝ) :
    hvMax A r ≤ hvMax B r :=
  hvMax_le_of_forall_exists_le (fun a ha ↦ ⟨a, h ha, le_rfl⟩) r

theorem hvMax_mono_ref (A : Finset (ι → ℝ)) {r₁ r₂ : ι → ℝ} (h : r₁ ≤ r₂) :
    hvMax A r₂ ≤ hvMax A r₁ :=
  Multiobjective.hypervolume_mono_ref _ (fun i ↦ neg_le_neg (h i))

/-- Positive coordinatewise affine scaling for `hvMax`. -/
theorem hvMax_affine_pos [DecidableEq (ι → ℝ)] (A : Finset (ι → ℝ)) (r a b : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    hvMax (A.image (fun z i ↦ a i * z i + b i)) (fun i ↦ a i * r i + b i) =
      (∏ i, a i) * hvMax A r := by
  rw [hvMax_def, hvMax_def]
  have himg : Multiobjective.objImageFinset (A.image fun z i ↦ a i * z i + b i) (- ·) =
      Multiobjective.objImageFinset (Multiobjective.objImageFinset A (- ·))
        (fun w i ↦ a i * w i - b i) := by
    ext y
    simp only [Multiobjective.mem_objImageFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨-z, ⟨z, hz, rfl⟩, ?_⟩
      ext i; simp; ring
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨fun i ↦ a i * z i + b i, ⟨z, hz, rfl⟩, ?_⟩
      ext i; simp; ring
  have href : -(fun i ↦ a i * r i + b i) = fun i ↦ a i * (-r) i + (-b i) := by
    ext i; simp; ring
  have hfun : (fun w : ι → ℝ ↦ fun i ↦ a i * w i - b i) = fun w i ↦ a i * w i + (-b i) := by
    ext w i; ring
  rw [himg, hfun, href]
  exact Multiobjective.hypervolume_affine_pos _ (-r) a (-b) ha

/-- Exact hypervolume gain of inserting `s` into `B` as the Lebesgue measure of the exclusive
box difference `Set.Icc r s \ dominatedRegionMaxBox B r`. -/
theorem hvMax_insert_sub_eq_volume_sdiff [DecidableEq (ι → ℝ)]
    (s : ι → ℝ) (B : Finset (ι → ℝ)) (r : ι → ℝ) :
    hvMax (insert s B) r - hvMax B r =
      MeasureTheory.volume.real (Set.Icc r s \ dominatedRegionMaxBox B r) := by
  rw [hvMax_eq_volume_box, hvMax_eq_volume_box, dominatedRegionMaxBox_insert]
  have hmeasB := measurableSet_dominatedRegionMaxBox B r
  have hfinB : MeasureTheory.volume (dominatedRegionMaxBox B r) ≠ ⊤ :=
    (volume_dominatedRegionMaxBox_lt_top B r).ne
  have hfinDiff : MeasureTheory.volume (Set.Icc r s \ dominatedRegionMaxBox B r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono Set.sdiff_subset)
    rw [Real.volume_Icc_pi]
    exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hunion : Set.Icc r s ∪ dominatedRegionMaxBox B r =
      (Set.Icc r s \ dominatedRegionMaxBox B r) ∪ dominatedRegionMaxBox B r := by
    ext z; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  rw [hunion, MeasureTheory.measureReal_union Set.disjoint_sdiff_left hmeasB hfinDiff hfinB]
  ring

/-- Volume of a `Fin (n + 1) → ℝ` cylinder over a measurable `Fin n → ℝ` base `T` and a
half-open interval `Set.Ioc a b` at coordinate `i`. -/
theorem volume_real_prism_piFinSuccAbove_Ioc {n : ℕ} (i : Fin (n + 1)) (a b : ℝ) (hab : a ≤ b)
    (T : Set (Fin n → ℝ)) (hT : MeasurableSet T) :
    MeasureTheory.volume.real {z : Fin (n + 1) → ℝ |
        i.removeNth z ∈ T ∧ z i ∈ Set.Ioc a b} =
      (b - a) * MeasureTheory.volume.real T := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hset : {z : Fin (n + 1) → ℝ | i.removeNth z ∈ T ∧ z i ∈ Set.Ioc a b} =
      e ⁻¹' (Set.Ioc a b ×ˢ T) := by
    ext z
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, and_comm]
  rw [hset, MeasureTheory.measureReal_def, hmp.measure_preimage
    (measurableSet_Ioc.prod hT).nullMeasurableSet, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← MeasureTheory.measureReal_def]

/-- Volume of a `Fin (n + 1) → ℝ` cylinder over a measurable `Fin n → ℝ` base `T` and a
closed interval `Set.Icc a b` at coordinate `i`. -/
theorem volume_real_prism_piFinSuccAbove_Icc {n : ℕ} (i : Fin (n + 1)) (a b : ℝ) (hab : a ≤ b)
    (T : Set (Fin n → ℝ)) (hT : MeasurableSet T) :
    MeasureTheory.volume.real {z : Fin (n + 1) → ℝ |
        i.removeNth z ∈ T ∧ z i ∈ Set.Icc a b} =
      (b - a) * MeasureTheory.volume.real T := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hset : {z : Fin (n + 1) → ℝ | i.removeNth z ∈ T ∧ z i ∈ Set.Icc a b} =
      e ⁻¹' (Set.Icc a b ×ˢ T) := by
    ext z
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, and_comm]
  rw [hset, MeasureTheory.measureReal_def, hmp.measure_preimage
    (measurableSet_Icc.prod hT).nullMeasurableSet, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← MeasureTheory.measureReal_def]

/-- Hypervolume contribution `HVC(s, A, r) = HV(A, r) - HV(A \ {s}, r)` from Eq. (2). -/
noncomputable def hvcMax (s : ι → ℝ) (A : Finset (ι → ℝ)) (r : ι → ℝ) : ℝ :=
  let := Classical.decEq (ι → ℝ)
  hvMax A r - hvMax (A.erase s) r

/-- Definitional equality for `hvcMax`. -/
theorem hvcMax_def (s : ι → ℝ) (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hvcMax s A r = (let := Classical.decEq (ι → ℝ); hvMax A r - hvMax (A.erase s) r) := rfl

theorem hvcMax_eq_sub [DecidableEq (ι → ℝ)] (s : ι → ℝ) (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hvcMax s A r = hvMax A r - hvMax (A.erase s) r := by
  simp only [hvcMax_def]
  congr!

theorem hvcMax_nonneg (s : ι → ℝ) (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    0 ≤ hvcMax s A r := by
  classical
  rw [hvcMax_eq_sub]
  exact sub_nonneg.mpr (hvMax_mono_subset (Finset.erase_subset s A) r)

theorem hvcMax_insert_of_notMem [DecidableEq (ι → ℝ)] {s : ι → ℝ} {B : Finset (ι → ℝ)}
    (hs : s ∉ B) (r : ι → ℝ) :
    hvcMax s (insert s B) r = hvMax (insert s B) r - hvMax B r := by
  rw [hvcMax_eq_sub, Finset.erase_insert hs]

theorem hvcMax_eq_volume_sdiff [DecidableEq (ι → ℝ)] {s : ι → ℝ} {A : Finset (ι → ℝ)}
    (hs : s ∈ A) (r : ι → ℝ) :
    hvcMax s A r =
      MeasureTheory.volume.real (Set.Icc r s \ dominatedRegionMaxBox (A.erase s) r) := by
  rw [hvcMax_eq_sub, ← hvMax_insert_sub_eq_volume_sdiff, Finset.insert_erase hs]

/-- Hypervolume-optimal `μ`-distribution on a Pareto front `F` for `r` (Eq. (3)). -/
def IsHvOptimal (F : Set (ι → ℝ)) (r : ι → ℝ) (μ : ℕ) (A : Finset (ι → ℝ)) : Prop :=
  (A : Set (ι → ℝ)) ⊆ F ∧ A.card = μ ∧
    ∀ B : Finset (ι → ℝ), (B : Set (ι → ℝ)) ⊆ F → B.card = μ → hvMax B r ≤ hvMax A r

/-- Definitional equality for `IsHvOptimal`. -/
theorem isHvOptimal_def (F : Set (ι → ℝ)) (r : ι → ℝ) (μ : ℕ) (A : Finset (ι → ℝ)) :
    IsHvOptimal F r μ A = ((A : Set (ι → ℝ)) ⊆ F ∧ A.card = μ ∧
      ∀ B : Finset (ι → ℝ), (B : Set (ι → ℝ)) ⊆ F → B.card = μ → hvMax B r ≤ hvMax A r) := rfl

@[simp, grind =]
theorem isHvOptimal_iff {F : Set (ι → ℝ)} {r : ι → ℝ} {μ : ℕ} {A : Finset (ι → ℝ)} :
    IsHvOptimal F r μ A ↔ (A : Set (ι → ℝ)) ⊆ F ∧ A.card = μ ∧
      ∀ B : Finset (ι → ℝ), (B : Set (ι → ℝ)) ⊆ F → B.card = μ → hvMax B r ≤ hvMax A r :=
  Iff.rfl

/-- Local optimality with respect to the `(μ + 1)` selection scheme: no single-point replacement
`(A \ {q}) ∪ {p}` with `p ∈ F` strictly improves `hvMax`. -/
def IsLocallyHvOptimal [DecidableEq (ι → ℝ)] (F : Set (ι → ℝ)) (r : ι → ℝ)
    (A : Finset (ι → ℝ)) : Prop :=
  (A : Set (ι → ℝ)) ⊆ F ∧ ∀ p ∈ F, ∀ q ∈ A, hvMax (insert p (A.erase q)) r ≤ hvMax A r

/-- Definitional equality for `IsLocallyHvOptimal`. -/
theorem isLocallyHvOptimal_def [DecidableEq (ι → ℝ)] (F : Set (ι → ℝ)) (r : ι → ℝ)
    (A : Finset (ι → ℝ)) :
    IsLocallyHvOptimal F r A = ((A : Set (ι → ℝ)) ⊆ F ∧
      ∀ p ∈ F, ∀ q ∈ A, hvMax (insert p (A.erase q)) r ≤ hvMax A r) := rfl

@[simp, grind =]
theorem isLocallyHvOptimal_iff [DecidableEq (ι → ℝ)] {F : Set (ι → ℝ)} {r : ι → ℝ}
    {A : Finset (ι → ℝ)} :
    IsLocallyHvOptimal F r A ↔ (A : Set (ι → ℝ)) ⊆ F ∧
      ∀ p ∈ F, ∀ q ∈ A, hvMax (insert p (A.erase q)) r ≤ hvMax A r :=
  Iff.rfl

/-- If every newly added point `p ∈ F \ A` has strictly smaller hypervolume contribution in
`insert p A` than every `q ∈ A`, then any single-point replacement strictly decreases `hvMax`
(and in particular `A` is locally optimal for the `(μ + 1)` selection scheme). -/
theorem isLocallyHvOptimal_of_least_hvcMax [DecidableEq (ι → ℝ)] {F : Set (ι → ℝ)}
    {r : ι → ℝ} {A : Finset (ι → ℝ)} (hAF : (A : Set (ι → ℝ)) ⊆ F)
    (hleast : ∀ p ∈ F, p ∉ A → ∀ q ∈ A, hvcMax p (insert p A) r < hvcMax q (insert p A) r) :
    IsLocallyHvOptimal F r A ∧
      ∀ p ∈ F, p ∉ A → ∀ q ∈ A, hvMax (insert p (A.erase q)) r < hvMax A r := by
  have hlt : ∀ p ∈ F, p ∉ A → ∀ q ∈ A, hvMax (insert p (A.erase q)) r < hvMax A r := by
    intro p hp hpA q hqA
    have hq_ne : q ≠ p := fun h ↦ hpA (h ▸ hqA)
    have herase : (insert p A).erase q = insert p (A.erase q) :=
      Finset.erase_insert_of_ne hq_ne.symm
    have h1 := hleast p hp hpA q hqA
    rw [hvcMax_insert_of_notMem hpA, hvcMax_eq_sub, herase] at h1
    linarith
  refine ⟨⟨hAF, fun p hp q hq ↦ ?_⟩, hlt⟩
  by_cases hpA : p ∈ A
  · exact hvMax_mono_subset (Finset.insert_subset hpA (Finset.erase_subset q A)) r
  · exact (hlt p hp hpA q hq).le

end HVProperties

end HypervolumeMax

/-! ### Pareto front definitions (2D linear and 3D Types I–VIII) and DAS sets -/

section ParetoFronts

/-- The 2D linear Pareto front `{(x, 1 - x) | x ∈ [0, 1]}`. -/
def linearFront2D : Set (Fin 2 → ℝ) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1}

/-- Definitional equality for `linearFront2D`. -/
theorem linearFront2D_def : linearFront2D = {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1} :=
  rfl

@[simp, grind =]
theorem mem_linearFront2D_iff {y : Fin 2 → ℝ} :
    y ∈ linearFront2D ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := Iff.rfl

/-- Type I single-line 3D Pareto front: `f₁ + f₃ = 1, f₁, f₃ ≥ 0, f₂ = 0`. -/
def typeIParetoFront : Set (Fin 3 → ℝ) :=
  {y | 0 ≤ y 0 ∧ y 1 = 0 ∧ 0 ≤ y 2 ∧ y 0 + y 2 = 1}

theorem typeIParetoFront_def :
    typeIParetoFront = {y : Fin 3 → ℝ | 0 ≤ y 0 ∧ y 1 = 0 ∧ 0 ≤ y 2 ∧ y 0 + y 2 = 1} := rfl

@[simp, grind =]
theorem mem_typeIParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeIParetoFront ↔ 0 ≤ y 0 ∧ y 1 = 0 ∧ 0 ≤ y 2 ∧ y 0 + y 2 = 1 := Iff.rfl

/-- Type II single-line 3D Pareto front: `f₁ + f₃ = 1, f₁, f₃ ≥ 0, f₁ = f₂`. -/
def typeIIParetoFront : Set (Fin 3 → ℝ) :=
  {y | 0 ≤ y 0 ∧ y 1 = y 0 ∧ 0 ≤ y 2 ∧ y 0 + y 2 = 1}

theorem typeIIParetoFront_def :
    typeIIParetoFront = {y : Fin 3 → ℝ | 0 ≤ y 0 ∧ y 1 = y 0 ∧ 0 ≤ y 2 ∧ y 0 + y 2 = 1} := rfl

@[simp, grind =]
theorem mem_typeIIParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeIIParetoFront ↔ 0 ≤ y 0 ∧ y 1 = y 0 ∧ 0 ≤ y 2 ∧ y 0 + y 2 = 1 := Iff.rfl

/-- Type III two-line 3D Pareto front: boundary of triangular front consisting of
`f₁ + f₃ = 1, f₂ = 0` and `f₁ + f₂ = 1, f₃ = 0`. -/
def typeIIIParetoFront : Set (Fin 3 → ℝ) :=
  {y | (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 0 ∧ y 0 + y 2 = 1) ∨
       (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 0 + y 1 = 1)}

theorem typeIIIParetoFront_def :
    typeIIIParetoFront = {y : Fin 3 → ℝ |
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 0 ∧ y 0 + y 2 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 0 + y 1 = 1)} := rfl

@[simp, grind =]
theorem mem_typeIIIParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeIIIParetoFront ↔
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 0 ∧ y 0 + y 2 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 0 + y 1 = 1) := Iff.rfl

/-- Type IV two-line 3D Pareto front: boundary of inverted triangular front consisting of
`f₁ + f₂ = 1, f₃ = 1` and `f₁ + f₃ = 1, f₂ = 1`. -/
def typeIVParetoFront : Set (Fin 3 → ℝ) :=
  {y | (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 1 ∧ y 0 + y 1 = 1) ∨
       (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 1 ∧ y 0 + y 2 = 1)}

theorem typeIVParetoFront_def :
    typeIVParetoFront = {y : Fin 3 → ℝ |
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 1 ∧ y 0 + y 1 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 1 ∧ y 0 + y 2 = 1)} := rfl

@[simp, grind =]
theorem mem_typeIVParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeIVParetoFront ↔
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 1 ∧ y 0 + y 1 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 1 ∧ y 0 + y 2 = 1) := Iff.rfl

/-- Type V three-line 3D Pareto front: boundary of the unit simplex `f₁ + f₂ + f₃ = 1`. -/
def typeVParetoFront : Set (Fin 3 → ℝ) :=
  {y | (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 0 ∧ y 0 + y 2 = 1) ∨
       (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 0 + y 1 = 1) ∨
       (0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 = 0 ∧ y 1 + y 2 = 1)}

theorem typeVParetoFront_def :
    typeVParetoFront = {y : Fin 3 → ℝ |
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 0 ∧ y 0 + y 2 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 0 + y 1 = 1) ∨
      (0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 = 0 ∧ y 1 + y 2 = 1)} := rfl

@[simp, grind =]
theorem mem_typeVParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeVParetoFront ↔
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 0 ∧ y 0 + y 2 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 0 + y 1 = 1) ∨
      (0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 = 0 ∧ y 1 + y 2 = 1) := Iff.rfl

/-- Type VI three-line 3D Pareto front: boundary of the inverted triangular front
`f₁ + f₂ + f₃ = 2, 0 ≤ fᵢ ≤ 1`. -/
def typeVIParetoFront : Set (Fin 3 → ℝ) :=
  {y | (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 1 ∧ y 0 + y 1 = 1) ∨
       (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 1 ∧ y 0 + y 2 = 1) ∨
       (0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 = 1 ∧ y 1 + y 2 = 1)}

theorem typeVIParetoFront_def :
    typeVIParetoFront = {y : Fin 3 → ℝ |
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 1 ∧ y 0 + y 1 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 1 ∧ y 0 + y 2 = 1) ∨
      (0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 = 1 ∧ y 1 + y 2 = 1)} := rfl

@[simp, grind =]
theorem mem_typeVIParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeVIParetoFront ↔
      (0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 1 ∧ y 0 + y 1 = 1) ∨
      (0 ≤ y 0 ∧ 0 ≤ y 2 ∧ y 1 = 1 ∧ y 0 + y 2 = 1) ∨
      (0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 = 1 ∧ y 1 + y 2 = 1) := Iff.rfl

/-- Type VII plane-based 3D Pareto front: linear triangular front `f₁ + f₂ + f₃ = 1, fᵢ ≥ 0`. -/
def typeVIIParetoFront : Set (Fin 3 → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1}

theorem typeVIIParetoFront_def :
    typeVIIParetoFront = {y : Fin 3 → ℝ | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1} := rfl

@[simp, grind =]
theorem mem_typeVIIParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeVIIParetoFront ↔ (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1 := Iff.rfl

/-- Type VIII plane-based 3D Pareto front: inverted linear triangular front
`f₁ + f₂ + f₃ = 2, 0 ≤ fᵢ ≤ 1`. -/
def typeVIIIParetoFront : Set (Fin 3 → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y 0 + y 1 + y 2 = 2}

theorem typeVIIIParetoFront_def :
    typeVIIIParetoFront = {y : Fin 3 → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y 0 + y 1 + y 2 = 2} := rfl

@[simp, grind =]
theorem mem_typeVIIIParetoFront_iff {y : Fin 3 → ℝ} :
    y ∈ typeVIIIParetoFront ↔ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ y 0 + y 1 + y 2 = 2 := Iff.rfl

/-- The Das–Dennis (DAS) simplex lattice `D_H` in three dimensions with spacing parameter
`H ≥ 1` (Eq. (3)). -/
noncomputable def dasSet (H : ℕ) : Finset (Fin 3 → ℝ) :=
  let := Classical.decEq (Fin 3 → ℝ)
  (((Finset.range (H + 1) ×ˢ Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
    fun t ↦ t.1 + t.2.1 + t.2.2 = H)).image
    fun t ↦ ![(t.1 : ℝ) / H, (t.2.1 : ℝ) / H, (t.2.2 : ℝ) / H]

theorem dasSet_def (H : ℕ) :
    dasSet H = (let := Classical.decEq (Fin 3 → ℝ);
      (((Finset.range (H + 1) ×ˢ Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = H)).image
        fun t ↦ ![(t.1 : ℝ) / H, (t.2.1 : ℝ) / H, (t.2.2 : ℝ) / H]) := rfl

private lemma sum_range_add_one (n : ℕ) :
    2 * ∑ a ∈ Finset.range (n + 1), (a + 1) = (n + 2) * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

@[simp, grind =]
theorem mem_dasSet_iff {H : ℕ} {y : Fin 3 → ℝ} :
    y ∈ dasSet H ↔ ∃ a b c : ℕ, a + b + c = H ∧
      y = ![(a : ℝ) / H, (b : ℝ) / H, (c : ℝ) / H] := by
  classical
  simp only [dasSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨_, habc⟩, rfl⟩
    exact ⟨a, b, c, habc, rfl⟩
  · rintro ⟨a, b, c, habc, rfl⟩
    refine ⟨(a, (b, c)), ⟨⟨?_, ?_, ?_⟩, habc⟩, rfl⟩ <;> dsimp only <;> omega

theorem dasSet_subset_typeVII {H : ℕ} (hH : 0 < H) :
    (dasSet H : Set (Fin 3 → ℝ)) ⊆ typeVIIParetoFront := by
  intro y hy
  obtain ⟨a, b, c, habc, rfl⟩ := mem_dasSet_iff.mp (Finset.mem_coe.mp hy)
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact div_nonneg (Nat.cast_nonneg _) hH_pos.le
  · have hsum : (a : ℝ) + b + c = H := by exact_mod_cast habc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hH_ne]
    linarith

theorem card_dasSet (H : ℕ) (hH : 0 < H) :
    (dasSet H).card = (H + 2) * (H + 1) / 2 := by
  classical
  let f : ℕ × ℕ × ℕ → Fin 3 → ℝ := fun t ↦ ![(t.1 : ℝ) / H, (t.2.1 : ℝ) / H, (t.2.2 : ℝ) / H]
  let S := (Finset.range (H + 1) ×ˢ Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
    fun t ↦ t.1 + t.2.1 + t.2.2 = H
  have hS_inj : Set.InjOn f S := by
    intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ hfeq
    have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    have h0 := congrFun hfeq 0
    have h1' := congrFun hfeq 1
    have h2' := congrFun hfeq 2
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2'
    have ha : a₁ = a₂ := by exact_mod_cast (div_left_inj₀ hH_ne).mp h0
    have hb : b₁ = b₂ := by exact_mod_cast (div_left_inj₀ hH_ne).mp h1'
    have hc : c₁ = c₂ := by exact_mod_cast (div_left_inj₀ hH_ne).mp h2'
    simp [ha, hb, hc]
  have hcard_eq : (dasSet H).card = S.card := by
    rw [dasSet_def]
    convert Finset.card_image_of_injOn hS_inj
  have hS_eq : S = ((Finset.range (H + 1)).sigma fun a ↦ Finset.range (H + 1 - a)).image
      fun x ↦ (x.1, (x.2, H - x.1 - x.2)) := by
    ext ⟨a, b, c⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Finset.mem_sigma, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _, _⟩, habc⟩
      refine ⟨⟨a, b⟩, ⟨ha, ?_⟩, rfl, rfl, ?_⟩ <;> dsimp only <;> omega
    · rintro ⟨⟨a', b'⟩, ⟨ha', hb'⟩, h1, h2, h3⟩
      dsimp only at ha' hb' h1 h2 h3
      subst h1 h2 h3
      exact ⟨⟨ha', by omega, by omega⟩, by omega⟩
  have hmap_inj : Function.Injective
      (fun x : Σ _ : ℕ, ℕ ↦ (x.1, (x.2, H - x.1 - x.2))) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩; rfl
  have hsum_refl : ∑ a ∈ Finset.range (H + 1), (H + 1 - a) =
      ∑ a ∈ Finset.range (H + 1), (a + 1) := by
    rw [← Finset.sum_range_reflect (fun k ↦ k + 1) (H + 1)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_range.mp ha
    omega
  rw [hcard_eq, hS_eq, Finset.card_image_of_injective _ hmap_inj, Finset.card_sigma]
  simp only [Finset.card_range]
  rw [hsum_refl]
  have hmul := sum_range_add_one H
  omega

/-- The inverted DAS solution set `ID_H` on the Type VIII Pareto front:
`{![1 - w 0, 1 - w 1, 1 - w 2] | w ∈ dasSet H}`. -/
noncomputable def invDasSet (H : ℕ) : Finset (Fin 3 → ℝ) :=
  let := Classical.decEq (Fin 3 → ℝ)
  (dasSet H).image fun w ↦ ![1 - w 0, 1 - w 1, 1 - w 2]

theorem invDasSet_def (H : ℕ) :
    invDasSet H = (let := Classical.decEq (Fin 3 → ℝ);
      (dasSet H).image fun w ↦ ![1 - w 0, 1 - w 1, 1 - w 2]) := rfl

@[simp, grind =]
theorem mem_invDasSet_iff {H : ℕ} (hH : 0 < H) {y : Fin 3 → ℝ} :
    y ∈ invDasSet H ↔ ∃ a b c : ℕ, a ≤ H ∧ b ≤ H ∧ c ≤ H ∧ a + b + c = 2 * H ∧
      y = ![(a : ℝ) / H, (b : ℝ) / H, (c : ℝ) / H] := by
  classical
  simp only [invDasSet_def, Finset.mem_image, mem_dasSet_iff]
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  constructor
  · rintro ⟨_, ⟨a', b', c', habc', rfl⟩, rfl⟩
    refine ⟨H - a', H - b', H - c', by omega, by omega, by omega, by omega, ?_⟩
    ext i
    have ha' : a' ≤ H := by omega
    have hb' : b' ≤ H := by omega
    have hc' : c' ≤ H := by omega
    fin_cases i
    · dsimp; rw [Nat.cast_sub ha']; field_simp [hH_ne]
    · dsimp; rw [Nat.cast_sub hb']; field_simp [hH_ne]
    · dsimp; rw [Nat.cast_sub hc']; field_simp [hH_ne]
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    refine ⟨![((H - a : ℕ) : ℝ) / H, ((H - b : ℕ) : ℝ) / H, ((H - c : ℕ) : ℝ) / H],
      ⟨H - a, H - b, H - c, by omega, rfl⟩, ?_⟩
    ext i
    fin_cases i
    · dsimp; rw [Nat.cast_sub ha]; field_simp [hH_ne]; ring
    · dsimp; rw [Nat.cast_sub hb]; field_simp [hH_ne]; ring
    · dsimp; rw [Nat.cast_sub hc]; field_simp [hH_ne]; ring

theorem invDasSet_subset_typeVIII {H : ℕ} (hH : 0 < H) :
    (invDasSet H : Set (Fin 3 → ℝ)) ⊆ typeVIIIParetoFront := by
  intro y hy
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := (mem_invDasSet_iff hH).mp (Finset.mem_coe.mp hy)
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hH_pos.le,
        (div_le_one hH_pos).mpr (by exact_mod_cast ha)⟩
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hH_pos.le,
        (div_le_one hH_pos).mpr (by exact_mod_cast hb)⟩
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hH_pos.le,
        (div_le_one hH_pos).mpr (by exact_mod_cast hc)⟩
  · have hsum : (a : ℝ) + b + c = 2 * H := by exact_mod_cast habc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hH_ne]
    linarith

theorem card_invDasSet (H : ℕ) : (invDasSet H).card = (dasSet H).card := by
  classical
  rw [invDasSet_def]
  convert Finset.card_image_of_injective _ fun w₁ w₂ h ↦ ?_
  have h0 : w₁ 0 = w₂ 0 := by have h' := congrFun h 0; dsimp at h'; linarith
  have h1 : w₁ 1 = w₂ 1 := by have h' := congrFun h 1; dsimp at h'; linarith
  have h2 : w₁ 2 = w₂ 2 := by have h' := congrFun h 2; dsimp at h'; linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end ParetoFronts

/-! ### Section II-C Type II single-line counterexample (`journal_version.tex:199`) -/

section TypeIIExample

private lemma volume_null_hyperplane_fin3 (i : Fin 3) (c : ℝ) :
    MeasureTheory.volume {z : Fin 3 → ℝ | z i = c} = 0 := by
  have heq : {z : Fin 3 → ℝ | z i = c} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i) ⁻¹'
        ({c} ×ˢ Set.univ) := by
    ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rw [heq, (MeasureTheory.volume_preserving_piFinSuccAbove _ i).measure_preimage
    ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_singleton, zero_mul]

private lemma typeII_three_pt_hvc (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let r : Fin 3 → ℝ := ![-1 / 2, -1 / 2, -1 / 2]
    let B : Finset (Fin 3 → ℝ) := {![0, 0, 1], ![1, 1, 0]}
    hvcMax ![x, x, 1 - x] (insert ![x, x, 1 - x] B) r =
      (1 - x) * ((x + 1 / 2) * x + 1 / 2 * x) := by
  classical
  dsimp only
  let p : Fin 3 → ℝ := ![x, x, 1 - x]
  let B : Finset (Fin 3 → ℝ) := {![0, 0, 1], ![1, 1, 0]}
  let r : Fin 3 → ℝ := ![-1 / 2, -1 / 2, -1 / 2]
  have hp_not : p ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h; have h0 := congrFun h 0; simp [p] at h0; linarith
    · intro h; have h0 := congrFun h 0; simp [p] at h0; linarith
  let S1 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦
    Set.Ioc ((![0, -1 / 2, 0] : Fin 3 → ℝ) i) (p i)
  let S2 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦
    Set.Ioc ((![-1 / 2, 0, 0] : Fin 3 → ℝ) i) ((![0, x, 1 - x] : Fin 3 → ℝ) i)
  let Sdiff : Set (Fin 3 → ℝ) := Set.Icc r p \ dominatedRegionMaxBox B r
  have hS_sub : S1 ∪ S2 ⊆ Sdiff := by
    intro z hz
    have hcases : (0 < z 0 ∧ z 0 ≤ x ∧ -1 / 2 < z 1 ∧ z 1 ≤ x ∧ 0 < z 2 ∧ z 2 ≤ 1 - x) ∨
        (-1 / 2 < z 0 ∧ z 0 ≤ 0 ∧ 0 < z 1 ∧ z 1 ≤ x ∧ 0 < z 2 ∧ z 2 ≤ 1 - x) := by
      rcases hz with h | h
      · have h0 := h 0 (Set.mem_univ _); have h1 := h 1 (Set.mem_univ _)
        have h2 := h 2 (Set.mem_univ _)
        dsimp [p] at h0 h1 h2
        exact Or.inl ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
      · have h0 := h 0 (Set.mem_univ _); have h1 := h 1 (Set.mem_univ _)
        have h2 := h 2 (Set.mem_univ _)
        dsimp at h0 h1 h2
        exact Or.inr ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> rcases hcases with h | h <;> dsimp [r] <;> linarith
    · fin_cases i <;> rcases hcases with h | h <;> dsimp [p] <;> linarith
    · intro hmem
      obtain ⟨y, hyB, _, hzy⟩ := mem_dominatedRegionMaxBox_iff.mp hmem
      rcases Finset.mem_insert.mp hyB with rfl | hyB'
      · have hy0 := hzy 0; have hy1 := hzy 1
        dsimp at hy0 hy1
        rcases hcases with h | h <;> linarith
      · rw [Finset.mem_singleton] at hyB'; subst hyB'
        have hy2 := hzy 2; dsimp at hy2
        rcases hcases with h | h <;> linarith
  have hSdiff_sub : Sdiff ⊆ S1 ∪ S2 ∪
      ({z : Fin 3 → ℝ | z 0 = -1 / 2} ∪
        ({z : Fin 3 → ℝ | z 1 = -1 / 2} ∪ {z : Fin 3 → ℝ | z 2 = 0})) := by
    intro z hz
    obtain ⟨⟨hrz, hzb⟩, hnotB⟩ := hz
    have hz0_hi : z 0 ≤ x := hzb 0
    have hz1_hi : z 1 ≤ x := hzb 1
    have hz2_hi : z 2 ≤ 1 - x := hzb 2
    have hr0 : -1 / 2 ≤ z 0 := hrz 0
    have hr1 : -1 / 2 ≤ z 1 := hrz 1
    have hnot_a : ¬ (z 0 ≤ 0 ∧ z 1 ≤ 0) := by
      intro h
      apply hnotB
      refine mem_dominatedRegionMaxBox_iff.mpr ⟨![0, 0, 1], Finset.mem_insert_self _ _, hrz, ?_⟩
      intro i; fin_cases i <;> [exact h.1; exact h.2; exact hz2_hi.trans (by dsimp; linarith)]
    have hnot_c : ¬ z 2 ≤ 0 := by
      intro h
      apply hnotB
      refine mem_dominatedRegionMaxBox_iff.mpr ⟨![1, 1, 0], by simp [B], hrz, ?_⟩
      intro i; fin_cases i <;> [exact hz0_hi.trans hx1.le; exact hz1_hi.trans hx1.le; exact h]
    have hz2_pos : 0 < z 2 := lt_of_not_ge hnot_c
    by_cases hz0_eq : z 0 = -1 / 2
    · exact Or.inr (Or.inl hz0_eq)
    · by_cases hz1_eq : z 1 = -1 / 2
      · exact Or.inr (Or.inr (Or.inl hz1_eq))
      · have hr0_lt : -1 / 2 < z 0 := lt_of_le_of_ne hr0 (Ne.symm hz0_eq)
        have hr1_lt : -1 / 2 < z 1 := lt_of_le_of_ne hr1 (Ne.symm hz1_eq)
        by_cases hz0_pos : 0 < z 0
        · refine Or.inl (Or.inl fun i _ ↦ ?_)
          fin_cases i <;> exact ⟨by assumption, by assumption⟩
        · refine Or.inl (Or.inr fun i _ ↦ ?_)
          have hz1_pos : 0 < z 1 := lt_of_not_ge fun h1 ↦ hnot_a ⟨not_lt.mp hz0_pos, h1⟩
          fin_cases i <;> [exact ⟨hr0_lt, not_lt.mp hz0_pos⟩;
            exact ⟨hz1_pos, hz1_hi⟩; exact ⟨hz2_pos, hz2_hi⟩]
  have hnull_bd : MeasureTheory.volume ({z : Fin 3 → ℝ | z 0 = -1 / 2} ∪
      ({z : Fin 3 → ℝ | z 1 = -1 / 2} ∪ {z : Fin 3 → ℝ | z 2 = 0})) = 0 :=
    MeasureTheory.measure_union_null (volume_null_hyperplane_fin3 0 (-1 / 2))
      (MeasureTheory.measure_union_null (volume_null_hyperplane_fin3 1 (-1 / 2))
        (volume_null_hyperplane_fin3 2 0))
  have hvol_Sdiff : MeasureTheory.volume Sdiff = MeasureTheory.volume (S1 ∪ S2) :=
    le_antisymm ((MeasureTheory.measure_mono hSdiff_sub).trans
      ((MeasureTheory.measure_union_le _ _).trans_eq (by rw [hnull_bd, add_zero])))
      (MeasureTheory.measure_mono hS_sub)
  have hmeas_S1 : MeasurableSet S1 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hmeas_S2 : MeasurableSet S2 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hdisj_S : Disjoint S1 S2 := by
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have h1 := hz1 0 (Set.mem_univ _); have h2 := hz2 0 (Set.mem_univ _)
    dsimp at h1 h2; linarith [h1.1, h2.2]
  have hle1 : ![0, -1 / 2, 0] ≤ p := fun i ↦ by fin_cases i <;> dsimp [p] <;> linarith
  have hle2 : ![-1 / 2, 0, 0] ≤ ![0, x, 1 - x] := fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have hvol_S1_real : MeasureTheory.volume.real S1 = x * (x + 1 / 2) * (1 - x) := by
    rw [MeasureTheory.measureReal_def, Real.volume_pi_Ioc_toReal hle1, Fin.prod_univ_three]
    dsimp [p]; ring
  have hvol_S2_real : MeasureTheory.volume.real S2 = (1 / 2) * x * (1 - x) := by
    rw [MeasureTheory.measureReal_def, Real.volume_pi_Ioc_toReal hle2, Fin.prod_univ_three]
    dsimp; ring
  have hfin_S1 : MeasureTheory.volume S1 ≠ ⊤ := by
    rw [Real.volume_pi_Ioc]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hfin_S2 : MeasureTheory.volume S2 ≠ ⊤ := by
    rw [Real.volume_pi_Ioc]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  rw [hvcMax_insert_of_notMem hp_not, hvMax_insert_sub_eq_volume_sdiff]
  change MeasureTheory.volume.real Sdiff = _
  rw [MeasureTheory.measureReal_def, hvol_Sdiff, ← MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_union hdisj_S hmeas_S2 hfin_S1 hfin_S2,
    hvol_S1_real, hvol_S2_real]
  ring

/-- Section II-C Type II three-point uniform counterexample: for `r = -1/2` on the Type II front,
moving `b = (0.5, 0.5, 0.5)` to `b' = (0.6, 0.6, 0.4)` strictly increases hypervolume contribution
from `0.375` to `0.384`, so the uniform 3-point set is not hypervolume-optimal. -/
theorem typeII_uniform_not_optimal :
    let a : Fin 3 → ℝ := ![0, 0, 1]
    let b : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let b' : Fin 3 → ℝ := ![3 / 5, 3 / 5, 2 / 5]
    let c : Fin 3 → ℝ := ![1, 1, 0]
    let r : Fin 3 → ℝ := ![-1 / 2, -1 / 2, -1 / 2]
    let U : Finset (Fin 3 → ℝ) := {a, b, c}
    let U' : Finset (Fin 3 → ℝ) := {a, b', c}
    (U : Set (Fin 3 → ℝ)) ⊆ typeIIParetoFront ∧
    (U' : Set (Fin 3 → ℝ)) ⊆ typeIIParetoFront ∧
    U.card = 3 ∧ U'.card = 3 ∧
    hvcMax b U r = 3 / 8 ∧
    hvcMax b' U' r = 48 / 125 ∧
    hvMax U r < hvMax U' r ∧
    ¬ IsHvOptimal typeIIParetoFront r 3 U := by
  classical
  dsimp only
  let B : Finset (Fin 3 → ℝ) := {![0, 0, 1], ![1, 1, 0]}
  let r : Fin 3 → ℝ := ![-1 / 2, -1 / 2, -1 / 2]
  have hU_sub : (({![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} : Finset (Fin 3 → ℝ)) :
      Set (Fin 3 → ℝ)) ⊆ typeIIParetoFront := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp
    · simp; norm_num
    · simp
  have hU'_sub : (({![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} : Finset (Fin 3 → ℝ)) :
      Set (Fin 3 → ℝ)) ⊆ typeIIParetoFront := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp
    · simp; norm_num
    · simp
  have hne_ab : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ≠ ![0, 0, 1] := by
    intro h; have := congrFun h 0; norm_num at this
  have hne_bc : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ≠ ![1, 1, 0] := by
    intro h; have := congrFun h 0; norm_num at this
  have hne_ac : (![0, 0, 1] : Fin 3 → ℝ) ≠ ![1, 1, 0] := by
    intro h; have := congrFun h 0; norm_num at this
  have hne_ab' : (![3 / 5, 3 / 5, 2 / 5] : Fin 3 → ℝ) ≠ ![0, 0, 1] := by
    intro h; have := congrFun h 0; norm_num at this
  have hne_b'c : (![3 / 5, 3 / 5, 2 / 5] : Fin 3 → ℝ) ≠ ![1, 1, 0] := by
    intro h; have := congrFun h 0; norm_num at this
  have hcardU :
      ({![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} : Finset (Fin 3 → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ac]),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hcardU' : ({![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} :
      Finset (Fin 3 → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ab'.symm, hne_ac]),
      Finset.card_insert_of_notMem (by simp [hne_b'c]), Finset.card_singleton]
  have hU_eq : ({![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} : Finset (Fin 3 → ℝ)) =
      insert ![1 / 2, 1 / 2, 1 / 2] B := by
    ext y; simp only [B, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU'_eq : ({![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} : Finset (Fin 3 → ℝ)) =
      insert ![3 / 5, 3 / 5, 2 / 5] B := by
    ext y; simp only [B, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnot_b : (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∉ B := by simp [B]
  have hnot_b' : (![3 / 5, 3 / 5, 2 / 5] : Fin 3 → ℝ) ∉ B := by
    simp [B, hne_ab', hne_b'c]
  have hhvc_b : hvcMax ![1 / 2, 1 / 2, 1 / 2]
      {![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} r = 3 / 8 := by
    have h := typeII_three_pt_hvc (1 / 2) (by norm_num) (by norm_num)
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12] at h
    rw [hU_eq, h]
    norm_num
  have hhvc_b' : hvcMax ![3 / 5, 3 / 5, 2 / 5]
      {![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} r = 48 / 125 := by
    have h := typeII_three_pt_hvc (3 / 5) (by norm_num) (by norm_num)
    have h2 : (1 - (3 / 5 : ℝ)) = 2 / 5 := by norm_num
    rw [h2] at h
    rw [hU'_eq, h]
    norm_num
  have hhv_lt : hvMax {![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} r <
      hvMax {![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} r := by
    have h1 : hvMax {![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} r = hvMax B r + 3 / 8 := by
      rw [← hhvc_b, hU_eq, hvcMax_insert_of_notMem hnot_b]; ring
    have h2 : hvMax {![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} r =
        hvMax B r + 48 / 125 := by
      rw [← hhvc_b', hU'_eq, hvcMax_insert_of_notMem hnot_b']; ring
    linarith
  refine ⟨hU_sub, hU'_sub, hcardU, hcardU', hhvc_b, hhvc_b', hhv_lt, ?_⟩
  intro hopt
  have hle : hvMax {![0, 0, 1], ![3 / 5, 3 / 5, 2 / 5], ![1, 1, 0]} r ≤
      hvMax {![0, 0, 1], ![1 / 2, 1 / 2, 1 / 2], ![1, 1, 0]} r :=
    (isHvOptimal_iff.mp hopt).2.2 _ hU'_sub hcardU'
  linarith

end TypeIIExample

end Papers.arxiv_2104_09736
