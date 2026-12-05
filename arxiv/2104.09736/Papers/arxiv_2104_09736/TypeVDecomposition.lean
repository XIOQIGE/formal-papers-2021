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

public import Papers.arxiv_2104_09736.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type V Three-Line Pareto Front: Uniform Family and 7-Sector Decomposition

Defines the three-line uniform configuration `typeVOptSet` on `typeVParetoFront`, establishes its
Pareto-front inclusion and cardinality (`k₁ + k₂ + k₃ + 3`), and proves the exact 7-sector
hypervolume decomposition `typeV_hvMax_eq` for `arXiv:2104.09736v1` Section 3.3 (`theorem5-1`).

## Main declarations

- `Papers.arxiv_2104_09736.typeVOptSet`, `typeVOptSet_def`, `mem_typeVOptSet_iff`,
  `typeVOptSet_subset_and_card`: three-line uniform point configuration on `typeVParetoFront`.
- `Papers.arxiv_2104_09736.typeV_hvMax_eq`: exact 7-sector Lebesgue hypervolume formula for
  arbitrary finite subsets of `typeVParetoFront` and `r ≤ 0`.

## Source correspondence

- `journal_version.tex:447-464` (`theorem5-1`, supplementary Section I decomposition).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_09736

private lemma fin3_ext {a b : Fin 3 → ℝ} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) : a = b := funext fun i ↦ by fin_cases i <;> assumption

private lemma typeV_coords {p : Fin 3 → ℝ} (hp : p ∈ typeVParetoFront) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 = 1 ∧ (p 1 = 0 ∨ p 2 = 0 ∨ p 0 = 0) := by
  rcases mem_typeVParetoFront_iff.mp hp with h | h | h
  · exact ⟨h.1, h.2.2.1.ge, h.2.1, by linarith, Or.inl h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1.ge, by linarith, Or.inr (Or.inl h.2.2.1)⟩
  · exact ⟨h.2.2.1.ge, h.1, h.2.1, by linarith, Or.inr (Or.inr h.2.2.1)⟩

private lemma vol_null_hyperplane {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    MeasureTheory.volume {z : Fin (n + 1) → ℝ | z i = c} = 0 := by
  rw [show {z : Fin (n + 1) → ℝ | z i = c} = (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℝ) i) ⁻¹' ({c} ×ˢ Set.univ) by
      ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv],
    (MeasureTheory.volume_preserving_piFinSuccAbove _ i).measure_preimage
      ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_singleton, zero_mul]

private lemma vol_eq_sdiff_null {n : ℕ} {S T N : Set (Fin (n + 1) → ℝ)} (hTS : T ⊆ S)
    (hST : S ⊆ T ∪ N) (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume S = MeasureTheory.volume T := le_antisymm ((MeasureTheory.measure_mono
  hST).trans ((MeasureTheory.measure_union_le _ _).trans_eq (by rw [hN, add_zero])))
  (MeasureTheory.measure_mono hTS)

section TypeVDecomposition

/-- Balanced uniform `μ`-distribution `typeVOptSet k₁ k₂ k₃` on `typeVParetoFront`, containing the
three extreme corners and `k₁`, `k₂`, `k₃` uniformly spaced interior points on edges `f₂ = 0`,
`f₃ = 0`, and `f₁ = 0`. -/
@[expose] noncomputable def typeVOptSet (k₁ k₂ k₃ : ℕ) : Finset (Fin 3 → ℝ) :=
  let := Classical.decEq (Fin 3 → ℝ)
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} ∪
    (Finset.univ.image fun i : Fin k₁ ↦
      ![((i : ℝ) + 1) / ((k₁ : ℝ) + 1), 0, 1 - ((i : ℝ) + 1) / ((k₁ : ℝ) + 1)]) ∪
    (Finset.univ.image fun i : Fin k₂ ↦
      ![((i : ℝ) + 1) / ((k₂ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((k₂ : ℝ) + 1), 0]) ∪
    (Finset.univ.image fun i : Fin k₃ ↦
      ![0, ((i : ℝ) + 1) / ((k₃ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((k₃ : ℝ) + 1)])

/-- Definitional equality for `typeVOptSet`. -/
theorem typeVOptSet_def (k₁ k₂ k₃ : ℕ) :
    typeVOptSet k₁ k₂ k₃ = (let := Classical.decEq (Fin 3 → ℝ);
      {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} ∪
        (Finset.univ.image fun i : Fin k₁ ↦
          ![((i : ℝ) + 1) / ((k₁ : ℝ) + 1), 0, 1 - ((i : ℝ) + 1) / ((k₁ : ℝ) + 1)]) ∪
        (Finset.univ.image fun i : Fin k₂ ↦
          ![((i : ℝ) + 1) / ((k₂ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((k₂ : ℝ) + 1), 0]) ∪
        (Finset.univ.image fun i : Fin k₃ ↦
          ![0, ((i : ℝ) + 1) / ((k₃ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((k₃ : ℝ) + 1)])) := rfl

@[simp, grind =] theorem mem_typeVOptSet_iff {k₁ k₂ k₃ : ℕ} {p : Fin 3 → ℝ} :
    p ∈ typeVOptSet k₁ k₂ k₃ ↔ p = ![1, 0, 0] ∨ p = ![0, 1, 0] ∨ p = ![0, 0, 1] ∨
      (∃ i : Fin k₁, p = ![(i + 1 : ℝ) / (k₁ + 1 : ℝ), 0, 1 - (i + 1 : ℝ) / (k₁ + 1 : ℝ)]) ∨
      (∃ i : Fin k₂, p = ![(i + 1 : ℝ) / (k₂ + 1 : ℝ), 1 - (i + 1 : ℝ) / (k₂ + 1 : ℝ), 0]) ∨
      (∃ i : Fin k₃, p = ![0, (i + 1 : ℝ) / (k₃ + 1 : ℝ), 1 - (i + 1 : ℝ) / (k₃ + 1 : ℝ)]) := by
  classical
  simp only [typeVOptSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, eq_comm, or_assoc]

private lemma unit_frac_Ioo {k : ℕ} (i : Fin k) :
    0 < ((i : ℝ) + 1) / ((k : ℝ) + 1) ∧ ((i : ℝ) + 1) / ((k : ℝ) + 1) < 1 :=
  ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (by omega : i.val + 1 < k + 1))⟩

private lemma img_origin_card {k : ℕ} (g : ℝ → Fin 3 → ℝ) (hg : ∀ x y, g x = g y → x = y) :
    (Finset.univ.image fun i : Fin k ↦ g (((i : ℝ) + 1) / ((k : ℝ) + 1))).card = k := by
  rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext (by
    have h := (div_left_inj₀ (by positivity : ((k : ℝ) + 1) ≠ 0)).mp (hg _ _ hij)
    exact_mod_cast (by linarith : (i : ℝ) = j))), Finset.card_univ, Fintype.card_fin]

/-- `typeVOptSet k₁ k₂ k₃` lies on `typeVParetoFront` and has cardinality `k₁ + k₂ + k₃ + 3`. -/
theorem typeVOptSet_subset_and_card (k₁ k₂ k₃ : ℕ) :
    (typeVOptSet k₁ k₂ k₃ : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront ∧
      (typeVOptSet k₁ k₂ k₃).card = k₁ + k₂ + k₃ + 3 := by
  classical
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases mem_typeVOptSet_iff.mp (Finset.mem_coe.mp hp) with
      rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · simp
    · simp
    all_goals obtain ⟨h0, h1⟩ := unit_frac_Ioo i; exact mem_typeVParetoFront_iff.mpr (by
      first | exact Or.inl ⟨h0.le, by dsimp; linarith, rfl, by dsimp; ring⟩
            | exact Or.inr (Or.inl ⟨h0.le, by dsimp; linarith, rfl, by dsimp; ring⟩)
            | exact Or.inr (Or.inr ⟨h0.le, by dsimp; linarith, rfl, by dsimp; ring⟩))
  · let E : Finset (Fin 3 → ℝ) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    let S₁ := Finset.univ.image fun i : Fin k₁ ↦
      ![((i : ℝ) + 1) / ((k₁ : ℝ) + 1), 0, 1 - ((i : ℝ) + 1) / ((k₁ : ℝ) + 1)]
    let S₂ := Finset.univ.image fun i : Fin k₂ ↦
      ![((i : ℝ) + 1) / ((k₂ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((k₂ : ℝ) + 1), 0]
    let S₃ := Finset.univ.image fun i : Fin k₃ ↦
      ![0, ((i : ℝ) + 1) / ((k₃ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((k₃ : ℝ) + 1)]
    have hE : ∀ p ∈ E, (p 0 = 0 ∨ p 0 = 1) ∧ (p 1 = 0 ∨ p 1 = 1) := by simp [E]
    have hS1 : ∀ p ∈ S₁, 0 < p 0 ∧ p 0 < 1 ∧ p 1 = 0 := fun _ hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(unit_frac_Ioo i).1, (unit_frac_Ioo i).2, rfl⟩
    have hS2 : ∀ p ∈ S₂, 0 < p 0 ∧ 0 < p 1 ∧ p 1 < 1 := fun _ hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨a, b⟩ := unit_frac_Ioo i
      exact ⟨a, by dsimp; linarith, by dsimp; linarith⟩
    have hS3 : ∀ p ∈ S₃, p 0 = 0 ∧ 0 < p 1 ∧ p 1 < 1 := fun _ hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨rfl, (unit_frac_Ioo i).1, (unit_frac_Ioo i).2⟩
    have hd1 : Disjoint E S₁ := Finset.disjoint_left.mpr fun p he hs ↦ by
      rcases (hE p he).1 with h | h <;> linarith [hS1 p hs]
    have hd2 : Disjoint (E ∪ S₁) S₂ := Finset.disjoint_left.mpr fun p hp hs ↦ by
      rcases Finset.mem_union.mp hp with he | h1
      · rcases (hE p he).2 with h | h <;> linarith [hS2 p hs]
      · linarith [hS1 p h1, hS2 p hs]
    have hd3 : Disjoint (E ∪ S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun p hp hs ↦ by
      rcases Finset.mem_union.mp hp with hp | h2
      · rcases Finset.mem_union.mp hp with he | h1
        · rcases (hE p he).2 with h | h <;> linarith [hS3 p hs]
        · linarith [hS1 p h1, hS3 p hs]
      · linarith [hS2 p h2, hS3 p hs]
    rw [show typeVOptSet k₁ k₂ k₃ = E ∪ S₁ ∪ S₂ ∪ S₃ by
        ext p; simp only [mem_typeVOptSet_iff, E, S₁, S₂, S₃, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, eq_comm, or_assoc],
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton,
      img_origin_card (fun x ↦ ![x, 0, 1 - x]) (fun _ _ h ↦ by simpa using congrFun h 0),
      img_origin_card (fun x ↦ ![x, 1 - x, 0]) (fun _ _ h ↦ by simpa using congrFun h 0),
      img_origin_card (fun x ↦ ![0, x, 1 - x]) (fun _ _ h ↦ by simpa using congrFun h 1)]; ring

private lemma fin3_le_of_removeNth {k : Fin 3} {a b : Fin 3 → ℝ}
    (hk : a k ≤ b k) (hr : k.removeNth a ≤ k.removeNth b) : a ≤ b := fun i ↦ by
  fin_cases k <;> fin_cases i <;> first | exact hk | exact hr 0 | exact hr 1

private lemma typeV_slab_mv (k : Fin 3) {r m : ℝ} (hr : r ≤ 0) (hm : 0 ≤ m) :
    let S : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i ↦ if i = k then Set.Ioc 0 m else Set.Ioo r 0
    MeasurableSet S ∧ MeasureTheory.volume.real S = m * (-r) ^ 2 := by
  refine ⟨MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> [exact measurableSet_Ioc;
    exact measurableSet_Ioo], ?_⟩
  change (MeasureTheory.Measure.pi (fun _ : Fin 3 ↦ MeasureTheory.volume) _).toReal = _
  rw [MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_three]
  fin_cases k <;> dsimp <;> rw [Real.volume_Ioo, Real.volume_Ioc, zero_sub, sub_zero,
    ENNReal.toReal_ofReal (neg_nonneg.mpr hr), ENNReal.toReal_ofReal hm] <;> ring

private lemma typeV_Q_mv (k : Fin 3) (Bk : Finset (Fin 2 → ℝ)) {r : ℝ} (hr : r ≤ 0) :
    let dom2 := dominatedRegionMaxBox Bk ![0, 0] ∩ {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 1}
    let Q : Set (Fin 3 → ℝ) := {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 ∧ z k ∈ Set.Ioo r 0}
    MeasurableSet Q ∧ MeasureTheory.volume.real Q = (-r) * hvMax Bk ![0, 0] := by
  set S := dominatedRegionMaxBox Bk ![0, 0]
  set dom2 := S ∩ {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 1}
  have hm2 : MeasurableSet dom2 := (measurableSet_dominatedRegionMaxBox _ _).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k
  have hpre : {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 ∧ z k ∈ Set.Ioo r 0} =
      e ⁻¹' (Set.Ioo r 0 ×ˢ dom2) := by
    ext z; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, and_comm]
  have hdiff : S ⊆ dom2 ∪ ({w : Fin 2 → ℝ | w 0 = 0} ∪ {w : Fin 2 → ℝ | w 1 = 0}) := fun w hw ↦ by
    obtain ⟨_, _, h0w, _⟩ := mem_dominatedRegionMaxBox_iff.mp hw
    by_cases h0 : w 0 = 0; · exact Or.inr (Or.inl h0)
    by_cases h1 : w 1 = 0; · exact Or.inr (Or.inr h1)
    exact Or.inl ⟨hw, lt_of_le_of_ne (h0w 0) (Ne.symm h0), lt_of_le_of_ne (h0w 1) (Ne.symm h1)⟩
  have hQ : MeasureTheory.volume {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 ∧ z k ∈ Set.Ioo r 0} =
      MeasureTheory.volume {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 ∧ z k ∈ Set.Ioc r 0} :=
    (vol_eq_sdiff_null
      (S := {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 ∧ z k ∈ Set.Ioc r 0})
      (T := {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 ∧ z k ∈ Set.Ioo r 0})
      (N := {z : Fin 3 → ℝ | z k = 0})
      (fun _ hz ↦ ⟨hz.1, Set.mem_Ioc.mpr ⟨(Set.mem_Ioo.mp hz.2).1,
        le_of_lt (Set.mem_Ioo.mp hz.2).2⟩⟩)
      (fun _ hz ↦ (eq_or_lt_of_le (Set.mem_Ioc.mp hz.2).2).elim Or.inr fun h ↦
        Or.inl ⟨hz.1, Set.mem_Ioo.mpr ⟨(Set.mem_Ioc.mp hz.2).1, h⟩⟩)
      (vol_null_hyperplane k 0)).symm
  refine ⟨hpre ▸ (measurableSet_Ioo.prod hm2).preimage e.measurable, ?_⟩
  rw [MeasureTheory.measureReal_def, hQ, ← MeasureTheory.measureReal_def,
    volume_real_prism_piFinSuccAbove_Ioc k r 0 hr dom2 hm2, MeasureTheory.measureReal_def,
    ← vol_eq_sdiff_null Set.inter_subset_left hdiff (MeasureTheory.measure_union_null
      (vol_null_hyperplane (0 : Fin 2) 0) (vol_null_hyperplane (1 : Fin 2) 0)),
    ← MeasureTheory.measureReal_def, ← hvMax_eq_volume_box]; ring

/-- Exact 7-sector hypervolume decomposition on `typeVParetoFront` (`r ≤ 0`). -/
theorem typeV_hvMax_eq {B : Finset (Fin 3 → ℝ)} (hB_ne : B.Nonempty)
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront) {r : ℝ} (hr : r ≤ 0) :
    let M : Fin 3 → ℝ := fun i ↦ B.sup' hB_ne (fun p ↦ p i)
    let B_e1 := (B.filter fun p ↦ p 1 = 0).image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]
    let B_e2 := (B.filter fun p ↦ p 2 = 0).image fun p : Fin 3 → ℝ ↦ ![p 0, p 1]
    let B_e3 := (B.filter fun p ↦ p 0 = 0).image fun p : Fin 3 → ℝ ↦ ![p 1, p 2]
    hvMax B ![r, r, r] = (-r) ^ 3 + (-r) ^ 2 * (M 0 + M 1 + M 2) +
      (-r) * (hvMax B_e1 ![0, 0] + hvMax B_e2 ![0, 0] + hvMax B_e3 ![0, 0]) := by
  classical
  dsimp only; let M : Fin 3 → ℝ := fun i ↦ B.sup' hB_ne (· i)
  let B_e1 := (B.filter fun p ↦ p 1 = 0).image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]
  let B_e2 := (B.filter fun p ↦ p 2 = 0).image fun p : Fin 3 → ℝ ↦ ![p 0, p 1]
  let B_e3 := (B.filter fun p ↦ p 0 = 0).image fun p : Fin 3 → ℝ ↦ ![p 1, p 2]
  have hr1 : (fun p : Fin 3 → ℝ ↦ ![p 0, p 2]) = (1 : Fin 3).removeNth :=
    funext fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hr2 : (fun p : Fin 3 → ℝ ↦ ![p 0, p 1]) = (2 : Fin 3).removeNth :=
    funext fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hr0 : (fun p : Fin 3 → ℝ ↦ ![p 1, p 2]) = (0 : Fin 3).removeNth :=
    funext fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hB0 : ∀ p ∈ B, ∀ i : Fin 3, 0 ≤ p i := fun p hp i ↦ by
    have := typeV_coords (hB hp); fin_cases i <;> tauto
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦
    let ⟨p, hp⟩ := hB_ne; (hB0 p hp i).trans (Finset.le_sup' (· i) hp)
  have hrv : ∀ i : Fin 3, ![r, r, r] i = r := fun i ↦ by fin_cases i <;> rfl
  let slab (k : Fin 3) : Set (Fin 3 → ℝ) :=
    Set.pi Set.univ fun i ↦ if i = k then Set.Ioc 0 (M k) else Set.Ioo r 0
  let dom2 (Bk : Finset (Fin 2 → ℝ)) :=
    dominatedRegionMaxBox Bk ![0, 0] ∩ {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 1}
  let Q (k : Fin 3) (Bk : Finset (Fin 2 → ℝ)) : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | k.removeNth z ∈ dom2 Bk ∧ z k ∈ Set.Ioo r 0}
  let sec : Fin 7 → Set (Fin 3 → ℝ) :=
    ![Set.pi Set.univ fun _ ↦ Set.Ioo r 0, slab 0, slab 1, slab 2, Q 1 B_e1, Q 2 B_e2, Q 0 B_e3]
  have hsec_sub : ∀ j, sec j ⊆ dominatedRegionMaxBox B ![r, r, r] := fun j z hz ↦ by
    have mkS (k : Fin 3) (hlo : ∀ i, r ≤ z i) (hoth : ∀ i, i ≠ k → z i ≤ 0) (hzk : z k ≤ M k) :
        z ∈ dominatedRegionMaxBox B ![r, r, r] :=
      let ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup' hB_ne (· k)
      mem_dominatedRegionMaxBox_iff.mpr ⟨p, hp, fun i ↦ (hrv i).symm ▸ hlo i, fun i ↦
        if hik : i = k then hik ▸ hzk.trans_eq hpe else (hoth i hik).trans (hB0 p hp i)⟩
    have mkSl (k : Fin 3) (hzs : z ∈ slab k) := mkS k (fun i ↦ by
      have hi := hzs i (Set.mem_univ _); dsimp at hi; split_ifs at hi <;> linarith [hi.1])
      (fun i hik ↦ by have hi := hzs i (Set.mem_univ _); dsimp at hi
                      simp only [hik, ↓reduceIte] at hi; exact hi.2.le)
      (by have hk := hzs k (Set.mem_univ _); dsimp at hk; simp only [↓reduceIte] at hk; exact hk.2)
    have mkQ (k : Fin 3) (hQ : z ∈ Q k ((B.filter fun p ↦ p k = 0).image k.removeNth)) :
        z ∈ dominatedRegionMaxBox B ![r, r, r] := by
      obtain ⟨⟨hdom, hw0, hw1⟩, hzk⟩ := hQ
      obtain ⟨_, hwBk, _, hqz⟩ := mem_dominatedRegionMaxBox_iff.mp hdom
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hwBk; obtain ⟨hpB, hpk⟩ := Finset.mem_filter.mp hp
      have hkrm : ∀ j : Fin 2, k.removeNth ![r, r, r] j = r := fun j ↦ by
        fin_cases k <;> fin_cases j <;> rfl
      exact mem_dominatedRegionMaxBox_iff.mpr ⟨p, hpB,
        fin3_le_of_removeNth ((hrv k).symm ▸ hzk.1.le)
          fun j ↦ (hkrm j).symm ▸ hr.trans (by fin_cases j <;> [exact hw0.le; exact hw1.le]),
        fin3_le_of_removeNth (hzk.2.le.trans_eq hpk.symm) hqz⟩
    fin_cases j <;> [exact mkS 0 (fun i ↦ (hz i (Set.mem_univ _)).1.le)
      (fun i _ ↦ (hz i (Set.mem_univ _)).2.le) ((hz 0 (Set.mem_univ _)).2.le.trans (hM0 0));
      exact mkSl 0 hz; exact mkSl 1 hz; exact mkSl 2 hz;
      exact mkQ 1 (hr1 ▸ hz); exact mkQ 2 (hr2 ▸ hz); exact mkQ 0 (hr0 ▸ hz)]
  let oct : Fin 7 → Fin 3 → Bool := ![![false, false, false], ![true, false, false],
    ![false, true, false], ![false, false, true], ![true, false, true],
    ![true, true, false], ![false, true, true]]
  have hoct : ∀ j z, z ∈ sec j → ∀ k, if oct j k then 0 < z k else z k < 0 := fun j z hz k ↦ by
    have hs {m} (h : z ∈ slab m) : if decide (k = m) then 0 < z k else z k < 0 := by
      have hk := h k (Set.mem_univ _); split_ifs <;> simp_all
    have hq {m} {Bk : Finset (Fin 2 → ℝ)} (h : z ∈ Q m Bk) :
        if decide (k ≠ m) then 0 < z k else z k < 0 := by
      obtain ⟨⟨_, w0, w1⟩, _⟩ := h
      fin_cases m <;> fin_cases k <;> simp_all [Fin.removeNth, Fin.succAbove]
    fin_cases j <;> fin_cases k <;> first
      | exact (hz _ (Set.mem_univ _)).2 | simpa [oct] using hs hz | simpa [oct] using hq hz
  have hdisj : Pairwise fun i j : Fin 7 ↦ Disjoint (sec i) (sec j) := fun i j hij ↦
    Set.disjoint_left.mpr fun z hi hj ↦ hij ((by decide : Function.Injective oct) (funext fun k ↦ by
      have a := hoct i z hi k; have b := hoct j z hj k
      cases h1 : oct i k <;> cases h2 : oct j k <;> simp_all <;> linarith))
  have hcover : dominatedRegionMaxBox B ![r, r, r] ⊆
      (⋃ j, sec j) ∪ (⋃ i : Fin 3, {z | z i = r} ∪ {z | z i = 0}) := fun z hz ↦ by
    by_cases hzN : z ∈ ⋃ i : Fin 3, {z | z i = r} ∪ {z | z i = 0}; · exact Or.inr hzN
    refine Or.inl (Set.mem_iUnion.mpr ?_)
    obtain ⟨p, hpB, hrz, hzp⟩ := mem_dominatedRegionMaxBox_iff.mp hz
    have hrlt : ∀ i : Fin 3, r < z i := fun i ↦ lt_of_le_of_ne ((hrv i).symm ▸ hrz i)
      fun hi ↦ hzN (Set.mem_iUnion.mpr ⟨i, Or.inl hi.symm⟩)
    have hne_0 : ∀ i : Fin 3, z i ≠ 0 := fun i hi ↦ hzN (Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩)
    have hpF := typeV_coords (hB hpB)
    have mkSl (m : Fin 3) (hp : 0 < z m) (ho : ∀ i, i ≠ m → z i < 0) : z ∈ slab m := fun i _ ↦ by
      dsimp [slab]; split_ifs with him
      · rw [him]; exact ⟨hp, (hzp m).trans (Finset.le_sup' (· m) hpB)⟩
      · exact ⟨hrlt i, ho i him⟩
    have mkQ (k : Fin 3) {g : (Fin 3 → ℝ) → Fin 2 → ℝ} (hg : g = k.removeNth)
        (hzk : z k < 0) (hp0 : 0 < z (k.succAbove 0)) (hp1 : 0 < z (k.succAbove 1)) :
        z ∈ Q k ((B.filter fun q ↦ q k = 0).image g) := by
      subst hg
      have hpos : ∀ j : Fin 2, 0 < z (k.succAbove j) := fun j ↦ by fin_cases j <;> assumption
      have hpk : p k = 0 := by
        have h0 := hpos 0; have h1 := hpos 1
        fin_cases k <;> dsimp [Fin.succAbove] at h0 h1 <;>
          rcases hpF.2.2.2.2 with h | h | h <;> first | exact h | linarith [hzp 0, hzp 1, hzp 2]
      exact ⟨⟨mem_dominatedRegionMaxBox_iff.mpr ⟨k.removeNth p, Finset.mem_image.mpr ⟨p,
        Finset.mem_filter.mpr ⟨hpB, hpk⟩, rfl⟩, fun j ↦ (show (0 : ℝ) = ![0, 0] j by
          fin_cases j <;> rfl) ▸ (hpos j).le, fun j ↦ hzp (k.succAbove j)⟩, hpos 0, hpos 1⟩,
        hrlt k, hzk⟩
    rcases lt_or_gt_of_ne (hne_0 0) with hz0 | hz0 <;>
      rcases lt_or_gt_of_ne (hne_0 1) with hz1 | hz1 <;>
      rcases lt_or_gt_of_ne (hne_0 2) with hz2 | hz2
    · exact ⟨0, fun i _ ↦ ⟨hrlt i, by fin_cases i <;> assumption⟩⟩
    · exact ⟨3, mkSl 2 hz2 fun i hi ↦ by fin_cases i <;> first | assumption | exact absurd rfl hi⟩
    · exact ⟨2, mkSl 1 hz1 fun i hi ↦ by fin_cases i <;> first | assumption | exact absurd rfl hi⟩
    · exact ⟨6, mkQ 0 hr0 hz0 hz1 hz2⟩
    · exact ⟨1, mkSl 0 hz0 fun i hi ↦ by fin_cases i <;> first | assumption | exact absurd rfl hi⟩
    · exact ⟨4, mkQ 1 hr1 hz1 hz0 hz2⟩
    · exact ⟨5, mkQ 2 hr2 hz2 hz0 hz1⟩
    · exfalso; rcases hpF.2.2.2.2 with h | h | h <;> linarith [hzp 0, hzp 1, hzp 2]
  have hvol_eq := vol_eq_sdiff_null (Set.iUnion_subset hsec_sub) hcover
    (MeasureTheory.measure_iUnion_null fun i ↦ MeasureTheory.measure_union_null
      (vol_null_hyperplane i r) (vol_null_hyperplane i 0))
  have hmeas : ∀ j : Fin 7, MeasurableSet (sec j) := fun j ↦ by
    fin_cases j <;> first | exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo |
      exact (typeV_slab_mv _ hr (hM0 _)).1 | exact (typeV_Q_mv _ _ hr).1
  have hfin : ∀ j : Fin 7, MeasureTheory.volume (sec j) ≠ ⊤ := fun j ↦ ne_top_of_le_ne_top
    (volume_dominatedRegionMaxBox_lt_top B ![r, r, r]).ne (MeasureTheory.measure_mono (hsec_sub j))
  rw [hvMax_eq_volume_box, MeasureTheory.measureReal_def, hvol_eq, ← MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_iUnion_fintype hdisj hmeas hfin, Fin.sum_univ_seven]
  have hbox0 : MeasureTheory.volume.real (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo r 0) =
      (-r) ^ 3 := by
    change (MeasureTheory.Measure.pi (fun _ : Fin 3 ↦ MeasureTheory.volume) _).toReal = _
    rw [MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_three, Real.volume_Ioo,
      zero_sub, ENNReal.toReal_ofReal (neg_nonneg.mpr hr)]; ring
  dsimp [sec]; rw [hbox0, (typeV_slab_mv 0 hr (hM0 0)).2, (typeV_slab_mv 1 hr (hM0 1)).2,
    (typeV_slab_mv 2 hr (hM0 2)).2, (typeV_Q_mv 1 B_e1 hr).2,
    (typeV_Q_mv 2 B_e2 hr).2, (typeV_Q_mv 0 B_e3 hr).2]; ring

end TypeVDecomposition

end Papers.arxiv_2104_09736
