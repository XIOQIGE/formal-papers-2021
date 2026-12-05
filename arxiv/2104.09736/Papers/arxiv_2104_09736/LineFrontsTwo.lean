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

public import Papers.arxiv_2104_09736.LinearFront2D
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Line Pareto Fronts (Types III and IV)

Formalizes Sections 3.1–3.2 of Shang et al. (`arXiv:2104.09736v1`): Type III optimal
$\mu$-distributions and uniqueness (`theorem4-1`, `journal_version.tex:312-384`) and Type IV
non-optimality of uniform $\mu$-distributions (`theorem4-2`, `journal_version.tex:394-442`).
-/

public section

namespace Papers.arxiv_2104_09736

private lemma sub_one_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
private lemma fin_div_inj {m : ℕ} {d : ℝ} (hd : d ≠ 0) :
    Function.Injective fun i : Fin m ↦ (i : ℝ) / d :=
  fun _ _ h ↦ Fin.ext (by exact_mod_cast (div_left_inj₀ hd).mp h)
private lemma card_image_fin_div {m : ℕ} {d : ℝ} (hd : d ≠ 0) (f : Fin m → Fin 3 → ℝ)
    (hf : ∀ i : Fin m, f i 0 = (i : ℝ) / d) : (Finset.univ.image f).card = m :=
  (Finset.card_image_of_injective _ fun i j h ↦
    fin_div_inj hd (by dsimp; rw [← hf i, ← hf j, h])).trans (by simp)
private lemma fin_pos_of_mem {m : ℕ} (k : Fin m) : (0 : ℝ) < m :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by subst h; exact k.elim0)
private lemma fin_le_sub_one {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : (i : ℝ) ≤ (m : ℝ) - 1 := by
  simpa [Nat.cast_sub hm] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_sub_one_of_lt i.isLt)
private lemma fin_sub_one_cast' {n : ℕ} (hn : 1 ≤ n) :
    ((⟨n - 1, by omega⟩ : Fin n) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
private lemma fin2_le {a b : Fin 2 → ℝ} (h0 : a 0 ≤ b 0) (h1 : a 1 ≤ b 1) : a ≤ b :=
  fun i ↦ by fin_cases i <;> [exact h0; exact h1]
private lemma fin3_le {a b : Fin 3 → ℝ} (h0 : a 0 ≤ b 0) (h1 : a 1 ≤ b 1) (h2 : a 2 ≤ b 2) :
    a ≤ b := fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
private lemma fin3_ext {a b : Fin 3 → ℝ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
private lemma volume_null_hyperplane (i : Fin 3) (c : ℝ) :
    MeasureTheory.volume {z : Fin 3 → ℝ | z i = c} = 0 := by
  rw [show {z : Fin 3 → ℝ | z i = c} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i)
      ⁻¹' ({c} ×ˢ Set.univ) by ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv],
    (MeasureTheory.volume_preserving_piFinSuccAbove _ i).measure_preimage
      ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_singleton, zero_mul]

/-! ### Section 3.1: Type III two-line Pareto front (`theorem4-1`) -/

section TypeIII

/-- Uniform `μ₁ + μ₂` configuration on `typeIIIParetoFront`: `μ₁` points on `f₂ = 0`
(including `(1, 0, 0)`) and `μ₂` points on `f₃ = 0` (excluding `(1, 0, 0)`). -/
@[expose] noncomputable def typeIIISet (μ₁ μ₂ : ℕ) : Finset (Fin 3 → ℝ) :=
  let := Classical.decEq (Fin 3 → ℝ)
  (Finset.univ.image fun i : Fin μ₁ ↦ ![(i : ℝ) / (μ₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ₁ - 1 : ℝ)]) ∪
  (Finset.univ.image fun k : Fin μ₂ ↦ ![(k : ℝ) / (μ₂ : ℝ), 1 - (k : ℝ) / (μ₂ : ℝ), 0])
theorem typeIIISet_def (μ₁ μ₂ : ℕ) : typeIIISet μ₁ μ₂ = (let := Classical.decEq (Fin 3 → ℝ);
    (Finset.univ.image fun i : Fin μ₁ ↦ ![(i : ℝ) / (μ₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ₁ - 1 : ℝ)]) ∪
    (Finset.univ.image fun k : Fin μ₂ ↦ ![(k : ℝ) / (μ₂ : ℝ), 1 - (k : ℝ) / (μ₂ : ℝ), 0])) := rfl
@[simp, grind =] theorem mem_typeIIISet_iff {μ₁ μ₂ : ℕ} {p : Fin 3 → ℝ} : p ∈ typeIIISet μ₁ μ₂ ↔
    (∃ i : Fin μ₁, p = ![(i : ℝ) / (μ₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ₁ - 1 : ℝ)]) ∨
    (∃ k : Fin μ₂, p = ![(k : ℝ) / (μ₂ : ℝ), 1 - (k : ℝ) / (μ₂ : ℝ), 0]) := by
  classical
  simp [typeIIISet_def, eq_comm]

/-- For `2 ≤ μ₁`, every point of `typeIIISet μ₁ μ₂` lies on `typeIIIParetoFront`. -/
theorem typeIIISet_subset {μ₁ μ₂ : ℕ} (hμ₁ : 2 ≤ μ₁) :
    (typeIIISet μ₁ μ₂ : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront := fun _ hp ↦ by
  rcases mem_typeIIISet_iff.mp (Finset.mem_coe.mp hp) with ⟨i, rfl⟩ | ⟨k, rfl⟩
  · have hd := sub_one_pos hμ₁
    exact mem_typeIIIParetoFront_iff.mpr <| Or.inl ⟨div_nonneg (Nat.cast_nonneg _) hd.le,
      by dsimp; linarith [(div_le_one hd).mpr (fin_le_sub_one (by omega) i)], rfl, by dsimp; ring⟩
  · have hm := fin_pos_of_mem k
    exact mem_typeIIIParetoFront_iff.mpr <| Or.inr ⟨div_nonneg (Nat.cast_nonneg _) hm.le,
      by dsimp; linarith [(div_le_one hm).mpr ((Nat.cast_le (α := ℝ)).mpr k.isLt.le)],
      rfl, by dsimp; ring⟩

private lemma typeIIISet_parts_disjoint (μ₁ μ₂ : ℕ) :
    Disjoint (Finset.univ.image fun i : Fin μ₁ ↦
      ![(i : ℝ) / (μ₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ₁ - 1 : ℝ)])
      (Finset.univ.image fun k : Fin μ₂ ↦ ![(k : ℝ) / (μ₂ : ℝ), 1 - (k : ℝ) / (μ₂ : ℝ), 0]) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, hi⟩ := Finset.mem_image.mp h1; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
    have h0 := congrFun (hi.trans hk.symm) 1; dsimp at h0
    linarith [(div_lt_one (fin_pos_of_mem k)).mpr (Nat.cast_lt.mpr k.isLt)]

/-- Cardinality of `typeIIISet μ₁ μ₂` is `μ₁ + μ₂` whenever `2 ≤ μ₁`. -/
theorem card_typeIIISet {μ₁ μ₂ : ℕ} (hμ₁ : 2 ≤ μ₁) : (typeIIISet μ₁ μ₂).card = μ₁ + μ₂ := by
  classical
  have hc1 := card_image_fin_div (sub_one_pos hμ₁).ne'
    (fun i : Fin μ₁ ↦ ![(i : ℝ) / (μ₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ₁ - 1 : ℝ)]) fun _ ↦ rfl
  have hc2 : (Finset.univ.image fun k : Fin μ₂ ↦
      ![(k : ℝ) / (μ₂ : ℝ), 1 - (k : ℝ) / (μ₂ : ℝ), 0]).card = μ₂ := by
    by_cases h : μ₂ = 0; · subst h; simp
    · exact card_image_fin_div (Nat.cast_ne_zero.mpr h) _ fun _ ↦ rfl
  rw [typeIIISet_def]; convert (Finset.card_union_of_disjoint
    (typeIIISet_parts_disjoint μ₁ μ₂)).trans (congrArg₂ (· + ·) hc1 hc2)

private lemma typeIIISet_filter_f2_zero {μ₁ μ₂ : ℕ} :
    (typeIIISet μ₁ μ₂).filter (fun p ↦ p 1 = 0) = Finset.univ.image fun i : Fin μ₁ ↦
      ![(i : ℝ) / (μ₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ₁ - 1 : ℝ)] := by
  ext p; simp only [Finset.mem_filter, mem_typeIIISet_iff, Finset.mem_image, Finset.mem_univ,
    true_and]; refine ⟨fun ⟨h, hp1⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨Or.inl ⟨i, hi.symm⟩, by rw [← hi]; rfl⟩⟩
  rcases h with ⟨i, rfl⟩ | ⟨k, rfl⟩; · exact ⟨i, rfl⟩
  · dsimp at hp1; linarith [(div_lt_one (fin_pos_of_mem k)).mpr (Nat.cast_lt.mpr k.isLt)]

private lemma typeIIISet_filter_f3_zero_card {μ₁ μ₂ : ℕ} (hμ₁ : 2 ≤ μ₁) :
    ((typeIIISet μ₁ μ₂).filter fun p ↦ p 2 = 0).card = μ₂ + 1 := by
  classical
  let S₂ := Finset.univ.image fun k : Fin μ₂ ↦ ![(k : ℝ) / (μ₂ : ℝ), 1 - (k : ℝ) / (μ₂ : ℝ), 0]
  have hd := sub_one_pos hμ₁
  have heq : (typeIIISet μ₁ μ₂).filter (fun p ↦ p 2 = 0) = insert ![1, 0, 0] S₂ := by
    ext p; simp only [Finset.mem_filter, mem_typeIIISet_iff, Finset.mem_insert, S₂,
      Finset.mem_image, Finset.mem_univ, true_and]; refine ⟨fun ⟨h, hp2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨i, rfl⟩ | ⟨k, rfl⟩
      · left; dsimp at hp2; ext j
        fin_cases j <;> simp [show (i : ℝ) / ((μ₁ : ℝ) - 1) = 1 by linarith]
      · exact Or.inr ⟨k, rfl⟩
    · rcases h with rfl | ⟨k, rfl⟩
      · refine ⟨Or.inl ⟨⟨μ₁ - 1, by omega⟩, by ext j; fin_cases j <;>
          simp [fin_sub_one_cast' (by omega : 1 ≤ μ₁), div_self hd.ne']⟩, rfl⟩
      · exact ⟨Or.inr ⟨k, rfl⟩, rfl⟩
  have hnot : (![1, 0, 0] : Fin 3 → ℝ) ∉ S₂ := fun hm ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    linarith [(div_lt_one (fin_pos_of_mem k)).mpr (Nat.cast_lt.mpr k.isLt),
      show (k : ℝ) / (μ₂ : ℝ) = 1 by simpa using congrFun hk 0]
  rw [heq, Finset.card_insert_of_notMem hnot]
  by_cases h : μ₂ = 0; · subst h; simp [S₂]
  · rw [card_image_fin_div (Nat.cast_ne_zero.mpr h) _ fun _ ↦ rfl]

/-- Coordinate swap `f₂ ↔ f₃` on `Fin 3 → ℝ`, sending `(f₁, f₂, f₃)` to `(f₁, f₃, f₂)`. -/
@[expose] def swap23 (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 0, p 2, p 1]
theorem swap23_def (p : Fin 3 → ℝ) : swap23 p = ![p 0, p 2, p 1] := rfl
@[simp] theorem swap23_apply_zero (p : Fin 3 → ℝ) : swap23 p 0 = p 0 := rfl
@[simp] theorem swap23_apply_one (p : Fin 3 → ℝ) : swap23 p 1 = p 2 := rfl
@[simp] theorem swap23_apply_two (p : Fin 3 → ℝ) : swap23 p 2 = p 1 := rfl
theorem swap23_involutive : Function.Involutive swap23 := fun _ ↦ fin3_ext rfl rfl rfl
theorem swap23_injective : Function.Injective swap23 := swap23_involutive.injective
private lemma mem_image_swap23 {B : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} :
    p ∈ B.image swap23 ↔ swap23 p ∈ B := by
  classical
  exact ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨q, hq, rfl⟩; simpa [swap23_involutive q],
    fun h ↦ Finset.mem_image.mpr ⟨swap23 p, h, swap23_involutive p⟩⟩

/-- `typeIIIParetoFront` is invariant under `swap23`. -/
theorem swap23_mem_typeIIIParetoFront_iff {p : Fin 3 → ℝ} :
    swap23 p ∈ typeIIIParetoFront ↔ p ∈ typeIIIParetoFront := by
  simp only [mem_typeIIIParetoFront_iff, swap23_apply_zero, swap23_apply_one, swap23_apply_two]
  tauto

/-- `hvMax · ![r, r, r]` is invariant under `swap23`. -/
theorem hvMax_image_swap23 [DecidableEq (Fin 3 → ℝ)] (B : Finset (Fin 3 → ℝ)) (r : ℝ) :
    hvMax (B.image swap23) ![r, r, r] = hvMax B ![r, r, r] := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 1 2)
  have he : ∀ z : Fin 3 → ℝ, e z = swap23 z := fun z ↦ funext fun i ↦ by
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; fin_cases i <;> rfl
  have hpre : dominatedRegionMaxBox (B.image swap23) ![r, r, r] =
      e ⁻¹' dominatedRegionMaxBox B ![r, r, r] := by
    ext z; simp only [mem_dominatedRegionMaxBox_iff, Set.mem_preimage, Finset.mem_image, he]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hrz, hzq⟩ ↦ ⟨a, ha, fin3_le (hrz 0) (hrz 2) (hrz 1),
        fin3_le (hzq 0) (hzq 2) (hzq 1)⟩, fun ⟨a, ha, hrz, hza⟩ ↦ ⟨swap23 a, ⟨a, ha, rfl⟩,
        fin3_le (hrz 0) (hrz 2) (hrz 1), fin3_le (hza 0) (hza 2) (hza 1)⟩⟩
  rw [hvMax_eq_volume_box, hvMax_eq_volume_box, hpre, MeasureTheory.measureReal_def,
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ)
      (Equiv.swap 1 2)).measure_preimage
      (measurableSet_dominatedRegionMaxBox B ![r, r, r]).nullMeasurableSet,
    ← MeasureTheory.measureReal_def]

private lemma swap23_typeIIISet_eq {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (typeIIISet k₁ k₂).image swap23 = typeIIISet (k₂ + 1) (k₁ - 1) := by
  classical
  have hd1 := (sub_one_pos hk₁).ne'; have hk2n : (k₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk₂).ne'
  have hk1s : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ k₁)]
  ext p; simp only [mem_image_swap23, mem_typeIIISet_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · have hp : p = ![(i : ℝ) / ((k₁ : ℝ) - 1), 1 - (i : ℝ) / ((k₁ : ℝ) - 1), 0] := by
        rw [← swap23_involutive p, hi]; ext m; fin_cases m <;> rfl
      by_cases hi1 : i.val = k₁ - 1
      · refine Or.inl ⟨⟨k₂, by omega⟩, hp.trans ?_⟩
        ext m; fin_cases m <;> simp [(by rw [← hk1s]; exact_mod_cast hi1 : (i : ℝ) = k₁ - 1),
          div_self hd1, div_self hk2n]
      · exact Or.inr ⟨⟨i.val, by omega⟩, hp.trans (by ext m; fin_cases m <;> simp [hk1s])⟩
    · refine Or.inl ⟨⟨j.val, by omega⟩, ?_⟩
      rw [← swap23_involutive p, hj]; ext m; fin_cases m <;> simp [swap23]
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · by_cases hi : i.val = k₂
      · refine Or.inl ⟨⟨k₁ - 1, by omega⟩, ?_⟩
        ext m; fin_cases m <;>
          simp [swap23, (by exact_mod_cast hi : (i : ℝ) = k₂), hk1s, div_self hd1, div_self hk2n]
      · exact Or.inr ⟨⟨i.val, by omega⟩, by ext m; fin_cases m <;> simp [swap23]⟩
    · exact Or.inl ⟨⟨j.val, by omega⟩, by ext m; fin_cases m <;> simp [swap23, hk1s]⟩

private lemma swap23_image_eq_of_eq {B D : Finset (Fin 3 → ℝ)}
    {inst1 : DecidableEq (Fin 3 → ℝ)} [DecidableEq (Fin 3 → ℝ)]
    (h : D = @Finset.image _ _ inst1 swap23 B) : B = Finset.image swap23 D := by
  ext p; simp only [Finset.mem_image]
  exact ⟨fun hp ↦ ⟨swap23 p, by rw [h, @Finset.mem_image _ _ inst1]; exact ⟨p, hp, rfl⟩,
      swap23_involutive p⟩,
    fun ⟨q, hq, hqp⟩ ↦ by rw [h, @Finset.mem_image _ _ inst1] at hq; obtain ⟨b, hb, rfl⟩ := hq
                          rw [swap23_involutive] at hqp; exact hqp ▸ hb⟩

private lemma typeIII_f2_zero_of_sdiff {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront) {q : Fin 3 → ℝ}
    (hq : q ∈ B \ B.filter fun p ↦ p 1 = 0) : 0 ≤ q 0 ∧ 0 < q 1 ∧ q 2 = 0 := by
  have hm := Finset.mem_sdiff.mp hq
  have hq1 : q 1 ≠ 0 := fun h ↦ hm.2 (Finset.mem_filter.mpr ⟨hm.1, h⟩)
  rcases mem_typeIIIParetoFront_iff.mp (hB hm.1) with h | h
  · exact absurd h.2.2.1 hq1
  · exact ⟨h.1, lt_of_le_of_ne h.2.1 hq1.symm, h.2.2.1⟩

/-- Slice decomposition on `typeIIIParetoFront`: if `B₁ = B.filter (· 1 = 0)` is nonempty and its
maximum `f₁`-coordinate dominates every point in `B₂ = B \ B₁`, then `hvMax B ![r, r, r]`
(`r ≤ 0`) splits along `f₂ = 0` into `(-r)` times two 2D linear-front hypervolumes. -/
theorem typeIII_hvMax_slice_eq {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront) {r : ℝ} (hr : r ≤ 0)
    (_hB₁ : (B.filter fun p ↦ p 1 = 0).Nonempty)
    (hmax : ∃ pStar ∈ B.filter fun p ↦ p 1 = 0,
      ∀ q ∈ B \ B.filter fun p ↦ p 1 = 0, q 0 ≤ pStar 0) :
    let B₁ := B.filter fun p ↦ p 1 = 0; let B₂ := B \ B₁
    hvMax B ![r, r, r] = (-r) * hvMax (B₁.image fun p ↦ ![p 0, p 2]) ![r, r] +
      (-r) * hvMax (B₂.image fun p ↦ ![p 0, p 1]) ![r, 0] := by
  classical
  dsimp only; set B₁ := B.filter fun p ↦ p 1 = 0; set B₂ := B \ B₁
  let P₁ := B₁.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]; let P₂ := B₂.image fun p ↦ ![p 0, p 1]
  have hB₁_p : ∀ p ∈ B₁, 0 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 1 = 0 := fun p hp ↦ by
    rcases mem_typeIIIParetoFront_iff.mp (hB (Finset.mem_filter.mp hp).1) with h | h
    · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · exact ⟨h.1, by linarith [h.2.2.1], (Finset.mem_filter.mp hp).2⟩
  let S₁ : Set (Fin 3 → ℝ) :=
    {z | (1 : Fin 3).removeNth z ∈ dominatedRegionMaxBox P₁ ![r, r] ∧ z 1 ∈ Set.Icc r 0}
  let S₂ : Set (Fin 3 → ℝ) :=
    {z | (2 : Fin 3).removeNth z ∈ dominatedRegionMaxBox P₂ ![r, 0] ∧ z 2 ∈ Set.Icc r 0}
  obtain ⟨pStar, hpStar, hpMax⟩ := hmax; have hpStar_p := hB₁_p pStar hpStar
  have hDeq : dominatedRegionMaxBox B ![r, r, r] = S₁ ∪ S₂ := by
    ext z; simp only [mem_dominatedRegionMaxBox_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_Icc, S₁, S₂, P₁, P₂, Finset.mem_image]; constructor
    · rintro ⟨a, haB, hrz, hza⟩; by_cases ha1 : a ∈ B₁
      · exact Or.inl ⟨⟨![a 0, a 2], ⟨a, ha1, rfl⟩, fin2_le (hrz 0) (hrz 2),
          fin2_le (hza 0) (hza 2)⟩, hrz 1, (hB₁_p a ha1).2.2 ▸ hza 1⟩
      · have ha2 : a ∈ B₂ := Finset.mem_sdiff.mpr ⟨haB, ha1⟩; by_cases hz1 : 0 ≤ z 1
        · exact Or.inr ⟨⟨![a 0, a 1], ⟨a, ha2, rfl⟩, fin2_le (hrz 0) hz1,
            fin2_le (hza 0) (hza 1)⟩, hrz 2, (typeIII_f2_zero_of_sdiff hB ha2).2.2 ▸ hza 2⟩
        · exact Or.inl ⟨⟨![pStar 0, pStar 2], ⟨pStar, hpStar, rfl⟩, fin2_le (hrz 0) (hrz 2),
            fin2_le ((hza 0).trans (hpMax a ha2)) (((hza 2).trans
              (le_of_eq (typeIII_f2_zero_of_sdiff hB ha2).2.2)).trans hpStar_p.2.1)⟩,
            hrz 1, (not_le.mp hz1).le⟩
    · rintro (⟨⟨_, ⟨p, hp, rfl⟩, hrq, hqz⟩, hz1l, hz1r⟩ |
        ⟨⟨_, ⟨q, hq, rfl⟩, hrq, hqz⟩, hz2l, hz2r⟩)
      · exact ⟨p, (Finset.mem_filter.mp hp).1, fin3_le (hrq 0) hz1l (hrq 1),
          fin3_le (hqz 0) ((hB₁_p p hp).2.2.symm ▸ hz1r) (hqz 1)⟩
      · exact ⟨q, (Finset.mem_sdiff.mp hq).1, fin3_le (hrq 0) (hr.trans (hrq 1)) hz2l,
          fin3_le (hqz 0) (hqz 1) ((typeIII_f2_zero_of_sdiff hB hq).2.2.symm ▸ hz2r)⟩
  have hS_inter : S₁ ∩ S₂ ⊆ {z : Fin 3 → ℝ | z 1 = 0} := fun z ⟨hz1, hz2⟩ ↦ by
    have h0 := (mem_dominatedRegionMaxBox_iff.mp hz2.1).choose_spec.2.1 1
    dsimp [Fin.removeNth, Fin.succAbove] at h0; exact le_antisymm hz1.2.2 h0
  have hmeas2 : MeasurableSet S₂ := by
    rw [show S₂ = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2) ⁻¹'
        (Set.Icc r 0 ×ˢ dominatedRegionMaxBox P₂ ![r, 0]) by
      ext z; simp [S₂, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, and_comm]]
    exact (measurableSet_Icc.prod (measurableSet_dominatedRegionMaxBox P₂ ![r, 0])).preimage
      (MeasurableEquiv.measurable _)
  have hfin : ∀ T ⊆ dominatedRegionMaxBox B ![r, r, r], MeasureTheory.volume T ≠ ⊤ := fun _ hT ↦
    ne_top_of_le_ne_top (volume_dominatedRegionMaxBox_lt_top B ![r, r, r]).ne
      (MeasureTheory.measure_mono hT)
  have hvol : MeasureTheory.volume (S₁ ∪ S₂) = MeasureTheory.volume S₁ + MeasureTheory.volume S₂ :=
    by have hadd := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) S₁ hmeas2
       rwa [MeasureTheory.measure_mono_null hS_inter (volume_null_hyperplane 1 0), add_zero] at hadd
  rw [hvMax_eq_volume_box, hDeq, MeasureTheory.measureReal_def, hvol, ENNReal.toReal_add
      (hfin _ (hDeq ▸ Set.subset_union_left)) (hfin _ (hDeq ▸ Set.subset_union_right)),
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
    volume_real_prism_piFinSuccAbove_Icc 1 r 0 hr _ (measurableSet_dominatedRegionMaxBox P₁ _),
    volume_real_prism_piFinSuccAbove_Icc 2 r 0 hr _ (measurableSet_dominatedRegionMaxBox P₂ _),
    ← hvMax_eq_volume_box, ← hvMax_eq_volume_box]; ring

/-- Any nonempty finite subset `B ⊆ typeIIIParetoFront` admits `D ∈ {B, B.image swap23}`
satisfying the slice-decomposition condition. -/
theorem typeIII_exists_swap23_slice {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront) (hne : B.Nonempty) :
    ∃ D : Finset (Fin 3 → ℝ), (D = B ∨ D = B.image swap23) ∧
      (D : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront ∧ D.card = B.card ∧
      (∀ r : ℝ, hvMax D ![r, r, r] = hvMax B ![r, r, r]) ∧
      (D.filter fun p ↦ p 1 = 0).Nonempty ∧
      ∃ pStar ∈ D.filter fun p ↦ p 1 = 0,
        ∀ q ∈ D \ D.filter fun p ↦ p 1 = 0, q 0 ≤ pStar 0 := by
  classical
  set B₁ := B.filter fun p ↦ p 1 = 0; set B₂ := B \ B₁; let C := B.image swap23
  have hC_sub : (C : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront := fun _ hp ↦
    swap23_mem_typeIIIParetoFront_iff.mp (by
      simpa [swap23_involutive] using hB (mem_image_swap23.mp (Finset.mem_coe.mp hp)))
  have hC_c : C.card = B.card := Finset.card_image_of_injective B swap23_injective
  by_cases h2e : B₂ = ∅
  · obtain ⟨p0, hp0⟩ := hne; have hp0' : p0 ∈ B₁ := Finset.sdiff_eq_empty_iff_subset.mp h2e hp0
    exact ⟨B, Or.inl rfl, hB, rfl, fun _ ↦ rfl, ⟨p0, hp0'⟩, p0, hp0',
      fun _ hq ↦ absurd (by rwa [show B \ B₁ = B₂ from rfl, h2e] at hq) (Finset.notMem_empty _)⟩
  have h2ne : B₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2e
  by_cases h1e : B₁ = ∅
  · have hC_s2 : C \ C.filter (fun p ↦ p 1 = 0) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      fun p hp ↦ Finset.mem_filter.mpr ⟨hp, by
        have hqn : swap23 p ∉ B₁ := h1e ▸ Finset.notMem_empty _
        simpa [swap23_involutive] using
          (typeIII_f2_zero_of_sdiff hB (Finset.mem_sdiff.mpr ⟨mem_image_swap23.mp hp, hqn⟩)).2.2⟩
    obtain ⟨q0, hq0⟩ := h2ne
    have hq0' : swap23 q0 ∈ C.filter (fun p ↦ p 1 = 0) := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hq0).1,
        by simp [(typeIII_f2_zero_of_sdiff hB hq0).2.2]⟩
    exact ⟨C, Or.inr rfl, hC_sub, hC_c, hvMax_image_swap23 B, ⟨_, hq0'⟩,
      _, hq0', fun _ hq ↦ absurd (hC_s2 ▸ hq) (Finset.notMem_empty _)⟩
  have h1ne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1e
  let B'₁ := B.filter fun p ↦ p 2 = 0
  have hB₂_sub : B₂ ⊆ B'₁ := fun q hq ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, (typeIII_f2_zero_of_sdiff hB hq).2.2⟩
  obtain ⟨pStar, hpStar, hpMax⟩ := B₁.exists_max_image (· 0) h1ne
  obtain ⟨qStar, hqStar, hqMax⟩ := B'₁.exists_max_image (· 0) (h2ne.mono hB₂_sub)
  rcases le_total (qStar 0) (pStar 0) with hle | hle
  · exact ⟨B, Or.inl rfl, hB, rfl, fun _ ↦ rfl, h1ne, pStar, hpStar,
      fun q hq ↦ (hqMax q (hB₂_sub hq)).trans hle⟩
  · have hqStar_C : swap23 qStar ∈ C.filter fun p ↦ p 1 = 0 := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hqStar).1,
        by simpa using (Finset.mem_filter.mp hqStar).2⟩
    refine ⟨C, Or.inr rfl, hC_sub, hC_c, hvMax_image_swap23 B, ⟨_, hqStar_C⟩,
      _, hqStar_C, fun q hq ↦ ?_⟩
    obtain ⟨hqC, hqn⟩ := Finset.mem_sdiff.mp hq; have hq'B := mem_image_swap23.mp hqC
    have hq'1 : swap23 q ∈ B₁ := by
      rcases mem_typeIIIParetoFront_iff.mp (hB hq'B) with h | h
      · exact Finset.mem_filter.mpr ⟨hq'B, h.2.2.1⟩
      · exact absurd h.2.2.1 (fun h0 ↦ hqn (Finset.mem_filter.mpr ⟨hqC, by simpa using h0⟩))
    simpa using (hpMax _ hq'1).trans hle

private lemma typeIII_slice_proj {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront) :
    let B₁ := B.filter fun p ↦ p 1 = 0; let B₂ := B \ B₁
    let P₁ := B₁.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]; let P₂ := B₂.image fun p ↦ ![p 0, p 1]
    (P₁ : Set (Fin 2 → ℝ)) ⊆ linearFront2D ∧ P₁.card = B₁.card ∧
      (P₂ : Set (Fin 2 → ℝ)) ⊆ linearFront2D ∧ P₂.card = B₂.card := by
  classical
  dsimp only; set B₁ := B.filter fun p ↦ p 1 = 0; set B₂ := B \ B₁
  refine ⟨fun _ hq ↦ ?_, Finset.card_image_of_injOn (fun _ hp _ hq hpq ↦ fin3_ext (congrFun hpq 0)
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) (congrFun hpq 1)),
    fun _ hq ↦ ?_, Finset.card_image_of_injOn (fun p hp q hq hpq ↦ fin3_ext (congrFun hpq 0)
      (congrFun hpq 1) ((typeIII_f2_zero_of_sdiff hB hp).2.2.trans
        (typeIII_f2_zero_of_sdiff hB hq).2.2.symm))⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    rcases mem_typeIIIParetoFront_iff.mp (hB (Finset.mem_filter.mp hp).1) with h | h
    · exact mem_linearFront2D_iff.mpr ⟨h.1, h.2.1, h.2.2.2⟩
    · exact mem_linearFront2D_iff.mpr ⟨h.1, by dsimp; linarith [h.2.2.1],
        by dsimp; linarith [h.2.2.1, h.2.2.2, (Finset.mem_filter.mp hp).2]⟩
  · obtain ⟨q, hqm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hq' := typeIII_f2_zero_of_sdiff hB hqm
    exact mem_linearFront2D_iff.mpr ⟨hq'.1, hq'.2.1.le, ((mem_typeIIIParetoFront_iff.mp
      (hB (Finset.mem_sdiff.mp hqm).1)).resolve_left (fun h ↦ absurd h.2.2.1 hq'.2.1.ne')).2.2.2⟩

private lemma typeIII_p2_le {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (y : Fin m₂ → ℝ) (hy_m : Monotone y)
    (hy_mem : ∀ j, 0 ≤ y j ∧ y j ≤ 1) {r : ℝ} (hr : r ≤ 0) :
    2 * hvMax (Finset.univ.image fun j : Fin m₂ ↦ ![y j, 1 - y j]) ![r, 0] ≤
      (1 - r) ^ 2 - (y ⟨0, hm₂⟩ - r) ^ 2 - (1 - y ⟨0, hm₂⟩) ^ 2 / (m₂ : ℝ) := by
  rcases eq_or_lt_of_le hm₂ with rfl | hm₂2
  · have himg : (Finset.univ.image fun j : Fin 1 ↦ ![y j, 1 - y j]) = {![y 0, 1 - y 0]} := by
      ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [himg, hvMax_singleton_of_le (fun i ↦ by
      fin_cases i <;> dsimp <;> linarith [(hy_mem 0).1, (hy_mem 0).2]), Fin.prod_univ_two]
    dsimp; exact le_of_eq (by ring)
  · have hb := hvMax_linearFront2D_le_endpoints hm₂2 y hy_m hy_mem hr le_rfl
    simp only [sub_zero] at hb
    have hm_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂; have hm1_pos := sub_one_pos hm₂2
    let w := y ⟨0, hm₂⟩; let yl := y ⟨m₂ - 1, by omega⟩
    have hcs : (1 - w) ^ 2 / (m₂ : ℝ) ≤ (1 - yl) ^ 2 + (yl - w) ^ 2 / ((m₂ : ℝ) - 1) := by
      rw [← sub_nonneg, show (1 - yl) ^ 2 + (yl - w) ^ 2 / ((m₂ : ℝ) - 1) -
          (1 - w) ^ 2 / (m₂ : ℝ) = ((1 - yl) * ((m₂ : ℝ) - 1) - (yl - w)) ^ 2 /
          ((m₂ : ℝ) * ((m₂ : ℝ) - 1)) by field_simp [hm_pos.ne', hm1_pos.ne']; ring]; positivity
    linarith

private lemma typeIII_unif_eq_brockhoff {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {r : ℝ}
    (hr : r ≤ -1 / (k₁ - 1 : ℝ)) :
    (Finset.univ.image fun i : Fin k₁ ↦
      ![(i : ℝ) / (k₁ - 1 : ℝ), 1 - (i : ℝ) / (k₁ - 1 : ℝ)]) = brockhoffOptSet k₁ r r := by
  have hd1 := sub_one_pos hk₁
  have hr_neg : r < 0 := lt_of_le_of_lt hr (div_neg_of_neg_of_pos (by norm_num) hd1)
  let U₁ := Finset.univ.image fun i : Fin k₁ ↦ ![(i : ℝ) / (k₁ - 1 : ℝ), 1 - (i : ℝ) / (k₁ - 1 : ℝ)]
  have hU1_sub : (U₁ : Set (Fin 2 → ℝ)) ⊆ linearFront2D := fun _ hq ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact mem_linearFront2D_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hd1.le,
      by dsimp; linarith [(div_le_one hd1).mpr (fin_le_sub_one (by omega) i)], by dsimp; ring⟩
  have hU1_card : U₁.card = k₁ := (Finset.card_image_of_injective _ (fun _ _ h ↦
    fin_div_inj hd1.ne' (by simpa using congrFun h 0))).trans (by simp)
  have hsub1 : (typeIUniformSet k₁ : Set (Fin 3 → ℝ)) ⊆ typeIParetoFront := fun _ hp ↦ by
    obtain ⟨i, rfl⟩ := mem_typeIUniformSet_iff.mp (Finset.mem_coe.mp hp)
    exact mem_typeIParetoFront_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hd1.le, rfl,
      by dsimp; linarith [(div_le_one hd1).mpr (fin_le_sub_one (by omega) i)], by dsimp; ring⟩
  have himg : (typeIUniformSet k₁).image (fun p : Fin 3 → ℝ ↦ ![p 0, p 2]) = U₁ := by
    ext q; simp only [Finset.mem_image, mem_typeIUniformSet_iff, U₁, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩⟩
  have h1 := typeI_hvMax_eq hsub1 hr_neg.le
  rw [(typeI_uniform_optimal hk₁ hr).2.2, himg] at h1
  exact (lemma1_brockhoff_optimal_unique hk₁ hr_neg hr_neg).2 U₁ hU1_sub hU1_card (by
    rw [(lemma1_diag_endpoints_and_hv hk₁ hr).2.2, mul_left_cancel₀ (by linarith : (-r) ≠ 0) h1])

private lemma hvMax_typeIIISet_eq {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 1 ≤ k₂) {r : ℝ}
    (hr1 : r ≤ -1 / (k₁ - 1 : ℝ)) (hr2 : r ≤ -1 / (k₂ : ℝ)) :
    hvMax (typeIIISet k₁ k₂) ![r, r, r] =
      (-r) * (1 + r * (r - 3) - 1 / (2 * (k₁ - 1 : ℝ)) - 1 / (2 * (k₂ : ℝ))) := by
  classical
  have hd1 := sub_one_pos hk₁; set A := typeIIISet k₁ k₂
  set A₁ := A.filter fun p ↦ p 1 = 0; set A₂ := A \ A₁
  have hA1 : A₁ = Finset.univ.image fun i : Fin k₁ ↦
      ![(i : ℝ) / (k₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (k₁ - 1 : ℝ)] := typeIIISet_filter_f2_zero
  have hA2 : A₂ = Finset.univ.image fun j : Fin k₂ ↦
      ![(j : ℝ) / (k₂ : ℝ), 1 - (j : ℝ) / (k₂ : ℝ), 0] := by
    rw [show A₂ = A \ A₁ from rfl, show A = typeIIISet k₁ k₂ from rfl, typeIIISet_def, hA1]
    convert Finset.union_sdiff_cancel_left (typeIIISet_parts_disjoint k₁ k₂)
  have hp1_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ A₁ := by
    rw [hA1, Finset.mem_image]; refine ⟨⟨k₁ - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext m; fin_cases m <;> simp [fin_sub_one_cast' (by omega : 1 ≤ k₁), div_self hd1.ne']
  have hslice := typeIII_hvMax_slice_eq (typeIIISet_subset hk₁)
    (hr1.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd1.le)) ⟨_, hp1_mem⟩
    ⟨![1, 0, 0], hp1_mem, fun q hq ↦ by
      rcases mem_typeIIIParetoFront_iff.mp (typeIIISet_subset hk₁ (Finset.mem_sdiff.mp hq).1) with
        h | h <;> dsimp <;> linarith [h.1, h.2.1, h.2.2.2]⟩
  have hP1 : A₁.image (fun p : Fin 3 → ℝ ↦ ![p 0, p 2]) = brockhoffOptSet k₁ r r := by
    rw [← typeIII_unif_eq_brockhoff hk₁ hr1, hA1]; ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩⟩
  have hP2 : A₂.image (fun p : Fin 3 → ℝ ↦ ![p 0, p 1]) = rightZeroOptSet k₂ := by
    rw [hA2]; ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_rightZeroOptSet_iff]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, hj.symm⟩⟩
  rw [hslice, hP1, hP2, (lemma1_diag_endpoints_and_hv hk₁ hr1).2.2,
    (linear2D_rightZero_optimal_and_hv hk₂ hr2).2.2.2.2]; ring

private lemma typeIII_odd_split_bound {k m₁ m₂ : ℕ} (hk : 2 ≤ k) (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hsum : m₁ + m₂ = 2 * k + 1) {r : ℝ} (hr : r ≤ -1 / (k : ℝ))
    (x : Fin m₁ → ℝ) (hx_m : Monotone x) (hx_mem : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (y : Fin m₂ → ℝ) (hy_m : Monotone y) (hy_mem : ∀ j, 0 ≤ y j ∧ y j ≤ 1) :
    let hvSum := hvMax (Finset.univ.image fun i : Fin m₁ ↦ ![x i, 1 - x i]) ![r, r] +
      hvMax (Finset.univ.image fun j : Fin m₂ ↦ ![y j, 1 - y j]) ![r, 0]
    hvSum ≤ 1 + r * (r - 3) - 1 / (k : ℝ) ∧
      (1 + r * (r - 3) - 1 / (k : ℝ) ≤ hvSum → m₁ = k + 1 ∧ m₂ = k) := by
  dsimp only; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr0 : r ≤ 0 := hr.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk_pos.le)
  have hb1 := hvMax_linearFront2D_le_endpoints hm₁ x hx_m hx_mem hr0 hr0
  have hb2 := typeIII_p2_le hm₂ y hy_m hy_mem hr0
  set a := m₁ - 1; have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  have hk_eq : (k : ℝ) = ((a : ℝ) + m₂) / 2 := by
    have : (a : ℝ) + m₂ = 2 * k := by exact_mod_cast (by omega : a + m₂ = 2 * k)
    linarith
  set u := x ⟨0, by omega⟩; set v := 1 - x ⟨m₁ - 1, by omega⟩; set w := y ⟨0, by omega⟩
  have hu : 0 ≤ u := (hx_mem _).1; have hv : 0 ≤ v := sub_nonneg.mpr (hx_mem _).2
  have hw : 0 ≤ w := (hy_mem _).1
  have hrk : 0 ≤ -r - 1 / (k : ℝ) := by rw [neg_div] at hr; linarith
  let Q := u ^ 2 + v ^ 2 + w ^ 2 + (u + v + w) ^ 2 / (2 * (k : ℝ)) +
    2 * (u + v + w) * (-r - 1 / (k : ℝ))
  let R := ((m₂ : ℝ) * (1 - u - v) - (a : ℝ) * (1 - w)) ^ 2 / (2 * (k : ℝ) * a * m₂)
  have hQ_nn : 0 ≤ Q := by positivity
  have hR_nn : 0 ≤ R := by positivity
  have hid : 2 * (1 + r * (r - 3) - 1 / (k : ℝ)) - (((1 - r - r) ^ 2 - (u - r) ^ 2 -
      (1 - r - x ⟨m₁ - 1, by omega⟩) ^ 2 - (x ⟨m₁ - 1, by omega⟩ - u) ^ 2 / ((m₁ : ℝ) - 1)) +
      ((1 - r) ^ 2 - (w - r) ^ 2 - (1 - w) ^ 2 / (m₂ : ℝ))) = Q + R := by
    have hma : (m₁ : ℝ) - 1 = a := by simp [a, Nat.cast_sub (by omega : 1 ≤ m₁)]
    dsimp [Q, R, v]; rw [hma, hk_eq]
    field_simp [ha_pos.ne', hb_pos.ne', (by linarith : (a : ℝ) + m₂ ≠ 0)]; ring
  refine ⟨by linarith only [hb1, hb2, hid, hQ_nn, hR_nn], fun hge ↦ ?_⟩
  have hQ0 : Q = 0 := by linarith only [hb1, hb2, hid, hQ_nn, hR_nn, hge]
  have hR0 : R = 0 := by linarith only [hb1, hb2, hid, hQ_nn, hR_nn, hge]
  have hrem : 0 ≤ (u + v + w) ^ 2 / (2 * (k : ℝ)) + 2 * (u + v + w) * (-r - 1 / (k : ℝ)) := by
    positivity
  have hsq : ∀ z, z ^ 2 ≤ Q → z = 0 := fun z hz ↦
    sq_eq_zero_iff.mp (by linarith only [sq_nonneg z, hz, hQ0])
  have hu0 : u = 0 := hsq u (by dsimp [Q]; linarith only [sq_nonneg v, sq_nonneg w, hrem])
  have hv0 : v = 0 := hsq v (by dsimp [Q]; linarith only [sq_nonneg u, sq_nonneg w, hrem])
  have hw0 : w = 0 := hsq w (by dsimp [Q]; linarith only [sq_nonneg u, sq_nonneg v, hrem])
  have hsq0 : ((m₂ : ℝ) * (1 - u - v) - (a : ℝ) * (1 - w)) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hR0).resolve_right (by positivity)
  rw [hu0, hv0, hw0] at hsq0
  have hm2_eq : m₂ = a := by exact_mod_cast (by linarith [sq_eq_zero_iff.mp hsq0] : (m₂ : ℝ) = a)
  exact ⟨by omega, by omega⟩

private lemma even_gap_strict_gt (m k : ℕ) (hm : 1 ≤ m) (hmk : m + 2 ≤ k) :
    (1 / (m : ℝ) - 1 / ((k : ℝ) - 1)) ^ 2 / (1 / 2 + 1 / (m : ℝ)) <
      (1 / (m : ℝ) + 1 / ((2 * k - 1 - m : ℕ) : ℝ)) - (1 / (k : ℝ) + 1 / ((k : ℝ) - 1)) := by
  let y : ℝ := (m : ℝ) - 1; let x : ℝ := (k : ℝ) - 2 - m
  have hy : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast hm)
  have hx : 0 ≤ x := by dsimp [x]; linarith [show (m : ℝ) + 2 ≤ k by exact_mod_cast hmk]
  have h2km : ((2 * k - 1 - m : ℕ) : ℝ) = 2 * x + y + 4 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; dsimp [x, y]; ring
  rw [show (m : ℝ) = y + 1 by dsimp [y]; ring, h2km,
    show (k : ℝ) - 1 = x + y + 2 by dsimp [x, y]; ring,
    show (k : ℝ) = x + y + 3 by dsimp [x, y]; ring, lt_sub_iff_add_lt, ← sub_pos,
    show (1 / (y + 1) + 1 / (2 * x + y + 4)) - ((1 / (y + 1) - 1 / (x + y + 2)) ^ 2 /
      (1 / 2 + 1 / (y + 1)) + (1 / (x + y + 3) + 1 / (x + y + 2))) =
      (2 * x ^ 4 * y + 2 * x ^ 4 + 4 * x ^ 3 * y ^ 2 + 21 * x ^ 3 * y + 17 * x ^ 3 +
        2 * x ^ 2 * y ^ 3 + 25 * x ^ 2 * y ^ 2 + 78 * x ^ 2 * y + 55 * x ^ 2 +
        6 * x * y ^ 3 + 49 * x * y ^ 2 + 119 * x * y + 76 * x + 4 * y ^ 3 +
        28 * y ^ 2 + 60 * y + 36) /
      ((y + 1) * (y + 3) * (x + y + 2) ^ 2 * (x + y + 3) * (2 * x + y + 4)) by
      field_simp [(by linarith : 0 < y + 1).ne', (by linarith : 0 < 2 * x + y + 4).ne',
        (by linarith : 0 < x + y + 2).ne', (by linarith : 0 < x + y + 3).ne',
        (by positivity : 0 < 1 / 2 + 1 / (y + 1)).ne']; ring]
  exact div_pos (by positivity) (by positivity)

private lemma typeIII_even_split_bound {k m₁ m₂ : ℕ} (hk : 2 ≤ k) (hm₁ : 2 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hsum : m₁ + m₂ = 2 * k) {r : ℝ} (hr : r ≤ -1 / ((k : ℝ) - 1))
    (x : Fin m₁ → ℝ) (hx_m : Monotone x) (hx_mem : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (y : Fin m₂ → ℝ) (hy_m : Monotone y) (hy_mem : ∀ j, 0 ≤ y j ∧ y j ≤ 1) :
    let hvSum := hvMax (Finset.univ.image fun i : Fin m₁ ↦ ![x i, 1 - x i]) ![r, r] +
      hvMax (Finset.univ.image fun j : Fin m₂ ↦ ![y j, 1 - y j]) ![r, 0]
    let optVal := 1 + r * (r - 3) - 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) - 1))
    hvSum ≤ optVal ∧ (optVal ≤ hvSum → (m₁ = k + 1 ∧ m₂ = k - 1) ∨ (m₁ = k ∧ m₂ = k)) := by
  dsimp only; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos := sub_one_pos hk; rw [neg_div] at hr
  have hr0 : r ≤ 0 := hr.trans (neg_nonpos.mpr (div_nonneg zero_le_one hk1_pos.le))
  have hb1 := hvMax_linearFront2D_le_endpoints hm₁ x hx_m hx_mem hr0 hr0
  have hb2 := typeIII_p2_le hm₂ y hy_m hy_mem hr0
  set u := x ⟨0, by omega⟩; set v := 1 - x ⟨m₁ - 1, by omega⟩; set w := y ⟨0, by omega⟩
  have hu : 0 ≤ u := (hx_mem _).1; have hv : 0 ≤ v := sub_nonneg.mpr (hx_mem _).2
  have hw : 0 ≤ w := (hy_mem _).1; set a := m₁ - 1
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  let optVal := 1 + r * (r - 3) - 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) - 1))
  let lhs := ((1 - r - r) ^ 2 - (u - r) ^ 2 - (1 - r - x ⟨m₁ - 1, by omega⟩) ^ 2 -
      (x ⟨m₁ - 1, by omega⟩ - u) ^ 2 / ((m₁ : ℝ) - 1)) +
    ((1 - r) ^ 2 - (w - r) ^ 2 - (1 - w) ^ 2 / (m₂ : ℝ))
  have hle_lhs : 2 * (hvMax (Finset.univ.image fun i : Fin m₁ ↦ ![x i, 1 - x i]) ![r, r] +
      hvMax (Finset.univ.image fun j : Fin m₂ ↦ ![y j, 1 - y j]) ![r, 0]) ≤ lhs := by
    rw [mul_add]; exact add_le_add hb1 hb2
  let T₁ := u ^ 2 + v ^ 2 + (u + v) ^ 2 / (a : ℝ) + 2 * (u + v) * (-r - 1 / (a : ℝ))
  let T₂ := w ^ 2 + w ^ 2 / (m₂ : ℝ) + 2 * w * (-r - 1 / (m₂ : ℝ))
  let G := (1 / (a : ℝ) + 1 / (m₂ : ℝ)) - (1 / (k : ℝ) + 1 / ((k : ℝ) - 1))
  have hdiff_id : 2 * optVal - lhs = T₁ + T₂ + G := by
    have hma : (m₁ : ℝ) - 1 = a := by simp [a, Nat.cast_sub (by omega : 1 ≤ m₁)]
    dsimp [optVal, lhs, T₁, T₂, G, v]; rw [hma]
    field_simp [hk_pos.ne', hk1_pos.ne', ha_pos.ne', hb_pos.ne']; ring
  have hle_k : ∀ {n : ℕ}, k ≤ n + 1 → 0 ≤ -r - 1 / (n : ℝ) := fun {n} hkn ↦ sub_nonneg.mpr <|
    (one_div_le_one_div_of_le hk1_pos (by
      have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hkn
      linarith : (k : ℝ) - 1 ≤ n)).trans (le_neg.mp hr)
  have hsmall : ∀ (m m' : ℕ), 1 ≤ m → m + 2 ≤ k → m + m' = 2 * k - 1 → ∀ (s : ℝ), 0 ≤ s →
      0 < s ^ 2 / 2 + s ^ 2 / (m : ℝ) + 2 * s * (-r - 1 / (m : ℝ)) +
        ((1 / (m : ℝ) + 1 / (m' : ℝ)) - (1 / (k : ℝ) + 1 / ((k : ℝ) - 1))) := by
    intro m m' hm hmk hm_sum s hs; have hc_pos : 0 < 1 / 2 + 1 / (m : ℝ) := by positivity
    have hgt := even_gap_strict_gt m k hm hmk; rw [← show m' = 2 * k - 1 - m by omega] at hgt
    by_cases hr_le : 0 ≤ -r - 1 / (m : ℝ)
    · have ht : 0 ≤ s ^ 2 / 2 + s ^ 2 / (m : ℝ) + 2 * s * (-r - 1 / (m : ℝ)) := by positivity
      exact add_pos_of_nonneg_of_pos ht (lt_of_le_of_lt (by positivity) hgt)
    · have hp_pos : 0 < 1 / (m : ℝ) + r := by
        rw [← sub_neg_eq_add]; exact sub_pos.mpr (sub_neg.mp (not_le.mp hr_le))
      have hp_le : 1 / (m : ℝ) + r ≤ 1 / (m : ℝ) - 1 / ((k : ℝ) - 1) := by
        rw [sub_eq_add_neg]; exact add_le_add_right hr (1 / (m : ℝ))
      have hquad_id : s ^ 2 / 2 + s ^ 2 / (m : ℝ) + 2 * s * (-r - 1 / (m : ℝ)) =
          (1 / 2 + 1 / (m : ℝ)) * (s - (1 / (m : ℝ) + r) / (1 / 2 + 1 / (m : ℝ))) ^ 2 -
            (1 / (m : ℝ) + r) ^ 2 / (1 / 2 + 1 / (m : ℝ)) := by field_simp [hc_pos.ne']; ring
      have hnn : 0 ≤ (1 / 2 + 1 / (m : ℝ)) * (s - (1 / (m : ℝ) + r) / (1 / 2 + 1 / (m : ℝ))) ^ 2 :=
        by positivity
      have hdiv := div_le_div_of_nonneg_right (pow_le_pow_left₀ hp_pos.le hp_le 2) hc_pos.le
      linarith
  have hlt_finish : 0 < T₁ + T₂ + G →
      _ ≤ optVal ∧ (optVal ≤ _ → (m₁ = k + 1 ∧ m₂ = k - 1) ∨ (m₁ = k ∧ m₂ = k)) := fun hpos ↦
    have hlt_s := lt_of_le_of_lt hle_lhs (sub_pos.mp (hdiff_id.symm ▸ hpos))
    ⟨le_of_mul_le_mul_left hlt_s.le zero_lt_two,
      fun hge ↦ absurd (mul_le_mul_of_nonneg_left hge zero_lt_two.le) (not_le_of_gt hlt_s)⟩
  by_cases ha_small : a + 2 ≤ k
  · have hr_b := hle_k (by omega : k ≤ m₂ + 1); have ht2 : 0 ≤ T₂ := by positivity
    have hlt := hsmall a m₂ (by omega) ha_small (by omega) (u + v) (add_nonneg hu hv)
    have h1 : (u + v) ^ 2 / 2 + (u + v) ^ 2 / (a : ℝ) + 2 * (u + v) * (-r - 1 / (a : ℝ)) + G ≤
        T₁ + G := by dsimp [T₁]; gcongr; nlinarith [sq_nonneg (u - v)]
    exact hlt_finish (by rw [add_right_comm]; exact add_pos_of_pos_of_nonneg (hlt.trans_le h1) ht2)
  · by_cases hb_small : m₂ + 2 ≤ k
    · have hr_a := hle_k (by omega : k ≤ a + 1); have ht1 : 0 ≤ T₁ := by positivity
      have hlt := hsmall m₂ a hm₂ hb_small (by omega) w hw
      rw [add_comm (1 / (m₂ : ℝ)) (1 / (a : ℝ))] at hlt
      have h2 : w ^ 2 / 2 + w ^ 2 / (m₂ : ℝ) + 2 * w * (-r - 1 / (m₂ : ℝ)) + G ≤ T₂ + G := by
        dsimp [T₂]; gcongr; exact half_le_self (sq_nonneg w)
      exact hlt_finish (by rw [add_assoc]; exact add_pos_of_nonneg_of_pos ht1 (hlt.trans_le h2))
    · have hcases : (a = k ∧ m₂ = k - 1) ∨ (a = k - 1 ∧ m₂ = k) := by omega
      have hr_a := hle_k (by omega : k ≤ a + 1); have hr_b := hle_k (by omega : k ≤ m₂ + 1)
      have hrecip : G = 0 := by
        dsimp [G]; rw [sub_eq_zero]
        rcases hcases with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ <;> rw [ha_eq, hb_eq] <;>
          simp only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      have hp1 : 0 ≤ T₁ := by positivity
      have hp2 : 0 ≤ T₂ := by positivity
      have hnn : 0 ≤ 2 * optVal - lhs := by
        rw [hdiff_id, hrecip, add_zero]; exact add_nonneg hp1 hp2
      exact ⟨le_of_mul_le_mul_left (hle_lhs.trans (sub_nonneg.mp hnn)) zero_lt_two, fun _ ↦ by
        rcases hcases with ⟨_, hb⟩ | ⟨_, hb⟩; · exact Or.inl ⟨by omega, hb⟩
        · exact Or.inr ⟨by omega, hb⟩⟩

private lemma typeIII_lift_unique {k₁ k₂ : ℕ} {D : Finset (Fin 3 → ℝ)}
    (hD : (D : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront)
    (hD1 : (D.filter fun p ↦ p 1 = 0).card = k₁) (hD2 : (D \ D.filter fun p ↦ p 1 = 0).card = k₂)
    (hk₁ : 2 ≤ k₁) (hk₂ : 1 ≤ k₂) {r : ℝ} (hr1 : r ≤ -1 / (k₁ - 1 : ℝ)) (hr2 : r ≤ -1 / (k₂ : ℝ))
    (hge : 1 + r * (r - 3) - 1 / (2 * (k₁ - 1 : ℝ)) - 1 / (2 * (k₂ : ℝ)) ≤
      hvMax ((D.filter fun p ↦ p 1 = 0).image fun p ↦ ![p 0, p 2]) ![r, r] +
      hvMax ((D \ D.filter fun p ↦ p 1 = 0).image fun p ↦ ![p 0, p 1]) ![r, 0]) :
    D = typeIIISet k₁ k₂ := by
  classical
  set D₁ := D.filter fun p ↦ p 1 = 0; set D₂ := D \ D₁
  let P₁ := D₁.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]; let P₂ := D₂.image fun p ↦ ![p 0, p 1]
  obtain ⟨hP1_sub, hP1_c, hP2_sub, hP2_c⟩ := typeIII_slice_proj hD
  have hr_neg : r < 0 := lt_of_le_of_lt hr1 (div_neg_of_neg_of_pos (by norm_num) (sub_one_pos hk₁))
  have hopt1 := lemma1_brockhoff_optimal_unique hk₁ hr_neg hr_neg
  have hdiag1 := lemma1_diag_endpoints_and_hv hk₁ hr1
  have hopt2 := linear2D_rightZero_optimal_and_hv hk₂ hr2
  have hle1 := hdiag1.2.2 ▸ hopt1.1.2.2 P₁ hP1_sub (hP1_c.trans hD1)
  have hle2 := hopt2.2.2.2.2 ▸ hopt2.1.2.2 P₂ hP2_sub (hP2_c.trans hD2)
  have heq1 := hopt1.2 P₁ hP1_sub (hP1_c.trans hD1) (by rw [hdiag1.2.2]; linarith)
  have heq2 := hopt2.2.1 P₂ hP2_sub (hP2_c.trans hD2) (by rw [hopt2.2.2.2.2]; linarith)
  rw [← typeIII_unif_eq_brockhoff hk₁ hr1] at heq1
  have hB1 : D₁ = Finset.univ.image fun i : Fin k₁ ↦
      ![(i : ℝ) / (k₁ - 1 : ℝ), 0, 1 - (i : ℝ) / (k₁ - 1 : ℝ)] := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hp1 : ![p 0, p 2] ∈ P₁ := Finset.mem_image_of_mem _ hp
      rw [heq1, Finset.mem_image] at hp1; obtain ⟨i, -, hi⟩ := hp1
      exact ⟨i, fin3_ext (congrFun hi 0) (Finset.mem_filter.mp hp).2.symm (congrFun hi 1)⟩
    · have hi1 : ![(i : ℝ) / (k₁ - 1 : ℝ), 1 - (i : ℝ) / (k₁ - 1 : ℝ)] ∈ P₁ :=
        heq1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.mp hi1
      exact (fin3_ext ((congrFun hqi 0).trans (congrFun hi 0))
        ((Finset.mem_filter.mp hq).2.trans (congrFun hi 1))
        ((congrFun hqi 1).trans (congrFun hi 2))) ▸ hq
  have hB2 : D₂ = Finset.univ.image fun j : Fin k₂ ↦
      ![(j : ℝ) / (k₂ : ℝ), 1 - (j : ℝ) / (k₂ : ℝ), 0] := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · have hp2 : ![p 0, p 1] ∈ P₂ := Finset.mem_image_of_mem _ hp
      rw [heq2, mem_rightZeroOptSet_iff] at hp2; obtain ⟨j, hj⟩ := hp2
      exact ⟨j, fin3_ext (congrFun hj 0).symm (congrFun hj 1).symm
        (typeIII_f2_zero_of_sdiff hD hp).2.2.symm⟩
    · have hj2 : ![(j : ℝ) / (k₂ : ℝ), 1 - (j : ℝ) / (k₂ : ℝ)] ∈ P₂ := by
        rw [heq2, mem_rightZeroOptSet_iff]; exact ⟨j, rfl⟩
      obtain ⟨q, hq, hqj⟩ := Finset.mem_image.mp hj2
      exact (fin3_ext ((congrFun hqj 0).trans (congrFun hj 0))
        ((congrFun hqj 1).trans (congrFun hj 1))
        ((typeIII_f2_zero_of_sdiff hD hq).2.2.trans (congrFun hj 2))) ▸ hq
  rw [(Finset.union_sdiff_of_subset (Finset.filter_subset (fun p ↦ p 1 = 0) D)).symm,
    typeIIISet_def]
  change D₁ ∪ D₂ = _; convert congrArg₂ (· ∪ ·) hB1 hB2

private lemma typeIII_extremes_mem {μ₁ μ₂ : ℕ} (hμ₁ : 2 ≤ μ₁) (hμ₂ : 1 ≤ μ₂) :
    (![1, 0, 0] : Fin 3 → ℝ) ∈ typeIIISet μ₁ μ₂ ∧
      (![0, 1, 0] : Fin 3 → ℝ) ∈ typeIIISet μ₁ μ₂ ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ typeIIISet μ₁ μ₂ := by
  refine ⟨mem_typeIIISet_iff.mpr (Or.inl ⟨⟨μ₁ - 1, by omega⟩, ?_⟩),
    mem_typeIIISet_iff.mpr (Or.inr ⟨⟨0, hμ₂⟩, by ext i; fin_cases i <;> simp⟩),
    mem_typeIIISet_iff.mpr (Or.inl ⟨⟨0, by omega⟩, by ext i; fin_cases i <;> simp⟩)⟩
  ext i; fin_cases i <;>
    simp [fin_sub_one_cast' (by omega : 1 ≤ μ₁), div_self (sub_one_pos hμ₁).ne']

private lemma typeIII_deg_empty_or_one {μ : ℕ} (hμ : 4 ≤ μ) {D : Finset (Fin 3 → ℝ)}
    (hD : (D : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront) (hDc : D.card = μ)
    {r : ℝ} (hr : r ≤ -1 / ((μ : ℝ) - 1)) :
    let D₁ := D.filter fun p ↦ p 1 = 0; let D₂ := D \ D₁
    let P₁ := D₁.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]; let P₂ := D₂.image fun p ↦ ![p 0, p 1]
    (D₂.card = 0 → hvMax P₁ ![r, r] + hvMax P₂ ![r, 0] ≤
      1 / 2 + r * (r - 2) - 1 / (2 * ((μ : ℝ) - 1))) ∧
    (D₁.card = 1 → hvMax P₁ ![r, r] + hvMax P₂ ![r, 0] ≤
      3 / 4 + r ^ 2 - 2 * r - 1 / (2 * ((μ : ℝ) - 1))) := by
  classical
  dsimp only; set D₁ := D.filter fun p ↦ p 1 = 0; set D₂ := D \ D₁
  let P₁ := D₁.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]; let P₂ := D₂.image fun p ↦ ![p 0, p 1]
  obtain ⟨hP1_sub, hP1_c, hP2_sub, hP2_c⟩ := typeIII_slice_proj hD
  have hcard_sum : D₁.card + D₂.card = μ := by
    rw [← hDc, ← Finset.card_sdiff_add_card_inter D D₁,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ D), add_comm]
  have hr_neg : r < 0 :=
    lt_of_le_of_lt hr (div_neg_of_neg_of_pos (by norm_num) (sub_one_pos (by omega)))
  refine ⟨fun hm2 ↦ ?_, fun hm1 ↦ ?_⟩
  · have hP2_0 : hvMax P₂ ![r, 0] = 0 := by simp [P₂, Finset.card_eq_zero.mp hm2]
    change P₁.card = D₁.card at hP1_c
    have h1 := (lemma1_brockhoff_optimal_unique (by omega : 2 ≤ μ) hr_neg hr_neg).1.2.2
      P₁ hP1_sub (by omega)
    rw [(lemma1_diag_endpoints_and_hv (by omega : 2 ≤ μ) hr).2.2] at h1; linarith
  · obtain ⟨p1, hp1⟩ := Finset.card_eq_one.mp hm1
    have hp1_f := mem_linearFront2D_iff.mp (hP1_sub (Finset.mem_image_of_mem _
      (hp1 ▸ Finset.mem_singleton_self p1))); dsimp at hp1_f
    have hv1_le : hvMax P₁ ![r, r] ≤ 1 / 4 - r + r ^ 2 := by
      rw [show P₁ = {![p1 0, p1 2]} by simp [P₁, hp1], hvMax_singleton_of_le (fun j ↦ by
        fin_cases j <;> dsimp <;> linarith [hp1_f.1, hp1_f.2.1]), Fin.prod_univ_two]
      dsimp; nlinarith [sq_nonneg (p1 0 - p1 2), hp1_f.2.2]
    have hm2_eq : D₂.card = μ - 1 := by omega
    have hr' : r ≤ -1 / (D₂.card : ℝ) := by
      rwa [hm2_eq, Nat.cast_sub (by omega : 1 ≤ μ), Nat.cast_one]
    have hv2 := (linear2D_rightZero_optimal_and_hv (by omega : 1 ≤ D₂.card) hr').1.2.2
      P₂ hP2_sub hP2_c
    rw [(linear2D_rightZero_optimal_and_hv (by omega : 1 ≤ D₂.card) hr').2.2.2.2,
      hm2_eq, Nat.cast_sub (by omega : 1 ≤ μ), Nat.cast_one] at hv2; linarith

private lemma typeIII_opt_bound_of_split {μ : ℕ} (hμ : 4 ≤ μ) {r opt : ℝ} (hr_neg : r < 0)
    (hr_mu : r ≤ -1 / ((μ : ℝ) - 1))
    (h0 : 1 / 2 + r * (r - 2) - 1 / (2 * ((μ : ℝ) - 1)) < opt)
    (h1 : 3 / 4 + r ^ 2 - 2 * r - 1 / (2 * ((μ : ℝ) - 1)) < opt) (P : ℕ → ℕ → Prop)
    (hsplit : ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → 1 ≤ m₂ → m₁ + m₂ = μ →
      ∀ x : Fin m₁ → ℝ, Monotone x → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      ∀ y : Fin m₂ → ℝ, Monotone y → (∀ j, 0 ≤ y j ∧ y j ≤ 1) →
      let hv := hvMax (Finset.univ.image fun i ↦ ![x i, 1 - x i]) ![r, r] +
        hvMax (Finset.univ.image fun j ↦ ![y j, 1 - y j]) ![r, 0]
      hv ≤ opt ∧ (opt ≤ hv → P m₁ m₂))
    {B : Finset (Fin 3 → ℝ)} (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront) (hc : B.card = μ) :
    hvMax B ![r, r, r] ≤ (-r) * opt ∧
      ((-r) * opt ≤ hvMax B ![r, r, r] → ∃ D : Finset (Fin 3 → ℝ),
        (D = B ∨ D = B.image swap23) ∧ (D : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront ∧
        P (D.filter fun p ↦ p 1 = 0).card (D \ D.filter fun p ↦ p 1 = 0).card ∧
        opt ≤ hvMax ((D.filter fun p ↦ p 1 = 0).image fun p ↦ ![p 0, p 2]) ![r, r] +
          hvMax ((D \ D.filter fun p ↦ p 1 = 0).image fun p ↦ ![p 0, p 1]) ![r, 0]) := by
  classical
  obtain ⟨D, hD_eq, hD_sub, hD_card, hD_hv, hD1_ne, hD_max⟩ :=
    typeIII_exists_swap23_slice hB (Finset.card_pos.mp (by omega))
  set D₁ := D.filter fun p ↦ p 1 = 0; set D₂ := D \ D₁
  have hD_slice := typeIII_hvMax_slice_eq hD_sub hr_neg.le hD1_ne hD_max
  have hcard_sum : D₁.card + D₂.card = μ := by
    rw [← hc, ← hD_card, ← Finset.card_sdiff_add_card_inter D D₁,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ D), add_comm]
  obtain ⟨hP1_sub, hP1_c, hP2_sub, hP2_c⟩ := typeIII_slice_proj hD_sub
  obtain ⟨hdeg0, hdeg1⟩ := typeIII_deg_empty_or_one hμ hD_sub (hD_card.trans hc) hr_mu
  have hbad : hvMax (D₁.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]) ![r, r] +
      hvMax (D₂.image fun p : Fin 3 → ℝ ↦ ![p 0, p 1]) ![r, 0] < opt →
      hvMax B ![r, r, r] ≤ (-r) * opt ∧ ((-r) * opt ≤ hvMax B ![r, r, r] → False) := fun hlt ↦
    have hlt3 : hvMax D ![r, r, r] < (-r) * opt := by
      rw [hD_slice, ← mul_add]; exact mul_lt_mul_of_pos_left hlt (by linarith)
    ⟨(hD_hv r).symm.trans_le hlt3.le, fun hge ↦ absurd hlt3 (by linarith [hD_hv r])⟩
  by_cases hm2 : D₂.card = 0
  · have h := hbad (by linarith [hdeg0 hm2]); exact ⟨h.1, fun hge ↦ False.elim (h.2 hge)⟩
  by_cases hm1 : D₁.card = 1
  · have h := hbad (by linarith [hdeg1 hm1]); exact ⟨h.1, fun hge ↦ False.elim (h.2 hge)⟩
  obtain ⟨x, ⟨hx_m, hx_mem, hP1_eq⟩, -⟩ := linearFront2D_representation hP1_sub hP1_c
  obtain ⟨y, ⟨hy_m, hy_mem, hP2_eq⟩, -⟩ := linearFront2D_representation hP2_sub hP2_c
  have hbd := hsplit D₁.card D₂.card (by have := hD1_ne.card_pos; omega)
    (Nat.pos_of_ne_zero hm2) hcard_sum x hx_m.monotone hx_mem y hy_m.monotone hy_mem
  rw [← hP1_eq, ← hP2_eq] at hbd
  refine ⟨(hD_hv r).symm.trans_le (by
    rw [hD_slice, ← mul_add]; exact mul_le_mul_of_nonneg_left hbd.1 (by linarith)), fun hge ↦ ?_⟩
  rw [← hD_hv r, hD_slice, ← mul_add] at hge
  have hgev := le_of_mul_le_mul_left hge (by linarith : 0 < -r)
  exact ⟨D, hD_eq, hD_sub, hbd.2 hgev, hgev⟩

/-- Type III odd-size optimality and uniqueness (`journal_version.tex:312-319`): for
`μ = 2 * k + 1` (`2 ≤ k`) and `r ≤ -2 / (μ - 1)`, `typeIIISet (k + 1) k` is the unique
hypervolume-optimal `μ`-distribution on `typeIIIParetoFront` for `![r, r, r]`, contains all three
extreme points, and places `k + 1` solutions on each line. -/
theorem theorem_4_1_odd {μ k : ℕ} (hk : 2 ≤ k) (hμ : μ = 2 * k + 1) {r : ℝ}
    (hr : r ≤ -2 / ((μ : ℝ) - 1)) :
    let A := typeIIISet (k + 1) k
    IsHvOptimal typeIIIParetoFront ![r, r, r] μ A ∧
      (![1, 0, 0] : Fin 3 → ℝ) ∈ A ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ A ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ A ∧
      (A.filter fun p ↦ p 1 = 0).card = k + 1 ∧ (A.filter fun p ↦ p 2 = 0).card = k + 1 ∧
      ∀ B : Finset (Fin 3 → ℝ), (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront → B.card = μ →
        hvMax A ![r, r, r] ≤ hvMax B ![r, r, r] → B = A := by
  classical
  dsimp only; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmu_r : (μ : ℝ) - 1 = 2 * (k : ℝ) := by rw [hμ]; push_cast; ring
  have hrk : r ≤ -1 / (k : ℝ) := by
    rw [hmu_r] at hr; linarith [show (-2 : ℝ) / (2 * (k : ℝ)) = -1 / (k : ℝ) by field_simp]
  have hr_neg : r < 0 := lt_of_le_of_lt hrk (div_neg_of_neg_of_pos (by norm_num) hk_pos)
  let A := typeIIISet (k + 1) k; let opt := 1 + r * (r - 3) - 1 / (k : ℝ)
  have hA_hv : hvMax A ![r, r, r] = (-r) * opt := by
    rw [hvMax_typeIIISet_eq (by omega) (by omega) (by simpa using hrk) hrk]
    congr 1; simp only [opt, Nat.cast_add, Nat.cast_one]; ring
  have hr_mu : r ≤ -1 / ((μ : ℝ) - 1) := by
    have := one_div_le_one_div_of_le hk_pos (by linarith : (k : ℝ) ≤ (μ : ℝ) - 1)
    rw [neg_div] at hrk ⊢; linarith
  have h4k : 1 / (2 * (2 * (k : ℝ))) = 1 / 4 * (1 / (k : ℝ)) := by ring
  have hbound (B : Finset (Fin 3 → ℝ)) (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront)
      (hc : B.card = μ) := typeIII_opt_bound_of_split (by omega : 4 ≤ μ) hr_neg hr_mu
    (by rw [hmu_r, h4k]; rw [neg_div] at hrk
        linarith [show r * (r - 3) - r * (r - 2) = -r by ring,
          show (0 : ℝ) < 1 / (k : ℝ) by positivity])
    (by rw [hmu_r, h4k]; rw [neg_div] at hrk
        linarith [show r * (r - 3) - (r ^ 2 - 2 * r) = -r by ring,
          show (0 : ℝ) < 1 / (k : ℝ) by positivity])
    (fun m₁ m₂ ↦ m₁ = k + 1 ∧ m₂ = k) (fun _ _ hm1 hm2 _ x hxm hx y hym hy ↦
      typeIII_odd_split_bound hk hm1 hm2 (by omega) hrk x hxm hx y hym hy) hB hc
  obtain ⟨e1, e2, e3⟩ := typeIII_extremes_mem (μ₁ := k + 1) (μ₂ := k) (by omega) (by omega)
  refine ⟨⟨typeIIISet_subset (by omega), by rw [card_typeIIISet (by omega), hμ]; ring,
      fun B hB hc ↦ (hA_hv ▸ (hbound B hB hc).1)⟩, e1, e2, e3,
    by rw [typeIIISet_filter_f2_zero]
       exact card_image_fin_div (by push_cast; linarith [hk_pos]) _ fun _ ↦ rfl,
    typeIIISet_filter_f3_zero_card (by omega), fun B hB hc hle ↦ ?_⟩
  obtain ⟨D, hD_eq, hD_sub, ⟨hd1, hd2⟩, hgev⟩ := (hbound B hB hc).2 (hA_hv ▸ hle)
  have hD_eqA : D = A := typeIII_lift_unique hD_sub hd1 hd2 (by omega) (by omega)
    (by simpa using hrk) hrk (by
      have h1 : (1 : ℝ) / (2 * (((k + 1 : ℕ) : ℝ) - 1)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith)
  rcases hD_eq with rfl | hD_sw; · exact hD_eqA
  · rw [swap23_image_eq_of_eq hD_sw, hD_eqA]
    have hsw := swap23_typeIIISet_eq (k₁ := k + 1) (k₂ := k) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hsw; convert hsw

/-- Type III even-size optimality and uniqueness up to `swap23` (`journal_version.tex:312-319`):
for `μ = 2 * k` (`2 ≤ k`) and `r ≤ -1 / ⌊(μ - 1) / 2⌋`, `typeIIISet (k + 1) (k - 1)` and its
`swap23`-image are both hypervolume-optimal `μ`-distributions on `typeIIIParetoFront` for
`![r, r, r]`, contain all three extreme points, have line counts differing by `1`, and are the
only optimal sets. -/
theorem theorem_4_1_even {μ k : ℕ} (hk : 2 ≤ k) (hμ : μ = 2 * k) {r : ℝ}
    (hr : r ≤ -1 / (Nat.floor (((μ : ℝ) - 1) / 2) : ℝ)) :
    let A₁ := typeIIISet (k + 1) (k - 1); let A₂ := A₁.image swap23
    IsHvOptimal typeIIIParetoFront ![r, r, r] μ A₁ ∧
      IsHvOptimal typeIIIParetoFront ![r, r, r] μ A₂ ∧
      (![1, 0, 0] : Fin 3 → ℝ) ∈ A₁ ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ A₁ ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ A₁ ∧
      (A₁.filter fun p ↦ p 1 = 0).card = k + 1 ∧ (A₁.filter fun p ↦ p 2 = 0).card = k ∧
      (![1, 0, 0] : Fin 3 → ℝ) ∈ A₂ ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ A₂ ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ A₂ ∧
      (A₂.filter fun p ↦ p 1 = 0).card = k ∧ (A₂.filter fun p ↦ p 2 = 0).card = k + 1 ∧
      ∀ B : Finset (Fin 3 → ℝ), (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront → B.card = μ →
        hvMax A₁ ![r, r, r] ≤ hvMax B ![r, r, r] → B = A₁ ∨ B = A₂ := by
  classical
  dsimp only
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); have hk1_pos := sub_one_pos hk
  have hfl : Nat.floor (((μ : ℝ) - 1) / 2) = k - 1 := by
    rw [hμ]; push_cast
    rw [Nat.floor_eq_iff (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk] :
      (0 : ℝ) ≤ (2 * (k : ℝ) - 1) / 2), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    constructor <;> linarith
  have hrk1 : r ≤ -1 / ((k : ℝ) - 1) := by
    rwa [hfl, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hr
  have hk1r : 1 / ((k : ℝ) - 1) ≤ -r := by rw [neg_div] at hrk1; linarith
  have hk1_inv : 0 < 1 / ((k : ℝ) - 1) := by positivity
  have hrk : r ≤ -1 / (k : ℝ) := by
    have := one_div_le_one_div_of_le hk1_pos (by linarith : (k : ℝ) - 1 ≤ k)
    rw [neg_div]; linarith
  have hr_neg : r < 0 := lt_of_le_of_lt hrk1 (div_neg_of_neg_of_pos (by norm_num) hk1_pos)
  let A₁ := typeIIISet (k + 1) (k - 1); let A₂ := A₁.image swap23
  let opt := 1 + r * (r - 3) - 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) - 1))
  have hA2_eq : A₂ = typeIIISet k k := by
    have h := swap23_typeIIISet_eq (k₁ := k + 1) (k₂ := k - 1) (by omega) (by omega)
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.add_sub_cancel] at h; convert h
  have hA2_eq' : A₁.image swap23 = typeIIISet k k := hA2_eq
  have hA1_hv : hvMax A₁ ![r, r, r] = (-r) * opt := by
    have hv := hvMax_typeIIISet_eq (k₁ := k + 1) (k₂ := k - 1) (by omega) (by omega)
      (by simpa using hrk) (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; exact hrk1)
    rw [hv]; congr 1; simp only [opt, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  have hA2_hv : hvMax (A₁.image swap23) ![r, r, r] = hvMax A₁ ![r, r, r] := by
    convert hvMax_image_swap23 A₁ r
  have hmu_r : (μ : ℝ) - 1 = 2 * (k : ℝ) - 1 := by rw [hμ]; push_cast; ring
  have hr_mu : r ≤ -1 / ((μ : ℝ) - 1) := by
    have := one_div_le_one_div_of_le hk1_pos (by linarith : (k : ℝ) - 1 ≤ (μ : ℝ) - 1)
    rw [neg_div]; linarith
  have hhalf : 1 / (2 * ((k : ℝ) - 1)) = 1 / 2 * (1 / ((k : ℝ) - 1)) := by field_simp [hk1_pos.ne']
  have h1lt : 1 / (2 * (k : ℝ)) < 1 / (2 * ((k : ℝ) - 1)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hpos_m : 0 < 1 / (2 * (2 * (k : ℝ) - 1)) :=
    div_pos zero_lt_one (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
  have hbound (B : Finset (Fin 3 → ℝ)) (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront)
      (hc : B.card = μ) := typeIII_opt_bound_of_split (by omega : 4 ≤ μ) hr_neg hr_mu
    (by rw [hmu_r, hhalf]; linarith [show r * (r - 3) - r * (r - 2) = -r by ring])
    (by rw [hmu_r, hhalf]; linarith [show r * (r - 3) - (r ^ 2 - 2 * r) = -r by ring])
    (fun m₁ m₂ ↦ (m₁ = k + 1 ∧ m₂ = k - 1) ∨ (m₁ = k ∧ m₂ = k))
    (fun _ _ hm1 hm2 _ x hxm hx y hym hy ↦
      typeIII_even_split_bound hk hm1 hm2 (by omega) hrk1 x hxm hx y hym hy) hB hc
  obtain ⟨e1, e2, e3⟩ := typeIII_extremes_mem (μ₁ := k + 1) (μ₂ := k - 1) (by omega) (by omega)
  obtain ⟨f1, f2, f3⟩ := typeIII_extremes_mem (μ₁ := k) (μ₂ := k) hk (by omega)
  refine ⟨⟨typeIIISet_subset (by omega), by rw [card_typeIIISet (by omega), hμ]; omega,
      fun B hB hc ↦ hA1_hv ▸ (hbound B hB hc).1⟩,
    ⟨hA2_eq' ▸ typeIIISet_subset hk, by rw [hA2_eq', card_typeIIISet hk, hμ]; ring,
      fun B hB hc ↦ hA2_hv ▸ hA1_hv ▸ (hbound B hB hc).1⟩, e1, e2, e3,
    by rw [typeIIISet_filter_f2_zero]
       exact card_image_fin_div (by push_cast; linarith [hk_pos]) _ fun _ ↦ rfl,
    by have hc := typeIIISet_filter_f3_zero_card (μ₁ := k + 1) (μ₂ := k - 1) (by omega); omega,
    hA2_eq' ▸ f1, hA2_eq' ▸ f2, hA2_eq' ▸ f3,
    by rw [hA2_eq', typeIIISet_filter_f2_zero]; exact card_image_fin_div hk1_pos.ne' _ fun _ ↦ rfl,
    by rw [hA2_eq']; exact typeIIISet_filter_f3_zero_card hk, fun B hB hc hle ↦ ?_⟩
  obtain ⟨D, hD_eq, hD_sub, hsplit_c, hgev⟩ := (hbound B hB hc).2 (hA1_hv ▸ hle)
  have hD_or : D = A₁ ∨ D = A₂ := by
    rcases hsplit_c with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · refine Or.inl (typeIII_lift_unique hD_sub hd1 hd2 (by omega) (by omega)
        (by simpa using hrk) (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; exact hrk1)
        (by have h1 : (1 : ℝ) / (2 * (((k + 1 : ℕ) : ℝ) - 1)) + 1 / (2 * ((k - 1 : ℕ) : ℝ)) =
              1 / (2 * (k : ℝ)) + 1 / (2 * ((k : ℝ) - 1)) := by
              rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
            linarith))
    · exact Or.inr (hA2_eq ▸ typeIII_lift_unique hD_sub hd1 hd2 hk (by omega) hrk1 hrk
        (by linarith))
  rcases hD_eq with rfl | hD_sw; · exact hD_or
  · have hB_eq := swap23_image_eq_of_eq hD_sw
    rcases hD_or with rfl | rfl
    · exact Or.inr (by convert hB_eq)
    · exact Or.inl (by
        ext p; simp only [hB_eq, Finset.mem_image, A₂]
        exact ⟨fun ⟨q, ⟨a, ha, hqa⟩, hqp⟩ ↦ by rw [← hqp, ← hqa, swap23_involutive]; exact ha,
          fun hp ↦ ⟨swap23 p, ⟨p, hp, rfl⟩, swap23_involutive p⟩⟩)

end TypeIII

/-! ### Section 3.2: Type IV two-line Pareto front (`theorem4-2`) -/

section TypeIV

/-- `i`-th uniform point on the first Type IV line (`f₂ = 1`, `f₁ + f₃ = 1`). -/
@[expose] noncomputable def typeIVPtA (m : ℕ) (i : Fin m) : Fin 3 → ℝ :=
  ![(i : ℝ) / (m - 1 : ℝ), 1, 1 - (i : ℝ) / (m - 1 : ℝ)]
theorem typeIVPtA_def (m : ℕ) (i : Fin m) :
    typeIVPtA m i = ![(i : ℝ) / (m - 1 : ℝ), 1, 1 - (i : ℝ) / (m - 1 : ℝ)] := rfl
/-- `k`-th uniform point on the second Type IV line (`f₃ = 1`, `f₁ + f₂ = 1`). -/
@[expose] noncomputable def typeIVPtB (m : ℕ) (k : Fin m) : Fin 3 → ℝ :=
  ![(k : ℝ) / (m - 1 : ℝ), 1 - (k : ℝ) / (m - 1 : ℝ), 1]
theorem typeIVPtB_def (m : ℕ) (k : Fin m) :
    typeIVPtB m k = ![(k : ℝ) / (m - 1 : ℝ), 1 - (k : ℝ) / (m - 1 : ℝ), 1] := rfl
/-- Uniform `(2 * m - 1)`-point configuration on `typeIVParetoFront` sharing `(0, 1, 1)`. -/
@[expose] noncomputable def typeIVUniformSet (m : ℕ) : Finset (Fin 3 → ℝ) :=
  let := Classical.decEq (Fin 3 → ℝ)
  Finset.univ.image (typeIVPtA m) ∪ Finset.univ.image (typeIVPtB m)
theorem typeIVUniformSet_def (m : ℕ) : typeIVUniformSet m = (let := Classical.decEq (Fin 3 → ℝ);
    Finset.univ.image (typeIVPtA m) ∪ Finset.univ.image (typeIVPtB m)) := rfl
@[simp, grind =] theorem mem_typeIVUniformSet_iff {m : ℕ} {p : Fin 3 → ℝ} :
    p ∈ typeIVUniformSet m ↔
      (∃ i : Fin m, p = typeIVPtA m i) ∨ (∃ k : Fin m, p = typeIVPtB m k) := by
  classical
  simp [typeIVUniformSet_def, eq_comm]

/-- For `2 ≤ m`, `typeIVUniformSet m ⊆ typeIVParetoFront`. -/
theorem typeIVUniformSet_subset {m : ℕ} (hm : 2 ≤ m) :
    (typeIVUniformSet m : Set (Fin 3 → ℝ)) ⊆ typeIVParetoFront := fun _ hp ↦ by
  have hd := sub_one_pos hm
  rcases mem_typeIVUniformSet_iff.mp (Finset.mem_coe.mp hp) with ⟨i, rfl⟩ | ⟨k, rfl⟩
  · exact mem_typeIVParetoFront_iff.mpr <| Or.inr ⟨div_nonneg (Nat.cast_nonneg _) hd.le,
      by dsimp [typeIVPtA]; linarith [(div_le_one hd).mpr (fin_le_sub_one (by omega) i)],
      rfl, by dsimp [typeIVPtA]; ring⟩
  · exact mem_typeIVParetoFront_iff.mpr <| Or.inl ⟨div_nonneg (Nat.cast_nonneg _) hd.le,
      by dsimp [typeIVPtB]; linarith [(div_le_one hd).mpr (fin_le_sub_one (by omega) k)],
      rfl, by dsimp [typeIVPtB]; ring⟩

/-- For `2 ≤ m`, `(typeIVUniformSet m).card = 2 * m - 1`. -/
theorem card_typeIVUniformSet {m : ℕ} (hm : 2 ≤ m) : (typeIVUniformSet m).card = 2 * m - 1 := by
  classical
  have hd := sub_one_pos hm
  let S₁ := Finset.univ.image (typeIVPtA m); let S₂ := Finset.univ.image (typeIVPtB m)
  have hinter : S₁ ∩ S₂ = {![0, 1, 1]} := by
    ext p; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]; refine ⟨fun ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ ↦ ?_, fun h ↦ h ▸
      ⟨⟨⟨0, by omega⟩, by ext j; fin_cases j <;> simp [typeIVPtA]⟩,
       ⟨⟨0, by omega⟩, by ext j; fin_cases j <;> simp [typeIVPtB]⟩⟩⟩
    subst hi; have h1 : 1 - (k : ℝ) / ((m : ℝ) - 1) = (1 : ℝ) := congrFun hk 1
    have h0 : (k : ℝ) / ((m : ℝ) - 1) = (i : ℝ) / ((m : ℝ) - 1) := congrFun hk 0
    ext j; fin_cases j <;> simp [typeIVPtA, ← h0, show (k : ℝ) / ((m : ℝ) - 1) = 0 by linarith]
  have hcu := Finset.card_union_add_card_inter S₁ S₂
  rw [card_image_fin_div hd.ne' _ fun _ ↦ rfl, card_image_fin_div hd.ne' _ fun _ ↦ rfl,
    hinter, Finset.card_singleton] at hcu
  have hunion : (typeIVUniformSet m).card = (S₁ ∪ S₂).card := by
    rw [typeIVUniformSet_def]; congr!
  omega

private lemma typeIV_moved_notMem {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i + 1 < m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let a_i := typeIVPtA m ⟨i, by omega⟩
    let a'_i : Fin 3 → ℝ :=
      ![((i : ℝ) + α) / ((m : ℝ) - 1), 1, 1 - ((i : ℝ) + α) / ((m : ℝ) - 1)]
    a'_i ∉ (typeIVUniformSet m).erase a_i := by
  classical
  dsimp only; intro hmem; have hd := sub_one_pos (by omega : 2 ≤ m)
  obtain ⟨hne, hmemU⟩ := Finset.mem_erase.mp hmem
  rcases mem_typeIVUniformSet_iff.mp hmemU with ⟨j, hj⟩ | ⟨k, hk⟩
  · by_cases hαz : α = 0
    · exact hne (by subst hαz; ext m'; fin_cases m' <;> simp [typeIVPtA])
    · have heq : (i : ℝ) + α = j := (div_left_inj₀ hd.ne').mp (by
        simpa [typeIVPtA] using congrFun hj 0)
      have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      have hij1 : i < j.val := by exact_mod_cast (by linarith : (i : ℝ) < j)
      have hij2 : j.val < i + 1 := by exact_mod_cast (by linarith : (j : ℝ) < (i : ℝ) + 1)
      omega
  · have h1 : (1 : ℝ) = 1 - (k : ℝ) / ((m : ℝ) - 1) := congrFun hk 1
    have h0 : ((i : ℝ) + α) / ((m : ℝ) - 1) = (k : ℝ) / ((m : ℝ) - 1) := congrFun hk 0
    have hkz : (k : ℝ) / ((m : ℝ) - 1) = 0 := by linarith
    have hiz : (i : ℝ) + α = 0 := (div_eq_zero_iff.mp (h0.trans hkz)).resolve_right hd.ne'
    have hi_r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    linarith

/-- Exact exclusive hypervolume contribution of the moved point `a'_i = (1 - α) • a_i + α • a_{i+1}`
in `insert a'_i ((typeIVUniformSet m).erase a_i)` (`α ∈ [0, 1)`, `1 ≤ i`, `i + 1 < m`, `r ≤ 0`). -/
theorem typeIV_moved_hvcMax {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i + 1 < m) {r α : ℝ}
    (hr : r ≤ 0) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let a_i := typeIVPtA m ⟨i, by omega⟩
    let a'_i : Fin 3 → ℝ :=
      ![((i : ℝ) + α) / ((m : ℝ) - 1), 1, 1 - ((i : ℝ) + α) / ((m : ℝ) - 1)]
    hvcMax a'_i (insert a'_i ((typeIVUniformSet m).erase a_i)) ![r, r, r] =
      ((i : ℝ) * (1 - α) * (1 + α) + α * (1 - α)) / ((m : ℝ) - 1) ^ 3 := by
  classical
  dsimp only; set d : ℝ := (m : ℝ) - 1; have hd := sub_one_pos (by omega : 2 ≤ m)
  let U := typeIVUniformSet m; let a_i := typeIVPtA m ⟨i, by omega⟩
  let a'_i : Fin 3 → ℝ := ![((i : ℝ) + α) / d, 1, 1 - ((i : ℝ) + α) / d]
  have ha'_not : a'_i ∉ U.erase a_i := typeIV_moved_notMem hm hi1 hi2 hα0 hα1
  let lo₁ : Fin 3 → ℝ := ![((i : ℝ) - 1) / d, 1 - (i : ℝ) / d, 1 - ((i : ℝ) + 1) / d]
  let hi₁ : Fin 3 → ℝ := ![(i : ℝ) / d, 1, 1 - ((i : ℝ) + α) / d]
  let lo₂ : Fin 3 → ℝ := ![(i : ℝ) / d, 1 - ((i : ℝ) + 1) / d, 1 - ((i : ℝ) + 1) / d]
  let hi₂ : Fin 3 → ℝ := ![((i : ℝ) + α) / d, 1, 1 - ((i : ℝ) + α) / d]
  let Box₁ : Set (Fin 3 → ℝ) := Set.pi Set.univ fun j ↦ Set.Ioc (lo₁ j) (hi₁ j)
  let Box₂ : Set (Fin 3 → ℝ) := Set.pi Set.univ fun j ↦ Set.Ioc (lo₂ j) (hi₂ j)
  have hmemA : ∀ {k : ℕ} (hk : k < m) (_ : k ≠ i), typeIVPtA m ⟨k, hk⟩ ∈ U.erase a_i :=
    fun {k} hk hne ↦ Finset.mem_erase.mpr ⟨fun h ↦ hne (by
      have h0 : (k : ℝ) / d = (i : ℝ) / d := by simpa [a_i, typeIVPtA, d] using congrFun h 0
      exact_mod_cast (div_left_inj₀ hd.ne').mp h0), mem_typeIVUniformSet_iff.mpr (Or.inl ⟨_, rfl⟩)⟩
  have hmemB : ∀ {k : ℕ} (hk : k < m) (_ : 1 ≤ k), typeIVPtB m ⟨k, hk⟩ ∈ U.erase a_i :=
    fun {k} hk _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have h2 := congrFun h 2; dsimp [typeIVPtB, a_i, typeIVPtA] at h2
      have hi0 : i = 0 := by
        exact_mod_cast (div_eq_zero_iff.mp (by linarith : (i : ℝ) / d = 0)).resolve_right hd.ne'
      omega, mem_typeIVUniformSet_iff.mpr (Or.inr ⟨_, rfl⟩)⟩
  have hdeq : Set.Icc ![r, r, r] a'_i \ dominatedRegionMaxBox (U.erase a_i) ![r, r, r] =
      Box₁ ∪ Box₂ := by
    ext z; simp only [Set.mem_sdiff, Set.mem_Icc, mem_dominatedRegionMaxBox_iff, not_exists,
      not_and, Set.mem_union, Set.mem_pi, Set.mem_univ, Set.mem_Ioc, forall_true_left, Box₁, Box₂]
    constructor
    · rintro ⟨⟨hrz, hza⟩, hnot⟩
      have hz0_hi : z 0 ≤ ((i : ℝ) + α) / d := hza 0; have hz1_hi : z 1 ≤ 1 := hza 1
      have hz2_hi : z 2 ≤ 1 - ((i : ℝ) + α) / d := hza 2
      have hz2_le1 : z 2 ≤ 1 := hz2_hi.trans (sub_le_self _ (div_nonneg (by positivity) hd.le))
      have him : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1]; push_cast; ring
      have hz0_lo : ((i : ℝ) - 1) / d < z 0 := by_contra fun hle ↦
        hnot _ (hmemA (by omega : i - 1 < m) (by omega)) hrz (fin3_le
          (by dsimp [typeIVPtA]; rw [him]; exact not_lt.mp hle) hz1_hi (by
            dsimp [typeIVPtA]; rw [him]
            linarith [div_le_div_of_nonneg_right (by linarith : (i : ℝ) - 1 ≤ i + α) hd.le]))
      have hz2_lo : 1 - ((i : ℝ) + 1) / d < z 2 := by_contra fun hle ↦
        hnot _ (hmemA hi2 (by omega)) hrz (fin3_le (by
          dsimp [typeIVPtA]; push_cast; exact hz0_hi.trans
            (div_le_div_of_nonneg_right (by linarith) hd.le)) hz1_hi (by
          dsimp [typeIVPtA]; push_cast; exact not_lt.mp hle))
      by_cases hz0_mid : z 0 ≤ (i : ℝ) / d
      · refine Or.inl fun j ↦ ?_; fin_cases j
        · dsimp [lo₁, hi₁]; exact ⟨hz0_lo, hz0_mid⟩
        · dsimp [lo₁, hi₁]
          exact ⟨by_contra fun hle ↦ hnot _ (hmemB (by omega) hi1) hrz
            (fin3_le hz0_mid (not_lt.mp hle) hz2_le1), hz1_hi⟩
        · dsimp [lo₁, hi₁]; exact ⟨hz2_lo, hz2_hi⟩
      · refine Or.inr fun j ↦ ?_; fin_cases j
        · dsimp [lo₂, hi₂]; exact ⟨not_le.mp hz0_mid, hz0_hi⟩
        · dsimp [lo₂, hi₂]
          have h0b := hz0_hi.trans (div_le_div_of_nonneg_right (by linarith : (i : ℝ) + α ≤ i + 1)
            hd.le)
          exact ⟨by_contra fun hle ↦ hnot _ (hmemB hi2 (by omega)) hrz (fin3_le
            (by dsimp [typeIVPtB]; push_cast; exact h0b)
            (by dsimp [typeIVPtB]; push_cast; exact not_lt.mp hle) hz2_le1), hz1_hi⟩
        · dsimp [lo₂, hi₂]; exact ⟨hz2_lo, hz2_hi⟩
    · intro hbox
      have hzb : ((i : ℝ) - 1) / d < z 0 ∧ z 0 ≤ ((i : ℝ) + α) / d ∧
          1 - ((i : ℝ) + 1) / d < z 1 ∧ z 1 ≤ 1 ∧ 1 - ((i : ℝ) + 1) / d < z 2 ∧
          z 2 ≤ 1 - ((i : ℝ) + α) / d ∧ (z 0 ≤ (i : ℝ) / d → 1 - (i : ℝ) / d < z 1) := by
        rcases hbox with h | h
        · have h0 := h 0; have h1 := h 1; have h2 := h 2; dsimp [lo₁, hi₁] at h0 h1 h2
          exact ⟨h0.1, h0.2.trans (div_le_div_of_nonneg_right (by linarith) hd.le),
            (sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) hd) 1).trans h1.1, h1.2,
            h2.1, h2.2, fun _ ↦ h1.1⟩
        · have h0 := h 0; have h1 := h 1; have h2 := h 2; dsimp [lo₂, hi₂] at h0 h1 h2
          exact ⟨(div_lt_div_of_pos_right (by linarith) hd).trans h0.1, h0.2,
            h1.1, h1.2, h2.1, h2.2, fun hle ↦ absurd hle (not_le_of_gt h0.1)⟩
      rcases hzb with ⟨hz0l, hz0h, hz1l, hz1h, hz2l, hz2h, hcut⟩
      have hi1_r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have him_r : (i : ℝ) + 1 ≤ d := by
        simpa [d, Nat.cast_sub (by omega : 1 ≤ m)] using (Nat.cast_le (α := ℝ)).mpr (by omega :
          i + 1 ≤ m - 1)
      refine ⟨⟨fin3_le (hr.trans ((div_nonneg (by linarith) hd.le).trans hz0l.le))
          (hr.trans ((sub_nonneg.mpr ((div_le_one hd).mpr him_r)).trans hz1l.le))
          (hr.trans ((sub_nonneg.mpr ((div_le_one hd).mpr him_r)).trans hz2l.le)),
          fin3_le hz0h hz1h hz2h⟩, fun q hq _ hzq ↦ ?_⟩
      obtain ⟨hq_ne, hqU⟩ := Finset.mem_erase.mp hq
      rcases mem_typeIVUniformSet_iff.mp hqU with ⟨j, rfl⟩ | ⟨k, rfl⟩
      · rcases lt_trichotomy j.val i with hlt | heq | hgt
        · linarith [show z 0 ≤ (j : ℝ) / d from hzq 0, div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : j.val ≤ i - 1) : (j : ℝ) ≤ (i : ℝ) - 1) hd.le]
        · exact hq_ne (congrArg (typeIVPtA m) (Fin.ext heq))
        · linarith [show z 2 ≤ 1 - (j : ℝ) / d from hzq 2, div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : i + 1 ≤ j.val) : (i : ℝ) + 1 ≤ j) hd.le]
      · rcases lt_trichotomy k.val i with hlt | heq | hgt
        · linarith [show z 0 ≤ (k : ℝ) / d from hzq 0, div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : k.val ≤ i - 1) : (k : ℝ) ≤ (i : ℝ) - 1) hd.le]
        · have hk0 : z 0 ≤ (k : ℝ) / d := hzq 0; have hk1 : z 1 ≤ 1 - (k : ℝ) / d := hzq 1
          rw [show (k : ℝ) = i by exact_mod_cast heq] at hk0 hk1; linarith [hcut hk0]
        · linarith [show z 1 ≤ 1 - (k : ℝ) / d from hzq 1, div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : i + 1 ≤ k.val) : (i : ℝ) + 1 ≤ k) hd.le]
  have hdisj : Disjoint Box₁ Box₂ := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    have hz1 := (h1 0 (Set.mem_univ _)).2; have hz2 := (h2 0 (Set.mem_univ _)).1
    dsimp [hi₁, lo₂] at hz1 hz2; linarith
  have hfin : ∀ a b : Fin 3 → ℝ, MeasureTheory.volume (Set.pi Set.univ fun j ↦
      Set.Ioc (a j) (b j)) ≠ ⊤ := fun _ _ ↦ by
    rw [Real.volume_pi_Ioc]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hi_r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hle1 : lo₁ ≤ hi₁ := fun j ↦ by fin_cases j <;> dsimp [lo₁, hi₁] <;>
    first | exact div_le_div_of_nonneg_right (by linarith) hd.le |
      linarith [div_nonneg (by positivity : (0 : ℝ) ≤ i) hd.le] |
      linarith [div_le_div_of_nonneg_right (by linarith : (i : ℝ) + α ≤ i + 1) hd.le]
  have hle2 : lo₂ ≤ hi₂ := fun j ↦ by fin_cases j <;> dsimp [lo₂, hi₂] <;>
    first | exact div_le_div_of_nonneg_right (by linarith) hd.le |
      linarith [div_nonneg (by positivity : (0 : ℝ) ≤ i + 1) hd.le] |
      linarith [div_le_div_of_nonneg_right (by linarith : (i : ℝ) + α ≤ i + 1) hd.le]
  have hsub2 : (1 - ((i : ℝ) + α) / d) - (1 - ((i : ℝ) + 1) / d) = (1 - α) / d := by
    field_simp [hd.ne']; ring
  have hv1 : MeasureTheory.volume.real Box₁ = (i : ℝ) * (1 - α) / d ^ 3 := by
    rw [MeasureTheory.measureReal_def, Real.volume_pi_Ioc_toReal hle1, Fin.prod_univ_three]
    dsimp [lo₁, hi₁]; rw [sub_sub_cancel, hsub2]; field_simp [hd.ne']; ring
  have hv2 : MeasureTheory.volume.real Box₂ = ((i : ℝ) + 1) * α * (1 - α) / d ^ 3 := by
    rw [MeasureTheory.measureReal_def, Real.volume_pi_Ioc_toReal hle2, Fin.prod_univ_three]
    dsimp [lo₂, hi₂]; rw [sub_sub_cancel, hsub2]; field_simp [hd.ne']; ring
  rw [hvcMax_insert_of_notMem ha'_not, hvMax_insert_sub_eq_volume_sdiff, hdeq,
    MeasureTheory.measureReal_union hdisj (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
      (hfin lo₁ hi₁) (hfin lo₂ hi₂), hv1, hv2]; field_simp [hd.ne']; ring

/-- Hypervolume contribution of `a_i` in `typeIVUniformSet m` is `i / (m - 1) ^ 3`
(`1 ≤ i`, `i + 1 < m`, `r ≤ 0`). -/
theorem typeIV_orig_hvcMax {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i + 1 < m) {r : ℝ}
    (hr : r ≤ 0) :
    hvcMax (typeIVPtA m ⟨i, by omega⟩) (typeIVUniformSet m) ![r, r, r] =
      (i : ℝ) / ((m : ℝ) - 1) ^ 3 := by
  have h0 := typeIV_moved_hvcMax hm hi1 hi2 hr le_rfl zero_lt_one
  have ha_mem : typeIVPtA m ⟨i, by omega⟩ ∈ typeIVUniformSet m :=
    mem_typeIVUniformSet_iff.mpr (Or.inl ⟨⟨i, by omega⟩, rfl⟩)
  have ha_eq : ![((i : ℝ) + 0) / ((m : ℝ) - 1), 1, 1 - ((i : ℝ) + 0) / ((m : ℝ) - 1)] =
      typeIVPtA m ⟨i, by omega⟩ := by ext j; fin_cases j <;> simp [typeIVPtA]
  dsimp only at h0; rw [ha_eq, Finset.insert_erase ha_mem] at h0; simpa using h0

/-- Type IV non-optimality of uniform distributions (`journal_version.tex:394-442`): for `3 ≤ m`
(`μ = 2 * m - 1 > 3`), any interior index `1 ≤ i` with `i + 1 < m`, `r ≤ 0`, and
`0 < α < 1 / (i + 1)`, moving `a_i` toward `a_{i+1}` to `a'_i` strictly increases `hvMax` by
`(-(i + 1) * α ^ 2 + α) / (m - 1) ^ 3 > 0`, so `typeIVUniformSet m` is not hypervolume-optimal
on `typeIVParetoFront`. -/
theorem theorem_4_2_typeIV_uniform_not_optimal {m i : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i)
    (hi2 : i + 1 < m) {r α : ℝ} (hr : r ≤ 0) (hα0 : 0 < α) (hα1 : α < 1 / ((i : ℝ) + 1)) :
    let U := typeIVUniformSet m; let a_i := typeIVPtA m ⟨i, by omega⟩
    let a'_i : Fin 3 → ℝ :=
      ![((i : ℝ) + α) / ((m : ℝ) - 1), 1, 1 - ((i : ℝ) + α) / ((m : ℝ) - 1)]
    let U' := insert a'_i (U.erase a_i)
    (U' : Set (Fin 3 → ℝ)) ⊆ typeIVParetoFront ∧ U'.card = 2 * m - 1 ∧
      hvMax U' ![r, r, r] - hvMax U ![r, r, r] =
        (-((i : ℝ) + 1) * α ^ 2 + α) / ((m : ℝ) - 1) ^ 3 ∧
      hvMax U ![r, r, r] < hvMax U' ![r, r, r] ∧
      ¬ IsHvOptimal typeIVParetoFront ![r, r, r] (2 * m - 1) U := by
  dsimp only; have hd := sub_one_pos (by omega : 2 ≤ m)
  have hi1p : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hα_lt1 : α < 1 := hα1.trans_le ((div_le_one hi1p).mpr (by linarith))
  let U := typeIVUniformSet m; let a_i := typeIVPtA m ⟨i, by omega⟩
  let a'_i : Fin 3 → ℝ := ![((i : ℝ) + α) / ((m : ℝ) - 1), 1, 1 - ((i : ℝ) + α) / ((m : ℝ) - 1)]
  let U' := insert a'_i (U.erase a_i)
  have ha_mem : a_i ∈ U := mem_typeIVUniformSet_iff.mpr (Or.inl ⟨⟨i, by omega⟩, rfl⟩)
  have ha'_not : a'_i ∉ U.erase a_i := typeIV_moved_notMem hm hi1 hi2 hα0.le hα_lt1
  have hU'_sub : (U' : Set (Fin 3 → ℝ)) ⊆ typeIVParetoFront := fun p hp ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpU
    · have hi_m : (i : ℝ) + α ≤ (m : ℝ) - 1 := by
        linarith [show (i : ℝ) + 1 ≤ (m : ℝ) - 1 by
          simpa [Nat.cast_sub (by omega : 1 ≤ m)] using (Nat.cast_le (α := ℝ)).mpr
            (by omega : i + 1 ≤ m - 1)]
      exact mem_typeIVParetoFront_iff.mpr <| Or.inr ⟨div_nonneg (by positivity) hd.le,
        by dsimp [a'_i]; linarith [(div_le_one hd).mpr hi_m], rfl, by dsimp [a'_i]; ring⟩
    · exact typeIVUniformSet_subset (by omega) (Finset.erase_subset _ _ hpU)
  have hU'_card : U'.card = 2 * m - 1 := by
    rw [Finset.card_insert_of_notMem ha'_not, Finset.card_erase_of_mem ha_mem,
      card_typeIVUniformSet (by omega)]; omega
  have hm_eq := typeIV_moved_hvcMax hm hi1 hi2 hr hα0.le hα_lt1
  have ho_eq := typeIV_orig_hvcMax hm hi1 hi2 hr
  have hdiff : hvMax U' ![r, r, r] - hvMax U ![r, r, r] =
      (-((i : ℝ) + 1) * α ^ 2 + α) / ((m : ℝ) - 1) ^ 3 := by
    dsimp only at hm_eq ho_eq
    rw [show hvMax U' ![r, r, r] - hvMax U ![r, r, r] =
      (hvMax U' ![r, r, r] - hvMax (U.erase a_i) ![r, r, r]) -
        (hvMax U ![r, r, r] - hvMax (U.erase a_i) ![r, r, r]) by ring,
      ← hvcMax_insert_of_notMem ha'_not, ← hvcMax_eq_sub, hm_eq, ho_eq]
    field_simp [hd.ne']; ring
  have hpos : 0 < hvMax U' ![r, r, r] - hvMax U ![r, r, r] := by
    rw [hdiff, show -((i : ℝ) + 1) * α ^ 2 + α = α * (1 - ((i : ℝ) + 1) * α) by ring]
    exact div_pos (mul_pos hα0 (by linarith [(lt_div_iff₀ hi1p).mp hα1])) (pow_pos hd 3)
  exact ⟨hU'_sub, hU'_card, hdiff, by linarith, fun hopt ↦
    by linarith [(isHvOptimal_iff.mp hopt).2.2 U' hU'_sub hU'_card]⟩

end TypeIV

end Papers.arxiv_2104_09736
