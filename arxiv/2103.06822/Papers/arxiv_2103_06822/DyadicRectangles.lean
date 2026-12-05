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

public import PaperLib.MeasureTheory.Covering.RectangleUbiquity
public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.MeasureTheory.Geometric.MassTransferenceTree
import PaperLib.MeasureTheory.Geometric.RectangleVitaliPacking
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dyadic-Shell Full-Measure Rectangle Mass Transference

This module proves under standard Lean axioms the full-measure Wang--Wu rectangle-to-rectangle
mass transference principle on `Fin d → ℝ` ($d \ge 1$) for a single sequence of axis-aligned
rectangles `openAxisRect (y k) (fun i ↦ (r k) ^ a i)` (`r k → 0`) covering
`Metric.ball x₀ r₀ ⊆ [0, 1]^d` up to Lebesgue measure zero. Each Cantor round packs disjoint
rectangles via finite $3r$-Vitali covering, places $2\delta_k$-mesh grid balls inside each shrunk
rectangle, and bounds test-ball intersections by dyadic shells `⌊log (1 / r k) / log 2⌋₊`.

## Main declarations

- `Papers.«arxiv-2103.06822».hausdorffMeasure_ball_inter_limsup_openAxisRect_pos`
- `Papers.«arxiv-2103.06822».le_dimH_ball_inter_limsup_openAxisRect_of_pos_shift`

## Source correspondence

- Demi Allen and Baowei Wang, *A note on weighted simultaneous Diophantine approximation on
  manifolds* (`arXiv:2103.06822v1`, `main.tex`, Section 2,
  `\label{rectangles mtp}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Finite $3r$-Vitali Packing and Algebraic/Grid Helpers -/

section VitaliAndGridHelpers

private noncomputable def maxExp {d : ℕ} (hd : 1 ≤ d) (a t : Fin d → ℝ) : ℝ :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i + t i

private noncomputable def minExp {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) : ℝ :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  Finset.univ.inf' Finset.univ_nonempty a

private lemma le_maxExp {d : ℕ} (hd : 1 ≤ d) (a t : Fin d → ℝ) (i : Fin d) :
    a i + t i ≤ maxExp hd a t :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  Finset.le_sup' (fun j ↦ a j + t j) (Finset.mem_univ i)

private lemma minExp_le {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) (i : Fin d) : minExp hd a ≤ a i :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  Finset.inf'_le a (Finset.mem_univ i)

private lemma minExp_pos {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    0 < minExp hd a :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i

private lemma openAxisRect_target_subset_closed {d : ℕ} {y a t : Fin d → ℝ}
    {rk : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1) (ht : ∀ i, 0 ≤ t i) :
    openAxisRect y (fun i ↦ rk ^ (a i + t i)) ⊆ closedAxisRect y (fun i ↦ rk ^ a i) :=
  fun _ hx i ↦ (mem_openAxisRect_iff.mp hx i).le.trans
    (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (by linarith [ht i]))

private lemma closedAxisRect_subset_closedAxisRect_of_meet {d : ℕ}
    {y₁ y₂ R₀ R₁ R₂ : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hmeet : (closedAxisRect y₁ R₁ ∩ Metric.ball y₂ ρ).Nonempty)
    (hbd : ∀ i, R₀ i + R₁ i + ρ ≤ R₂ i) :
    closedAxisRect y₁ R₀ ⊆ closedAxisRect y₂ R₂ := fun w hw i ↦ by
  obtain ⟨v, hv₁, hv₂⟩ := hmeet
  have := abs_le.mp (hw i); have := abs_le.mp (hv₁ i); have := hbd i
  have := abs_lt.mp (by
    simpa [Real.dist_eq] using (dist_pi_lt_iff hρ).mp (Metric.mem_ball.mp hv₂) i)
  rw [abs_le]; constructor <;> linarith

private lemma sum_prod_closedAxisRect_le_closedBall {d : ℕ} (G : Finset ℕ)
    (y : ℕ → Fin d → ℝ) (R : ℕ → Fin d → ℝ) (hR : ∀ k ∈ G, ∀ i, 0 ≤ R k i)
    (hdisj : (G : Set ℕ).PairwiseDisjoint fun k ↦ closedAxisRect (y k) (R k))
    {c : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ k ∈ G, closedAxisRect (y k) (R k) ⊆ Metric.closedBall c ρ) :
    ∑ k ∈ G, ∏ i : Fin d, R k i ≤ ρ ^ d := by
  have hle : ENNReal.ofReal ((2 : ℝ) ^ d * ∑ k ∈ G, ∏ i : Fin d, R k i) ≤
      volume (Metric.closedBall c ρ) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ ↦ hR k hk i),
      Finset.sum_congr rfl fun k hk ↦ (volume_closedAxisRect (y k) (hR k hk)).symm,
      ← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedAxisRect _ _]
    exact measure_mono (iUnion₂_subset hsub)
  rw [Real.volume_pi_closedBall c hρ.le, Fintype.card_fin, mul_pow] at hle
  exact le_of_mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle)
    (by positivity)

private lemma volume_closedAxisRect_smul_add {d : ℕ} (y : Fin d → ℝ) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) (a t : Fin d → ℝ) :
    volume (closedAxisRect y (c • fun i ↦ r ^ (a i + t i))) =
      ENNReal.ofReal ((2 * c) ^ d * (∏ i : Fin d, r ^ a i) * r ^ (∑ i : Fin d, t i)) := by
  have hR : ∀ i, 0 ≤ (c • fun i ↦ r ^ (a i + t i)) i :=
    fun i ↦ mul_nonneg hc (Real.rpow_pos_of_pos hr _).le
  rw [volume_closedAxisRect y hR]
  congr 1; simp_rw [Pi.smul_apply, smul_eq_mul, Real.rpow_add hr, ← mul_assoc]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_sum_of_pos hr t Finset.univ, ← mul_assoc, ← mul_pow]

private lemma finite_rect_vitali_three {d : ℕ} (y : ℕ → Fin d → ℝ) (r : ℕ → ℝ)
    (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ n : ℕ, ∀ I : Finset ℕ, I.card ≤ n → (∀ k ∈ I, 0 < r k) →
      ∃ G ⊆ I,
        (G : Set ℕ).PairwiseDisjoint (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)) ∧
        ⋃ k ∈ I, closedAxisRect (y k) (fun i ↦ (r k) ^ a i) ⊆
          ⋃ g ∈ G, closedAxisRect (y g) ((3 : ℝ) • fun i ↦ (r g) ^ a i) := by
  classical
  intro n; induction n with
  | zero =>
    intro I hc _; obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | succ n ih =>
    intro I hc hr; rcases I.eq_empty_or_nonempty with rfl | hIne
    · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨k₁, hk₁I, hk₁_max⟩ := Finset.exists_max_image I r hIne
    let I' := I.filter fun k ↦ Disjoint (closedAxisRect (y k) (fun i ↦ (r k) ^ a i))
      (closedAxisRect (y k₁) (fun i ↦ (r k₁) ^ a i))
    have hk₁_not : k₁ ∉ I' := fun hm ↦ Set.disjoint_left.mp (Finset.mem_filter.mp hm).2
      (self_mem_closedAxisRect fun i ↦ (Real.rpow_pos_of_pos (hr k₁ hk₁I) _).le)
      (self_mem_closedAxisRect fun i ↦ (Real.rpow_pos_of_pos (hr k₁ hk₁I) _).le)
    have hI'_card : I'.card ≤ n := by
      have h1 := Finset.card_le_card fun k hk ↦
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hk hk₁_not, (Finset.mem_filter.mp hk).1⟩
      have h2 := Finset.card_erase_of_mem hk₁I; omega
    obtain ⟨G', hG'I', hG'disj, hG'cov⟩ :=
      ih I' hI'_card fun k hk ↦ hr k (Finset.mem_filter.mp hk).1
    refine ⟨insert k₁ G',
      Finset.insert_subset_iff.mpr ⟨hk₁I, hG'I'.trans (Finset.filter_subset _ _)⟩,
      Finset.coe_insert k₁ G' ▸ hG'disj.insert
        fun g hg _ ↦ ((Finset.mem_filter.mp (hG'I' hg)).2).symm,
      iUnion₂_subset fun k hk x hx ↦ ?_⟩
    by_cases hk' : k ∈ I'
    · exact (iUnion₂_subset fun g hg z hz ↦
        mem_iUnion₂.mpr ⟨g, Finset.mem_insert_of_mem hg, hz⟩) (hG'cov (mem_biUnion hk' hx))
    · obtain ⟨z, hzk, hzk₁⟩ :=
        Set.not_disjoint_iff.mp fun hd ↦ hk' (Finset.mem_filter.mpr ⟨hk, hd⟩)
      refine mem_iUnion₂.mpr
        ⟨k₁, Finset.mem_insert_self _ _, mem_closedAxisRect_iff.mpr fun i ↦ ?_⟩
      have := Real.rpow_le_rpow (hr k hk).le (hk₁_max k hk) (ha i).le
      have := abs_le.mp (mem_closedAxisRect_iff.mp hx i)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hzk i)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hzk₁ i)
      rw [Pi.smul_apply, smul_eq_mul, abs_le]; constructor <;> linarith

private lemma list_sum_map_flatMap_nodup {α β : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (g : α → List β) (w : β → ℝ) :
    ((l.flatMap g).map w).sum = ∑ a ∈ l.toFinset, ((g a).map w).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hl.1]), ih hl.2]

private lemma sum_sublist_flatMap {α β : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (g : α → List β) (w : β → ℝ) {S : List β} (hS : S.Sublist (l.flatMap g)) :
    ∃ S_of : α → List β, (∀ a ∈ l, (S_of a).Sublist (g a) ∧ ∀ b ∈ S_of a, b ∈ S) ∧
      (S.map w).sum = ∑ a ∈ l.toFinset, ((S_of a).map w).sum := by
  induction l generalizing S with
  | nil =>
    rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS; exact ⟨fun _ ↦ [], by simp, by simp⟩
  | cons a as ih =>
    rw [List.nodup_cons] at hl; rw [List.flatMap_cons] at hS
    obtain ⟨T₁, T₂, rfl, hT₁, hT₂⟩ := List.sublist_append_iff.mp hS
    obtain ⟨S_of', hS_of', hsum'⟩ := ih hl.2 hT₂
    refine ⟨fun x ↦ if x = a then T₁ else S_of' x, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact ⟨by simpa, fun b hb ↦ List.mem_append_left T₂ (by simpa using hb)⟩
      · have hne : x ≠ a := fun h ↦ hl.1 (h ▸ hxs); simp only [hne, ↓reduceIte]
        exact ⟨(hS_of' x hxs).1, fun b hb ↦ List.mem_append_right T₁ ((hS_of' x hxs).2 b hb)⟩
    · rw [List.toFinset_cons, Finset.sum_insert (by simp [hl.1])]
      have hcon : ∑ x ∈ as.toFinset, (((if x = a then T₁ else S_of' x).map w).sum) =
          ∑ x ∈ as.toFinset, ((S_of' x).map w).sum := Finset.sum_congr rfl fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ hl.1 (h ▸ List.mem_toFinset.mp hx); simp [hne]
      simp [hcon, ← hsum']

private lemma sum_filter_ne_nil {β : Type*} (G : Finset ℕ) (S_of : ℕ → List β) (w : β → ℝ)
    [DecidablePred fun k ↦ S_of k ≠ []] :
    ∑ k ∈ G, ((S_of k).map w).sum =
      ∑ k ∈ G.filter (fun k ↦ S_of k ≠ []), ((S_of k).map w).sum :=
  (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ by
    have : S_of k = [] := by by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
    simp [this]).symm

private lemma scale_sublist_sum_le {d : ℕ} {α : ℝ} (hα : α ≤ 1)
    {S : List ((Fin d → ℝ) × ℝ × ℝ)} (hnn : ∀ b ∈ S, 0 ≤ b.2.2) :
    ((S.map fun b ↦ (b.1, b.2.1, α * b.2.2)).map (·.2.2)).sum ≤ (S.map (·.2.2)).sum := by
  induction S with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_of_le_one_left (hnn b (List.mem_cons_self ..)) hα)
      (ih fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx))

private lemma wangWu_u_le_rpow {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) {rk : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1) :
    (4 : ℝ)⁻¹ ^ d * (rk ^ maxExp hd a t) ^ d * (∏ i : Fin d, rk ^ a i) /
      (∏ i : Fin d, rk ^ (a i + t i)) ≤ (rk ^ maxExp hd a t / 4) ^ wangWuDim a t := by
  let A := maxExp hd a t; let s := wangWuDim a t
  have hA : 0 < A := (by linarith [ha ⟨0, hd⟩, ht ⟨0, hd⟩] :
    0 < a ⟨0, hd⟩ + t ⟨0, hd⟩).trans_le (le_maxExp hd a t ⟨0, hd⟩)
  have h4 : (4 : ℝ)⁻¹ ^ d ≤ (4 : ℝ)⁻¹ ^ s := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (wangWuDim_pos_and_le_dim hd ha ht).2
  have hcand : wangWuCandidate a t A = d - (∑ i : Fin d, t i) / A := by
    rw [wangWuCandidate_eq_sum_min_max hA ht]
    have hterm : ∀ j, min 1 (max (a j / A) (1 - t j / A)) = 1 - t j / A := fun j ↦ by
      rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA]
                           exact le_maxExp hd a t j),
        min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA.le))]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have hexp : s * A ≤ (d : ℝ) * A - ∑ i : Fin d, t i := by
    have h := mul_le_mul_of_nonneg_right ((wangWuDim_le_candidate ha ht hA).trans_eq hcand) hA.le
    rwa [sub_mul, div_mul_cancel₀ _ hA.ne'] at h
  have hpow : (rk ^ A) ^ d * (∏ i, rk ^ a i) / (∏ i, rk ^ (a i + t i)) ≤ (rk ^ A) ^ s := by
    rw [← Real.rpow_natCast (rk ^ A) d, ← Real.rpow_mul hrk0.le, mul_comm A d,
      ← Real.rpow_sum_of_pos hrk0 a Finset.univ,
      ← Real.rpow_sum_of_pos hrk0 (fun i ↦ a i + t i) Finset.univ,
      ← Real.rpow_add hrk0, ← Real.rpow_sub hrk0, show (d : ℝ) * A + ∑ x, a x -
        ∑ x, (a x + t x) = (d : ℝ) * A - ∑ i, t i by rw [Finset.sum_add_distrib]; ring]
    exact (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hexp).trans_eq
      (by rw [← Real.rpow_mul hrk0.le, mul_comm])
  rw [mul_assoc (4⁻¹ ^ d), mul_div_assoc (4⁻¹ ^ d)]
  exact (mul_le_mul h4 hpow (by positivity) (by positivity)).trans_eq
    (by rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) (by positivity)])

private lemma wangWu_coord_count_bound {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) {rk ρ : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∏ i : Fin d, max 1 (ρ / rk ^ a i) * min (rk ^ (a i + t i)) ρ / rk ^ (a i + t i) *
      rk ^ a i) ≤ ρ ^ wangWuDim a t := by
  let A : ℝ := Real.log ρ / Real.log rk
  have hlog_rk : Real.log rk < 0 := Real.log_neg hrk0 hrk1
  have hA_pos : 0 < A := div_pos_of_neg_of_neg (Real.log_neg hρ0 hρ1) hlog_rk
  have hrkA : rk ^ A = ρ := by
    rw [Real.rpow_def_of_pos hrk0,
      show Real.log rk * A = Real.log ρ by dsimp only [A]; field_simp [hlog_rk.ne]]
    exact Real.exp_log hρ0
  have hfactor : ∀ i : Fin d,
      max 1 (ρ / rk ^ a i) * min (rk ^ (a i + t i)) ρ / rk ^ (a i + t i) * rk ^ a i =
        rk ^ (A * min 1 (max (a i / A) (1 - t i / A))) := fun i ↦ by
    have hrka : 0 < rk ^ a i := Real.rpow_pos_of_pos hrk0 _
    have hrkat : 0 < rk ^ (a i + t i) := Real.rpow_pos_of_pos hrk0 _
    by_cases hAa : A ≤ a i
    · have h1 : rk ^ a i ≤ ρ := hrkA ▸ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hAa
      have h2 : rk ^ (a i + t i) ≤ rk ^ a i :=
        Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (by linarith [ht i])
      rw [max_eq_right ((one_le_div hrka).mpr h1), min_eq_left (h2.trans h1),
        min_eq_left (((one_le_div hA_pos).mpr hAa).trans (le_max_left _ _)), mul_one, hrkA]
      field_simp [hrka.ne', hrkat.ne']
    · push Not at hAa
      rw [max_eq_left ((div_lt_one hrka).mpr
        (hrkA ▸ Real.rpow_lt_rpow_of_exponent_gt hrk0 hrk1 hAa)).le, one_mul]
      by_cases hAat : A < a i + t i
      · rw [min_eq_left (hrkA ▸ Real.rpow_lt_rpow_of_exponent_gt hrk0 hrk1 hAat).le,
          max_eq_left (by rw [sub_le_iff_le_add, ← add_div, one_le_div hA_pos]; exact hAat.le),
          min_eq_right ((div_lt_one hA_pos).mpr hAa).le, mul_div_cancel₀ _ hA_pos.ne',
          div_self hrkat.ne', one_mul]
      · push Not at hAat
        rw [min_eq_right (hrkA ▸ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hAat),
          max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA_pos]; exact hAat),
          min_eq_right (sub_le_self 1 (div_nonneg (ht i) hA_pos.le)),
          show A * (1 - t i / A) = A - t i by field_simp [hA_pos.ne'],
          Real.rpow_sub hrk0, hrkA, Real.rpow_add hrk0, div_mul_eq_mul_div]
        field_simp [hrka.ne', (Real.rpow_pos_of_pos hrk0 (t i)).ne']
  simp_rw [hfactor]
  rw [← Real.rpow_sum_of_pos hrk0, ← Finset.mul_sum, ← wangWuCandidate_eq_sum_min_max hA_pos ht]
  exact (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le
    (mul_le_mul_of_nonneg_left (wangWuDim_le_candidate ha ht hA_pos) hA_pos.le)).trans_eq
    (by rw [Real.rpow_mul hrk0.le, hrkA])

private lemma sublist_rad_le_of_pairwise_three_disjoint {d : ℕ}
    {l S : List ((Fin d → ℝ) × ℝ × ℝ)} (hS : S.Sublist l)
    (hpw : l.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))))
    (hS_len : 2 ≤ S.length) {y : Fin d → ℝ} {ρ : ℝ}
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hpos : ∀ b ∈ l, 0 < b.2.1) : ∀ b ∈ S, b.2.1 ≤ ρ := by
  have hSpw := hpw.sublist hS
  intro b₁ hb₁; by_contra hlt; push Not at hlt
  have hex : ∃ b₂ ∈ S, Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1))
      (Metric.closedBall b₂.1 (3 * b₂.2.1)) := by
    rcases S with _ | ⟨a, _ | ⟨c, rest⟩⟩ <;> try (simp at hS_len; done)
    rw [List.pairwise_cons] at hSpw
    rcases List.mem_cons.mp hb₁ with rfl | hb₁t
    · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_self ..), hSpw.1 c (List.mem_cons_self ..)⟩
    · exact ⟨a, List.mem_cons_self .., (hSpw.1 b₁ hb₁t).symm⟩
  obtain ⟨b₂, hb₂, hdisj⟩ := hex
  obtain ⟨v₁, hv₁B, hv₁y⟩ := hmeet b₁ hb₁; obtain ⟨v₂, hv₂B, hv₂y⟩ := hmeet b₂ hb₂
  rw [Metric.mem_closedBall] at hv₁B hv₂B; rw [Metric.mem_ball] at hv₁y hv₂y
  have hb₂_pos : 0 < b₂.2.1 := hpos b₂ (hS.subset hb₂)
  refine Set.disjoint_left.mp hdisj ?_ (Metric.closedBall_subset_closedBall (by linarith) hv₂B)
  rw [Metric.mem_closedBall]
  linarith [(dist_triangle v₂ y v₁).trans (add_le_add hv₂y.le (dist_comm v₁ y ▸ hv₁y.le)),
    dist_triangle v₂ v₁ b₁.1]

private lemma exists_shifted_ball_subset_closedBall {d : ℕ} {x₀ c : Fin d → ℝ}
    {R_K r_L : ℝ} (hc : c ∈ Metric.closedBall x₀ R_K) (hr_L : 0 < r_L) (hr_le : r_L ≤ R_K) :
    ∃ c' : Fin d → ℝ,
      Metric.closedBall c' (r_L / 8) ⊆ Metric.closedBall x₀ R_K ∧
      Metric.closedBall c' (r_L / 8) ⊆ Metric.ball c (r_L / 2) := by
  let c' : Fin d → ℝ := fun i ↦ if c i ≤ x₀ i then c i + r_L / 8 else c i - r_L / 8
  have hci : ∀ i, |c i - x₀ i| ≤ R_K := fun i ↦ by
    simpa [Real.dist_eq] using (dist_pi_le_iff (by linarith)).mp (Metric.mem_closedBall.mp hc) i
  refine ⟨c', fun w hw ↦ ?_, fun w hw ↦ ?_⟩ <;>
    [rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)];
     rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]] <;> intro i
  · have hwi := (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hw) i
    rw [Real.dist_eq, abs_le] at hwi ⊢; have := abs_le.mp (hci i)
    by_cases h : c i ≤ x₀ i <;> simp only [c', h, ↓reduceIte] at hwi <;> constructor <;> linarith
  · have hwi := (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hw) i
    rw [Real.dist_eq] at hwi ⊢; rw [abs_le] at hwi; rw [abs_lt]
    by_cases h : c i ≤ x₀ i <;> simp only [c', h, ↓reduceIte] at hwi <;> constructor <;> linarith

end VitaliAndGridHelpers

/-! ### Grid Children, Multi-Round Extraction, and Dyadic-Shell Bounds -/

section DyadicRoundsAndShells

private noncomputable def rectCh {d : ℕ} (hd : 1 ≤ d) (a t : Fin d → ℝ) (y : ℕ → Fin d → ℝ)
    (r : ℕ → ℝ) (k : ℕ) : List ((Fin d → ℝ) × ℝ × ℝ) :=
  let R' : Fin d → ℝ := fun i ↦ (r k) ^ (a i + t i)
  let δ : ℝ := (r k) ^ maxExp hd a t
  let u : ℝ := (4 : ℝ)⁻¹ ^ d * δ ^ d * (∏ i : Fin d, (r k) ^ a i) / (∏ i : Fin d, R' i)
  (Finset.univ : Finset (∀ i : Fin d, Fin (Nat.floor (R' i / δ)))).toList.map
    fun q ↦ (rectGridPt (y k) R' δ q, δ / 4, u)

private noncomputable def dyadicShellConst {d : ℕ} (hd : 1 ≤ d) (a t : Fin d → ℝ) (s : ℝ) : ℝ :=
  ((18 / 4 : ℝ) ^ d * ∏ i : Fin d, (2 + (2 : ℝ) ^ a i) * (2 : ℝ) ^ (2 * a i + t i)) *
    max 1 ((minExp hd a * Real.log 2)⁻¹ / (wangWuDim a t - s))

private lemma dyadicShellConst_nonneg {d : ℕ} (hd : 1 ≤ d) (a t : Fin d → ℝ) (s : ℝ) :
    0 ≤ dyadicShellConst hd a t s :=
  mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos two_pos _).le))
    (zero_le_one.trans (le_max_left _ _))

private lemma dyadic_shell_rk_bounds {rk : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1) {m : ℕ}
    (hm : Nat.floor (Real.log (1 / rk) / Real.log 2) = m) :
    (2 : ℝ)⁻¹ ^ (m + 1) < rk ∧ rk ≤ 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlo : (m : ℝ) * Real.log 2 ≤ Real.log (1 / rk) := (le_div_iff₀ hlog2).mp
    (hm ▸ Nat.floor_le (div_nonneg (Real.log_pos ((one_lt_div hrk0).mpr hrk1)).le hlog2.le))
  have hhi : Real.log (1 / rk) < ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    push_cast; exact (div_lt_iff₀ hlog2).mp (hm ▸ Nat.lt_floor_add_one _)
  have hexp_lo : (2 : ℝ) ^ m ≤ 1 / rk := by
    have h := Real.exp_le_exp.mpr hlo
    rwa [Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (div_pos one_pos hrk0)] at h
  have hexp_hi : 1 / rk < (2 : ℝ) ^ (m + 1) := by
    have h := Real.exp_lt_exp.mpr hhi
    rwa [Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (div_pos one_pos hrk0)] at h
  refine ⟨?_, ?_⟩
  · rw [inv_pow]; simpa only [one_div, inv_inv] using
      (inv_lt_inv₀ (by positivity) (div_pos one_pos hrk0)).mpr hexp_hi
  · rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, inv_pow]
    simpa only [one_div, inv_inv] using
      (inv_le_inv₀ (div_pos one_pos hrk0) (by positivity)).mpr hexp_lo

variable {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < t i)
variable {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ}
include hd ha ht

private lemma rectCh_props {k : ℕ} (hrk0 : 0 < r k) (hrk1 : r k < 1) :
    let ch := rectCh hd a t y r k
    ch.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) ∧
    (∀ b ∈ ch, 0 < b.2.2 ∧ b.2.2 ≤ ((r k) ^ maxExp hd a t / 4) ^ wangWuDim a t ∧
      b.2.1 = (r k) ^ maxExp hd a t / 4 ∧
      Metric.closedBall b.1 (3 * b.2.1) ⊆ openAxisRect (y k) (fun i ↦ (r k) ^ (a i + t i))) ∧
    (8 : ℝ)⁻¹ ^ d * (∏ i : Fin d, (r k) ^ a i) ≤ (ch.map (·.2.2)).sum ∧
    (∀ (y_test : Fin d → ℝ) (ρ : ℝ) (S_k : List ((Fin d → ℝ) × ℝ × ℝ)),
      (r k) ^ maxExp hd a t / 4 ≤ ρ → S_k.Sublist ch →
      (∀ b ∈ S_k, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty) →
      (S_k.map (·.2.2)).sum ≤ (18 / 4 : ℝ) ^ d * (∏ i : Fin d, (r k) ^ a i) *
        ∏ i : Fin d, (min ((r k) ^ (a i + t i)) ρ / (r k) ^ (a i + t i))) := by
  intro ch
  let R : Fin d → ℝ := fun i ↦ (r k) ^ a i; let R' : Fin d → ℝ := fun i ↦ (r k) ^ (a i + t i)
  let δ : ℝ := (r k) ^ maxExp hd a t
  let u : ℝ := (4 : ℝ)⁻¹ ^ d * δ ^ d * (∏ i : Fin d, R i) / (∏ i : Fin d, R' i)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hrk0 _
  have hR0 : ∀ i, 0 < R i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
  have hR'0 : ∀ i, 0 < R' i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
  have hδ_le : ∀ i, δ ≤ R' i :=
    fun i ↦ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (le_maxExp hd a t i)
  have hR'_le : ∀ i, R' i ≤ R i :=
    fun i ↦ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (by linarith [ht i])
  have hpR' : 0 < ∏ i : Fin d, R' i := Finset.prod_pos fun i _ ↦ hR'0 i
  have hpR : 0 < ∏ i : Fin d, R i := Finset.prod_pos fun i _ ↦ hR0 i
  have hu0 : 0 < u := by positivity
  obtain ⟨hsum, hq, hmem, hpw, -⟩ := rectRound_children_props ({y k} : Finset (Fin d → ℝ))
    R R' hδ0 hu0.le hR0 hδ_le hR'_le (by simp)
  have hch_eq : ({y k} : Finset (Fin d → ℝ)).toList.flatMap (fun z ↦
      (Finset.univ : Finset (∀ i : Fin d, Fin ⌊R' i / δ⌋₊)).toList.map
        fun q ↦ (rectGridPt z R' δ q, δ / 4, u)) = ch := by
    rw [Finset.toList_singleton, List.flatMap_singleton]; rfl
  rw [hch_eq] at hsum hmem hpw; rw [Finset.card_singleton, Nat.cast_one, one_mul] at hsum
  refine ⟨hpw, fun b hb ↦ ?_, ?_, fun y_test ρ S_k hρ hSk hmeet ↦ ?_⟩
  · obtain ⟨hbu, hbr, z, hz, hsub⟩ := hmem b hb; rw [Finset.mem_singleton.mp hz] at hsub
    exact ⟨hbu ▸ hu0, hbu ▸ wangWu_u_le_rpow hd ha (fun i ↦ (ht i).le) hrk0 hrk1, hbr, hbr ▸ hsub⟩
  · rw [hsum]; refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq hu0.le)
    dsimp only [u, R]; rw [show (8 : ℝ)⁻¹ ^ d = (2 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹ ^ d by
      rw [← mul_pow]; norm_num]; field_simp [hpR'.ne', hδ0.ne']
  · have hρ0 : 0 < ρ := (by positivity : 0 < δ / 4).trans_le hρ
    have hbd := (rectRound_children_props ({y k} : Finset (Fin d → ℝ))
      (fun i ↦ max (R' i) ρ) R' hδ0 hu0.le (fun i ↦ lt_max_of_lt_left (hR'0 i)) hδ_le
      (fun i ↦ le_max_left _ _) (by simp)).2.2.2.2 y_test ρ S_k hρ (hch_eq ▸ hSk) hmeet
    have hmax1 : ∀ i, max 1 (ρ / max (R' i) ρ) = 1 := fun i ↦
      max_eq_left ((div_le_one (lt_max_of_lt_right hρ0)).mpr (le_max_right _ _))
    refine hbd.trans_eq ?_
    simp only [hmax1, Finset.prod_const_one, mul_one, u, R, R', Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (18 / 4 : ℝ) ^ d = 18 ^ d * (4 : ℝ)⁻¹ ^ d by rw [div_eq_mul_inv, mul_pow]]
    field_simp [hpR'.ne', hδ0.ne']

private lemma rect_meet_of_child_meet {k : ℕ} (hrk0 : 0 < r k) (hrk1 : r k < 1)
    {y_test : Fin d → ℝ} {ρ : ℝ} {S_k : List ((Fin d → ℝ) × ℝ × ℝ)}
    (hSk : S_k.Sublist (rectCh hd a t y r k)) (hne : S_k ≠ [])
    (hmeet : ∀ b ∈ S_k, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty) :
    (closedAxisRect (y k) (fun i ↦ (r k) ^ a i) ∩ Metric.ball y_test ρ).Nonempty := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil S_k hne; obtain ⟨v, hvB, hvV⟩ := hmeet b hb
  obtain ⟨-, -, hbr, hb_sub⟩ := (rectCh_props hd ha ht hrk0 hrk1).2.1 b (hSk.subset hb)
  have : 0 < b.2.1 := hbr ▸ div_pos (Real.rpow_pos_of_pos hrk0 _) (by norm_num)
  exact ⟨v, openAxisRect_target_subset_closed hrk0 hrk1 (fun i ↦ (ht i).le)
    (hb_sub (Metric.closedBall_subset_closedBall (by linarith) hvB)), hvV⟩

private lemma exists_dyadic_vitali_pack (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {c' : Fin d → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hnull_B' : volume (Metric.ball c' (r_L / 16) \
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ a i)) Filter.atTop) = 0)
    {C_prev : Set (Fin d → ℝ)}
    (hC_vol : volume C_prev ≤ ENNReal.ofReal (1 / 4) * volume (Metric.ball c' (r_L / 16)))
    (m₀ : ℕ) {η_rad η_vol : ℝ} (hη_rad : 0 < η_rad) (hη_vol : 0 < η_vol) :
    ∃ G : Finset ℕ,
      (∀ k ∈ G, m₀ ≤ k ∧ 0 < r k ∧ r k < 1 ∧ ∀ i, (r k) ^ a i ≤ min η_rad (r_L / 32)) ∧
      (G : Set ℕ).PairwiseDisjoint (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)) ∧
      (∀ k ∈ G,
        (openAxisRect (y k) (fun i ↦ (r k) ^ a i) ∩
          (Metric.ball c' (r_L / 16) \ C_prev)).Nonempty ∧
        closedAxisRect (y k) (fun i ↦ (r k) ^ a i) ⊆ Metric.closedBall c' (r_L / 8)) ∧
      volume (⋃ k ∈ G, closedAxisRect (y k) ((2 : ℝ) • fun i ↦ (r k) ^ (a i + t i))) ≤
        ENNReal.ofReal η_vol ∧
      (1 / (2 * 48 ^ d) : ℝ) * r_L ^ d ≤ ∑ k ∈ G, ∏ i : Fin d, (r k) ^ a i := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpow : ∀ {e : ℝ}, 0 < e → Filter.Tendsto (fun k ↦ (r k) ^ e) Filter.atTop (𝓝 0) :=
    fun {e} he ↦ by simpa [Function.comp_def, Real.zero_rpow he.ne'] using
      ((Real.continuous_rpow_const he.le).tendsto 0).comp hr_tend
  have hvol_t := (hpow (Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty)).const_mul
    ((r_L / 4) ^ d * 2 ^ d); rw [mul_zero] at hvol_t
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop m₀).and
    ((hr_tend.eventually (gt_mem_nhds one_pos)).and (((hpow (minExp_pos hd ha)).eventually
      (gt_mem_nhds (lt_min hη_rad (by positivity : 0 < r_L / 32)))).and
        (hvol_t.eventually (gt_mem_nhds hη_vol)))))
  let B' := Metric.ball c' (r_L / 16)
  have hB'_eq : volume B' = ENNReal.ofReal ((r_L / 8) ^ d) := by
    dsimp only [B']; rw [Real.volume_pi_ball c' (by positivity), Fintype.card_fin]; congr 1; ring
  let U : ℕ → Set (Fin d → ℝ) := fun M ↦
    B' ∩ ⋃ k ∈ Finset.Ico m₁ M, openAxisRect (y k) (fun i ↦ (r k) ^ a i)
  have hU_vol : volume (⋃ M, U M) = volume B' := by
    refine le_antisymm (measure_mono (iUnion_subset fun _ ↦ inter_subset_left)) ?_
    let W := Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ a i)) Filter.atTop
    have hle := (measure_mono (μ := volume) fun x (hx : x ∈ B') ↦ by
      by_cases hxW : x ∈ W <;> [exact Or.inl ⟨hx, hxW⟩; exact Or.inr ⟨hx, hxW⟩]).trans
        (measure_union_le (B' ∩ W) (B' \ W))
    rw [hnull_B', add_zero] at hle
    exact hle.trans (measure_mono fun x ⟨hxB, hxW⟩ ↦ by
      obtain ⟨k, hxk, hk_ge⟩ := ((Filter.mem_limsup_iff_frequently_mem.mp hxW).and_eventually
        (Filter.eventually_ge_atTop m₁)).exists
      exact mem_iUnion.mpr ⟨k + 1, hxB, mem_iUnion₂.mpr
        ⟨k, Finset.mem_Ico.mpr ⟨hk_ge, Nat.lt_succ_self k⟩, hxk⟩⟩)
  have hlt34 : ENNReal.ofReal (3 / 4) * volume B' < volume B' := by
    rw [hB'_eq, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by nlinarith [show (0 : ℝ) < (r_L / 8) ^ d by positivity])
  have hU_tend := tendsto_measure_iUnion_atTop (μ := volume) (s := U) fun _ _ hM ↦
    inter_subset_inter_right _ (biUnion_subset_biUnion_left fun _ hk ↦
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.trans_le hM⟩)
  rw [hU_vol] at hU_tend
  obtain ⟨M, hM⟩ := (hU_tend.eventually (lt_mem_nhds hlt34)).exists
  let I := (Finset.Ico m₁ M).filter fun k ↦
    (openAxisRect (y k) (fun i ↦ (r k) ^ a i) ∩ (B' \ C_prev)).Nonempty
  have hvol_I : ENNReal.ofReal (1 / 2) * volume B' ≤
      volume (⋃ k ∈ I, closedAxisRect (y k) (fun i ↦ (r k) ^ a i)) := by
    have hcov : U M ⊆ (⋃ k ∈ I, closedAxisRect (y k) (fun i ↦ (r k) ^ a i)) ∪ C_prev := by
      rintro x ⟨hxB, hxU⟩; by_cases hxC : x ∈ C_prev
      · exact Or.inr hxC
      · rcases mem_iUnion₂.mp hxU with ⟨k, hkI, hxk⟩
        exact Or.inl (mem_biUnion (Finset.mem_filter.mpr ⟨hkI, x, hxk, hxB, hxC⟩)
          (openAxisRect_subset_closedAxisRect _ _ hxk))
    have hle := hM.le.trans ((measure_mono hcov).trans (measure_union_le _ C_prev))
    rw [show ENNReal.ofReal (3 / 4) * volume B' = ENNReal.ofReal (1 / 2) * volume B' +
      ENNReal.ofReal (1 / 4) * volume B' by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at hle
    exact ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hB'_eq]; exact ENNReal.ofReal_ne_top))
      (hle.trans (add_le_add le_rfl hC_vol))
  obtain ⟨G, hGI, hG_disj, hG_cov⟩ :=
    finite_rect_vitali_three y r a ha I.card I le_rfl fun k _ ↦ hr_pos k
  have hG_props : ∀ k ∈ G, m₀ ≤ k ∧ 0 < r k ∧ r k < 1 ∧
      ∀ i, (r k) ^ a i ≤ min η_rad (r_L / 32) := fun k hk ↦ by
    have hsp := hm₁ k (Finset.mem_Ico.mp (Finset.mem_filter.mp (hGI hk)).1).1
    exact ⟨hsp.1, hr_pos k, hsp.2.1, fun i ↦
      (Real.rpow_le_rpow_of_exponent_ge (hr_pos k) hsp.2.1.le (minExp_le hd a i)).trans
        hsp.2.2.1.le⟩
  have hG_ball : ∀ k ∈ G, (openAxisRect (y k) (fun i ↦ (r k) ^ a i) ∩ (B' \ C_prev)).Nonempty ∧
      closedAxisRect (y k) (fun i ↦ (r k) ^ a i) ⊆ Metric.closedBall c' (r_L / 8) := fun k hk ↦ by
    have hmeet := (Finset.mem_filter.mp (hGI hk)).2
    refine ⟨hmeet, fun w hw ↦ ?_⟩; obtain ⟨p, hpR, hpB, -⟩ := hmeet
    have hsub := closedAxisRect_subset_closedAxisRect_of_meet (R₂ := fun _ ↦ r_L / 8)
      (by positivity : 0 < r_L / 16) ⟨p, openAxisRect_subset_closedAxisRect _ _ hpR, hpB⟩
      (fun i ↦ by linarith [(hG_props k hk).2.2.2 i, min_le_right η_rad (r_L / 32)]) hw
    exact Metric.mem_closedBall.mpr ((dist_pi_le_iff (by positivity)).mpr fun i ↦ by
      simpa [Real.dist_eq] using hsub i)
  have hvol_G : ∑ k ∈ G, (2 : ℝ) ^ d * ∏ i : Fin d, (r k) ^ a i ≤ (r_L / 4) ^ d := by
    have hsum := sum_prod_closedAxisRect_le_closedBall G y (fun k i ↦ (r k) ^ a i)
      (fun k _ i ↦ (Real.rpow_pos_of_pos (hr_pos k) _).le) hG_disj (by positivity)
      fun k hk ↦ (hG_ball k hk).2
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by rw [← mul_pow]; congr 1; ring)
  refine ⟨G, hG_props, hG_disj, hG_ball, (measure_biUnion_finset_le G _).trans ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun k _ ↦
        volume_closedAxisRect_smul_add (y k) zero_le_two (hr_pos k) a t,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hr_pos k) _).le))
        (Real.rpow_nonneg (hr_pos k).le _)]
    simp_rw [show (2 * (2 : ℝ)) ^ d = 2 ^ d * 2 ^ d by rw [← mul_pow]]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ k ∈ G, 2 ^ d * 2 ^ d * (∏ i, (r k) ^ a i) * (r k) ^ (∑ i, t i)
        ≤ ∑ k ∈ G, ((2 : ℝ) ^ d * ∏ i, (r k) ^ a i) * (η_vol / (r_L / 4) ^ d) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hle := (hm₁ k (Finset.mem_Ico.mp (Finset.mem_filter.mp (hGI hk)).1).1).2.2.2
            have hp : 0 ≤ (2 : ℝ) ^ d * ∏ i, (r k) ^ a i := mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hr_pos k) _).le)
            calc (2 : ℝ) ^ d * 2 ^ d * (∏ i, (r k) ^ a i) * (r k) ^ (∑ i, t i)
                = ((2 : ℝ) ^ d * ∏ i, (r k) ^ a i) * (2 ^ d * (r k) ^ (∑ i, t i)) := by ring
              _ ≤ ((2 : ℝ) ^ d * ∏ i, (r k) ^ a i) * (η_vol / (r_L / 4) ^ d) :=
                  mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by linarith)) hp
      _ = (∑ k ∈ G, (2 : ℝ) ^ d * ∏ i, (r k) ^ a i) * (η_vol / (r_L / 4) ^ d) :=
          (Finset.sum_mul ..).symm
      _ ≤ (r_L / 4) ^ d * (η_vol / (r_L / 4) ^ d) :=
          mul_le_mul_of_nonneg_right hvol_G (div_nonneg hη_vol.le (by positivity))
      _ = η_vol := mul_div_cancel₀ _ (by positivity)
  · have hcov_vol : ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 8) ^ d) ≤
        ENNReal.ofReal (6 ^ d * ∑ k ∈ G, ∏ i : Fin d, (r k) ^ a i) := by
      rw [ENNReal.ofReal_mul (by norm_num), ← hB'_eq, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hr_pos k) _).le, Finset.mul_sum]
      refine hvol_I.trans ((measure_mono hG_cov).trans ((measure_biUnion_finset_le G _).trans ?_))
      exact Finset.sum_le_sum fun k _ ↦ le_of_eq (by
        simpa [add_zero, Real.rpow_zero, mul_one,
          show (2 * (3 : ℝ)) ^ d = 6 ^ d by norm_num] using
          volume_closedAxisRect_smul_add (y k) (by norm_num : (0 : ℝ) ≤ 3) (hr_pos k) a 0)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun i _ ↦
        (Real.rpow_pos_of_pos (hr_pos k) _).le))).mp hcov_vol
    have h48 : (1 / 2 : ℝ) * (r_L / 8) ^ d = ((1 / (2 * 48 ^ d) : ℝ) * r_L ^ d) * 6 ^ d := by
      rw [div_pow, show (48 : ℝ) ^ d = 8 ^ d * 6 ^ d by rw [← mul_pow]; norm_num]; field_simp
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 6 ^ d)

private lemma exists_dyadic_rounds (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {c' : Fin d → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hnull_B' : volume (Metric.ball c' (r_L / 16) \
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ a i)) Filter.atTop) = 0)
    (m₀ T : ℕ) :
    ∃ (rounds : List (Finset ℕ)) (η_rad : ℝ),
      rounds.length = T ∧ 0 < η_rad ∧
      (∀ G ∈ rounds, ∀ k ∈ G, η_rad ≤ (r k) ^ maxExp hd a t / 8) ∧
      volume (⋃ G ∈ rounds, ⋃ k ∈ G,
        closedAxisRect (y k) ((2 : ℝ) • fun i ↦ (r k) ^ (a i + t i))) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * (r_L / 8) ^ d * (1 - (2 : ℝ)⁻¹ ^ T)) ∧
      (∀ G ∈ rounds,
        (∀ k ∈ G, m₀ ≤ k ∧ 0 < r k ∧ r k < 1 ∧ ∀ i, (r k) ^ a i ≤ r_L / 32) ∧
        (G : Set ℕ).PairwiseDisjoint (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)) ∧
        (∀ k ∈ G, closedAxisRect (y k) (fun i ↦ (r k) ^ a i) ⊆ Metric.closedBall c' (r_L / 8)) ∧
        (1 / (2 * 48 ^ d) : ℝ) * r_L ^ d ≤ ∑ k ∈ G, ∏ i : Fin d, (r k) ^ a i) ∧
      rounds.Pairwise (fun G₁ G₂ ↦
        (∀ k₁ ∈ G₁, ∀ k₂ ∈ G₂, ∀ i, (r k₂) ^ a i ≤ (r k₁) ^ maxExp hd a t / 8) ∧
        (∀ k₁ ∈ G₁, ∀ k₂ ∈ G₂,
          Disjoint (closedAxisRect (y k₁) (fun i ↦ (r k₁) ^ (a i + t i)))
            (closedAxisRect (y k₂) (fun i ↦ (r k₂) ^ a i)))) := by
  classical
  induction T with
  | zero => exact ⟨[], 1, rfl, one_pos, by simp, by simp [ENNReal.ofReal_zero], by simp, .nil⟩
  | succ T ih =>
    obtain ⟨rounds, η_rad, hlen, hη_pos, hη_le, hvol, hprops, hpw⟩ := ih
    let C_prev := ⋃ G ∈ rounds, ⋃ k ∈ G,
      closedAxisRect (y k) ((2 : ℝ) • fun i ↦ (r k) ^ (a i + t i))
    have hC_vol : volume C_prev ≤
        ENNReal.ofReal (1 / 4) * volume (Metric.ball c' (r_L / 16)) := by
      rw [Real.volume_pi_ball c' (by positivity), Fintype.card_fin,
        show (2 * (r_L / 16)) ^ d = (r_L / 8) ^ d by congr 1; ring,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (r_L / 8) ^ d by positivity,
        show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ T by positivity]
    let η_vol : ℝ := (1 / 4 : ℝ) * (r_L / 8) ^ d * (2 : ℝ)⁻¹ ^ (T + 1)
    obtain ⟨G, hG_props, hG_disj, hG_ball, hG_vol, hG_sum⟩ :=
      exists_dyadic_vitali_pack hd ha ht hr_pos hr_tend hr_L hnull_B' hC_vol m₀ hη_pos
        (by positivity : 0 < η_vol)
    let η_rad' := if hG : G.Nonempty then
      min η_rad (G.inf' hG fun k ↦ (r k) ^ maxExp hd a t / 8) else η_rad
    have hη'_pos : 0 < η_rad' := by
      dsimp only [η_rad']; split_ifs with hG
      · exact lt_min hη_pos ((Finset.lt_inf'_iff hG).mpr
          fun k _ ↦ div_pos (Real.rpow_pos_of_pos (hr_pos k) _) (by norm_num))
      · exact hη_pos
    have hη'_le : η_rad' ≤ η_rad := by
      dsimp only [η_rad']; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    refine ⟨rounds ++ [G], η_rad', by simp [hlen], hη'_pos, fun G' hG' k hk ↦ ?_,
      ?_, fun G' hG' ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hG' with h | h
      · exact hη'_le.trans (hη_le G' h k hk)
      · rw [List.mem_singleton.mp h] at hk
        simp only [η_rad', show G.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ (r k) ^ maxExp hd a t / 8) hk)
    · rw [show (⋃ G' ∈ rounds ++ [G], ⋃ k ∈ G',
          closedAxisRect (y k) ((2 : ℝ) • fun i ↦ (r k) ^ (a i + t i))) =
          C_prev ∪ ⋃ k ∈ G, closedAxisRect (y k) ((2 : ℝ) • fun i ↦ (r k) ^ (a i + t i)) by
        ext x; simp [C_prev, or_comm]]
      refine (measure_union_le _ _).trans ((add_le_add hvol hG_vol).trans ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity)
        (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))) (by positivity : 0 ≤ η_vol)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [η_vol]; ring))
    · rcases List.mem_append.mp hG' with h | h
      · exact hprops G' h
      · rw [List.mem_singleton.mp h]
        exact ⟨fun k hk ↦ ⟨(hG_props k hk).1, (hG_props k hk).2.1, (hG_props k hk).2.2.1,
          fun i ↦ ((hG_props k hk).2.2.2 i).trans (min_le_right _ _)⟩,
          hG_disj, fun k hk ↦ (hG_ball k hk).2, hG_sum⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun G₁ hG₁ G₂ hG₂ ↦ ?_⟩
      rw [List.mem_singleton.mp hG₂]
      have hrad₁ : ∀ k₁ ∈ G₁, ∀ k₂ ∈ G, ∀ i, (r k₂) ^ a i ≤ (r k₁) ^ maxExp hd a t / 8 :=
        fun k₁ hk₁ k₂ hk₂ i ↦ ((hG_props k₂ hk₂).2.2.2 i).trans
          ((min_le_left _ _).trans (hη_le G₁ hG₁ k₁ hk₁))
      refine ⟨hrad₁, fun k₁ hk₁ k₂ hk₂ ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
      obtain ⟨x, hxR, -, hxC⟩ := (hG_ball k₂ hk₂).1
      apply hxC; refine mem_iUnion₂.mpr ⟨G₁, hG₁, mem_iUnion₂.mpr
        ⟨k₁, hk₁, mem_closedAxisRect_iff.mpr fun i ↦ ?_⟩⟩
      have := abs_lt.mp (mem_openAxisRect_iff.mp hxR i)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hw₂ i)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hw₁ i)
      have := hrad₁ k₁ hk₁ k₂ hk₂ i
      have : (r k₁) ^ maxExp hd a t ≤ (r k₁) ^ (a i + t i) := Real.rpow_le_rpow_of_exponent_ge
        (hr_pos k₁) ((hprops G₁ hG₁).1 k₁ hk₁).2.2.1.le (le_maxExp hd a t i)
      rw [Pi.smul_apply, smul_eq_mul, abs_le]; constructor <;> linarith

private lemma round_small_sublist_sum_le {G_sub : Finset ℕ}
    (hrk : ∀ k ∈ G_sub, 0 < r k ∧ r k < 1)
    (hG_disj : (G_sub : Set ℕ).PairwiseDisjoint
      (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)))
    {y_test : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hR_le : ∀ k ∈ G_sub, ∀ i, (r k) ^ a i ≤ ρ)
    (S_of : ℕ → List ((Fin d → ℝ) × ℝ × ℝ))
    (hS_sub : ∀ k ∈ G_sub, (S_of k).Sublist (rectCh hd a t y r k))
    (hS_meet : ∀ k ∈ G_sub, ∀ b ∈ S_of k,
      (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty)
    (hS_rad : ∀ k ∈ G_sub, ∀ b ∈ S_of k, b.2.1 ≤ ρ) :
    ∑ k ∈ G_sub, ((S_of k).map (·.2.2)).sum ≤ (54 / 4 : ℝ) ^ d * ρ ^ d := by
  classical
  let G_ne := G_sub.filter fun k ↦ S_of k ≠ []
  have hterm_le : ∀ k ∈ G_ne, ((S_of k).map (·.2.2)).sum ≤ (18 / 4 : ℝ) ^ d * ∏ i, (r k) ^ a i :=
    fun k hk ↦ by
      have hk_s := (Finset.mem_filter.mp hk).1; obtain ⟨hrk0, hrk1⟩ := hrk k hk_s
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil (S_of k) (Finset.mem_filter.mp hk).2
      obtain ⟨-, hmem, -, hbd⟩ := rectCh_props hd ha ht hrk0 hrk1
      have hmin : ∀ i, min ((r k) ^ (a i + t i)) ρ / (r k) ^ (a i + t i) = 1 := fun i ↦ by
        rw [min_eq_left ((Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le
          (by linarith [ht i])).trans (hR_le k hk_s i)),
          div_self (Real.rpow_pos_of_pos hrk0 _).ne']
      simpa [hmin] using hbd y_test ρ (S_of k)
        ((hmem b ((hS_sub k hk_s).subset hb)).2.2.1 ▸ hS_rad k hk_s b hb)
        (hS_sub k hk_s) (hS_meet k hk_s)
  have hprod_sum := sum_prod_closedAxisRect_le_closedBall G_ne y (fun k i ↦ (r k) ^ a i)
    (fun k hk i ↦ (Real.rpow_pos_of_pos (hrk k (Finset.mem_filter.mp hk).1).1 _).le)
    (hG_disj.subset (Finset.filter_subset _ _)) (by positivity) fun k hk w hw ↦
      Metric.mem_closedBall.mpr ((dist_pi_le_iff (by positivity : 0 ≤ 3 * ρ)).mpr fun i ↦ by
        have hk_s := (Finset.mem_filter.mp hk).1
        simpa [Real.dist_eq] using closedAxisRect_subset_closedAxisRect_of_meet
          (R₂ := fun _ ↦ 3 * ρ) hρ
          (rect_meet_of_child_meet hd ha ht (hrk k hk_s).1 (hrk k hk_s).2 (hS_sub k hk_s)
            (Finset.mem_filter.mp hk).2 (hS_meet k hk_s))
          (fun i ↦ by linarith [hR_le k hk_s i]) hw i)
  rw [sum_filter_ne_nil]
  calc ∑ k ∈ G_ne, ((S_of k).map (·.2.2)).sum
      ≤ (18 / 4 : ℝ) ^ d * ∑ k ∈ G_ne, ∏ i, (r k) ^ a i :=
        (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum ..).symm
    _ ≤ (18 / 4 : ℝ) ^ d * (3 * ρ) ^ d := mul_le_mul_of_nonneg_left hprod_sum (by positivity)
    _ = (54 / 4 : ℝ) ^ d * ρ ^ d := by
        rw [mul_pow, ← mul_assoc, ← mul_pow]; congr 2; norm_num

private lemma dyadic_single_shell_sum_le {Gm : Finset ℕ} (hrk : ∀ k ∈ Gm, 0 < r k ∧ r k < 1)
    (hGm_disj : (Gm : Set ℕ).PairwiseDisjoint
      (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)))
    {y_test : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt1 : ρ < 1) {m : ℕ}
    (hm_eq : ∀ k ∈ Gm, Nat.floor (Real.log (1 / r k) / Real.log 2) = m)
    (S_of : ℕ → List ((Fin d → ℝ) × ℝ × ℝ))
    (hS_sub : ∀ k ∈ Gm, (S_of k).Sublist (rectCh hd a t y r k))
    (hS_ne : ∀ k ∈ Gm, S_of k ≠ [])
    (hS_meet : ∀ k ∈ Gm, ∀ b ∈ S_of k,
      (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty)
    (hS_rad : ∀ k ∈ Gm, ∀ b ∈ S_of k, b.2.1 ≤ ρ) :
    ∑ k ∈ Gm, ((S_of k).map (·.2.2)).sum ≤
      ((18 / 4 : ℝ) ^ d * ∏ i : Fin d, (2 + (2 : ℝ) ^ a i) * (2 : ℝ) ^ (2 * a i + t i)) *
        ρ ^ wangWuDim a t := by
  let r_star : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
  have hr_star0 : 0 < r_star := by positivity
  have hr_star1 : r_star < 1 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos m)).trans_lt (by norm_num)
  have hrk_bd : ∀ k ∈ Gm, r_star < r k ∧ r k ≤ 2 * r_star := fun k hk ↦
    dyadic_shell_rk_bounds (hrk k hk).1 (hrk k hk).2 (hm_eq k hk)
  let Rbox : Fin d → ℝ := fun i ↦ (2 + (2 : ℝ) ^ a i) * max (r_star ^ a i) ρ
  have hGm_box : ∀ k ∈ Gm, closedAxisRect (y k) (fun i ↦ r_star ^ a i) ⊆
      closedAxisRect y_test Rbox := fun k hk ↦
    closedAxisRect_subset_closedAxisRect_of_meet hρ
      (rect_meet_of_child_meet hd ha ht (hrk k hk).1 (hrk k hk).2 (hS_sub k hk) (hS_ne k hk)
        (hS_meet k hk)) fun i ↦ by
      have hRk_ub : (r k) ^ a i ≤ (2 : ℝ) ^ a i * r_star ^ a i :=
        (Real.rpow_le_rpow (hrk k hk).1.le (hrk_bd k hk).2 (ha i).le).trans_eq
          (Real.mul_rpow two_pos.le hr_star0.le)
      dsimp only [Rbox]
      nlinarith [hRk_ub, le_max_left (r_star ^ a i) ρ, le_max_right (r_star ^ a i) ρ,
        Real.rpow_pos_of_pos two_pos (a i)]
  have hGm_disj' : (Gm : Set ℕ).PairwiseDisjoint
      (fun k ↦ closedAxisRect (y k) (fun i ↦ r_star ^ a i)) := fun k₁ hk₁ k₂ hk₂ hne ↦
    (hGm_disj hk₁ hk₂ hne).mono
      (closedAxisRect_mono (y k₁) fun i ↦
        Real.rpow_le_rpow hr_star0.le (hrk_bd k₁ hk₁).1.le (ha i).le)
      (closedAxisRect_mono (y k₂) fun i ↦
        Real.rpow_le_rpow hr_star0.le (hrk_bd k₂ hk₂).1.le (ha i).le)
  have hGm_card : (Gm.card : ℝ) ≤
      (∏ i : Fin d, (2 + (2 : ℝ) ^ a i)) * ∏ i : Fin d, max 1 (ρ / r_star ^ a i) := by
    have hvol_le : ENNReal.ofReal ((Gm.card : ℝ) * ((2 : ℝ) ^ d * ∏ i, r_star ^ a i)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d * ∏ i, Rbox i) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const, Finset.sum_congr rfl fun k _ ↦
          (volume_closedAxisRect (y k) fun i ↦ (Real.rpow_pos_of_pos hr_star0 _).le).symm,
        ← measure_biUnion_finset hGm_disj' fun _ _ ↦ measurableSet_closedAxisRect _ _,
        ← volume_closedAxisRect y_test fun i ↦ mul_nonneg (by positivity)
          (le_max_of_le_right hρ.le)]
      exact measure_mono (iUnion₂_subset hGm_box)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (by positivity)
        (le_max_of_le_right hρ.le)))).mp hvol_le
    have hprod : (2 : ℝ) ^ d * ∏ i : Fin d, Rbox i =
        ((∏ i, (2 + (2 : ℝ) ^ a i)) * ∏ i, max 1 (ρ / r_star ^ a i)) *
          ((2 : ℝ) ^ d * ∏ i, r_star ^ a i) := by
      simp only [Rbox, Finset.prod_mul_distrib]
      rw [show (∏ i, max (r_star ^ a i) ρ) =
          (∏ i, max 1 (ρ / r_star ^ a i)) * ∏ i, r_star ^ a i by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by
          have hp := Real.rpow_pos_of_pos hr_star0 (a i)
          rw [max_mul_of_nonneg _ _ hp.le, one_mul, div_mul_cancel₀ _ hp.ne']]
      ring
    rw [hprod] at hreal; exact le_of_mul_le_mul_right hreal (mul_pos (by positivity)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos hr_star0 _))
  have hterm_k : ∀ k ∈ Gm, ((S_of k).map (·.2.2)).sum ≤
      (18 / 4 : ℝ) ^ d * (∏ i : Fin d, (2 : ℝ) ^ (2 * a i + t i)) *
        ∏ i : Fin d, (min (r_star ^ (a i + t i)) ρ / r_star ^ (a i + t i) * r_star ^ a i) :=
    fun k hk ↦ by
      obtain ⟨hrk0, hrk1⟩ := hrk k hk
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil (S_of k) (hS_ne k hk)
      obtain ⟨-, hmem, -, hbd⟩ := rectCh_props hd ha ht hrk0 hrk1
      refine (hbd y_test ρ (S_of k)
        ((hmem b ((hS_sub k hk).subset hb)).2.2.1 ▸ hS_rad k hk b hb)
        (hS_sub k hk) (hS_meet k hk)).trans ?_
      rw [mul_assoc ((18 / 4 : ℝ) ^ d), ← Finset.prod_mul_distrib, mul_assoc ((18 / 4 : ℝ) ^ d),
        ← Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ ↦ mul_nonneg (Real.rpow_pos_of_pos hrk0 _).le
          (div_nonneg (le_min (Real.rpow_pos_of_pos hrk0 _).le hρ.le)
            (Real.rpow_pos_of_pos hrk0 _).le)) fun i _ ↦ ?_) (by positivity)
      have hat : 0 < a i + t i := by linarith [ha i, ht i]
      have hhi_a : (r k) ^ a i ≤ (2 : ℝ) ^ a i * r_star ^ a i :=
        (Real.rpow_le_rpow hrk0.le (hrk_bd k hk).2 (ha i).le).trans_eq
          (Real.mul_rpow two_pos.le hr_star0.le)
      have hhi_at : (r k) ^ (a i + t i) ≤ (2 : ℝ) ^ (a i + t i) * r_star ^ (a i + t i) :=
        (Real.rpow_le_rpow hrk0.le (hrk_bd k hk).2 hat.le).trans_eq
          (Real.mul_rpow two_pos.le hr_star0.le)
      have hmin_le : min ((r k) ^ (a i + t i)) ρ ≤
          (2 : ℝ) ^ (a i + t i) * min (r_star ^ (a i + t i)) ρ :=
        (min_le_min hhi_at (le_mul_of_one_le_left hρ.le
          (Real.one_le_rpow one_le_two hat.le))).trans_eq
          (mul_min_of_nonneg _ _ (Real.rpow_pos_of_pos two_pos _).le).symm
      have hrk_at0 : 0 < (r k) ^ (a i + t i) := Real.rpow_pos_of_pos hrk0 _
      calc (r k) ^ a i * (min ((r k) ^ (a i + t i)) ρ / (r k) ^ (a i + t i))
          ≤ ((2 : ℝ) ^ a i * r_star ^ a i) *
              (((2 : ℝ) ^ (a i + t i) * min (r_star ^ (a i + t i)) ρ) / r_star ^ (a i + t i)) :=
            mul_le_mul hhi_a (div_le_div₀ (by positivity) hmin_le
              (Real.rpow_pos_of_pos hr_star0 _)
              (Real.rpow_le_rpow hr_star0.le (hrk_bd k hk).1.le hat.le))
              (div_nonneg (le_min hrk_at0.le hρ.le) hrk_at0.le) (by positivity)
        _ = ((2 : ℝ) ^ a i * (2 : ℝ) ^ (a i + t i)) *
              (min (r_star ^ (a i + t i)) ρ / r_star ^ (a i + t i) * r_star ^ a i) := by ring
        _ = (2 : ℝ) ^ (2 * a i + t i) *
              (min (r_star ^ (a i + t i)) ρ / r_star ^ (a i + t i) * r_star ^ a i) := by
            rw [← Real.rpow_add two_pos, show a i + (a i + t i) = 2 * a i + t i by ring]
  have hrhs_nn : 0 ≤ (18 / 4 : ℝ) ^ d * (∏ i : Fin d, (2 : ℝ) ^ (2 * a i + t i)) *
      ∏ i : Fin d, (min (r_star ^ (a i + t i)) ρ / r_star ^ (a i + t i) * r_star ^ a i) :=
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos two_pos _).le))
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (div_nonneg (le_min
        (Real.rpow_pos_of_pos hr_star0 _).le hρ.le) (Real.rpow_pos_of_pos hr_star0 _).le)
        (Real.rpow_pos_of_pos hr_star0 _).le)
  calc ∑ k ∈ Gm, ((S_of k).map (·.2.2)).sum
      ≤ ((∏ i, (2 + (2 : ℝ) ^ a i)) * ∏ i, max 1 (ρ / r_star ^ a i)) *
          ((18 / 4 : ℝ) ^ d * (∏ i, (2 : ℝ) ^ (2 * a i + t i)) *
            ∏ i, (min (r_star ^ (a i + t i)) ρ / r_star ^ (a i + t i) * r_star ^ a i)) :=
        ((Finset.sum_le_sum hterm_k).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hGm_card hrhs_nn)
    _ = ((18 / 4 : ℝ) ^ d * ∏ i, (2 + (2 : ℝ) ^ a i) * (2 : ℝ) ^ (2 * a i + t i)) *
          ∏ i, (max 1 (ρ / r_star ^ a i) *
            min (r_star ^ (a i + t i)) ρ / r_star ^ (a i + t i) * r_star ^ a i) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (wangWu_coord_count_bound ha (fun i ↦ (ht i).le) hr_star0 hr_star1 hρ hρ_lt1)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (by positivity) (Real.rpow_pos_of_pos two_pos _).le))

private lemma dyadic_shell_sum_le {s : ℝ} (hs_lt : s < wangWuDim a t)
    {G_sub : Finset ℕ} (hrk : ∀ k ∈ G_sub, 0 < r k ∧ r k < 1)
    (hG_disj : (G_sub : Set ℕ).PairwiseDisjoint
      (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)))
    {y_test : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hR_gt : ∀ k ∈ G_sub, ρ < (r k) ^ minExp hd a)
    (S_of : ℕ → List ((Fin d → ℝ) × ℝ × ℝ))
    (hS_sub : ∀ k ∈ G_sub, (S_of k).Sublist (rectCh hd a t y r k))
    (hS_meet : ∀ k ∈ G_sub, ∀ b ∈ S_of k,
      (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty)
    (hS_rad : ∀ k ∈ G_sub, ∀ b ∈ S_of k, b.2.1 ≤ ρ) :
    ∑ k ∈ G_sub, ((S_of k).map (·.2.2)).sum ≤ dyadicShellConst hd a t s * ρ ^ s := by
  classical
  let G_ne := G_sub.filter fun k ↦ S_of k ≠ []
  have ha_min : 0 < minExp hd a := minExp_pos hd ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let shellIdx : ℕ → ℕ := fun k ↦ Nat.floor (Real.log (1 / r k) / Real.log 2)
  let M_ρ : ℕ := Nat.floor (Real.log (1 / ρ) / (minExp hd a * Real.log 2))
  have hlogρ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ_lt1)
  have hmem_range : ∀ k ∈ G_ne, shellIdx k ∈ Finset.range (M_ρ + 1) := fun k hk ↦ by
    have hk_s := (Finset.mem_filter.mp hk).1; obtain ⟨hrk0, hrk1⟩ := hrk k hk_s
    have hlog_lt := Real.log_lt_log hρ (hR_gt k hk_s); rw [Real.log_rpow hrk0] at hlog_lt
    have hlog_inv : minExp hd a * Real.log (1 / r k) < Real.log (1 / ρ) := by
      simp only [one_div, Real.log_inv]; linarith
    have hdiv_lt : Real.log (1 / r k) / Real.log 2 <
        Real.log (1 / ρ) / (minExp hd a * Real.log 2) :=
      (div_lt_div_iff₀ hlog2 (mul_pos ha_min hlog2)).mpr (by nlinarith)
    have hfl := Nat.floor_le (div_nonneg (Real.log_pos ((one_lt_div hrk0).mpr hrk1)).le hlog2.le)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hfl.trans hdiv_lt.le)))
  let C_shell := (18 / 4 : ℝ) ^ d * ∏ i : Fin d, (2 + (2 : ℝ) ^ a i) * (2 : ℝ) ^ (2 * a i + t i)
  have hsum_shells : ∑ k ∈ G_ne, ((S_of k).map (·.2.2)).sum ≤
      ((M_ρ + 1 : ℕ) : ℝ) * (C_shell * ρ ^ wangWuDim a t) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem_range]
    refine (Finset.sum_le_sum fun m _ ↦ dyadic_single_shell_sum_le hd ha ht
      (fun k hk ↦ hrk k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      (hG_disj.subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      hρ hρ_lt1 (fun k hk ↦ (Finset.mem_filter.mp hk).2) S_of
      (fun k hk ↦ hS_sub k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      (fun k hk ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2)
      (fun k hk ↦ hS_meet k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      (fun k hk ↦ hS_rad k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let ε : ℝ := wangWuDim a t - s
  have hε : 0 < ε := sub_pos.mpr hs_lt
  let K_ε : ℝ := max 1 ((minExp hd a * Real.log 2)⁻¹ / ε)
  have hM_le : ((M_ρ + 1 : ℕ) : ℝ) ≤ K_ε * ρ ^ (-ε) := by
    have h1 : ((M_ρ + 1 : ℕ) : ℝ) ≤ 1 + Real.log (1 / ρ) / (minExp hd a * Real.log 2) := by
      push_cast; linarith [Nat.floor_le (div_nonneg hlogρ.le (mul_pos ha_min hlog2).le)]
    have h2 : 1 + Real.log (1 / ρ) / (minExp hd a * Real.log 2) ≤
        K_ε * (1 + ε * Real.log (1 / ρ)) := by
      have hα := (div_le_iff₀ hε).mp (le_max_right (1 : ℝ) ((minExp hd a * Real.log 2)⁻¹ / ε))
      rw [div_eq_mul_inv, mul_comm (Real.log (1 / ρ))]
      nlinarith [le_max_left (1 : ℝ) ((minExp hd a * Real.log 2)⁻¹ / ε)]
    have h3 : 1 + ε * Real.log (1 / ρ) ≤ ρ ^ (-ε) :=
      ((add_comm 1 (ε * Real.log (1 / ρ))).le.trans
        (Real.add_one_le_exp (ε * Real.log (1 / ρ)))).trans_eq
          (by rw [one_div, Real.log_inv, Real.rpow_def_of_pos hρ]; ring_nf)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans (le_max_left _ _)))
  have hC_nn : 0 ≤ C_shell := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (by positivity) (Real.rpow_pos_of_pos two_pos _).le)
  rw [sum_filter_ne_nil]
  calc ∑ k ∈ G_ne, ((S_of k).map (·.2.2)).sum
      ≤ (K_ε * ρ ^ (-ε)) * (C_shell * ρ ^ wangWuDim a t) :=
        hsum_shells.trans (mul_le_mul_of_nonneg_right hM_le
          (mul_nonneg hC_nn (Real.rpow_pos_of_pos hρ _).le))
    _ = (C_shell * K_ε) * (ρ ^ (-ε) * ρ ^ wangWuDim a t) := by ring
    _ = dyadicShellConst hd a t s * ρ ^ s := by
        rw [← Real.rpow_add hρ, show -ε + wangWuDim a t = s by dsimp only [ε]; ring]; rfl

private lemma dyadic_rounds_later_sum_le (rounds : List (Finset ℕ))
    (hrk : ∀ G ∈ rounds, ∀ k ∈ G, 0 < r k ∧ r k < 1)
    (hdisj : ∀ G ∈ rounds,
      (G : Set ℕ).PairwiseDisjoint (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)))
    {y_test : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hR_le : ∀ G ∈ rounds, ∀ k ∈ G, ∀ i, (r k) ^ a i ≤ ρ)
    {S : List ((Fin d → ℝ) × ℝ × ℝ)}
    (hS : S.Sublist (rounds.flatMap fun G ↦ G.toList.flatMap (rectCh hd a t y r)))
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty)
    (hrad : ∀ b ∈ S, b.2.1 ≤ ρ) :
    (S.map (·.2.2)).sum ≤ (rounds.length : ℝ) * ((54 / 4 : ℝ) ^ d * ρ ^ d) := by
  induction rounds generalizing S with
  | nil => rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS; simp
  | cons G rest ih =>
    rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    obtain ⟨S_of, hS_of, hsum₁⟩ := sum_sublist_flatMap G.toList G.nodup_toList _ (·.2.2) hS₁
    rw [Finset.toList_toFinset] at hsum₁
    have h1 : (S₁.map (·.2.2)).sum ≤ (54 / 4 : ℝ) ^ d * ρ ^ d := by
      rw [hsum₁]; exact round_small_sublist_sum_le hd ha ht (hrk G (List.mem_cons_self ..))
        (hdisj G (List.mem_cons_self ..)) hρ (hR_le G (List.mem_cons_self ..)) S_of
        (fun k hk ↦ (hS_of k (Finset.mem_toList.mpr hk)).1)
        (fun k hk b hb ↦ hmeet b
          (List.mem_append_left S₂ ((hS_of k (Finset.mem_toList.mpr hk)).2 b hb)))
        (fun k hk b hb ↦ hrad b
          (List.mem_append_left S₂ ((hS_of k (Finset.mem_toList.mpr hk)).2 b hb)))
    have h2 := ih (fun G' hG' ↦ hrk G' (List.mem_cons_of_mem _ hG'))
      (fun G' hG' ↦ hdisj G' (List.mem_cons_of_mem _ hG'))
      (fun G' hG' ↦ hR_le G' (List.mem_cons_of_mem _ hG')) hS₂
      (fun b hb ↦ hmeet b (List.mem_append_right S₁ hb))
      (fun b hb ↦ hrad b (List.mem_append_right S₁ hb))
    simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma dyadic_rounds_sum_le {s : ℝ} (hs_lt : s < wangWuDim a t) (rounds : List (Finset ℕ))
    (hrk : ∀ G ∈ rounds, ∀ k ∈ G, 0 < r k ∧ r k < 1)
    (hdisj : ∀ G ∈ rounds,
      (G : Set ℕ).PairwiseDisjoint (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)))
    (hpw : rounds.Pairwise (fun G₁ G₂ ↦
      ∀ k₁ ∈ G₁, ∀ k₂ ∈ G₂, ∀ i, (r k₂) ^ a i ≤ (r k₁) ^ maxExp hd a t / 8))
    {y_test : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt1 : ρ < 1)
    {S : List ((Fin d → ℝ) × ℝ × ℝ)}
    (hS : S.Sublist (rounds.flatMap fun G ↦ G.toList.flatMap (rectCh hd a t y r)))
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty)
    (hrad : ∀ b ∈ S, b.2.1 ≤ ρ) :
    (S.map (·.2.2)).sum ≤ ((54 / 4 : ℝ) ^ d + dyadicShellConst hd a t s) * ρ ^ s +
      (rounds.length : ℝ) * ((54 / 4 : ℝ) ^ d * ρ ^ d) := by
  classical
  have hs_le : s ≤ d := hs_lt.le.trans (wangWuDim_pos_and_le_dim hd ha fun i ↦ (ht i).le).2
  induction rounds generalizing S with
  | nil =>
    rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact mul_nonneg (add_nonneg (by positivity) (dyadicShellConst_nonneg hd a t s))
      (Real.rpow_pos_of_pos hρ _).le
  | cons G rest ih =>
    rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    rcases eq_or_ne S₁ [] with rfl | hne₁
    · simp only [List.nil_append]
      refine (ih (fun G' hG' ↦ hrk G' (List.mem_cons_of_mem _ hG'))
        (fun G' hG' ↦ hdisj G' (List.mem_cons_of_mem _ hG'))
        (List.pairwise_cons.mp hpw).2 hS₂ hmeet hrad).trans ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith [show (0 : ℝ) ≤ (54 / 4 : ℝ) ^ d * ρ ^ d by positivity]
    · obtain ⟨S_of, hS_of, hsum₁⟩ := sum_sublist_flatMap G.toList G.nodup_toList _ (·.2.2) hS₁
      rw [Finset.toList_toFinset] at hsum₁
      have hrkG := hrk G (List.mem_cons_self ..); have hdisjG := hdisj G (List.mem_cons_self ..)
      let G₁ := G.filter fun k ↦ (r k) ^ minExp hd a ≤ ρ
      let G₂ := G.filter fun k ↦ ρ < (r k) ^ minExp hd a
      have hS_sub' : ∀ {H : Finset ℕ}, H ⊆ G → ∀ k ∈ H, (S_of k).Sublist (rectCh hd a t y r k) :=
        fun hH k hk ↦ (hS_of k (Finset.mem_toList.mpr (hH hk))).1
      have hS_meet' : ∀ {H : Finset ℕ}, H ⊆ G → ∀ k ∈ H, ∀ b ∈ S_of k,
          (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty := fun hH k hk b hb ↦
        hmeet b (List.mem_append_left S₂ ((hS_of k (Finset.mem_toList.mpr (hH hk))).2 b hb))
      have hS_rad' : ∀ {H : Finset ℕ}, H ⊆ G → ∀ k ∈ H, ∀ b ∈ S_of k, b.2.1 ≤ ρ :=
        fun hH k hk b hb ↦
          hrad b (List.mem_append_left S₂ ((hS_of k (Finset.mem_toList.mpr (hH hk))).2 b hb))
      have hG₁ : ∑ k ∈ G₁, ((S_of k).map (·.2.2)).sum ≤ (54 / 4 : ℝ) ^ d * ρ ^ s := by
        refine (round_small_sublist_sum_le hd ha ht
          (fun k hk ↦ hrkG k (Finset.mem_filter.mp hk).1)
          (hdisjG.subset (Finset.filter_subset _ _)) hρ
          (fun k hk i ↦ (Real.rpow_le_rpow_of_exponent_ge (hrkG k (Finset.mem_filter.mp hk).1).1
            (hrkG k (Finset.mem_filter.mp hk).1).2.le (minExp_le hd a i)).trans
            (Finset.mem_filter.mp hk).2) S_of (hS_sub' (Finset.filter_subset _ _))
          (hS_meet' (Finset.filter_subset _ _)) (hS_rad' (Finset.filter_subset _ _))).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hρ hρ_lt1.le hs_le
      have hG₂ : ∑ k ∈ G₂, ((S_of k).map (·.2.2)).sum ≤ dyadicShellConst hd a t s * ρ ^ s :=
        dyadic_shell_sum_le hd ha ht hs_lt
          (fun k hk ↦ hrkG k (Finset.mem_filter.mp hk).1)
          (hdisjG.subset (Finset.filter_subset _ _)) hρ hρ_lt1
          (fun k hk ↦ (Finset.mem_filter.mp hk).2) S_of (hS_sub' (Finset.filter_subset _ _))
          (hS_meet' (Finset.filter_subset _ _)) (hS_rad' (Finset.filter_subset _ _))
      have hrest_le : ∀ G' ∈ rest, ∀ k' ∈ G', ∀ i, (r k') ^ a i ≤ ρ := fun G' hG' k' hk' i ↦ by
        obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil S₁ hne₁
        rcases List.mem_flatMap.mp (hS₁.subset hb₁) with ⟨k₁, hk₁_l, hb₁_k⟩
        have hk₁ := Finset.mem_toList.mp hk₁_l
        have hδ4 : (r k₁) ^ maxExp hd a t / 4 ≤ ρ :=
          ((rectCh_props hd ha ht (hrkG k₁ hk₁).1 (hrkG k₁ hk₁).2).2.1 b₁ hb₁_k).2.2.1 ▸
            hrad b₁ (List.mem_append_left S₂ hb₁)
        exact ((List.pairwise_cons.mp hpw).1 G' hG' k₁ hk₁ k' hk' i).trans (by linarith)
      have hS₂_le := dyadic_rounds_later_sum_le hd ha ht rest
        (fun G' hG' ↦ hrk G' (List.mem_cons_of_mem _ hG'))
        (fun G' hG' ↦ hdisj G' (List.mem_cons_of_mem _ hG')) hρ hrest_le hS₂
        (fun b hb ↦ hmeet b (List.mem_append_right S₁ hb))
        (fun b hb ↦ hrad b (List.mem_append_right S₁ hb))
      have hsplit : (S₁.map (·.2.2)).sum =
          (∑ k ∈ G₁, ((S_of k).map (·.2.2)).sum) + ∑ k ∈ G₂, ((S_of k).map (·.2.2)).sum := by
        rw [hsum₁, ← Finset.sum_filter_add_sum_filter_not G (fun k ↦ (r k) ^ minExp hd a ≤ ρ)]
        simp only [G₁, G₂, not_le]
      simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hadd := add_le_add (hsplit ▸ add_mul _ _ (ρ ^ s) ▸ add_le_add hG₁ hG₂) hS₂_le
      linarith [show (0 : ℝ) ≤ (54 / 4 : ℝ) ^ d * ρ ^ d by positivity]

end DyadicRoundsAndShells

/-! ### Main Full-Measure Mass Transference Theorems -/

section MainTheorems

private lemma rounds_flatMap_pairwise_disjoint {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < t i) {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ}
    (rounds : List (Finset ℕ))
    (hrk : ∀ G ∈ rounds, ∀ k ∈ G, 0 < r k ∧ r k < 1)
    (hdisj : ∀ G ∈ rounds,
      (G : Set ℕ).PairwiseDisjoint (fun k ↦ closedAxisRect (y k) (fun i ↦ (r k) ^ a i)))
    (hpw : rounds.Pairwise (fun G₁ G₂ ↦ ∀ k₁ ∈ G₁, ∀ k₂ ∈ G₂,
      Disjoint (closedAxisRect (y k₁) (fun i ↦ (r k₁) ^ (a i + t i)))
        (closedAxisRect (y k₂) (fun i ↦ (r k₂) ^ a i)))) :
    (rounds.flatMap fun G ↦ G.toList.flatMap (rectCh hd a t y r)).Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun G hG ↦ ?_, hpw.imp_of_mem fun {G₁ G₂} hG₁ hG₂ h12 b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun k hk ↦ (rectCh_props hd ha ht (hrk G hG k (Finset.mem_toList.mp hk)).1
        (hrk G hG k (Finset.mem_toList.mp hk)).2).1,
      G.nodup_toList.imp_of_mem fun {k₁ k₂} hk₁ hk₂ hne b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    have hp₁ := hrk G hG k₁ (Finset.mem_toList.mp hk₁)
    have hp₂ := hrk G hG k₂ (Finset.mem_toList.mp hk₂)
    exact ((hdisj G hG) (Finset.mem_toList.mp hk₁) (Finset.mem_toList.mp hk₂) hne).mono
      (((rectCh_props hd ha ht hp₁.1 hp₁.2).2.1 b₁ hb₁).2.2.2.trans
        (openAxisRect_target_subset_closed hp₁.1 hp₁.2 (fun i ↦ (ht i).le)))
      (((rectCh_props hd ha ht hp₂.1 hp₂.2).2.1 b₂ hb₂).2.2.2.trans
        (openAxisRect_target_subset_closed hp₂.1 hp₂.2 (fun i ↦ (ht i).le)))
  · rcases List.mem_flatMap.mp hb₁ with ⟨k₁, hk₁, hb₁_k⟩
    rcases List.mem_flatMap.mp hb₂ with ⟨k₂, hk₂, hb₂_k⟩
    have hp₁ := hrk G₁ hG₁ k₁ (Finset.mem_toList.mp hk₁)
    have hp₂ := hrk G₂ hG₂ k₂ (Finset.mem_toList.mp hk₂)
    exact (h12 k₁ (Finset.mem_toList.mp hk₁) k₂ (Finset.mem_toList.mp hk₂)).mono
      (((rectCh_props hd ha ht hp₁.1 hp₁.2).2.1 b₁ hb₁_k).2.2.2.trans
        (openAxisRect_subset_closedAxisRect _ _))
      (((rectCh_props hd ha ht hp₂.1 hp₂.2).2.1 b₂ hb₂_k).2.2.2.trans
        (openAxisRect_target_subset_closed hp₂.1 hp₂.2 (fun i ↦ (ht i).le)))

private lemma list_sum_flatMap_ge {α β : Type*} (rs : List α) (f : α → List β)
    (w : β → ℝ) {M : ℝ} (hM : ∀ a ∈ rs, M ≤ ((f a).map w).sum) :
    (rs.length : ℝ) * M ≤ ((rs.flatMap f).map w).sum := by
  induction rs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_one_mul]
    linarith [hM a (List.mem_cons_self ..), ih fun a' ha' ↦ hM a' (List.mem_cons_of_mem _ ha')]

private lemma wangWu_branch_sum_le {d : ℕ} {s r_L ρ₀ ρ c₀ w C_part2 : ℝ} {T : ℕ}
    (hs_le : s ≤ d) (hr_L : 0 < r_L) (hρ : 0 < ρ) (hρ_lt : ρ < r_L) (hr_L_lt1 : r_L < 1)
    (hc₀_pos : 0 < c₀) (hC2_nn : 0 ≤ C_part2) (hw : 0 < w)
    (hw_le : w ≤ (ρ₀ ^ s)⁻¹ * r_L ^ s) (h1_inv : 1 ≤ (ρ₀ ^ s)⁻¹)
    (hlen : T = max 1 (Nat.ceil (w / (c₀ * r_L ^ d)))) :
    ((54 / 4 : ℝ) ^ d + C_part2) * ρ ^ s + (T : ℝ) * ((54 / 4 : ℝ) ^ d * ρ ^ d) ≤
      (ρ₀ ^ s)⁻¹ * ((2 + c₀⁻¹) * (54 / 4 : ℝ) ^ d + C_part2) * ρ ^ s := by
  have hT_bd : (T : ℝ) ≤ w / (c₀ * r_L ^ d) + 1 := by
    rw [hlen]; rcases le_or_gt (Nat.ceil (w / (c₀ * r_L ^ d))) 1 with h1 | h1
    · rw [max_eq_left h1]; norm_num; positivity
    · rw [max_eq_right h1.le]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hw_ρ : w * (ρ / r_L) ^ d ≤ (ρ₀ ^ s)⁻¹ * ρ ^ s :=
    calc w * (ρ / r_L) ^ d
        ≤ ((ρ₀ ^ s)⁻¹ * r_L ^ s) * (ρ / r_L) ^ s :=
          mul_le_mul hw_le (by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hr_L)
              ((div_le_one hr_L).mpr hρ_lt.le) hs_le) (by positivity) (by positivity)
      _ = (ρ₀ ^ s)⁻¹ * ρ ^ s := by
          rw [Real.div_rpow hρ.le hr_L.le, mul_assoc,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr_L s).ne']
  have hρd_s : ρ ^ d ≤ ρ ^ s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hρ (hρ_lt.trans hr_L_lt1).le hs_le
  have hT_mul : (T : ℝ) * ((54 / 4 : ℝ) ^ d * ρ ^ d) ≤
      (1 + c₀⁻¹) * (54 / 4 : ℝ) ^ d * ((ρ₀ ^ s)⁻¹ * ρ ^ s) :=
    calc (T : ℝ) * ((54 / 4 : ℝ) ^ d * ρ ^ d)
        ≤ (w / (c₀ * r_L ^ d) + 1) * ((54 / 4 : ℝ) ^ d * ρ ^ d) :=
          mul_le_mul_of_nonneg_right hT_bd (by positivity)
      _ = (54 / 4 : ℝ) ^ d * (c₀⁻¹ * (w * ((ρ / r_L) ^ d)) + ρ ^ d) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (54 / 4 : ℝ) ^ d * (c₀⁻¹ * ((ρ₀ ^ s)⁻¹ * ρ ^ s) + (ρ₀ ^ s)⁻¹ * ρ ^ s) := by
          gcongr; exact hρd_s.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ s).le h1_inv)
      _ = (1 + c₀⁻¹) * (54 / 4 : ℝ) ^ d * ((ρ₀ ^ s)⁻¹ * ρ ^ s) := by ring
  have h1_term : ((54 / 4 : ℝ) ^ d + C_part2) * ρ ^ s ≤
      ((54 / 4 : ℝ) ^ d + C_part2) * ((ρ₀ ^ s)⁻¹ * ρ ^ s) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ s).le h1_inv)
      (add_nonneg (by positivity) hC2_nn)
  linarith

private lemma dyadic_child_mem_branch {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < t i) {s : ℝ} (hs_lt : s < wangWuDim a t)
    {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ} {x₀ c c' : Fin d → ℝ} {ρ₀ r_L α : ℝ} {n : ℕ}
    (hr_L : 0 < r_L) (hr_L_lt1 : r_L < 1) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (h1_inv : 1 ≤ (ρ₀ ^ s)⁻¹)
    (hc'_K : Metric.closedBall c' (r_L / 8) ⊆ Metric.closedBall x₀ ρ₀)
    (hc'_c : Metric.closedBall c' (r_L / 8) ⊆ Metric.ball c (r_L / 2))
    {rounds : List (Finset ℕ)}
    (hprops : ∀ G ∈ rounds,
      (∀ k ∈ G, n ≤ k ∧ 0 < r k ∧ r k < 1 ∧ ∀ i, (r k) ^ a i ≤ r_L / 32) ∧
      (∀ k ∈ G, closedAxisRect (y k) (fun i ↦ (r k) ^ a i) ⊆ Metric.closedBall c' (r_L / 8)))
    {b : (Fin d → ℝ) × ℝ × ℝ}
    (hb : b ∈ (rounds.flatMap fun G ↦ G.toList.flatMap (rectCh hd a t y r)).map
      fun b₀ ↦ (b₀.1, b₀.2.1, α * b₀.2.2)) :
    b.1 ∈ Metric.closedBall x₀ ρ₀ ∧ 0 < b.2.1 ∧ b.2.1 ≤ r_L / 4 ∧
      0 < b.2.2 ∧ b.2.2 ≤ (ρ₀ ^ s)⁻¹ * b.2.1 ^ s ∧
      Metric.closedBall b.1 b.2.1 ⊆ Metric.closedBall c r_L ∧
      Metric.closedBall b.1 b.2.1 ⊆
        ⋃ k ≥ n, openAxisRect (y k) (fun i ↦ (r k) ^ (a i + t i)) := by
  rcases List.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
  rcases List.mem_flatMap.mp hb₀ with ⟨G, hG, hb₀_G⟩
  rcases List.mem_flatMap.mp hb₀_G with ⟨k, hk_l, hb₀_k⟩
  have hk := Finset.mem_toList.mp hk_l
  obtain ⟨hk_ge, hrk0, hrk1, hR_le⟩ := (hprops G hG).1 k hk
  obtain ⟨hu0, hu_le, hbr, hb_sub⟩ := (rectCh_props hd ha ht hrk0 hrk1).2.1 b₀ hb₀_k
  have hδ0 : 0 < (r k) ^ maxExp hd a t := Real.rpow_pos_of_pos hrk0 _
  have hb_in_B : Metric.closedBall b₀.1 ((r k) ^ maxExp hd a t / 4) ⊆
      Metric.closedBall c' (r_L / 8) := fun x hx ↦ (hprops G hG).2 k hk
    (openAxisRect_target_subset_closed hrk0 hrk1 (fun i ↦ (ht i).le)
      (hb_sub (Metric.closedBall_subset_closedBall (by linarith [hbr, hδ0]) hx)))
  have hrad_le : (r k) ^ maxExp hd a t / 4 ≤ r_L / 4 := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (le_maxExp hd a t ⟨0, hd⟩)
    have h2 : (r k) ^ (a ⟨0, hd⟩ + t ⟨0, hd⟩) ≤ (r k) ^ a ⟨0, hd⟩ :=
      Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (by linarith [ht ⟨0, hd⟩])
    linarith [hR_le ⟨0, hd⟩]
  dsimp only; rw [hbr]
  refine ⟨hc'_K (hb_in_B (Metric.mem_closedBall_self (by positivity))),
    by positivity, hrad_le, mul_pos hα_pos hu0, ?_,
    hb_in_B.trans (hc'_c.trans ((Metric.ball_subset_ball (by linarith)).trans
      Metric.ball_subset_closedBall)),
    fun x hx ↦ mem_iUnion₂.mpr ⟨k, hk_ge, hb_sub (Metric.closedBall_subset_closedBall
      (by linarith [hbr, hδ0]) (hbr ▸ hx))⟩⟩
  exact (mul_le_of_le_one_left hu0.le hα_le1).trans
    (hu_le.trans ((Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (hrad_le.trans (by linarith)) hs_lt.le).trans
        (le_mul_of_one_le_left (Real.rpow_pos_of_pos (by positivity) s).le h1_inv)))

/-- **Full-measure dyadic-shell rectangle mass transference (positive Hausdorff measure)**:
if `openAxisRect (y k) (fun i ↦ (r k) ^ a i)` (`a i > 0`, `r k > 0`, `r k → 0`) covers
`Metric.ball x₀ r₀ ⊆ [0, 1]^d` ($d \ge 1$) up to Lebesgue measure zero, then for every positive
shift `t i > 0` and every `0 < s < wangWuDim a t`, the shrunk target `limsup` set has positive
$s$-dimensional Hausdorff measure inside `Metric.ball x₀ r₀`. -/
theorem hausdorffMeasure_ball_inter_limsup_openAxisRect_pos {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < t i)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < MeasureTheory.wangWuDim a t)
    {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1)
    (hnull : MeasureTheory.volume (Metric.ball x₀ r₀ \
      Filter.limsup (fun k ↦ MeasureTheory.openAxisRect (y k) (fun i ↦ (r k) ^ (a i)))
        Filter.atTop) = 0) :
    0 < μH[s] (Metric.ball x₀ r₀ ∩
      Filter.limsup
        (fun k ↦ MeasureTheory.openAxisRect (y k) (fun i ↦ (r k) ^ (a i + t i)))
        Filter.atTop) := by
  classical
  let ρ₀ := min (r₀ / 2) (1 / 2)
  have hρ₀ : 0 < ρ₀ := lt_min (half_pos hr₀) (by norm_num)
  have hρ₀_half : ρ₀ ≤ 1 / 2 := min_le_right _ _
  have hBall_sub : Metric.closedBall x₀ ρ₀ ⊆ Metric.ball x₀ r₀ := fun x hx ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr₀)))
  let K := Metric.closedBall x₀ ρ₀ ∩ Set.Icc (0 : Fin d → ℝ) 1
  have hK_eq : K = Metric.closedBall x₀ ρ₀ := inter_eq_left.mpr (hBall_sub.trans hB_sub)
  let c₀ : ℝ := 1 / (2 * 384 ^ d)
  have hc₀_pos : 0 < c₀ := by positivity
  let C_part2 := dyadicShellConst hd a t s
  let C_ball := (2 + c₀⁻¹) * (54 / 4 : ℝ) ^ d + C_part2
  have hC_ball : 1 ≤ C_ball := by
    have h1 : 1 ≤ (2 + c₀⁻¹) * (54 / 4 : ℝ) ^ d := one_le_mul_of_one_le_of_one_le
      (by linarith [inv_pos.mpr hc₀_pos]) (one_le_pow₀ (by norm_num))
    have h2 := dyadicShellConst_nonneg hd a t s; dsimp only [C_ball]; linarith
  let f : ℝ → ℝ := fun x ↦ x ^ s
  let E_seq : ℕ → Set (Fin d → ℝ) := fun n ↦
    ⋃ k ≥ n, openAxisRect (y k) (fun i ↦ (r k) ^ (a i + t i))
  have hE_eq : (⋂ n : ℕ, E_seq n) =
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ (a i + t i))) Filter.atTop := by
    ext x; simp [E_seq, Filter.limsup_eq_iInf_iSup_of_nat]
  have hmain : ENNReal.ofReal (f ρ₀ / (C_ball * 4 ^ s)) ≤
      gaugeHausdorffMeasure f (Metric.closedBall x₀ ρ₀ ∩ K ∩ ⋂ n : ℕ, E_seq n) := by
    refine le_gaugeHausdorffMeasure_of_weightedBallBranching
      (isDoublingDimensionFunction_rpow hs_pos) (by positivity)
      (fun x hx _ ↦ (Real.mul_rpow (by norm_num) hx.le).le)
      (hK_eq ▸ Metric.mem_closedBall_self hρ₀.le) hρ₀
      (hρ₀_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hC_ball
      (by rw [hK_eq, inter_self]; exact isCompact_closedBall x₀ ρ₀) (E_seq := E_seq)
      fun c r_L w n hc hr_L hr_L_le hw hw_le ↦ ?_
    have hr_L_lt1 : r_L < 1 := hr_L_le.trans_lt (hρ₀_half.trans_lt (by norm_num))
    obtain ⟨c', hc'_K, hc'_c⟩ := exists_shifted_ball_subset_closedBall (hK_eq ▸ hc) hr_L hr_L_le
    have hnull_B' : volume (Metric.ball c' (r_L / 16) \
        Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ a i)) Filter.atTop) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans (hc'_K.trans hBall_sub))) hnull
    let T := max 1 (Nat.ceil (w / (c₀ * r_L ^ d)))
    obtain ⟨rounds, -, hlen, -, -, -, hprops, hpw⟩ :=
      exists_dyadic_rounds hd ha ht hr_pos hr_tend hr_L hnull_B' n T
    let chOf : Finset ℕ → List ((Fin d → ℝ) × ℝ × ℝ) :=
      fun G ↦ G.toList.flatMap (rectCh hd a t y r)
    let all_ch := rounds.flatMap chOf
    have hS_total_ge : w ≤ (all_ch.map (·.2.2)).sum := by
      refine le_trans ?_
        (list_sum_flatMap_ge rounds chOf (·.2.2) (M := c₀ * r_L ^ d) fun G hG ↦ ?_)
      · rw [hlen]; exact (div_le_iff₀ (by positivity)).mp
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
      · rw [list_sum_map_flatMap_nodup G.toList G.nodup_toList, Finset.toList_toFinset]
        have hsum_k : (8 : ℝ)⁻¹ ^ d * ∑ k ∈ G, ∏ i, (r k) ^ a i ≤
            ∑ k ∈ G, ((rectCh hd a t y r k).map (·.2.2)).sum := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
            (rectCh_props hd ha ht ((hprops G hG).1 k hk).2.1
              ((hprops G hG).1 k hk).2.2.1).2.2.1
        calc c₀ * r_L ^ d = (8 : ℝ)⁻¹ ^ d * ((1 / (2 * 48 ^ d) : ℝ) * r_L ^ d) := by
              dsimp only [c₀]; rw [inv_pow,
                show (384 : ℝ) ^ d = 8 ^ d * 48 ^ d by rw [← mul_pow]; norm_num]; ring
          _ ≤ (8 : ℝ)⁻¹ ^ d * ∑ k ∈ G, ∏ i, (r k) ^ a i :=
              mul_le_mul_of_nonneg_left (hprops G hG).2.2.2 (by positivity)
          _ ≤ _ := hsum_k
    have hS_total_pos : 0 < (all_ch.map (·.2.2)).sum := hw.trans_le hS_total_ge
    let α := w / (all_ch.map (·.2.2)).sum
    have hα_pos : 0 < α := div_pos hw hS_total_pos
    have hα_le1 : α ≤ 1 := (div_le_one hS_total_pos).mpr hS_total_ge
    let children := all_ch.map fun b ↦ (b.1, b.2.1, α * b.2.2)
    have h1_inv : 1 ≤ (f ρ₀)⁻¹ := (one_le_inv₀ (Real.rpow_pos_of_pos hρ₀ s)).mpr
      (Real.rpow_le_one hρ₀.le (hρ₀_half.trans (by norm_num)) hs_pos.le)
    refine ⟨children, fun h0 ↦ by
        have hsum0 : (all_ch.map (·.2.2)).sum = 0 := by
          have : all_ch = [] := List.map_eq_nil_iff.mp h0; simp [this]
        linarith,
      fun b hb ↦ ?_, ?_, fun y_test ρ S hρ hρ_lt hS hS_len hmeet ↦ ?_⟩
    · have hm := dyadic_child_mem_branch hd ha ht hs_lt hr_L hr_L_lt1 hα_pos hα_le1 h1_inv
        hc'_K hc'_c (fun G hG ↦ ⟨(hprops G hG).1, (hprops G hG).2.2.1⟩) hb
      exact ⟨hK_eq ▸ hm.1, hm.2⟩
    · simp only [children, List.map_map, Function.comp_def]
      have hmul : (all_ch.map fun x ↦ α * x.2.2).sum = α * (all_ch.map (·.2.2)).sum := by
        clear hS_total_ge
        induction all_ch with | nil => simp | cons x xs ih => simp [ih, mul_add]
      rw [hmul]; exact div_mul_cancel₀ w hS_total_pos.ne'
    · obtain ⟨S₀, hS₀_sub, rfl⟩ := List.sublist_map_iff.mp hS
      have hmeet₀ : ∀ b ∈ S₀, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y_test ρ).Nonempty :=
        fun b hb ↦ hmeet (b.1, b.2.1, α * b.2.2) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      have hch_pos : ∀ b ∈ all_ch, 0 < b.2.1 ∧ 0 ≤ b.2.2 := fun b hb ↦ by
        rcases List.mem_flatMap.mp hb with ⟨G, hG, hbG⟩
        rcases List.mem_flatMap.mp hbG with ⟨k, hk, hbk⟩
        have hk_p := (hprops G hG).1 k (Finset.mem_toList.mp hk)
        obtain ⟨hu0, -, hbr, -⟩ := (rectCh_props hd ha ht hk_p.2.1 hk_p.2.2.1).2.1 b hbk
        exact ⟨hbr ▸ div_pos (Real.rpow_pos_of_pos hk_p.2.1 _) (by norm_num), hu0.le⟩
      have hrad₀ := sublist_rad_le_of_pairwise_three_disjoint hS₀_sub
        (rounds_flatMap_pairwise_disjoint hd ha ht rounds
          (fun G hG k hk ↦ ⟨((hprops G hG).1 k hk).2.1, ((hprops G hG).1 k hk).2.2.1⟩)
          (fun G hG ↦ (hprops G hG).2.1) (hpw.imp fun h ↦ h.2))
        (by simpa using hS_len) hmeet₀ fun b hb ↦ (hch_pos b hb).1
      have hsum₀ := dyadic_rounds_sum_le hd ha ht hs_lt rounds
        (fun G hG k hk ↦ ⟨((hprops G hG).1 k hk).2.1, ((hprops G hG).1 k hk).2.2.1⟩)
        (fun G hG ↦ (hprops G hG).2.1) (hpw.imp fun h ↦ h.1)
        hρ (hρ_lt.trans hr_L_lt1) hS₀_sub hmeet₀ hrad₀
      rw [hlen] at hsum₀
      exact ((scale_sublist_sum_le hα_le1 fun b hb ↦ (hch_pos b (hS₀_sub.subset hb)).2).trans
        hsum₀).trans (wangWu_branch_sum_le
          (hs_lt.le.trans (wangWuDim_pos_and_le_dim hd ha fun i ↦ (ht i).le).2)
          hr_L hρ hρ_lt hr_L_lt1 hc₀_pos (dyadicShellConst_nonneg hd a t s) hw hw_le h1_inv rfl)
  rw [← gaugeHausdorffMeasure_rpow hs_pos]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos hρ₀ s)
    (mul_pos (zero_lt_one.trans_le hC_ball) (Real.rpow_pos_of_pos (by norm_num) s))))
    (hmain.trans (measure_mono fun x ⟨⟨_, hxK⟩, hxE⟩ ↦ ⟨(inter_subset_left.trans hBall_sub) hxK,
      hE_eq ▸ hxE⟩))

/-- **Full-measure dyadic-shell rectangle mass transference (Hausdorff dimension)**: if
`openAxisRect (y k) (fun i ↦ (r k) ^ a i)` (`a i > 0`, `r k > 0`, `r k → 0`) covers
`Metric.ball x₀ r₀ ⊆ [0, 1]^d` ($d \ge 1$) up to Lebesgue measure zero, then for every positive
shift `t i > 0`,
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩ limsup ...)`. -/
theorem le_dimH_ball_inter_limsup_openAxisRect_of_pos_shift {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 < t i)
    {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1)
    (hnull : MeasureTheory.volume (Metric.ball x₀ r₀ \
      Filter.limsup (fun k ↦ MeasureTheory.openAxisRect (y k) (fun i ↦ (r k) ^ (a i)))
        Filter.atTop) = 0) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩
      Filter.limsup
        (fun k ↦ MeasureTheory.openAxisRect (y k) (fun i ↦ (r k) ^ (a i + t i)))
        Filter.atTop) := by
  have hs₀_pos : 0 < wangWuDim a t := (wangWuDim_pos_and_le_dim hd ha fun i ↦ (ht i).le).1
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_top : c < ⊤ := hc.trans_le le_top
  have hc_lt : c.toReal < wangWuDim a t := by
    simpa [ENNReal.toReal_ofReal hs₀_pos.le] using
      (ENNReal.toReal_lt_toReal hc_top.ne ENNReal.ofReal_ne_top).mpr hc
  let s : ℝ := (max c.toReal 0 + wangWuDim a t) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith [le_max_right c.toReal 0]
  have hs_lt : s < wangWuDim a t := by dsimp only [s]; linarith [max_lt hc_lt hs₀_pos]
  have hpos := hausdorffMeasure_ball_inter_limsup_openAxisRect_pos hd ha ht hs_pos hs_lt
    hr_pos hr_tend hr₀ hB_sub hnull
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hc_lt_s : c < (s_nn : ℝ≥0∞) := by
    rw [show (s_nn : ℝ≥0∞) = ENNReal.ofReal s from by rw [← ENNReal.ofReal_coe_nnreal]; rfl,
      ← ENNReal.ofReal_toReal hc_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr
      (by dsimp only [s]; linarith [le_max_left c.toReal 0, max_lt hc_lt hs₀_pos])
  exact hc_lt_s.trans_le (le_dimH_of_hausdorffMeasure_ne_zero hpos.ne')

end MainTheorems

end Papers.arxiv_2103_06822
