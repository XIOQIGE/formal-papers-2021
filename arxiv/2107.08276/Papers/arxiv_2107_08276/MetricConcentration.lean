module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Eswarathasan, Xiaolong Han, "Fractal
   uncertainty principle for discrete Cantor sets with random alphabets", arXiv:2107.08276,
   https://arxiv.org/abs/2107.08276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-! # Metric Space Length and Complex Lipschitz Concentration -/

@[expose] public section
namespace Papers.arxiv_2107_08276
open Finset

/-- A finite metric space `X` has metric space length at most `l`. -/
def HasMetricLengthAtMost (X : Type*) [Fintype X] [MetricSpace X] (l : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (P : Fin (n + 1) → Finset (Finset X)),
    (∀ k : Fin n, 0 < a k) ∧ Real.sqrt (∑ k : Fin n, (a k) ^ 2) ≤ l ∧
    (∀ k : Fin (n + 1), (∀ A ∈ P k, A.Nonempty) ∧
      (P k : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ A ∈ P k, x ∈ A) ∧
    P 0 = {Finset.univ} ∧ (∀ A ∈ P (Fin.last n), #A = 1) ∧
    (∀ k : Fin n, ∀ A ∈ P k.succ, ∃ B ∈ P k.castSucc, A ⊆ B) ∧
    (∀ k : Fin n, ∀ B ∈ P k.castSucc, ∀ A₁ ∈ P k.succ, ∀ A₂ ∈ P k.succ,
      A₁ ⊆ B → A₂ ⊆ B → ∃ e : A₁ ≃ A₂, ∀ x : A₁, dist x.1 (e x).1 ≤ a k)

/-- Any finite metric space satisfying `HasMetricLengthAtMost X l` is nonempty. -/
theorem HasMetricLengthAtMost.nonempty {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) : Nonempty X :=
  let ⟨_, _, _P, _, _, hpart, hP0, _⟩ := hl
  ⟨((hpart 0).1 Finset.univ (by rw [hP0]; exact mem_singleton_self _)).choose⟩

/-- Any upper bound `l` on the metric space length of `X` is nonnegative. -/
theorem HasMetricLengthAtMost.nonneg {X : Type*} [Fintype X] [MetricSpace X] {l : ℝ}
    (hl : HasMetricLengthAtMost X l) : 0 ≤ l :=
  let ⟨_, _, _, _, hsqrt, _⟩ := hl; (Real.sqrt_nonneg _).trans hsqrt

/-- On a nontrivial finite metric space, any metric space length bound is strictly positive. -/
theorem HasMetricLengthAtMost.pos {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]
    {l : ℝ} (hl : HasMetricLengthAtMost X l) : 0 < l := by
  rcases hl with ⟨n, a, P, ha, hsqrt, _, hP0, hPn, _⟩
  have hn : 0 < n := by
    by_contra h; obtain rfl : n = 0 := by omega
    have h1 : #(Finset.univ : Finset X) = 1 := hPn _ (by simp [Fin.last, hP0])
    exact absurd (by simpa using h1 : Fintype.card X = 1) Fintype.one_lt_card.ne'
  exact (Real.sqrt_pos.mpr (sum_pos (fun k _ ↦ sq_pos_of_pos (ha k))
    ⟨⟨0, hn⟩, mem_univ _⟩)).trans_le hsqrt

/-- Every nonempty finite metric space has metric space length at most its diameter. -/
theorem HasMetricLengthAtMost.diam (X : Type*) [Fintype X] [MetricSpace X] [Nonempty X] :
    HasMetricLengthAtMost X (Metric.diam (Set.univ : Set X)) := by
  classical
  by_cases hsub : Subsingleton X
  · refine ⟨0, Fin.elim0, fun _ ↦ {Finset.univ}, fun k ↦ k.elim0, by simp [Metric.diam_nonneg],
      fun _ ↦ ⟨fun A hA ↦ by rw [mem_singleton.mp hA]; exact Finset.univ_nonempty, by simp,
        fun x ↦ ⟨Finset.univ, mem_singleton_self _, mem_univ x⟩⟩, rfl, fun A hA ↦ ?_,
      fun k ↦ k.elim0, fun k ↦ k.elim0⟩
    rw [mem_singleton.mp hA, card_univ]
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
  · have _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne X; set d := Metric.diam (Set.univ : Set X)
    have hd : 0 < d := (dist_pos.mpr hxy).trans_le
      (Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
    let P : Fin 2 → Finset (Finset X) :=
      Fin.cases {Finset.univ} fun _ ↦ Finset.univ.image fun x : X ↦ ({x} : Finset X)
    refine ⟨1, fun _ ↦ d, P, fun _ ↦ hd, by simp [Real.sqrt_sq hd.le], ?_, rfl,
      fun _ hA ↦ by rcases mem_image.mp hA with ⟨x, _, rfl⟩; exact card_singleton x,
      fun k A _ ↦ by
        rw [Subsingleton.elim k 0]; exact ⟨Finset.univ, mem_singleton_self _, subset_univ A⟩,
      fun _ _ _ _ h₁ _ h₂ _ _ ↦ ?_⟩
    · intro k; fin_cases k
      · exact ⟨fun A hA ↦ by rw [mem_singleton.mp hA]; exact Finset.univ_nonempty, by simp [P],
          fun x ↦ ⟨Finset.univ, mem_singleton_self _, mem_univ x⟩⟩
      · refine ⟨fun _ hA ↦ by rcases mem_image.mp hA with ⟨x, _, rfl⟩; exact ⟨x, by simp⟩,
          fun _ h₁ _ h₂ hne ↦ ?_, fun x ↦ ⟨{x}, mem_image_of_mem _ (mem_univ x), by simp⟩⟩
        rcases mem_image.mp h₁ with ⟨x₁, _, rfl⟩; rcases mem_image.mp h₂ with ⟨x₂, _, rfl⟩
        exact disjoint_singleton.mpr fun h ↦ hne (by rw [h])
    · rcases mem_image.mp h₁ with ⟨x₁, _, rfl⟩; rcases mem_image.mp h₂ with ⟨x₂, _, rfl⟩
      exact ⟨⟨fun _ ↦ ⟨x₂, by simp⟩, fun _ ↦ ⟨x₁, by simp⟩,
        fun ⟨_, hy⟩ ↦ Subtype.ext (mem_singleton.mp hy).symm,
        fun ⟨_, hy⟩ ↦ Subtype.ext (mem_singleton.mp hy).symm⟩, fun _ ↦
        Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)⟩

section FinLipschitzNorm
variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]

/-- The optimal Lipschitz norm of a map `F : X → E` on a finite metric space `X`. -/
noncomputable def finLipschitzNorm (F : X → E) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ r = ‖F x₁ - F x₂‖ / dist x₁ x₂})

private lemma finLipschitzNorm_bdd [Finite X] (F : X → E) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ r = ‖F x₁ - F x₂‖ / dist x₁ x₂}) :=
  (((Set.finite_range fun p : X × X ↦ ‖F p.1 - F p.2‖ / dist p.1 p.2).insert 0).subset
    (by rintro _ (rfl | ⟨x₁, x₂, _, rfl⟩); exacts [Set.mem_insert 0 _,
      Set.mem_insert_of_mem 0 ⟨(x₁, x₂), rfl⟩])).bddAbove

/-- The finite-space Lipschitz norm is nonnegative. -/
theorem finLipschitzNorm_nonneg [Finite X] (F : X → E) : 0 ≤ finLipschitzNorm F :=
  le_csSup (finLipschitzNorm_bdd F) (Set.mem_insert 0 _)

/-- Characterization of upper bounds on `finLipschitzNorm F` for nonnegative `L`. -/
theorem finLipschitzNorm_le_iff [Finite X] {F : X → E} {L : ℝ} (hL : 0 ≤ L) :
    finLipschitzNorm F ≤ L ↔ ∀ x₁ x₂ : X, ‖F x₁ - F x₂‖ ≤ L * dist x₁ x₂ := by
  refine ⟨fun h x₁ x₂ ↦ ?_, fun h ↦ csSup_le (Set.insert_nonempty 0 _) fun r hr ↦ ?_⟩
  · by_cases hne : x₁ = x₂
    · subst hne; simp
    · exact (div_le_iff₀ (dist_pos.mpr hne)).mp ((le_csSup (finLipschitzNorm_bdd F)
        (Set.mem_insert_of_mem 0 ⟨x₁, x₂, hne, rfl⟩)).trans h)
  · rcases hr with rfl | ⟨x₁, x₂, hne, rfl⟩
    exacts [hL, (div_le_iff₀ (dist_pos.mpr hne)).mpr (h x₁ x₂)]

/-- Every map on a finite metric space satisfies the Lipschitz bound with `finLipschitzNorm F`. -/
theorem norm_sub_le_finLipschitzNorm_mul_dist [Finite X] (F : X → E) (x₁ x₂ : X) :
    ‖F x₁ - F x₂‖ ≤ finLipschitzNorm F * dist x₁ x₂ :=
  (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mp le_rfl x₁ x₂

/-- Negation preserves the finite-space Lipschitz norm. -/
@[simp] lemma finLipschitzNorm_neg [Finite X] (F : X → E) :
    finLipschitzNorm (fun x ↦ -F x) = finLipschitzNorm F := by
  have h (G : X → E) : finLipschitzNorm (fun x ↦ -G x) ≤ finLipschitzNorm G :=
    (finLipschitzNorm_le_iff (finLipschitzNorm_nonneg G)).mpr fun x₁ x₂ ↦ by
      rw [show -G x₁ - -G x₂ = -(G x₁ - G x₂) by abel, norm_neg]
      exact norm_sub_le_finLipschitzNorm_mul_dist G x₁ x₂
  exact le_antisymm (h F) (by simpa using h (fun x ↦ -F x))

/-- On a normed additive commutative group, `finLipschitzNorm F = 0` iff `F` is constant. -/
theorem finLipschitzNorm_eq_zero_iff [Finite X] {E' : Type*} [NormedAddCommGroup E']
    {F : X → E'} : finLipschitzNorm F = 0 ↔ ∀ x₁ x₂ : X, F x₁ = F x₂ :=
  ⟨fun h x₁ x₂ ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
      (by simpa [h] using norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂)),
    fun h ↦ le_antisymm ((finLipschitzNorm_le_iff le_rfl).mpr fun x₁ x₂ ↦ by
      rw [h x₁ x₂, sub_self, norm_zero, zero_mul]) (finLipschitzNorm_nonneg F)⟩

end FinLipschitzNorm

section PartitionConcentration

private lemma finset_exp_mul_sub_mean_le {α : Type*} {T : Finset α} (hT : T.Nonempty)
    {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hosc : ∀ x ∈ T, ∀ y ∈ T, |g x - g y| ≤ c) (t : ℝ) :
    (∑ x ∈ T, Real.exp (t * (g x - (∑ y ∈ T, g y) / (#T : ℝ)))) / (#T : ℝ) ≤
      Real.exp (t ^ 2 * c ^ 2 / 8) := by
  classical
  set m := (∑ y ∈ T, g y) / (#T : ℝ); set img := T.image g; have himg := hT.image g
  set a := img.min' himg - m; set b := img.max' himg - m
  have hcard : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hsum0 : ∑ x ∈ T, (g x - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne', sub_self]
  have hmem x (hx : x ∈ T) : g x - m ∈ Set.Icc a b := ⟨sub_le_sub_right
    (min'_le img _ (mem_image_of_mem g hx)) m,
      sub_le_sub_right (le_max' img _ (mem_image_of_mem g hx)) m⟩
  have ha : a ≤ 0 := nonpos_of_mul_nonpos_right
    (by rw [← hsum0, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx ↦ (hmem x hx).1) hcard
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right
    (by rw [← hsum0, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx ↦ (hmem x hx).2) hcard
  rcases (ha.trans hb).eq_or_lt with hab | hab
  · have h1 x (hx : x ∈ T) : Real.exp (t * (g x - m)) = 1 := by
      rw [show g x - m = 0 by linarith [(hmem x hx).1, (hmem x hx).2], mul_zero, Real.exp_zero]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, div_self hcard.ne', ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  · obtain ⟨x₀, hx₀, _⟩ := mem_image.mp (min'_mem img himg)
    obtain ⟨y₀, hy₀, _⟩ := mem_image.mp (max'_mem img himg)
    have hba : b - a ≤ c := by
      rw [show b - a = g y₀ - g x₀ by dsimp [a, b]; linarith]
      exact (le_abs_self _).trans (hosc y₀ hy₀ x₀ hx₀)
    have hsum_le : ∑ x ∈ T, Real.exp (t * (g x - m)) ≤
        (#T : ℝ) * ((b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a)) :=
      (sum_le_sum fun x hx ↦ Real.exp_mul_le_add_mul hab (hmem x hx) t).trans_eq (by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hsum0, mul_zero, add_zero])
    refine ((div_le_iff₀ hcard).mpr (by linarith)).trans
      ((TauCeti.Probability.chord_le_exp ha hb hab t).trans (Real.exp_le_exp.mpr ?_))
    rw [Real.nnNorm_of_nonneg (sub_nonneg.mpr hab.le)]; push_cast
    nlinarith [show (b - a) ^ 2 ≤ c ^ 2 by nlinarith, sq_nonneg t]

private lemma finset_complex_tail_of_mgf {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty)
    {F : α → ℂ} {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t)
    (hre : ∀ lam : ℝ, (∑ x ∈ Ω, Real.exp (lam * ((F x).re - (∑ y ∈ Ω, (F y).re) / (#Ω : ℝ)))) /
      (#Ω : ℝ) ≤ Real.exp (lam ^ 2 * v / 8))
    (him : ∀ lam : ℝ, (∑ x ∈ Ω, Real.exp (lam * ((F x).im - (∑ y ∈ Ω, (F y).im) / (#Ω : ℝ)))) /
      (#Ω : ℝ) ≤ Real.exp (lam ^ 2 * v / 8)) :
    ((Set.ncard {x ∈ (Ω : Set α) | t ≤ ‖F x - (∑ y ∈ Ω, F y) / (#Ω : ℂ)‖} : ℕ) : ℝ) /
      (#Ω : ℝ) ≤ 2 * Real.exp (-t ^ 2 / (4 * v)) := by
  classical
  have hcard : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr hΩ.card_pos
  set μ := (∑ y ∈ Ω, F y) / (#Ω : ℂ); set A := Ω.filter (fun x ↦ t ≤ ‖F x - μ‖)
  rw [show {x ∈ (Ω : Set α) | t ≤ ‖F x - μ‖} = (A : Set α) by ext x; simp [A], Set.ncard_coe_finset]
  have hle1 : (#A : ℝ) / (#Ω : ℝ) ≤ 1 :=
    (div_le_one hcard).mpr (by exact_mod_cast card_le_card (filter_subset _ Ω))
  rcases hv.eq_or_lt with rfl | hv_pos
  · rw [mul_zero, div_zero, Real.exp_zero, mul_one]; exact hle1.trans (by norm_num)
  · set t' := t / Real.sqrt 2; set s := t ^ 2 / v
    let B (g : α → ℝ) (sg : ℝ) := Ω.filter fun x ↦ t' ≤ sg * (g x - (∑ y ∈ Ω, g y) / (#Ω : ℝ))
    have hone (g : α → ℝ) (sg : ℝ) (hsg : sg ^ 2 = 1)
        (hg : ∀ lam, (∑ x ∈ Ω, Real.exp (lam * (g x - (∑ y ∈ Ω, g y) / (#Ω : ℝ)))) / (#Ω : ℝ) ≤
          Real.exp (lam ^ 2 * v / 8)) : (#(B g sg) : ℝ) ≤ (#Ω : ℝ) * Real.exp (-s) := by
      set m := (∑ y ∈ Ω, g y) / (#Ω : ℝ); set lam := 4 * t' / v
      have h1 : (#(B g sg) : ℝ) * Real.exp (lam * t') ≤
        ∑ x ∈ Ω, Real.exp (sg * lam * (g x - m)) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine (sum_le_sum fun x hx ↦ Real.exp_le_exp.mpr ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le)
        rw [show sg * lam * (g x - m) = lam * (sg * (g x - m)) by ring]
        exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (by positivity)
      have h2 : ∑ x ∈ Ω, Real.exp (sg * lam * (g x - m)) ≤
        (#Ω : ℝ) * Real.exp (lam ^ 2 * v / 8) := by
        have h2' := (div_le_iff₀ hcard).mp (hg (sg * lam)); rw [mul_pow, hsg, one_mul] at h2'
        exact h2'.trans_eq (mul_comm _ _)
      exact ((le_div_iff₀ (Real.exp_pos _)).mpr (h1.trans h2)).trans_eq (by
        rw [mul_div_assoc, ← Real.exp_sub]; congr 2; dsimp [lam, s, t']; field_simp [hv_pos.ne']
        rw [Real.sq_sqrt (by norm_num)]; ring)
    have hsub : A ⊆ B (fun x ↦ (F x).re) 1 ∪ B (fun x ↦ (F x).re) (-1) ∪
        B (fun x ↦ (F x).im) 1 ∪ B (fun x ↦ (F x).im) (-1) := fun x hx ↦ by
      rcases mem_filter.mp hx with ⟨hxΩ, hnorm⟩; by_contra hnot
      have hreμ : μ.re = (∑ y ∈ Ω, (F y).re) / (#Ω : ℝ) := by
        dsimp [μ]; rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
      have himμ : μ.im = (∑ y ∈ Ω, (F y).im) / (#Ω : ℝ) := by
        dsimp [μ]; rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.im_sum]
      simp only [B, mem_union, mem_filter, not_or, not_and, not_le, one_mul, neg_one_mul,
        ← hreμ, ← himμ] at hnot
      have hre2 : ((F x).re - μ.re) ^ 2 < t' ^ 2 := by nlinarith [hnot.1.1.1 hxΩ, hnot.1.1.2 hxΩ]
      have him2 : ((F x).im - μ.im) ^ 2 < t' ^ 2 := by nlinarith [hnot.1.2 hxΩ, hnot.2 hxΩ]
      have ht'2 : t' ^ 2 = t ^ 2 / 2 := by dsimp [t']; rw [div_pow, Real.sq_sqrt (by norm_num)]
      have hnsq : ‖F x - μ‖ ^ 2 = ((F x).re - μ.re) ^ 2 + ((F x).im - μ.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      nlinarith [norm_nonneg (F x - μ)]
    have hle4 : (#A : ℝ) / (#Ω : ℝ) ≤ 4 * Real.exp (-s) := by
      have hc : (#A : ℝ) ≤ #(B (fun x ↦ (F x).re) 1) + #(B (fun x ↦ (F x).re) (-1)) +
          #(B (fun x ↦ (F x).im) 1) + #(B (fun x ↦ (F x).im) (-1)) := by
        exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have hre1 := hone (fun x ↦ (F x).re) 1 (by norm_num) hre
      have hre2 := hone (fun x ↦ (F x).re) (-1) (by norm_num) hre
      have him1 := hone (fun x ↦ (F x).im) 1 (by norm_num) him
      have him2 := hone (fun x ↦ (F x).im) (-1) (by norm_num) him
      exact (div_le_iff₀ hcard).mpr (by linarith)
    set u := Real.exp (-s / 4); have hu : 0 < u := Real.exp_pos _
    have hexp : Real.exp (-s) = u ^ 4 := by
      rw [show -s = (4 : ℕ) * (-s / 4) by push_cast; ring, Real.exp_nat_mul]
    refine (le_min hle1 hle4).trans ((?_ : min 1 (4 * Real.exp (-s)) ≤ 2 * u).trans_eq
      (by congr 1; dsimp [u, s]; ring))
    rcases le_total (1 / 2 : ℝ) u with _ | hle
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by
        nlinarith [hexp, (pow_le_pow_left₀ hu.le hle 3).trans_eq (by norm_num : (1 / 2 : ℝ) ^ 3 =
          1 / 8)])

private lemma finset_mgf_le_of_partition_chain {X : Type*} [Fintype X] [Nonempty X]
    (F : X → ℝ) (lam : ℝ) {n : ℕ} (s : Fin n → ℝ) (P : Fin (n + 1) → Finset (Finset X))
    (hs : ∀ k : Fin n, 0 ≤ s k) (hpart : ∀ k : Fin (n + 1), (∀ A ∈ P k, A.Nonempty) ∧
      (P k : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ A ∈ P k, x ∈ A)
    (hP0 : P 0 = {Finset.univ}) (hPn : ∀ A ∈ P (Fin.last n), #A = 1)
    (href : ∀ k : Fin n, ∀ A ∈ P k.succ, ∃ B ∈ P k.castSucc, A ⊆ B)
    (hcoup : ∀ k : Fin n, ∀ B ∈ P k.castSucc, ∀ A₁ ∈ P k.succ, ∀ A₂ ∈ P k.succ,
      A₁ ⊆ B → A₂ ⊆ B → ∃ e : A₁ ≃ A₂, ∀ x : A₁, |F x.1 - F (e x).1| ≤ s k) :
    (∑ x : X, Real.exp (lam * (F x - (∑ y : X, F y) / (Fintype.card X : ℝ)))) /
        (Fintype.card X : ℝ) ≤ Real.exp (lam ^ 2 * (∑ k : Fin n, (s k) ^ 2) / 8) := by
  classical
  let avg (A : Finset X) : ℝ := (∑ x ∈ A, F x) / (#A : ℝ); set μ := avg Finset.univ
  rw [show (∑ y : X, F y) / (Fintype.card X : ℝ) = μ by simp [μ, avg]]
  let S (j : Fin (n + 1)) : ℝ := ∑ A ∈ P j, (#A : ℝ) * Real.exp (lam * (avg A - μ))
  have hstep (k : Fin n) : S k.succ ≤ S k.castSucc * Real.exp (lam ^ 2 * (s k) ^ 2 / 8) := by
    let ch (B : Finset X) := (P k.succ).filter (· ⊆ B)
    have hch_disj : (P k.castSucc : Set (Finset X)).PairwiseDisjoint ch := fun _ h₁ _ h₂ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro A h₁' h₂'
      obtain ⟨x, hx⟩ := (hpart k.succ).1 A (mem_filter.mp h₁').1
      exact Finset.disjoint_left.mp ((hpart k.castSucc).2.1 h₁ h₂ hne)
        ((mem_filter.mp h₁').2 hx) ((mem_filter.mp h₂').2 hx)
    have hB_eq B (hB : B ∈ P k.castSucc) : B = (ch B).biUnion id := by
      ext x; simp only [mem_biUnion, id_eq, ch, mem_filter]
      refine ⟨fun hxB ↦ ?_, fun ⟨_, ⟨_, hAB⟩, hxA⟩ ↦ hAB hxA⟩
      obtain ⟨A, hA, hxA⟩ := (hpart k.succ).2.2 x; obtain ⟨B', hB', hAB'⟩ := href k A hA
      exact ⟨A, ⟨hA, (by_contra fun hne' ↦ Finset.disjoint_left.mp
        ((hpart k.castSucc).2.1 hB' hB hne') (hAB' hxA) hxB : B' = B) ▸ hAB'⟩, hxA⟩
    rw [show S k.succ = ∑ A ∈ P k.succ, (#A : ℝ) * Real.exp (lam * (avg A - μ)) from rfl,
      show P k.succ =
        (P k.castSucc).biUnion ch by ext A; simp only [mem_biUnion, ch, mem_filter]; exact
        ⟨fun hA ↦ let ⟨B, hB, hAB⟩ := href k A hA; ⟨B, hB, hA, hAB⟩, fun ⟨_, _, hA, _⟩ ↦ hA⟩,
      sum_biUnion hch_disj, show S k.castSucc * _ = _ from sum_mul _ _ _]
    refine sum_le_sum fun B hB ↦ ?_
    obtain ⟨_, hxB₀⟩ := (hpart k.castSucc).1 B hB
    have hch_ne : (ch B).Nonempty := by
      rw [hB_eq B hB, mem_biUnion] at hxB₀; exact ⟨_, hxB₀.choose_spec.1⟩
    have hch_pd : (ch B : Set (Finset X)).PairwiseDisjoint id :=
      (hpart k.succ).2.1.subset (filter_subset _ _)
    obtain ⟨A₀, hA₀⟩ := hch_ne
    have hcard_eq A₁ (h₁ : A₁ ∈ ch B) A₂ (h₂ : A₂ ∈ ch B) : #A₁ = #A₂ := by
      obtain ⟨e, _⟩ := hcoup k B hB A₁ (mem_filter.mp h₁).1 A₂ (mem_filter.mp h₂).1
        (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
      simpa [Fintype.card_coe] using Fintype.card_congr e
    have hcardB : (#B : ℝ) = (#(ch B) : ℝ) * (#A₀ : ℝ) := by
      exact_mod_cast show #B = #(ch B) * #A₀ by
        conv_lhs => rw [hB_eq B hB]
        rw [card_biUnion hch_pd]; simp [sum_congr rfl fun A h ↦ hcard_eq A h A₀ hA₀, smul_eq_mul]
    have havg_B : avg B = (∑ A ∈ ch B, avg A) / (#(ch B) : ℝ) := by
      have hsumB : ∑ x ∈ B, F x = ∑ A ∈ ch B, ∑ x ∈ A, F x := by
        conv_lhs => rw [hB_eq B hB]
        simpa only [id_eq] using sum_biUnion hch_pd
      have hrew : ∑ A ∈ ch B, (∑ x ∈ A, F x) / (#A : ℝ) =
        (∑ A ∈ ch B, ∑ x ∈ A, F x) / (#A₀ : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [sum_congr rfl fun A h ↦ by rw [hcard_eq A h A₀ hA₀],
          ← sum_mul]
      dsimp [avg]; rw [hsumB, hcardB, hrew, div_div, mul_comm]
    have hosc A₁ (h₁ : A₁ ∈ ch B) A₂ (h₂ : A₂ ∈ ch B) : |avg A₁ - avg A₂| ≤ s k := by
      obtain ⟨e, he⟩ := hcoup k B hB A₁ (mem_filter.mp h₁).1 A₂ (mem_filter.mp h₂).1
        (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
      have hpos : (0 : ℝ) < (#A₁ : ℝ) :=
        Nat.cast_pos.mpr (card_pos.mpr ((hpart k.succ).1 A₁ (mem_filter.mp h₁).1))
      have hse : ∑ x ∈ A₂, F x = ∑ x : A₁, F (e x).1 := by
        rw [← Finset.sum_coe_sort A₂]; exact (Equiv.sum_comp e (fun y : A₂ ↦ F y.1)).symm
      dsimp [avg]; rw [← hcard_eq A₁ h₁ A₂ h₂, ← sub_div, abs_div, abs_of_pos hpos,
        div_le_iff₀ hpos, ← Finset.sum_coe_sort A₁ F, hse, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ he x).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]))
    have hhoeff := finset_exp_mul_sub_mean_le ⟨A₀, hA₀⟩ (hs k) hosc lam
    rw [← havg_B, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩))] at hhoeff
    have hrew : ∑ A ∈ ch B, (#A : ℝ) * Real.exp (lam * (avg A - μ)) = (#A₀ : ℝ) *
        Real.exp (lam * (avg B - μ)) * ∑ A ∈ ch B, Real.exp (lam * (avg A - avg B)) := by
      rw [mul_sum]; refine sum_congr rfl fun A hA ↦ ?_
      rw [hcard_eq A hA A₀ hA₀, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hhoeff
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans_eq (by rw [hcardB]; ring)
  have hind : ∀ j (hj : j ≤ n), S ⟨j, Nat.lt_succ_of_le hj⟩ ≤ (Fintype.card X : ℝ) *
      Real.exp (lam ^ 2 * (∑ i : Fin j, (s ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩) ^ 2) / 8) := by
    intro j; induction j with
    | zero => intro _; simp [S, show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, hP0, μ]
    | succ j ih =>
      intro hj; let k : Fin n := ⟨j, hj⟩
      calc S ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤ S k.castSucc * Real.exp (lam ^ 2 * (s k) ^ 2 / 8) :=
            hstep k
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (Nat.le_of_lt hj)) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, Fin.sum_univ_castSucc]; congr 2; simp [k]; ring
  have hlast : P (Fin.last n) = univ.image (fun x : X ↦ ({x} : Finset X)) := by
    ext A; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun hA ↦ let ⟨x, hx⟩ := card_eq_one.mp (hPn A hA); ⟨x, hx.symm⟩, ?_⟩
    rintro ⟨x, rfl⟩; obtain ⟨B, hB, hxB⟩ := (hpart (Fin.last n)).2.2 x
    obtain ⟨_, rfl⟩ := card_eq_one.mp (hPn B hB); rwa [mem_singleton.mp hxB]
  have hfinal := hind n le_rfl
  rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
    show S (Fin.last n) = ∑ x : X, Real.exp (lam * (F x - μ)) by
      dsimp [S]; rw [hlast, sum_image fun _ _ _ _ h ↦ singleton_injective h]
      exact sum_congr rfl fun x _ ↦ by simp [avg]] at hfinal
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

/-- **Complex Milman–Schechtman concentration inequality** on finite metric spaces of length at most
`l`. -/
theorem finset_concentration_of_hasMetricLengthAtMost {X : Type*} [Fintype X] [MetricSpace X]
    {l : ℝ} (hl : HasMetricLengthAtMost X l) (F : X → ℂ) {t : ℝ} (ht : 0 < t) :
    ((Set.ncard {x : X | t ≤ ‖F x - (∑ y : X, F y) / (Fintype.card X : ℂ)‖} : ℕ) : ℝ) /
        (Fintype.card X : ℝ) ≤ 2 * Real.exp (-t ^ 2 / (4 * l ^ 2 * finLipschitzNorm F ^ 2)) := by
  classical
  have _ : Nonempty X := hl.nonempty
  rcases hl with ⟨n, a, P, ha, hsqrt, hpart, hP0, hPn, href, hcoup⟩
  have hmgf (g : X → ℝ) (hg : finLipschitzNorm g ≤ finLipschitzNorm F) (lam : ℝ) :
      (∑ x ∈ (univ : Finset X), Real.exp (lam * (g x - (∑ y ∈ univ, g y) /
        (#(univ : Finset X) : ℝ)))) / (#(univ : Finset X) : ℝ) ≤
      Real.exp (lam ^ 2 * (l ^ 2 * finLipschitzNorm F ^ 2) / 8) := by
    simp only [card_univ]
    refine (finset_mgf_le_of_partition_chain g lam (fun k ↦ finLipschitzNorm g * a k) P
      (fun k ↦ mul_nonneg (finLipschitzNorm_nonneg g) (ha k).le) hpart hP0 hPn href
      fun k B hB A₁ h₁ A₂ h₂ h₁B h₂B ↦ ?_).trans (Real.exp_le_exp.mpr ?_)
    · obtain ⟨e, he⟩ := hcoup k B hB A₁ h₁ A₂ h₂ h₁B h₂B
      exact ⟨e, fun x ↦ by
        have hlip := norm_sub_le_finLipschitzNorm_mul_dist g x.1 (e x).1
        rw [Real.norm_eq_abs] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (he x) (finLipschitzNorm_nonneg g))⟩
    · have ha_le : ∑ k : Fin n, (a k) ^ 2 ≤ l ^ 2 := by
        rw [← Real.sq_sqrt (sum_nonneg fun k _ ↦ sq_nonneg (a k))]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ k : Fin n, (a k) ^ 2)]) hsqrt
      have hlip_nn := finLipschitzNorm_nonneg g
      rw [show ∑ k : Fin n, (finLipschitzNorm g * a k) ^ 2 =
        finLipschitzNorm g ^ 2 * ∑ k : Fin n, (a k) ^ 2 by simp_rw [mul_pow, ← mul_sum]]
      nlinarith [mul_le_mul (by nlinarith : finLipschitzNorm g ^ 2 ≤ finLipschitzNorm F ^ 2) ha_le
        (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _), show 0 ≤ lam ^ 2 / 8 by positivity]
  have htail := finset_complex_tail_of_mgf (univ_nonempty : (univ : Finset X).Nonempty)
    (mul_nonneg (sq_nonneg l) (sq_nonneg (finLipschitzNorm F))) ht
    (hmgf _ ((finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mpr fun x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂)))
    (hmgf _ ((finLipschitzNorm_le_iff (finLipschitzNorm_nonneg F)).mpr fun x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (norm_sub_le_finLipschitzNorm_mul_dist F x₁ x₂)))
  rw [show {x ∈ ((univ : Finset X) : Set X) | t ≤
    ‖F x - (∑ y ∈ univ, F y) / (#(univ : Finset X) : ℂ)‖} =
      {x : X | t ≤ ‖F x -
        (∑ y : X, F y) / (Fintype.card X : ℂ)‖} by ext x; simp, card_univ] at htail
  exact htail.trans_eq (by congr 2; ring)

end PartitionConcentration

section HammingAndEmbeddings

/-- A partial permutation of `Fin M` of length `A`, equipped with the Hamming metric. -/
@[ext] structure HammingPartialPerm (M A : ℕ) where
  /-- The underlying injective map `Fin A ↪ Fin M`. -/
  toEmbedding : Fin A ↪ Fin M

instance instCoeFunHammingPartialPerm (M A : ℕ) :
    CoeFun (HammingPartialPerm M A) (fun _ ↦ Fin A → Fin M) where coe π := π.toEmbedding

/-- Every `HammingPartialPerm` is injective as a map `Fin A → Fin M`. -/
lemma HammingPartialPerm.injective {M A : ℕ} (π : HammingPartialPerm M A) :
    Function.Injective π := π.toEmbedding.injective

/-- Canonical equivalence between `HammingPartialPerm M A` and `Fin A ↪ Fin M`. -/
def hammingPartialPermEquivEmbedding (M A : ℕ) : HammingPartialPerm M A ≃ (Fin A ↪ Fin M) :=
  ⟨HammingPartialPerm.toEmbedding, HammingPartialPerm.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instDecidableEqHammingPartialPerm (M A : ℕ) : DecidableEq (HammingPartialPerm M A) :=
  (hammingPartialPermEquivEmbedding M A).decidableEq

noncomputable instance instFintypeHammingPartialPerm (M A : ℕ) :
    Fintype (HammingPartialPerm M A) :=
  Fintype.ofEquiv (Fin A ↪ Fin M) (hammingPartialPermEquivEmbedding M A).symm

/-- Canonical Hamming `MetricSpace` structure on `HammingPartialPerm M A` via `hammingDist`. -/
instance instMetricSpaceHammingPartialPerm (M A : ℕ) : MetricSpace (HammingPartialPerm M A) where
  dist π₁ π₂ := (hammingDist (π₁ : Fin A → Fin M) (π₂ : Fin A → Fin M) : ℝ)
  dist_self π := by simp [hammingDist_self]
  dist_comm π₁ π₂ := by rw [hammingDist_comm]
  dist_triangle π₁ π₂ π₃ := by exact_mod_cast hammingDist_triangle (π₁ : Fin A → Fin M) π₂ π₃
  eq_of_dist_eq_zero {π₁ π₂} h := HammingPartialPerm.ext (Function.Embedding.ext fun j ↦
    congrFun (eq_of_hammingDist_eq_zero (by exact_mod_cast h :
      hammingDist (π₁ : Fin A → Fin M) (π₂ : Fin A → Fin M) = 0)) j)

/-- Explicit Hamming distance formula on `HammingPartialPerm M A`. -/
@[simp] lemma dist_hammingPartialPerm {M A : ℕ} (π₁ π₂ : HammingPartialPerm M A) :
    dist π₁ π₂ = (#(univ.filter fun j : Fin A ↦ π₁ j ≠ π₂ j) : ℝ) := rfl

/-- The cardinality of `HammingPartialPerm M A` is `M.descFactorial A`. -/
theorem card_hammingPartialPerm (M A : ℕ) :
    Fintype.card (HammingPartialPerm M A) = Nat.descFactorial M A := by
  rw [Fintype.card_congr (hammingPartialPermEquivEmbedding M A), Fintype.card_embedding_eq]; simp

private def prefixCell {X α : Type*} [Fintype X] [DecidableEq α] {q : ℕ}
    (e : X ≃ (Fin q ↪ α)) (k : Fin (q + 1)) (x : X) : Finset X :=
  univ.filter fun y ↦ ∀ j : Fin q, j.1 < k.1 → e y j = e x j

private lemma prefixCell_spec {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    {q : ℕ} (e : X ≃ (Fin q ↪ α)) (hq : q ≤ Fintype.card α) :
    let P : Fin (q + 1) → Finset (Finset X) := fun k ↦ univ.image (prefixCell e k)
    (∀ k : Fin (q + 1), (∀ C ∈ P k, C.Nonempty) ∧
      (P k : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ C ∈ P k, x ∈ C) ∧
    P 0 = {univ} ∧ (∀ C ∈ P (Fin.last q), #C = 1) ∧
    (∀ k : Fin q, ∀ C ∈ P k.succ, ∃ B ∈ P k.castSucc, C ⊆ B) ∧
    (∀ k : Fin q, ∀ B ∈ P k.castSucc, ∀ C₁ ∈ P k.succ, ∀ C₂ ∈ P k.succ,
      C₁ ⊆ B → C₂ ⊆ B → ∃ (r s : α) (φ : C₁ ≃ C₂),
        ∀ x : C₁, r = e x.1 k ∧ e (φ x).1 = (e x.1).trans (Equiv.swap r s).toEmbedding) := by
  intro P
  have hself k x : x ∈ prefixCell e k x := by simp [prefixCell]
  have hne : Nonempty X := ⟨e.symm ((Fin.castLEEmb hq).trans (Fintype.equivFin α).symm.toEmbedding)⟩
  refine ⟨fun k ↦ ⟨fun C hC ↦ by rcases mem_image.mp hC with ⟨x, _, rfl⟩; exact ⟨x, hself k x⟩,
      fun C₁ h₁ C₂ h₂ hneC ↦ ?_, fun x ↦ ⟨prefixCell e k x, mem_image_of_mem _ (mem_univ x),
        hself k x⟩⟩,
      ?_, ?_, ?_, ?_⟩
  · rw [mem_coe, mem_image] at h₁ h₂
    rcases h₁ with ⟨x₁, _, rfl⟩; rcases h₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂; apply hneC; ext z
    have hy₁' := (mem_filter.mp hy₁).2; have hy₂' := (mem_filter.mp hy₂).2
    simp only [prefixCell, mem_filter, mem_univ, true_and]
    exact ⟨fun h j hj ↦ (h j hj).trans ((hy₁' j hj).symm.trans (hy₂' j hj)),
      fun h j hj ↦ (h j hj).trans ((hy₂' j hj).symm.trans (hy₁' j hj))⟩
  · ext C; simp only [P, mem_image, mem_univ, true_and, mem_singleton]
    have h0 x : prefixCell e 0 x = univ := by ext y; simp [prefixCell]
    exact ⟨fun ⟨x, h⟩ ↦ h ▸ h0 x, fun h ↦ let ⟨x₀⟩ := hne; ⟨x₀, h ▸ h0 x₀⟩⟩
  · intro C hC; rcases mem_image.mp hC with ⟨x, _, rfl⟩
    rw [show prefixCell e (Fin.last q) x = {x} by
      ext y; simp only [prefixCell, mem_filter, mem_univ, true_and, mem_singleton, Fin.val_last]
      exact ⟨fun h ↦ e.injective (Function.Embedding.ext fun j ↦ h j j.2), fun h j _ ↦ by rw [h]⟩,
      card_singleton]
  · intro k C hC; rcases mem_image.mp hC with ⟨x, _, rfl⟩
    refine ⟨prefixCell e k.castSucc x, mem_image_of_mem _ (mem_univ x), fun y hy ↦ ?_⟩
    simp only [prefixCell, mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc] at hy ⊢
    exact fun j hj ↦ hy j (Nat.lt_succ_of_lt hj)
  · intro k B hB C₁ hC₁ C₂ hC₂ hC₁B hC₂B
    rcases mem_image.mp hB with ⟨_, _, rfl⟩
    rcases mem_image.mp hC₁ with ⟨x₁, _, rfl⟩; rcases mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
    have hpref j (hj : j.1 < k.1) : e x₁ j = e x₂ j :=
      ((mem_filter.mp (hC₁B (hself _ x₁))).2 j hj).trans
        ((mem_filter.mp (hC₂B (hself _ x₂))).2 j hj).symm
    set r := e x₁ k; set s := e x₂ k
    let ψ (y : X) : X := e.symm ((e y).trans (Equiv.swap r s).toEmbedding)
    have hψ_inv y : ψ (ψ y) = y := by apply e.injective; ext j; simp [ψ]
    have hmap p₁ p₂ (hpr : ∀ j : Fin q, j.1 < k.1 → e p₁ j = e p₂ j)
        y (hy : y ∈ prefixCell e k.succ p₁) :
        e.symm ((e y).trans (Equiv.swap (e p₁ k) (e p₂ k)).toEmbedding) ∈
          prefixCell e k.succ p₂ := by
      have hy' := (mem_filter.mp hy).2
      simp only [prefixCell, mem_filter, mem_univ, true_and, Fin.val_succ] at hy' ⊢
      intro j hj; simp only [Equiv.apply_symm_apply, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hjk : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        rw [hy' j (Nat.lt_succ_of_lt hlt), Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hjk ((e p₁).injective h))
          (fun h ↦ hjk ((e p₂).injective ((hpr j hlt).symm.trans h))), hpr j hlt]
      · have hjk : j = k := Fin.ext heq; subst hjk
        rw [hy' j (Nat.lt_succ_self _), Equiv.swap_apply_left]
    exact ⟨r, s, ⟨fun x ↦ ⟨ψ x.1, hmap x₁ x₂ hpref x.1 x.2⟩,
      fun y ↦ ⟨ψ y.1, by
        simpa [ψ, Equiv.swap_comm] using hmap x₂ x₁ (fun j hj ↦ (hpref j hj).symm) y.1 y.2⟩,
      fun x ↦ Subtype.ext (hψ_inv x.1), fun y ↦ Subtype.ext (hψ_inv y.1)⟩,
      fun x ↦ ⟨((mem_filter.mp x.2).2 k (Nat.lt_succ_self _)).symm, by simp [ψ]⟩⟩

/-- For `A ≤ M`, `HammingPartialPerm M A` has metric space length at most `2 * √A`. -/
theorem hasMetricLengthAtMost_hammingPartialPerm {M A : ℕ} (hAM : A ≤ M) :
    HasMetricLengthAtMost (HammingPartialPerm M A) (2 * Real.sqrt (A : ℝ)) := by
  classical
  obtain ⟨hpart, hP0, hPlast, href, hcoup⟩ :=
    prefixCell_spec (hammingPartialPermEquivEmbedding M A) (by simpa using hAM)
  refine ⟨A, fun _ ↦ 2,
    fun k ↦ univ.image (prefixCell (hammingPartialPermEquivEmbedding M A) k),
    fun _ ↦ by norm_num, ?_, hpart, hP0, hPlast, href, fun k B hB C₁ h₁ C₂ h₂ h₁B h₂B ↦ ?_⟩
  · rw [show ∑ _k : Fin A, (2 : ℝ) ^ 2 = 2 ^ 2 * (A : ℝ) by simp; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · obtain ⟨r, s, φ, hφ⟩ := hcoup k B hB C₁ h₁ C₂ h₂ h₁B h₂B; refine ⟨φ, fun x ↦ ?_⟩
    dsimp only; rw [dist_hammingPartialPerm]
    set D := univ.filter fun j : Fin A ↦ x.1 j ≠ (φ x).1 j
    have himg : D.image (fun j : Fin A ↦ x.1 j) ⊆ ({r, s} : Finset (Fin M)) := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨j, hjD, rfl⟩
      have hne : x.1 j ≠ Equiv.swap r s (x.1 j) := by
        have hdj := (mem_filter.mp hjD).2
        change x.1.toEmbedding j ≠ (hammingPartialPermEquivEmbedding M A (φ x).1) j at hdj
        rwa [Function.Embedding.ext_iff.mp (hφ x).2 j] at hdj
      rw [mem_insert, mem_singleton]; by_contra hnot; push Not at hnot
      exact hne (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2).symm
    exact_mod_cast ((card_image_of_injective D x.1.injective).symm.le.trans
      (card_le_card himg)).trans card_le_two

/-- **Complex concentration on partial permutations**. -/
theorem hammingPartialPerm_concentration {M A : ℕ} (hAM : A ≤ M)
    (F : HammingPartialPerm M A → ℂ) {t : ℝ} (ht : 0 < t) :
    ((Set.ncard {π : HammingPartialPerm M A |
        t ≤ ‖F π - (∑ σ : HammingPartialPerm M A, F σ) /
          (Fintype.card (HammingPartialPerm M A) : ℂ)‖} : ℕ) : ℝ) /
        (Fintype.card (HammingPartialPerm M A) : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (16 * (A : ℝ) * finLipschitzNorm F ^ 2)) :=
  (finset_concentration_of_hasMetricLengthAtMost
    (hasMetricLengthAtMost_hammingPartialPerm hAM) F ht).trans_eq
    (by congr 2; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg A)]; ring)

end HammingAndEmbeddings

section ComplexSwapLipschitz
variable {V : Type*} [DecidableEq V]

/-- A complex function `F` on `Finset V` is `c`-swap-Lipschitz on `U.powersetCard q`. -/
def IsComplexSwapLipschitz (U : Finset V) (q : ℕ) (c : ℝ) (F : Finset V → ℂ) : Prop :=
  ∀ Q ∈ U.powersetCard q, ∀ u ∈ Q, ∀ v ∈ U \ Q, ‖F (insert v (Q.erase u)) - F Q‖ ≤ c

/-- Characterization of `IsComplexSwapLipschitz`. -/
@[simp, grind =] lemma isComplexSwapLipschitz_iff {U : Finset V} {q : ℕ} {c : ℝ}
    {F : Finset V → ℂ} : IsComplexSwapLipschitz U q c F ↔
      ∀ Q ∈ U.powersetCard q, ∀ u ∈ Q, ∀ v ∈ U \ Q,
        ‖F (insert v (Q.erase u)) - F Q‖ ≤ c := Iff.rfl

/-- **Complex swap-Lipschitz concentration on `U.powersetCard q`**. -/
theorem powersetCard_complex_concentration {U : Finset V} {q : ℕ} {c t : ℝ} {F : Finset V → ℂ}
    (_hq : 0 < q) (hqU : q ≤ #U) (hc : 0 ≤ c) (hF : IsComplexSwapLipschitz U q c F) (ht : 0 < t) :
    ((Set.ncard {Q ∈ (U.powersetCard q : Set (Finset V)) |
        t ≤ ‖F Q - (∑ P ∈ U.powersetCard q, F P) / (#(U.powersetCard q) : ℂ)‖} : ℕ) : ℝ) /
        (#(U.powersetCard q) : ℝ) ≤ 2 * Real.exp (-t ^ 2 / (4 * (q : ℝ) * c ^ 2)) := by
  classical
  let E := Fin q ↪ ↥U; let img (π : E) : Finset V := univ.image fun j ↦ (π j).1
  have himg_mem (π : E) : img π ∈ U.powersetCard q := mem_powersetCard.mpr
    ⟨fun _ hx ↦ by rcases mem_image.mp hx with ⟨j, _, rfl⟩; exact (π j).2,
      by change (univ.image (Subtype.val ∘ π)).card = q
         rw [card_image_of_injective _ (Subtype.val_injective.comp π.injective), card_fin]⟩
  have hfiber_card Q (hQ : Q ∈ U.powersetCard q) :
      #(univ.filter fun π : E ↦ img π = Q) = q.factorial := by
    rcases mem_powersetCard.mp hQ with ⟨hQU, hQc⟩
    let fe : {π : E // img π = Q} ≃ (Fin q ≃ Q) :=
      { toFun := fun ⟨π, hπ⟩ ↦ Equiv.ofBijective (fun j ↦ ⟨(π j).1,
          hπ ▸ mem_image_of_mem _ (mem_univ j)⟩) ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ π.injective (Subtype.ext (congrArg (fun z : Q ↦ z.1) h)),
              by rw [Fintype.card_fin, Fintype.card_coe, hQc]⟩)
        invFun := fun φ ↦ ⟨⟨fun j ↦ ⟨(φ j).1, hQU (φ j).2⟩, fun _ _ h ↦ φ.injective
            (Subtype.ext (congrArg (fun z : ↥U ↦ z.1) h))⟩, by
          ext x; simp only [img, mem_image, mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (φ j).2,
            fun hx ↦ ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Function.Embedding.ext fun _ ↦ Subtype.ext rfl)
        right_inv := fun _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr fe, Fintype.card_congr (Equiv.equivCongr
      (Equiv.refl _) (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQc]))),
      Fintype.card_perm, Fintype.card_fin]
  have hsum_eq (h : Finset V → ℝ) :
      ∑ π : E, h (img π) = (q.factorial : ℝ) * ∑ Q ∈ U.powersetCard q, h Q := by
    rw [← sum_fiberwise_of_maps_to (g := img) (t :=
      U.powersetCard q) (fun π _ ↦ himg_mem π), mul_sum]
    exact sum_congr rfl fun Q hQ ↦ by
      rw [sum_congr rfl fun π hπ ↦ by rw [(mem_filter.mp hπ).2], sum_const, hfiber_card Q hQ,
        nsmul_eq_mul]
  have hcardE : (Fintype.card E : ℝ) = (q.factorial : ℝ) * (#(U.powersetCard q) : ℝ) := by
    simpa using hsum_eq (fun _ ↦ 1)
  have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hq' : q ≤ Fintype.card ↥U := by simpa using hqU
  have _ : Nonempty E := ⟨(Fin.castLEEmb hq').trans (Fintype.equivFin ↥U).symm.toEmbedding⟩
  obtain ⟨hpart, hP0, hPlast, href, hcoup⟩ := prefixCell_spec (Equiv.refl E) hq'
  have hmgf_real (g : Finset V → ℝ)
      (hg : ∀ Q ∈ U.powersetCard q, ∀ u ∈ Q, ∀ v ∈ U \ Q, |g (insert v (Q.erase u)) - g Q| ≤ c)
      (lam : ℝ) : (∑ Q ∈ U.powersetCard q, Real.exp (lam * (g Q -
        (∑ P ∈ U.powersetCard q, g P) / (#(U.powersetCard q) : ℝ)))) /
          (#(U.powersetCard q) : ℝ) ≤ Real.exp (lam ^ 2 * ((q : ℝ) * c ^ 2) / 8) := by
    have hmean : (∑ π : E, g (img π)) / (Fintype.card E : ℝ) =
        (∑ P ∈ U.powersetCard q, g P) / (#(U.powersetCard q) : ℝ) := by
      rw [hsum_eq g, hcardE]; field_simp [hfac_ne]
    have hE := (finset_mgf_le_of_partition_chain (fun π : E ↦ g (img π)) lam (fun _ ↦ c)
      (fun k ↦ univ.image (prefixCell (Equiv.refl E) k)) (fun _ ↦ hc) hpart hP0 hPlast
      href fun k B hB C₁ h₁ C₂ h₂ h₁B h₂B ↦ ?_).trans_eq
      (by rw [show ∑ _k : Fin q, c ^ 2 = (q : ℝ) * c ^ 2 by simp])
    · rw [hmean, hsum_eq (fun Q ↦ Real.exp (lam * (g Q - (∑ P ∈ U.powersetCard q, g P) /
        (#(U.powersetCard q) : ℝ)))), hcardE, mul_div_mul_left _ _ hfac_ne] at hE; exact hE
    · obtain ⟨r, s, e, he⟩ := hcoup k B hB C₁ h₁ C₂ h₂ h₁B h₂B; refine ⟨e, fun x ↦ ?_⟩
      rw [show (e x).1 = x.1.trans (Equiv.swap r s).toEmbedding from (he x).2]
      set Q := img x.1; set Q' := img (x.1.trans (Equiv.swap r s).toEmbedding)
      have hr_mem : r.1 ∈ Q := (he x).1 ▸ mem_image_of_mem _ (mem_univ k)
      have hQ_mem := himg_mem x.1; have hQ'_card : #Q' = q := (mem_powersetCard.mp (himg_mem _)).2
      have hQ_card : #Q = q := (mem_powersetCard.mp hQ_mem).2
      by_cases hs_mem : s.1 ∈ Q
      · have hsub : Q' ⊆ Q := fun z hz ↦ by
          rcases mem_image.mp hz with ⟨j, _, rfl⟩; change (Equiv.swap r s (x.1 j)).1 ∈ Q
          by_cases h1 : x.1 j = r; · rw [h1, Equiv.swap_apply_left]; exact hs_mem
          by_cases h2 : x.1 j = s; · rw [h2, Equiv.swap_apply_right]; exact hr_mem
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact mem_image_of_mem _ (mem_univ j)
        rw [eq_of_subset_of_card_le hsub (by omega), sub_self, abs_zero]; exact hc
      · have hsub : Q' ⊆ insert s.1 (Q.erase r.1) := fun z hz ↦ by
          rcases mem_image.mp hz with ⟨j, _, rfl⟩; change (Equiv.swap r s (x.1 j)).1 ∈ _
          by_cases h1 : x.1 j = r; · rw [h1, Equiv.swap_apply_left]; exact mem_insert_self _ _
          have h2 : x.1 j ≠ s := fun h ↦ hs_mem (h ▸ mem_image_of_mem _ (mem_univ j))
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun he ↦ h1 (Subtype.ext he),
            mem_image_of_mem _ (mem_univ j)⟩)
        have hins : #(insert s.1 (Q.erase r.1)) = q := by
          rw [card_insert_of_notMem (fun h ↦ hs_mem (mem_of_mem_erase h)),
            card_erase_of_mem hr_mem, hQ_card]; omega
        rw [eq_of_subset_of_card_le hsub (by omega), abs_sub_comm]
        exact hg Q hQ_mem r.1 hr_mem s.1 (mem_sdiff.mpr ⟨s.2, hs_mem⟩)
  have hΩ_ne : (U.powersetCard q).Nonempty :=
    card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos hqU)
  refine (finset_complex_tail_of_mgf hΩ_ne (mul_nonneg (Nat.cast_nonneg q) (sq_nonneg c)) ht
    (hmgf_real (fun Q ↦ (F Q).re) fun Q hQ u hu v hv ↦ by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hF Q hQ u hu v hv))
    (hmgf_real (fun Q ↦ (F Q).im) fun Q hQ u hu v hv ↦ by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hF Q hQ u hu v hv))).trans_eq
    (by congr 2; ring)

end ComplexSwapLipschitz
end Papers.arxiv_2107_08276
