module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aischa Amrhein, "Characterizing Biautomatic
   Groups", arXiv:2105.07509 (v1), https://arxiv.org/abs/2105.07509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07509.Defs

import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Bounded Length Difference for Finite-to-One Regular Languages

This module formalizes Lemma `lem: bounded length difference` from Aischa Amrhein's
*Characterizing Biautomatic Groups* (`arXiv:2105.07509v1`, lines 119-125 of
`Characterizing_Biautomatic.tex`), together with the closed Cayley-ball finiteness lemma and
the left- and right-concatenated bounds needed for the characterization of biautomatic groups.

## Main declarations

- `finite_mulCayley_dist_le`: Closed balls in `(mulCayley A).dist` are finite when `A` is a
  finite semigroup generating set of `G`.
- `bounded_length_difference`: Bound on `|w₁.length - w₂.length|` for `w₁, w₂ ∈ L` when
  `uniformPathDist A (a.toList ++ w₁) w₂ ≤ k` and `L` is regular and finite-to-one.
- `bounded_length_difference_concat`: Bound on `|(a.toList ++ w₁).length - w₂.length|` under
  the same hypotheses.
- `bounded_length_difference_right`: Right-concatenated variant bounding
  `|(w₁ ++ a.toList).length - w₂.length|` when `uniformPathDist A (w₁ ++ a.toList) w₂ ≤ k`.

## Source correspondence

- Paper: Aischa Amrhein, *Characterizing Biautomatic Groups*, `arXiv:2105.07509v1`,
  `Characterizing_Biautomatic.tex`:
  - `` (L119-125) — `bounded_length_difference`,
    `bounded_length_difference_concat`, `bounded_length_difference_right`.

## Formalization notes

None (proven under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2105_07509

open SimpleGraph

section CayleyBallFiniteness

/-- For a finite semigroup generating set `A` of `G`, every closed ball of radius `r` in the
Cayley graph `mulCayley A` is finite. -/
theorem finite_mulCayley_dist_le {G : Type*} [Group G] {A : Set G} (hAFin : A.Finite)
    (hA : Subsemigroup.closure A = ⊤) (y : G) (r : ℕ) :
    {z : G | (mulCayley A).dist y z ≤ r}.Finite := by
  have hAsub : Subgroup.closure A = ⊤ :=
    subgroup_closure_eq_top_of_subsemigroup_closure_eq_top hA
  have hconn : (mulCayley A).Connected :=
    connected_mulCayley_of_subsemigroup_closure_eq_top hA
  have hsub : {z : G | (mulCayley A).dist y z ≤ r} ⊆
      (fun g : G ↦ y * g) '' {g : G | Group.wordLength A g ≤ r} := by
    intro z hz
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist y z
    have hwalk : ∃ q : (mulCayley A).Walk y z, q.length ≤ r := ⟨p, hp.symm ▸ hz⟩
    obtain ⟨L, hLlen, hLmem, hLprod⟩ :=
      (SimpleGraph.exists_walk_length_le_mulCayley_iff_mem A).mp hwalk
    have hword : Monoid.IsWordOver (Group.symmUnit A) L (y⁻¹ * z) := by
      refine Monoid.isWordOver_iff.mpr ⟨fun g hg ↦ ?_, hLprod⟩
      rcases hLmem g hg with hgA | hginv
      · exact Group.mem_symmUnit_iff.mpr (Or.inl hgA)
      · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl hginv))
    have hlen : Group.wordLength A (y⁻¹ * z) ≤ r := by
      rw [Group.wordLength_def]
      exact (Monoid.setWordLength_le_length hword).trans hLlen
    exact ⟨y⁻¹ * z, hlen, mul_inv_cancel_left y z⟩
  exact ((Group.finite_setOf_wordLength_le hAsub hAFin r).image (fun g ↦ y * g)).subset hsub

private lemma mulCayley_dist_left_mul {G : Type*} [Group G] (A : Set G) (g x y : G) :
    (mulCayley A).dist (g * x) (g * y) = (mulCayley A).dist x y := by
  have h := (mulCayleyMulLeftIso A g).dist_eq x y
  simpa [mulCayleyMulLeftIso_apply] using h

private lemma mulCayley_dist_eq_one {G : Type*} [Group G] (A : Set G) (y z : G) :
    (mulCayley A).dist y z = (mulCayley A).dist 1 (y⁻¹ * z) := by
  have h := mulCayley_dist_left_mul A y⁻¹ y z
  simpa using h.symm

private lemma mem_ball_image_of_dist_le {G : Type*} [Group G] {A : Set G}
    (hAFin : A.Finite) (hA : Subsemigroup.closure A = ⊤) (r : ℕ) (y z : G)
    (hdist : (mulCayley A).dist y z ≤ r) :
    let B : Finset G :=
      by classical exact (finite_mulCayley_dist_le hAFin hA 1 r).toFinset
    by classical exact z ∈ B.image (fun g ↦ y * g) := by
  classical
  dsimp only
  rw [Finset.mem_image]
  refine ⟨y⁻¹ * z, ?_, mul_inv_cancel_left y z⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← mulCayley_dist_eq_one]
  exact hdist

end CayleyBallFiniteness

section PrefixLoopPumping

private def repWord {α : Type*} (v : List α) : ℕ → List α
  | 0 => []
  | n + 1 => v ++ repWord v n

private lemma repWord_length {α : Type*} (v : List α) :
    ∀ n : ℕ, (repWord v n).length = n * v.length
  | 0 => by simp [repWord]
  | n + 1 => by
      simp only [repWord, List.length_append, repWord_length v n, Nat.succ_mul]
      exact Nat.add_comm v.length (n * v.length)

private lemma wordEval_repWord {G : Type*} [Group G] (A : Set G) {v : List A}
    (hv : wordEval A v = 1) : ∀ n : ℕ, wordEval A (repWord v n) = 1
  | 0 => by simp [repWord]
  | n + 1 => by simp [repWord, wordEval_append, hv, wordEval_repWord A hv n]

private lemma evalFrom_repWord {α σ : Type*} (M : DFA α σ) {s : σ} {v : List α}
    (hv : M.evalFrom s v = s) : ∀ n : ℕ, M.evalFrom s (repWord v n) = s
  | 0 => by simp [repWord]
  | n + 1 => by rw [repWord, M.evalFrom_of_append, hv, evalFrom_repWord M hv n]

/-- If every prefix `w.take i` for `i ∈ Finset.Icc a b` evaluates into a finite set `S : Finset G`
and `w ∈ M.accepts` for a finite-to-one DFA `M`, then `b + 1 - a ≤ Fintype.card σ * S.card`. -/
private lemma card_Icc_le_of_prefix_eval_mem {G σ : Type*} [Group G] [Fintype σ]
    {A : Set G} (M : DFA A σ) (hfin : FiniteToOne A M.accepts)
    {w : List A} (hw : w ∈ M.accepts) {a b : ℕ} (hb : b ≤ w.length)
    (S : Finset G) (hS : ∀ i ∈ Finset.Icc a b, wordEval A (w.take i) ∈ S) :
    b + 1 - a ≤ Fintype.card σ * S.card := by
  classical
  by_contra! hlt
  let f : ℕ → σ × G := fun i ↦ (M.eval (w.take i), wordEval A (w.take i))
  have hmaps : Set.MapsTo f (Finset.Icc a b : Set ℕ)
      (((Finset.univ : Finset σ) ×ˢ S : Finset (σ × G)) : Set (σ × G)) := by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, f]
    exact hS i (Finset.mem_coe.mp hi)
  have hcard : ((Finset.univ : Finset σ) ×ˢ S).card < (Finset.Icc a b).card := by
    simpa [Finset.card_product, Finset.card_univ, Nat.card_Icc] using hlt
  obtain ⟨i₁, hi₁, i₂, hi₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  wlog hij : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ hi₂ i₁ hi₁ hne.symm heq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hij) hne.symm)
  have hi₂_le : i₂ ≤ w.length := (Finset.mem_Icc.mp hi₂).2.trans hb
  let u : List A := w.take i₁
  let v : List A := (w.drop i₁).take (i₂ - i₁)
  let z : List A := w.drop i₂
  have huv : u ++ v = w.take i₂ := by
    have hsum : i₂ = i₁ + (i₂ - i₁) := (Nat.add_sub_of_le hij.le).symm
    conv_rhs => rw [hsum, List.take_add]
  have huvz : u ++ v ++ z = w := by
    rw [huv, List.take_append_drop]
  have hv_len : 0 < v.length := by
    simp only [v, List.length_take, List.length_drop]
    omega
  have heq_eval : M.eval (u ++ v) = M.eval u := by
    rw [huv]
    exact (Prod.ext_iff.mp heq).1.symm
  have hv_state : M.evalFrom (M.eval u) v = M.eval u := by
    have happ : M.eval (u ++ v) = M.evalFrom (M.eval u) v := M.evalFrom_of_append M.start u v
    rwa [← happ]
  have hv_val : wordEval A v = 1 := by
    have hprod : wordEval A u = wordEval A (u ++ v) := by
      rw [huv]
      exact (Prod.ext_iff.mp heq).2
    rw [wordEval_append] at hprod
    exact left_eq_mul.mp hprod
  let pump : ℕ → List A := fun n ↦ u ++ repWord v n ++ z
  have hpump_inj : Function.Injective pump := by
    intro m n hmn
    have hlen := congrArg List.length hmn
    simp only [pump, List.length_append, repWord_length] at hlen
    have hmul : m * v.length = n * v.length := by omega
    exact Nat.eq_of_mul_eq_mul_right hv_len hmul
  have hw_eval_eq : wordEval A w = wordEval A u * wordEval A z := by
    rw [← huvz, wordEval_append, wordEval_append, hv_val, mul_one]
  have hpump_mem :
      ∀ n : ℕ, pump n ∈ {x : List A | x ∈ M.accepts ∧ wordEval A x = wordEval A w} := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [DFA.mem_accepts]
      have hstate : M.eval (pump n) = M.eval w := by
        calc M.eval (u ++ repWord v n ++ z)
            = M.evalFrom (M.eval (u ++ repWord v n)) z := M.evalFrom_of_append M.start _ z
          _ = M.evalFrom (M.evalFrom (M.eval u) (repWord v n)) z := by
              rw [show M.eval (u ++ repWord v n) = M.evalFrom (M.eval u) (repWord v n) from
                M.evalFrom_of_append M.start u (repWord v n)]
          _ = M.evalFrom (M.eval u) z := by rw [evalFrom_repWord M hv_state n]
          _ = M.evalFrom (M.eval (u ++ v)) z := by rw [heq_eval]
          _ = M.eval (u ++ v ++ z) := (M.evalFrom_of_append M.start (u ++ v) z).symm
          _ = M.eval w := by rw [huvz]
      rw [hstate]
      exact M.mem_accepts.mp hw
    · simp only [pump, wordEval_append, wordEval_repWord A hv_val n, mul_one, hw_eval_eq]
  rw [finiteToOne_def] at hfin
  have hfin_range : (Set.range pump).Finite :=
    (hfin (wordEval A w)).subset (Set.range_subset_iff.mpr hpump_mem)
  exact (Set.infinite_range_of_injective hpump_inj) hfin_range

end PrefixLoopPumping

section BoundedLengthDifference

private lemma mulCayley_dist_take_le {G : Type*} [Group G] {A : Set G}
    {u v : List A} {k : ℝ} (huv : uniformPathDist A u v ≤ k) (i : ℕ) :
    (mulCayley A).dist (wordEval A (u.take i)) (wordEval A (v.take i)) ≤ Nat.floor k := by
  have h1 :
      oneComplexDist (mulCayley A) (cayleyPath A u (i : ℝ)) (cayleyPath A v (i : ℝ)) ≤ k :=
    (oneComplexDist_cayleyPath_le_uniformPathDist A u v (i : ℝ)).trans huv
  rw [cayleyPath_nat, cayleyPath_nat, oneComplexDist_vertexMap] at h1
  exact Nat.le_floor h1

private lemma length_le_of_uniformPathDist_le {G σ : Type*} [Group G] [Fintype σ]
    {A : Set G} (M : DFA A σ) (hfin : FiniteToOne A M.accepts) {k : ℝ}
    (B : Finset G)
    (hB : ∀ y z : G, (mulCayley A).dist y z ≤ Nat.floor k →
      z ∈ by classical exact B.image (fun g ↦ y * g))
    {u w₂ : List A} (hw₂ : w₂ ∈ M.accepts) (hdist : uniformPathDist A u w₂ ≤ k) :
    w₂.length ≤ u.length + Fintype.card σ * B.card := by
  classical
  let S : Finset G := B.image (fun g ↦ wordEval A u * g)
  have hmem : ∀ i ∈ Finset.Icc u.length w₂.length, wordEval A (w₂.take i) ∈ S := by
    intro i hi
    have htake : u.take i = u := List.take_of_length_le (Finset.mem_Icc.mp hi).1
    have hdi := mulCayley_dist_take_le hdist i
    rw [htake] at hdi
    simpa [S] using hB (wordEval A u) (wordEval A (w₂.take i)) hdi
  have hle := card_Icc_le_of_prefix_eval_mem M hfin hw₂ le_rfl S hmem
  have hcard : S.card ≤ B.card := Finset.card_image_le
  have hmul : Fintype.card σ * S.card ≤ Fintype.card σ * B.card :=
    Nat.mul_le_mul_left _ hcard
  omega

private lemma concat_length_le_of_uniformPathDist_le {G σ : Type*} [Group G] [Fintype σ]
    {A : Set G} (M : DFA A σ) (hfin : FiniteToOne A M.accepts) {k : ℝ}
    (B : Finset G)
    (hB : ∀ y z : G, (mulCayley A).dist y z ≤ Nat.floor k →
      z ∈ by classical exact B.image (fun g ↦ y * g))
    (a : Option A) {w₁ w₂ : List A} (hw₁ : w₁ ∈ M.accepts)
    (hdist : uniformPathDist A (a.toList ++ w₁) w₂ ≤ k) :
    (a.toList ++ w₁).length ≤ w₂.length + (Fintype.card σ * B.card + 1) := by
  classical
  let y : G := (wordEval A a.toList)⁻¹ * wordEval A w₂
  let S : Finset G := B.image (fun g ↦ y * g)
  have hmem : ∀ j ∈ Finset.Icc (w₂.length - a.toList.length) w₁.length,
      wordEval A (w₁.take j) ∈ S := by
    intro j hj
    have hj_ge : w₂.length - a.toList.length ≤ j := (Finset.mem_Icc.mp hj).1
    have hw₂_le : w₂.length ≤ a.toList.length + j := by omega
    have htake₂ : w₂.take (a.toList.length + j) = w₂ := List.take_of_length_le hw₂_le
    have htake₁ : (a.toList ++ w₁).take (a.toList.length + j) = a.toList ++ w₁.take j := by
      rw [List.take_add, List.take_left, List.drop_left]
    have hdi := mulCayley_dist_take_le hdist (a.toList.length + j)
    rw [htake₁, htake₂, wordEval_append, SimpleGraph.dist_comm] at hdi
    have hdy : (mulCayley A).dist y (wordEval A (w₁.take j)) ≤ Nat.floor k := by
      have hleft := mulCayley_dist_left_mul A (wordEval A a.toList) y (wordEval A (w₁.take j))
      have hy_eq : wordEval A a.toList * y = wordEval A w₂ := by
        simp [y]
      rw [hy_eq] at hleft
      rwa [← hleft]
    simpa [S] using hB y (wordEval A (w₁.take j)) hdy
  have hle := card_Icc_le_of_prefix_eval_mem M hfin hw₁ le_rfl S hmem
  have hcard : S.card ≤ B.card := Finset.card_image_le
  have hmul : Fintype.card σ * S.card ≤ Fintype.card σ * B.card :=
    Nat.mul_le_mul_left _ hcard
  have ha_len : a.toList.length ≤ 1 := by cases a <;> simp
  rw [List.length_append]
  omega

private lemma right_length_le_of_uniformPathDist_le {G σ : Type*} [Group G] [Fintype σ]
    {A : Set G} (M : DFA A σ) (hfin : FiniteToOne A M.accepts) {k : ℝ}
    (B : Finset G)
    (hB : ∀ y z : G, (mulCayley A).dist y z ≤ Nat.floor k →
      z ∈ by classical exact B.image (fun g ↦ y * g))
    (a : Option A) {w₁ w₂ : List A} (hw₁ : w₁ ∈ M.accepts)
    (hdist : uniformPathDist A (w₁ ++ a.toList) w₂ ≤ k) :
    (w₁ ++ a.toList).length ≤ w₂.length + (Fintype.card σ * B.card + 1) := by
  classical
  let y : G := wordEval A w₂
  let S : Finset G := B.image (fun g ↦ y * g)
  have hmem : ∀ j ∈ Finset.Icc w₂.length w₁.length, wordEval A (w₁.take j) ∈ S := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have htake₁ : (w₁ ++ a.toList).take j = w₁.take j :=
      List.take_append_of_le_length hj_mem.2
    have htake₂ : w₂.take j = w₂ := List.take_of_length_le hj_mem.1
    have hdi := mulCayley_dist_take_le hdist j
    rw [htake₁, htake₂, SimpleGraph.dist_comm] at hdi
    simpa [S] using hB y (wordEval A (w₁.take j)) hdi
  have hle := card_Icc_le_of_prefix_eval_mem M hfin hw₁ le_rfl S hmem
  have hcard : S.card ≤ B.card := Finset.card_image_le
  have hmul : Fintype.card σ * S.card ≤ Fintype.card σ * B.card :=
    Nat.mul_le_mul_left _ hcard
  have ha_len : a.toList.length ≤ 1 := by cases a <;> simp
  rw [List.length_append]
  omega

/-- Left-concatenated bounded length difference: if `A` is a finite semigroup generating set of
`G` and `L` is a finite-to-one regular language over `A`, then for every `k : ℝ` there exists
`N : ℕ` bounding `|(a.toList ++ w₁).length - w₂.length|` whenever `w₁, w₂ ∈ L`, `a : Option A`,
and `uniformPathDist A (a.toList ++ w₁) w₂ ≤ k`. -/
theorem bounded_length_difference_concat {G : Type*} [Group G]
    {A : Set G} (hAFin : A.Finite) (hA : Subsemigroup.closure A = ⊤)
    {L : Language A} (hL : L.IsRegular) (hfin : FiniteToOne A L) (k : ℝ) :
    ∃ N : ℕ, ∀ (a : Option A), ∀ w₁ ∈ L, ∀ w₂ ∈ L,
      uniformPathDist A (a.toList ++ w₁) w₂ ≤ k →
      (a.toList ++ w₁).length ≤ w₂.length + N ∧ w₂.length ≤ (a.toList ++ w₁).length + N := by
  classical
  by_cases hk : k < 0
  · refine ⟨0, fun a w₁ _ w₂ _ hdist ↦ ?_⟩
    exfalso
    exact (not_le_of_gt (lt_of_lt_of_le hk (uniformPathDist_nonneg A (a.toList ++ w₁) w₂))) hdist
  · obtain ⟨σ, hFintype, M, rfl⟩ := hL
    let B : Finset G := (finite_mulCayley_dist_le hAFin hA 1 (Nat.floor k)).toFinset
    have hB : ∀ y z : G, (mulCayley A).dist y z ≤ Nat.floor k →
        z ∈ by classical exact B.image (fun g ↦ y * g) := by
      intro y z hyz
      simpa [B] using mem_ball_image_of_dist_le hAFin hA (Nat.floor k) y z hyz
    refine ⟨Fintype.card σ * B.card + 1, fun a w₁ hw₁ w₂ hw₂ hdist ↦ ?_⟩
    refine ⟨concat_length_le_of_uniformPathDist_le M hfin B hB a hw₁ hdist, ?_⟩
    exact (length_le_of_uniformPathDist_le M hfin B hB hw₂ hdist).trans (Nat.le_add_right _ 1)

/-- If `A` is a finite semigroup generating set of `G` and `L` is a finite-to-one regular
language over `A`, then for every `k : ℝ` there exists `N : ℕ` such that whenever `a : Option A`
and `w₁, w₂ ∈ L` satisfy `uniformPathDist A (a.toList ++ w₁) w₂ ≤ k`, the lengths of `w₁` and
`w₂` differ by at most `N`. -/
theorem bounded_length_difference {G : Type*} [Group G]
    {A : Set G} (hAFin : A.Finite) (hA : Subsemigroup.closure A = ⊤)
    {L : Language A} (hL : L.IsRegular) (hfin : FiniteToOne A L) (k : ℝ) :
    ∃ N : ℕ, ∀ (a : Option A), ∀ w₁ ∈ L, ∀ w₂ ∈ L,
      uniformPathDist A (a.toList ++ w₁) w₂ ≤ k →
      w₁.length ≤ w₂.length + N ∧ w₂.length ≤ w₁.length + N := by
  obtain ⟨N₀, hN₀⟩ := bounded_length_difference_concat hAFin hA hL hfin k
  refine ⟨N₀ + 1, fun a w₁ hw₁ w₂ hw₂ hdist ↦ ?_⟩
  obtain ⟨h12, h21⟩ := hN₀ a w₁ hw₁ w₂ hw₂ hdist
  have ha_len : a.toList.length ≤ 1 := by cases a <;> simp
  rw [List.length_append] at h12 h21
  exact ⟨by omega, by omega⟩

/-- Right-concatenated bounded length difference: if `A` is a finite semigroup generating set of
`G` and `L` is a finite-to-one regular language over `A`, then for every `k : ℝ` there exists
`N : ℕ` bounding `|(w₁ ++ a.toList).length - w₂.length|` whenever `w₁, w₂ ∈ L`, `a : Option A`,
and `uniformPathDist A (w₁ ++ a.toList) w₂ ≤ k`. -/
theorem bounded_length_difference_right {G : Type*} [Group G]
    {A : Set G} (hAFin : A.Finite) (hA : Subsemigroup.closure A = ⊤)
    {L : Language A} (hL : L.IsRegular) (hfin : FiniteToOne A L) (k : ℝ) :
    ∃ N : ℕ, ∀ (a : Option A), ∀ w₁ ∈ L, ∀ w₂ ∈ L,
      uniformPathDist A (w₁ ++ a.toList) w₂ ≤ k →
      (w₁ ++ a.toList).length ≤ w₂.length + N ∧ w₂.length ≤ (w₁ ++ a.toList).length + N := by
  classical
  by_cases hk : k < 0
  · refine ⟨0, fun a w₁ _ w₂ _ hdist ↦ ?_⟩
    exfalso
    exact (not_le_of_gt (lt_of_lt_of_le hk (uniformPathDist_nonneg A (w₁ ++ a.toList) w₂))) hdist
  · obtain ⟨σ, hFintype, M, rfl⟩ := hL
    let B : Finset G := (finite_mulCayley_dist_le hAFin hA 1 (Nat.floor k)).toFinset
    have hB : ∀ y z : G, (mulCayley A).dist y z ≤ Nat.floor k →
        z ∈ by classical exact B.image (fun g ↦ y * g) := by
      intro y z hyz
      simpa [B] using mem_ball_image_of_dist_le hAFin hA (Nat.floor k) y z hyz
    refine ⟨Fintype.card σ * B.card + 1, fun a w₁ hw₁ w₂ hw₂ hdist ↦ ?_⟩
    refine ⟨right_length_le_of_uniformPathDist_le M hfin B hB a hw₁ hdist, ?_⟩
    exact (length_le_of_uniformPathDist_le M hfin B hB hw₂ hdist).trans (Nat.le_add_right _ 1)

end BoundedLengthDifference

end Papers.arxiv_2105_07509

end
