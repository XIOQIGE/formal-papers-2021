module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.DistinctElements
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Finset.LowestInsert
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.MedianTrick
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coverage Sketches and Subsampling Framework (`arXiv:2102.08476`, Sections 2.2 and 7)

This module formalizes the two core sketching primitives of McGregor, Tench, and Vu
(`arXiv:2102.08476`):

1. **Mergeable `F₀` Sketch** (`thm:F0-approximation`, `main.tex:226-228`): built directly on
   `Cslib.Streaming.kmvKey`, `Cslib.Streaming.kmvEstimate`, `Finset.lowest`, and
   `Cslib.Probability.isPairwiseIndependentHash_affineHash`. Merging sketches of a collection of
   sets equals the sketch of their union (`f0MergeFinset_eq_f0SketchOfSet_biUnion`), yielding
   `(1 ± ε)`-approximation with error probability at most `δ` in `O(ε⁻² log(δ⁻¹) log n)` bits.
2. **Universe Subsampling Framework** (`lem:sampling`, `main.tex:701-710`, and multi-guess
   termination, `main.tex:712-717`): built on `isKWiseIndependentHash_polynomialHash` and
   `dens_abs_sum_sub_expect_le_two_pow` (Schmidt–Siegel–Srinivasan Theorem 5).
3. **Trivial `Õ(ε⁻² m k)`-Space Streaming Algorithms** (`main.tex:239-241`): one-pass randomized
   streaming algorithms for `(1 + ε)`-approximate `Max Coverage` and `Max Unique Coverage`.

## Main definitions

* `F0SketchState`, `f0SketchOfSet`, `f0MergeFinset`, `f0Query`: mergeable KMV `F₀` sketch.
* `subsampledUniverse`: subset of elements passing a `k`-wise independent hash filter.
* `MultiGuessParams`: shared prime-field multi-guess subsampling configuration.
* `trivialSubsamplingAlg`: `Õ(ε⁻² m k)`-space streaming algorithm parameterized by objective.

## Main results

* `f0MergeFinset_eq_f0SketchOfSet_biUnion`: exact mergeability of `F₀` sketches across finsets.
* `theorem_F0_approximation`: concrete mergeable `F₀` sketch (`thm:F0-approximation`).
* `lemma_sampling_uc`, `lemma_sampling_mc`: subsampling concentration and approximation transfer
  (`lem:sampling`).
* `trivialSubsamplingMC_theorem`, `trivialSubsamplingUC_theorem`: `Õ(ε⁻² m k)`-space algorithms.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Fintype Cslib.Streaming Cslib.Probability
open scoped BigOperators

/-! ### General Density & Hash Family Helpers -/

section HashHelpers

/-- Union bound for `Finset.dens` over a finite indexed union. -/
theorem dens_biUnion_le_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (F : Finset β) (bad : β → Finset α) :
    (dens (F.biUnion bad) : ℝ) ≤ ∑ b ∈ F, (dens (bad b) : ℝ) := by
  simp only [Finset.nnratCast_dens, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_biUnion_le

/-- Pre-composing a pairwise independent hash family with an injective map preserves pairwise
independence. -/
theorem isPairwiseIndependentHash_comp_inj {ι X X' Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {h : ι → X → Y} (hh : IsPairwiseIndependentHash h) {f : X' → X}
    (hf : Function.Injective f) : IsPairwiseIndependentHash (fun θ x => h θ (f x)) where
  dens_filter_apply_eq x y := hh.dens_filter_apply_eq (f x) y
  dens_filter_apply_eq_and_apply_eq hx y₁ y₂ :=
    hh.dens_filter_apply_eq_and_apply_eq (hf.ne hx) y₁ y₂

/-- Post-composing a pairwise independent hash family with an equivalence preserves pairwise
independence. -/
theorem isPairwiseIndependentHash_postcomp_equiv {ι X Y Y' : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) (e : Y ≃ Y') :
    IsPairwiseIndependentHash (fun θ x => e (h θ x)) where
  dens_filter_apply_eq x y := by
    have hEq : (Finset.univ.filter fun i : ι => e (h i x) = y) =
        Finset.univ.filter fun i : ι => h i x = e.symm y := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact (e.eq_symm_apply).symm
    change dens (Finset.univ.filter fun i : ι => e (h i x) = y) = _
    rw [hEq, ← Fintype.card_congr e]
    exact hh.dens_filter_apply_eq x (e.symm y)
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    have hEq : (Finset.univ.filter fun i : ι => e (h i x₁) = y₁ ∧ e (h i x₂) = y₂) =
        Finset.univ.filter fun i : ι => h i x₁ = e.symm y₁ ∧ h i x₂ = e.symm y₂ := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      rw [← e.eq_symm_apply, ← e.eq_symm_apply]
    change dens (Finset.univ.filter fun i : ι => e (h i x₁) = y₁ ∧ e (h i x₂) = y₂) = _
    rw [hEq, ← Fintype.card_congr e]
    exact hh.dens_filter_apply_eq_and_apply_eq hx (e.symm y₁) (e.symm y₂)

/-- Explicit pairwise independent hash family on `Fin n` mapping into `Fin M` with `n ≤ M` and
`M = 2 ^ max 1 (Nat.clog 2 n)`, constructed from `Cslib.Probability.affineHash` over `ZMod 2`. -/
theorem exists_pairwiseIndependentHash_fin (n : ℕ) :
    ∃ (M : ℕ) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (h : ι → Fin n → Fin M),
      n ≤ M ∧ IsPairwiseIndependentHash h := by
  let ℓ : ℕ := max 1 (Nat.clog 2 n)
  let M : ℕ := 2 ^ ℓ
  have hle : n ≤ M := by
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right 1 _)
  have hcard : Fintype.card (Fin ℓ → ZMod 2) = M := by simp [M]
  let e : (Fin ℓ → ZMod 2) ≃ Fin M := (Fintype.equivFin (Fin ℓ → ZMod 2)).trans (finCongr hcard)
  let f : Fin n → (Fin ℓ → ZMod 2) := fun x => e.symm (Fin.castLE hle x)
  have hf : Function.Injective f := fun x y hxy =>
    Fin.castLE_injective hle (e.symm.injective hxy)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h : (Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) × (Fin ℓ → ZMod 2)) → Fin n → Fin M :=
    fun θ x => e (affineHash θ (f x))
  have hh : IsPairwiseIndependentHash h :=
    isPairwiseIndependentHash_postcomp_equiv
      (isPairwiseIndependentHash_comp_inj
        (isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin ℓ) (n := Fin ℓ)) hf) e
  exact ⟨M, _, inferInstance, ⟨(0, 0)⟩, h, hle, hh⟩

/-- Pre-composing a `k`-wise independent hash family with an injective map preserves `k`-wise
independence. -/
theorem isKWiseIndependentHash_comp_inj {ι X X' Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {k : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash k h) {f : X' → X}
    (hf : Function.Injective f) : IsKWiseIndependentHash k (fun θ x => h θ (f x)) :=
  hh.comp hf

/-- Existence of a prime `q` strictly above `max (max n 2) B` and at most `2 * max (max n 2) B`,
via Bertrand's postulate. -/
theorem exists_prime_gt_max (n B : ℕ) :
    ∃ q : ℕ, Nat.Prime q ∧ max (max n 2) B < q ∧ q ≤ 2 * max (max n 2) B := by
  have hne : max (max n 2) B ≠ 0 := by omega
  exact Nat.exists_prime_lt_and_le_two_mul (max (max n 2) B) hne

end HashHelpers

/-! ### Mergeable `F₀` Sketch (`thm:F0-approximation`, `main.tex:226-228`) -/

section F0Sketch

variable {ι α β : Type*} [LinearOrder α] {M : ℕ}

/-- State of a mergeable KMV `F₀` sketch with `c` independent copies over universe `α` and hash
codomain `Fin M`. -/
abbrev F0SketchState (α : Type*) (M c : ℕ) : Type _ :=
  Fin c → Finset (Fin M ×ₗ α)

/-- Build the `F₀` sketch of a single set `S : Finset α` under hash family `h` and seeds `ω`. -/
def f0SketchOfSet (h : ι → α → Fin M) (t c : ℕ) (ω : Fin c → ι) (S : Finset α) :
    F0SketchState α M c :=
  fun i => lowest t (S.image (kmvKey h (ω i)))

theorem f0SketchOfSet_apply (h : ι → α → Fin M) (t c : ℕ) (ω : Fin c → ι) (S : Finset α)
    (i : Fin c) : f0SketchOfSet h t c ω S i = lowest t (S.image (kmvKey h (ω i))) := by rfl

/-- Merge a finite family of `F₀` sketches indexed by `I : Finset β` by taking the `t` lowest keys
of their union in each copy. -/
def f0MergeFinset (t : ℕ) {c : ℕ} (M_s : β → F0SketchState α M c) (I : Finset β) :
    F0SketchState α M c :=
  fun i => lowest t (I.biUnion fun b => M_s b i)

theorem f0MergeFinset_apply (t : ℕ) {c : ℕ} (M_s : β → F0SketchState α M c) (I : Finset β)
    (i : Fin c) : f0MergeFinset t M_s I i = lowest t (I.biUnion fun b => M_s b i) := by rfl

/-- Congruence of `f0MergeFinset` on `I`. -/
theorem f0MergeFinset_congr (t : ℕ) {c : ℕ} {f g : β → F0SketchState α M c} {I : Finset β}
    (h : ∀ b ∈ I, f b = g b) :
    f0MergeFinset t f I = f0MergeFinset t g I := by
  funext i; simp only [f0MergeFinset]; congr 1
  exact Finset.biUnion_congr rfl fun b hb => by rw [h b hb]

/-- Query an `F₀` sketch by taking the median of the `c` per-copy KMV estimates. -/
noncomputable def f0Query (M t : ℕ) {c : ℕ} (q : F0SketchState α M c) : ℝ :=
  Cslib.median fun i => kmvEstimate M t (q i)

/-- **Mergeability of `F₀` sketches**: merging the `F₀` sketches of sets `{S b | b ∈ I}` yields
the exact `F₀` sketch of their union `I.biUnion S`. -/
theorem f0MergeFinset_eq_f0SketchOfSet_biUnion (h : ι → α → Fin M) (t c : ℕ) (ω : Fin c → ι)
    (S : β → Finset α) (I : Finset β) :
    f0MergeFinset t (fun b => f0SketchOfSet h t c ω (S b)) I =
      f0SketchOfSet h t c ω (I.biUnion S) := by
  funext i
  simp only [f0MergeFinset, f0SketchOfSet]
  set key := kmvKey h (ω i)
  set U := (I.biUnion S).image key
  refine lowest_eq_lowest_of_subset ?_ ?_
  · intro p hp
    obtain ⟨b, hbI, hpb⟩ := mem_biUnion.mp hp
    obtain ⟨a, haSb, rfl⟩ := mem_image.mp (lowest_subset t _ hpb)
    exact mem_image.mpr ⟨a, mem_biUnion.mpr ⟨b, hbI, haSb⟩, rfl⟩
  · intro p hp
    have hpU : p ∈ U := lowest_subset t U hp
    obtain ⟨a, haU, rfl⟩ := mem_image.mp hpU
    obtain ⟨b, hbI, haSb⟩ := mem_biUnion.mp haU
    refine mem_biUnion.mpr ⟨b, hbI, mem_lowest.mpr ⟨mem_image_of_mem key haSb, ?_⟩⟩
    have hsub : ((S b).image key).filter (· < key a) ⊆ U.filter (· < key a) := by
      refine filter_subset_filter _ ?_
      intro q hq
      obtain ⟨x, hxSb, rfl⟩ := mem_image.mp hq
      exact mem_image_of_mem key (mem_biUnion.mpr ⟨b, hbI, hxSb⟩)
    exact (card_le_card hsub).trans_lt (mem_lowest.mp hp).2

/-- **Accuracy of merged `F₀` sketches**: for a pairwise independent hash family `h`, `0 < ε ≤ 1`,
`6 ≤ t * ε ^ 2`, and `2 * r` independent copies, the query on the merged sketch of `I.biUnion S`
approximates `#(I.biUnion S)` within `ε * #(I.biUnion S)` except for at most an `(8 / 9) ^ r`
fraction of seeds. -/
theorem f0Sketch_approx_error_le [Fintype ι] [Nonempty ι] {h : ι → α → Fin M}
    (hh : IsPairwiseIndependentHash h) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℕ} (ht : 6 ≤ t * ε ^ 2) (r : ℕ) (S : β → Finset α) (I : Finset β)
    (hcard : (I.biUnion S).card ≤ M) :
    (dens {ω : Fin (2 * r) → ι |
      ε * (I.biUnion S).card <
        |f0Query M t (f0MergeFinset t (fun b => f0SketchOfSet h t (2 * r) ω (S b)) I) -
          (I.biUnion S).card|} : ℝ) ≤ (8 / 9) ^ r := by
  classical
  have htpos : 0 < t := Nat.pos_of_ne_zero fun h0 => by norm_num [h0] at ht
  have h3 : 2 / ((t : ℝ) * ε ^ 2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hrew : ∀ ω : Fin (2 * r) → ι,
      f0Query M t (f0MergeFinset t (fun b => f0SketchOfSet h t (2 * r) ω (S b)) I) =
        Cslib.median fun i =>
          kmvEstimate M t (lowest t ((I.biUnion S).image (kmvKey h (ω i)))) :=
    fun ω => by rw [f0MergeFinset_eq_f0SketchOfSet_biUnion]; rfl
  simp_rw [hrew]
  exact dens_abs_median_sub_gt_le
    (fun θ => kmvEstimate M t (lowest t ((I.biUnion S).image (kmvKey h θ))))
    ((dens_abs_kmvEstimate_sub_gt_le hh hε hε1 htpos hcard).trans h3) r

/-- For a fixed seed `ω`, every sketch `f0SketchOfSet h t c ω S` belongs to a finite family of at
most `(Fintype.card α + 1) ^ (c * t)` states. -/
theorem f0Sketch_space_card_le [Fintype α] (h : ι → α → Fin M) (t c : ℕ) (ω : Fin c → ι) :
    ∃ T : Finset (F0SketchState α M c),
      (∀ S : Finset α, f0SketchOfSet h t c ω S ∈ T) ∧
        T.card ≤ (Fintype.card α + 1) ^ (c * t) := by
  classical
  let small : Finset (Finset α) := Finset.univ.filter fun E => E.card ≤ t
  let T : Finset (F0SketchState α M c) :=
    (Fintype.piFinset fun _ : Fin c => small).image fun E i => (E i).image (kmvKey h (ω i))
  refine ⟨T, ?_, ?_⟩
  · intro S
    have hex : ∀ i : Fin c, ∃ E : Finset α,
        E.card ≤ t ∧ E.image (kmvKey h (ω i)) = lowest t (S.image (kmvKey h (ω i))) := by
      intro i
      let E := S.filter fun a => kmvKey h (ω i) a ∈ lowest t (S.image (kmvKey h (ω i)))
      have himg : E.image (kmvKey h (ω i)) = lowest t (S.image (kmvKey h (ω i))) := by
        refine Subset.antisymm (image_subset_iff.mpr fun a ha => (mem_filter.mp ha).2) ?_
        intro p hp
        obtain ⟨a, haS, rfl⟩ := mem_image.mp (lowest_subset t _ hp)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨haS, hp⟩)
      refine ⟨E, ?_, himg⟩
      rw [← card_image_of_injective E (kmvKey_injective h (ω i)), himg, card_lowest]
      exact min_le_left _ _
    choose E hEcard hEimg using hex
    refine mem_image.mpr ⟨E, Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _, hEcard i⟩, ?_⟩
    funext i
    exact hEimg i
  · have hsmall : small.card ≤ (Fintype.card α + 1) ^ t := by
      have h1 : small.card = ∑ j ∈ range (t + 1), (Fintype.card α).choose j :=
        card_filter_card_le_eq_sum_choose (α := α) t
      rw [h1]
      exact Cslib.sum_range_choose_le_add_one_pow (Fintype.card α) t
    calc T.card ≤ (Fintype.piFinset fun _ : Fin c => small).card := card_image_le
      _ = small.card ^ c := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ ((Fintype.card α + 1) ^ t) ^ c := Nat.pow_le_pow_left hsmall c
      _ = (Fintype.card α + 1) ^ (c * t) := by rw [← pow_mul, mul_comm t c]

/-- Simultaneous `(1 ± ε)`-accuracy of merged `F₀` sketches over all subsets of size at most `k`
from an indexed family `S : β → Finset α` on domain `Ω` (`main.tex:231`). -/
theorem f0Sketch_all_k_subsets_error_le [Fintype ι] [Nonempty ι]
    {h : ι → α → Fin M} (hh : IsPairwiseIndependentHash h) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℕ} (ht : 6 ≤ t * ε ^ 2) (r k : ℕ) (S : β → Finset α) (Ω : Finset β)
    (hcard : ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k, (I.biUnion S).card ≤ M) :
    (dens (@Finset.filter _ (fun ω : Fin (2 * r) → ι =>
      ∃ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
        ε * (I.biUnion S).card <
          |f0Query M t (f0MergeFinset t (fun b => f0SketchOfSet h t (2 * r) ω (S b)) I) -
            (I.biUnion S).card|) (Classical.decPred _) Finset.univ) : ℝ) ≤
      (Ω.card + 1) ^ k * (8 / 9 : ℝ) ^ r := by
  classical
  let F : Finset (Finset β) := Ω.powerset.filter fun J => J.card ≤ k
  let bad (I : Finset β) : Finset (Fin (2 * r) → ι) :=
    Finset.univ.filter fun ω =>
      ε * (I.biUnion S).card <
        |f0Query M t (f0MergeFinset t (fun b => f0SketchOfSet h t (2 * r) ω (S b)) I) -
          (I.biUnion S).card|
  have hFcard : F.card ≤ (Ω.card + 1) ^ k := by
    rw [card_filter_powerset_card_le_eq_sum_choose]
    exact Cslib.sum_range_choose_le_add_one_pow Ω.card k
  calc _ ≤ (dens (F.biUnion bad) : ℝ) := by
        refine NNRat.cast_le.mpr (dens_le_dens fun ω hω => ?_)
        simp only [mem_filter, mem_univ, true_and] at hω
        obtain ⟨I, hIF, hbad⟩ := hω
        exact mem_biUnion.mpr ⟨I, mem_filter.mpr hIF, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
    _ ≤ ∑ I ∈ F, (dens (bad I) : ℝ) := dens_biUnion_le_sum F bad
    _ ≤ ∑ _I ∈ F, (8 / 9 : ℝ) ^ r := by
        refine sum_le_sum fun I hI => ?_
        simpa only [bad] using f0Sketch_approx_error_le hh hε hε1 ht r S I (hcard I hI)
    _ = (F.card : ℝ) * (8 / 9 : ℝ) ^ r := by simp
    _ ≤ ((Ω.card + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r := by
        gcongr
        exact_mod_cast hFcard
    _ = (Ω.card + 1) ^ k * (8 / 9 : ℝ) ^ r := by push_cast; rfl

/-- If an estimator `est` approximates `#(indexedCovered S I)` within multiplicative error `1 ± ε`
for every `I ⊆ Ω` with `#I ≤ k`, then any maximizer `Istar` of `est` satisfies
`(1 - ε) * indexedMaxCoverage k S Ω ≤ (1 + ε) * #(indexedCovered S Istar)`. -/
theorem argmax_of_mul_approx_covered (S : β → Finset α) (Ω : Finset β) (k : ℕ)
    (est : Finset β → ℝ) {ε : ℝ}
    (happ : ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
      |est I - (indexedCovered S I).card| ≤ ε * (indexedCovered S I).card)
    {Istar : Finset β} (hIstar : Istar ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k)
    (hmax : ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k, est I ≤ est Istar) :
    (1 - ε) * (indexedMaxCoverage k S Ω : ℝ) ≤ (1 + ε) * (indexedCovered S Istar).card := by
  classical
  have h1 : ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
      (1 - ε) * ((indexedCovered S I).card : ℝ) ≤ (1 + ε) * (indexedCovered S Istar).card := by
    intro I hI
    have hlo : (1 - ε) * (indexedCovered S I).card ≤ est I := by
      linarith [(abs_le.mp (happ I hI)).1]
    have hhi : est Istar ≤ (1 + ε) * (indexedCovered S Istar).card := by
      linarith [(abs_le.mp (happ Istar hIstar)).2]
    linarith [hmax I hI]
  have hne : (Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Ω, by simp⟩⟩
  obtain ⟨Iopt, hIopt, hoptEq⟩ := exists_mem_eq_sup _ hne (fun I => (indexedCovered S I).card)
  rw [indexedMaxCoverage_eq_sup, hoptEq]
  exact h1 Iopt hIopt

/-- **Theorem (`thm:F0-approximation`, `main.tex:226-228`)**: Given a universe `Fin n`, accuracy
`0 < ε ≤ 1`, and failure probability `0 < δ`, there exists a mergeable `F₀` sketch using at most
`b` bits per set whenever `(n + 1) ^ (2 * r * t) ≤ 2 ^ b` (with `t = ⌈6 / ε²⌉₊` and
`(8 / 9) ^ r ≤ δ`, i.e., `O(ε⁻² log(δ⁻¹) log n)` bits) such that merging the sketches of any
finite family of sets approximates the cardinality of their union within `1 ± ε` with probability
at least `1 - δ`. -/
theorem theorem_F0_approximation (n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t r b : ℕ} (ht : 6 ≤ t * ε ^ 2) (hδ : (8 / 9 : ℝ) ^ r ≤ δ)
    (hb : (n + 1) ^ (2 * r * t) ≤ 2 ^ b) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (Q : Type)
      (sketch : Ω → Finset (Fin n) → Q)
      (merge : List Q → Q) (query : Q → ℝ),
      (∀ ω : Ω, ∃ enc : Q → Cslib.BitString b,
        Set.InjOn enc {q | ∃ S : Finset (Fin n), sketch ω S = q}) ∧
      (∀ (ω : Ω) (L : List (Finset (Fin n))),
        merge (L.map (sketch ω)) = sketch ω (L.toFinset.biUnion id)) ∧
      (∀ L : List (Finset (Fin n)),
        (dens {ω : Ω | ε * (L.toFinset.biUnion id).card <
          |query (merge (L.map (sketch ω))) - (L.toFinset.biUnion id).card|} : ℝ) ≤ δ) := by
  classical
  obtain ⟨M, ι, _, _, h, hnM, hh⟩ := exists_pairwiseIndependentHash_fin n
  let c := 2 * r
  let Ω := Fin c → ι
  let Q := F0SketchState (Fin n) M c
  let sketch (ω : Ω) (S : Finset (Fin n)) : Q := f0SketchOfSet h t c ω S
  let merge (qs : List Q) : Q := fun i => lowest t (qs.toFinset.biUnion fun q => q i)
  let query (q : Q) : ℝ := f0Query M t q
  refine ⟨Ω, inferInstance, inferInstance, Q, sketch, merge, query, ?_, ?_, ?_⟩
  · intro ω
    obtain ⟨T, hTmem, hTcard⟩ := f0Sketch_space_card_le h t c ω
    rw [Fintype.card_fin] at hTcard
    refine Algorithm.exists_injOn_of_subset_finset (T := T) ?_ (hTcard.trans hb)
    rintro _ ⟨S, rfl⟩
    exact hTmem S
  · intro ω L
    have hmerge : merge (L.map (sketch ω)) =
        f0MergeFinset t (fun S : Finset (Fin n) => f0SketchOfSet h t c ω S) L.toFinset := by
      funext i
      simp only [merge, f0MergeFinset, sketch]
      congr 1
      ext p
      simp only [mem_biUnion, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨q, ⟨S, hSL, hq⟩, hp⟩ => ⟨S, hSL, hq ▸ hp⟩,
        fun ⟨S, hSL, hp⟩ => ⟨f0SketchOfSet h t c ω S, ⟨S, hSL, rfl⟩, hp⟩⟩
    rw [hmerge]
    exact f0MergeFinset_eq_f0SketchOfSet_biUnion h t c ω id L.toFinset
  · intro L
    have hmerge : ∀ ω : Ω, merge (L.map (sketch ω)) =
        f0MergeFinset t (fun S : Finset (Fin n) => f0SketchOfSet h t c ω S) L.toFinset := by
      intro ω
      funext i
      simp only [merge, f0MergeFinset, sketch]
      congr 1
      ext p
      simp only [mem_biUnion, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨q, ⟨S, hSL, hq⟩, hp⟩ => ⟨S, hSL, hq ▸ hp⟩,
        fun ⟨S, hSL, hp⟩ => ⟨f0SketchOfSet h t c ω S, ⟨S, hSL, rfl⟩, hp⟩⟩
    simp_rw [hmerge]
    have hcard : (L.toFinset.biUnion id).card ≤ M :=
      (card_le_univ _).trans (by simpa using hnM)
    exact (f0Sketch_approx_error_le hh hε hε1 ht r id L.toFinset hcard).trans hδ

end F0Sketch

/-! ### Subsampling Framework (`lem:sampling`, `main.tex:701-710`) -/

section Subsampling

variable {ι α Y : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The subsampled universe `{u : α | h θ u ∈ A}` induced by hash family `h`, accepting target
set `A : Finset Y`, and seed `θ`. -/
def subsampledUniverse (h : ι → α → Y) (A : Finset Y) (θ : ι) : Finset α :=
  Finset.univ.filter fun u => h θ u ∈ A

/-- **Single-set concentration under `2ℓ`-wise independent subsampling** (Schmidt–Siegel–Srinivasan
1995, Theorem 5): for any subset `E` of size at most `opt`, sampling rate `p = #A / |Y|`,
`0 < ε ≤ 1`, `1 ≤ ℓ`, and `6 * ℓ ≤ ε ^ 2 * p * opt`, the subsampled size `#(E ∩ U'(θ))` deviates
from `p * #E` by at least `ε * p * opt` for at most a `2 * (1 / 2) ^ ℓ` fraction of seeds. -/
theorem subsample_card_concentration {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {h : ι → α → Y}
    (hh : IsKWiseIndependentHash (2 * ℓ) h) (A : Finset Y) (E : Finset α)
    {opt : ℕ} (hEopt : E.card ≤ opt) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : 6 * (ℓ : ℝ) ≤ ε ^ 2 * ((A.card : ℝ) / Fintype.card Y) * opt) :
    (dens {θ : ι | ε * ((A.card : ℝ) / Fintype.card Y) * opt ≤
      |((E ∩ subsampledUniverse h A θ).card : ℝ) -
        ((A.card : ℝ) / Fintype.card Y) * E.card|} : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ ℓ := by
  classical
  set p : ℝ := (A.card : ℝ) / Fintype.card Y with hp_def
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hYpos.le
  have hp_pos : 0 < p := by
    by_contra hnp
    have hpz : p = 0 := le_antisymm (not_lt.mp hnp) hp0
    rw [hpz, mul_zero, zero_mul] at hcond
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hopt_pos : (0 : ℝ) < opt := by
    by_contra hno
    have hoz : (opt : ℝ) = 0 := le_antisymm (not_lt.mp hno) (Nat.cast_nonneg _)
    rw [hoz, mul_zero] at hcond
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  let g : α → Y → ℝ := fun _ y => if y ∈ A then 1 else 0
  have hg : ∀ z ∈ E, ∀ y, g z y ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ _ y
    by_cases hy : y ∈ A <;> simp [g, hy]
  have hexp (z : α) : (𝔼 y : Y, g z y) = p := by
    rw [Fintype.expect_boole]
    simp only [hp_def, filter_mem_eq_inter, univ_inter, Finset.nnratCast_dens]
  set μ : ℝ := p * opt with hμ_def
  set a : ℝ := ε * p * opt with ha_def
  have hmean : ∑ z ∈ E, (𝔼 y : Y, g z y) ≤ μ := by
    simp_rw [hexp]
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hEopt) hp0
  have ha_pos : 0 < a := by positivity
  have haμ : a ≤ μ := by
    rw [ha_def, hμ_def]
    nlinarith [mul_pos hp_pos hopt_pos]
  have h6 : 6 * (ℓ : ℝ) * μ ≤ a ^ 2 := by
    rw [hμ_def, ha_def]
    have hmul := mul_le_mul_of_nonneg_right hcond (mul_pos hp_pos hopt_pos).le
    nlinarith
  have hsum_eq (θ : ι) :
      ∑ z ∈ E, (g z (h θ z) - 𝔼 y : Y, g z y) =
        ((E ∩ subsampledUniverse h A θ).card : ℝ) - p * E.card := by
    simp_rw [hexp, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (E.card : ℝ) p]
    congr 1
    simp only [g, sum_boole, subsampledUniverse]
    congr 2
    ext z
    simp [mem_inter, mem_filter]
  have hconc := dens_abs_sum_sub_expect_le_two_pow hℓ hh E g hg hmean ha_pos haμ h6
  simpa only [hsum_eq, a] using hconc

/-- Generic uniform concentration under `2ℓ`-wise independent subsampling for any set-valued
objective `score` that commutes with intersecting every input set with a subsampled universe. -/
theorem subsampling_uniform_score {β : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ι → α → Y} (hh : IsKWiseIndependentHash (2 * ℓ) h) (A : Finset Y)
    (score : (β → Finset α) → Finset β → Finset α)
    (hcomm : ∀ (S : β → Finset α) (I : Finset β) (U' : Finset α),
      score (fun i => S i ∩ U') I = score S I ∩ U')
    (S : β → Finset α) (Ω : Finset β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : 6 * (ℓ : ℝ) ≤
      ε ^ 2 * ((A.card : ℝ) / Fintype.card Y) *
        ((Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).sup fun I => (score S I).card)) :
    let opt := (Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).sup fun I => (score S I).card
    (dens (@Finset.filter _ (fun θ : ι =>
      ∃ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
        ε * ((A.card : ℝ) / Fintype.card Y) * opt ≤
          |((score (fun i => S i ∩ subsampledUniverse h A θ) I).card : ℝ) -
            ((A.card : ℝ) / Fintype.card Y) * (score S I).card|) (Classical.decPred _)
        Finset.univ) : ℝ) ≤
      (Ω.card + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ) := by
  classical
  set p : ℝ := (A.card : ℝ) / Fintype.card Y
  let F : Finset (Finset β) := Ω.powerset.filter fun J => J.card ≤ k
  set opt : ℕ := F.sup fun I => (score S I).card
  let bad (I : Finset β) : Finset ι :=
    Finset.univ.filter fun θ =>
      ε * p * opt ≤ |((score S I ∩ subsampledUniverse h A θ).card : ℝ) - p * (score S I).card|
  have hFcard : F.card ≤ (Ω.card + 1) ^ k := by
    rw [card_filter_powerset_card_le_eq_sum_choose]
    exact Cslib.sum_range_choose_le_add_one_pow Ω.card k
  calc _ ≤ (dens (F.biUnion bad) : ℝ) := by
        refine NNRat.cast_le.mpr (dens_le_dens fun θ hθ => ?_)
        simp only [mem_filter, mem_univ, true_and] at hθ
        obtain ⟨I, hIF, hbad⟩ := hθ
        rw [hcomm] at hbad
        exact mem_biUnion.mpr ⟨I, mem_filter.mpr hIF, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
    _ ≤ ∑ I ∈ F, (dens (bad I) : ℝ) := dens_biUnion_le_sum F bad
    _ ≤ ∑ _I ∈ F, (2 * ((1 : ℝ) / 2) ^ ℓ) := by
        refine sum_le_sum fun I hI => ?_
        have hle : (score S I).card ≤ opt := le_sup (f := fun J => (score S J).card) hI
        simpa only [bad] using subsample_card_concentration hℓ hh A (score S I) hle hε hε1 hcond
    _ = (F.card : ℝ) * (2 * ((1 : ℝ) / 2) ^ ℓ) := by simp
    _ ≤ ((Ω.card + 1 : ℕ) : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ) := by
        gcongr
        exact_mod_cast hFcard
    _ = (Ω.card + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ) := by push_cast; rfl

/-- Deterministic consequence of uniform additive subsampling concentration: optimal value
preservation (`p * opt * (1 - ε) ≤ opt' ≤ p * opt * (1 + ε)`) and approximation transfer
(`g(S') ≥ p * opt * (1 - ε) / t → g(S) ≥ opt * (1 / t - 2 * ε)` for `t ≥ 1`). -/
theorem subsampling_consequences_of_uniform {β : Type*}
    (val val' : Finset β → ℕ) (Ω : Finset β) (k : ℕ) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (hunif : ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
      |(val' I : ℝ) - p * (val I : ℝ)| ≤
        ε * p * (((Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).sup val : ℕ) : ℝ)) :
    let opt := (Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).sup val
    let opt' := (Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).sup val'
    p * opt * (1 - ε) ≤ opt' ∧ (opt' : ℝ) ≤ p * opt * (1 + ε) ∧
      ∀ {t : ℝ}, 1 ≤ t → ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
        p * opt * (1 - ε) / t ≤ val' I → (opt : ℝ) * (1 / t - 2 * ε) ≤ val I := by
  classical
  set F : Finset (Finset β) := Ω.powerset.filter fun J => J.card ≤ k
  set opt := F.sup val
  set opt' := F.sup val'
  have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Ω, by simp⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Iopt, hIopt, hoptEq⟩ := exists_mem_eq_sup F hFne val
    have h1 := (abs_le.mp (hunif Iopt hIopt)).1
    have h2 : (val' Iopt : ℝ) ≤ opt' := by exact_mod_cast le_sup (f := val') hIopt
    rw [← hoptEq] at h1
    linarith
  · obtain ⟨Iopt', hIopt', hopt'Eq⟩ := exists_mem_eq_sup F hFne val'
    have h1 := (abs_le.mp (hunif Iopt' hIopt')).2
    have h2 : (val Iopt' : ℝ) ≤ opt := by exact_mod_cast le_sup (f := val) hIopt'
    rw [← hopt'Eq] at h1
    nlinarith
  · intro t ht I hI hval'
    have h1 := (abs_le.mp (hunif I hI)).2
    have hdiv : ε / t ≤ ε := div_le_self hε ht
    have hmul : p * ((opt : ℝ) * (1 / t - 2 * ε)) ≤ p * (val I : ℝ) := by
      have h3 : p * (opt : ℝ) * (1 - ε) / t - ε * p * opt ≤ p * (val I : ℝ) := by linarith
      have h4 : p * ((opt : ℝ) * (1 / t - 2 * ε)) ≤ p * opt * (1 - ε) / t - ε * p * opt := by
        have hdiff : p * opt * (1 - ε) / t - ε * p * opt - p * ((opt : ℝ) * (1 / t - 2 * ε)) =
            p * opt * (ε - ε / t) := by ring
        have hnn : 0 ≤ p * opt * (ε - ε / t) := by
          have : 0 ≤ ε - ε / t := by linarith
          positivity
        linarith
      linarith
    exact le_of_mul_le_mul_left hmul hp

/-- Generic **Lemma `lem:sampling` (`main.tex:701-710`)** for any subsampling-commuting score. -/
theorem lemma_sampling_score {β : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ι → α → Y} (hh : IsKWiseIndependentHash (2 * ℓ) h) (A : Finset Y)
    (score : (β → Finset α) → Finset β → Finset α)
    (hcomm : ∀ (S : β → Finset α) (I : Finset β) (U' : Finset α),
      score (fun i => S i ∩ U') I = score S I ∩ U')
    (S : β → Finset α) (Ω : Finset β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : 6 * (ℓ : ℝ) ≤
      ε ^ 2 * ((A.card : ℝ) / Fintype.card Y) *
        ((Ω.powerset.filter fun (J : Finset β) => J.card ≤ k).sup fun I => (score S I).card)) :
    let p : ℝ := (A.card : ℝ) / Fintype.card Y
    let F := Ω.powerset.filter fun (J : Finset β) => J.card ≤ k
    let opt := F.sup fun I => (score S I).card
    (dens (@Finset.filter _ (fun θ : ι => ¬(
      p * opt * (1 - ε) ≤
        (F.sup fun I => (score (fun i => S i ∩ subsampledUniverse h A θ) I).card) ∧
      ((F.sup fun I => (score (fun i => S i ∩ subsampledUniverse h A θ) I).card : ℕ) : ℝ) ≤
        p * opt * (1 + ε) ∧
      ∀ {t : ℝ}, 1 ≤ t → ∀ I ∈ F,
        p * opt * (1 - ε) / t ≤ (score (fun i => S i ∩ subsampledUniverse h A θ) I).card →
        (opt : ℝ) * (1 / t - 2 * ε) ≤ (score S I).card)) (Classical.decPred _)
        Finset.univ) : ℝ) ≤
      (Ω.card + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ) := by
  classical
  set p : ℝ := (A.card : ℝ) / Fintype.card Y
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hYpos.le
  have hp_pos : 0 < p := by
    by_contra hnp
    have hpz : p = 0 := le_antisymm (not_lt.mp hnp) hp0
    rw [hpz, mul_zero, zero_mul] at hcond
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  refine (NNRat.cast_le.mpr (dens_le_dens ?_)).trans
    (subsampling_uniform_score hℓ hh A score hcomm S Ω k hε hε1 hcond)
  intro θ hθ
  simp only [mem_filter, mem_univ, true_and] at hθ ⊢
  by_contra hnot
  push Not at hnot
  apply hθ
  have hcons := subsampling_consequences_of_uniform
    (fun I => (score S I).card)
    (fun I => (score (fun i => S i ∩ subsampledUniverse h A θ) I).card)
    Ω k hp_pos hε.le fun I hI => (hnot I (mem_filter.mp hI)).le
  exact ⟨hcons.1, hcons.2.1, fun ht I hI => hcons.2.2 ht I (mem_filter.mpr hI)⟩

/-- **Lemma `lem:sampling` (`main.tex:701-710`) for `Max Unique Coverage`**: with failure density
at most `(#Ω + 1) ^ k * 2 * (1 / 2) ^ ℓ`, the subsampled optimum satisfies
`p * opt * (1 - ε) ≤ opt' ≤ p * opt * (1 + ε)` and approximation transfer holds for all `t ≥ 1`.
-/
theorem lemma_sampling_uc {β : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ι → α → Y} (hh : IsKWiseIndependentHash (2 * ℓ) h) (A : Finset Y)
    (S : β → Finset α) (Ω : Finset β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : 6 * (ℓ : ℝ) ≤
      ε ^ 2 * ((A.card : ℝ) / Fintype.card Y) * indexedMaxUniqueCoverage k S Ω) :
    let p : ℝ := (A.card : ℝ) / Fintype.card Y
    let opt := indexedMaxUniqueCoverage k S Ω
    (dens (@Finset.filter _ (fun θ : ι => ¬(
      p * opt * (1 - ε) ≤
        indexedMaxUniqueCoverage k (fun i => S i ∩ subsampledUniverse h A θ) Ω ∧
      (indexedMaxUniqueCoverage k (fun i => S i ∩ subsampledUniverse h A θ) Ω : ℝ) ≤
        p * opt * (1 + ε) ∧
      ∀ {t : ℝ}, 1 ≤ t → ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
        p * opt * (1 - ε) / t ≤
          (indexedUniquelyCovered (fun i => S i ∩ subsampledUniverse h A θ) I).card →
        (opt : ℝ) * (1 / t - 2 * ε) ≤ (indexedUniquelyCovered S I).card)) (Classical.decPred _)
        Finset.univ) : ℝ) ≤
      (Ω.card + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ) := by
  classical
  refine (NNRat.cast_le.mpr (dens_le_dens fun θ hθ => ?_)).trans
    (lemma_sampling_score hℓ hh A indexedUniquelyCovered indexedUniquelyCovered_inter S Ω k hε hε1
      (by simpa only [← indexedMaxUniqueCoverage_eq_sup] using hcond))
  simpa only [mem_filter, mem_univ, true_and, indexedMaxUniqueCoverage_eq_sup] using hθ

/-- **Lemma `lem:sampling` (`main.tex:701-710`) for `Max Coverage`**: exact analog for
`indexedMaxCoverage`. -/
theorem lemma_sampling_mc {β : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {h : ι → α → Y} (hh : IsKWiseIndependentHash (2 * ℓ) h) (A : Finset Y)
    (S : β → Finset α) (Ω : Finset β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : 6 * (ℓ : ℝ) ≤
      ε ^ 2 * ((A.card : ℝ) / Fintype.card Y) * indexedMaxCoverage k S Ω) :
    let p : ℝ := (A.card : ℝ) / Fintype.card Y
    let opt := indexedMaxCoverage k S Ω
    (dens (@Finset.filter _ (fun θ : ι => ¬(
      p * opt * (1 - ε) ≤
        indexedMaxCoverage k (fun i => S i ∩ subsampledUniverse h A θ) Ω ∧
      (indexedMaxCoverage k (fun i => S i ∩ subsampledUniverse h A θ) Ω : ℝ) ≤
        p * opt * (1 + ε) ∧
      ∀ {t : ℝ}, 1 ≤ t → ∀ I ∈ Ω.powerset.filter fun (J : Finset β) => J.card ≤ k,
        p * opt * (1 - ε) / t ≤
          (indexedCovered (fun i => S i ∩ subsampledUniverse h A θ) I).card →
        (opt : ℝ) * (1 / t - 2 * ε) ≤ (indexedCovered S I).card)) (Classical.decPred _)
        Finset.univ) : ℝ) ≤
      (Ω.card + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ) := by
  classical
  refine (NNRat.cast_le.mpr (dens_le_dens fun θ hθ => ?_)).trans
    (lemma_sampling_score hℓ hh A indexedCovered indexedCovered_inter S Ω k hε hε1
      (by simpa only [← indexedMaxCoverage_eq_sup] using hcond))
  simpa only [mem_filter, mem_univ, true_and, indexedMaxCoverage_eq_sup] using hθ

end Subsampling

/-! ### Multi-Guess Subsampling & Trivial `Õ(ε⁻² m k)` Algorithms (`main.tex:239-241, 712-717`) -/

section MultiGuessAndTrivial

/-- Parameters for the shared-prime multi-guess universe subsampling family over `Fin n`:
guesses `v_j = 2 ^ j` for `j : Fin (Nat.clog 2 n + 1)`, prime field `ZMod q` with
`2 ^ Nat.clog 2 n < q`, `2 * ℓ`-wise independent polynomial hash, and per-guess acceptance
thresholds `thresh j` realizing sampling rate `p_j ∈ [min 1 (C₀ / 2^j), min 1 (2 C₀ / 2^j)]`. -/
structure MultiGuessParams (n : ℕ) where
  /-- Half the independence parameter (`2 * ℓ`-wise independent hash). -/
  ell : ℕ
  /-- `1 ≤ ell`. -/
  hell : 1 ≤ ell
  /-- Accuracy parameter `ε' ∈ (0, 1]`. -/
  eps : ℝ
  /-- `0 < eps`. -/
  heps : 0 < eps
  /-- `eps ≤ 1`. -/
  heps1 : eps ≤ 1
  /-- Prime modulus `q` with `max (max n 2) (2 ^ Nat.clog 2 n) < q`. -/
  q : ℕ
  /-- Primality of `q`. -/
  hq_prime : Nat.Prime q
  /-- Lower bound on `q`. -/
  hq_gt : max (max n 2) (2 ^ Nat.clog 2 n) < q

namespace MultiGuessParams

variable {n : ℕ}

/-- Number of doubling levels `L = Nat.clog 2 n` (`2 ^ L ≥ n`). -/
@[expose] def levels (_P : MultiGuessParams n) : ℕ := Nat.clog 2 n

/-- Constant `C₀ = 6 * ell / eps ^ 2` governing the expected subsampled optimum. -/
noncomputable def c0 (P : MultiGuessParams n) : ℝ := 6 * (P.ell : ℝ) / P.eps ^ 2

/-- Upper bound `cap = ⌈8 * C₀⌉₊` on every subsampled set size at the correct guess `j*`. -/
noncomputable def cap (P : MultiGuessParams n) : ℕ := ⌈8 * P.c0⌉₊

theorem cap_eq (P : MultiGuessParams n) :
    P.cap = ⌈8 * (6 * (P.ell : ℝ) / P.eps ^ 2)⌉₊ := by
  rw [cap, c0]

/-- Target sampling rate `min 1 (C₀ / 2 ^ j)` at guess `j`. -/
noncomputable def targetRate (P : MultiGuessParams n) (j : Fin (P.levels + 1)) : ℝ :=
  min 1 (P.c0 / (2 ^ j.val : ℝ))

/-- Acceptance threshold `a_j = min q ⌈targetRate j * q⌉₊` in `ZMod q`. -/
noncomputable def thresh (P : MultiGuessParams n) (j : Fin (P.levels + 1)) : ℕ :=
  min P.q ⌈P.targetRate j * P.q⌉₊

/-- Accepting subset of `ZMod q` at guess `j`. -/
noncomputable def acceptSet (P : MultiGuessParams n) (j : Fin (P.levels + 1)) : Finset (ZMod P.q) :=
  have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
  Finset.univ.filter fun y : ZMod P.q => y.val < P.thresh j

/-- Realized sampling probability `p_j = thresh j / q`. -/
noncomputable def rate (P : MultiGuessParams n) (j : Fin (P.levels + 1)) : ℝ :=
  (P.thresh j : ℝ) / P.q

/-- Embedding `Fin n → ZMod q` (injective since `n < q`). -/
def embed (P : MultiGuessParams n) (x : Fin n) : ZMod P.q :=
  (x.val : ZMod P.q)

theorem n_lt_q (P : MultiGuessParams n) : n < P.q := by
  have h1 : n ≤ max (max n 2) (2 ^ Nat.clog 2 n) := le_trans (le_max_left n 2) (le_max_left _ _)
  exact lt_of_le_of_lt h1 P.hq_gt

theorem embed_injective (P : MultiGuessParams n) : Function.Injective P.embed := by
  have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
  intro x y hxy
  apply Fin.ext
  have hx : x.val < P.q := lt_trans x.isLt P.n_lt_q
  have hy : y.val < P.q := lt_trans y.isLt P.n_lt_q
  have hval := congrArg ZMod.val hxy
  simpa only [embed, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using hval

/-- The `2 * ell`-wise independent hash family `(Fin (2 * ell) → ZMod q) → Fin n → ZMod q`. -/
def hash (P : MultiGuessParams n) (θ : Fin (2 * P.ell) → ZMod P.q) (x : Fin n) : ZMod P.q :=
  polynomialHash θ (P.embed x)

theorem isKWiseIndependentHash_hash (P : MultiGuessParams n) [NeZero P.q] :
    IsKWiseIndependentHash (2 * P.ell) P.hash := by
  have : Fact (Nat.Prime P.q) := ⟨P.hq_prime⟩
  exact isKWiseIndependentHash_comp_inj
    (isKWiseIndependentHash_polynomialHash (F := ZMod P.q) (2 * P.ell)) P.embed_injective

theorem card_acceptSet (P : MultiGuessParams n) (j : Fin (P.levels + 1)) :
    (P.acceptSet j).card = P.thresh j := by
  have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
  have hle : P.thresh j ≤ P.q := min_le_left _ _
  have hbij : (P.acceptSet j).card = (Finset.range (P.thresh j)).card := by
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h
      exact ZMod.val_injective P.q h
    · intro k hk
      have hklt : k < P.thresh j := Finset.mem_range.mp hk
      have hkq : k < P.q := lt_of_lt_of_le hklt hle
      refine ⟨(k : ZMod P.q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [ZMod.val_natCast_of_lt hkq] using hklt
      · exact ZMod.val_natCast_of_lt hkq
  simpa using hbij

theorem one_le_c0 (P : MultiGuessParams n) : (1 : ℝ) ≤ P.c0 := by
  rw [c0]
  have h1 : (1 : ℝ) ≤ P.ell := by exact_mod_cast P.hell
  have h2 : P.eps ^ 2 ≤ 1 := by nlinarith [P.heps, P.heps1]
  have h3 : (0 : ℝ) < P.eps ^ 2 := pow_pos P.heps 2
  rw [le_div_iff₀ h3]
  linarith

theorem targetRate_mul_q_ge_one (P : MultiGuessParams n) (j : Fin (P.levels + 1)) :
    (1 : ℝ) ≤ P.targetRate j * P.q := by
  have hpow : 2 ^ j.val ≤ 2 ^ P.levels := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hlt : 2 ^ P.levels < P.q := lt_of_le_of_lt (le_max_right _ _) P.hq_gt
  have hq2 : (2 : ℝ) ^ j.val < P.q := by exact_mod_cast lt_of_le_of_lt hpow hlt
  have hq1 : (1 : ℝ) ≤ P.q := by
    have : 2 < P.q := lt_of_le_of_lt (le_trans (le_max_right n 2) (le_max_left _ _)) P.hq_gt
    exact_mod_cast (by omega : 1 ≤ P.q)
  rw [targetRate]
  rcases min_cases (1 : ℝ) (P.c0 / (2 ^ j.val : ℝ)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, one_mul]; exact hq1
  · rw [hmin]
    have hpow_pos : (0 : ℝ) < (2 ^ j.val : ℝ) := by positivity
    rw [div_mul_eq_mul_div, one_le_div hpow_pos]
    nlinarith [P.one_le_c0]

theorem targetRate_le_rate (P : MultiGuessParams n) (j : Fin (P.levels + 1)) :
    P.targetRate j ≤ P.rate j := by
  have hqpos : (0 : ℝ) < P.q := Nat.cast_pos.mpr P.hq_prime.pos
  rw [rate, le_div_iff₀ hqpos, thresh]
  rcases le_total P.q ⌈P.targetRate j * P.q⌉₊ with hle | hle
  · rw [min_eq_left hle]
    have h1 : P.targetRate j ≤ 1 := min_le_left _ _
    nlinarith
  · rw [min_eq_right hle]
    exact Nat.le_ceil _

theorem rate_pos (P : MultiGuessParams n) (j : Fin (P.levels + 1)) : 0 < P.rate j :=
  lt_of_lt_of_le (lt_min (by norm_num) (by have := P.one_le_c0; positivity))
    (P.targetRate_le_rate j)

theorem rate_le_one (P : MultiGuessParams n) (j : Fin (P.levels + 1)) : P.rate j ≤ 1 := by
  have hqpos : (0 : ℝ) < P.q := Nat.cast_pos.mpr P.hq_prime.pos
  rw [rate, div_le_one hqpos]
  exact_mod_cast min_le_left P.q ⌈P.targetRate j * P.q⌉₊

theorem rate_le_two_mul_targetRate (P : MultiGuessParams n) (j : Fin (P.levels + 1)) :
    P.rate j ≤ 2 * P.targetRate j := by
  have hqpos : (0 : ℝ) < P.q := Nat.cast_pos.mpr P.hq_prime.pos
  have hge1 := P.targetRate_mul_q_ge_one j
  rw [rate, div_le_iff₀ hqpos]
  have hle : (P.thresh j : ℝ) ≤ ⌈P.targetRate j * P.q⌉₊ := by
    exact_mod_cast min_le_right P.q ⌈P.targetRate j * P.q⌉₊
  have hceil : (⌈P.targetRate j * P.q⌉₊ : ℝ) < P.targetRate j * P.q + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

theorem subsampledUniverse_eq_univ_of_thresh_eq_q (P : MultiGuessParams n) [NeZero P.q]
    (j : Fin (P.levels + 1)) (hfull : P.thresh j = P.q) (θ : Fin (2 * P.ell) → ZMod P.q) :
    subsampledUniverse P.hash (P.acceptSet j) θ = Finset.univ := by
  ext x
  simp only [subsampledUniverse, acceptSet, mem_filter, mem_univ, true_and, hfull, ZMod.val_lt]

private theorem cond_of_thresh_lt_q (P : MultiGuessParams n) [NeZero P.q]
    (j : Fin (P.levels + 1)) {opt : ℕ} (hjle : 2 ^ j.val ≤ opt) (hfull : P.thresh j ≠ P.q) :
    6 * (P.ell : ℝ) ≤
      P.eps ^ 2 * (((P.acceptSet j).card : ℝ) / Fintype.card (ZMod P.q)) * opt := by
  have htarget_lt1 : P.targetRate j < 1 := by
    by_contra hge1
    push Not at hge1
    have ht1 : P.targetRate j = 1 := le_antisymm (min_le_left _ _) hge1
    have hth : P.thresh j = P.q := by
      simp only [thresh, ht1, one_mul, Nat.ceil_natCast, min_self]
    exact hfull hth
  have htarget_eq : P.targetRate j = P.c0 / (2 ^ j.val : ℝ) := by
    rw [targetRate, min_eq_right]
    by_contra hgt
    push Not at hgt
    rw [targetRate, min_eq_left hgt.le] at htarget_lt1
    exact lt_irrefl _ htarget_lt1
  have hcardA : (((P.acceptSet j).card : ℝ) / Fintype.card (ZMod P.q)) = P.rate j := by
    rw [P.card_acceptSet, ZMod.card, rate]
  rw [hcardA]
  have hge : P.c0 / (2 ^ j.val : ℝ) ≤ P.rate j := htarget_eq ▸ P.targetRate_le_rate j
  have hopt_ge : (2 ^ j.val : ℝ) ≤ opt := by exact_mod_cast hjle
  have hpow_pos : (0 : ℝ) < (2 ^ j.val : ℝ) := by positivity
  have h1 : P.c0 ≤ P.rate j * opt := by
    calc P.c0 = (P.c0 / (2 ^ j.val : ℝ)) * (2 ^ j.val : ℝ) := by field_simp
      _ ≤ P.rate j * opt := by
        have hc0_nn : 0 ≤ P.c0 / (2 ^ j.val : ℝ) := by have := P.one_le_c0; positivity
        exact mul_le_mul hge hopt_ge hpow_pos.le (hc0_nn.trans hge)
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg P.eps)
  rw [c0] at h2
  have hne : P.eps ^ 2 ≠ 0 := pow_ne_zero 2 P.heps.ne'
  calc 6 * (P.ell : ℝ) = P.eps ^ 2 * (6 * (P.ell : ℝ) / P.eps ^ 2) := by
        rw [mul_div_cancel₀ _ hne]
    _ ≤ P.eps ^ 2 * (P.rate j * opt) := h2
    _ = P.eps ^ 2 * P.rate j * opt := by ring

/-- Generic uniform multi-guess concentration for any subsampling-commuting score `score`. -/
theorem multiGuess_uniform_score (P : MultiGuessParams n) [NeZero P.q]
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (hcomm : ∀ (S : ℕ → Finset (Fin n)) (I : Finset ℕ) (U' : Finset (Fin n)),
      score (fun i => S i ∩ U') I = score S I ∩ U')
    (s : List (Finset (Fin n))) (k : ℕ) :
    let S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
    let Ω : Finset ℕ := Finset.range s.length
    let opt := (Ω.powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup fun I => (score S I).card
    (dens (@Finset.filter _ (fun θ : Fin (2 * P.ell) → ZMod P.q =>
      ∃ j : Fin (P.levels + 1), 2 ^ j.val ≤ opt ∧
        ∃ I ∈ Ω.powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
          P.eps * P.rate j * opt ≤
            |((score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet j) θ) I).card : ℝ) -
              P.rate j * (score S I).card|) (Classical.decPred _) Finset.univ) : ℝ) ≤
      (P.levels + 1) * ((s.length + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell)) := by
  classical
  set S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
  set Ω : Finset ℕ := Finset.range s.length
  let F : Finset (Finset ℕ) := Ω.powerset.filter fun J => J.card ≤ k
  set opt := F.sup fun I => (score S I).card
  let badJ (j : Fin (P.levels + 1)) : Finset (Fin (2 * P.ell) → ZMod P.q) :=
    Finset.univ.filter fun θ =>
      2 ^ j.val ≤ opt ∧
        ∃ I ∈ F, P.eps * P.rate j * opt ≤
          |((score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet j) θ) I).card : ℝ) -
            P.rate j * (score S I).card|
  have hper (j : Fin (P.levels + 1)) :
      (dens (badJ j) : ℝ) ≤ (s.length + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell) := by
    by_cases hjle : 2 ^ j.val ≤ opt
    · by_cases hfull : P.thresh j = P.q
      · have hrate1 : P.rate j = 1 := by
          rw [rate, hfull, div_self (Nat.cast_ne_zero.mpr P.hq_prime.ne_zero)]
        have hpos_opt : (0 : ℝ) < opt := by
          have : 0 < 2 ^ j.val := by positivity
          exact_mod_cast lt_of_lt_of_le this hjle
        have hempty : badJ j = ∅ := by
          rw [filter_eq_empty_iff]
          intro θ _ ⟨_, I, _, hbad⟩
          rw [P.subsampledUniverse_eq_univ_of_thresh_eq_q j hfull θ] at hbad
          simp only [inter_univ, hrate1, one_mul, mul_one, sub_self, abs_zero] at hbad
          linarith [mul_pos P.heps hpos_opt]
        rw [hempty, dens_empty, NNRat.cast_zero]
        positivity
      · have hcond := P.cond_of_thresh_lt_q j hjle hfull
        have hcardA : (((P.acceptSet j).card : ℝ) / Fintype.card (ZMod P.q)) = P.rate j := by
          rw [P.card_acceptSet, ZMod.card, rate]
        have hconc := subsampling_uniform_score P.hell P.isKWiseIndependentHash_hash
          (P.acceptSet j) score hcomm S Ω k P.heps P.heps1 hcond
        have hΩcard : Ω.card = s.length := card_range s.length
        rw [hΩcard] at hconc
        refine (NNRat.cast_le.mpr (dens_le_dens fun θ hθ => ?_)).trans hconc
        simp only [badJ, F, mem_filter, mem_univ, true_and] at hθ ⊢
        simpa only [hcardA] using hθ.2
    · have hempty : badJ j = ∅ := by
        rw [filter_eq_empty_iff]
        intro θ _ h
        exact hjle h.1
      rw [hempty, dens_empty, NNRat.cast_zero]
      positivity
  calc _ ≤ (dens ((Finset.univ : Finset (Fin (P.levels + 1))).biUnion badJ) : ℝ) := by
        refine NNRat.cast_le.mpr (dens_le_dens fun θ hθ => ?_)
        simp only [mem_filter, mem_univ, true_and] at hθ
        obtain ⟨j, hjle, I, hIF, hbad⟩ := hθ
        exact mem_biUnion.mpr ⟨j, mem_univ j,
          mem_filter.mpr ⟨mem_univ θ, hjle, I, mem_filter.mpr hIF, hbad⟩⟩
    _ ≤ ∑ j : Fin (P.levels + 1), (dens (badJ j) : ℝ) := dens_biUnion_le_sum Finset.univ badJ
    _ ≤ ∑ _j : Fin (P.levels + 1), ((s.length + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell)) :=
        sum_le_sum fun j _ => hper j
    _ = ((P.levels : ℝ) + 1) * ((s.length + 1) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell)) := by
        simp [Fintype.card_fin]

/-- Whenever `0 < opt ≤ n`, there exists a doubling guess `j* : Fin (P.levels + 1)` with
`2 ^ j* ≤ opt < 2 * 2 ^ j*`, and at this guess `P.rate j* * opt ≤ 4 * P.c0`. -/
theorem exists_good_guess (P : MultiGuessParams n) {opt : ℕ} (hopt0 : 0 < opt) (hoptn : opt ≤ n) :
    ∃ jstar : Fin (P.levels + 1),
      2 ^ jstar.val ≤ opt ∧ opt < 2 * 2 ^ jstar.val ∧ P.rate jstar * opt ≤ 4 * P.c0 := by
  have hlog_le : Nat.log 2 opt ≤ P.levels := by
    have h1 : 2 ^ Nat.log 2 opt ≤ n := (Nat.pow_log_le_self 2 hopt0.ne').trans hoptn
    have h2 : n ≤ 2 ^ P.levels := Nat.le_pow_clog (by decide : 1 < 2) n
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
  let jstar : Fin (P.levels + 1) := ⟨Nat.log 2 opt, Nat.lt_succ_of_le hlog_le⟩
  refine ⟨jstar, Nat.pow_log_le_self 2 hopt0.ne', ?_, ?_⟩
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) opt
    rw [pow_succ'] at hlt
    exact hlt
  · have hlt : (opt : ℝ) < 2 * (2 ^ jstar.val : ℝ) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) opt
      rw [pow_succ'] at h
      exact_mod_cast h
    have hrate_le : P.rate jstar ≤ 2 * (P.c0 / (2 ^ jstar.val : ℝ)) :=
      (P.rate_le_two_mul_targetRate jstar).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have hpow_pos : (0 : ℝ) < (2 ^ jstar.val : ℝ) := by positivity
    have hc0_nn : 0 ≤ P.c0 := by linarith [P.one_le_c0]
    calc P.rate jstar * opt
        ≤ (2 * (P.c0 / (2 ^ jstar.val : ℝ))) * (2 * (2 ^ jstar.val : ℝ)) :=
          mul_le_mul hrate_le hlt.le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * P.c0 := by field_simp; ring

/-- At the good guess `jstar`, if `opt' ≤ (1 + ε) * rate jstar * opt`, then `opt' ≤ P.cap`. -/
theorem opt'_le_cap_of_good_guess (P : MultiGuessParams n) {opt opt' : ℕ}
    {jstar : Fin (P.levels + 1)} (hrate : P.rate jstar * opt ≤ 4 * P.c0)
    (hopt' : (opt' : ℝ) ≤ P.rate jstar * opt * (1 + P.eps)) :
    opt' ≤ P.cap := by
  have h1 : (opt' : ℝ) ≤ 8 * P.c0 := by
    have h2 : P.rate jstar * opt * (1 + P.eps) ≤ (4 * P.c0) * 2 := by
      refine mul_le_mul hrate (by linarith [P.heps1]) (by linarith [P.heps]) ?_
      linarith [P.one_le_c0]
    linarith
  exact_mod_cast h1.trans (Nat.le_ceil _)

end MultiGuessParams

/-- Helper state for a single guess level in the trivial `Õ(ε⁻² m k)` subsampling algorithm:
either `none` (aborted because a subsampled set exceeded `cap`) or `some revList` holding the
subsampled sets seen so far (in reverse order, each of size `≤ cap`). -/
abbrev TrivialGuessState (n : ℕ) : Type :=
  Option (List (Finset (Fin n)))

/-- Update one guess level with a subsampled set `S'`: abort if `#S' > cap`. -/
def trivialGuessUpdate {n : ℕ} (cap : ℕ) (st : TrivialGuessState n) (S' : Finset (Fin n)) :
    TrivialGuessState n :=
  match st with
  | none => none
  | some xs => if S'.card ≤ cap then some (S' :: xs) else none

/-- Given a list of subsampled sets (in original stream order), choose a subset of
`range xs.length` of size `≤ k` maximizing `score`. -/
noncomputable def bestIdxSubset {n : ℕ} (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (xs : List (Finset (Fin n))) : Finset ℕ :=
  let F := (Finset.range xs.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
  let hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  Classical.choose (exists_mem_eq_sup F hne fun I => (score (fun i => xs.getD i ∅) I).card)

theorem bestIdxSubset_mem {n : ℕ} (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (xs : List (Finset (Fin n))) :
    bestIdxSubset k score xs ∈
      (Finset.range xs.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k :=
  (Classical.choose_spec
    (exists_mem_eq_sup ((Finset.range xs.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k)
      ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
      fun I => (score (fun i => xs.getD i ∅) I).card)).1

theorem bestIdxSubset_eq_sup {n : ℕ} (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (xs : List (Finset (Fin n))) :
    (score (fun i => xs.getD i ∅) (bestIdxSubset k score xs)).card =
      ((Finset.range xs.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
        fun I => (score (fun i => xs.getD i ∅) I).card :=
  (Classical.choose_spec
    (exists_mem_eq_sup ((Finset.range xs.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k)
      ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
      fun I => (score (fun i => xs.getD i ∅) I).card)).2.symm

/-- Deterministic one-pass algorithm for a fixed hash seed `θ`, maintaining all `L + 1` doubling
guesses in parallel and returning the best `≤ k`-index subset from the smallest non-aborted guess.
-/
noncomputable def trivialSubsamplingDet {n : ℕ} (P : MultiGuessParams n) (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) :
    Algorithm (Fin (P.levels + 1) → TrivialGuessState n) (Finset (Fin n)) (Finset ℕ) where
  init := fun _ => some []
  update st S := fun j =>
    have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
    trivialGuessUpdate P.cap (st j) (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)
  output st :=
    if h : ∃ j : Fin (P.levels + 1), (st j).isSome then
      let jmin : Fin (P.levels + 1) :=
        Finset.min' (Finset.univ.filter fun j => (st j).isSome)
          (let ⟨j, hj⟩ := h; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
      match st jmin with
      | some rev => bestIdxSubset k score rev.reverse
      | none => ∅
    else ∅

/-- Randomized `Õ(ε⁻² m k)`-space streaming algorithm parameterized by objective `score`
(`main.tex:239-241`). -/
noncomputable def trivialSubsamplingAlg {n : ℕ} (P : MultiGuessParams n) (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n)) :
    Randomized (Fin (P.levels + 1) → TrivialGuessState n) (Finset (Fin n)) (Finset ℕ) :=
  have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
  (PMF.uniformOfFintype (Fin (2 * P.ell) → ZMod P.q)).map (trivialSubsamplingDet P k score)

private theorem state_trivialSubsamplingDet {n : ℕ} (P : MultiGuessParams n) (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) (s : List (Finset (Fin n))) (j : Fin (P.levels + 1)) :
    (trivialSubsamplingDet P k score θ).state s j =
      if ∀ S ∈ s, (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap then
        some (s.map (fun S => S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)).reverse
      else none := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.state, Algorithm.stateFrom, trivialSubsamplingDet]
  | append_singleton s S ih =>
    rw [Algorithm.state_append]
    simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    change trivialGuessUpdate P.cap ((trivialSubsamplingDet P k score θ).state s j)
      (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ) = _
    rw [ih]
    by_cases hall : ∀ T ∈ s, (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap
    · rw [ite_eq_left hall]
      simp only [trivialGuessUpdate]
      by_cases hS : (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap
      · have hall' : ∀ T ∈ s ++ [S],
            (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap := by
          intro T hT
          rcases List.mem_append.mp hT with hTs | hTS
          · exact hall T hTs
          · rw [List.mem_singleton.mp hTS]; exact hS
        rw [ite_eq_left hS, ite_eq_left hall']
        simp [List.map_append]
      · have hall' : ¬∀ T ∈ s ++ [S],
            (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap :=
          fun h => hS (h S (List.mem_append_right s (List.mem_singleton_self S)))
        rw [ite_eq_right hS, ite_eq_right hall']
    · have hall' : ¬∀ T ∈ s ++ [S],
          (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap :=
        fun h => hall fun T hT => h T (List.mem_append_left [S] hT)
      rw [ite_eq_right hall, ite_eq_right hall', trivialGuessUpdate]

private theorem spaceLE_trivialSubsamplingDet {n : ℕ} (P : MultiGuessParams n) (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) {m b : ℕ}
    (hb : (1 + (m + 1) * (n + 1) ^ (m * P.cap)) ^ (P.levels + 1) ≤ 2 ^ b) :
    (trivialSubsamplingDet P k score θ).SpaceLE m b := by
  classical
  let small : Finset (Finset (Fin n)) := Finset.univ.filter fun E => E.card ≤ P.cap
  have hsmall : small.card ≤ (n + 1) ^ P.cap := by
    have h1 : small.card = ∑ j ∈ range (P.cap + 1), (Fintype.card (Fin n)).choose j :=
      card_filter_card_le_eq_sum_choose (α := Fin n) P.cap
    rw [h1, Fintype.card_fin]
    exact Cslib.sum_range_choose_le_add_one_pow n P.cap
  let listsOfLen (len : ℕ) : Finset (List (Finset (Fin n))) :=
    (Fintype.piFinset fun _ : Fin len => small).image List.ofFn
  have hlen_card (len : ℕ) (hlen : len ≤ m) :
      (listsOfLen len).card ≤ (n + 1) ^ (m * P.cap) := by
    calc (listsOfLen len).card
        ≤ (Fintype.piFinset fun _ : Fin len => small).card := card_image_le
      _ = small.card ^ len := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ ((n + 1) ^ P.cap) ^ len := Nat.pow_le_pow_left hsmall len
      _ = (n + 1) ^ (len * P.cap) := by rw [← pow_mul, mul_comm P.cap len]
      _ ≤ (n + 1) ^ (m * P.cap) :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.mul_le_mul_right P.cap hlen)
  let validLists : Finset (List (Finset (Fin n))) :=
    (Finset.range (m + 1)).biUnion listsOfLen
  let oneGuess : Finset (TrivialGuessState n) := insert none (validLists.image some)
  let T : Finset (Fin (P.levels + 1) → TrivialGuessState n) :=
    Fintype.piFinset fun _ : Fin (P.levels + 1) => oneGuess
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    rw [state_trivialSubsamplingDet]
    split_ifs with hall
    · refine mem_insert_of_mem (mem_image.mpr ⟨_, ?_, rfl⟩)
      refine mem_biUnion.mpr ⟨s.length, mem_range.mpr (Nat.lt_succ_of_le hs), ?_⟩
      set L := (s.map (fun S => S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)).reverse
      have hLlen : L.length = s.length := by simp [L]
      let f : Fin s.length → Finset (Fin n) := fun i => L[i.val]'(by omega)
      refine mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hmem : L[i.val]'(by omega) ∈ L := List.getElem_mem _
        rw [List.mem_reverse, List.mem_map] at hmem
        obtain ⟨S, hSs, hEq⟩ := hmem
        change (L[i.val]'(by omega)).card ≤ P.cap
        rw [← hEq]
        exact hall S hSs
      · apply List.ext_getElem
        · simp [f, hLlen]
        · intro i h1 h2
          simp [f]
    · exact mem_insert_self _ _
  · have hvalid : validLists.card ≤ (m + 1) * (n + 1) ^ (m * P.cap) := by
      calc validLists.card ≤ ∑ len ∈ range (m + 1), (listsOfLen len).card := card_biUnion_le
        _ ≤ ∑ _len ∈ range (m + 1), (n + 1) ^ (m * P.cap) :=
            sum_le_sum fun len hlen => hlen_card len (Nat.lt_succ_iff.mp (mem_range.mp hlen))
        _ = (m + 1) * (n + 1) ^ (m * P.cap) := by simp
    have hone : oneGuess.card ≤ 1 + (m + 1) * (n + 1) ^ (m * P.cap) := by
      calc oneGuess.card ≤ (validLists.image some).card + 1 := card_insert_le _ _
        _ ≤ validLists.card + 1 := Nat.add_le_add_right card_image_le 1
        _ ≤ 1 + (m + 1) * (n + 1) ^ (m * P.cap) := by omega
    calc T.card = oneGuess.card ^ (P.levels + 1) := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ (1 + (m + 1) * (n + 1) ^ (m * P.cap)) ^ (P.levels + 1) :=
          Nat.pow_le_pow_left hone _
      _ ≤ 2 ^ b := hb

private theorem trivialSubsamplingDet_valid_output {n : ℕ} (P : MultiGuessParams n)
    (k : ℕ) (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) (s : List (Finset (Fin n))) :
    (∀ i ∈ (trivialSubsamplingDet P k score θ).run s, i < s.length) ∧
      ((trivialSubsamplingDet P k score θ).run s).card ≤ k := by
  set st := (trivialSubsamplingDet P k score θ).state s with hst_def
  change (∀ i ∈ (trivialSubsamplingDet P k score θ).output st, i < s.length) ∧
    ((trivialSubsamplingDet P k score θ).output st).card ≤ k
  unfold trivialSubsamplingDet
  dsimp only
  split_ifs with hex
  · set jmin := Finset.min' (Finset.univ.filter fun j => (st j).isSome) _
    cases hstj : st jmin with
    | none => simp
    | some rev =>
      refine ⟨fun i hi => ?_, (mem_filter.mp (bestIdxSubset_mem k score rev.reverse)).2⟩
      have hir := mem_powerset.mp (mem_filter.mp (bestIdxSubset_mem k score rev.reverse)).1 hi
      rw [hst_def, state_trivialSubsamplingDet] at hstj
      split_ifs at hstj with hall
      · injection hstj with hrev
        rw [← hrev, List.reverse_reverse, List.length_map] at hir
        exact mem_range.mp hir
  · simp

/-- Unified correctness lemma for `trivialSubsamplingDet` on any good hash seed `θ` and any
subsampling-commuting score (`indexedCovered` or `indexedUniquelyCovered`). -/
private theorem trivialSubsamplingDet_good_approx {n : ℕ} (P : MultiGuessParams n)
    (k : ℕ) (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (hempty : ∀ S, score S ∅ = ∅)
    (hsing : ∀ S i, score S {i} = S i)
    (s : List (Finset (Fin n))) (θ : Fin (2 * P.ell) → ZMod P.q)
    (hgood : ∀ j : Fin (P.levels + 1),
      2 ^ j.val ≤
        ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
          (fun I => (score (fun i => s.getD i ∅) I).card) →
      ∀ I ∈ (Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
        |((score (fun i => s.getD i ∅ ∩ subsampledUniverse P.hash (P.acceptSet j) θ) I).card : ℝ) -
          P.rate j * (score (fun i => s.getD i ∅) I).card| ≤
          P.eps * P.rate j *
            (((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
              (fun I => (score (fun i => s.getD i ∅) I).card) : ℕ)) :
    let Iout := (trivialSubsamplingDet P k score θ).run s
    let opt := ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
      fun I => (score (fun i => s.getD i ∅) I).card
    (∀ i ∈ Iout, i < s.length) ∧ Iout.card ≤ k ∧
      (opt : ℝ) * (1 - 2 * P.eps) ≤ (score (fun i => s.getD i ∅) Iout).card := by
  classical
  set S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
  set Ω : Finset ℕ := Finset.range s.length
  let F : Finset (Finset ℕ) := Ω.powerset.filter fun J => J.card ≤ k
  set opt := F.sup fun I => (score S I).card
  by_cases hopt0 : opt = 0
  · obtain ⟨h1, h2⟩ := trivialSubsamplingDet_valid_output P k score θ s
    refine ⟨h1, h2, ?_⟩
    rw [hopt0, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · have hopt_pos : 0 < opt := Nat.pos_of_ne_zero hopt0
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      have hzero : opt = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => by
        have hIe : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk' ▸ (mem_filter.mp hI).2))
        simp [hIe, hempty])
      exact hopt0 hzero
    have hopt_le_n : opt ≤ n :=
      Finset.sup_le fun I _ => (card_le_univ _).trans (by simp)
    obtain ⟨jstar, hjstar_le, _, hjstar_rate⟩ := P.exists_good_guess hopt_pos hopt_le_n
    have hcons_jstar := subsampling_consequences_of_uniform
      (fun I => (score S I).card)
      (fun I => (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) I).card)
      Ω k (P.rate_pos jstar) P.heps.le (hgood jstar hjstar_le)
    have hopt'_cap :
        (F.sup fun I =>
          (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) I).card) ≤
        P.cap := P.opt'_le_cap_of_good_guess hjstar_rate hcons_jstar.2.1
    have hjstar_ok : ∀ T ∈ s,
        (T ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ).card ≤ P.cap := by
      intro T hTs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hTs
      have hTi : S i = s[i] := getD_eq_getElem_of_lt _ _ hi
      have h1 : (s[i] ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ).card =
          (score (fun l => S l ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) {i}).card := by
        rw [hsing, hTi]
      rw [h1]
      have hsingF : ({i} : Finset ℕ) ∈ F :=
        mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr hi)),
          by simpa using Nat.succ_le_of_lt hk_pos⟩
      exact (le_sup (f := fun J =>
        (score (fun l => S l ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) J).card)
        hsingF).trans hopt'_cap
    have hjstar_some : ((trivialSubsamplingDet P k score θ).state s jstar).isSome = true := by
      rw [state_trivialSubsamplingDet, ite_eq_left hjstar_ok]
      rfl
    have hex : ∃ j : Fin (P.levels + 1),
        ((trivialSubsamplingDet P k score θ).state s j).isSome = true := ⟨jstar, hjstar_some⟩
    let Sgood : Finset (Fin (P.levels + 1)) :=
      Finset.univ.filter fun j => ((trivialSubsamplingDet P k score θ).state s j).isSome = true
    have hSgood_ne : Sgood.Nonempty := ⟨jstar, mem_filter.mpr ⟨mem_univ jstar, hjstar_some⟩⟩
    let jmin : Fin (P.levels + 1) := Finset.min' Sgood hSgood_ne
    have hjmin_le_jstar : jmin ≤ jstar :=
      Finset.min'_le Sgood jstar (mem_filter.mpr ⟨mem_univ jstar, hjstar_some⟩)
    have hjmin_some : ((trivialSubsamplingDet P k score θ).state s jmin).isSome = true :=
      (mem_filter.mp (Finset.min'_mem Sgood hSgood_ne)).2
    have hjmin_ok : ∀ T ∈ s,
        (T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ).card ≤ P.cap := by
      rw [state_trivialSubsamplingDet] at hjmin_some
      by_contra hnot
      simp [hnot] at hjmin_some
    have hjmin_le_opt : 2 ^ jmin.val ≤ opt :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hjmin_le_jstar).trans hjstar_le
    set Lmin := s.map fun T => T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ
    have hrun : (trivialSubsamplingDet P k score θ).run s = bestIdxSubset k score Lmin := by
      set st := (trivialSubsamplingDet P k score θ).state s with hst_def
      change (trivialSubsamplingDet P k score θ).output st = _
      unfold trivialSubsamplingDet
      dsimp only
      rw [dite_eq_left hex]
      have hst : st jmin = some Lmin.reverse := by
        rw [hst_def, state_trivialSubsamplingDet, ite_eq_left hjmin_ok]
      change (match st jmin with
        | some rev => bestIdxSubset k score rev.reverse
        | none => ∅) = _
      rw [hst]
      dsimp only
      rw [List.reverse_reverse]
    rw [hrun]
    set Iout := bestIdxSubset k score Lmin
    have hIout_mem := bestIdxSubset_mem k score Lmin
    have hLmin_len : Lmin.length = s.length := List.length_map _
    have hIout_lt : ∀ i ∈ Iout, i < s.length := fun i hi => by
      have h := mem_powerset.mp (mem_filter.mp hIout_mem).1 hi
      rw [hLmin_len] at h
      exact mem_range.mp h
    have hIout_card : Iout.card ≤ k := (mem_filter.mp hIout_mem).2
    have hLmin_getD (i : ℕ) :
        Lmin.getD i ∅ = S i ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ := by
      simp only [S]
      by_cases hi : i < s.length
      · have hi' : i < Lmin.length := by rwa [hLmin_len]
        rw [getD_eq_getElem_of_lt _ _ hi', getD_eq_getElem_of_lt _ _ hi]
        simp [Lmin]
      · have hi' : ¬i < Lmin.length := by rwa [hLmin_len]
        rw [getD_eq_default_of_le _ _ (not_lt.mp hi'), getD_eq_default_of_le _ _ (not_lt.mp hi)]
        simp
    have hcons_jmin := subsampling_consequences_of_uniform
      (fun I => (score S I).card)
      (fun I => (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ) I).card)
      Ω k (P.rate_pos jmin) P.heps.le (hgood jmin hjmin_le_opt)
    have hIout_val :
        P.rate jmin * opt * (1 - P.eps) / 1 ≤
          (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ) Iout).card := by
      have heq_score :
          (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ) Iout).card =
          F.sup fun I =>
            (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ) I).card := by
        have h1 := bestIdxSubset_eq_sup k score Lmin
        simp_rw [hLmin_getD, hLmin_len] at h1
        exact h1
      rw [div_one, heq_score]
      exact hcons_jmin.1
    have hIout_inF : Iout ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr fun i hi => mem_range.mpr (hIout_lt i hi), hIout_card⟩
    refine ⟨hIout_lt, hIout_card, ?_⟩
    simpa only [div_one] using hcons_jmin.2.2 le_rfl Iout hIout_inF hIout_val

private theorem image_range_getD_eq_toFinset {α : Type*} [DecidableEq α] (s : List (Finset α)) :
    (Finset.range s.length).image (fun i => s.getD i ∅) = s.toFinset := by
  ext T
  simp only [mem_image, mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [getD_eq_getElem_of_lt _ _ hi]
    exact List.getElem_mem hi
  · intro hT
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
    exact ⟨i, hi, getD_eq_getElem_of_lt _ _ hi⟩

private theorem trivialSubsampling_core (n m k : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb : (1 + (m + 1) * (n + 1) ^
      (m * ⌈8 * (6 * (ℓ : ℝ) / (min (1 / 4 : ℝ) (ε / (2 * (1 + ε)))) ^ 2)⌉₊)) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (hcomm : ∀ (S : ℕ → Finset (Fin n)) (I : Finset ℕ) (U' : Finset (Fin n)),
      score (fun i => S i ∩ U') I = score S I ∩ U')
    (hempty : ∀ S, score S ∅ = ∅) (hsing : ∀ S i, score S {i} = S i)
    (R : List (Finset (Fin n)) → Finset ℕ → Prop)
    (hR : ∀ s I, (∀ i ∈ I, i < s.length) → I.card ≤ k →
      ((((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
          fun J => (score (fun i => s.getD i ∅) J).card : ℕ) : ℝ) ≤
        (1 + ε) * (score (fun i => s.getD i ∅) I).card → R s I) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧ μ.Solves δ R m := by
  classical
  set ε' : ℝ := min (1 / 4 : ℝ) (ε / (2 * (1 + ε)))
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'_le1 : ε' ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε'_ratio : 1 ≤ (1 + ε) * (1 - 2 * ε') := by
    have hle : ε' ≤ ε / (2 * (1 + ε)) := min_le_right _ _
    have hmul : 2 * (1 + ε) * ε' ≤ ε := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε))).mp hle
      linarith
    nlinarith
  obtain ⟨q, hq_prime, hq_gt, _⟩ := exists_prime_gt_max n (2 ^ Nat.clog 2 n)
  let P : MultiGuessParams n :=
    { ell := ℓ, hell := hℓ, eps := ε', heps := hε'_pos, heps1 := hε'_le1,
      q := q, hq_prime := hq_prime, hq_gt := hq_gt }
  have : NeZero P.q := ⟨hq_prime.ne_zero⟩
  refine ⟨Fin (P.levels + 1) → TrivialGuessState n, trivialSubsamplingAlg P k score, ?_, ?_⟩
  · intro A hA
    rw [trivialSubsamplingAlg, PMF.support_map] at hA
    obtain ⟨θ, -, rfl⟩ := hA
    exact spaceLE_trivialSubsamplingDet P k score θ hb
  · intro s hs
    rw [trivialSubsamplingAlg, Randomized.errorProb_map_uniformOfFintype]
    have hmono : ((P.levels : ℝ) + 1) * ((s.length + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell)) ≤
        δ := by
      have hsl : (s.length + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hs 1
      have hlev : P.levels = Nat.clog 2 n := rfl
      rw [hlev]
      calc ((Nat.clog 2 n : ℝ) + 1) * ((s.length + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ))
          ≤ ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) := by gcongr
        _ ≤ δ := hδ
    refine (NNRat.cast_le.mpr (dens_le_dens ?_)).trans
      ((P.multiGuess_uniform_score score hcomm s k).trans hmono)
    intro θ hθ
    simp only [mem_filter, mem_univ, true_and] at hθ ⊢
    by_contra hgood
    push Not at hgood
    apply hθ
    have happ := trivialSubsamplingDet_good_approx P k score hempty hsing s θ
      (fun j hj I hI => (hgood j hj I (mem_filter.mp hI)).le)
    refine hR s _ happ.1 happ.2.1 ?_
    set opt : ℕ := ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
      fun J => (score (fun i => s.getD i ∅) J).card
    have hmul : (opt : ℝ) * 1 ≤ (opt : ℝ) * ((1 + ε) * (1 - 2 * P.eps)) :=
      mul_le_mul_of_nonneg_left hε'_ratio (Nat.cast_nonneg _)
    nlinarith [happ.2.2]

/-- **Trivial `Õ(ε⁻² m k)`-space algorithm for `Max Unique Coverage` (`main.tex:239-241`)**:
one-pass randomized streaming algorithm achieving a `(1 + ε)`-approximation to `Max Unique
Coverage` with error at most `δ` in `b` bits (`b = Õ(ε⁻² m k)`). -/
theorem trivialSubsamplingUC_theorem (n m k : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb : (1 + (m + 1) * (n + 1) ^
      (m * ⌈8 * (6 * (ℓ : ℝ) / (min (1 / 4 : ℝ) (ε / (2 * (1 + ε)))) ^ 2)⌉₊)) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ (MaxUniqueCoverageIdxApproxRel k (1 + ε) (fun _ => True)) m := by
  refine trivialSubsampling_core n m k hε hℓ hδ hb indexedUniquelyCovered
    indexedUniquelyCovered_inter indexedUniquelyCovered_empty indexedUniquelyCovered_singleton
    (MaxUniqueCoverageIdxApproxRel k (1 + ε) (fun _ => True)) fun s I hlt hcard hval _ => ?_
  have hopt_eq : maxUniqueCoverage k s.toFinset =
      ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
        fun J => (indexedUniquelyCovered (fun i => s.getD i ∅) J).card := by
    rw [← image_range_getD_eq_toFinset s,
      ← indexedMaxUniqueCoverage_eq_maxUniqueCoverage_image, indexedMaxUniqueCoverage_eq_sup]
  have hdedup : ((indexedUniquelyCovered (fun i => s.getD i ∅) I).card : ℝ) ≤
      (uniquelyCovered (streamSubcollection s I)).card := by
    exact_mod_cast
      card_le_card (indexedUniquelyCovered_subset_uniquelyCovered_streamSubcollection s I)
  refine ⟨hlt, hcard, ?_⟩
  rw [hopt_eq]
  nlinarith

/-- **Trivial `Õ(ε⁻² m k)`-space algorithm for `Max Coverage` (`main.tex:239-241`)**:
one-pass randomized streaming algorithm achieving a `(1 + ε)`-approximation to `Max Coverage`
with error at most `δ` in `b` bits (`b = Õ(ε⁻² m k)`). -/
theorem trivialSubsamplingMC_theorem (n m k : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb : (1 + (m + 1) * (n + 1) ^
      (m * ⌈8 * (6 * (ℓ : ℝ) / (min (1 / 4 : ℝ) (ε / (2 * (1 + ε)))) ^ 2)⌉₊)) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ (MaxCoverageIdxApproxRel k (1 + ε) (fun _ => True)) m := by
  refine trivialSubsampling_core n m k hε hℓ hδ hb indexedCovered
    indexedCovered_inter indexedCovered_empty indexedCovered_singleton
    (MaxCoverageIdxApproxRel k (1 + ε) (fun _ => True)) fun s I hlt hcard hval _ => ?_
  have hopt_eq : maxCoverage k s.toFinset =
      ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
        fun J => (indexedCovered (fun i => s.getD i ∅) J).card := by
    rw [← image_range_getD_eq_toFinset s,
      ← indexedMaxCoverage_eq_maxCoverage_image, indexedMaxCoverage_eq_sup]
  refine ⟨hlt, hcard, ?_⟩
  rw [hopt_eq, covered_streamSubcollection]
  exact hval

end MultiGuessAndTrivial

end Papers.arxiv_2102_08476
