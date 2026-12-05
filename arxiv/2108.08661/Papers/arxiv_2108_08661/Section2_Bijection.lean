module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.BfsBijection
public import PaperLib.Probability.Exchangeability.BobkovEmpirical
public import PaperLib.Probability.RandomWalk.CyclicExcursion.CyclicLemma

import Mathlib.GroupTheory.Perm.ViaEmbedding
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Chassaing–Marckert Bijection and Conditioned Random Walk Law of Uniform Parking Functions

This module formalizes Section 2 (together with the indexing and cumulative/tail reformulations used
in Sections 3, 4, and 5) of Etienne Bellin, *Asymptotic behaviour of the first positions of uniform
parking functions* (`arXiv:2108.08661v1`, `main.tex`).

## Indexing convention (`0`-indexed `Fin n` vs `1`-indexed `{1, …, n}`)

In the paper, a parking function of size `n` is `1`-indexed as `π_n : {1, …, n} → {1, …, n}`.
In `Combinatorics.IsParkingFunction`, a parking function `π : Fin n → Fin n` is `0`-indexed, where
`(π u).1 ∈ {0, …, n - 1}` represents `π_n(u + 1) - 1`:
* equality `π_n(u + 1) = m` (`1 ≤ m ≤ n`) corresponds to `(π u).1 + 1 = m`, i.e.
  `π u = ⟨m - 1, _⟩`;
* upper bound `π_n(u + 1) ≤ m` (`m : ℕ`) corresponds to `(π u).1 + 1 ≤ m`, i.e. `(π u).1 < m`
  (and to `π u ≤ ⟨m - 1, _⟩` when `1 ≤ m ≤ n`);
* the centered `Poisson(1) - 1` walk `S_m = ∑_{r < m} (X_r - 1)` satisfies
  `S_m + m = ∑_{r < m} X_r`, so for `0`-indexed `j : Fin n` (representing `m = j.1 + 1`),
  `S_{j.1 + 1} + (j.1 + 1) = ∑_{s ≤ j} X_{s.castSucc}`.

## Main declarations

* **Uniform parking law and exchangeability**:
  * `Papers.arxiv_2108_08661.parkingLaw`, `Papers.arxiv_2108_08661.parkingLaw_def`: uniform
    probability measure on `Combinatorics.parkingFunctions n`.
  * `Papers.arxiv_2108_08661.isProbabilityMeasure_parkingLaw`,
    `Papers.arxiv_2108_08661.parkingLaw_real_eq_card_filter`,
    `Papers.arxiv_2108_08661.parkingLaw_real_singleton`,
    `Papers.arxiv_2108_08661.integral_parkingLaw`: probability normalization, normalized
    cardinality mass formula, singleton mass, and finite sum integral.
  * `Papers.arxiv_2108_08661.parkingLaw_comp_perm`,
    `Papers.arxiv_2108_08661.parkingLaw_real_preimage_comp_perm`,
    `Papers.arxiv_2108_08661.parkingLaw_exchangeable`: invariance under `Equiv.Perm (Fin n)` and
    coordinate exchangeability `ProbabilityTheory.IsExchangeable id (parkingLaw n)`.
* **Chassaing–Marckert bijection and conditioned `Poisson(1)` excursion bridge**:
  * `Papers.arxiv_2108_08661.map_treeBfsParkingEquiv_uniformOn_univ`,
    `Papers.arxiv_2108_08661.map_treeBfsParkingEquiv_val_uniformOn_univ`: pushforward of the
    uniform measure on rooted labeled trees `{T : SimpleGraph (Fin (n + 1)) // T.IsTree}` along
    `Combinatorics.treeBfsParkingEquiv n` to `parkingLaw n`.
  * `Papers.arxiv_2108_08661.bfsChildCount_eq_card_treeBfsParkingEquiv_eq`: identification of
    `SimpleGraph.bfsChildCount` with the fiber counts of `(treeBfsParkingEquiv n T).1` across all
    `n + 1` BFS ranks.
  * `Papers.arxiv_2108_08661.walkPrefixSum_centered_add_eq_sum_lt`,
    `Papers.arxiv_2108_08661.walkPrefixSum_centered_add_eq_sum_Iic`,
    `Papers.arxiv_2108_08661.mem_excursionEvent_iff_isFirstHitNeg`,
    `Papers.arxiv_2108_08661.excursionEvent_eq_setOf_isFirstHitNeg`: bridge between
    `Combinatorics.excursionEvent` and first hitting of `-1` at step `n + 1`
    (`ProbabilityTheory.IsFirstHitNeg · 1`) for the centered walk `X_i - 1`.
  * `Papers.arxiv_2108_08661.prob_excursionEvent_ne_zero`,
    `Papers.arxiv_2108_08661.isProbabilityMeasure_cond_excursionEvent`,
    `Papers.arxiv_2108_08661.iIndepFun_pi_poissonMeasure`,
    `Papers.arxiv_2108_08661.hasLaw_pi_poissonMeasure`: positivity of the excursion event,
    conditional probability measure instance, and canonical product `Poisson(1)` space.
  * `Papers.arxiv_2108_08661.map_parentRankCount_uniform_eq_cond_poisson`,
    `Papers.arxiv_2108_08661.map_occupationCount_parkingLaw_eq_cond_poisson`,
    `Papers.arxiv_2108_08661.integrable_cond_excursionEvent_comp_castSucc`,
    `Papers.arxiv_2108_08661.integral_occupationCount_parkingLaw_eq_cond_poisson`: conditioned
    `Poisson(1)` distribution and expectation transfer for parent-rank counts and
    `occupationCount` under `parkingLaw n`.
* **Prefix joint law reformulation and cumulative / tail identities**:
  * `Papers.arxiv_2108_08661.parkingLaw_real_forall_castLE_eq`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_castLE_eq_prod_univ`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_castLE_eq_of_injective`: exact prefix joint
    mass formula of `parkingLaw n` in terms of conditioned `Poisson(1)` falling factorials, together
    with its full-product and distinct-index specializations.
  * `Papers.arxiv_2108_08661.integral_prod_empiricalCountProp_parkingLaw_eq`,
    `Papers.arxiv_2108_08661.integral_prod_empiricalCountProp_parkingLaw_eq_walkPrefixSum`,
    `Papers.arxiv_2108_08661.integral_prod_empiricalCountProp_lt_parkingLaw_eq_walkPrefixSum`:
    expected empirical CDF product identities under `parkingLaw n` in both cumulative `Poisson(1)`
    and centered-walk forms.
  * `Papers.arxiv_2108_08661.parkingLaw_real_forall_mem_eq`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_val_lt_eq`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_val_lt_eq_walkPrefixSum`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_le_eq`: prefix subset and tail-count
    falling-factorial formulas under `parkingLaw n`.
  * `Papers.arxiv_2108_08661.parkingLaw_real_forall_add_one_eq`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_add_one_le_eq_lt`,
    `Papers.arxiv_2108_08661.parkingLaw_real_forall_add_one_le_eq`,
    `Papers.arxiv_2108_08661.empiricalCountProp_setOf_add_one_le_eq_Iic`: `1`-indexed to
    `0`-indexed bridges.
  * `Papers.arxiv_2108_08661.parkingLaw_reformulating_witness_fin2`: concrete `[Nontrivial]`
    verification at `n = 2` for both single-coordinate (`2 / 3` and `1 / 3`) and
    repeated-multiplicity (`1 / 3`) prefix events.

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 2 (``): Theorem `` (``), Corollary
    ``, Proposition `` (``).
  * Section 4 (``, proof of ``): empirical CDF product
    expectation identity.
  * Section 5 (proof of ``, ``): prefix upper-bound
    falling-factorial identity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open Combinatorics MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Uniform Parking Law and Permutation Exchangeability -/

section ParkingLaw

/-- Uniform probability measure on the finset `Combinatorics.parkingFunctions n` of parking
functions `π : Fin n → Fin n` of length `n`. -/
noncomputable def parkingLaw (n : ℕ) : Measure (Fin n → Fin n) :=
  uniformOn (parkingFunctions n : Set (Fin n → Fin n))

/-- Definitional unfolding of `Papers.arxiv_2108_08661.parkingLaw`. -/
theorem parkingLaw_def (n : ℕ) :
    parkingLaw n = uniformOn (parkingFunctions n : Set (Fin n → Fin n)) :=
  rfl

private lemma parkingFunctions_nonempty (n : ℕ) : (parkingFunctions n).Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [card_parkingFunctions]
  positivity

/-- For every `n : ℕ`, `Papers.arxiv_2108_08661.parkingLaw n` is a probability measure. -/
instance isProbabilityMeasure_parkingLaw (n : ℕ) : IsProbabilityMeasure (parkingLaw n) :=
  isProbabilityMeasure_uniformOn (parkingFunctions n).finite_toSet
    (Finset.coe_nonempty.mpr (parkingFunctions_nonempty n))

/-- The real measure of any event `s : Set (Fin n → Fin n)` under `parkingLaw n` is the number of
parking functions in `s` divided by `(n + 1) ^ (n - 1)`. -/
theorem parkingLaw_real_eq_card_filter {n : ℕ} (s : Set (Fin n → Fin n)) [DecidablePred (· ∈ s)] :
    (parkingLaw n).real s =
      (((parkingFunctions n).filter (· ∈ s)).card : ℝ) / ((n + 1 : ℝ) ^ (n - 1)) := by
  have hmap := Finset.measureReal_map_uniformOn_finset_apply (parkingFunctions n)
    (id : (Fin n → Fin n) → Fin n → Fin n) (t := s) .of_discrete
  rw [Measure.map_id] at hmap
  rw [parkingLaw_def, hmap, card_parkingFunctions]
  congr 1
  · dsimp only [id]
    exact congrArg (fun t : Finset (Fin n → Fin n) ↦ (t.card : ℝ))
      (Finset.filter_congr_decidable (parkingFunctions n) (· ∈ s) _)
  · norm_cast

/-- Point mass of `Papers.arxiv_2108_08661.parkingLaw n` at a vector `π : Fin n → Fin n`. -/
@[simp, grind =]
theorem parkingLaw_real_singleton {n : ℕ} (π : Fin n → Fin n) :
    (parkingLaw n).real {π} =
      if IsParkingFunction π then (((n + 1 : ℝ) ^ (n - 1)))⁻¹ else 0 := by
  classical
  rw [parkingLaw_real_eq_card_filter]
  by_cases hπ : IsParkingFunction π
  · have hflt : (parkingFunctions n).filter (· ∈ ({π} : Set (Fin n → Fin n))) = {π} := by
      ext y
      simp only [Finset.mem_filter, mem_parkingFunctions, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun hy ↦ ⟨hy ▸ hπ, hy⟩⟩
    rw [ite_eq_left hπ, hflt, Finset.card_singleton, Nat.cast_one, one_div]
  · have hflt : (parkingFunctions n).filter (· ∈ ({π} : Set (Fin n → Fin n))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro y hy rfl
      exact hπ (mem_parkingFunctions.mp hy)
    rw [ite_eq_right hπ, hflt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Bochner integration against `Papers.arxiv_2108_08661.parkingLaw n` reduces to the normalized
sum over `Combinatorics.parkingFunctions n`. -/
theorem integral_parkingLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (f : (Fin n → Fin n) → E) :
    ∫ π, f π ∂(parkingLaw n) =
      (((n + 1 : ℝ) ^ (n - 1)))⁻¹ • ∑ π ∈ parkingFunctions n, f π := by
  rw [parkingLaw_def, Finset.integral_uniformOn_finset, card_parkingFunctions]
  norm_cast

/-- Precomposing coordinates with any permutation `σ : Equiv.Perm (Fin n)` preserves
`Papers.arxiv_2108_08661.parkingLaw n`. -/
theorem parkingLaw_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (parkingLaw n).map (fun π : Fin n → Fin n ↦ π ∘ σ) = parkingLaw n := by
  rw [parkingLaw_def]
  refine Set.BijOn.map_uniformOn ⟨fun π hπ ↦ ?_, fun π₁ _ π₂ _ h ↦ ?_, fun π hπ ↦ ?_⟩
  · exact mem_parkingFunctions.mpr ((isParkingFunction_comp_equiv π σ).mpr
      (mem_parkingFunctions.mp hπ))
  · funext j
    simpa [Function.comp_apply] using congrFun h (σ.symm j)
  · refine ⟨π ∘ σ.symm, mem_parkingFunctions.mpr ((isParkingFunction_comp_equiv π σ.symm).mpr
      (mem_parkingFunctions.mp hπ)), ?_⟩
    funext j
    simp [Function.comp_apply]

/-- Event probabilities under `Papers.arxiv_2108_08661.parkingLaw n` are invariant under
coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem parkingLaw_real_preimage_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Set (Fin n → Fin n)) :
    (parkingLaw n).real {π | (π ∘ σ) ∈ s} = (parkingLaw n).real s := by
  have hm : Measurable (fun π : Fin n → Fin n ↦ π ∘ σ) := .of_discrete
  rw [measureReal_def, show {π : Fin n → Fin n | (π ∘ σ) ∈ s} = (fun π ↦ π ∘ σ) ⁻¹' s from rfl,
    ← Measure.map_apply hm .of_discrete, parkingLaw_comp_perm, ← measureReal_def]

/-- Under `Papers.arxiv_2108_08661.parkingLaw n`, the coordinate vector
`id : (Fin n → Fin n) → Fin n → Fin n` is exchangeable (`ProbabilityTheory.IsExchangeable`). -/
theorem parkingLaw_exchangeable (n : ℕ) :
    IsExchangeable (id : (Fin n → Fin n) → Fin n → Fin n) (parkingLaw n) := by
  rw [isExchangeable_iff]
  intro σ
  rw [Measure.map_id]
  exact parkingLaw_comp_perm σ

end ParkingLaw

/-! ### 2. Chassaing–Marckert Bijection and Conditioned `Poisson(1)` Excursion Bridge -/

section BijectionAndExcursionBridge

/-- Pushforward of the uniform distribution on rooted labeled trees on `Fin (n + 1)` along
`Combinatorics.treeBfsParkingEquiv n` yields the uniform distribution on the subtype of parking
functions of length `n`. -/
theorem map_treeBfsParkingEquiv_uniformOn_univ (n : ℕ) :
    let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
    (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
      (treeBfsParkingEquiv n) =
      uniformOn (Set.univ : Set {x : Fin n → Fin n // IsParkingFunction x}) := by
  dsimp only
  let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
  exact (treeBfsParkingEquiv n).map_uniformOn_univ

/-- Pushforward of the uniform distribution on rooted labeled trees on `Fin (n + 1)` along the
Chassaing–Marckert BFS parent-rank map `T ↦ (treeBfsParkingEquiv n T).1` equals `parkingLaw n`. -/
theorem map_treeBfsParkingEquiv_val_uniformOn_univ (n : ℕ) :
    let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
    (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
      (fun T ↦ (treeBfsParkingEquiv n T).1) = parkingLaw n := by
  dsimp only
  let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
  have hbij : Set.BijOn
      (fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦ (treeBfsParkingEquiv n T).1)
      Set.univ (parkingFunctions n : Set (Fin n → Fin n)) :=
    ⟨fun T _ ↦ mem_parkingFunctions.mpr (treeBfsParkingEquiv n T).2,
      fun _ _ _ _ h ↦ (treeBfsParkingEquiv n).injective (Subtype.ext h),
      fun x hx ↦ ⟨(treeBfsParkingEquiv n).symm ⟨x, mem_parkingFunctions.mp hx⟩, Set.mem_univ _,
        congrArg Subtype.val ((treeBfsParkingEquiv n).apply_symm_apply
          ⟨x, mem_parkingFunctions.mp hx⟩)⟩⟩
  rw [parkingLaw_def]
  exact hbij.map_uniformOn

/-- Across all `n + 1` BFS ranks `i : Fin (n + 1)`, `SimpleGraph.bfsChildCount T.1 T.2 i` equals
the number of non-root vertices `j : Fin n` whose parent BFS rank `(treeBfsParkingEquiv n T).1 j`
embeds to `i`. -/
theorem bfsChildCount_eq_card_treeBfsParkingEquiv_eq {n : ℕ}
    (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree}) (i : Fin (n + 1)) :
    bfsChildCount T.1 T.2 i =
      (Finset.univ.filter fun j : Fin n ↦ ((treeBfsParkingEquiv n T).1 j).castSucc = i).card := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [bfsChildCount_last, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact (Fin.castSucc_lt_last _).ne hj
  · rw [bfsChildCount_castSucc_eq_occupationCount, occupationCount_apply]
    congr 1
    ext j
    simp [treeBfsParkingEquiv_apply, Fin.castSucc_inj]

/-- For any `c : Fin (n + 1) → ℕ` and `m ≤ n + 1`, the centered walk prefix sum
`walkPrefixSum (fun r ↦ (c r : ℤ) - 1) m` plus `m` equals the step sum `∑_{r < m} c r`. -/
theorem walkPrefixSum_centered_add_eq_sum_lt {n m : ℕ} (hm : m ≤ n + 1) (c : Fin (n + 1) → ℕ) :
    walkPrefixSum (fun r : Fin (n + 1) ↦ (c r : ℤ) - 1) m + (m : ℤ) =
      ∑ r : Fin (n + 1) with r.1 < m, (c r : ℤ) := by
  rw [walkPrefixSum_def, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const]
  have hcard : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < m).card = m := by
    refine (Finset.card_bij (t := Finset.range m) (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
      (Finset.card_range m)
  rw [hcard]
  simp

/-- For any `c : Fin (n + 1) → ℕ` and `0`-indexed `j : Fin n` (representing `1`-indexed `j.1 + 1`),
`walkPrefixSum (fun r ↦ (c r : ℤ) - 1) (j.1 + 1) + (j.1 + 1)` equals `∑_{s ≤ j} c (s.castSucc)`. -/
theorem walkPrefixSum_centered_add_eq_sum_Iic {n : ℕ} (c : Fin (n + 1) → ℕ) (j : Fin n) :
    walkPrefixSum (fun r : Fin (n + 1) ↦ (c r : ℤ) - 1) (j.1 + 1) + ((j.1 + 1 : ℕ) : ℤ) =
      ∑ s ≤ j, (c s.castSucc : ℤ) := by
  rw [walkPrefixSum_centered_add_eq_sum_lt (Nat.succ_le_of_lt (Nat.lt_succ_of_lt j.isLt)) c]
  symm
  refine Finset.sum_bij (fun s _ ↦ s.castSucc)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hs))⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  have hlt : r.1 < j.1 + 1 := (Finset.mem_filter.mp hr).2
  have hne : r ≠ Fin.last n := fun h ↦ by subst h; simp at hlt; omega
  refine ⟨r.castPred hne, Finset.mem_Iic.mpr ?_, Fin.castSucc_castPred r hne⟩
  change (r.castPred hne).1 ≤ j.1
  have hval : (r.castPred hne).1 = r.1 := by simp
  omega

/-- Equivalence between `Combinatorics.excursionEvent X` and first hitting of `-1` at time `n + 1`
(`ProbabilityTheory.IsFirstHitNeg · 1`) for the centered walk `r ↦ (X r ω : ℤ) - 1`. -/
theorem mem_excursionEvent_iff_isFirstHitNeg {Ω : Type*} {n : ℕ} {X : Fin (n + 1) → Ω → ℕ}
    {ω : Ω} :
    ω ∈ excursionEvent X ↔ IsFirstHitNeg (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) 1 := by
  rw [mem_excursionEvent, isFirstHitNeg_def]
  have htot := walkPrefixSum_centered_add_eq_sum_lt (le_rfl : n + 1 ≤ n + 1) (fun r ↦ X r ω)
  have hfull : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 < n + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun r _ ↦ r.isLt
  rw [hfull] at htot
  have h_iic : ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), X i ω = ∑ s ≤ k, X s.castSucc ω := fun k ↦ by
    symm
    refine Finset.sum_bij (fun s _ ↦ s.castSucc)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hs)⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    have hle : r ≤ k.castSucc := (Finset.mem_filter.mp hr).2
    have hne : r ≠ Fin.last n := (hle.trans_lt (Fin.castSucc_lt_last k)).ne
    refine ⟨r.castPred hne, Finset.mem_Iic.mpr ?_, Fin.castSucc_castPred r hne⟩
    rwa [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred r hne]
  refine and_congr ?_ ?_
  · constructor
    · intro hbal t ht1 htn
      let k : Fin n := ⟨t - 1, by omega⟩
      have htk : t = k.1 + 1 := by dsimp [k]; omega
      have hsum := walkPrefixSum_centered_add_eq_sum_Iic (fun r ↦ X r ω) k
      have hk_bal := hbal k
      rw [h_iic k] at hk_bal
      have hkZ : ((k.1 + 1 : ℕ) : ℤ) ≤ ∑ s ≤ k, (X s.castSucc ω : ℤ) := by exact_mod_cast hk_bal
      rw [htk]
      omega
    · intro hhit k
      have hpos := hhit (k.1 + 1) (Nat.succ_pos _) (Nat.succ_lt_succ k.isLt)
      have hsum := walkPrefixSum_centered_add_eq_sum_Iic (fun r ↦ X r ω) k
      rw [h_iic k]
      have hkZ : ((k.1 + 1 : ℕ) : ℤ) ≤ ∑ s ≤ k, (X s.castSucc ω : ℤ) := by omega
      exact_mod_cast hkZ
  · constructor
    · intro hsum
      have hZ : ∑ r : Fin (n + 1), (X r ω : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      omega
    · intro hhit
      have hZ : ∑ r : Fin (n + 1), (X r ω : ℤ) = (n : ℤ) := by omega
      exact_mod_cast hZ

/-- Set equality identifying `Combinatorics.excursionEvent X` with the `-1` first-hitting event
`{ω | IsFirstHitNeg (fun r ↦ (X r ω : ℤ) - 1) 1}`. -/
theorem excursionEvent_eq_setOf_isFirstHitNeg {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) :
    excursionEvent X = {ω | IsFirstHitNeg (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) 1} :=
  Set.ext fun _ ↦ mem_excursionEvent_iff_isFirstHitNeg

/-- For `n + 1` independent `Poisson(1)` random variables `X`, `P (excursionEvent X) ≠ 0`. -/
theorem prob_excursionEvent_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    P (excursionEvent X) ≠ 0 := by
  have hbw : 0 < borelWeight (n + 1) := borelWeight_pos (Nat.succ_pos n)
  rw [← prob_poisson_excursion_eq_borelWeight hindep hlaw, measureReal_def] at hbw
  intro h0
  rw [h0, ENNReal.toReal_zero] at hbw
  exact lt_irrefl 0 hbw

/-- Under `n + 1` independent `Poisson(1)` random variables `X`, the conditioned measure
`P[| excursionEvent X]` is a probability measure. -/
theorem isProbabilityMeasure_cond_excursionEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    IsProbabilityMeasure (P[| excursionEvent X]) := by
  let _ := hindep.isProbabilityMeasure
  exact cond_isProbabilityMeasure (prob_excursionEvent_ne_zero hindep hlaw)

/-- Coordinate evaluations on the canonical product space `(Fin (n + 1) → ℕ, Measure.pi _)` of
`Poisson(1)` measures are mutually independent. -/
theorem iIndepFun_pi_poissonMeasure (n : ℕ) :
    iIndepFun (fun (i : Fin (n + 1)) (ω : Fin (n + 1) → ℕ) ↦ ω i)
      (Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure 1) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Each coordinate evaluation on `(Fin (n + 1) → ℕ, Measure.pi _)` has law `poissonMeasure 1`. -/
theorem hasLaw_pi_poissonMeasure (n : ℕ) (i : Fin (n + 1)) :
    HasLaw (fun ω : Fin (n + 1) → ℕ ↦ ω i) (poissonMeasure 1)
      (Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure 1) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ poissonMeasure 1) i).map_eq⟩

/-- Under a uniformly chosen rooted tree on `Fin (n + 1)`, the vector of BFS parent-rank fiber
counts `( #{j : r(j, T) = i} )_{i : Fin (n + 1)}` has the same joint distribution as `n + 1`
i.i.d. `Poisson(1)` variables conditioned on `Combinatorics.excursionEvent X`. -/
theorem map_parentRankCount_uniform_eq_cond_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
    (uniformOn (Set.univ : Set {T : SimpleGraph (Fin (n + 1)) // T.IsTree})).map
        (fun T (i : Fin (n + 1)) ↦
          (Finset.univ.filter fun j : Fin n ↦ ((treeBfsParkingEquiv n T).1 j).castSucc = i).card) =
      (P[| excursionEvent X]).map (fun ω (i : Fin (n + 1)) ↦ X i ω) := by
  dsimp only
  let _ : MeasurableSpace {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := ⊤
  have hfn : (fun T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ↦ fun i : Fin (n + 1) ↦
        (Finset.univ.filter fun j : Fin n ↦ ((treeBfsParkingEquiv n T).1 j).castSucc = i).card) =
      (fun T i ↦ bfsChildCount T.1 T.2 i) := by
    funext T i
    exact (bfsChildCount_eq_card_treeBfsParkingEquiv_eq T i).symm
  rw [hfn]
  exact map_bfsChildCount_uniform_eq_cond_poisson hindep hlaw

/-- Under `Papers.arxiv_2108_08661.parkingLaw n`, the slot occupation vector
`fun π (i : Fin n) ↦ occupationCount π i` has the same joint law as `(X i.castSucc)_{i : Fin n}`
under `P[| excursionEvent X]`. -/
theorem map_occupationCount_parkingLaw_eq_cond_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (parkingLaw n).map (fun π (i : Fin n) ↦ occupationCount π i) =
      (P[| excursionEvent X]).map (fun ω (i : Fin n) ↦ X i.castSucc ω) := by
  rw [parkingLaw_def]
  exact map_occupationCount_uniformOn_parkingFunctions_eq_cond_poisson hindep hlaw

/-- Every real-valued function `F : (Fin n → ℕ) → ℝ` of the first `n` coordinates
`(X s.castSucc ω)_{s : Fin n}` is Bochner-integrable under `P[| excursionEvent X]` (since its
pushforward law coincides with the finitely supported occupation-count law under `parkingLaw n`). -/
theorem integrable_cond_excursionEvent_comp_castSucc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) (F : (Fin n → ℕ) → ℝ) :
    Integrable (fun ω ↦ F (fun s : Fin n ↦ X s.castSucc ω)) (P[| excursionEvent X]) := by
  let _ := hindep.isProbabilityMeasure
  have hXae : AEMeasurable (fun ω (s : Fin n) ↦ X s.castSucc ω) (P[| excursionEvent X]) :=
    aemeasurable_pi_iff.mpr fun s ↦ (hlaw s.castSucc).aemeasurable.mono_ac cond_absolutelyContinuous
  have hF : AEStronglyMeasurable F
      ((P[| excursionEvent X]).map (fun ω (s : Fin n) ↦ X s.castSucc ω)) :=
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
  change Integrable (F ∘ fun ω (s : Fin n) ↦ X s.castSucc ω) (P[| excursionEvent X])
  rw [← integrable_map_measure hF hXae,
    ← map_occupationCount_parkingLaw_eq_cond_poisson hindep hlaw]
  have hF' : AEStronglyMeasurable F
      ((parkingLaw n).map (fun π (s : Fin n) ↦ occupationCount π s)) :=
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
  rw [integrable_map_measure hF' (Measurable.of_discrete.aemeasurable), parkingLaw_def]
  exact Finset.integrable_uniformOn_finset (parkingFunctions n) _

/-- Expectation transfer between `occupationCount` under `Papers.arxiv_2108_08661.parkingLaw n`
and the first `n` conditioned `Poisson(1)` variables `(X s.castSucc)_{s : Fin n}` under
`P[| excursionEvent X]`. -/
theorem integral_occupationCount_parkingLaw_eq_cond_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) (F : (Fin n → ℕ) → ℝ) :
    ∫ π, F (fun s : Fin n ↦ occupationCount π s) ∂(parkingLaw n) =
      ∫ ω, F (fun s : Fin n ↦ X s.castSucc ω) ∂(P[| excursionEvent X]) := by
  let _ := hindep.isProbabilityMeasure
  have hXae : AEMeasurable (fun ω (s : Fin n) ↦ X s.castSucc ω) (P[| excursionEvent X]) :=
    aemeasurable_pi_iff.mpr fun s ↦ (hlaw s.castSucc).aemeasurable.mono_ac cond_absolutelyContinuous
  have hF_occ : AEStronglyMeasurable F
      ((parkingLaw n).map (fun π (s : Fin n) ↦ occupationCount π s)) :=
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
  have hF_X : AEStronglyMeasurable F
      ((P[| excursionEvent X]).map (fun ω (s : Fin n) ↦ X s.castSucc ω)) :=
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
  rw [← integral_map (Measurable.of_discrete.aemeasurable) hF_occ,
    ← integral_map hXae hF_X, map_occupationCount_parkingLaw_eq_cond_poisson hindep hlaw]

end BijectionAndExcursionBridge

/-! ### 3. Joint Law Reformulation, Cumulative Products, Tail Counts, and Indexing Bridges -/

section ReformulatingProp

private lemma card_perm_castLE_eq {n k : ℕ} (hkn : k ≤ n) {f : Fin k → Fin n}
    (hf : Function.Injective f) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ u : Fin k, σ (Fin.castLE hkn u) = f u).card =
      (n - k).factorial := by
  let fib : (Fin k → Fin n) → Finset (Equiv.Perm (Fin n)) := fun g ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ u : Fin k, σ (Fin.castLE hkn u) = g u
  have hfib_eq : ∀ g : Fin k → Fin n, Function.Injective g → (fib g).card = (fib f).card := by
    intro g hg
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    symm
    refine Finset.card_bij (fun σ _ ↦ τ * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ by
        simp [Equiv.Perm.coe_mul, (Finset.mem_filter.mp hσ).2 u, hτ u]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨τ⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ by
        simp [Equiv.Perm.coe_mul, (Finset.mem_filter.mp hσ).2 u, ← hτ u]⟩, by simp⟩)
  let I : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (fun u : Fin k ↦ σ (Fin.castLE hkn u)) ∈ I := fun σ _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective.comp (Fin.castLE_injective hkn)⟩
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) ↦ fun u : Fin k ↦ σ (Fin.castLE hkn u))
    (s := Finset.univ) (t := I) hmaps
  have hterm : ∀ g ∈ I,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (fun u : Fin k ↦ σ (Fin.castLE hkn u)) = g).card = (fib f).card := fun g hg ↦ by
    rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (fun u : Fin k ↦ σ (Fin.castLE hkn u)) = g) = fib g by
      ext σ; simp [fib, funext_iff]]
    exact hfib_eq g (Finset.mem_filter.mp hg).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at hsum
  have hI_card : I.card = n.descFactorial k := by
    rw [← Fintype.card_coe]
    have hemb : ↥I ≃ (Fin k ↪ Fin n) :=
      { toFun := fun g ↦ ⟨g.1, (Finset.mem_filter.mp g.2).2⟩
        invFun := fun e ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hemb, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hI_card] at hsum
  have hfac := Nat.factorial_mul_descFactorial hkn
  have hpos : 0 < n.descFactorial k :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hfac
      exact Nat.factorial_ne_zero n hfac.symm
  exact Nat.eq_of_mul_eq_mul_left hpos (hsum.symm.trans (mul_comm _ _ |>.trans hfac).symm)

private lemma card_perm_filter_castLE_eq {n k : ℕ} (hkn : k ≤ n) (P : (Fin k → Fin n) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        P (fun u : Fin k ↦ σ (Fin.castLE hkn u))).card =
      (n - k).factorial *
        (Finset.univ.filter fun f : Fin k → Fin n ↦ Function.Injective f ∧ P f).card := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ P (fun u : Fin k ↦ σ (Fin.castLE hkn u))
  let T := Finset.univ.filter fun f : Fin k → Fin n ↦ Function.Injective f ∧ P f
  have hmaps : ∀ σ ∈ S, (fun u : Fin k ↦ σ (Fin.castLE hkn u)) ∈ T := fun σ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective.comp (Fin.castLE_injective hkn),
      (Finset.mem_filter.mp hσ).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ f ∈ T, (S.filter fun σ ↦ (fun u ↦ σ (Fin.castLE hkn u)) = f).card =
      (n - k).factorial := fun f hf ↦ by
    have hf' := (Finset.mem_filter.mp hf).2
    have heq : (S.filter fun σ ↦ (fun u ↦ σ (Fin.castLE hkn u)) = f) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ u, σ (Fin.castLE hkn u) = f u := by
      ext σ
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, funext_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [funext h] using hf'.2, h⟩⟩
    rw [heq]
    exact card_perm_castLE_eq hkn hf'.1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma parkingLaw_real_castLE_eq_integral_card_injective {n k : ℕ} (hkn : k ≤ n)
    (P : (Fin k → Fin n) → Prop) [DecidablePred P] :
    (parkingLaw n).real {π | P (fun u : Fin k ↦ π (Fin.castLE hkn u))} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ π, ((Finset.univ.filter fun f : Fin k → Fin n ↦
          Function.Injective f ∧ P (fun u ↦ π (f u))).card : ℝ) ∂(parkingLaw n) := by
  classical
  let E : Set (Fin n → Fin n) := {π | P (fun u : Fin k ↦ π (Fin.castLE hkn u))}
  have hsum_prob : (n.factorial : ℝ) * (parkingLaw n).real E =
      ∑ σ : Equiv.Perm (Fin n), (parkingLaw n).real {π | (π ∘ σ) ∈ E} := by
    simp only [parkingLaw_real_preimage_comp_perm, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hsum_card : ∑ σ : Equiv.Perm (Fin n), (parkingLaw n).real {π | (π ∘ σ) ∈ E} =
      ((n - k).factorial : ℝ) *
        ∫ π, ((Finset.univ.filter fun f : Fin k → Fin n ↦
          Function.Injective f ∧ P (fun u ↦ π (f u))).card : ℝ) ∂(parkingLaw n) := by
    simp_rw [parkingLaw_real_eq_card_filter, div_eq_inv_mul, ← Finset.mul_sum]
    rw [integral_parkingLaw, smul_eq_mul]
    have hcomm_nat : (∑ σ : Equiv.Perm (Fin n),
          ((parkingFunctions n).filter (· ∈ {π : Fin n → Fin n | (π ∘ σ) ∈ E})).card) =
        ∑ π ∈ parkingFunctions n, (n - k).factorial *
          (Finset.univ.filter fun f : Fin k → Fin n ↦
            Function.Injective f ∧ P (fun u ↦ π (f u))).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [← Finset.card_filter]
      have hflt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            π ∈ {y : Fin n → Fin n | (y ∘ σ) ∈ E}) =
          Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            P (fun u ↦ π (σ (Fin.castLE hkn u))) :=
        Finset.filter_congr fun _ _ ↦ Iff.rfl
      rw [hflt, card_perm_filter_castLE_eq hkn (fun f ↦ P (fun u ↦ π (f u))), Finset.card_filter]
    have hcomm : (∑ σ : Equiv.Perm (Fin n),
          (((parkingFunctions n).filter (· ∈ {π : Fin n → Fin n | (π ∘ σ) ∈ E})).card : ℝ)) =
        ∑ π ∈ parkingFunctions n, ((n - k).factorial : ℝ) *
          ((Finset.univ.filter fun f : Fin k → Fin n ↦
            Function.Injective f ∧ P (fun u ↦ π (f u))).card : ℝ) := by
      exact_mod_cast hcomm_nat
    rw [hcomm, ← Finset.mul_sum]
    ring
  rw [hsum_card] at hsum_prob
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc (parkingLaw n).real E
      = ((n.factorial : ℝ) * (parkingLaw n).real E) / (n.factorial : ℝ) := by
          field_simp [hn_ne]
    _ = ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
          ∫ π, ((Finset.univ.filter fun f : Fin k → Fin n ↦
            Function.Injective f ∧ P (fun u ↦ π (f u))).card : ℝ) ∂(parkingLaw n) := by
          rw [hsum_prob]; ring

private lemma card_injective_comp_eq_prod_univ {n k : ℕ} (π : Fin n → Fin n) (i : Fin k → Fin n) :
    (Finset.univ.filter fun f : Fin k → Fin n ↦
        Function.Injective f ∧ ∀ u : Fin k, π (f u) = i u).card =
      ∏ s : Fin n,
        (occupationCount π s).descFactorial
          (Finset.univ.filter fun u : Fin k ↦ i u = s).card := by
  induction k with
  | zero =>
    have huniv : (Finset.univ.filter fun f : Fin 0 → Fin n ↦
        Function.Injective f ∧ ∀ u : Fin 0, π (f u) = i u) = Finset.univ :=
      Finset.filter_true_of_mem fun f _ ↦ ⟨fun a ↦ Fin.elim0 a, fun u ↦ Fin.elim0 u⟩
    rw [huniv]
    simp
  | succ k ih =>
    let i' : Fin k → Fin n := fun u ↦ i u.castSucc
    let s₀ : Fin n := i (Fin.last k)
    let T := Finset.univ.filter fun f : Fin (k + 1) → Fin n ↦
      Function.Injective f ∧ ∀ u : Fin (k + 1), π (f u) = i u
    let T' := Finset.univ.filter fun g : Fin k → Fin n ↦
      Function.Injective g ∧ ∀ u : Fin k, π (g u) = i' u
    let proj : (Fin (k + 1) → Fin n) → (Fin k → Fin n) := fun f u ↦ f u.castSucc
    have hmaps : ∀ f ∈ T, proj f ∈ T' := fun f hf ↦ by
      have hf' := (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hf'.1.comp (Fin.castSucc_injective k), fun u ↦ hf'.2 u.castSucc⟩
    have hfib : ∀ g ∈ T', (T.filter fun f ↦ proj f = g).card =
        occupationCount π s₀ - (Finset.univ.filter fun u : Fin k ↦ i' u = s₀).card := by
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      let U := Finset.univ.filter fun v : Fin n ↦ π v = s₀
      let V := (Finset.univ.filter fun u : Fin k ↦ i' u = s₀).image g
      have hsub : V ⊆ U := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hg'.2 u).trans (Finset.mem_filter.mp hu).2⟩
      have hcard_diff : (U \ V).card =
          occupationCount π s₀ - (Finset.univ.filter fun u : Fin k ↦ i' u = s₀).card := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hg'.1,
          occupationCount_apply]
      rw [← hcard_diff]
      refine Finset.card_bij (fun f _ ↦ f (Fin.last k)) ?_ ?_ ?_
      · intro f hf
        have hfT := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfp : proj f = g := (Finset.mem_filter.mp hf).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hfT.2 (Fin.last k)⟩, fun hv ↦ ?_⟩
        rcases Finset.mem_image.mp hv with ⟨u, _, hu⟩
        have heq : f u.castSucc = f (Fin.last k) := (congrFun hfp u).trans hu
        exact Fin.castSucc_ne_last u (hfT.1 heq)
      · intro f₁ hf₁ f₂ hf₂ hlast
        have hp₁ : proj f₁ = g := (Finset.mem_filter.mp hf₁).2
        have hp₂ : proj f₂ = g := (Finset.mem_filter.mp hf₂).2
        funext u
        rcases Fin.eq_castSucc_or_eq_last u with ⟨u', rfl⟩ | rfl
        · exact (congrFun hp₁ u').trans (congrFun hp₂ u').symm
        · exact hlast
      · intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvV⟩
        refine ⟨Fin.lastCases v g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ?_, ?_⟩, funext fun u ↦ Fin.lastCases_castSucc u⟩, Fin.lastCases_last⟩
        · intro u₁ u₂ hu
          rcases Fin.eq_castSucc_or_eq_last u₁ with ⟨u₁', rfl⟩ | rfl <;>
            rcases Fin.eq_castSucc_or_eq_last u₂ with ⟨u₂', rfl⟩ | rfl
          · exact congrArg Fin.castSucc (hg'.1 (by simpa using hu))
          · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hu
            have hi' : i' u₁' = s₀ := (hg'.2 u₁').symm.trans (hu ▸ (Finset.mem_filter.mp hvU).2)
            exact absurd (Finset.mem_image.mpr ⟨u₁', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩,
              hu⟩) hvV
          · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hu
            have hi' : i' u₂' = s₀ :=
              (hg'.2 u₂').symm.trans (hu.symm ▸ (Finset.mem_filter.mp hvU).2)
            exact absurd (Finset.mem_image.mpr ⟨u₂', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩,
              hu.symm⟩) hvV
          · rfl
        · intro u
          rcases Fin.eq_castSucc_or_eq_last u with ⟨u', rfl⟩ | rfl
          · simpa only [Fin.lastCases_castSucc] using hg'.2 u'
          · simpa only [Fin.lastCases_last] using (Finset.mem_filter.mp hvU).2
    have hcard_T : T.card = T'.card *
        (occupationCount π s₀ - (Finset.univ.filter fun u : Fin k ↦ i' u = s₀).card) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
        Finset.sum_const, smul_eq_mul]
    have hcnt : ∀ s : Fin n,
        (Finset.univ.filter fun u : Fin (k + 1) ↦ i u = s).card =
          (Finset.univ.filter fun u : Fin k ↦ i' u = s).card + (if s = s₀ then 1 else 0) := by
      intro s
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      dsimp only [i', s₀]
      by_cases hs : s = i (Fin.last k) <;> simp [hs, eq_comm]
    change T.card = _
    rw [hcard_T, ih i']
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun s ↦ (occupationCount π s).descFactorial
          (Finset.univ.filter fun u : Fin (k + 1) ↦ i u = s).card) (Finset.mem_univ s₀)]
    have herase : ∏ s ∈ Finset.univ.erase s₀,
        (occupationCount π s).descFactorial
          (Finset.univ.filter fun u : Fin (k + 1) ↦ i u = s).card =
        ∏ s ∈ Finset.univ.erase s₀,
          (occupationCount π s).descFactorial
            (Finset.univ.filter fun u : Fin k ↦ i' u = s).card :=
      Finset.prod_congr rfl fun s hs ↦ by
        rw [hcnt s, ite_eq_right (Finset.ne_of_mem_erase hs), add_zero]
    rw [herase, hcnt s₀, ite_eq_left rfl, Nat.descFactorial_succ]
    ring

private lemma prod_image_descFactorial_eq_prod_univ {n k : ℕ} (c : Fin n → ℕ) (i : Fin k → Fin n) :
    ∏ s ∈ Finset.univ.image i,
        (c s).descFactorial (Finset.univ.filter fun u : Fin k ↦ i u = s).card =
      ∏ s : Fin n,
        (c s).descFactorial (Finset.univ.filter fun u : Fin k ↦ i u = s).card :=
  Finset.prod_subset (Finset.subset_univ _) fun s _ hs ↦ by
    have hemp : (Finset.univ.filter fun u : Fin k ↦ i u = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hu
      exact hs (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
    rw [hemp, Finset.card_empty, Nat.descFactorial_zero]

/-- **Conditioned random walk reformulation of the uniform parking prefix law**: for any `k ≤ n`,
target tuple `i : Fin k → Fin n`, and `n + 1` i.i.d. `Poisson(1)` random variables `X`, the
probability under `parkingLaw n` that the first `k` coordinates equal `i` is `(n - k)! / n!` times
the expectation under `P[| excursionEvent X]` of the product of falling factorials `(X_s)_{m_s}`
over the distinct values `s ∈ Finset.univ.image i` with multiplicities
`m_s = #{u : i u = s}`. -/
theorem parkingLaw_real_forall_castLE_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k ≤ n) (i : Fin k → Fin n) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, π (Fin.castLE hkn u) = i u} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, ∏ s ∈ Finset.univ.image i,
          ((X s.castSucc ω).descFactorial
            (Finset.univ.filter fun u : Fin k ↦ i u = s).card : ℝ)
          ∂(P[| excursionEvent X]) := by
  classical
  rw [parkingLaw_real_castLE_eq_integral_card_injective hkn (fun f ↦ ∀ u : Fin k, f u = i u)]
  congr 1
  have hcard : ∀ π : Fin n → Fin n,
      ((Finset.univ.filter fun f : Fin k → Fin n ↦
          Function.Injective f ∧ ∀ u : Fin k, π (f u) = i u).card : ℝ) =
        ∏ s ∈ Finset.univ.image i,
          ((occupationCount π s).descFactorial
            (Finset.univ.filter fun u : Fin k ↦ i u = s).card : ℝ) := fun π ↦ by
    rw [card_injective_comp_eq_prod_univ π i, ← prod_image_descFactorial_eq_prod_univ]
    push_cast
    rfl
  simp_rw [hcard]
  exact integral_occupationCount_parkingLaw_eq_cond_poisson hindep hlaw
    (fun c ↦ ∏ s ∈ Finset.univ.image i,
      ((c s).descFactorial (Finset.univ.filter fun u : Fin k ↦ i u = s).card : ℝ))

/-- Full-`Fin n` product form of `Papers.arxiv_2108_08661.parkingLaw_real_forall_castLE_eq`
(factors outside `Finset.univ.image i` have multiplicity `0` and falling factorial `1`). -/
theorem parkingLaw_real_forall_castLE_eq_prod_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k ≤ n) (i : Fin k → Fin n) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, π (Fin.castLE hkn u) = i u} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, ∏ s : Fin n,
          ((X s.castSucc ω).descFactorial
            (Finset.univ.filter fun u : Fin k ↦ i u = s).card : ℝ)
          ∂(P[| excursionEvent X]) := by
  rw [parkingLaw_real_forall_castLE_eq hkn i hindep hlaw]
  congr 2
  funext ω
  exact_mod_cast prod_image_descFactorial_eq_prod_univ (fun s ↦ X s.castSucc ω) i

/-- **Distinct-indices specialization of `parkingLaw_real_forall_castLE_eq`**: when
`i : Fin k → Fin n` is injective, every multiplicity equals `1` and the falling-factorial product
simplifies to `∏ u : Fin k, (X (i u).castSucc ω : ℝ)`. -/
theorem parkingLaw_real_forall_castLE_eq_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (hkn : k ≤ n) {i : Fin k → Fin n} (hi : Function.Injective i)
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, π (Fin.castLE hkn u) = i u} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, (∏ u : Fin k, (X (i u).castSucc ω : ℝ)) ∂(P[| excursionEvent X]) := by
  rw [parkingLaw_real_forall_castLE_eq hkn i hindep hlaw]
  congr 2
  funext ω
  rw [Finset.prod_image (fun u₁ _ u₂ _ h ↦ hi h)]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hflt : (Finset.univ.filter fun v : Fin k ↦ i v = i u) = {u} := by
    ext v
    simp [hi.eq_iff]
  rw [hflt, Finset.card_singleton, Nat.descFactorial_one]

/-- **Cumulative empirical CDF product identity**: for any `n, k : ℕ`, threshold tuple
`i : Fin k → Fin n`, and `n + 1` i.i.d. `Poisson(1)` random variables `X`, the expected product of
the empirical proportions `empiricalCountProp π (Set.Iic (i u))` under `parkingLaw n` equals
`(n : ℝ)⁻¹ ^ k` times the conditioned excursion expectation of `∏ u, ∑_{s ≤ i u} X_{s.castSucc}`. -/
theorem integral_prod_empiricalCountProp_parkingLaw_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (i : Fin k → Fin n) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    ∫ π, (∏ u : Fin k, empiricalCountProp π (Set.Iic (i u))) ∂(parkingLaw n) =
      (n : ℝ)⁻¹ ^ k *
        ∫ ω, (∏ u : Fin k, ∑ s ≤ i u, (X s.castSucc ω : ℝ)) ∂(P[| excursionEvent X]) := by
  have hcard_le : ∀ (π : Fin n → Fin n) (j : Fin n),
      (Finset.univ.filter fun v : Fin n ↦ π v ∈ Set.Iic j).card =
        ∑ s ≤ j, occupationCount π s := fun π j ↦ by
    simp only [Set.mem_Iic, occupationCount_apply]
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ ⟨π v, hv, rfl⟩, fun ⟨s, hs, hv⟩ ↦ hv ▸ hs⟩
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hpt : ∀ π : Fin n → Fin n,
      (∏ u : Fin k, empiricalCountProp π (Set.Iic (i u))) =
        (n : ℝ)⁻¹ ^ k * ∏ u : Fin k, ∑ s ≤ i u, (occupationCount π s : ℝ) := fun π ↦ by
    have hterm : ∀ u : Fin k,
        empiricalCountProp π (Set.Iic (i u)) =
          (n : ℝ)⁻¹ * ∑ s ≤ i u, (occupationCount π s : ℝ) := fun u ↦ by
      rw [empiricalCountProp_def, hcard_le π (i u), Nat.cast_sum, div_eq_inv_mul]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  exact integral_occupationCount_parkingLaw_eq_cond_poisson hindep hlaw
    (fun c ↦ ∏ u : Fin k, ∑ s ≤ i u, (c s : ℝ))

/-- Centered-walk form of
`Papers.arxiv_2108_08661.integral_prod_empiricalCountProp_parkingLaw_eq`: replaces
`∑_{s ≤ i u} X_{s.castSucc}` by `S_{(i u).1 + 1} + ((i u).1 + 1)`, matching the formula
`E[F_n(i_1) ⋯ F_n(i_k)] = n^{-k} E_n[(S_{i_1} + i_1) ⋯ (S_{i_k} + i_k)]`. -/
theorem integral_prod_empiricalCountProp_parkingLaw_eq_walkPrefixSum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n k : ℕ} (i : Fin k → Fin n) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    ∫ π, (∏ u : Fin k, empiricalCountProp π (Set.Iic (i u))) ∂(parkingLaw n) =
      (n : ℝ)⁻¹ ^ k *
        ∫ ω, (∏ u : Fin k,
          ((walkPrefixSum (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) ((i u).1 + 1) : ℝ) +
            ((i u).1 + 1 : ℝ)))
          ∂(P[| excursionEvent X]) := by
  rw [integral_prod_empiricalCountProp_parkingLaw_eq i hindep hlaw]
  congr 2
  funext ω
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hw := walkPrefixSum_centered_add_eq_sum_Iic (fun r ↦ X r ω) (i u)
  have hwR : (walkPrefixSum (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) ((i u).1 + 1) : ℝ) +
      ((i u).1 + 1 : ℝ) = ∑ s ≤ i u, (X s.castSucc ω : ℝ) := by
    exact_mod_cast hw
  exact hwR.symm

/-- `1`-indexed cutoff version of the empirical CDF product identity: for any cutoffs
`m : Fin k → ℕ` with `∀ u, m u ≤ n`, the expected product of
`empiricalCountProp π {x : Fin n | x.1 < m u}` under `parkingLaw n` equals `(n : ℝ)⁻¹ ^ k` times
`E_n[∏ u, (S_{m u} + m u)]`. -/
theorem integral_prod_empiricalCountProp_lt_parkingLaw_eq_walkPrefixSum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n k : ℕ} {m : Fin k → ℕ} (hm : ∀ u, m u ≤ n)
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    ∫ π, (∏ u : Fin k, empiricalCountProp π {x : Fin n | x.1 < m u}) ∂(parkingLaw n) =
      (n : ℝ)⁻¹ ^ k *
        ∫ ω, (∏ u : Fin k,
          ((walkPrefixSum (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) (m u) : ℝ) + (m u : ℝ)))
          ∂(P[| excursionEvent X]) := by
  have hcard_lt : ∀ (π : Fin n → Fin n) (t : ℕ),
      (Finset.univ.filter fun v : Fin n ↦ (π v).1 < t).card =
        ∑ s : Fin n with s.1 < t, occupationCount π s := fun π t ↦ by
    simp only [occupationCount_apply]
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ ⟨π v, hv, rfl⟩, fun ⟨s, hs, hv⟩ ↦ hv ▸ hs⟩
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hpt : ∀ π : Fin n → Fin n,
      (∏ u : Fin k, empiricalCountProp π {x : Fin n | x.1 < m u}) =
        (n : ℝ)⁻¹ ^ k * ∏ u : Fin k, ∑ s : Fin n with s.1 < m u, (occupationCount π s : ℝ) := by
    intro π
    have hterm : ∀ u : Fin k,
        empiricalCountProp π {x : Fin n | x.1 < m u} =
          (n : ℝ)⁻¹ * ∑ s : Fin n with s.1 < m u, (occupationCount π s : ℝ) := fun u ↦ by
      classical
      rw [empiricalCountProp_def]
      simp only [Set.mem_ofPred_eq]
      rw [hcard_lt π (m u), Nat.cast_sum, div_eq_inv_mul]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_occupationCount_parkingLaw_eq_cond_poisson hindep hlaw
      (fun c ↦ ∏ u : Fin k, ∑ s : Fin n with s.1 < m u, (c s : ℝ))]
  congr 2
  funext ω
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hmu : m u ≤ n + 1 := (hm u).trans (Nat.le_succ n)
  have hw := walkPrefixSum_centered_add_eq_sum_lt hmu (fun r ↦ X r ω)
  have hcast : (∑ r : Fin (n + 1) with r.1 < m u, (X r ω : ℤ)) =
      ∑ s : Fin n with s.1 < m u, (X s.castSucc ω : ℤ) := by
    symm
    refine Finset.sum_bij (fun s _ ↦ s.castSucc)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : r.1 < m u := (Finset.mem_filter.mp hr).2
    have hne : r ≠ Fin.last n := fun h ↦ by subst h; simp at hlt; linarith [hm u]
    have hval : (r.castPred hne).1 = r.1 := by simp
    exact ⟨r.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm ▸ hlt⟩,
      Fin.castSucc_castPred r hne⟩
  rw [hcast] at hw
  exact_mod_cast hw.symm

private lemma prod_sub_val_eq_descFactorial (a k : ℕ) :
    ∏ u : Fin k, (a - u.1) = a.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.descFactorial_succ, mul_comm]

/-- **General prefix finset-membership identity**: for any `k ≤ n` and target slot finset
`B : Finset (Fin n)`, the probability under `parkingLaw n` that the first `k` parking coordinates
lie in `B` equals `(n - k)! / n!` times the conditioned excursion expectation of the `k`-th falling
factorial `(∑_{j ∈ B} X_{j.castSucc})_k`. -/
theorem parkingLaw_real_forall_mem_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k ≤ n) (B : Finset (Fin n)) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, π (Fin.castLE hkn u) ∈ B} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, ((∑ j ∈ B, X j.castSucc ω).descFactorial k : ℝ) ∂(P[| excursionEvent X]) := by
  classical
  rw [parkingLaw_real_castLE_eq_integral_card_injective hkn (fun f ↦ ∀ u : Fin k, f u ∈ B)]
  congr 1
  have hpt : ∀ π : Fin n → Fin n,
      ((Finset.univ.filter fun f : Fin k → Fin n ↦
          Function.Injective f ∧ ∀ u : Fin k, π (f u) ∈ B).card : ℝ) =
        ((∑ j ∈ B, occupationCount π j).descFactorial k : ℝ) := fun π ↦ by
    let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ π v ∈ B
    have hflt : (Finset.univ.filter fun f : Fin k → Fin n ↦
          Function.Injective f ∧ ∀ u : Fin k, π (f u) ∈ B) =
        Finset.univ.filter fun f : Fin k → Fin n ↦
          Function.Injective f ∧ ∀ u : Fin k, f u ∈ (fun _ : Fin k ↦ A) u := by
      ext f
      simp [A]
    have hcard_A : A.card = ∑ j ∈ B, occupationCount π j := by
      simp only [A, occupationCount_apply]
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hv ↦ ⟨π v, hv, rfl⟩, fun ⟨j, hj, hv⟩ ↦ hv ▸ hj⟩
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    rw [hflt, card_filter_injective_forall_mem monotone_const, prod_sub_val_eq_descFactorial,
      hcard_A]
  simp_rw [hpt]
  exact integral_occupationCount_parkingLaw_eq_cond_poisson hindep hlaw
    (fun c ↦ ((∑ j ∈ B, c j).descFactorial k : ℝ))

/-- **Prefix tail-count identity**: for any `k ≤ n` and cutoff `m : ℕ` (modeling `n - a` in
`1`-indexed coordinates where `π_n(u) ≤ m` corresponds to `(π u).1 < m`), the joint upper-bound
probability under `parkingLaw n` equals `(n - k)! / n!` times the conditioned excursion expectation
of `(∑_{j < m} X_{j.castSucc})_k`. -/
theorem parkingLaw_real_forall_val_lt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k ≤ n) (m : ℕ) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 < m} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, ((∑ j : Fin n with j.1 < m, X j.castSucc ω).descFactorial k : ℝ)
          ∂(P[| excursionEvent X]) := by
  have hev : {π : Fin n → Fin n | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 < m} =
      {π : Fin n → Fin n | ∀ u : Fin k,
        π (Fin.castLE hkn u) ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m)} := by
    ext π
    simp
  rw [hev]
  exact parkingLaw_real_forall_mem_eq hkn (Finset.univ.filter fun j : Fin n ↦ j.1 < m) hindep hlaw

/-- Centered-walk form of `Papers.arxiv_2108_08661.parkingLaw_real_forall_val_lt_eq` for
`m ≤ n` (such as `m = n - a`): expresses `(∑_{j < m} X_{j.castSucc})_k` as
`((S_m + m).toNat)_k`. -/
theorem parkingLaw_real_forall_val_lt_eq_walkPrefixSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k m : ℕ} (hkn : k ≤ n) (hm : m ≤ n) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 < m} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, (((walkPrefixSum (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) m + (m : ℤ)).toNat
          ).descFactorial k : ℝ) ∂(P[| excursionEvent X]) := by
  rw [parkingLaw_real_forall_val_lt_eq hkn m hindep hlaw]
  congr 2
  funext ω
  have hw := walkPrefixSum_centered_add_eq_sum_lt (hm.trans (Nat.le_succ n)) (fun r ↦ X r ω)
  have hcast : (∑ r : Fin (n + 1) with r.1 < m, (X r ω : ℤ)) =
      ((∑ j : Fin n with j.1 < m, X j.castSucc ω : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ j.castSucc)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : r.1 < m := (Finset.mem_filter.mp hr).2
    have hne : r ≠ Fin.last n := fun h ↦ by subst h; simp at hlt; omega
    have hval : (r.castPred hne).1 = r.1 := by simp
    exact ⟨r.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm ▸ hlt⟩,
      Fin.castSucc_castPred r hne⟩
  rw [hcast] at hw
  rw [hw, Int.toNat_natCast]

/-- `0`-indexed `Fin n` threshold version of `parkingLaw_real_forall_mem_eq`: for `j₀ : Fin n`,
the joint event `∀ u, π (Fin.castLE hkn u) ≤ j₀` has probability `(n - k)! / n!` times the
conditioned excursion expectation of `(∑_{j ≤ j₀} X_{j.castSucc})_k`. -/
theorem parkingLaw_real_forall_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hkn : k ≤ n) (j₀ : Fin n) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (poissonMeasure 1) P) :
    (parkingLaw n).real {π | ∀ u : Fin k, π (Fin.castLE hkn u) ≤ j₀} =
      ((n - k).factorial : ℝ) / (n.factorial : ℝ) *
        ∫ ω, ((∑ j ≤ j₀, X j.castSucc ω).descFactorial k : ℝ) ∂(P[| excursionEvent X]) := by
  have hev : {π : Fin n → Fin n | ∀ u : Fin k, π (Fin.castLE hkn u) ≤ j₀} =
      {π : Fin n → Fin n | ∀ u : Fin k, π (Fin.castLE hkn u) ∈ Finset.Iic j₀} := by
    ext π
    simp
  rw [hev]
  exact parkingLaw_real_forall_mem_eq hkn (Finset.Iic j₀) hindep hlaw

/-- `1`-indexed to `0`-indexed equality bridge for `Papers.arxiv_2108_08661.parkingLaw n`: for
`1 ≤ m u ≤ n`, `(π (Fin.castLE hkn u)).1 + 1 = m u` coincides with
`π (Fin.castLE hkn u) = ⟨m u - 1, _⟩`. -/
theorem parkingLaw_real_forall_add_one_eq {n k : ℕ} (hkn : k ≤ n) {m : Fin k → ℕ}
    (hm1 : ∀ u, 1 ≤ m u) (hmn : ∀ u, m u ≤ n) :
    (parkingLaw n).real {π | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 + 1 = m u} =
      (parkingLaw n).real {π | ∀ u : Fin k,
        π (Fin.castLE hkn u) = ⟨m u - 1, Nat.sub_one_lt_of_le (hm1 u) (hmn u)⟩} := by
  congr 1
  ext π
  refine forall_congr' fun u ↦ ?_
  rw [Fin.ext_iff]
  dsimp only
  have h1 := hm1 u
  omega

/-- `1`-indexed to `0`-indexed upper-bound bridge for `Papers.arxiv_2108_08661.parkingLaw n`: for
any `m : Fin k → ℕ`, `(π (Fin.castLE hkn u)).1 + 1 ≤ m u` coincides with
`(π (Fin.castLE hkn u)).1 < m u`. -/
theorem parkingLaw_real_forall_add_one_le_eq_lt {n k : ℕ} (hkn : k ≤ n) (m : Fin k → ℕ) :
    (parkingLaw n).real {π | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 + 1 ≤ m u} =
      (parkingLaw n).real {π | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 < m u} :=
  rfl

/-- `1`-indexed to `0`-indexed `Fin n` upper-bound bridge for
`Papers.arxiv_2108_08661.parkingLaw n`: when `1 ≤ m u ≤ n`,
`(π (Fin.castLE hkn u)).1 + 1 ≤ m u` coincides with `π (Fin.castLE hkn u) ≤ ⟨m u - 1, _⟩`. -/
theorem parkingLaw_real_forall_add_one_le_eq {n k : ℕ} (hkn : k ≤ n) {m : Fin k → ℕ}
    (hm1 : ∀ u, 1 ≤ m u) (hmn : ∀ u, m u ≤ n) :
    (parkingLaw n).real {π | ∀ u : Fin k, (π (Fin.castLE hkn u)).1 + 1 ≤ m u} =
      (parkingLaw n).real {π | ∀ u : Fin k,
        π (Fin.castLE hkn u) ≤ ⟨m u - 1, Nat.sub_one_lt_of_le (hm1 u) (hmn u)⟩} := by
  congr 1
  ext π
  refine forall_congr' fun u ↦ ?_
  rw [Fin.le_def]
  dsimp only
  have h1 := hm1 u
  omega

/-- `1`-indexed to `0`-indexed empirical CDF bridge: for `1 ≤ m ≤ n`, the empirical proportion of
coordinates with `x.1 + 1 ≤ m` coincides with `empiricalCountProp π (Set.Iic ⟨m - 1, _⟩)`. -/
theorem empiricalCountProp_setOf_add_one_le_eq_Iic {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (π : Fin n → Fin n) :
    empiricalCountProp π {x : Fin n | x.1 + 1 ≤ m} =
      empiricalCountProp π (Set.Iic ⟨m - 1, Nat.sub_one_lt_of_le hm1 hmn⟩) := by
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Iic, Fin.le_def]
  omega

/-- Concrete `[Nontrivial]` verification of `parkingLaw_real_forall_castLE_eq` at `n = 2` on the
canonical `Poisson(1)` product space `(Fin 3 → ℕ, Measure.pi _)`:
* `P(π(0) = 0) = 2 / 3 = (1! / 2!) * E_2[X_0]`,
* `P(π(0) = 1) = 1 / 3 = (1! / 2!) * E_2[X_1]`,
* `P(π(0) = 0, π(1) = 0) = 1 / 3 = (0! / 2!) * E_2[(X_0)_2]` (testing repeated multiplicity
  `m_0 = 2`). -/
theorem parkingLaw_reformulating_witness_fin2 :
    let P : Measure (Fin 3 → ℕ) := Measure.pi fun _ : Fin 3 ↦ poissonMeasure 1
    let X : Fin 3 → (Fin 3 → ℕ) → ℕ := fun j ω ↦ ω j
    Nontrivial (Fin 2 → Fin 2) ∧ Nontrivial (Fin 3 → ℕ) ∧
      (parkingLaw 2).real
          {π | ∀ u : Fin 1, π (Fin.castLE (by decide) u) = (![0] : Fin 1 → Fin 2) u} = 2 / 3 ∧
      (1 / 2 : ℝ) * ∫ ω, (X 0 ω : ℝ) ∂(P[| excursionEvent X]) = 2 / 3 ∧
      (parkingLaw 2).real
          {π | ∀ u : Fin 1, π (Fin.castLE (by decide) u) = (![1] : Fin 1 → Fin 2) u} = 1 / 3 ∧
      (1 / 2 : ℝ) * ∫ ω, (X 1 ω : ℝ) ∂(P[| excursionEvent X]) = 1 / 3 ∧
      (parkingLaw 2).real
          {π | ∀ u : Fin 2, π (Fin.castLE le_rfl u) = (![0, 0] : Fin 2 → Fin 2) u} = 1 / 3 ∧
      (1 / 2 : ℝ) * ∫ ω, ((X 0 ω).descFactorial 2 : ℝ) ∂(P[| excursionEvent X]) = 1 / 3 := by
  let P : Measure (Fin 3 → ℕ) := Measure.pi fun _ : Fin 3 ↦ poissonMeasure 1
  let X : Fin 3 → (Fin 3 → ℕ) → ℕ := fun j ω ↦ ω j
  have hindep := iIndepFun_pi_poissonMeasure 2
  have hlaw := hasLaw_pi_poissonMeasure 2
  let s0 : Set (Fin 2 → Fin 2) :=
    {π | ∀ u : Fin 1, π (Fin.castLE (by decide) u) = (![0] : Fin 1 → Fin 2) u}
  let s1 : Set (Fin 2 → Fin 2) :=
    {π | ∀ u : Fin 1, π (Fin.castLE (by decide) u) = (![1] : Fin 1 → Fin 2) u}
  let s00 : Set (Fin 2 → Fin 2) :=
    {π | ∀ u : Fin 2, π (Fin.castLE le_rfl u) = (![0, 0] : Fin 2 → Fin 2) u}
  have hpf2 : parkingFunctions 2 = {![0, 0], ![0, 1], ![1, 0]} := by
    ext π
    rw [mem_parkingFunctions, isParkingFunction_iff]
    have hπ : π = ![π 0, π 1] := by ext j; fin_cases j <;> rfl
    rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with ha | ha <;>
      rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with hb | hb <;>
      · rw [hπ, ha, hb]; decide
  have hp0 : (parkingLaw 2).real s0 = 2 / 3 := by
    rw [parkingLaw_real_eq_card_filter, hpf2]
    have hcnt : (({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)).filter (· ∈ s0)).card =
        2 := by decide
    rw [hcnt]
    norm_num
  have hp1 : (parkingLaw 2).real s1 = 1 / 3 := by
    rw [parkingLaw_real_eq_card_filter, hpf2]
    have hcnt : (({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)).filter (· ∈ s1)).card =
        1 := by decide
    rw [hcnt]
    norm_num
  have hp00 : (parkingLaw 2).real s00 = 1 / 3 := by
    rw [parkingLaw_real_eq_card_filter, hpf2]
    have hcnt : (({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)).filter (· ∈ s00)).card =
        1 := by decide
    rw [hcnt]
    norm_num
  have hi0 : Function.Injective (![0] : Fin 1 → Fin 2) := fun _ _ _ ↦ Subsingleton.elim _ _
  have hi1 : Function.Injective (![1] : Fin 1 → Fin 2) := fun _ _ _ ↦ Subsingleton.elim _ _
  have he0 := parkingLaw_real_forall_castLE_eq_of_injective (by decide : 1 ≤ 2) hi0 hindep hlaw
  have he1 := parkingLaw_real_forall_castLE_eq_of_injective (by decide : 1 ≤ 2) hi1 hindep hlaw
  have he00 := parkingLaw_real_forall_castLE_eq (le_rfl : 2 ≤ 2) (![0, 0] : Fin 2 → Fin 2)
    hindep hlaw
  have himg00 : Finset.univ.image (![0, 0] : Fin 2 → Fin 2) = {0} := by decide
  have hflt00 : (Finset.univ.filter fun u : Fin 2 ↦ (![0, 0] : Fin 2 → Fin 2) u = 0).card = 2 := by
    decide
  change (parkingLaw 2).real s0 = _ at he0
  change (parkingLaw 2).real s1 = _ at he1
  change (parkingLaw 2).real s00 = _ at he00
  rw [hp0] at he0
  rw [hp1] at he1
  rw [hp00, himg00] at he00
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at he0 he1
  simp only [Finset.prod_singleton, hflt00] at he00
  have hfac1 : ((2 - 1).factorial : ℝ) / ((2 : ℕ).factorial : ℝ) = 1 / 2 := by norm_num
  have hfac2 : ((2 - 2).factorial : ℝ) / ((2 : ℕ).factorial : ℝ) = 1 / 2 := by norm_num
  rw [hfac1] at he0 he1
  rw [hfac2] at he00
  exact ⟨inferInstance, inferInstance, hp0, he0.symm, hp1, he1.symm, hp00, he00.symm⟩

end ReformulatingProp

end Papers.arxiv_2108_08661
