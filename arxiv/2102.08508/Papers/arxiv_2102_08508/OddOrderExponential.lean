module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.OddSingleCycle

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum

/-!
# Invariant-Subset Cycle Splitting and the Odd-Order Spiro Exponential Formula

This module formalizes invariant-subset cycle gluing/splitting and proves the exponential
generating function identity relating `oddOrderSpiroGF` to `formalExp (oddCyclicSpiroGF)` in
Section 3.3 of Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot
permutations* (`arXiv:2102.08508v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».cycleGluePerm`: permutation gluing along a complementary pair of
  invariant subsets `(S, Sᶜ)` via order-preserving embeddings.
* `Papers.«arxiv-2102.08508».oddOrderSpiroGF`, `Papers.«arxiv-2102.08508».oddCyclicSpiroGF`:
  exponential generating functions of odd-order permutations and single odd-length cycles refined
  by Spiro's statistic $M(\pi)$.
* `Papers.«arxiv-2102.08508».coeff_oddCyclicSpiroGF_eq_eulerianSeq`: Eulerian coefficient formula
  for `oddCyclicSpiroGF`.
* `Papers.«arxiv-2102.08508».oddOrderSpiroGF_eq_formalExp`: cycle exponential formula
  `oddOrderSpiroGF R = formalExp (oddCyclicSpiroGF R)`.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 3.3, lines 708–713):
  exponential formula for odd-order permutations refined by $M(\pi)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm

/-! ### 1. Invariant-subset cycle splitting and `oddOrderSpiroGF = formalExp oddCyclicSpiroGF` -/

private def splitFinEquiv {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) : Fin a ⊕ Fin b ≃ Fin N :=
  ((S.orderIsoOfFin hS).toEquiv.sumCongr
    ((Sᶜ.orderIsoOfFin hSc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
    (Equiv.sumCompl (· ∈ S))

/-- Glue `σ₁ : Perm (Fin a)` on `S` and `σ₂ : Perm (Fin b)` on `Sᶜ` via their order isomorphisms. -/
def cycleGluePerm {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b)
    (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) : Perm (Fin N) :=
  (splitFinEquiv S hS hSc).permCongr (Perm.sumCongr σ₁ σ₂)

/-- Action of `cycleGluePerm` on elements of `S`. -/
theorem cycleGluePerm_apply_left {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b)
    (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) (i : Fin a) :
    cycleGluePerm S hS hSc σ₁ σ₂ (S.orderEmbOfFin hS i) = S.orderEmbOfFin hS (σ₁ i) := by
  have hinl : ∀ k : Fin a, splitFinEquiv S hS hSc (Sum.inl k) = S.orderEmbOfFin hS k :=
    fun k ↦ by simp [splitFinEquiv]
  rw [← hinl i, cycleGluePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Perm.sumCongr_apply, Sum.map_inl, hinl]

/-- Action of `cycleGluePerm` on elements of `Sᶜ`. -/
theorem cycleGluePerm_apply_right {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b)
    (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) (j : Fin b) :
    cycleGluePerm S hS hSc σ₁ σ₂ (Sᶜ.orderEmbOfFin hSc j) = Sᶜ.orderEmbOfFin hSc (σ₂ j) := by
  have hinr : ∀ k : Fin b, splitFinEquiv S hS hSc (Sum.inr k) = Sᶜ.orderEmbOfFin hSc k :=
    fun k ↦ by simp [splitFinEquiv]
  rw [← hinr j, cycleGluePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Perm.sumCongr_apply, Sum.map_inr, hinr]

private lemma semiconj_pow_orderEmb {N m : ℕ} {σ : Perm (Fin N)} {τ : Perm (Fin m)}
    {e : Fin m ↪o Fin N} (he : ∀ i, σ (e i) = e (τ i)) (k : ℕ) (i : Fin m) :
    (σ ^ k) (e i) = e ((τ ^ k) i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, he, pow_succ', Perm.mul_apply]

private lemma orbitFinset_semiconj_orderEmb {N m : ℕ} {σ : Perm (Fin N)} {τ : Perm (Fin m)}
    {e : Fin m ↪o Fin N} (he : ∀ i, σ (e i) = e (τ i)) (i : Fin m) :
    orbitFinset σ (e i) = (orbitFinset τ i).map e.toEmbedding := by
  ext y
  simp only [mem_orbitFinset_iff, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  refine ⟨fun hsc ↦ ?_, fun ⟨i', hsc, hi'⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    rw [semiconj_pow_orderEmb he]
    exact ⟨(τ ^ k) i, ⟨k, by simp⟩, rfl⟩
  · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, semiconj_pow_orderEmb he, hi']⟩

private lemma card_filter_semiconj_orderEmb {N m : ℕ} {σ : Perm (Fin N)} {τ : Perm (Fin m)}
    {e : Fin m ↪o Fin N} (he : ∀ i, σ (e i) = e (τ i)) (c : Finset (Fin m)) :
    orbitDescentCount σ (c.map e.toEmbedding) = orbitDescentCount τ c ∧
      orbitAscentCount σ (c.map e.toEmbedding) = orbitAscentCount τ c := by
  refine ⟨?_, ?_⟩
  · rw [orbitDescentCount_def, orbitDescentCount_def, ← Finset.card_map e.toEmbedding]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨i, ⟨hi, e.lt_iff_lt.mp (he i ▸ h)⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, he i ▸ e.lt_iff_lt.mpr h⟩
  · rw [orbitAscentCount_def, orbitAscentCount_def, ← Finset.card_map e.toEmbedding]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨i, ⟨hi, e.lt_iff_lt.mp (he i ▸ h)⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, he i ▸ e.lt_iff_lt.mpr h⟩

/-- `cycleGluePerm` is jointly injective in both factor permutations. -/
theorem cycleGluePerm_injective {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) : Function.Injective2 (cycleGluePerm S hS hSc) := by
  intro σ₁ σ₂ τ₁ τ₂ h
  refine ⟨Perm.ext fun i ↦ (S.orderEmbOfFin hS).injective ?_,
    Perm.ext fun j ↦ (Sᶜ.orderEmbOfFin hSc).injective ?_⟩
  · simpa [cycleGluePerm_apply_left] using
      congr_arg (fun ρ : Perm (Fin N) ↦ ρ (S.orderEmbOfFin hS i)) h
  · simpa [cycleGluePerm_apply_right] using
      congr_arg (fun ρ : Perm (Fin N) ↦ ρ (Sᶜ.orderEmbOfFin hSc j)) h

/-- Any permutation leaving `S` invariant decomposes as `cycleGluePerm`. -/
theorem exists_cycleGluePerm_eq {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) {σ : Perm (Fin N)} (hinv : ∀ x, σ x ∈ S ↔ x ∈ S) :
    ∃ (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)), cycleGluePerm S hS hSc σ₁ σ₂ = σ := by
  let eL : Fin a ≃ {x // x ∈ S} := (S.orderIsoOfFin hS).toEquiv
  let eR : Fin b ≃ {x // x ∉ S} :=
    (Sᶜ.orderIsoOfFin hSc).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  refine ⟨eL.symm.permCongr (σ.subtypePerm hinv),
    eR.symm.permCongr (σ.subtypePerm fun x ↦ not_iff_not.mpr (hinv x)), Perm.ext fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · let i : Fin a := eL.symm ⟨x, hx⟩
    have hi : S.orderEmbOfFin hS i = x := congr_arg Subtype.val (eL.apply_symm_apply ⟨x, hx⟩)
    rw [← hi, cycleGluePerm_apply_left]
    have hv := congr_arg Subtype.val (eL.apply_symm_apply ((σ.subtypePerm hinv) (eL i)))
    exact hv
  · have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr hx
    let j : Fin b := (Sᶜ.orderIsoOfFin hSc).symm ⟨x, hxc⟩
    have hj : Sᶜ.orderEmbOfFin hSc j = x :=
      congr_arg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨x, hxc⟩)
    rw [← hj, cycleGluePerm_apply_right]
    have hv := congr_arg Subtype.val
      (eR.apply_symm_apply ((σ.subtypePerm fun y ↦ not_iff_not.mpr (hinv y)) (eR j)))
    exact hv

/-- Cycle orbits of `cycleGluePerm` are the mapped cycle orbits of its factors. -/
theorem orbitSet_cycleGluePerm {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) :
    orbitSet (cycleGluePerm S hS hSc σ₁ σ₂) =
      (orbitSet σ₁).image (fun c ↦ c.map (S.orderEmbOfFin hS).toEmbedding) ∪
        (orbitSet σ₂).image (fun c ↦ c.map (Sᶜ.orderEmbOfFin hSc).toEmbedding) := by
  have hL := orbitFinset_semiconj_orderEmb (cycleGluePerm_apply_left S hS hSc σ₁ σ₂)
  have hR := orbitFinset_semiconj_orderEmb (cycleGluePerm_apply_right S hS hSc σ₁ σ₂)
  ext c; simp only [mem_orbitSet_iff, Finset.mem_union, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · let i : Fin a := (S.orderIsoOfFin hS).symm ⟨x, hx⟩
      have hi : S.orderEmbOfFin hS i = x :=
        congr_arg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hx⟩)
      exact Or.inl ⟨orbitFinset σ₁ i, ⟨i, rfl⟩, by rw [← hi, hL]⟩
    · have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr hx
      let j : Fin b := (Sᶜ.orderIsoOfFin hSc).symm ⟨x, hxc⟩
      have hj : Sᶜ.orderEmbOfFin hSc j = x :=
        congr_arg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨x, hxc⟩)
      exact Or.inr ⟨orbitFinset σ₂ j, ⟨j, rfl⟩, by rw [← hj, hR]⟩
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨S.orderEmbOfFin hS i, hL i⟩
    · exact ⟨Sᶜ.orderEmbOfFin hSc j, hR j⟩

/-- Additivity of `spiroStat` across `cycleGluePerm`. -/
theorem spiroStat_cycleGluePerm {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) :
    spiroStat (cycleGluePerm S hS hSc σ₁ σ₂) = spiroStat σ₁ + spiroStat σ₂ := by
  have hdisj : _root_.Disjoint
      ((orbitSet σ₁).image fun c ↦ c.map (S.orderEmbOfFin hS).toEmbedding)
      ((orbitSet σ₂).image fun c ↦ c.map (Sᶜ.orderEmbOfFin hSc).toEmbedding) := by
    refine Finset.disjoint_left.mpr ?_
    rintro _ hc₁ hmem
    obtain ⟨c₁, hc₁', rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨i, rfl⟩ := (mem_orbitSet_iff σ₁ c₁).mp hc₁'
    obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp hmem
    have him : S.orderEmbOfFin hS i ∈ c₂.map (Sᶜ.orderEmbOfFin hSc).toEmbedding :=
      heq ▸ Finset.mem_map_of_mem _ (mem_orbitFinset_self σ₁ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp him
    exact (Finset.mem_compl.mp (hj ▸ Finset.orderEmbOfFin_mem Sᶜ hSc j))
      (Finset.orderEmbOfFin_mem S hS i)
  have h₁ := card_filter_semiconj_orderEmb (cycleGluePerm_apply_left S hS hSc σ₁ σ₂)
  have h₂ := card_filter_semiconj_orderEmb (cycleGluePerm_apply_right S hS hSc σ₁ σ₂)
  rw [spiroStat_def, orbitSet_cycleGluePerm, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.map_injective _ h),
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.map_injective _ h)]
  simp only [fun c ↦ (h₁ c).1, fun c ↦ (h₁ c).2, fun c ↦ (h₂ c).1, fun c ↦ (h₂ c).2,
    ← spiroStat_def]

/-- `cycleGluePerm` has odd order iff both factors have odd order. -/
theorem isOddOrder_cycleGluePerm_iff {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) :
    IsOddOrder (cycleGluePerm S hS hSc σ₁ σ₂) ↔ IsOddOrder σ₁ ∧ IsOddOrder σ₂ := by
  simp only [isOddOrder_iff, orbitSet_cycleGluePerm, Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, fun ⟨h₁, h₂⟩ c hc ↦ ?_⟩
  · simpa using h _ (Or.inl ⟨c, hc, rfl⟩)
  · simpa using h _ (Or.inr ⟨c, hc, rfl⟩)
  · rcases hc with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
    · simpa using h₁ c₁ hc₁
    · simpa using h₂ c₂ hc₂

/-- `S` is a single cycle orbit of `cycleGluePerm` iff `σ₁` is a full cycle. -/
theorem orbitFinset_cycleGluePerm_eq_self_iff {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) (ha : 1 ≤ a) {x₀ : Fin N} (hx₀ : x₀ ∈ S)
    (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) :
    orbitFinset (cycleGluePerm S hS hSc σ₁ σ₂) x₀ = S ↔
      (orbitFinset σ₁ ⟨0, ha⟩).card = a := by
  let i₀ : Fin a := (S.orderIsoOfFin hS).symm ⟨x₀, hx₀⟩
  have hi₀ : S.orderEmbOfFin hS i₀ = x₀ :=
    congr_arg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x₀, hx₀⟩)
  rw [← hi₀, orbitFinset_semiconj_orderEmb (cycleGluePerm_apply_left S hS hSc σ₁ σ₂)]
  have hsub : (orbitFinset σ₁ i₀).map (S.orderEmbOfFin hS).toEmbedding ⊆ S := fun _ hy ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy; exact Finset.orderEmbOfFin_mem S hS i
  refine ⟨fun heq ↦ ?_, fun hcard0 ↦ ?_⟩
  · have hci : (orbitFinset σ₁ i₀).card = a := by
      have hc := congr_arg Finset.card heq; rwa [Finset.card_map, hS] at hc
    have huniv : orbitFinset σ₁ i₀ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin, hci])
    have h0mem : (⟨0, ha⟩ : Fin a) ∈ orbitFinset σ₁ i₀ := huniv ▸ Finset.mem_univ _
    rw [← (orbitFinset_eq_iff σ₁ i₀ ⟨0, ha⟩).mpr ((mem_orbitFinset_iff σ₁ _ _).mp h0mem), hci]
  · have huniv0 : orbitFinset σ₁ ⟨0, ha⟩ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin, hcard0])
    have himem : i₀ ∈ orbitFinset σ₁ ⟨0, ha⟩ := huniv0 ▸ Finset.mem_univ _
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_map,
      ← (orbitFinset_eq_iff σ₁ ⟨0, ha⟩ i₀).mpr ((mem_orbitFinset_iff σ₁ _ _).mp himem), hcard0, hS]

/-- A full-length cycle of odd length `a` is an odd-order permutation. -/
theorem isOddOrder_of_orbitFinset_card_eq {a : ℕ} (ha : Odd a) {σ₁ : Perm (Fin a)}
    (hcard : (orbitFinset σ₁ ⟨0, ha.pos⟩).card = a) : IsOddOrder σ₁ := by
  have huniv : orbitFinset σ₁ ⟨0, ha.pos⟩ = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin, hcard])
  rw [isOddOrder_iff_forall_orbitFinset]
  intro x
  have hx : x ∈ orbitFinset σ₁ ⟨0, ha.pos⟩ := huniv ▸ Finset.mem_univ _
  rwa [← (orbitFinset_eq_iff σ₁ ⟨0, ha.pos⟩ x).mpr ((mem_orbitFinset_iff σ₁ _ _).mp hx), hcard]

/-- Number of elements of `S` strictly below `S.orderEmbOfFin hS k` is `k`. -/
theorem card_filter_lt_orderEmbOfFin {N a : ℕ} (S : Finset (Fin N)) (hS : S.card = a)
    (k : Fin a) : (S.filter (· < S.orderEmbOfFin hS k)).card = (k : ℕ) := by
  have hset : S.filter (· < S.orderEmbOfFin hS k) =
      (Finset.Iio k).map (S.orderEmbOfFin hS).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, ?_⟩
    · let i : Fin a := (S.orderIsoOfFin hS).symm ⟨x, hx⟩
      have hi : S.orderEmbOfFin hS i = x :=
        congr_arg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hx⟩)
      exact ⟨i, (S.orderEmbOfFin hS).lt_iff_lt.mp (hi.symm ▸ hlt), hi⟩
    · rintro ⟨i, hik, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS i, (S.orderEmbOfFin hS).lt_iff_lt.mpr hik⟩
  rw [hset, Finset.card_map, Fin.card_Iio]

/-- Convolution formula for fiberwise product cardinality. -/
theorem card_product_filter_add_eq {α β : Type*}
    (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ) (d : ℕ) :
    ((A ×ˢ B).filter fun p ↦ f p.1 + g p.2 = d).card =
      ∑ d₁ ∈ Finset.range (d + 1),
        (A.filter fun a ↦ f a = d₁).card * (B.filter fun b ↦ g b = d - d₁).card := by
  classical
  have hmaps : ∀ p ∈ (A ×ˢ B).filter (fun p ↦ f p.1 + g p.2 = d),
      f p.1 ∈ Finset.range (d + 1) := fun p hp ↦ by
    have h := (Finset.mem_filter.mp hp).2; exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [← Finset.card_product]
  congr 1; ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  have hd₁_le : d₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)
  exact ⟨fun ⟨⟨⟨ha, hb⟩, hsum⟩, hfa⟩ ↦ ⟨⟨ha, hfa⟩, hb, by omega⟩,
    fun ⟨⟨ha, hfa⟩, hb, hgb⟩ ↦ ⟨⟨⟨ha, hb⟩, by omega⟩, hfa⟩⟩

/-- Exponential generating function $\sum_{n, d} \lvert\{\sigma \in \mathscr{O}_n \mid
M(\sigma) = d\}\rvert t^d x^n / n!$ of odd-order permutations refined by Spiro's statistic. -/
noncomputable def oddOrderSpiroGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    MvPowerSeries (Fin 2) R :=
  fun m ↦ algebraMap ℚ R ((oddOrderSpiroCount (m 1) (m 0) : ℚ) / (m 1).factorial)

theorem oddOrderSpiroGF_def (R : Type*) [Semiring R] [Algebra ℚ R] :
    oddOrderSpiroGF R =
      fun m ↦ algebraMap ℚ R ((oddOrderSpiroCount (m 1) (m 0) : ℚ) / (m 1).factorial) := by rfl

@[simp, grind =]
theorem coeff_oddOrderSpiroGF (R : Type*) [Semiring R] [Algebra ℚ R] (d n : ℕ) :
    coeff (fin2 d n) (oddOrderSpiroGF R) =
      algebraMap ℚ R ((oddOrderSpiroCount n d : ℚ) / n.factorial) := by
  rw [coeff_apply]; simp [oddOrderSpiroGF]

@[simp]
theorem constantCoeff_oddOrderSpiroGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    constantCoeff (oddOrderSpiroGF R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_oddOrderSpiroGF]; simp

/-- Exponential generating function $\sum_{n\text{ odd}, d} l(n, d) t^d x^n / n!$ of single
odd-length cycles refined by Spiro's statistic. -/
noncomputable def oddCyclicSpiroGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    MvPowerSeries (Fin 2) R :=
  fun m ↦ algebraMap ℚ R ((oddCyclicSpiroCount (m 1) (m 0) : ℚ) / (m 1).factorial)

theorem oddCyclicSpiroGF_def (R : Type*) [Semiring R] [Algebra ℚ R] :
    oddCyclicSpiroGF R =
      fun m ↦ algebraMap ℚ R ((oddCyclicSpiroCount (m 1) (m 0) : ℚ) / (m 1).factorial) := by rfl

@[simp, grind =]
theorem coeff_oddCyclicSpiroGF (R : Type*) [Semiring R] [Algebra ℚ R] (d n : ℕ) :
    coeff (fin2 d n) (oddCyclicSpiroGF R) =
      algebraMap ℚ R ((oddCyclicSpiroCount n d : ℚ) / n.factorial) := by
  rw [coeff_apply]; simp [oddCyclicSpiroGF]

@[simp]
theorem constantCoeff_oddCyclicSpiroGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    constantCoeff (oddCyclicSpiroGF R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_oddCyclicSpiroGF,
    oddCyclicSpiroCount_eq_zero_of_not_bounds (by omega)]
  simp

/-- Explicit Eulerian-number formula for the `(d, n)` coefficient of `oddCyclicSpiroGF R`: `1` at
`(d, n) = (0, 1)`, `2 * A(n - 1, d - 1) / n!` for odd `n ≥ 3` and `1 ≤ d ≤ (n - 1) / 2`, and `0`
otherwise. -/
theorem coeff_oddCyclicSpiroGF_eq_eulerianSeq (R : Type*) [Semiring R] [Algebra ℚ R] (d n : ℕ) :
    coeff (fin2 d n) (oddCyclicSpiroGF R) =
      if n = 1 ∧ d = 0 then 1
      else if 3 ≤ n ∧ Odd n ∧ 1 ≤ d ∧ 2 * d ≤ n - 1 then
        algebraMap ℚ R (((2 * eulerianSeq ((n : ℤ) - 1) ((d : ℤ) - 1) : ℕ) : ℚ) / n.factorial)
      else 0 := by
  rw [coeff_oddCyclicSpiroGF]
  by_cases h1 : n = 1 ∧ d = 0
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h3 : 3 ≤ n ∧ Odd n ∧ 1 ≤ d ∧ 2 * d ≤ n - 1
    · obtain ⟨hn3, hodd, hd1, hd2⟩ := h3
      have hoddZ : Odd (n : ℤ) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by push_cast; ring⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hn3, hodd, hd1, hd2⟩).elim,
        oddCyclicSpiroCount_eq_two_mul_eulerianSeq (by omega) hoddZ (by omega) (by omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
      by_cases hodd_bd : 1 ≤ n ∧ Odd n ∧ 2 * d + 1 ≤ n
      · obtain ⟨hn1, hodd, hbd⟩ := hodd_bd
        have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hodd; omega
        simp only [hn3, hodd, true_and] at h3
        have hd0 : d = 0 := by omega
        subst hd0
        have hoddZ : Odd (n : ℤ) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by push_cast; ring⟩
        simp only [Nat.cast_zero]
        rw [oddCyclicSpiroCount_eq_two_mul_eulerianSeq (d := 0) (by omega) hoddZ le_rfl (by omega),
          eulerianSeq_eq_zero_of_lt_zero_right _ (by omega), mul_zero]
        simp
      · have hnot : ¬(1 ≤ (n : ℤ) ∧ Odd (n : ℤ) ∧ 0 ≤ (d : ℤ) ∧ 2 * (d : ℤ) ≤ (n : ℤ) - 1) := by
          rintro ⟨hn1, ⟨k, hk⟩, _, hd2⟩
          exact hodd_bd ⟨by omega, ⟨k.toNat, by omega⟩, by omega⟩
        rw [oddCyclicSpiroCount_eq_zero_of_not_bounds hnot]; simp

private lemma oddOrderSpiroCount_succ (n d : ℕ) :
    oddOrderSpiroCount (n + 1) d =
      ∑ k ∈ Finset.range (n + 1),
      ∑ d₁ ∈ Finset.range (d + 1),
        n.choose k * oddCyclicSpiroCount (k + 1 : ℕ) d₁ *
          oddOrderSpiroCount (n - k) (d - d₁) := by
  rw [oddOrderSpiroCount_def]
  let U : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  have hU : U.card = n := by simp [U, Finset.card_erase_of_mem]
  have hmaps : ∀ σ ∈ (oddOrderPermFinset (n + 1)).filter (fun σ ↦ spiroStat σ = d),
      (orbitFinset σ (Fin.last n)).erase (Fin.last n) ∈ U.powerset := fun σ _ ↦
    Finset.mem_powerset.mpr fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hpow : U.powerset = (Finset.range (n + 1)).biUnion (fun k ↦ U.powersetCard k) := by
    ext T; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun hT ↦ ⟨T.card, (Finset.card_le_card hT).trans_lt (by omega), hT, rfl⟩,
      fun ⟨_, _, hT, _⟩ ↦ hT⟩
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (fun k ↦ U.powersetCard k) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hpow, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hinner : ∀ T ∈ U.powersetCard k,
      (((oddOrderPermFinset (n + 1)).filter fun σ ↦ spiroStat σ = d).filter fun σ ↦
        (orbitFinset σ (Fin.last n)).erase (Fin.last n) = T).card =
      ∑ d₁ ∈ Finset.range (d + 1),
        oddCyclicSpiroCount (k + 1 : ℕ) d₁ * oddOrderSpiroCount (n - k) (d - d₁) := by
    intro T hT
    obtain ⟨hTU, hTk⟩ := Finset.mem_powersetCard.mp hT
    have hnotL : Fin.last n ∉ T := fun hm ↦ (Finset.mem_erase.mp (hTU hm)).1 rfl
    let S : Finset (Fin (n + 1)) := insert (Fin.last n) T
    have hS : S.card = k + 1 := by rw [Finset.card_insert_of_notMem hnotL, hTk]
    have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    have hLmem : Fin.last n ∈ S := Finset.mem_insert_self _ _
    by_cases hodd : Odd (k + 1)
    · have hbij : (((oddOrderPermFinset (n + 1)).filter fun σ ↦ spiroStat σ = d).filter fun σ ↦
          (orbitFinset σ (Fin.last n)).erase (Fin.last n) = T).card =
          (((Finset.univ.filter fun σ₁ : Perm (Fin (k + 1)) ↦
              (orbitFinset σ₁ ⟨0, by omega⟩).card = k + 1) ×ˢ
            oddOrderPermFinset (n - k)).filter fun p ↦ spiroStat p.1 + spiroStat p.2 = d).card := by
        symm
        refine Finset.card_bij (fun p _ ↦ cycleGluePerm S hS hSc p.1 p.2) ?_ ?_ ?_
        · rintro ⟨σ₁, σ₂⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_oddOrderPermFinset_iff] at hp ⊢
          have horb :=
            (orbitFinset_cycleGluePerm_eq_self_iff S hS hSc (Nat.succ_pos k) hLmem σ₁ σ₂).mpr
              hp.1.1
          exact ⟨⟨(isOddOrder_cycleGluePerm_iff S hS hSc σ₁ σ₂).mpr
            ⟨isOddOrder_of_orbitFinset_card_eq hodd hp.1.1, hp.1.2⟩,
            (spiroStat_cycleGluePerm S hS hSc σ₁ σ₂).trans hp.2⟩,
            by rw [horb, Finset.erase_insert hnotL]⟩
        · rintro ⟨σ₁, σ₂⟩ _ ⟨τ₁, τ₂⟩ _ h
          obtain ⟨rfl, rfl⟩ := cycleGluePerm_injective S hS hSc h; rfl
        · intro σ hσ
          simp only [Finset.mem_filter, mem_oddOrderPermFinset_iff] at hσ
          have horb : orbitFinset σ (Fin.last n) = S := by
            rw [show S = insert (Fin.last n) T from rfl, ← hσ.2,
              Finset.insert_erase (mem_orbitFinset_self σ _)]
          have hinv : ∀ x, σ x ∈ S ↔ x ∈ S := fun x ↦ by
            rw [← horb, mem_orbitFinset_iff, mem_orbitFinset_iff, sameCycle_apply_right]
          obtain ⟨σ₁, σ₂, rfl⟩ := exists_cycleGluePerm_eq S hS hSc hinv
          refine ⟨(σ₁, σ₂), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_oddOrderPermFinset_iff]
          exact ⟨⟨(orbitFinset_cycleGluePerm_eq_self_iff S hS hSc
              (Nat.succ_pos k) hLmem σ₁ σ₂).mp horb,
            ((isOddOrder_cycleGluePerm_iff S hS hSc σ₁ σ₂).mp hσ.1.1).2⟩,
            (spiroStat_cycleGluePerm S hS hSc σ₁ σ₂).symm.trans hσ.1.2⟩
      rw [hbij, card_product_filter_add_eq]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [← oddOrderSpiroCount_def]
      congr 1
      by_cases hbd : 2 * d₁ + 1 ≤ k + 1
      · rw [oddCyclicSpiroCount_natCast hodd hbd, Finset.filter_filter]
      · rw [oddCyclicSpiroCount_eq_zero_of_not_bounds (by omega), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro σ₁ hσ₁ hsp₁
        have hlt := two_mul_spiroStat_lt_of_isOddOrder (Nat.succ_pos k)
          (isOddOrder_of_orbitFinset_card_eq hodd (Finset.mem_filter.mp hσ₁).2)
        omega
    · have hnotZ : ∀ d₁ : ℕ, ¬(1 ≤ ((k + 1 : ℕ) : ℤ) ∧ Odd ((k + 1 : ℕ) : ℤ) ∧
          0 ≤ (d₁ : ℤ) ∧ 2 * (d₁ : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1) := by
        rintro d₁ ⟨_, ⟨q, hq⟩, _, _⟩
        exact hodd ⟨q.toNat, by omega⟩
      rw [Finset.sum_eq_zero fun d₁ _ ↦ by
        rw [oddCyclicSpiroCount_eq_zero_of_not_bounds (hnotZ d₁), zero_mul]]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ hT_eq
      have horb : orbitFinset σ (Fin.last n) = S := by
        rw [show S = insert (Fin.last n) T from rfl, ← hT_eq,
          Finset.insert_erase (mem_orbitFinset_self σ _)]
      have hoddS := (isOddOrder_iff σ).mp
        ((mem_oddOrderPermFinset_iff σ).mp (Finset.mem_filter.mp hσ).1) S
        (horb ▸ orbitFinset_mem_orbitSet σ (Fin.last n))
      exact hodd (hS ▸ hoddS)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hU, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniqueness of formal power series solving `∂_x F = G * F` with prescribed `x = 0` slice. -/
theorem eq_of_pderiv_one_eq_mul {F₁ F₂ G : MvPowerSeries (Fin 2) ℚ}
    (h₁ : MvPowerSeries.pderiv 1 F₁ = G * F₁) (h₂ : MvPowerSeries.pderiv 1 F₂ = G * F₂)
    (h0 : ∀ d : ℕ, coeff (fin2 d 0) F₁ = coeff (fin2 d 0) F₂) : F₁ = F₂ := by
  let D : MvPowerSeries (Fin 2) ℚ := F₁ - F₂
  have hp : MvPowerSeries.pderiv 1 D = G * D := by simp only [D, map_sub, h₁, h₂, mul_sub]
  have hall : ∀ n d : ℕ, coeff (fin2 d n) D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · intro d; simp [D, h0 d]
      · intro d
        have hc := congr_arg (coeff (fin2 d m)) hp
        have hadd : fin2 d m + Finsupp.single 1 1 = fin2 d (m + 1) := by ext s; fin_cases s <;> simp
        rw [coeff_pderiv, hadd, fin2_apply_one, coeff_mul] at hc
        have hsum : ∑ p ∈ Finset.antidiagonal (fin2 d m), coeff p.1 G * coeff p.2 D = 0 := by
          refine Finset.sum_eq_zero fun p hp_mem ↦ ?_
          have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp_mem) 1
          simp only [Finsupp.add_apply, fin2_apply_one] at hp1
          rw [eq_fin2 p.2, ih (p.2 1) (by omega) (p.2 0), mul_zero]
        rw [hsum] at hc
        have hc' : coeff (fin2 d (m + 1)) D * ((m : ℚ) + 1) = 0 := by simpa using hc
        exact (mul_eq_zero.mp hc').resolve_right (by positivity)
  exact sub_eq_zero.mp (MvPowerSeries.ext fun m ↦ by rw [eq_fin2 m, hall (m 1) (m 0), map_zero])

/-- Differential equation `∂_x O(t, x) = ∂_x L(t, x) * O(t, x)` over `ℚ`. -/
theorem pderiv_one_oddOrderSpiroGF_rat :
    MvPowerSeries.pderiv 1 (oddOrderSpiroGF ℚ) =
      MvPowerSeries.pderiv 1 (oddCyclicSpiroGF ℚ) * oddOrderSpiroGF ℚ := by
  ext m; rw [eq_fin2 m]
  set d := m 0; set n := m 1
  have hadd : ∀ a b : ℕ, fin2 a b + Finsupp.single 1 1 = fin2 a (b + 1) := fun a b ↦ by
    ext s; fin_cases s <;> simp
  rw [coeff_pderiv, hadd, fin2_apply_one, coeff_oddOrderSpiroGF, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_mul]
  have hbij : ∑ p ∈ Finset.antidiagonal (fin2 d n),
      coeff p.1 (MvPowerSeries.pderiv 1 (oddCyclicSpiroGF ℚ)) * coeff p.2 (oddOrderSpiroGF ℚ) =
      ∑ k ∈ Finset.range (n + 1), ∑ d₁ ∈ Finset.range (d + 1),
        ((oddCyclicSpiroCount (k + 1 : ℕ) d₁ : ℚ) / k.factorial) *
          ((oddOrderSpiroCount (n - k) (d - d₁) : ℚ) / (n - k).factorial) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ (p.1 1, p.1 0)) ?_ ?_ ?_ ?_
    · intro p hp
      have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
      have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
      simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at h0 h1
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    · intro p hp q hq heq
      simp only [Prod.mk.injEq] at heq
      have hp0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
      have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
      have hq0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hq) 0
      have hq1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hq) 1
      simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at hp0 hp1 hq0 hq1
      exact Prod.ext (by rw [eq_fin2 p.1, eq_fin2 q.1, heq.1, heq.2])
        (by rw [eq_fin2 p.2, eq_fin2 q.2]; congr 1 <;> omega)
    · rintro ⟨k, d₁⟩ hkd
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkd
      refine ⟨(fin2 d₁ k, fin2 (d - d₁) (n - k)), ?_, by simp⟩
      rw [Finset.mem_antidiagonal, fin2_add]; congr 1 <;> omega
    · intro p hp
      have hp0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
      have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
      simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at hp0 hp1
      have hp2 : p.2 = fin2 (d - p.1 0) (n - p.1 1) := by rw [eq_fin2 p.2]; congr 1 <;> omega
      conv_lhs => rw [eq_fin2 p.1, hp2]
      rw [coeff_pderiv, hadd, fin2_apply_one, coeff_oddCyclicSpiroGF, coeff_oddOrderSpiroGF,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
      have hfac : (((p.1 1 + 1).factorial : ℚ)) = ((p.1 1 : ℚ) + 1) * (p.1 1).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((p.1 1 : ℚ) + 1) ≠ 0 := by positivity
      have hkfac : ((p.1 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp
  rw [hbij, oddOrderSpiroCount_succ]
  have hnfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsimp : ((∑ k ∈ Finset.range (n + 1), ∑ d₁ ∈ Finset.range (d + 1),
      n.choose k * oddCyclicSpiroCount (k + 1 : ℕ) d₁ *
        oddOrderSpiroCount (n - k) (d - d₁) : ℕ) : ℚ) / ((n + 1).factorial : ℚ) *
        ((n : ℚ) + 1) =
      ((∑ k ∈ Finset.range (n + 1), ∑ d₁ ∈ Finset.range (d + 1),
        n.choose k * oddCyclicSpiroCount (k + 1 : ℕ) d₁ *
          oddOrderSpiroCount (n - k) (d - d₁) : ℕ) : ℚ) / n.factorial := by
    rw [hnfac]; field_simp
  rw [hsimp, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℚ) / n.factorial = 1 / ((k.factorial : ℚ) * (n - k).factorial) := by
    have hmul := congr_arg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hkn)
    simp only [Nat.cast_mul] at hmul
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; linarith
  push_cast
  calc (n.choose k : ℚ) * (oddCyclicSpiroCount (k + 1 : ℕ) d₁ : ℚ) *
        (oddOrderSpiroCount (n - k) (d - d₁) : ℚ) * (n.factorial : ℚ)⁻¹
      = ((n.choose k : ℚ) / n.factorial) * ((oddCyclicSpiroCount (k + 1 : ℕ) d₁ : ℚ) *
          (oddOrderSpiroCount (n - k) (d - d₁) : ℚ)) := by ring
    _ = ((oddCyclicSpiroCount (k + 1 : ℕ) d₁ : ℚ) / k.factorial) *
          ((oddOrderSpiroCount (n - k) (d - d₁) : ℚ) / (n - k).factorial) := by rw [hch]; ring

/-- Cycle exponential formula for odd-order permutations over any $\mathbb{Q}$-algebra:
$\sum_{n, d} \lvert\{\sigma \in \mathscr{O}_n \mid M(\sigma) = d\}\rvert t^d x^n / n! =
\exp\!\left(\sum_{n\text{ odd}, d} l(n, d) t^d x^n / n!\right)$. -/
theorem oddOrderSpiroGF_eq_formalExp (R : Type*) [CommRing R] [Algebra ℚ R] :
    oddOrderSpiroGF R = formalExp (oddCyclicSpiroGF R) := by
  have hrat : oddOrderSpiroGF ℚ = formalExp (oddCyclicSpiroGF ℚ) := by
    refine eq_of_pderiv_one_eq_mul pderiv_one_oddOrderSpiroGF_rat ?_ ?_
    · rw [pderiv_formalExp (constantCoeff_oddCyclicSpiroGF ℚ), mul_comm]
    · intro d
      rcases d with _ | k
      · simp [fin2_zero, coeff_zero_eq_constantCoeff_apply]
      · have hL : coeff (fin2 (k + 1) 0) (oddOrderSpiroGF ℚ) = 0 := by
          rw [coeff_oddOrderSpiroGF]
          have hz : oddOrderSpiroCount 0 (k + 1) = 0 := by
            rw [oddOrderSpiroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro σ _; simp
          simp [hz]
        have hR : coeff (fin2 (k + 1) 0) (formalExp (oddCyclicSpiroGF ℚ)) = 0 := by
          have hp := congr_arg (coeff (fin2 k 0))
            (pderiv_formalExp (constantCoeff_oddCyclicSpiroGF ℚ) 0)
          have hadd0 : ∀ a : ℕ, fin2 a 0 + Finsupp.single 0 1 = fin2 (a + 1) 0 := fun a ↦ by
            ext s; fin_cases s <;> simp
          rw [coeff_pderiv, hadd0, fin2_apply_zero, coeff_mul] at hp
          have hsum : ∑ p ∈ Finset.antidiagonal (fin2 k 0),
              coeff p.1 (formalExp (oddCyclicSpiroGF ℚ)) *
                coeff p.2 (MvPowerSeries.pderiv 0 (oddCyclicSpiroGF ℚ)) = 0 := by
            refine Finset.sum_eq_zero fun p hp_mem ↦ ?_
            have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp_mem) 1
            simp only [Finsupp.add_apply, fin2_apply_one, Nat.add_eq_zero_iff] at hp1
            conv_lhs => rw [show p.2 = fin2 (p.2 0) 0 by conv_lhs => rw [eq_fin2 p.2, hp1.2]]
            rw [coeff_pderiv, hadd0, coeff_oddCyclicSpiroGF,
              oddCyclicSpiroCount_eq_zero_of_not_bounds (by omega)]
            simp
          rw [hsum] at hp
          have hp' : coeff (fin2 (k + 1) 0) (formalExp (oddCyclicSpiroGF ℚ)) * ((k : ℚ) + 1) = 0 :=
            by simpa using hp
          exact (mul_eq_zero.mp hp').resolve_right (by positivity)
        rw [hL, hR]
  have hmap := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) hrat
  rw [map_formalExp (by rw [constantCoeff_oddCyclicSpiroGF]; exact IsNilpotent.zero)] at hmap
  have hm1 : MvPowerSeries.map (algebraMap ℚ R) (oddOrderSpiroGF ℚ) = oddOrderSpiroGF R := by
    ext m; rw [eq_fin2 m, coeff_map, coeff_oddOrderSpiroGF, coeff_oddOrderSpiroGF]; simp
  have hm2 : MvPowerSeries.map (algebraMap ℚ R) (oddCyclicSpiroGF ℚ) = oddCyclicSpiroGF R := by
    ext m; rw [eq_fin2 m, coeff_map, coeff_oddCyclicSpiroGF, coeff_oddCyclicSpiroGF]; simp
  rwa [hm1, hm2] at hmap


end Papers.arxiv_2102_08508

end
