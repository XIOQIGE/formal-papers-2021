module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Complexity
public import Papers.lipics_itcs_2021_87.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Local-to-Global Recovery and Low-Sensitivity Circuits on `S_n` (Theorems 2 & 3)

This file formalizes **Theorem 2** and **Theorem 3** of the paper:

* **Cayley distance** `cayleyDist π σ = n - orbitCount (π⁻¹ * σ)` on `S_n` and balls
  `cayleyBall π₀ R`.
* **Theorem 2** (`theorem_2_unique_from_cayleyBall`, `theorem_2_recover_from_cayleyBall`):
  every Boolean function `f : S_n → Bool` with sensitivity at most `s` is uniquely determined by
  and explicitly recoverable (via iterated majority voting over `2s + 1` pairwise disjoint
  distance-reducing transpositions) from its values on the Cayley ball of radius `6s` around any
  permutation `π₀`.
* **Theorem 3** (`theorem_3_circuit_of_low_sensitivity`): every Boolean function `f : S_n → Bool`
  of sensitivity `s ≥ 1` (`n ≥ 2`) is computed on permutation matrices by a De Morgan Boolean
  circuit of size at most `n ^ (24 * s)`.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-! ## Cayley distance and Cayley balls on `S_n` -/

/-- The transposition (Cayley) distance between two permutations in `S_n`, equal to `n` minus
the number of cycles of `π⁻¹ * σ`. -/
@[expose] noncomputable def cayleyDist {n : ℕ} (π σ : Equiv.Perm (Fin n)) : ℕ :=
  n - TauCeti.orbitCount (π⁻¹ * σ)

/-- The closed Cayley ball of radius `R` centered at `π₀` in `S_n`. -/
@[expose] noncomputable def cayleyBall {n : ℕ} (π₀ : Equiv.Perm (Fin n)) (R : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun σ ↦ cayleyDist π₀ σ ≤ R) (Classical.decPred _) Finset.univ

theorem mem_cayleyBall {n : ℕ} {π₀ σ : Equiv.Perm (Fin n)} {R : ℕ} :
    σ ∈ cayleyBall π₀ R ↔ cayleyDist π₀ σ ≤ R := by
  simp [cayleyBall]

@[simp] theorem cayleyDist_self {n : ℕ} (π : Equiv.Perm (Fin n)) : cayleyDist π π = 0 := by
  simp [cayleyDist, TauCeti.orbitCount_one]

theorem cayleyDist_symm {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    cayleyDist π σ = cayleyDist σ π := by
  unfold cayleyDist
  have hinv : (σ⁻¹ * π)⁻¹ = π⁻¹ * σ := by simp [mul_inv_rev]
  rw [← hinv, Equiv.Perm.orbitCount_inv]

theorem cayleyDist_mul_left {n : ℕ} (τ π σ : Equiv.Perm (Fin n)) :
    cayleyDist (τ * π) (τ * σ) = cayleyDist π σ := by
  simp [cayleyDist, mul_inv_rev, mul_assoc]

theorem cayleyDist_eq_zero_iff {n : ℕ} {π σ : Equiv.Perm (Fin n)} :
    cayleyDist π σ = 0 ↔ π = σ := by
  unfold cayleyDist
  have hle : TauCeti.orbitCount (π⁻¹ * σ) ≤ n := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card (π⁻¹ * σ)
  constructor
  · intro h0
    by_contra hne
    have hne1 : π⁻¹ * σ ≠ 1 := by
      intro h1
      exact hne (by simpa using congrArg (π * ·) h1.symm)
    have hlt : TauCeti.orbitCount (π⁻¹ * σ) < n := by
      simpa [Nat.card_eq_fintype_card] using TauCeti.orbitCount_lt_card_of_ne_one hne1
    omega
  · rintro rfl
    simp [TauCeti.orbitCount_one]

/-- Multiplying `α` on the right by `swap x (α x)` for `x ∈ α.support` strictly reduces
Cayley distance from `1` by `1`. -/
theorem cayleyDist_mul_swap_reduce {n : ℕ} (α : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : x ∈ α.support) :
    cayleyDist 1 (α * Equiv.swap x (α x)) + 1 = cayleyDist 1 α := by
  have hne : α x ≠ x := Equiv.Perm.mem_support.mp hx
  have hsc : α.SameCycle x (α x) := ⟨1, by simp⟩
  have horb := TauCeti.orbitCount_mul_swap_of_sameCycle hne.symm hsc
  have hle : TauCeti.orbitCount (α * Equiv.swap x (α x)) ≤ n := by
    simpa [Nat.card_eq_fintype_card] using
      Equiv.Perm.orbitCount_le_card (α * Equiv.swap x (α x))
  simp only [cayleyDist, inv_one, one_mul, horb] at hle ⊢
  omega

/-- Multiplying `α` on the left by `swap x (α x)` for `x ∈ α.support` also strictly reduces
Cayley distance from `1` by `1`. -/
theorem cayleyDist_swap_mul_reduce {n : ℕ} (α : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : x ∈ α.support) :
    cayleyDist 1 (Equiv.swap x (α x) * α) + 1 = cayleyDist 1 α := by
  have hne : α x ≠ x := Equiv.Perm.mem_support.mp hx
  have hsc : α.SameCycle x (α x) := ⟨1, by simp⟩
  have horb := TauCeti.orbitCount_swap_mul_of_sameCycle hne.symm hsc
  have hle : TauCeti.orbitCount (Equiv.swap x (α x) * α) ≤ n := by
    simpa [Nat.card_eq_fintype_card] using
      Equiv.Perm.orbitCount_le_card (Equiv.swap x (α x) * α)
  simp only [cayleyDist, inv_one, one_mul, horb] at hle ⊢
  omega

/-- Multiplying by any single transposition changes `cayleyDist 1` by at most `1`. -/
theorem cayleyDist_mul_swap_le_add_one {n : ℕ} (α : Equiv.Perm (Fin n)) (a b : Fin n) :
    cayleyDist 1 (α * Equiv.swap a b) ≤ cayleyDist 1 α + 1 := by
  by_cases hab : a = b
  · subst hab
    have h1 : Equiv.swap a a = 1 := Equiv.swap_self a
    rw [h1, mul_one]
    exact Nat.le_succ _
  · by_cases hsc : α.SameCycle a b
    · have horb := TauCeti.orbitCount_mul_swap_of_sameCycle hab hsc
      simp only [cayleyDist, inv_one, one_mul, horb]
      omega
    · let β := α * Equiv.swap a b
      have hscβ : β.SameCycle a b := by
        have hex : ∃ k : ℕ, 0 < k ∧ (α ^ k) b = b := by
          have hfin : 0 < orderOf α := orderOf_pos α
          exact ⟨orderOf α, hfin, by rw [pow_orderOf_eq_one]; rfl⟩
        classical
        let m := Nat.find hex
        have hm_spec := Nat.find_spec hex
        have hm_pos : 0 < m := hm_spec.1
        have hm_eq : (α ^ m) b = b := hm_spec.2
        have hstep : ∀ r : ℕ, r < m → (β ^ (r + 1)) a = (α ^ (r + 1)) b := by
          intro r
          induction r with
          | zero =>
            intro _
            simp [β, Equiv.Perm.mul_apply]
          | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            rw [pow_succ', Equiv.Perm.mul_apply, hprev]
            have hne_a : (α ^ (r + 1)) b ≠ a := fun heq ↦
              hsc ⟨-((r + 1 : ℕ) : ℤ), by
                rw [zpow_neg, zpow_natCast]
                exact (Equiv.Perm.inv_eq_iff_eq).mpr heq.symm⟩
            have hne_b : (α ^ (r + 1)) b ≠ b := fun heq ↦ by
              have hle := Nat.find_min' hex ⟨Nat.succ_pos r, heq⟩
              omega
            simp only [β, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
            rw [← Equiv.Perm.mul_apply, ← pow_succ']
        have hfinal := hstep (m - 1) (by omega)
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1, hm_eq] at hfinal
        exact ⟨(m : ℤ), by simpa using hfinal⟩
      have horb := TauCeti.orbitCount_mul_swap_of_sameCycle hab hscβ
      have hback : β * Equiv.swap a b = α := by
        simp [β, mul_assoc]
      rw [hback] at horb
      have hle : TauCeti.orbitCount α ≤ n := by
        simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card α
      simp only [cayleyDist, inv_one, one_mul]
      change n - TauCeti.orbitCount β ≤ n - TauCeti.orbitCount α + 1
      omega

/-- Every fixed point of `α` forms its own orbit, so `cayleyDist 1 α ≤ α.support.card`. -/
theorem cayleyDist_le_card_support {n : ℕ} (α : Equiv.Perm (Fin n)) :
    cayleyDist 1 α ≤ α.support.card := by
  classical
  let f : {x : Fin n // x ∉ α.support} → Quotient (Equiv.Perm.SameCycle.setoid α) :=
    fun x ↦ Quotient.mk _ x.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hsc : α.SameCycle x.1 y.1 := Quotient.exact hxy
    obtain ⟨k, hk⟩ := hsc
    have hfix : ∀ m : ℤ, (α ^ m) x.1 = x.1 := by
      have hx : α x.1 = x.1 := by simpa [Equiv.Perm.mem_support] using x.2
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
      | pred k ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply, (Equiv.Perm.inv_eq_iff_eq).mpr hx.symm, ih]
    exact Subtype.ext ((hfix k).symm.trans hk)
  have hcard_le : Fintype.card {x : Fin n // x ∉ α.support} ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid α)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hfinj
  have hcompl : Fintype.card {x : Fin n // x ∉ α.support} = n - α.support.card := by
    have h1 : Fintype.card {x : Fin n // x ∉ α.support} = α.supportᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
    rw [h1, Finset.card_compl, Fintype.card_fin]
  rw [← TauCeti.orbitCount_def] at hcard_le
  simp only [cayleyDist, inv_one, one_mul]
  omega

/-- Every permutation `α` has a pairwise disjoint family `M` of pairs `{x, α x}` (`x ∈ α.support`)
satisfying `α.support.card ≤ 3 * M.card`. -/
private theorem exists_disjoint_support_pairs {n : ℕ} (α : Equiv.Perm (Fin n)) :
    ∃ M : Finset (Finset (Fin n)),
      (∀ e ∈ M, ∃ x ∈ α.support, e = {x, α x}) ∧
      (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      α.support.card ≤ 3 * M.card := by
  classical
  let Cand : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun M ↦
      (∀ e ∈ M, ∃ x ∈ α.support, e = {x, α x}) ∧
        (M : Set (Finset (Fin n))).PairwiseDisjoint id
  have hne : Cand.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp, by simp⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Cand.exists_max_image Finset.card hne
  obtain ⟨hMpairs, hMdisj⟩ := (mem_filter.mp hMmem).2
  refine ⟨M, hMpairs, hMdisj, ?_⟩
  let U : Finset (Fin n) := M.biUnion id
  have hUcard : U.card ≤ 2 * M.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ e ∈ M, e.card ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e he ↦ by
          obtain ⟨x, _, rfl⟩ := hMpairs e he
          exact Finset.card_le_two
      _ = 2 * M.card := by simp [mul_comm]
  have hsub : α.support ⊆ U ∪ U.image (fun z ↦ α⁻¹ z) := by
    intro x hx
    by_contra hnot
    have hxU : x ∉ U := fun h ↦ hnot (mem_union_left _ h)
    have hαxU : α x ∉ U := fun h ↦
      hnot (mem_union_right _ (mem_image.mpr ⟨α x, h, Equiv.symm_apply_apply α x⟩))
    let e₀ : Finset (Fin n) := {x, α x}
    have he₀_disj : ∀ e ∈ M, Disjoint e₀ e := by
      intro e he
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [e₀, mem_insert, mem_singleton] at hy1
      rcases hy1 with rfl | rfl
      · exact hxU (mem_biUnion.mpr ⟨e, he, hy2⟩)
      · exact hαxU (mem_biUnion.mpr ⟨e, he, hy2⟩)
    have he₀_notMem : e₀ ∉ M := fun h ↦
      Finset.disjoint_left.mp (he₀_disj e₀ h) (mem_insert_self x _) (mem_insert_self x _)
    have hins : insert e₀ M ∈ Cand := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | heM
        · exact ⟨x, hx, rfl⟩
        · exact hMpairs e heM
      · intro e₁ he₁ e₂ he₂ hne12
        rcases mem_insert.mp he₁ with rfl | h1 <;> rcases mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne12
        · exact he₀_disj e₂ h2
        · exact (he₀_disj e₁ h1).symm
        · exact hMdisj h1 h2 hne12
    have hle := hMmax (insert e₀ M) hins
    rw [Finset.card_insert_of_notMem he₀_notMem] at hle
    omega
  have hsub3 : α.support ⊆ U ∪ M.biUnion (fun e ↦ e.image (fun z ↦ α⁻¹ z) \ e) := by
    intro x hx
    rcases mem_union.mp (hsub hx) with hxU | hximg
    · exact mem_union_left _ hxU
    · obtain ⟨y, hyU, hyx⟩ := mem_image.mp hximg
      obtain ⟨e, heM, hye⟩ := mem_biUnion.mp hyU
      by_cases hxe : x ∈ e
      · exact mem_union_left _ (mem_biUnion.mpr ⟨e, heM, hxe⟩)
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨e, heM, mem_sdiff.mpr ⟨mem_image.mpr ⟨y, hye, hyx⟩, hxe⟩⟩)
  have hdiff_le : ∀ e ∈ M, (e.image (fun z ↦ α⁻¹ z) \ e).card ≤ 1 := by
    intro e he
    obtain ⟨y, _, rfl⟩ := hMpairs e he
    have hsub1 : ({y, α y} : Finset (Fin n)).image (fun z ↦ α⁻¹ z) \ {y, α y} ⊆ {α⁻¹ y} := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz1
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_singleton_self _
      · exfalso
        have : α⁻¹ (α y) = y := Equiv.symm_apply_apply α y
        rw [this] at hz2
        exact hz2 (mem_insert_self y _)
    exact (Finset.card_le_card hsub1).trans (by simp)
  have hbi_le : (M.biUnion (fun e ↦ e.image (fun z ↦ α⁻¹ z) \ e)).card ≤ M.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ e ∈ M, (e.image (fun z ↦ α⁻¹ z) \ e).card ≤ ∑ _e ∈ M, 1 := Finset.sum_le_sum hdiff_le
      _ = M.card := by simp
  calc α.support.card ≤ (U ∪ M.biUnion (fun e ↦ e.image (fun z ↦ α⁻¹ z) \ e)).card :=
        Finset.card_le_card hsub3
    _ ≤ U.card + (M.biUnion (fun e ↦ e.image (fun z ↦ α⁻¹ z) \ e)).card := Finset.card_union_le _ _
    _ ≤ 2 * M.card + M.card := Nat.add_le_add hUcard hbi_le
    _ = 3 * M.card := by ring

/-- Whenever `cayleyDist 1 α ≥ 6 * s + 1`, there exist `2 * s + 1` pairwise disjoint
transpositions `swap (a r) (b r)` each reducing `cayleyDist 1` by `1` on BOTH left and right. -/
theorem exists_disjoint_reducing_swaps {n s : ℕ} {α : Equiv.Perm (Fin n)}
    (hdist : 6 * s + 1 ≤ cayleyDist 1 α) :
    ∃ a b : Fin (2 * s + 1) → Fin n,
      (∀ r, a r ≠ b r) ∧
      (Pairwise fun r t ↦ Disjoint ({a r, b r} : Finset (Fin n)) {a t, b t}) ∧
      (∀ r, cayleyDist 1 (α * Equiv.swap (a r) (b r)) + 1 = cayleyDist 1 α) ∧
      (∀ r, cayleyDist 1 (Equiv.swap (a r) (b r) * α) + 1 = cayleyDist 1 α) := by
  classical
  obtain ⟨M, hMpairs, hMdisj, hMcard⟩ := exists_disjoint_support_pairs α
  have hle : 2 * s + 1 ≤ M.card := by
    have h1 := cayleyDist_le_card_support α
    omega
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (by simp)).symm
  let pick (r : Fin (2 * s + 1)) : Fin n :=
    Classical.choose (hMpairs (eM ⟨r.1, by omega⟩).1 (eM ⟨r.1, by omega⟩).2)
  have hpick_spec (r : Fin (2 * s + 1)) :
      pick r ∈ α.support ∧ (eM ⟨r.1, by omega⟩).1 = {pick r, α (pick r)} :=
    Classical.choose_spec (hMpairs (eM ⟨r.1, by omega⟩).1 (eM ⟨r.1, by omega⟩).2)
  refine ⟨pick, fun r ↦ α (pick r), fun r ↦ (Equiv.Perm.mem_support.mp (hpick_spec r).1).symm,
    fun r t hrt ↦ ?_,
    fun r ↦ cayleyDist_mul_swap_reduce α (hpick_spec r).1,
    fun r ↦ cayleyDist_swap_mul_reduce α (hpick_spec r).1⟩
  dsimp only
  rw [← (hpick_spec r).2, ← (hpick_spec t).2]
  have hne : (eM ⟨r.1, by omega⟩).1 ≠ (eM ⟨t.1, by omega⟩).1 := fun h ↦ by
    have hfin : (⟨r.1, by omega⟩ : Fin M.card) = ⟨t.1, by omega⟩ := eM.injective (Subtype.ext h)
    exact hrt (Fin.ext (congrArg (Fin.val : Fin M.card → ℕ) hfin))
  exact hMdisj (eM ⟨r.1, by omega⟩).2 (eM ⟨t.1, by omega⟩).2 hne

/-! ## Theorem 2: Local-to-global recovery from a Cayley ball of radius `6s` -/

/-- Majority vote of a Boolean vector of odd length `2 * s + 1`. -/
@[expose] def majorityVote {s : ℕ} (v : Fin (2 * s + 1) → Bool) : Bool :=
  decide (s + 1 ≤ (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = true).card)

/-- If strictly more than `s` entries of `v : Fin (2 * s + 1) → Bool` equal `b`, then
`majorityVote v = b`. -/
theorem majorityVote_eq_of_gt {s : ℕ} {v : Fin (2 * s + 1) → Bool} {b : Bool}
    (h : s + 1 ≤ (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = b).card) :
    majorityVote v = b := by
  cases b
  · have hcomp : (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = true).card +
        (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = false).card = 2 * s + 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = true)
          (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = false) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        simp only [mem_filter] at h1 h2
        rw [h1.2] at h2
        exact Bool.noConfusion h2.2
      have hunion : (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = true) ∪
          (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = false) = Finset.univ := by
        ext r; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases v r <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hlt : ¬(s + 1 ≤ (Finset.univ.filter fun r : Fin (2 * s + 1) ↦ v r = true).card) := by
      omega
    simp [majorityVote, hlt]
  · simp [majorityVote, h]

/-- Sensitivity is invariant under left-multiplication by pairwise disjoint transpositions:
at any `σ`, at most `permSensitivity f` among pairwise disjoint swaps `(a r, b r)` can change
`f (Equiv.swap (a r) (b r) * σ)`. -/
theorem card_left_swap_sensitive_le {n m : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (σ : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) (hne : ∀ r, a r ≠ b r)
    (hdisj : Pairwise fun r t ↦ Disjoint ({a r, b r} : Finset (Fin n)) {a t, b t}) :
    (Finset.univ.filter fun r : Fin m ↦ f (Equiv.swap (a r) (b r) * σ) ≠ f σ).card ≤
      permSensitivity f := by
  classical
  let S := Finset.univ.filter fun r : Fin m ↦ f (Equiv.swap (a r) (b r) * σ) ≠ f σ
  let F : Finset (Finset (Fin n)) := S.image fun r ↦ ({σ⁻¹ (a r), σ⁻¹ (b r)} : Finset (Fin n))
  have hFcard : F.card = S.card := by
    refine Finset.card_image_of_injOn fun r _ t _ hrt ↦ ?_
    by_contra hne_rt
    have hd := hdisj hne_rt
    have h1 : σ⁻¹ (a r) ∈ ({σ⁻¹ (a t), σ⁻¹ (b t)} : Finset (Fin n)) :=
      hrt ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with heq | heq
    · exact Finset.disjoint_left.mp hd (mem_insert_self _ _)
        (σ⁻¹.injective heq ▸ mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hd (mem_insert_self _ _)
        (σ⁻¹.injective heq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hFmem : F ∈ permSensitiveSwapFamilies f σ := by
    rw [mem_permSensitiveSwapFamilies]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨r, hr, rfl⟩ := mem_image.mp he
      have hconj : σ * Equiv.swap (σ⁻¹ (a r)) (σ⁻¹ (b r)) = Equiv.swap (a r) (b r) * σ := by
        ext i
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.Perm.inv_def]
        by_cases h1 : i = σ.symm (a r)
        · subst h1; simp
        · by_cases h2 : i = σ.symm (b r)
          · subst h2; simp [(hne r).symm]
          · have h1' : σ i ≠ a r := fun h ↦ h1 (by rw [← h, Equiv.symm_apply_apply])
            have h2' : σ i ≠ b r := fun h ↦ h2 (by rw [← h, Equiv.symm_apply_apply])
            simp [h1, h2, h1', h2']
      refine ⟨σ⁻¹ (a r), σ⁻¹ (b r), fun h ↦ hne r (σ⁻¹.injective h), rfl, ?_⟩
      rw [hconj]
      exact (mem_filter.mp hr).2
    · intro e₁ he₁ e₂ he₂ hne12
      obtain ⟨r, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨t, _, rfl⟩ := mem_image.mp he₂
      have hrt : r ≠ t := fun h ↦ hne12 (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1 hx2
      have hd := hdisj hrt
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact Finset.disjoint_left.mp hd (mem_insert_self _ _)
          (σ⁻¹.injective h ▸ mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hd (mem_insert_self _ _)
          (σ⁻¹.injective h ▸ mem_insert_of_mem (mem_singleton_self _))
      · exact Finset.disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _))
          (σ⁻¹.injective h ▸ mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _))
          (σ⁻¹.injective h ▸ mem_insert_of_mem (mem_singleton_self _))
  have h1 : F.card ≤ permSensitivityAt f σ := Finset.le_sup (f := Finset.card) hFmem
  have h2 : permSensitivityAt f σ ≤ permSensitivity f := Finset.le_sup (mem_univ σ)
  exact hFcard ▸ h1.trans h2

/-- Similarly for right-multiplication by pairwise disjoint transpositions. -/
theorem card_right_swap_sensitive_le {n m : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (σ : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) (hne : ∀ r, a r ≠ b r)
    (hdisj : Pairwise fun r t ↦ Disjoint ({a r, b r} : Finset (Fin n)) {a t, b t}) :
    (Finset.univ.filter fun r : Fin m ↦ f (σ * Equiv.swap (a r) (b r)) ≠ f σ).card ≤
      permSensitivity f := by
  classical
  let S := Finset.univ.filter fun r : Fin m ↦ f (σ * Equiv.swap (a r) (b r)) ≠ f σ
  let F : Finset (Finset (Fin n)) := S.image fun r ↦ ({a r, b r} : Finset (Fin n))
  have hFcard : F.card = S.card := by
    refine Finset.card_image_of_injOn fun r _ t _ hrt ↦ ?_
    by_contra hne_rt
    exact Finset.disjoint_left.mp (hdisj hne_rt) (mem_insert_self _ _) (hrt ▸ mem_insert_self _ _)
  have hFmem : F ∈ permSensitiveSwapFamilies f σ := by
    rw [mem_permSensitiveSwapFamilies]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨r, hr, rfl⟩ := mem_image.mp he
      exact ⟨a r, b r, hne r, rfl, (mem_filter.mp hr).2⟩
    · intro e₁ he₁ e₂ he₂ hne12
      obtain ⟨r, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨t, _, rfl⟩ := mem_image.mp he₂
      exact hdisj (fun h ↦ hne12 (by rw [h]))
  have h1 : F.card ≤ permSensitivityAt f σ := Finset.le_sup (f := Finset.card) hFmem
  have h2 : permSensitivityAt f σ ≤ permSensitivity f := Finset.le_sup (mem_univ σ)
  exact hFcard ▸ h1.trans h2

/-- Majority vote over `2s + 1` pairwise disjoint left-transpositions recovers `f σ` whenever
`permSensitivity f ≤ s`. -/
theorem majorityVote_left_swaps_eq {n s : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    (hs : permSensitivity f ≤ s) (σ : Equiv.Perm (Fin n))
    (a b : Fin (2 * s + 1) → Fin n) (hne : ∀ r, a r ≠ b r)
    (hdisj : Pairwise fun r t ↦ Disjoint ({a r, b r} : Finset (Fin n)) {a t, b t}) :
    majorityVote (fun r ↦ f (Equiv.swap (a r) (b r) * σ)) = f σ := by
  refine majorityVote_eq_of_gt ?_
  have hbad := (card_left_swap_sensitive_le f σ a b hne hdisj).trans hs
  have hpart : (Finset.univ.filter fun r : Fin (2 * s + 1) ↦
        f (Equiv.swap (a r) (b r) * σ) = f σ).card +
      (Finset.univ.filter fun r : Fin (2 * s + 1) ↦
        f (Equiv.swap (a r) (b r) * σ) ≠ f σ).card = 2 * s + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- Majority vote over `2s + 1` pairwise disjoint right-transpositions recovers `f σ` whenever
`permSensitivity f ≤ s`. -/
theorem majorityVote_right_swaps_eq {n s : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    (hs : permSensitivity f ≤ s) (σ : Equiv.Perm (Fin n))
    (a b : Fin (2 * s + 1) → Fin n) (hne : ∀ r, a r ≠ b r)
    (hdisj : Pairwise fun r t ↦ Disjoint ({a r, b r} : Finset (Fin n)) {a t, b t}) :
    majorityVote (fun r ↦ f (σ * Equiv.swap (a r) (b r))) = f σ := by
  refine majorityVote_eq_of_gt ?_
  have hbad := (card_right_swap_sensitive_le f σ a b hne hdisj).trans hs
  have hpart : (Finset.univ.filter fun r : Fin (2 * s + 1) ↦
        f (σ * Equiv.swap (a r) (b r)) = f σ).card +
      (Finset.univ.filter fun r : Fin (2 * s + 1) ↦
        f (σ * Equiv.swap (a r) (b r)) ≠ f σ).card = 2 * s + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Theorem 2 (Uniqueness from a Cayley ball of radius `6s`)**: Two Boolean functions on `S_n`
with sensitivity at most `s` that agree on `cayleyBall π₀ (6 * s)` are equal everywhere. -/
theorem theorem_2_unique_from_cayleyBall {n s : ℕ} (π₀ : Equiv.Perm (Fin n))
    {f g : Equiv.Perm (Fin n) → Bool}
    (hf : permSensitivity f ≤ s) (hg : permSensitivity g ≤ s)
    (hagree : ∀ σ ∈ cayleyBall π₀ (6 * s), f σ = g σ) :
    f = g := by
  funext σ
  suffices h : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin n), cayleyDist π₀ τ = d → f τ = g τ from
    h (cayleyDist π₀ σ) σ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro τ hτ
    by_cases hle : d ≤ 6 * s
    · exact hagree τ (mem_cayleyBall.mpr (by omega))
    · have hdist : 6 * s + 1 ≤ cayleyDist 1 (π₀⁻¹ * τ) := by
        have h1 : cayleyDist 1 (π₀⁻¹ * τ) = cayleyDist π₀ τ := by
          simp [cayleyDist]
        omega
      obtain ⟨a, b, hne, hdisj, hred, _⟩ := exists_disjoint_reducing_swaps hdist
      have hstep_eq : ∀ r : Fin (2 * s + 1),
          f (τ * Equiv.swap (a r) (b r)) = g (τ * Equiv.swap (a r) (b r)) := by
        intro r
        have hlt : cayleyDist π₀ (τ * Equiv.swap (a r) (b r)) < d := by
          have h1 : cayleyDist π₀ (τ * Equiv.swap (a r) (b r)) =
              cayleyDist 1 ((π₀⁻¹ * τ) * Equiv.swap (a r) (b r)) := by
            simp [cayleyDist, mul_assoc]
          have h2 := hred r
          have h3 : cayleyDist 1 (π₀⁻¹ * τ) = d := by
            simpa [cayleyDist] using hτ
          omega
        exact ih _ hlt _ rfl
      rw [← majorityVote_right_swaps_eq hf τ a b hne hdisj,
        ← majorityVote_right_swaps_eq hg τ a b hne hdisj]
      congr 1
      funext r
      exact hstep_eq r

/-- Explicit recursive majority-vote recovery function from the Cayley ball `cayleyBall π₀ (6s)`. -/
noncomputable def recoverFromCayleyBall {n : ℕ} (s : ℕ) (π₀ : Equiv.Perm (Fin n))
    (vals : Equiv.Perm (Fin n) → Bool) (σ : Equiv.Perm (Fin n)) : Bool :=
  if h : cayleyDist π₀ σ ≤ 6 * s then
    vals σ
  else
    have hdist : 6 * s + 1 ≤ cayleyDist 1 (π₀⁻¹ * σ) := by
      have h1 : cayleyDist 1 (π₀⁻¹ * σ) = cayleyDist π₀ σ := by simp [cayleyDist]
      omega
    let hswaps := exists_disjoint_reducing_swaps hdist
    let a := Classical.choose hswaps
    let b := Classical.choose (Classical.choose_spec hswaps)
    majorityVote fun r ↦
      have hdist_lt : cayleyDist π₀ (σ * Equiv.swap (a r) (b r)) < cayleyDist π₀ σ := by
        have hspec := Classical.choose_spec (Classical.choose_spec hswaps)
        have h1 : cayleyDist π₀ (σ * Equiv.swap (a r) (b r)) =
            cayleyDist 1 ((π₀⁻¹ * σ) * Equiv.swap (a r) (b r)) := by
          simp [cayleyDist, mul_assoc]
        have h2 : cayleyDist 1 ((π₀⁻¹ * σ) * Equiv.swap (a r) (b r)) + 1 =
            cayleyDist 1 (π₀⁻¹ * σ) := hspec.2.2.1 r
        have h3 : cayleyDist 1 (π₀⁻¹ * σ) = cayleyDist π₀ σ := by simp [cayleyDist]
        omega
      recoverFromCayleyBall s π₀ vals (σ * Equiv.swap (a r) (b r))
termination_by cayleyDist π₀ σ

/-- **Theorem 2 (Constructive local-to-global recovery)**: `recoverFromCayleyBall s π₀ vals`
recovers `f` everywhere on `S_n` from its values on `cayleyBall π₀ (6 * s)` alone. -/
theorem theorem_2_recover_from_cayleyBall {n s : ℕ} (π₀ : Equiv.Perm (Fin n))
    {f : Equiv.Perm (Fin n) → Bool} (hf : permSensitivity f ≤ s)
    (vals : Equiv.Perm (Fin n) → Bool)
    (hvals : ∀ τ ∈ cayleyBall π₀ (6 * s), vals τ = f τ) :
    ∀ σ : Equiv.Perm (Fin n), recoverFromCayleyBall s π₀ vals σ = f σ := by
  intro σ
  suffices h : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin n), cayleyDist π₀ τ = d →
      recoverFromCayleyBall s π₀ vals τ = f τ from
    h (cayleyDist π₀ σ) σ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro τ hτ
    rw [recoverFromCayleyBall]
    by_cases hle : cayleyDist π₀ τ ≤ 6 * s
    · simp only [hle, ↓reduceDIte]
      exact hvals τ (mem_cayleyBall.mpr hle)
    · simp only [hle, ↓reduceDIte]
      have hdist : 6 * s + 1 ≤ cayleyDist 1 (π₀⁻¹ * τ) := by
        have h1 : cayleyDist 1 (π₀⁻¹ * τ) = cayleyDist π₀ τ := by simp [cayleyDist]
        omega
      let hswaps := exists_disjoint_reducing_swaps hdist
      let a := Classical.choose hswaps
      let b := Classical.choose (Classical.choose_spec hswaps)
      have hspec := Classical.choose_spec (Classical.choose_spec hswaps)
      have hstep : ∀ r : Fin (2 * s + 1),
          recoverFromCayleyBall s π₀ vals (τ * Equiv.swap (a r) (b r)) =
            f (τ * Equiv.swap (a r) (b r)) := by
        intro r
        have hlt : cayleyDist π₀ (τ * Equiv.swap (a r) (b r)) < d := by
          have h1 : cayleyDist π₀ (τ * Equiv.swap (a r) (b r)) =
              cayleyDist 1 ((π₀⁻¹ * τ) * Equiv.swap (a r) (b r)) := by
            simp [cayleyDist, mul_assoc]
          have h2 : cayleyDist 1 ((π₀⁻¹ * τ) * Equiv.swap (a r) (b r)) + 1 =
              cayleyDist 1 (π₀⁻¹ * τ) := hspec.2.2.1 r
          have h3 : cayleyDist 1 (π₀⁻¹ * τ) = d := by simpa [cayleyDist] using hτ
          omega
        exact ih _ hlt _ rfl
      have hfn : (fun r ↦ recoverFromCayleyBall s π₀ vals (τ * Equiv.swap (a r) (b r))) =
          fun r ↦ f (τ * Equiv.swap (a r) (b r)) := funext hstep
      rw [hfn]
      exact majorityVote_right_swaps_eq hf τ a b hspec.1 hspec.2.1

/-! ## Theorem 3: Boolean circuits of size `n^{O(s)}` for sensitivity-`s` functions on `S_n` -/

/-- The `n²`-bit permutation-matrix encoding of `π : Equiv.Perm (Fin n)`. -/
@[expose] def permMatrixInput {n : ℕ} (π : Equiv.Perm (Fin n)) : Cslib.BitString (n * n) :=
  fun p ↦ decide (π (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2)

/-- The set of valid permutation-matrix bitstrings in `{0, 1}^{n²}`. -/
@[expose] def permMatrixSet (n : ℕ) : Set (Cslib.BitString (n * n)) :=
  Set.range (permMatrixInput (n := n))

theorem permMatrixInput_injective {n : ℕ} :
    Function.Injective (permMatrixInput (n := n)) := by
  intro π σ h
  refine Equiv.ext fun i ↦ ?_
  have hi := congrFun h (finProdFinEquiv (i, π i))
  simp [permMatrixInput] at hi
  exact hi.symm

/-- Size of the Cayley ball `cayleyBall 1 R` is at most `n ^ (2 * R)` for `n ≥ 1`. -/
theorem card_cayleyBall_le {n : ℕ} (hn : 1 ≤ n) (R : ℕ) :
    (cayleyBall (1 : Equiv.Perm (Fin n)) R).card ≤ n ^ (2 * R) := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let prodSwaps : (Fin R → Fin n × Fin n) → Equiv.Perm (Fin n) :=
    fun seq ↦ (List.ofFn fun k : Fin R ↦ Equiv.swap (seq k).1 (seq k).2).prod
  have hsurj : ∀ α ∈ cayleyBall (1 : Equiv.Perm (Fin n)) R,
      ∃ seq : Fin R → Fin n × Fin n, prodSwaps seq = α := by
    intro α hα
    have hle : cayleyDist 1 α ≤ R := mem_cayleyBall.mp hα
    clear hα
    induction R generalizing α with
    | zero =>
      have h0 : cayleyDist 1 α = 0 := Nat.eq_zero_of_le_zero hle
      have h1 : α = 1 := (cayleyDist_eq_zero_iff.mp h0).symm
      exact ⟨Fin.elim0, by simp [prodSwaps, h1]⟩
    | succ R ih =>
      by_cases hα1 : α = 1
      · obtain ⟨seq, hseq⟩ := ih 1 (by simp)
        refine ⟨Fin.cons (i0, i0) seq, ?_⟩
        have hself : Equiv.swap i0 i0 = 1 := Equiv.swap_self i0
        simp only [prodSwaps, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ, hself,
          one_mul, hα1]
        exact hseq
      · have hne : α.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hα1 (Equiv.Perm.support_eq_empty_iff.mp hemp)
        obtain ⟨x, hx⟩ := hne
        have hred := cayleyDist_swap_mul_reduce α hx
        obtain ⟨seq, hseq⟩ := ih (Equiv.swap x (α x) * α) (by omega)
        refine ⟨Fin.cons (x, α x) seq, ?_⟩
        dsimp only [prodSwaps] at hseq
        simp only [prodSwaps, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
        rw [hseq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsub : cayleyBall (1 : Equiv.Perm (Fin n)) R ⊆ Finset.univ.image prodSwaps := by
    intro α hα
    obtain ⟨seq, rfl⟩ := hsurj α hα
    exact mem_image_of_mem prodSwaps (mem_univ seq)
  calc (cayleyBall (1 : Equiv.Perm (Fin n)) R).card
      ≤ (Finset.univ.image prodSwaps).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin R → Fin n × Fin n)).card := Finset.card_image_le
    _ = (n * n) ^ R := by simp
    _ = n ^ (2 * R) := by rw [← sq, ← pow_mul]

/-! ### Circuit complexity helper lemmas over the De Morgan basis -/

open Cslib.Circuits in
private theorem complexity_pi_le {m p : ℕ} (F : Fin p → (Fin m → Bool) → Bool) {B : ℕ}
    (hF : ∀ j, complexity Boolean.interpretation (single (F j)) ≤ B) :
    complexity Boolean.interpretation (fun x j ↦ F j x) ≤ p * B := by
  induction p with
  | zero =>
    have heq : (fun (x : Fin m → Bool) (j : Fin 0) ↦ F j x) = fun x ↦ x ∘ Fin.elim0 := by
      funext x j; exact j.elim0
    rw [heq, zero_mul]
    have h0 := ecomplexity_wiring (I := Boolean.interpretation) (n := m) (m := 0) Fin.elim0
    rw [← natCast_complexity] at h0
    exact_mod_cast h0.le
  | succ p ih =>
    have heq : (fun x (j : Fin (p + 1)) ↦ F j x) =
        fun x ↦ Fin.append (fun j : Fin p ↦ F j.castSucc x) (single (F (Fin.last p)) x) := by
      funext x
      rw [Fin.append_right_eq_snoc]
      exact (Fin.snoc_init_self (fun j ↦ F j x)).symm
    rw [heq]
    have h1 := complexity_append_le (I := Boolean.interpretation)
      (fun x (j : Fin p) ↦ F j.castSucc x) (single (F (Fin.last p)))
    have h2 := ih (fun j ↦ F j.castSucc) (fun j ↦ hF j.castSucc)
    have h3 := hF (Fin.last p)
    calc complexity Boolean.interpretation _
        ≤ p * B + B := h1.trans (Nat.add_le_add h2 h3)
      _ = (p + 1) * B := by ring

open Cslib.Circuits in
private theorem complexity_const_single (m : ℕ) (b : Bool) :
    complexity Boolean.interpretation (single (fun _ : Fin m → Bool ↦ b)) ≤ 1 := by
  simpa using (Synthesis.const (s := inputs m) b).complexity_le

open Cslib.Circuits in
private theorem complexity_proj_single {m : ℕ} (i : Fin m) :
    complexity Boolean.interpretation (single (fun x : Fin m → Bool ↦ x i)) = 0 := by
  have heq : single (fun x : Fin m → Bool ↦ x i) = fun x ↦ x ∘ (fun _ : Fin 1 ↦ i) := rfl
  rw [heq]
  have h0 := ecomplexity_wiring (I := Boolean.interpretation) (fun _ : Fin 1 ↦ i)
  rw [← natCast_complexity] at h0
  exact_mod_cast h0

open Cslib.Circuits in
private theorem complexity_threshold_le (m t : ℕ) :
    complexity Boolean.interpretation
      (single fun x : Fin m → Bool ↦
        decide (t ≤ (Finset.univ.filter fun i : Fin m ↦ x i = true).card)) ≤
      (t + 1) + m * (2 * (t + 1)) := by
  let dp (k : ℕ) (x : Fin m → Bool) (r : Fin (t + 1)) : Bool :=
    decide (r.1 ≤ (Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ x i = true).card)
  let state (k : ℕ) (x : Fin m → Bool) : Fin (m + (t + 1)) → Bool :=
    Fin.append x (dp k x)
  have hstate : ∀ k ≤ m,
      complexity Boolean.interpretation (state k) ≤ (t + 1) + k * (2 * (t + 1)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_mul, add_zero]
      have h1 := complexity_append_le (I := Boolean.interpretation)
        (fun x : Fin m → Bool ↦ x) (dp 0)
      have hwire : complexity Boolean.interpretation (fun x : Fin m → Bool ↦ x) = 0 := by
        have heq : (fun x : Fin m → Bool ↦ x) = fun x ↦ x ∘ id := rfl
        rw [heq]
        have h0 := ecomplexity_wiring (I := Boolean.interpretation) (id : Fin m → Fin m)
        rw [← natCast_complexity] at h0
        exact_mod_cast h0
      have hdp0 : complexity Boolean.interpretation (dp 0) ≤ t + 1 := by
        have h := complexity_pi_le (F := fun r x ↦ dp 0 x r) (B := 1) fun r ↦ by
          have heq : (fun x : Fin m → Bool ↦ dp 0 x r) = fun _ ↦ decide (r.1 = 0) := by
            funext x; simp [dp]
          rw [heq]
          exact complexity_const_single m _
        simpa using h
      simpa [state, hwire] using h1.trans (Nat.add_le_add_left hdp0 _)
    | succ k ih =>
      let i : Fin m := ⟨k, hk⟩
      let step (z : Fin (m + (t + 1)) → Bool) : Fin (m + (t + 1)) → Bool :=
        Fin.append (fun a : Fin m ↦ z (Fin.castAdd (t + 1) a)) fun r : Fin (t + 1) ↦
          if hr : r.1 = 0 then true
          else z (Fin.natAdd m r) ||
            (z (Fin.castAdd (t + 1) i) && z (Fin.natAdd m ⟨r.1 - 1, by omega⟩))
      have hcomp_eq : state (k + 1) = step ∘ state k := by
        funext x idx
        refine Fin.addCases (fun a ↦ ?_) (fun r ↦ ?_) idx
        · simp [state, step]
        · simp only [Function.comp_apply, state, step, Fin.append_right, Fin.append_left]
          have hcard_eq :
              (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1 ∧ x j = true).card =
              (Finset.univ.filter fun j : Fin m ↦ j.1 < k ∧ x j = true).card +
                (if x i = true then 1 else 0) := by
            by_cases hxi : x i = true
            · simp only [hxi, ↓reduceIte]
              have hins : (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1 ∧ x j = true) =
                  insert i (Finset.univ.filter fun j : Fin m ↦ j.1 < k ∧ x j = true) := by
                ext j
                simp only [mem_filter, mem_univ, true_and, mem_insert]
                constructor
                · intro ⟨hj1, hj2⟩
                  by_cases hjk : j.1 < k
                  · right; exact ⟨hjk, hj2⟩
                  · left; exact Fin.ext (by simp [i]; omega)
                · rintro (rfl | ⟨hjk, hj2⟩)
                  · exact ⟨by simp [i], hxi⟩
                  · exact ⟨by omega, hj2⟩
              rw [hins, Finset.card_insert_of_notMem (by simp [i])]
            · simp only [eq_false hxi, ↓reduceIte, add_zero]
              refine congrArg Finset.card ?_
              ext j
              simp only [mem_filter, mem_univ, true_and]
              constructor
              · intro ⟨hj1, hj2⟩
                refine ⟨?_, hj2⟩
                by_contra hge
                have hjeq : j = i := Fin.ext (by simp [i]; omega)
                exact hxi (hjeq ▸ hj2)
              · intro ⟨hj1, hj2⟩
                exact ⟨by omega, hj2⟩
          by_cases hr : r.1 = 0
          · simp [dp, hr]
          · simp only [hr, ↓reduceDIte, dp, hcard_eq]
            cases hxi : x i
            · simp
            · simp only [↓reduceIte, Bool.true_and]
              set cnt := (Finset.univ.filter fun j : Fin m ↦ j.1 < k ∧ x j = true).card
              by_cases h1 : r.1 ≤ cnt
              · have h2 : r.1 ≤ cnt + 1 := by omega
                simp [h1, h2]
              · by_cases h2 : r.1 - 1 ≤ cnt
                · have h3 : r.1 ≤ cnt + 1 := by omega
                  simp [h1, h2, h3]
                · have h3 : ¬(r.1 ≤ cnt + 1) := by omega
                  simp [h1, h2, h3]
      have hstep_cost : complexity Boolean.interpretation step ≤ 2 * (t + 1) := by
        have h1 := complexity_append_le (I := Boolean.interpretation)
          (fun z : Fin (m + (t + 1)) → Bool ↦ z ∘ Fin.castAdd (t + 1))
          (fun z (r : Fin (t + 1)) ↦
            if hr : r.1 = 0 then true
            else z (Fin.natAdd m r) ||
              (z (Fin.castAdd (t + 1) i) && z (Fin.natAdd m ⟨r.1 - 1, by omega⟩)))
        have hwire : complexity Boolean.interpretation
            (fun z : Fin (m + (t + 1)) → Bool ↦ z ∘ Fin.castAdd (t + 1)) = 0 := by
          have h0 := ecomplexity_wiring (I := Boolean.interpretation)
            (Fin.castAdd (t + 1) : Fin m → Fin (m + (t + 1)))
          rw [← natCast_complexity] at h0
          exact_mod_cast h0
        have hdp_step : complexity Boolean.interpretation
            (fun z (r : Fin (t + 1)) ↦
              if hr : r.1 = 0 then true
              else z (Fin.natAdd m r) ||
                (z (Fin.castAdd (t + 1) i) && z (Fin.natAdd m ⟨r.1 - 1, by omega⟩))) ≤
            (t + 1) * 2 := by
          refine complexity_pi_le
            (F := fun (r : Fin (t + 1)) (z : Fin (m + (t + 1)) → Bool) ↦
              if hr : r.1 = 0 then true
              else z (Fin.natAdd m r) ||
                (z (Fin.castAdd (t + 1) i) && z (Fin.natAdd m ⟨r.1 - 1, by omega⟩)))
            (B := 2) fun r ↦ ?_
          by_cases hr : r.1 = 0
          · simp only [hr, ↓reduceDIte]
            exact (complexity_const_single _ true).trans (by norm_num)
          · simp only [hr, ↓reduceDIte]
            have h_or := Boolean.complexity_or_le
              (fun z : Fin (m + (t + 1)) → Bool ↦ z (Fin.natAdd m r))
              (fun z : Fin (m + (t + 1)) → Bool ↦
                z (Fin.castAdd (t + 1) i) && z (Fin.natAdd m ⟨r.1 - 1, by omega⟩))
            have h_and := Boolean.complexity_and_le
              (fun z : Fin (m + (t + 1)) → Bool ↦ z (Fin.castAdd (t + 1) i))
              (fun z : Fin (m + (t + 1)) → Bool ↦ z (Fin.natAdd m ⟨r.1 - 1, by omega⟩))
            rw [complexity_proj_single, complexity_proj_single] at h_and
            rw [complexity_proj_single] at h_or
            omega
        calc complexity Boolean.interpretation step
            ≤ 0 + (t + 1) * 2 := h1.trans (Nat.add_le_add hwire.le hdp_step)
          _ = 2 * (t + 1) := by ring
      rw [hcomp_eq]
      have hcomp := complexity_comp_le (I := Boolean.interpretation) (state k) step
      have hih := ih (by omega)
      calc complexity Boolean.interpretation (step ∘ state k)
          ≤ ((t + 1) + k * (2 * (t + 1))) + 2 * (t + 1) :=
            hcomp.trans (Nat.add_le_add hih hstep_cost)
        _ = (t + 1) + (k + 1) * (2 * (t + 1)) := by ring
  have hfinal := hstate m le_rfl
  have hsel : single (fun x : Fin m → Bool ↦
        decide (t ≤ (Finset.univ.filter fun i : Fin m ↦ x i = true).card)) =
      fun x ↦ state m x ∘ fun _ : Fin 1 ↦ Fin.natAdd m ⟨t, Nat.lt_succ_self t⟩ := by
    funext x _
    simp only [single, Function.comp_apply, state, Fin.append_right, dp]
    refine congrArg (fun c ↦ decide (t ≤ c)) (congrArg Finset.card ?_)
    ext i
    simp
  rw [hsel]
  have hwire := complexity_comp_le (I := Boolean.interpretation) (state m)
    (fun y ↦ y ∘ fun _ : Fin 1 ↦ Fin.natAdd m ⟨t, Nat.lt_succ_self t⟩)
  rw [complexity_wiring, add_zero] at hwire
  exact hwire.trans hfinal

/-! ### Selection-sort factorization of permutations -/

/-- Remaining permutation after fixing the first `k` coordinates by selection-sort swaps. -/
private def remPerm {n : ℕ} : ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, π => π
  | k + 1, π =>
    if hk : k < n then
      let σ := remPerm k π
      Equiv.swap ⟨k, hk⟩ (σ ⟨k, hk⟩) * σ
    else remPerm k π

private theorem remPerm_fix_lt {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ k ≤ n, ∀ j : Fin n, j.1 < k → remPerm k π j = j := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro hk j hj
    have hkn : k < n := by omega
    simp only [remPerm, hkn, ↓reduceDIte, Equiv.Perm.mul_apply]
    set σ := remPerm k π
    by_cases hjk : j.1 < k
    · have hfix := ih (by omega) j hjk
      rw [hfix]
      have hne1 : j ≠ ⟨k, hkn⟩ := fun h ↦ by
        have : j.1 = k := congrArg Fin.val h
        omega
      have hne2 : j ≠ σ ⟨k, hkn⟩ := fun h ↦
        hne1 (σ.injective (by rw [hfix, h]))
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · have hjeq : j = ⟨k, hkn⟩ := Fin.ext (show j.1 = k by omega)
      rw [hjeq, Equiv.swap_apply_right]

private theorem remPerm_n {n : ℕ} (π : Equiv.Perm (Fin n)) : remPerm n π = 1 :=
  Equiv.ext fun j ↦ remPerm_fix_lt π n le_rfl j j.2

private theorem remPerm_step {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    remPerm k π = Equiv.swap ⟨k, hk⟩ (remPerm k π ⟨k, hk⟩) * remPerm (k + 1) π := by
  simp only [remPerm, hk, ↓reduceDIte, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- The `(a, b)` entry of the permutation matrix of `Equiv.swap i (σ i) * σ` expressed directly
in terms of the entries of `σ`. -/
private theorem swap_mul_matrix_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (i a b : Fin n) :
    decide ((Equiv.swap i (σ i) * σ) a = b) =
      if b = i then decide (a = i)
      else (decide (σ i = b) && decide (σ a = i)) ||
           (!decide (σ i = b) && decide (σ a = b)) := by
  by_cases hbi : b = i
  · subst hbi
    simp only [↓reduceIte, Equiv.Perm.mul_apply]
    have hiff : Equiv.swap b (σ b) (σ a) = b ↔ a = b := by
      conv_lhs => rhs; rw [← Equiv.swap_apply_right b (σ b)]
      constructor
      · intro h; exact σ.injective ((Equiv.swap b (σ b)).injective h)
      · rintro rfl; rfl
    simp [hiff]
  · simp only [hbi, ↓reduceIte, Equiv.Perm.mul_apply]
    by_cases hσib : σ i = b
    · simp only [hσib, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      have hiff : Equiv.swap i b (σ a) = b ↔ σ a = i := by
        conv_lhs => rhs; rw [← Equiv.swap_apply_left i b]
        exact (Equiv.swap i b).injective.eq_iff
      simp [hiff]
    · simp only [hσib, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
      have hiff : Equiv.swap i (σ i) (σ a) = b ↔ σ a = b := by
        have h1 : Equiv.swap i (σ i) b = b := Equiv.swap_apply_of_ne_of_ne hbi (Ne.symm hσib)
        conv_lhs => rhs; rw [← h1]
        exact (Equiv.swap i (σ i)).injective.eq_iff
      simp [hiff]

open Cslib.Circuits in
/-- **Theorem 3 (Circuits of size `n^{O(s)}` for sensitivity-`s` functions on `S_n`)**:
For every `n ≥ 2` and every Boolean function `f : Equiv.Perm (Fin n) → Bool` with sensitivity
`s = permSensitivity f ≥ 1`, there is a De Morgan Boolean circuit `c` on `n²` inputs computing
`f` on all permutation matrices with `c.size ≤ n ^ (24 * s)`. -/
theorem theorem_3_circuit_of_low_sensitivity {n : ℕ} (hn : 2 ≤ n)
    (f : Equiv.Perm (Fin n) → Bool) (hs : 1 ≤ permSensitivity f) :
    ∃ c : Circuit Boolean.signature (n * n) 1,
      (∀ π : Equiv.Perm (Fin n), c.eval Boolean.interpretation (permMatrixInput π) 0 = f π) ∧
      c.size ≤ n ^ (24 * permSensitivity f) := by
  classical
  set s := permSensitivity f
  set R := 6 * s
  let B := cayleyBall (1 : Equiv.Perm (Fin n)) R
  let B' := cayleyBall (1 : Equiv.Perm (Fin n)) (R + 1)
  have hBcard : B.card ≤ n ^ (12 * s) := by
    have h := card_cayleyBall_le (n := n) (by omega) R
    have heq : 2 * R = 12 * s := by omega
    rwa [heq] at h
  have hB'card : B'.card ≤ n ^ (12 * s + 2) := by
    have h := card_cayleyBall_le (n := n) (by omega) (R + 1)
    have heq : 2 * (R + 1) = 12 * s + 2 := by omega
    rwa [heq] at h
  -- Step 1: Forward pass computing all `n` pivot rows `allRows π : Fin (n * n) → Bool`
  let allRows (π : Equiv.Perm (Fin n)) : Cslib.BitString (n * n) :=
    fun p ↦ decide (remPerm (finProdFinEquiv.symm p).1.1 π (finProdFinEquiv.symm p).1 =
      (finProdFinEquiv.symm p).2)
  let fwdTarget (k : ℕ) (π : Equiv.Perm (Fin n)) : Fin (k * n + n * n) → Bool :=
    Fin.append
      (fun p : Fin (k * n) ↦
        if hk : (finProdFinEquiv.symm p).1.1 < n then
          decide (remPerm (finProdFinEquiv.symm p).1.1 π
            ⟨(finProdFinEquiv.symm p).1.1, hk⟩ = (finProdFinEquiv.symm p).2)
        else false)
      (permMatrixInput (remPerm k π))
  have hfwd : ∀ k ≤ n,
      ∃ c : Circuit Boolean.signature (n * n) (k * n + n * n),
        (∀ π : Equiv.Perm (Fin n),
          c.eval Boolean.interpretation (permMatrixInput π) = fwdTarget k π) ∧
        c.size ≤ k * (5 * n * n) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Circuit.wiring Boolean.signature (fun p : Fin (0 * n + n * n) ↦
          ⟨p.1, by simpa using p.2⟩), fun π ↦ ?_, by simp⟩
      funext p
      simp only [Circuit.eval_wiring, Function.comp_apply, fwdTarget]
      have hp : p = Fin.natAdd (0 * n) ⟨p.1, by simpa using p.2⟩ := Fin.ext (by simp)
      conv_rhs => rw [hp, Fin.append_right]
      rfl
    | succ k ih =>
      obtain ⟨cPrev, hcPrev, hsizePrev⟩ := ih (by omega)
      have hkn : k < n := by omega
      let i : Fin n := ⟨k, hkn⟩
      -- Build a single step circuit `stepFun`
      let stepFun (z : Fin (k * n + n * n) → Bool) : Fin ((k + 1) * n + n * n) → Bool :=
        Fin.append
          (fun p : Fin ((k + 1) * n) ↦
            let q := finProdFinEquiv.symm p
            if hq : q.1.1 < k then
              z (Fin.castAdd (n * n) (finProdFinEquiv (⟨q.1.1, hq⟩, q.2)))
            else
              z (Fin.natAdd (k * n) (finProdFinEquiv (i, q.2))))
          (fun p : Fin (n * n) ↦
            let a := (finProdFinEquiv.symm p).1
            let b := (finProdFinEquiv.symm p).2
            if b = i then decide (a = i)
            else (z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                  z (Fin.natAdd (k * n) (finProdFinEquiv (a, i)))) ||
                 (!z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                  z (Fin.natAdd (k * n) (finProdFinEquiv (a, b)))))
      have hstep_eval :
          ∀ π : Equiv.Perm (Fin n), stepFun (fwdTarget k π) = fwdTarget (k + 1) π := by
        intro π
        funext idx
        refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) idx
        · simp only [stepFun, fwdTarget, Fin.append_left]
          set q := finProdFinEquiv.symm p
          by_cases hq : q.1.1 < k
          · simp only [hq, ↓reduceDIte, Equiv.symm_apply_apply]
          · have hqk : q.1.1 = k := by have := q.1.2; omega
            have hqlt : q.1.1 < n := by omega
            simp only [hq, ↓reduceDIte, Fin.append_right, permMatrixInput,
              Equiv.symm_apply_apply, hqlt, i]
            simp only [hqk]
        · simp only [stepFun, fwdTarget, Fin.append_right, permMatrixInput, Equiv.symm_apply_apply]
          simp only [remPerm, hkn, ↓reduceDIte]
          exact (swap_mul_matrix_entry (remPerm k π) i _ _).symm
      have hstep_cost : complexity Boolean.interpretation stepFun ≤ 5 * n * n := by
        have h1 := complexity_append_le (I := Boolean.interpretation)
          (fun z : Fin (k * n + n * n) → Bool ↦ z ∘ fun p : Fin ((k + 1) * n) ↦
            let q := finProdFinEquiv.symm p
            if hq : q.1.1 < k then Fin.castAdd (n * n) (finProdFinEquiv (⟨q.1.1, hq⟩, q.2))
            else Fin.natAdd (k * n) (finProdFinEquiv (i, q.2)))
          (fun z (p : Fin (n * n)) ↦
            let a := (finProdFinEquiv.symm p).1
            let b := (finProdFinEquiv.symm p).2
            if b = i then decide (a = i)
            else (z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                  z (Fin.natAdd (k * n) (finProdFinEquiv (a, i)))) ||
                 (!z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                  z (Fin.natAdd (k * n) (finProdFinEquiv (a, b)))))
        have hwire : complexity Boolean.interpretation
            (fun z : Fin (k * n + n * n) → Bool ↦ z ∘ fun p : Fin ((k + 1) * n) ↦
              let q := finProdFinEquiv.symm p
              if hq : q.1.1 < k then Fin.castAdd (n * n) (finProdFinEquiv (⟨q.1.1, hq⟩, q.2))
              else Fin.natAdd (k * n) (finProdFinEquiv (i, q.2))) = 0 := by
          have h0 := ecomplexity_wiring (I := Boolean.interpretation)
            (fun p : Fin ((k + 1) * n) ↦
              let q := finProdFinEquiv.symm p
              if hq : q.1.1 < k then Fin.castAdd (n * n) (finProdFinEquiv (⟨q.1.1, hq⟩, q.2))
              else Fin.natAdd (k * n) (finProdFinEquiv (i, q.2)))
          rw [← natCast_complexity] at h0
          exact_mod_cast h0
        have hmat : complexity Boolean.interpretation
            (fun z (p : Fin (n * n)) ↦
              let a := (finProdFinEquiv.symm p).1
              let b := (finProdFinEquiv.symm p).2
              if b = i then decide (a = i)
              else (z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                    z (Fin.natAdd (k * n) (finProdFinEquiv (a, i)))) ||
                   (!z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                    z (Fin.natAdd (k * n) (finProdFinEquiv (a, b))))) ≤ (n * n) * 5 := by
          refine complexity_pi_le
            (F := fun (p : Fin (n * n)) (z : Fin (k * n + n * n) → Bool) ↦
              let a := (finProdFinEquiv.symm p).1
              let b := (finProdFinEquiv.symm p).2
              if b = i then decide (a = i)
              else (z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                    z (Fin.natAdd (k * n) (finProdFinEquiv (a, i)))) ||
                   (!z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                    z (Fin.natAdd (k * n) (finProdFinEquiv (a, b)))))
            (B := 5) fun p ↦ ?_
          dsimp only
          set a := (finProdFinEquiv.symm p).1
          set b := (finProdFinEquiv.symm p).2
          by_cases hbi : b = i
          · simp only [hbi, ↓reduceIte]
            exact (complexity_const_single _ _).trans (by norm_num)
          · simp only [hbi, ↓reduceIte]
            have h_or := Boolean.complexity_or_le
              (fun z : Fin (k * n + n * n) → Bool ↦
                z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                z (Fin.natAdd (k * n) (finProdFinEquiv (a, i))))
              (fun z : Fin (k * n + n * n) → Bool ↦
                !z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                z (Fin.natAdd (k * n) (finProdFinEquiv (a, b))))
            have h_and1 := Boolean.complexity_and_le
              (fun z : Fin (k * n + n * n) → Bool ↦
                z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))))
              (fun z : Fin (k * n + n * n) → Bool ↦
                z (Fin.natAdd (k * n) (finProdFinEquiv (a, i))))
            have h_and2 := Boolean.complexity_and_le
              (fun z : Fin (k * n + n * n) → Bool ↦
                !z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))))
              (fun z : Fin (k * n + n * n) → Bool ↦
                z (Fin.natAdd (k * n) (finProdFinEquiv (a, b))))
            have h_not := Boolean.complexity_not_le
              (fun z : Fin (k * n + n * n) → Bool ↦
                z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))))
            rw [complexity_proj_single, complexity_proj_single] at h_and1
            rw [complexity_proj_single] at h_not
            rw [complexity_proj_single] at h_and2
            omega
        have heq_step : stepFun = fun z ↦ Fin.append
            (z ∘ fun p : Fin ((k + 1) * n) ↦
              let q := finProdFinEquiv.symm p
              if hq : q.1.1 < k then Fin.castAdd (n * n) (finProdFinEquiv (⟨q.1.1, hq⟩, q.2))
              else Fin.natAdd (k * n) (finProdFinEquiv (i, q.2)))
            (fun p : Fin (n * n) ↦
              let a := (finProdFinEquiv.symm p).1
              let b := (finProdFinEquiv.symm p).2
              if b = i then decide (a = i)
              else (z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                    z (Fin.natAdd (k * n) (finProdFinEquiv (a, i)))) ||
                   (!z (Fin.natAdd (k * n) (finProdFinEquiv (i, b))) &&
                    z (Fin.natAdd (k * n) (finProdFinEquiv (a, b))))) := by
          funext z idx
          refine Fin.addCases (fun p ↦ ?_) (fun p ↦ ?_) idx
          · simp only [stepFun, Fin.append_left, Function.comp_apply]
            split_ifs <;> rfl
          · simp only [stepFun, Fin.append_right]
        rw [heq_step]
        calc complexity Boolean.interpretation _
            ≤ 0 + (n * n) * 5 := h1.trans (Nat.add_le_add hwire.le hmat)
          _ = 5 * n * n := by ring
      obtain ⟨cStep, hcStep, hsizeStep⟩ :=
        (complexity_le_iff (I := Boolean.interpretation)).mp hstep_cost
      refine ⟨cStep.comp cPrev, fun π ↦ ?_, ?_⟩
      · rw [Circuit.eval_comp, hcPrev π, hcStep, hstep_eval π]
      · rw [Circuit.size_comp]
        calc cPrev.size + cStep.size ≤ k * (5 * n * n) + 5 * n * n :=
              Nat.add_le_add hsizePrev hsizeStep
          _ = (k + 1) * (5 * n * n) := by ring
  obtain ⟨cFwdRaw, hcFwdRaw, hsizeFwdRaw⟩ := hfwd n le_rfl
  let cFwd : Circuit Boolean.signature (n * n) (n * n) :=
    (Circuit.wiring Boolean.signature (Fin.castAdd (n * n))).comp cFwdRaw
  have hcFwd : ∀ π, cFwd.eval Boolean.interpretation (permMatrixInput π) = allRows π := by
    intro π
    funext p
    simp only [cFwd, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, hcFwdRaw π,
      fwdTarget, Fin.append_left, allRows]
    have hlt : (finProdFinEquiv.symm p).1.1 < n := (finProdFinEquiv.symm p).1.2
    simp only [hlt, ↓reduceDIte, Fin.eta]
  have hsizeFwd : cFwd.size ≤ 5 * n ^ 3 := by
    simp only [cFwd, Circuit.size_comp, Circuit.size_wiring, add_zero]
    exact hsizeFwdRaw.trans_eq (by ring)
  -- Step 2: Backward DP on `B = cayleyBall 1 R`
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp)).symm
  let eB' : Fin B'.card ≃ B' := (Fintype.equivFinOfCardEq (by simp)).symm
  let bwdTarget (d : ℕ) (π : Equiv.Perm (Fin n)) : Fin (n * n + B.card) → Bool :=
    Fin.append (allRows π) (fun idx : Fin B.card ↦ f ((eB idx).1 * remPerm (n - d) π))
  let majCost : ℕ := (s + 2) + (2 * s + 1) * (2 * (s + 2))
  let stepCost : ℕ := B'.card * majCost + B.card * (2 * n + 1)
  have hbwd : ∀ d ≤ n,
      ∃ c : Circuit Boolean.signature (n * n) (n * n + B.card),
        (∀ π : Equiv.Perm (Fin n),
          c.eval Boolean.interpretation (allRows π) = bwdTarget d π) ∧
        c.size ≤ B.card + d * stepCost := by
    intro d hd
    induction d with
    | zero =>
      have h0_cost : complexity Boolean.interpretation
          (fun x : Fin (n * n) → Bool ↦ Fin.append x (fun idx : Fin B.card ↦ f (eB idx).1)) ≤
          B.card := by
        have h1 := complexity_append_le (I := Boolean.interpretation)
          (fun x : Fin (n * n) → Bool ↦ x)
          (fun (_ : Fin (n * n) → Bool) (idx : Fin B.card) ↦ f (eB idx).1)
        have hwire : complexity Boolean.interpretation (fun x : Fin (n * n) → Bool ↦ x) = 0 := by
          have heq : (fun x : Fin (n * n) → Bool ↦ x) = fun x ↦ x ∘ id := rfl
          rw [heq]
          have h0 := ecomplexity_wiring (I := Boolean.interpretation)
            (id : Fin (n * n) → Fin (n * n))
          rw [← natCast_complexity] at h0
          exact_mod_cast h0
        have hconst : complexity Boolean.interpretation
            (fun (_ : Fin (n * n) → Bool) (idx : Fin B.card) ↦ f (eB idx).1) ≤ B.card * 1 :=
          complexity_pi_le
            (F := fun (idx : Fin B.card) (_ : Fin (n * n) → Bool) ↦ f (eB idx).1)
            (B := 1) fun idx ↦ complexity_const_single (n * n) (f (eB idx).1)
        simpa [hwire] using h1.trans (Nat.add_le_add_left hconst _)
      obtain ⟨c0, hc0, hsize0⟩ := (complexity_le_iff (I := Boolean.interpretation)).mp h0_cost
      refine ⟨c0, fun π ↦ ?_, by simpa using hsize0⟩
      rw [hc0]
      funext idx
      refine Fin.addCases (fun p ↦ ?_) (fun idx ↦ ?_) idx
      · simp [bwdTarget]
      · simp [bwdTarget, remPerm_n]
    | succ d ih =>
      obtain ⟨cPrev, hcPrev, hsizePrev⟩ := ih (by omega)
      set k := n - (d + 1)
      have hkn : k < n := by omega
      have hkp1 : n - d = k + 1 := by omega
      let i : Fin n := ⟨k, hkn⟩
      -- Substep 2a: extend `B → B'` using majority vote on `2s + 1` fixed left-swaps
      let extEntry (β : B') (z : Fin (n * n + B.card) → Bool) : Bool :=
        if hβ : β.1 ∈ B then
          z (Fin.natAdd (n * n) (eB.symm ⟨β.1, hβ⟩))
        else
          have hdist : 6 * s + 1 ≤ cayleyDist 1 β.1 := by
            have hnot : ¬(cayleyDist 1 β.1 ≤ 6 * s) := fun h ↦ hβ (mem_cayleyBall.mpr h)
            omega
          let hswaps := exists_disjoint_reducing_swaps hdist
          let a := Classical.choose hswaps
          let b := Classical.choose (Classical.choose_spec hswaps)
          majorityVote fun r ↦
            have hmem : Equiv.swap (a r) (b r) * β.1 ∈ B := by
              have hspec := Classical.choose_spec (Classical.choose_spec hswaps)
              have hle : cayleyDist 1 β.1 ≤ R + 1 := mem_cayleyBall.mp β.2
              have hred : cayleyDist 1 (Equiv.swap (a r) (b r) * β.1) + 1 = cayleyDist 1 β.1 :=
                hspec.2.2.2 r
              exact mem_cayleyBall.mpr (by omega)
            z (Fin.natAdd (n * n) (eB.symm ⟨Equiv.swap (a r) (b r) * β.1, hmem⟩))
      let extFun (z : Fin (n * n + B.card) → Bool) : Fin (n * n + B'.card) → Bool :=
        Fin.append (z ∘ Fin.castAdd B.card) (fun j : Fin B'.card ↦ extEntry (eB' j) z)
      have hext_eval : ∀ π : Equiv.Perm (Fin n),
          extFun (bwdTarget d π) =
            Fin.append (allRows π) (fun j : Fin B'.card ↦ f ((eB' j).1 * remPerm (k + 1) π)) := by
        intro π
        funext idx
        refine Fin.addCases (fun p ↦ ?_) (fun j ↦ ?_) idx
        · simp [extFun, bwdTarget]
        · simp only [extFun, Fin.append_right, extEntry]
          set β := eB' j
          by_cases hβ : β.1 ∈ B
          · simp only [hβ, ↓reduceDIte, bwdTarget, Fin.append_right, Equiv.apply_symm_apply, hkp1]
          · simp only [hβ, ↓reduceDIte, bwdTarget, Fin.append_right, Equiv.apply_symm_apply, hkp1]
            have hdist : 6 * s + 1 ≤ cayleyDist 1 β.1 := by
              have hnot : ¬(cayleyDist 1 β.1 ≤ 6 * s) := fun h ↦ hβ (mem_cayleyBall.mpr h)
              omega
            let hswaps := exists_disjoint_reducing_swaps hdist
            let a := Classical.choose hswaps
            let b := Classical.choose (Classical.choose_spec hswaps)
            have hspec := Classical.choose_spec (Classical.choose_spec hswaps)
            have hmul : (fun r ↦ f ((Equiv.swap (a r) (b r) * β.1) * remPerm (k + 1) π)) =
                fun r ↦ f (Equiv.swap (a r) (b r) * (β.1 * remPerm (k + 1) π)) := by
              funext r; rw [mul_assoc]
            rw [hmul]
            exact majorityVote_left_swaps_eq le_rfl (β.1 * remPerm (k + 1) π) a b
              hspec.1 hspec.2.1
      have hext_cost : complexity Boolean.interpretation extFun ≤ B'.card * majCost := by
        have h1 := complexity_append_le (I := Boolean.interpretation)
          (fun z : Fin (n * n + B.card) → Bool ↦ z ∘ Fin.castAdd B.card)
          (fun z (j : Fin B'.card) ↦ extEntry (eB' j) z)
        have hwire : complexity Boolean.interpretation
            (fun z : Fin (n * n + B.card) → Bool ↦ z ∘ Fin.castAdd B.card) = 0 := by
          have h0 := ecomplexity_wiring (I := Boolean.interpretation)
            (Fin.castAdd B.card : Fin (n * n) → Fin (n * n + B.card))
          rw [← natCast_complexity] at h0
          exact_mod_cast h0
        have hext_pi : complexity Boolean.interpretation
            (fun z (j : Fin B'.card) ↦ extEntry (eB' j) z) ≤ B'.card * majCost := by
          refine complexity_pi_le (F := fun j z ↦ extEntry (eB' j) z) (B := majCost) fun j ↦ ?_
          set β := eB' j
          by_cases hβ : β.1 ∈ B
          · have heq : (fun z ↦ extEntry β z) =
                fun z ↦ z (Fin.natAdd (n * n) (eB.symm ⟨β.1, hβ⟩)) := by
              funext z; simp [extEntry, hβ]
            rw [heq, complexity_proj_single]
            exact Nat.zero_le _
          · have hdist : 6 * s + 1 ≤ cayleyDist 1 β.1 := by
              have hnot : ¬(cayleyDist 1 β.1 ≤ 6 * s) := fun h ↦ hβ (mem_cayleyBall.mpr h)
              omega
            let hswaps := exists_disjoint_reducing_swaps hdist
            let a := Classical.choose hswaps
            let b := Classical.choose (Classical.choose_spec hswaps)
            let sel : Fin (2 * s + 1) → Fin (n * n + B.card) := fun r ↦
              have hmem : Equiv.swap (a r) (b r) * β.1 ∈ B := by
                have hspec := Classical.choose_spec (Classical.choose_spec hswaps)
                have hle : cayleyDist 1 β.1 ≤ R + 1 := mem_cayleyBall.mp β.2
                have hred : cayleyDist 1 (Equiv.swap (a r) (b r) * β.1) + 1 = cayleyDist 1 β.1 :=
                  hspec.2.2.2 r
                exact mem_cayleyBall.mpr (by omega)
              Fin.natAdd (n * n) (eB.symm ⟨Equiv.swap (a r) (b r) * β.1, hmem⟩)
            have heq : single (fun z ↦ extEntry β z) =
                (single fun v : Fin (2 * s + 1) → Bool ↦ majorityVote v) ∘ (fun z ↦ z ∘ sel) := by
              funext z _
              simp only [single, Function.comp_apply, extEntry, hβ, ↓reduceDIte, sel]
              rfl
            rw [heq]
            have hcomp := complexity_comp_le (I := Boolean.interpretation)
              (fun z : Fin (n * n + B.card) → Bool ↦ z ∘ sel)
              (single fun v : Fin (2 * s + 1) → Bool ↦ majorityVote v)
            have hwire' : complexity Boolean.interpretation
                (fun z : Fin (n * n + B.card) → Bool ↦ z ∘ sel) = 0 := by
              have h0 := ecomplexity_wiring (I := Boolean.interpretation) sel
              rw [← natCast_complexity] at h0
              exact_mod_cast h0
            have hmaj := complexity_threshold_le (2 * s + 1) (s + 1)
            simpa [hwire', majCost, majorityVote] using hcomp.trans (Nat.add_le_add_left hmaj _)
        simpa [hwire] using h1.trans (Nat.add_le_add_left hext_pi _)
      -- Substep 2b: multiplex `B' × row_k → B`
      let muxEntry (α : B) (w : Fin (n * n + B'.card) → Bool) : Bool :=
        decide (∃ j ∈ (Finset.univ : Finset (Fin n)),
          (w (Fin.castAdd B'.card (finProdFinEquiv (i, j))) &&
           w (Fin.natAdd (n * n) (eB'.symm ⟨α.1 * Equiv.swap i j,
             mem_cayleyBall.mpr ((cayleyDist_mul_swap_le_add_one α.1 i j).trans
               (Nat.add_le_add_right (mem_cayleyBall.mp α.2) 1))⟩))) = true)
      let muxFun (w : Fin (n * n + B'.card) → Bool) : Fin (n * n + B.card) → Bool :=
        Fin.append (w ∘ Fin.castAdd B'.card) (fun idx : Fin B.card ↦ muxEntry (eB idx) w)
      have hmux_eval : ∀ π : Equiv.Perm (Fin n),
          muxFun (Fin.append (allRows π)
            (fun j : Fin B'.card ↦ f ((eB' j).1 * remPerm (k + 1) π))) = bwdTarget (d + 1) π := by
        intro π
        funext idx
        refine Fin.addCases (fun p ↦ ?_) (fun idx ↦ ?_) idx
        · simp [muxFun, bwdTarget]
        · simp only [muxFun, bwdTarget, Fin.append_right, muxEntry, Fin.append_left,
            allRows, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          set j₀ := remPerm k π i
          have hiff : (∃ j ∈ (Finset.univ : Finset (Fin n)),
              (decide (remPerm k π i = j) &&
               f ((eB idx).1 * Equiv.swap i j * remPerm (k + 1) π)) = true) ↔
              f ((eB idx).1 * remPerm k π) = true := by
            constructor
            · rintro ⟨j, -, hj⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
              rw [remPerm_step π hkn, ← mul_assoc, hj.1]
              exact hj.2
            · intro hftrue
              refine ⟨j₀, mem_univ _, ?_⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq, j₀, true_and]
              rw [remPerm_step π hkn, ← mul_assoc] at hftrue
              exact hftrue
          have hdec : decide (∃ j ∈ (Finset.univ : Finset (Fin n)),
              (decide (remPerm k π i = j) &&
               f ((eB idx).1 * Equiv.swap i j * remPerm (k + 1) π)) = true) =
              decide (f ((eB idx).1 * remPerm k π) = true) := decide_eq_decide.mpr hiff
          simpa [i, k] using hdec
      have hmux_cost : complexity Boolean.interpretation muxFun ≤ B.card * (2 * n + 1) := by
        have h1 := complexity_append_le (I := Boolean.interpretation)
          (fun w : Fin (n * n + B'.card) → Bool ↦ w ∘ Fin.castAdd B'.card)
          (fun w (idx : Fin B.card) ↦ muxEntry (eB idx) w)
        have hwire : complexity Boolean.interpretation
            (fun w : Fin (n * n + B'.card) → Bool ↦ w ∘ Fin.castAdd B'.card) = 0 := by
          have h0 := ecomplexity_wiring (I := Boolean.interpretation)
            (Fin.castAdd B'.card : Fin (n * n) → Fin (n * n + B'.card))
          rw [← natCast_complexity] at h0
          exact_mod_cast h0
        have hmux_pi : complexity Boolean.interpretation
            (fun w (idx : Fin B.card) ↦ muxEntry (eB idx) w) ≤ B.card * (2 * n + 1) := by
          refine complexity_pi_le (F := fun idx w ↦ muxEntry (eB idx) w)
            (B := 2 * n + 1) fun idx ↦ ?_
          have h := Boolean.complexity_decide_exists_mem_le (Finset.univ : Finset (Fin n))
            (fun j w ↦
              w (Fin.castAdd B'.card (finProdFinEquiv (i, j))) &&
              w (Fin.natAdd (n * n) (eB'.symm ⟨(eB idx).1 * Equiv.swap i j,
                mem_cayleyBall.mpr ((cayleyDist_mul_swap_le_add_one (eB idx).1 i j).trans
                  (Nat.add_le_add_right (mem_cayleyBall.mp (eB idx).2) 1))⟩)))
            (c := 1) fun j _ ↦ by
              have hand := Boolean.complexity_and_le
                (fun w : Fin (n * n + B'.card) → Bool ↦
                  w (Fin.castAdd B'.card (finProdFinEquiv (i, j))))
                (fun w : Fin (n * n + B'.card) → Bool ↦
                  w (Fin.natAdd (n * n) (eB'.symm ⟨(eB idx).1 * Equiv.swap i j,
                    mem_cayleyBall.mpr ((cayleyDist_mul_swap_le_add_one (eB idx).1 i j).trans
                      (Nat.add_le_add_right (mem_cayleyBall.mp (eB idx).2) 1))⟩)))
              rw [complexity_proj_single, complexity_proj_single] at hand
              exact hand
          simpa [muxEntry, mul_comm] using h
        simpa [hwire] using h1.trans (Nat.add_le_add_left hmux_pi _)
      obtain ⟨cExt, hcExt, hsizeExt⟩ :=
        (complexity_le_iff (I := Boolean.interpretation)).mp hext_cost
      obtain ⟨cMux, hcMux, hsizeMux⟩ :=
        (complexity_le_iff (I := Boolean.interpretation)).mp hmux_cost
      refine ⟨cMux.comp (cExt.comp cPrev), fun π ↦ ?_, ?_⟩
      · rw [Circuit.eval_comp, Circuit.eval_comp, hcPrev π, hcExt, hext_eval π, hcMux, hmux_eval π]
      · simp only [Circuit.size_comp]
        calc cPrev.size + cExt.size + cMux.size
            ≤ (B.card + d * stepCost) + B'.card * majCost + B.card * (2 * n + 1) :=
              Nat.add_le_add (Nat.add_le_add hsizePrev hsizeExt) hsizeMux
          _ = B.card + (d + 1) * stepCost := by simp only [stepCost]; ring
  obtain ⟨cBwd, hcBwd, hsizeBwd⟩ := hbwd n le_rfl
  have h1mem : (1 : Equiv.Perm (Fin n)) ∈ B := mem_cayleyBall.mpr (by simp)
  let cOut : Circuit Boolean.signature (n * n + B.card) 1 :=
    Circuit.wiring Boolean.signature (fun _ : Fin 1 ↦ Fin.natAdd (n * n) (eB.symm ⟨1, h1mem⟩))
  let cFinal : Circuit Boolean.signature (n * n) 1 := cOut.comp (cBwd.comp cFwd)
  refine ⟨cFinal, fun π ↦ ?_, ?_⟩
  · simp only [cFinal, cOut, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      hcFwd π, hcBwd π, bwdTarget, Fin.append_right, Equiv.apply_symm_apply, Nat.sub_self,
      remPerm, one_mul]
  · -- Final arithmetic bound: `5*n^3 + |B| + n*(|B'|*majCost + |B|*(2*n + 1)) ≤ n^(24*s)`
    have htotal : cFinal.size ≤ 5 * n ^ 3 + B.card + n * stepCost := by
      simp only [cFinal, cOut, Circuit.size_comp, Circuit.size_wiring, add_zero]
      omega
    have hs_pow : s + 2 ≤ n ^ (2 * s) := by
      have h2 : ∀ t, 1 ≤ t → t + 2 ≤ 2 ^ (2 * t) := by
        intro t
        induction t with
        | zero => intro ht; omega
        | succ k ih =>
          intro _
          cases k with
          | zero => norm_num
          | succ k =>
            have hih := ih (by omega)
            have : 2 ^ (2 * (k + 1 + 1)) = 4 * 2 ^ (2 * (k + 1)) := by
              rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, pow_add]; ring
            omega
      exact (h2 s hs).trans (Nat.pow_le_pow_left hn (2 * s))
    have hmaj_le : majCost ≤ 5 * n ^ (4 * s) := by
      have h1 : majCost ≤ 5 * (s + 2) ^ 2 := by
        simp only [majCost]
        nlinarith
      have h2 : (s + 2) ^ 2 ≤ (n ^ (2 * s)) ^ 2 := Nat.pow_le_pow_left hs_pow 2
      rw [← pow_mul, show 2 * s * 2 = 4 * s by ring] at h2
      exact h1.trans (Nat.mul_le_mul_left 5 h2)
    have h2n1 : 2 * n + 1 ≤ 3 * n := by omega
    have hstep_le : stepCost ≤ 8 * n ^ (16 * s + 2) := by
      have h1 : B'.card * majCost ≤ n ^ (12 * s + 2) * (5 * n ^ (4 * s)) :=
        Nat.mul_le_mul hB'card hmaj_le
      have h1' : n ^ (12 * s + 2) * (5 * n ^ (4 * s)) = 5 * n ^ (16 * s + 2) := by
        rw [mul_left_comm, ← pow_add]
        congr 2; omega
      have h2 : B.card * (2 * n + 1) ≤ n ^ (12 * s) * (3 * n) :=
        Nat.mul_le_mul hBcard h2n1
      have h2' : n ^ (12 * s) * (3 * n) ≤ 3 * n ^ (16 * s + 2) := by
        have hpow : n ^ (12 * s) * n ≤ n ^ (16 * s + 2) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        linarith
      simp only [stepCost]
      omega
    have hfin1 : 5 * n ^ 3 + B.card + n * stepCost ≤ 14 * n ^ (16 * s + 3) := by
      have ha : 5 * n ^ 3 ≤ 5 * n ^ (16 * s + 3) :=
        Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by omega) (by omega))
      have hb : B.card ≤ n ^ (16 * s + 3) :=
        hBcard.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hc : n * stepCost ≤ 8 * n ^ (16 * s + 3) := by
        have := Nat.mul_le_mul_left n hstep_le
        calc n * stepCost ≤ n * (8 * n ^ (16 * s + 2)) := this
          _ = 8 * (n ^ (16 * s + 2) * n) := by ring
          _ = 8 * n ^ (16 * s + 3) := by rw [← pow_succ]
      omega
    have h14 : 14 ≤ n ^ 4 := by
      have : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
      omega
    have hfin2 : 14 * n ^ (16 * s + 3) ≤ n ^ (24 * s) := by
      calc 14 * n ^ (16 * s + 3)
          ≤ n ^ 4 * n ^ (16 * s + 3) := Nat.mul_le_mul_right _ h14
        _ = n ^ (16 * s + 7) := by rw [← pow_add]; congr 1; omega
        _ ≤ n ^ (24 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    exact htotal.trans (hfin1.trans hfin2)

end Papers.lipics_itcs_2021_87
