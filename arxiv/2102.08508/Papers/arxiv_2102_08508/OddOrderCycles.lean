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

public import Papers.arxiv_2102_08508.OddOrderExponential

import Mathlib.Data.Finset.Sort

/-!
# Odd-Order Single-Index Cyclic Factor Enumeration and Generating Function

This module formalizes Section 3.3 (Theorems 3.5 and 3.6) of Tongyuan Zhao, Yue Sun, and Feng Zhao,
*Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».oddCycleFactorCount_one_eq_sum_oddOrderSpiroCount`: single-cycle plus
  odd-order complement convolution for $p_{n,d}(1, j)$.
* `Papers.«arxiv-2102.08508».oddCycleTypeFinset`,
  `Papers.«arxiv-2102.08508».oddCycleFactorCount_one_eq_sum`,
  `Papers.«arxiv-2102.08508».oddCycleFactorCount_one_eq_sum_int`: Theorem 3.5 (`\label{relofpnd}`).
* `Papers.«arxiv-2102.08508».oddCycleSingleGF_eq_mul_oddOrderSpiroGF`: generating-function
  factorization $P(t, x, y) = t x^2 y \cdot O(t, x + x y) \cdot U(t, x, y)$ for Theorem 3.6
  (`\label{pndxyz}`).

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 3.3, lines 670–772):
  Theorem 3.5 (`\label{relofpnd}`) and Theorem 3.6 (`\label{pndxyz}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm

/-! ### 1. Theorem 3.5 (`\label{relofpnd}`) and Theorem 3.6 (`\label{pndxyz}`) -/

private lemma hasCyclicFactor_cycleGluePerm_left_iff {N a b : ℕ} (S : Finset (Fin N))
    (hS : S.card = a) (hSc : Sᶜ.card = b) (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b))
    (x y z : Fin a) :
    HasCyclicFactor (cycleGluePerm S hS hSc σ₁ σ₂)
        [S.orderEmbOfFin hS x, S.orderEmbOfFin hS y, S.orderEmbOfFin hS z] ↔
      HasCyclicFactor σ₁ [x, y, z] := by
  simp only [hasCyclicFactor_triple_iff, cycleGluePerm_apply_left, ne_eq,
    (S.orderEmbOfFin hS).injective.eq_iff]

private lemma powerset_biUnion_range {α : Type*} [DecidableEq α] (A : Finset α) {m : ℕ}
    (hm : A.card < m) :
    A.powerset = (Finset.range m).biUnion A.powersetCard ∧
      (Finset.range m : Set ℕ).PairwiseDisjoint A.powersetCard :=
  ⟨by ext T; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun hT ↦ ⟨T.card, (Finset.card_le_card hT).trans_lt hm, hT, rfl⟩,
        fun ⟨_, _, hT, _⟩ ↦ hT⟩,
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)⟩

private lemma card_fin_filter_Icc {n a b k : ℕ} (hk1 : k = b + 1 - a)
    (hk2 : (k = 0 ∧ b < a) ∨ (b + 1 ≤ n ∧ a ≤ b + 1)) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ (x : ℕ) ∧ (x : ℕ) ≤ b).card = k := by
  rw [← Fintype.card_fin k, ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ ⟨(x : ℕ) - a, by
      have := (Finset.mem_filter.mp hx).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      have hv := congr_arg Fin.val h; change (x₁ : ℕ) - a = (x₂ : ℕ) - a at hv; omega))
    (fun y _ ↦ ⟨⟨(y : ℕ) + a, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a ≤ (y : ℕ) + a ∧ (y : ℕ) + a ≤ b; omega⟩,
      Fin.ext (by change (y : ℕ) + a - a = (y : ℕ); omega)⟩)

private lemma orderEmbOfFin_eq_of_card_lt {N k : ℕ} {S : Finset (Fin N)} (hS : S.card = k)
    {x : Fin N} (hx : x ∈ S) {idx : ℕ} (hcard : (S.filter (· < x)).card = idx) (hidx : idx < k) :
    S.orderEmbOfFin hS ⟨idx, hidx⟩ = x := by
  let i := (S.orderIsoOfFin hS).symm ⟨x, hx⟩
  have hi : S.orderEmbOfFin hS i = x :=
    congr_arg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)
  have hval : (i : ℕ) = idx := by
    have := card_filter_lt_orderEmbOfFin S hS i; rw [hi, hcard] at this; exact this.symm
  rwa [show (⟨idx, hidx⟩ : Fin k) = i from Fin.ext hval.symm]

private lemma card_single_cycle_spiro {m₁ m₂ d₀ : ℕ} (hoddM : Odd (m₁ + m₂ + 3))
    (hd₀_le : 2 * d₀ < m₁ + m₂ + 3) :
    ((Finset.univ.filter fun σ₁ : Perm (Fin (m₁ + m₂ + 3)) ↦
        (orbitFinset σ₁ ⟨0, by omega⟩).card = m₁ + m₂ + 3 ∧
          HasCyclicFactor σ₁ [⟨0, by omega⟩, ⟨m₁ + m₂ + 3 - 1, by omega⟩,
            ⟨m₁ + 1, by omega⟩]).filter fun a ↦ spiroStat a = d₀).card =
      symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1) ((m₁ + 1 : ℕ) : ℤ) := by
  have hcard := card_oddSingleCycle_hasCyclicFactor_eq_symmRefinedEulerian
    (n := m₁ + m₂ + 3) (d := d₀) (j := m₁ + 2) (by omega) hoddM (by omega) (by omega) hd₀_le
  rw [show ((m₁ + m₂ + 3 : ℕ) : ℤ) - 2 = ((m₁ + m₂ + 1 : ℕ) : ℤ) by omega,
    show ((m₁ + 2 : ℕ) : ℤ) - 1 = ((m₁ + 1 : ℕ) : ℤ) by omega] at hcard
  rw [← hcard, Finset.filter_filter]
  exact congr_arg Finset.card (Finset.filter_congr fun σ₁ _ ↦
    ⟨fun ⟨⟨ho, hcf⟩, hs⟩ ↦ ⟨ho, hs, hcf⟩, fun ⟨ho, hs, hcf⟩ ↦ ⟨⟨ho, hcf⟩, hs⟩⟩)

/-- Single-cycle plus odd-order complement decomposition of $p_{n,d}(1, j)$: splits
$\sigma \in \mathscr{O}_n$ with cyclic factor $1 n j$ into the cycle containing $n$ (of odd length
$m_1 + m_2 + 3$ and Spiro statistic $d_0$) and the remaining odd-order permutation on
$n - 3 - m_1 - m_2$ elements. -/
theorem oddCycleFactorCount_one_eq_sum_oddOrderSpiroCount {n d j : ℕ} (hn : 3 ≤ n)
    (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    oddCycleFactorCount n d 1 j =
      ∑ m₁ ∈ Finset.range (j - 1),
      ∑ m₂ ∈ (Finset.range (n - j)).filter (fun m₂ ↦ Even (m₁ + m₂)),
      ∑ d₀ ∈ Finset.Iic (min d ((m₁ + m₂ + 2) / 2)),
        (j - 2).choose m₁ * (n - j - 1).choose m₂ *
          oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) *
          symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1) ((m₁ + 1 : ℕ) : ℤ) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    oddCycleFactorCount_natCast (by omega) d le_rfl (by omega) (by omega) (by omega)]
  let x0 : Fin n := ⟨0, by omega⟩
  let xL : Fin n := ⟨n - 1, by omega⟩
  let xJ : Fin n := ⟨j - 1, by omega⟩
  let A₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ j - 2
  let A₂ : Finset (Fin n) := Finset.univ.filter fun x ↦ j ≤ (x : ℕ) ∧ (x : ℕ) ≤ n - 2
  have hA₁_card : A₁.card = j - 2 := card_fin_filter_Icc (by omega) (by omega)
  have hA₂_card : A₂.card = n - j - 1 := card_fin_filter_Icc (by omega) (by omega)
  let P : Finset (Finset (Fin n) × Finset (Fin n)) := A₁.powerset ×ˢ A₂.powerset
  have hmaps : ∀ σ ∈ (oddOrderPermFinset n).filter (fun σ ↦ spiroStat σ = d ∧
      HasCyclicFactor σ [x0, xL, xJ]),
      (orbitFinset σ xL ∩ A₁, orbitFinset σ xL ∩ A₂) ∈ P := fun σ _ ↦
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  obtain ⟨hpow₁, hdisj₁⟩ := powerset_biUnion_range A₁ (m := j - 1) (by omega)
  obtain ⟨hpow₂, hdisj₂⟩ := powerset_biUnion_range A₂ (m := n - j) (by omega)
  rw [show P = A₁.powerset ×ˢ A₂.powerset from rfl, Finset.sum_product, hpow₁,
    Finset.sum_biUnion hdisj₁]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hm₁_le : m₁ ≤ j - 2 := by have := Finset.mem_range.mp hm₁; omega
  have hsplit₂ : ∑ T₁ ∈ A₁.powersetCard m₁, ∑ T₂ ∈ A₂.powerset,
      (((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d ∧
          HasCyclicFactor σ [x0, xL, xJ]).filter fun σ ↦
        (orbitFinset σ xL ∩ A₁, orbitFinset σ xL ∩ A₂) = (T₁, T₂)).card =
      ∑ m₂ ∈ Finset.range (n - j), ∑ T₁ ∈ A₁.powersetCard m₁, ∑ T₂ ∈ A₂.powersetCard m₂,
        (((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d ∧
            HasCyclicFactor σ [x0, xL, xJ]).filter fun σ ↦
          (orbitFinset σ xL ∩ A₁, orbitFinset σ xL ∩ A₂) = (T₁, T₂)).card := by
    simp_rw [hpow₂, Finset.sum_biUnion hdisj₂]
    exact Finset.sum_comm
  rw [hsplit₂, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  have hm₂_le : m₂ ≤ n - j - 1 := by have := Finset.mem_range.mp hm₂; omega
  have hfib : ∀ T₁ ∈ A₁.powersetCard m₁, ∀ T₂ ∈ A₂.powersetCard m₂,
      (((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d ∧
          HasCyclicFactor σ [x0, xL, xJ]).filter fun σ ↦
        (orbitFinset σ xL ∩ A₁, orbitFinset σ xL ∩ A₂) = (T₁, T₂)).card =
      if Even (m₁ + m₂) then
        ∑ d₀ ∈ Finset.Iic (min d ((m₁ + m₂ + 2) / 2)),
          oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) *
            symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1) ((m₁ + 1 : ℕ) : ℤ)
      else 0 := by
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨hT₁A, hT₁c⟩ := Finset.mem_powersetCard.mp hT₁
    obtain ⟨hT₂A, hT₂c⟩ := Finset.mem_powersetCard.mp hT₂
    let B : Finset (Fin n) := {x0, xL, xJ}
    let S : Finset (Fin n) := B ∪ (T₁ ∪ T₂)
    have hdisj12 : _root_.Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have h1 := (Finset.mem_filter.mp (hT₁A hx₁)).2
      have h2 := (Finset.mem_filter.mp (hT₂A hx₂)).2
      omega
    have hdisjB : _root_.Disjoint B (T₁ ∪ T₂) := Finset.disjoint_left.mpr fun x hxB hxT ↦ by
      have hx0LJ : (x : ℕ) = 0 ∨ (x : ℕ) = n - 1 ∨ (x : ℕ) = j - 1 := by
        simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, x0, xL, xJ] at hxB
        exact hxB
      rcases Finset.mem_union.mp hxT with hx₁ | hx₂
      · have h1 := (Finset.mem_filter.mp (hT₁A hx₁)).2; omega
      · have h2 := (Finset.mem_filter.mp (hT₂A hx₂)).2; omega
    have hBc : B.card = 3 := by
      dsimp only [B, x0, xL, xJ]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_singleton]
    have hS : S.card = m₁ + m₂ + 3 := by
      rw [Finset.card_union_of_disjoint hdisjB, Finset.card_union_of_disjoint hdisj12, hBc,
        hT₁c, hT₂c]; omega
    have hSc : Sᶜ.card = n - 3 - m₁ - m₂ := by
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    have horb_eq : ∀ σ : Perm (Fin n), HasCyclicFactor σ [x0, xL, xJ] →
        (orbitFinset σ xL ∩ A₁ = T₁ ∧ orbitFinset σ xL ∩ A₂ = T₂ ↔ orbitFinset σ xL = S) := by
      intro σ hcf
      obtain ⟨_, _, _, h0L, hLJ⟩ := (hasCyclicFactor_triple_iff σ x0 xL xJ).mp hcf
      have hx0_mem : x0 ∈ orbitFinset σ xL :=
        (mem_orbitFinset_iff σ xL x0).mpr (SameCycle.symm ⟨1, by simpa using h0L⟩)
      have hxL_mem : xL ∈ orbitFinset σ xL := mem_orbitFinset_self σ xL
      have hxJ_mem : xJ ∈ orbitFinset σ xL :=
        (mem_orbitFinset_iff σ xL xJ).mpr ⟨1, by simpa using hLJ⟩
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hEq ↦ ⟨?_, ?_⟩⟩
      · ext x; simp only [S, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · by_cases h0 : x = x0; · exact Or.inl (Or.inl h0)
          by_cases hL : x = xL; · exact Or.inl (Or.inr (Or.inl hL))
          by_cases hJ : x = xJ; · exact Or.inl (Or.inr (Or.inr hJ))
          have hne0 : (x : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hneL : (x : ℕ) ≠ n - 1 := fun h ↦ hL (Fin.ext h)
          have hneJ : (x : ℕ) ≠ j - 1 := fun h ↦ hJ (Fin.ext h)
          by_cases hlt : (x : ℕ) ≤ j - 2
          · exact Or.inr (Or.inl (h1 ▸ Finset.mem_inter.mpr
              ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt⟩⟩))
          · exact Or.inr (Or.inr (h2 ▸ Finset.mem_inter.mpr
              ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩))
        · rcases hx with (rfl | rfl | rfl) | hx₁ | hx₂
          · exact hx0_mem
          · exact hxL_mem
          · exact hxJ_mem
          · exact (Finset.mem_inter.mp (h1.symm ▸ hx₁)).1
          · exact (Finset.mem_inter.mp (h2.symm ▸ hx₂)).1
      · rw [hEq]; ext x
        simp only [S, B, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨hxS, hxA⟩ ↦ ?_, fun hx₁ ↦ ⟨Or.inr (Or.inl hx₁), hT₁A hx₁⟩⟩
        have h1 := (Finset.mem_filter.mp hxA).2
        rcases hxS with (rfl | rfl | rfl) | hx₁ | hx₂
        · simp [x0] at h1
        · simp [xL] at h1; omega
        · simp [xJ] at h1; omega
        · exact hx₁
        · have h2 := (Finset.mem_filter.mp (hT₂A hx₂)).2; omega
      · rw [hEq]; ext x
        simp only [S, B, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨hxS, hxA⟩ ↦ ?_, fun hx₂ ↦ ⟨Or.inr (Or.inr hx₂), hT₂A hx₂⟩⟩
        have h2 := (Finset.mem_filter.mp hxA).2
        rcases hxS with (rfl | rfl | rfl) | hx₁ | hx₂
        · simp [x0] at h2; omega
        · simp [xL] at h2; omega
        · simp [xJ] at h2; omega
        · have h1 := (Finset.mem_filter.mp (hT₁A hx₁)).2; omega
        · exact hx₂
    by_cases heven : Even (m₁ + m₂)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h heven).elim]
      have hoddM : Odd (m₁ + m₂ + 3) := by obtain ⟨r, hr⟩ := heven; exact ⟨r + 1, by omega⟩
      let e₁ := S.orderEmbOfFin hS
      have h0_in : x0 ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hL_in : xL ∈ S := Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hJ_in : xJ ∈ S := Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have he₁_0 : e₁ ⟨0, by omega⟩ = x0 :=
        orderEmbOfFin_eq_of_card_lt hS h0_in (by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _; simp [Fin.lt_def, x0]) (by omega)
      have he₁_L : e₁ ⟨m₁ + m₂ + 3 - 1, by omega⟩ = xL :=
        orderEmbOfFin_eq_of_card_lt hS hL_in (by
          have hltL : S.filter (· < xL) = S.erase xL := by
            ext y; simp only [Finset.mem_filter, Finset.mem_erase, Fin.lt_def, ne_eq, Fin.ext_iff,
              xL]
            have := y.isLt
            exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨by omega, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, by omega⟩⟩
          rw [hltL, Finset.card_erase_of_mem hL_in, hS]) (by omega)
      have he₁_J : e₁ ⟨m₁ + 1, by omega⟩ = xJ :=
        orderEmbOfFin_eq_of_card_lt hS hJ_in (by
          have hltJ : S.filter (· < xJ) = insert x0 T₁ := by
            ext y; simp only [S, B, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Fin.lt_def, x0, xL, xJ]
            refine ⟨fun ⟨hyS, hlt⟩ ↦ ?_, fun hy ↦ ?_⟩
            · rcases hyS with (rfl | rfl | rfl) | hy₁ | hy₂
              · exact Or.inl rfl
              · simp at hlt; omega
              · simp at hlt
              · exact Or.inr hy₁
              · have h2 := (Finset.mem_filter.mp (hT₂A hy₂)).2; omega
            · rcases hy with rfl | hy₁
              · exact ⟨Or.inl (Or.inl rfl), by simp; omega⟩
              · have h1 := (Finset.mem_filter.mp (hT₁A hy₁)).2
                exact ⟨Or.inr (Or.inl hy₁), by omega⟩
          have hx0_not : x0 ∉ T₁ := fun hm ↦ by
            have h1 := (Finset.mem_filter.mp (hT₁A hm)).2; simp [x0] at h1
          rw [hltJ, Finset.card_insert_of_notMem hx0_not, hT₁c]) (by omega)
      have hbij : (((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d ∧
            HasCyclicFactor σ [x0, xL, xJ]).filter fun σ ↦
          (orbitFinset σ xL ∩ A₁, orbitFinset σ xL ∩ A₂) = (T₁, T₂)).card =
          (((Finset.univ.filter fun σ₁ : Perm (Fin (m₁ + m₂ + 3)) ↦
              (orbitFinset σ₁ ⟨0, by omega⟩).card = m₁ + m₂ + 3 ∧
                HasCyclicFactor σ₁ [⟨0, by omega⟩, ⟨m₁ + m₂ + 3 - 1, by omega⟩,
                  ⟨m₁ + 1, by omega⟩]) ×ˢ
            oddOrderPermFinset (n - 3 - m₁ - m₂)).filter fun p ↦
              spiroStat p.1 + spiroStat p.2 = d).card := by
        symm
        refine Finset.card_bij (fun p _ ↦ cycleGluePerm S hS hSc p.1 p.2) ?_ ?_ ?_
        · rintro ⟨σ₁, σ₂⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_oddOrderPermFinset_iff, Prod.mk.injEq] at hp ⊢
          have hcf : HasCyclicFactor (cycleGluePerm S hS hSc σ₁ σ₂) [x0, xL, xJ] := by
            rw [← he₁_0, ← he₁_L, ← he₁_J]
            exact (hasCyclicFactor_cycleGluePerm_left_iff S hS hSc σ₁ σ₂ _ _ _).mpr hp.1.1.2
          have horb := (orbitFinset_cycleGluePerm_eq_self_iff S hS hSc (by omega) hL_in σ₁ σ₂).mpr
            hp.1.1.1
          exact ⟨⟨(isOddOrder_cycleGluePerm_iff S hS hSc σ₁ σ₂).mpr
            ⟨isOddOrder_of_orbitFinset_card_eq hoddM hp.1.1.1, hp.1.2⟩,
            (spiroStat_cycleGluePerm S hS hSc σ₁ σ₂).trans hp.2, hcf⟩,
            (horb_eq _ hcf).mpr horb⟩
        · rintro ⟨σ₁, σ₂⟩ _ ⟨τ₁, τ₂⟩ _ h
          obtain ⟨rfl, rfl⟩ := cycleGluePerm_injective S hS hSc h; rfl
        · intro σ hσ
          simp only [Finset.mem_filter, mem_oddOrderPermFinset_iff, Prod.mk.injEq] at hσ
          have horb : orbitFinset σ xL = S := (horb_eq σ hσ.1.2.2).mp hσ.2
          have hinv : ∀ x, σ x ∈ S ↔ x ∈ S := fun x ↦ by
            rw [← horb, mem_orbitFinset_iff, mem_orbitFinset_iff, sameCycle_apply_right]
          obtain ⟨σ₁, σ₂, rfl⟩ := exists_cycleGluePerm_eq S hS hSc hinv
          refine ⟨(σ₁, σ₂), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_oddOrderPermFinset_iff]
          have hcf₁ : HasCyclicFactor σ₁
              [⟨0, by omega⟩, ⟨m₁ + m₂ + 3 - 1, by omega⟩, ⟨m₁ + 1, by omega⟩] := by
            have hcf := hσ.1.2.2
            rw [← he₁_0, ← he₁_L, ← he₁_J] at hcf
            exact (hasCyclicFactor_cycleGluePerm_left_iff S hS hSc σ₁ σ₂ _ _ _).mp hcf
          exact ⟨⟨⟨(orbitFinset_cycleGluePerm_eq_self_iff S hS hSc (by omega) hL_in σ₁ σ₂).mp horb,
            hcf₁⟩, ((isOddOrder_cycleGluePerm_iff S hS hSc σ₁ σ₂).mp hσ.1.1).2⟩,
            (spiroStat_cycleGluePerm S hS hSc σ₁ σ₂).symm.trans hσ.1.2.1⟩
      rw [hbij, card_product_filter_add_eq]
      have htrunc : Finset.Iic (min d ((m₁ + m₂ + 2) / 2)) ⊆ Finset.range (d + 1) :=
        fun d₀ hd₀ ↦ Finset.mem_range.mpr (by have := Finset.mem_Iic.mp hd₀; omega)
      rw [← Finset.sum_subset htrunc]
      · refine Finset.sum_congr rfl fun d₀ hd₀ ↦ ?_
        have hd₀_le : 2 * d₀ < m₁ + m₂ + 3 := by have := Finset.mem_Iic.mp hd₀; omega
        rw [← oddOrderSpiroCount_def, mul_comm, card_single_cycle_spiro hoddM hd₀_le]
      · intro d₀ hd₀ hnot
        have hd₀_gt : m₁ + m₂ + 3 ≤ 2 * d₀ := by
          rw [Finset.mem_range] at hd₀; rw [Finset.mem_Iic] at hnot; omega
        rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ₁ hσ₁ hsp ↦ by
          have := two_mul_spiroStat_lt_of_isOddOrder (by omega)
            (isOddOrder_of_orbitFinset_card_eq hoddM (Finset.mem_filter.mp hσ₁).2.1)
          omega), zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro σ hσ hpair
      have hoddS := (isOddOrder_iff σ).mp
        ((mem_oddOrderPermFinset_iff σ).mp (Finset.mem_filter.mp hσ).1)
        (orbitFinset σ xL) (orbitFinset_mem_orbitSet σ xL)
      rw [(horb_eq σ (Finset.mem_filter.mp hσ).2.2).mp (Prod.mk.inj hpair), hS] at hoddS
      obtain ⟨r, hr⟩ := hoddS
      exact heven ⟨r - 1, by omega⟩
  calc ∑ T₁ ∈ A₁.powersetCard m₁, ∑ T₂ ∈ A₂.powersetCard m₂,
        (((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d ∧
            HasCyclicFactor σ [x0, xL, xJ]).filter fun σ ↦
          (orbitFinset σ xL ∩ A₁, orbitFinset σ xL ∩ A₂) = (T₁, T₂)).card
      = ∑ T₁ ∈ A₁.powersetCard m₁, ∑ T₂ ∈ A₂.powersetCard m₂,
          if Even (m₁ + m₂) then
            ∑ d₀ ∈ Finset.Iic (min d ((m₁ + m₂ + 2) / 2)),
              oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) *
                symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1) ((m₁ + 1 : ℕ) : ℤ)
          else 0 := Finset.sum_congr rfl fun T₁ hT₁ ↦ Finset.sum_congr rfl (hfib T₁ hT₁)
    _ = if Even (m₁ + m₂) then
          ∑ d₀ ∈ Finset.Iic (min d ((m₁ + m₂ + 2) / 2)),
            (j - 2).choose m₁ * (n - j - 1).choose m₂ *
              oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) *
              symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1) ((m₁ + 1 : ℕ) : ℤ)
        else 0 := by
          split_ifs with heven
          · rw [Finset.sum_const, Finset.card_powersetCard, hA₁_card, smul_eq_mul,
              Finset.sum_const, Finset.card_powersetCard, hA₂_card, smul_eq_mul,
              ← mul_assoc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · simp

private def oddCyclePairBox (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic r ×ˢ Finset.Iic r).filter fun p ↦ Odd p.1 ∧ 2 * p.2 + 1 ≤ p.1

private lemma mem_oddCyclePairBox_iff {r : ℕ} {p : ℕ × ℕ} :
    p ∈ oddCyclePairBox r ↔ p.1 ≤ r ∧ Odd p.1 ∧ 2 * p.2 + 1 ≤ p.1 := by
  simp only [oddCyclePairBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  exact ⟨fun ⟨⟨h1, _⟩, ho, h2⟩ ↦ ⟨h1, ho, h2⟩, fun ⟨h1, ho, h2⟩ ↦ ⟨⟨h1, by omega⟩, ho, h2⟩⟩

/-- Finite set of cycle-type multiplicity functions `μ : (ℕ × ℕ) →₀ ℕ` representing odd-order
cycle decompositions of `[r]` refined by `(cycle length, Spiro statistic)` pairs `(n_i, d_i)`
with odd `n_i ≥ 1`, `2 d_i + 1 ≤ n_i`, and `∑ p ∈ μ.support, μ p * p.1 = r`. -/
noncomputable def oddCycleTypeFinset (r : ℕ) : Finset ((ℕ × ℕ) →₀ ℕ) :=
  (((oddCyclePairBox r).pi fun _ ↦ Finset.range (r + 1)).image fun f ↦
      ∑ p ∈ (oddCyclePairBox r).attach, Finsupp.single p.1 (f p.1 p.2)).filter
    fun μ ↦ ∑ p ∈ μ.support, μ p * p.1 = r

@[simp]
theorem mem_oddCycleTypeFinset_iff {r : ℕ} {μ : (ℕ × ℕ) →₀ ℕ} :
    μ ∈ oddCycleTypeFinset r ↔
      (∀ p ∈ μ.support, Odd p.1 ∧ 2 * p.2 + 1 ≤ p.1) ∧
        ∑ p ∈ μ.support, μ p * p.1 = r := by
  simp only [oddCycleTypeFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_pi,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hsum⟩
    refine ⟨fun p hp ↦ ?_, hsum⟩
    have hne : (∑ q ∈ (oddCyclePairBox r).attach, Finsupp.single q.1 (f q.1 q.2)) p ≠ 0 :=
      Finsupp.mem_support_iff.mp hp
    rw [Finsupp.coe_finsetSum, Finset.sum_apply] at hne
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hpq : p = q.1 := by
      by_contra hne'
      exact hq (by simp [Ne.symm hne'])
    exact (mem_oddCyclePairBox_iff.mp (hpq ▸ q.2)).2
  · rintro ⟨hsupp, hsum⟩
    have hbox : μ.support ⊆ oddCyclePairBox r := fun p hp ↦ by
      obtain ⟨hodd, h2⟩ := hsupp p hp
      have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hle : μ p * p.1 ≤ r :=
        hsum ▸ Finset.single_le_sum (f := fun q ↦ μ q * q.1) (fun _ _ ↦ Nat.zero_le _) hp
      exact mem_oddCyclePairBox_iff.mpr ⟨by nlinarith, hodd, h2⟩
    refine ⟨⟨fun p _ ↦ μ p, fun p hp ↦ ?_, ?_⟩, hsum⟩
    · dsimp only
      by_cases hmem : p ∈ μ.support
      · have hodd := (hsupp p hmem).1
        have hp1 : 1 ≤ p.1 := hodd.pos
        have hle : μ p * p.1 ≤ r :=
          hsum ▸ Finset.single_le_sum (f := fun q ↦ μ q * q.1) (fun _ _ ↦ Nat.zero_le _) hmem
        have : μ p ≤ r := by nlinarith
        omega
      · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.succ_pos r
    · ext p
      rw [Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hp : p ∈ oddCyclePairBox r
      · rw [Finset.sum_eq_single ⟨p, hp⟩]
        · simp
        · intro q _ hne
          have hne' : q.1 ≠ p := fun h ↦ hne (Subtype.ext h)
          simp [hne']
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
      · rw [Finset.sum_eq_zero fun q _ ↦ by
          have hne' : q.1 ≠ p := fun h ↦ hp (h ▸ q.2)
          simp [hne']]
        exact (Finsupp.notMem_support_iff.mp fun hm ↦ hp (hbox hm)).symm

private noncomputable def cycleTypeWeight (μ : (ℕ × ℕ) →₀ ℕ) : ℚ :=
  ∏ p ∈ μ.support,
    ((oddCyclicSpiroCount p.1 p.2 : ℚ) / p.1.factorial) ^ (μ p) / (μ p).factorial

private lemma finsupp_support_sub_single_subset (μ : (ℕ × ℕ) →₀ ℕ) (p₀ : ℕ × ℕ) :
    (μ - Finsupp.single p₀ 1).support ⊆ μ.support := fun q hq ↦ by
  rw [Finsupp.mem_support_iff] at hq ⊢
  intro h0; exact hq (by simp [h0])

private lemma finsupp_sum_sub_single {μ : (ℕ × ℕ) →₀ ℕ} {p₀ : ℕ × ℕ} (hp₀ : p₀ ∈ μ.support)
    (f : ℕ × ℕ → ℕ) :
    ∑ q ∈ (μ - Finsupp.single p₀ 1).support,
        ((μ - Finsupp.single p₀ (1 : ℕ)) q) * f q + f p₀ = ∑ q ∈ μ.support, μ q * f q := by
  rw [Finset.sum_subset (finsupp_support_sub_single_subset μ p₀) fun q _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]]
  rw [← Finset.add_sum_erase μ.support _ hp₀,
    ← Finset.add_sum_erase μ.support (fun q ↦ μ q * f q) hp₀]
  have herase : ∀ q ∈ μ.support.erase p₀,
      ((μ - Finsupp.single p₀ (1 : ℕ)) q) * f q = μ q * f q := fun q hq ↦ by
    have hne : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
    simp [hne]
  rw [Finset.sum_congr rfl herase, show (μ - Finsupp.single p₀ (1 : ℕ)) p₀ = μ p₀ - 1 by simp]
  have hpos : 1 ≤ μ p₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀)
  cases h : μ p₀ with
  | zero => omega
  | succ k => simp [Nat.succ_mul]; omega

private lemma finsupp_support_add_single (μ' : (ℕ × ℕ) →₀ ℕ) (p₀ : ℕ × ℕ) :
    (μ' + Finsupp.single p₀ 1).support = insert p₀ μ'.support := by
  ext q
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases h : p₀ = q
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma finsupp_sum_add_single (μ' : (ℕ × ℕ) →₀ ℕ) (p₀ : ℕ × ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ q ∈ (μ' + Finsupp.single p₀ 1).support, ((μ' + Finsupp.single p₀ (1 : ℕ)) q) * f q =
      ∑ q ∈ μ'.support, μ' q * f q + f p₀ := by
  rw [finsupp_support_add_single,
    ← Finset.add_sum_erase (insert p₀ μ'.support) _ (Finset.mem_insert_self _ _)]
  have herase : ∀ q ∈ (insert p₀ μ'.support).erase p₀,
      ((μ' + Finsupp.single p₀ (1 : ℕ)) q) * f q = μ' q * f q := fun q hq ↦ by
    have hne : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
    simp [hne]
  rw [Finset.sum_congr rfl herase, show (μ' + Finsupp.single p₀ (1 : ℕ)) p₀ = μ' p₀ + 1 by simp,
    add_mul, one_mul]
  by_cases hm : p₀ ∈ μ'.support
  · rw [Finset.insert_eq_of_mem hm]
    have hsplit := Finset.add_sum_erase μ'.support (fun q ↦ μ' q * f q) hm
    omega
  · rw [Finset.erase_insert hm, Finsupp.notMem_support_iff.mp hm, zero_mul, zero_add, add_comm]

private lemma cycleTypeWeight_add_single (μ : (ℕ × ℕ) →₀ ℕ) (p₀ : ℕ × ℕ) :
    cycleTypeWeight (μ + Finsupp.single p₀ 1) * ((μ p₀ + 1 : ℕ) : ℚ) =
      cycleTypeWeight μ * ((oddCyclicSpiroCount p₀.1 p₀.2 : ℚ) / p₀.1.factorial) := by
  let w : (ℕ × ℕ) → ℕ → ℚ := fun p k ↦
    ((oddCyclicSpiroCount p.1 p.2 : ℚ) / p.1.factorial) ^ k / k.factorial
  have hw0 : ∀ p, w p 0 = 1 := fun p ↦ by simp [w]
  have herase : ∀ q ∈ (insert p₀ μ.support).erase p₀,
      w q ((μ + Finsupp.single p₀ (1 : ℕ)) q) = w q (μ q) := fun q hq ↦ by
    have hne : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
    simp [hne]
  have hprod1 : cycleTypeWeight (μ + Finsupp.single p₀ 1) =
      w p₀ (μ p₀ + 1) * ∏ q ∈ (insert p₀ μ.support).erase p₀, w q (μ q) := by
    change ∏ q ∈ (μ + Finsupp.single p₀ (1 : ℕ)).support,
      w q ((μ + Finsupp.single p₀ (1 : ℕ)) q) = _
    rw [finsupp_support_add_single,
      ← Finset.mul_prod_erase (insert p₀ μ.support) _ (Finset.mem_insert_self _ _),
      Finset.prod_congr rfl herase]
    simp
  have hprod2 : cycleTypeWeight μ =
      w p₀ (μ p₀) * ∏ q ∈ (insert p₀ μ.support).erase p₀, w q (μ q) := by
    change ∏ q ∈ μ.support, w q (μ q) = _
    by_cases hm : p₀ ∈ μ.support
    · rw [Finset.insert_eq_of_mem hm, ← Finset.mul_prod_erase μ.support _ hm]
    · rw [Finset.erase_insert hm, Finsupp.notMem_support_iff.mp hm, hw0, one_mul]
  rw [hprod1, hprod2]
  have hstep : w p₀ (μ p₀ + 1) * ((μ p₀ + 1 : ℕ) : ℚ) =
      w p₀ (μ p₀) * ((oddCyclicSpiroCount p₀.1 p₀.2 : ℚ) / p₀.1.factorial) := by
    simp only [w, pow_succ, Nat.factorial_succ]
    have hne1 : ((μ p₀ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : ((μ p₀).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp
  calc w p₀ (μ p₀ + 1) * (∏ q ∈ (insert p₀ μ.support).erase p₀, w q (μ q)) * ((μ p₀ + 1 : ℕ) : ℚ)
      = (w p₀ (μ p₀ + 1) * ((μ p₀ + 1 : ℕ) : ℚ)) *
          ∏ q ∈ (insert p₀ μ.support).erase p₀, w q (μ q) := by ring
    _ = w p₀ (μ p₀) * (∏ q ∈ (insert p₀ μ.support).erase p₀, w q (μ q)) *
          ((oddCyclicSpiroCount p₀.1 p₀.2 : ℚ) / p₀.1.factorial) := by rw [hstep]; ring

private noncomputable def cycleTypeGF : MvPowerSeries (Fin 2) ℚ := fun m ↦
  ∑ μ ∈ (oddCycleTypeFinset (m 1)).filter (fun μ ↦ ∑ p ∈ μ.support, μ p * p.2 = m 0),
    cycleTypeWeight μ

private lemma coeff_cycleTypeGF (d n : ℕ) :
    coeff (fin2 d n) cycleTypeGF =
      ∑ μ ∈ (oddCycleTypeFinset n).filter (fun μ ↦ ∑ p ∈ μ.support, μ p * p.2 = d),
        cycleTypeWeight μ := by
  rw [coeff_apply]; simp [cycleTypeGF]

private lemma oddOrderSpiroCount_div_factorial_eq_sum_cycleType (r b : ℕ) :
    (oddOrderSpiroCount r b : ℚ) / r.factorial =
      ∑ μ ∈ (oddCycleTypeFinset r).filter (fun μ ↦ ∑ p ∈ μ.support, μ p * p.2 = b),
        cycleTypeWeight μ := by
  have hG_eq : oddOrderSpiroGF ℚ = cycleTypeGF := by
    refine eq_of_pderiv_one_eq_mul pderiv_one_oddOrderSpiroGF_rat ?_ ?_
    · ext m; rw [eq_fin2 m]; set d := m 0; set n := m 1
      have hadd : ∀ a k : ℕ, fin2 a k + Finsupp.single 1 1 = fin2 a (k + 1) := fun a k ↦ by
        ext s; fin_cases s <;> simp
      rw [coeff_pderiv, hadd, fin2_apply_one, coeff_cycleTypeGF, coeff_mul]
      have hL_mul : (∑ μ ∈ (oddCycleTypeFinset (n + 1)).filter
            (fun μ ↦ ∑ p ∈ μ.support, μ p * p.2 = d), cycleTypeWeight μ) * ((n : ℚ) + 1) =
          ∑ μ ∈ (oddCycleTypeFinset (n + 1)).filter (fun μ ↦ ∑ p ∈ μ.support, μ p * p.2 = d),
            ∑ p₀ ∈ μ.support, cycleTypeWeight μ * ((μ p₀ : ℚ) * p₀.1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hsum := (mem_oddCycleTypeFinset_iff.mp (Finset.mem_filter.mp hμ).1).2
        have hcast : ((n : ℚ) + 1) = ∑ p₀ ∈ μ.support, ((μ p₀ : ℚ) * p₀.1) := by
          have := congr_arg (Nat.cast (R := ℚ)) hsum; push_cast at this; linarith
        rw [hcast, Finset.mul_sum]
      rw [hL_mul, Finset.sum_sigma']
      have hR_sum : ∑ x ∈ Finset.antidiagonal (fin2 d n),
          coeff x.1 (MvPowerSeries.pderiv 1 (oddCyclicSpiroGF ℚ)) * coeff x.2 cycleTypeGF =
          ∑ p₀ ∈ oddCyclePairBox (n + 1),
          ∑ μ' ∈ (oddCycleTypeFinset (n + 1 - p₀.1)).filter
              (fun μ' ↦ ∑ p ∈ μ'.support, μ' p * p.2 + p₀.2 = d),
            cycleTypeWeight μ' *
              ((oddCyclicSpiroCount p₀.1 p₀.2 : ℚ) / p₀.1.factorial) * (p₀.1 : ℚ) := by
        have hR1 : ∑ x ∈ Finset.antidiagonal (fin2 d n),
            coeff x.1 (MvPowerSeries.pderiv 1 (oddCyclicSpiroGF ℚ)) * coeff x.2 cycleTypeGF =
            ∑ p₀ ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (d + 1)),
              ((oddCyclicSpiroCount (p₀.1 + 1 : ℕ) p₀.2 : ℚ) / p₀.1.factorial) *
                coeff (fin2 (d - p₀.2) (n - p₀.1)) cycleTypeGF := by
          refine Finset.sum_bij (fun x _ ↦ ⟨x.1 1, x.1 0⟩) ?_ ?_ ?_ ?_
          · intro x hx
            have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 0
            have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 1
            simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at h0 h1
            simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
          · intro x hx y hy heq
            have h1 : x.1 1 = y.1 1 := congr_arg Sigma.fst heq
            have h0 : x.1 0 = y.1 0 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            have hx0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 0
            have hx1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 1
            have hy0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hy) 0
            have hy1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hy) 1
            simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at hx0 hx1 hy0 hy1
            exact Prod.ext (by rw [eq_fin2 x.1, eq_fin2 y.1, h0, h1])
              (by rw [eq_fin2 x.2, eq_fin2 y.2]; congr 1 <;> omega)
          · rintro ⟨k, d₁⟩ hkd
            simp only [Finset.mem_sigma, Finset.mem_range] at hkd
            refine ⟨(fin2 d₁ k, fin2 (d - d₁) (n - k)), ?_, by simp⟩
            rw [Finset.mem_antidiagonal, fin2_add]; congr 1 <;> omega
          · intro x hx
            have hx0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 0
            have hx1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 1
            simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at hx0 hx1
            conv_lhs => rw [eq_fin2 x.1, show x.2 = fin2 (d - x.1 0) (n - x.1 1) by
              rw [eq_fin2 x.2]; congr 1 <;> omega]
            rw [coeff_pderiv, hadd, fin2_apply_one, coeff_oddCyclicSpiroGF,
              Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ]
            have hne1 : ((x.1 1 : ℚ) + 1) ≠ 0 := by positivity
            have hne2 : ((x.1 1).factorial : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            push_cast; field_simp
        rw [hR1, ← Finset.sum_subset (Finset.filter_subset
          (fun q : Σ _ : ℕ, ℕ ↦ Odd (q.1 + 1) ∧ 2 * q.2 + 1 ≤ q.1 + 1) _)]
        · rw [← Finset.sum_subset (Finset.filter_subset (fun p₀ : ℕ × ℕ ↦ p₀.2 ≤ d) _)]
          · refine Finset.sum_bij (fun q _ ↦ (q.1 + 1, q.2)) ?_ ?_ ?_ ?_
            · intro q hq
              obtain ⟨hqm, hodd, h2⟩ := Finset.mem_filter.mp hq
              obtain ⟨hk, hd₁⟩ := Finset.mem_sigma.mp hqm
              exact Finset.mem_filter.mpr ⟨mem_oddCyclePairBox_iff.mpr
                ⟨by rw [Finset.mem_range] at hk; omega, hodd, h2⟩,
                by rw [Finset.mem_range] at hd₁; omega⟩
            · intro q₁ _ q₂ _ h
              cases q₁; cases q₂; simp only [Prod.mk.injEq, add_left_inj] at h
              obtain ⟨rfl, rfl⟩ := h; rfl
            · intro p₀ hp₀
              obtain ⟨hpb, hle⟩ := Finset.mem_filter.mp hp₀
              obtain ⟨hp1, hodd, h2⟩ := mem_oddCyclePairBox_iff.mp hpb
              have hp1_pos : 1 ≤ p₀.1 := hodd.pos
              refine ⟨⟨p₀.1 - 1, p₀.2⟩, ?_, Prod.ext (by dsimp; omega) rfl⟩
              simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
              exact ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel hp1_pos], by omega⟩
            · intro q hq
              have hd₁_le : q.2 ≤ d :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp
                  (Finset.mem_filter.mp hq).1).2)
              rw [coeff_cycleTypeGF, Finset.mul_sum, show n + 1 - (q.1 + 1) = n - q.1 by omega]
              refine Finset.sum_congr
                (by ext μ'; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega)
                fun μ' _ ↦ ?_
              have hne1 : ((q.1 : ℚ) + 1) ≠ 0 := by positivity
              have hne2 : (q.1.factorial : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              rw [Nat.factorial_succ]; push_cast; field_simp
          · intro p₀ hp₀ hnotB
            have hnle : ¬ p₀.2 ≤ d := fun h ↦ hnotB (Finset.mem_filter.mpr ⟨hp₀, h⟩)
            exact Finset.sum_eq_zero fun μ' hμ' ↦ by
              have := (Finset.mem_filter.mp hμ').2; omega
        · intro q hq hnotA
          have hnot : ¬(1 ≤ ((q.1 + 1 : ℕ) : ℤ) ∧ Odd ((q.1 + 1 : ℕ) : ℤ) ∧ 0 ≤ (q.2 : ℤ) ∧
              2 * (q.2 : ℤ) ≤ ((q.1 + 1 : ℕ) : ℤ) - 1) := by
            rintro ⟨_, ⟨t, ht⟩, _, h2⟩
            exact hnotA (Finset.mem_filter.mpr ⟨hq, ⟨t.toNat, by omega⟩, by omega⟩)
          rw [oddCyclicSpiroCount_eq_zero_of_not_bounds hnot]; simp
      rw [hR_sum, Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - Finsupp.single x.2 1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨μ, p₀⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_oddCycleTypeFinset_iff,
          mem_oddCyclePairBox_iff] at hx ⊢
        obtain ⟨⟨⟨hsupp, hμn⟩, hμd⟩, hp₀⟩ := hx
        obtain ⟨hodd, h2⟩ := hsupp p₀ hp₀
        have hpos : 1 ≤ μ p₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀)
        have hle_n : p₀.1 ≤ n + 1 := by
          have := hμn ▸
            Finset.single_le_sum (f := fun q ↦ μ q * q.1) (fun _ _ ↦ Nat.zero_le _) hp₀
          nlinarith
        have hs1 := finsupp_sum_sub_single hp₀ Prod.fst
        have hs2 := finsupp_sum_sub_single hp₀ Prod.snd
        exact ⟨⟨hle_n, hodd, h2⟩,
          ⟨fun q hq ↦ hsupp q (finsupp_support_sub_single_subset μ p₀ hq), by omega⟩, by omega⟩
      · rintro ⟨μ₁, p₁⟩ hx₁ ⟨μ₂, p₂⟩ hx₂ heq
        simp only [Finset.mem_sigma] at hx₁ hx₂
        obtain ⟨rfl, hsub⟩ := Sigma.mk.inj_iff.mp heq
        have hsub' : μ₁ - Finsupp.single p₁ 1 = μ₂ - Finsupp.single p₁ 1 := eq_of_heq hsub
        have hp₁ : 1 ≤ μ₁ p₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₁.2)
        have hp₂ : 1 ≤ μ₂ p₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₂.2)
        suffices μ₁ = μ₂ by subst this; rfl
        ext q; have hq := DFunLike.congr_fun hsub' q
        simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hq
        by_cases h : p₁ = q
        · subst h; simp at hq; omega
        · simpa [h] using hq
      · rintro ⟨p₀, μ'⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_oddCycleTypeFinset_iff,
          mem_oddCyclePairBox_iff] at hy
        obtain ⟨⟨hle, hodd, h2⟩, ⟨hsupp', hμ'n⟩, hμ'd⟩ := hy
        have hsub_cancel : μ' + Finsupp.single p₀ 1 - Finsupp.single p₀ 1 = μ' := by ext q; simp
        refine ⟨⟨μ' + Finsupp.single p₀ 1, p₀⟩, ?_, by simp [hsub_cancel]⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_oddCycleTypeFinset_iff]
        have ha1 := finsupp_sum_add_single μ' p₀ Prod.fst
        have ha2 := finsupp_sum_add_single μ' p₀ Prod.snd
        refine ⟨⟨⟨fun q hq ↦ ?_, by omega⟩, by omega⟩,
          by rw [finsupp_support_add_single]; exact Finset.mem_insert_self _ _⟩
        rw [finsupp_support_add_single, Finset.mem_insert] at hq
        rcases hq with rfl | hq'
        · exact ⟨hodd, h2⟩
        · exact hsupp' q hq'
      · rintro ⟨μ, p₀⟩ hx
        have hpos : 1 ≤ μ p₀ :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hx).2)
        have hadd_eq : (μ - Finsupp.single p₀ 1) + Finsupp.single p₀ 1 = μ := by
          ext q; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : p₀ = q
          · subst h; simp; omega
          · simp [h]
        have hw := cycleTypeWeight_add_single (μ - Finsupp.single p₀ 1) p₀
        rw [hadd_eq, show (μ - Finsupp.single p₀ (1 : ℕ)) p₀ + 1 = μ p₀ by simp; omega] at hw
        calc cycleTypeWeight μ * ((μ p₀ : ℚ) * p₀.1)
            = (cycleTypeWeight μ * (μ p₀ : ℚ)) * (p₀.1 : ℚ) := by ring
          _ = cycleTypeWeight (μ - Finsupp.single p₀ 1) *
                ((oddCyclicSpiroCount p₀.1 p₀.2 : ℚ) / p₀.1.factorial) * (p₀.1 : ℚ) := by rw [hw]
    · intro d
      rw [coeff_oddOrderSpiroGF, Algebra.algebraMap_self, RingHom.id_apply, coeff_cycleTypeGF]
      have h0set : oddCycleTypeFinset 0 = {0} := by
        ext μ; rw [mem_oddCycleTypeFinset_iff, Finset.mem_singleton]
        refine ⟨fun ⟨hsupp, hsum⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
        ext p; by_contra hne
        have hp : p ∈ μ.support := Finsupp.mem_support_iff.mpr hne
        have h1 : 1 ≤ μ p * p.1 := Nat.mul_pos (Nat.pos_of_ne_zero hne) (hsupp p hp).1.pos
        have hle := Finset.single_le_sum (f := fun q ↦ μ q * q.1) (fun _ _ ↦ Nat.zero_le _) hp
        omega
      rw [h0set]
      rcases d with _ | k
      · rw [Finset.filter_true_of_mem (by simp), Finset.sum_singleton]; simp [cycleTypeWeight]
      · have hz : oddOrderSpiroCount 0 (k + 1) = 0 := by
          rw [oddOrderSpiroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro σ _; simp
        rw [hz, Nat.cast_zero, zero_div]
        exact (Finset.sum_eq_zero fun μ hμ ↦ by
          rcases Finset.mem_filter.mp hμ with ⟨h0, hk⟩
          rw [Finset.mem_singleton.mp h0] at hk; simp at hk).symm
  have hc := congr_arg (coeff (fin2 b r)) hG_eq
  rw [coeff_oddOrderSpiroGF, Algebra.algebraMap_self, RingHom.id_apply, coeff_cycleTypeGF] at hc
  exact hc

/-- Explicit cycle-type expansion of $p_{n,d}(1, j)$ for $n \ge 3$ and $2 \le j \le n - 1$,
summing over $m_1, m_2, d_0$ and odd-order cycle-type multiplicities $\mu$ on the remaining
$n - 3 - m_1 - m_2$ elements. -/
theorem oddCycleFactorCount_one_eq_sum {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (oddCycleFactorCount n d 1 j : ℚ) =
      ∑ m₁ ∈ Finset.range (j - 1),
      ∑ m₂ ∈ (Finset.range (n - j)).filter (fun m₂ ↦ Even (m₁ + m₂)),
      ∑ d₀ ∈ Finset.Iic ((m₁ + m₂ + 2) / 2),
      ∑ μ ∈ (oddCycleTypeFinset (n - 3 - m₁ - m₂)).filter
          (fun μ ↦ d₀ + ∑ p ∈ μ.support, μ p * p.2 = d),
        ((j - 2).choose m₁ : ℚ) * ((n - j - 1).choose m₂ : ℚ) *
          (((n - 3 - m₁ - m₂).factorial : ℚ) /
            ∏ p ∈ μ.support, ((p.1.factorial : ℚ) ^ (μ p) * ((μ p).factorial : ℚ))) *
          (∏ p ∈ μ.support, (oddCyclicSpiroCount p.1 p.2 : ℚ) ^ (μ p)) *
          (symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1)
            ((m₁ + 1 : ℕ) : ℤ) : ℚ) := by
  rw [oddCycleFactorCount_one_eq_sum_oddOrderSpiroCount hn hj2 hjn]; push_cast
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hsub_d₀ : Finset.Iic (min d ((m₁ + m₂ + 2) / 2)) ⊆ Finset.Iic ((m₁ + m₂ + 2) / 2) :=
    fun d₀ hd₀ ↦ Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hd₀) (min_le_right _ _))
  rw [← Finset.sum_subset hsub_d₀]
  · refine Finset.sum_congr rfl fun d₀ hd₀ ↦ ?_
    have hd₀_le : d₀ ≤ d := le_trans (Finset.mem_Iic.mp hd₀) (min_le_left _ _)
    have hfac_ne : ((n - 3 - m₁ - m₂).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul := (div_eq_iff hfac_ne).mp
      (oddOrderSpiroCount_div_factorial_eq_sum_cycleType (n - 3 - m₁ - m₂) (d - d₀))
    have hcount : (oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) : ℚ) =
        ((n - 3 - m₁ - m₂).factorial : ℚ) *
          ∑ μ ∈ (oddCycleTypeFinset (n - 3 - m₁ - m₂)).filter
              (fun μ ↦ d₀ + ∑ p ∈ μ.support, μ p * p.2 = d), cycleTypeWeight μ := by
      rw [hmul, mul_comm]; congr 2; ext μ; simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ by omega
    rw [hcount, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hw : cycleTypeWeight μ =
        (∏ p ∈ μ.support, (oddCyclicSpiroCount p.1 p.2 : ℚ) ^ (μ p)) /
          ∏ p ∈ μ.support, ((p.1.factorial : ℚ) ^ (μ p) * ((μ p).factorial : ℚ)) := by
      rw [cycleTypeWeight, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [div_pow, div_div]
    rw [hw]; ring
  · intro d₀ hd₀ hnot
    have hgt : d < d₀ := by simp only [Finset.mem_Iic] at hd₀ hnot; omega
    rw [Finset.filter_eq_empty_iff.mpr fun μ _ ↦ by omega, Finset.sum_empty]

/-- Integer-indexed cycle-type expansion of $p_{n,d}(1, j)$ for $n \ge 3$, $2 \le j \le n - 1$,
and $d \ge 0$. -/
theorem oddCycleFactorCount_one_eq_sum_int {n d j : ℤ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j ≤ n - 1) (hd0 : 0 ≤ d) :
    (oddCycleFactorCount n d 1 j : ℚ) =
      ∑ m₁ ∈ Finset.range (j.toNat - 1),
      ∑ m₂ ∈ (Finset.range (n.toNat - j.toNat)).filter (fun m₂ ↦ Even (m₁ + m₂)),
      ∑ d₀ ∈ Finset.Iic ((m₁ + m₂ + 2) / 2),
      ∑ μ ∈ (oddCycleTypeFinset (n.toNat - 3 - m₁ - m₂)).filter
          (fun μ ↦ d₀ + ∑ p ∈ μ.support, μ p * p.2 = d.toNat),
        ((j.toNat - 2).choose m₁ : ℚ) * ((n.toNat - j.toNat - 1).choose m₂ : ℚ) *
          (((n.toNat - 3 - m₁ - m₂).factorial : ℚ) /
            ∏ p ∈ μ.support, ((p.1.factorial : ℚ) ^ (μ p) * ((μ p).factorial : ℚ))) *
          (∏ p ∈ μ.support, (oddCyclicSpiroCount p.1 p.2 : ℚ) ^ (μ p)) *
          (symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1)
            ((m₁ + 1 : ℕ) : ℤ) : ℚ) := by
  lift n to ℕ using (by omega); lift d to ℕ using hd0; lift j to ℕ using (by omega)
  simpa using oddCycleFactorCount_one_eq_sum (by omega) (by omega) (by omega)

private lemma coeff_subst_substTXAddXY' (R : Type*) [CommRing R] (F : MvPowerSeries (Fin 2) R)
    (d n j : ℕ) :
    coeff (fin3 d n j) (MvPowerSeries.subst (substTXAddXY R) F) =
      coeff (fin2 d n) F * (n.choose j : R) := by
  rw [MvPowerSeries.coeff_subst (hasSubst_substTXAddXY R)]
  have hterm : ∀ m : Fin 2 →₀ ℕ,
      coeff (fin3 d n j) (m.prod fun s e ↦ substTXAddXY R s ^ e) =
        if m = fin2 d n then (n.choose j : R) else 0 := fun m ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      substTXAddXY_zero, substTXAddXY_one]
    have hbinom : (X 1 + X 1 * X 2 : MvPowerSeries (Fin 3) R) ^ m 1 =
        ∑ k ∈ Finset.range (m 1 + 1),
          MvPowerSeries.monomial (fin3 0 (m 1) k) ((m 1).choose k : R) := by
      rw [show (X 1 + X 1 * X 2 : MvPowerSeries (Fin 3) R) ^ m 1 = X 1 ^ m 1 * (1 + X 2) ^ m 1 by
          rw [← mul_pow, mul_add, mul_one], add_comm 1 (X 2), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, ← mul_assoc, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul, ← Nat.cast_comm,
        ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_one]
      apply congr_arg (MvPowerSeries.monomial · _); ext s; fin_cases s <;> simp
    rw [hbinom, Finset.mul_sum, map_sum]
    have hsingle : ∀ k ∈ Finset.range (m 1 + 1),
        coeff (fin3 d n j) ((X 0 : MvPowerSeries (Fin 3) R) ^ m 0 *
          MvPowerSeries.monomial (fin3 0 (m 1) k) ((m 1).choose k : R)) =
        if fin3 d n j = fin3 (m 0) (m 1) k then ((m 1).choose k : R) else 0 := fun k _ ↦ by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul,
        show Finsupp.single (0 : Fin 3) (m 0) + fin3 0 (m 1) k = fin3 (m 0) (m 1) k by
          ext s; fin_cases s <;> simp, coeff_monomial]
    rw [Finset.sum_congr rfl hsingle]
    by_cases hm : m = fin2 d n
    · subst hm; simp only [fin2_apply_zero, fin2_apply_one, fin3_inj, true_and]
      by_cases hjn : j ≤ n
      · rw [Finset.sum_eq_single j (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        exact Finset.sum_eq_zero fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hk; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ (hm ?_).elim
      obtain ⟨h0, h1, _⟩ := fin3_inj.mp h.symm; rw [eq_fin2 m, h0, h1]
  rw [finsum_eq_single _ (fin2 d n)]
  · rw [hterm, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul]
  · intro m hm; rw [hterm, ite_eq_right_iff.mpr fun h ↦ absurd h hm, smul_zero]

/-- Generating-function factorization
$P(t, x, y) = t x^2 y \cdot O(t, x + x y) \cdot U(t, x, y)$, where $O(t, x)$ is the odd-order
Spiro exponential generating function. -/
theorem oddCycleSingleGF_eq_mul_oddOrderSpiroGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    oddCycleSingleGF R =
      X 0 * X 1 ^ 2 * X 2 *
        MvPowerSeries.subst (substTXAddXY R) (oddOrderSpiroGF R) * oddSymmRefinedGF R := by
  have hrat : oddCycleSingleGF ℚ =
      X 0 * X 1 ^ 2 * X 2 *
        MvPowerSeries.subst (substTXAddXY ℚ) (oddOrderSpiroGF ℚ) * oddSymmRefinedGF ℚ := by
    ext m; rw [eq_fin3 m]; set d := m 0; set n := m 1; set j := m 2
    have hmon : (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) ℚ) =
        MvPowerSeries.monomial (fin3 1 2 1) 1 := by
      rw [MvPowerSeries.X_pow_eq, show (X 0 : MvPowerSeries (Fin 3) ℚ) =
          MvPowerSeries.monomial (Finsupp.single 0 1) 1 from rfl,
        show (X 2 : MvPowerSeries (Fin 3) ℚ) =
          MvPowerSeries.monomial (Finsupp.single 2 1) 1 from rfl,
        MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial, one_mul, one_mul]
      apply congr_arg (MvPowerSeries.monomial · 1)
      ext s; fin_cases s <;> simp
    rw [mul_assoc, hmon, coeff_monomial_mul]
    by_cases hle : fin3 1 2 1 ≤ fin3 d n j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, one_mul, coeff_mul]
      have hd1 : 1 ≤ d := by have := hle 0; simp at this; omega
      have hn2 : 2 ≤ n := by have := hle 1; simp at this; omega
      have hj1 : 1 ≤ j := by have := hle 2; simp at this; omega
      have hsub : fin3 d n j - fin3 1 2 1 = fin3 (d - 1) (n - 2) (j - 1) := by
        ext s; fin_cases s <;> simp
      rw [hsub, coeff_oddCycleSingleGF]
      by_cases hbounds : 2 ≤ j ∧ j + 1 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hbounds).elim, Algebra.algebraMap_self, RingHom.id_apply,
          oddCycleFactorCount_one_eq_sum_oddOrderSpiroCount (by omega) hbounds.1 (by omega)]
        let S := (Finset.antidiagonal (fin3 (d - 1) (n - 2) (j - 1))).filter
          fun p ↦ Odd (p.2 1) ∧ 1 ≤ p.2 2 ∧ p.2 2 ≤ p.2 1 ∧ 2 * p.2 0 < p.2 1 ∧ p.1 2 ≤ p.1 1
        rw [← Finset.sum_subset (Finset.filter_subset _ _ : S ⊆ _)]
        · have hR : ∑ p ∈ S, coeff p.1 (MvPowerSeries.subst (substTXAddXY ℚ) (oddOrderSpiroGF ℚ)) *
              coeff p.2 (oddSymmRefinedGF ℚ) =
            ∑ m₁ ∈ Finset.range (j - 1),
            ∑ m₂ ∈ (Finset.range (n - j)).filter (fun m₂ ↦ Even (m₁ + m₂)),
            ∑ d₀ ∈ Finset.Iic (min d ((m₁ + m₂ + 2) / 2)),
              ((j - 2).choose m₁ * (n - j - 1).choose m₂ *
                oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) *
                symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1) ((m₁ + 1 : ℕ) : ℤ) : ℚ) /
                (((j - 2).factorial * (n - j - 1).factorial : ℕ) : ℚ) := by
            let T := (Finset.range (j - 1)).sigma fun m₁ ↦
              ((Finset.range (n - j)).filter fun m₂ ↦ Even (m₁ + m₂)).sigma fun m₂ ↦
                (Finset.Iic (min d ((m₁ + m₂ + 2) / 2))).filter fun d₀ ↦ 1 ≤ d₀
            have hT_eq : ∑ m₁ ∈ Finset.range (j - 1),
                ∑ m₂ ∈ (Finset.range (n - j)).filter (fun m₂ ↦ Even (m₁ + m₂)),
                ∑ d₀ ∈ Finset.Iic (min d ((m₁ + m₂ + 2) / 2)),
                  ((j - 2).choose m₁ * (n - j - 1).choose m₂ *
                    oddOrderSpiroCount (n - 3 - m₁ - m₂) (d - d₀) *
                    symmRefinedEulerian ((m₁ + m₂ + 1 : ℕ) : ℤ) ((d₀ : ℤ) - 1)
                      ((m₁ + 1 : ℕ) : ℤ) : ℚ) /
                    (((j - 2).factorial * (n - j - 1).factorial : ℕ) : ℚ) =
                ∑ t ∈ T,
                  ((j - 2).choose t.1 * (n - j - 1).choose t.2.1 *
                    oddOrderSpiroCount (n - 3 - t.1 - t.2.1) (d - t.2.2) *
                    symmRefinedEulerian ((t.1 + t.2.1 + 1 : ℕ) : ℤ) ((t.2.2 : ℤ) - 1)
                      ((t.1 + 1 : ℕ) : ℤ) : ℚ) /
                    (((j - 2).factorial * (n - j - 1).factorial : ℕ) : ℚ) := by
              symm; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
              rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
              rw [Finset.sum_subset (Finset.filter_subset _ _)]; intro d₀ hd₀ hnot
              have hd₀0 : d₀ = 0 := by simp only [Finset.mem_filter, hd₀, true_and] at hnot; omega
              subst hd₀0; rw [show ((0 : ℕ) : ℤ) - 1 = -1 from rfl,
                symmRefinedEulerian_eq_zero_of_not_bounds (d := -1) (by omega)]; simp
            rw [hT_eq]
            refine Finset.sum_bij (fun p _ ↦ ⟨p.2 2 - 1, ⟨p.2 1 - p.2 2, p.2 0 + 1⟩⟩) ?_ ?_ ?_ ?_
            · intro p hp
              obtain ⟨hanti, hodd, h1, hle2, h2d, h12⟩ := Finset.mem_filter.mp hp
              have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 0
              have h1' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 1
              have h2' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 2
              simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two]
                at h0 h1' h2'
              have hev : Even (p.2 2 - 1 + (p.2 1 - p.2 2)) := by
                obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
              simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Iic]
              exact ⟨by omega, ⟨by omega, hev⟩, by omega, by omega⟩
            · intro p hp q hq heq
              obtain ⟨hpA, _, hp1, hp2, _, _⟩ := Finset.mem_filter.mp hp
              obtain ⟨hqA, _, hq1, hq2, _, _⟩ := Finset.mem_filter.mp hq
              have hfst : p.2 2 - 1 = q.2 2 - 1 := congr_arg Sigma.fst heq
              have hsnd : (⟨p.2 1 - p.2 2, p.2 0 + 1⟩ : Σ _ : ℕ, ℕ) =
                  ⟨q.2 1 - q.2 2, q.2 0 + 1⟩ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              have h21 : p.2 1 - p.2 2 = q.2 1 - q.2 2 := congr_arg Sigma.fst hsnd
              have h20 : p.2 0 + 1 = q.2 0 + 1 := eq_of_heq (Sigma.mk.inj_iff.mp hsnd).2
              have hp0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpA) 0
              have hp1' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpA) 1
              have hp2' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpA) 2
              have hq0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hqA) 0
              have hq1' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hqA) 1
              have hq2' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hqA) 2
              simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two]
                at hp0 hp1' hp2' hq0 hq1' hq2'
              exact Prod.ext (by rw [eq_fin3 p.1, eq_fin3 q.1]; congr 1 <;> omega)
                (by rw [eq_fin3 p.2, eq_fin3 q.2]; congr 1 <;> omega)
            · rintro ⟨m₁, ⟨m₂, d₀⟩⟩ ht
              simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
                Finset.mem_Iic] at ht
              obtain ⟨hm₁, ⟨hm₂, hev⟩, hd₀le, hd₀pos⟩ := ht
              have hodd : Odd (m₁ + m₂ + 1) := by obtain ⟨r, hr⟩ := hev; exact ⟨r, by omega⟩
              let p₁ := fin3 (d - d₀) (n - 3 - m₁ - m₂) (j - 2 - m₁)
              let p₂ := fin3 (d₀ - 1) (m₁ + m₂ + 1) (m₁ + 1)
              refine ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_⟩, ?_⟩
              · rw [fin3_add]; congr 1 <;> omega
              · simp only [p₁, p₂, fin3_apply_zero, fin3_apply_one, fin3_apply_two]
                exact ⟨hodd, by omega, by omega, by omega, by omega⟩
              · refine Sigma.ext (by simp [p₂]) (heq_of_eq ?_)
                exact Sigma.ext (by simp [p₂]) (heq_of_eq (by simp [p₂]; omega))
            · intro p hp
              obtain ⟨hanti, hodd, h1, hle2, h2d, h12⟩ := Finset.mem_filter.mp hp
              have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 0
              have h1' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 1
              have h2' := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 2
              simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two]
                at h0 h1' h2'
              set m₁ := p.2 2 - 1; set m₂ := p.2 1 - p.2 2; set d₀ := p.2 0 + 1
              conv_lhs => rw [eq_fin3 p.1, eq_fin3 p.2]
              rw [coeff_subst_substTXAddXY', coeff_oddOrderSpiroGF, coeff_oddSymmRefinedGF,
                ite_eq_left_iff.mpr fun h ↦ (h ⟨hodd, h1, hle2, h2d⟩).elim,
                Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
                show p.1 1 = n - 3 - m₁ - m₂ by omega, show p.1 0 = d - d₀ by omega,
                show p.1 2 = j - 2 - m₁ by omega, show p.2 1 = m₁ + m₂ + 1 by omega,
                show p.2 2 = m₁ + 1 by omega, show ((p.2 0 : ℕ) : ℤ) = (d₀ : ℤ) - 1 by omega,
                show m₁ + 1 - 1 = m₁ by omega, show m₁ + m₂ + 1 - (m₁ + 1) = m₂ by omega]
              have hch1 : ((j - 2).choose m₁ : ℚ) * (m₁.factorial : ℚ) *
                  ((j - 2 - m₁).factorial : ℚ) = ((j - 2).factorial : ℚ) := by
                simpa using congr_arg (Nat.cast (R := ℚ))
                  (Nat.choose_mul_factorial_mul_factorial (by omega : m₁ ≤ j - 2))
              have hch2 : ((n - j - 1).choose m₂ : ℚ) * (m₂.factorial : ℚ) *
                  ((n - j - 1 - m₂).factorial : ℚ) = ((n - j - 1).factorial : ℚ) := by
                simpa using congr_arg (Nat.cast (R := ℚ))
                  (Nat.choose_mul_factorial_mul_factorial (by omega : m₂ ≤ n - j - 1))
              have hch3 : ((n - 3 - m₁ - m₂).choose (j - 2 - m₁) : ℚ) *
                  ((j - 2 - m₁).factorial : ℚ) * ((n - j - 1 - m₂).factorial : ℚ) =
                  ((n - 3 - m₁ - m₂).factorial : ℚ) := by
                have := congr_arg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial
                  (by omega : j - 2 - m₁ ≤ n - 3 - m₁ - m₂))
                rw [show n - 3 - m₁ - m₂ - (j - 2 - m₁) = n - j - 1 - m₂ by omega] at this
                simpa using this
              have hf (k : ℕ) : (k.factorial : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have := hf (n - 3 - m₁ - m₂); have := hf m₁; have := hf m₂
              have := hf (j - 2); have := hf (n - j - 1)
              push_cast; field_simp; rw [← hch1, ← hch2, ← hch3]; ring
          rw [hR]; simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        · intro p hp hnotS
          rw [eq_fin3 p.1, eq_fin3 p.2, coeff_subst_substTXAddXY', coeff_oddSymmRefinedGF]
          by_cases hU : Odd (p.2 1) ∧ 1 ≤ p.2 2 ∧ p.2 2 ≤ p.2 1 ∧ 2 * p.2 0 < p.2 1
          · simp only [Finset.mem_filter, hp, hU, true_and] at hnotS
            rw [Nat.choose_eq_zero_of_lt (by omega : p.1 1 < p.1 2)]; simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbounds]
        refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
        rw [eq_fin3 p.1, eq_fin3 p.2, coeff_subst_substTXAddXY', coeff_oddSymmRefinedGF]
        by_cases hU : Odd (p.2 1) ∧ 1 ≤ p.2 2 ∧ p.2 2 ≤ p.2 1 ∧ 2 * p.2 0 < p.2 1
        · have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
          have h2 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 2
          simp only [Finsupp.add_apply, fin3_apply_one, fin3_apply_two] at h1 h2
          rw [Nat.choose_eq_zero_of_lt (by omega : p.1 1 < p.1 2)]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, coeff_oddCycleSingleGF]
      by_cases hbounds : 2 ≤ j ∧ j + 1 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hbounds).elim]
        obtain ⟨hj2, hjn⟩ := hbounds
        have hd0 : d = 0 := by by_contra hdne; apply hle; intro s; fin_cases s <;> simp <;> omega
        rw [hd0]
        have hzero : oddCycleFactorCount n 0 1 j = 0 := by
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
            oddCycleFactorCount_natCast (by omega) 0 le_rfl (by omega) (by omega) (by omega),
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro σ _ ⟨hsp, hcf⟩
          obtain ⟨_, _, _, h0L, hLJ⟩ := (hasCyclicFactor_triple_iff σ _ _ _).mp hcf
          have horb := orbitFinset_mem_orbitSet σ ⟨n - 1, by omega⟩
          have hle_sum : min (orbitDescentCount σ (orbitFinset σ ⟨n - 1, by omega⟩))
              (orbitAscentCount σ (orbitFinset σ ⟨n - 1, by omega⟩)) ≤ spiroStat σ := by
            rw [spiroStat_def]
            exact Finset.single_le_sum
              (f := fun c ↦ min (orbitDescentCount σ c) (orbitAscentCount σ c))
              (fun _ _ ↦ Nat.zero_le _) horb
          have hdes : 1 ≤ orbitDescentCount σ (orbitFinset σ ⟨n - 1, by omega⟩) :=
            (orbitDescentCount_def _ _) ▸ Finset.one_le_card.mpr ⟨⟨n - 1, by omega⟩,
              Finset.mem_filter.mpr ⟨mem_orbitFinset_self σ _,
                by rw [hLJ]; simp [Fin.lt_def]; omega⟩⟩
          have hasc : 1 ≤ orbitAscentCount σ (orbitFinset σ ⟨n - 1, by omega⟩) :=
            (orbitAscentCount_def _ _) ▸ Finset.one_le_card.mpr ⟨⟨0, by omega⟩,
              Finset.mem_filter.mpr ⟨(mem_orbitFinset_iff σ _ _).mpr
                (SameCycle.symm ⟨1, by simpa using h0L⟩), by rw [h0L]; simp [Fin.lt_def]; omega⟩⟩
          omega
        simp [hzero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbounds]
  have hmap := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) hrat
  have hmP : MvPowerSeries.map (algebraMap ℚ R) (oddCycleSingleGF ℚ) = oddCycleSingleGF R := by
    ext m; rw [eq_fin3 m, coeff_map, coeff_oddCycleSingleGF, coeff_oddCycleSingleGF]
    split_ifs <;> simp
  have hmU : MvPowerSeries.map (algebraMap ℚ R) (oddSymmRefinedGF ℚ) = oddSymmRefinedGF R := by
    ext m; rw [eq_fin3 m, coeff_map, coeff_oddSymmRefinedGF, coeff_oddSymmRefinedGF]
    split_ifs <;> simp
  have hmO : MvPowerSeries.map (algebraMap ℚ R)
      (MvPowerSeries.subst (substTXAddXY ℚ) (oddOrderSpiroGF ℚ)) =
      MvPowerSeries.subst (substTXAddXY R) (oddOrderSpiroGF R) := by
    ext m; rw [eq_fin3 m, coeff_map, coeff_subst_substTXAddXY', coeff_subst_substTXAddXY',
      coeff_oddOrderSpiroGF, coeff_oddOrderSpiroGF, map_mul, map_natCast]; simp
  simp only [map_mul, map_pow, map_X, hmP, hmU, hmO] at hmap; exact hmap

end Papers.arxiv_2102_08508

end
