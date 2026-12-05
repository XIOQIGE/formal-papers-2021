module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import Papers.arxiv_2104_13860.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2104_13860.Diam2Algorithm
import Papers.arxiv_2104_13860.Diam3Algorithm
import Papers.arxiv_2104_13860.Edwards
import Papers.arxiv_2104_13860.FamilyH
import Papers.arxiv_2104_13860.PolyTimeSolvers
import Papers.arxiv_2104_13860.TechnicalLemma

/-!
# Extensions to `List H-Coloring` (Section 5.1) and non-degenerate witnesses

This module formalizes the complexity dichotomies for `H ∈ ℋ` on diameter-2 (`main.tex:799-807`)
and diameter-3 (`main.tex:809-816`) graphs, together with unconditional non-degenerate
joint-hypothesis witnesses for the paper main theorems and structures.

## Main results

* `Papers.arxiv_2104_13860.thm_ext_diam2`: Section 5.1 diameter-2 dichotomy (`main.tex:799-807`).
* `Papers.arxiv_2104_13860.thm_ext_diam3`: Section 5.1 diameter-3 dichotomy (`main.tex:809-816`).
* `Papers.arxiv_2104_13860.nondegenerate_joint_witnesses`: unconditional non-degenerate
  joint-hypothesis witnesses for the main theorem hypotheses.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Turing.MultiTapeTM FinListGraph

section Extensions

/-! ### Part 3: Property invariance and finite checks for `C_3, C_5, C_6, C_7, P*_3, P*_4` -/

private theorem card_eq_of_iso {q₁ q₂ : ℕ} {H₁ : LoopGraph (Fin q₁)} {H₂ : LoopGraph (Fin q₂)}
    (e : H₁.Iso H₂) : q₁ = q₂ := by
  have := Fintype.card_congr e.toEquiv
  simpa using this

private theorem hasPropertyP1_of_iso {V W : Type*} {H₁ : LoopGraph V} {H₂ : LoopGraph W}
    (e : H₁.Iso H₂) (h : H₂.HasPropertyP1) : H₁.HasPropertyP1 := by
  rw [LoopGraph.hasPropertyP1_iff] at h ⊢
  intro v
  have heq : ENat.card {w : V // H₁.Adj v w} = ENat.card {w : W // H₂.Adj (e.toEquiv v) w} :=
    ENat.card_congr
      { toFun := fun x => ⟨e.toEquiv x.1, e.map_rel_iff'.mpr x.2⟩
        invFun := fun y => ⟨e.toEquiv.symm y.1,
          e.map_rel_iff'.mp (by simpa only [Equiv.apply_symm_apply] using y.2)⟩
        left_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply _ _)
        right_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply _ _) }
  rw [heq]; exact h (e.toEquiv v)

private theorem hasPropertyP2_of_iso {V W : Type*} {H₁ : LoopGraph V} {H₂ : LoopGraph W}
    (e : H₁.Iso H₂) (h : H₂.HasPropertyP2) : H₁.HasPropertyP2 := by
  rw [LoopGraph.hasPropertyP2_iff] at h ⊢
  intro u v huv
  have heq : ENat.card {w : V // H₁.Adj u w ∧ H₁.Adj v w} =
      ENat.card {w : W // H₂.Adj (e.toEquiv u) w ∧ H₂.Adj (e.toEquiv v) w} :=
    ENat.card_congr
      { toFun := fun x => ⟨e.toEquiv x.1, e.map_rel_iff'.mpr x.2.1, e.map_rel_iff'.mpr x.2.2⟩
        invFun := fun y => ⟨e.toEquiv.symm y.1,
          e.map_rel_iff'.mp (by simpa only [Equiv.apply_symm_apply] using y.2.1),
          e.map_rel_iff'.mp (by simpa only [Equiv.apply_symm_apply] using y.2.2)⟩
        left_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply _ _)
        right_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply _ _) }
  rw [heq]; exact h (e.toEquiv u) (e.toEquiv v) (fun he => huv (e.toEquiv.injective he))

private theorem hasPropertyP3_of_iso {V W : Type*} {H₁ : LoopGraph V} {H₂ : LoopGraph W}
    (e : H₁.Iso H₂) (h : H₂.HasPropertyP3) : H₁.HasPropertyP3 := by
  rw [LoopGraph.hasPropertyP3_iff] at h ⊢
  exact fun v hv => h (e.toEquiv v) (e.map_rel_iff'.mpr hv)

private theorem hasDistinctNeighborhoods_of_iso {V W : Type*} {H₁ : LoopGraph V} {H₂ : LoopGraph W}
    (e : H₁.Iso H₂) (h : H₂.HasDistinctNeighborhoods) : H₁.HasDistinctNeighborhoods := by
  rw [LoopGraph.hasDistinctNeighborhoods_iff] at h ⊢
  intro u v huv
  obtain ⟨w, hw⟩ := h (e.toEquiv u) (e.toEquiv v) (fun he => huv (e.toEquiv.injective he))
  refine ⟨e.toEquiv.symm w, ?_⟩
  rw [← e.map_rel_iff', ← e.map_rel_iff', Equiv.apply_symm_apply]
  exact hw

private theorem cycle_hasPropertyP1 (k : ℕ) (hk : 3 ≤ k) : (LoopGraph.cycle k).HasPropertyP1 := by
  classical
  rw [LoopGraph.hasPropertyP1_iff]
  intro v
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
  have hsub : Finset.univ.filter (fun w : Fin k => (LoopGraph.cycle k).Adj v w) ⊆
      {⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩,
       ⟨(v.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩} := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LoopGraph.cycle_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw.2 with h1 | h2
    · left; exact Fin.ext h1.symm
    · right; apply Fin.ext; dsimp only
      have hwlt := w.isLt; have hvlt := v.isLt
      by_cases hw1 : w.val + 1 < k
      · rw [Nat.mod_eq_of_lt hw1] at h2
        rw [show v.val + k - 1 = w.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
      · have hwq : w.val = k - 1 := by omega
        rw [hwq, show k - 1 + 1 = k by omega, Nat.mod_self] at h2
        rw [← h2, zero_add, Nat.mod_eq_of_lt (by omega), hwq]
  have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
  exact_mod_cast hle

private theorem cycle_hasPropertyP3 (k : ℕ) : (LoopGraph.cycle k).HasPropertyP3 := by
  rw [LoopGraph.hasPropertyP3_iff]
  intro v h
  exact ((LoopGraph.cycle_adj v v).mp h).1 rfl

private theorem cycle_hasPropertyP2_of_ne_four {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≠ 4) :
    (LoopGraph.cycle k).HasPropertyP2 := by
  classical
  rw [LoopGraph.hasPropertyP2_iff]
  intro u v huv
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
  suffices hle : (Finset.univ.filter fun w : Fin k =>
      (LoopGraph.cycle k).Adj u w ∧ (LoopGraph.cycle k).Adj v w).card ≤ 1 by exact_mod_cast hle
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LoopGraph.cycle_adj] at ha hb
  by_contra hab
  have hu := u.isLt; have hv := v.isLt; have ha' := a.isLt; have hb' := b.isLt
  have hne_uv : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hne_ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
  -- For any `x, y : Fin k`, `(x+1)%k = y` means `y = x+1` or `(x = k-1 ∧ y = 0)`.
  have hstep : ∀ x y : Fin k, (x.val + 1) % k = y.val →
      (x.val + 1 = y.val ∨ (x.val = k - 1 ∧ y.val = 0)) := fun x y h => by
    by_cases h1 : x.val + 1 < k
    · left; rwa [Nat.mod_eq_of_lt h1] at h
    · right; have hxq : x.val = k - 1 := by omega
      rw [hxq, show k - 1 + 1 = k by omega, Nat.mod_self] at h; exact ⟨hxq, h.symm⟩
  rcases ha.1.2 with h1 | h1 <;> rcases ha.2.2 with h2 | h2 <;>
    rcases hb.1.2 with h3 | h3 <;> rcases hb.2.2 with h4 | h4
  all_goals
    have h1' := hstep _ _ h1
    have h2' := hstep _ _ h2
    have h3' := hstep _ _ h3
    have h4' := hstep _ _ h4
    omega

private theorem cycle_hasDistinctNeighborhoods {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≠ 4) :
    (LoopGraph.cycle k).HasDistinctNeighborhoods := by
  classical
  rw [LoopGraph.hasDistinctNeighborhoods_iff]
  intro u v huv
  by_contra hall
  push Not at hall
  -- Every neighbor of `u` is a neighbor of `v`, so `u, v` share all 2 neighbors of `u`.
  let n1 : Fin k := ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let n2 : Fin k := ⟨(u.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hn1 : (LoopGraph.cycle k).Adj u n1 := by
    rw [LoopGraph.cycle_adj]
    refine ⟨fun h => ?_, Or.inl rfl⟩
    have hv := congrArg Fin.val h; dsimp [n1] at hv
    by_cases h1 : u.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show u.val = k - 1 by omega, show k - 1 + 1 = k by omega, Nat.mod_self] at hv; omega
  have hn2 : (LoopGraph.cycle k).Adj u n2 := by
    rw [LoopGraph.cycle_adj]
    have h2 : (n2.val + 1) % k = u.val := by
      dsimp [n2]
      by_cases h0 : u.val = 0
      · have hlt : k - 1 < k := by omega
        rw [h0, zero_add, Nat.mod_eq_of_lt hlt, show k - 1 + 1 = k by omega, Nat.mod_self]
      · have hlt : u.val - 1 < k := by omega
        rw [show u.val + k - 1 = (u.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt, show u.val - 1 + 1 = u.val by omega,
          Nat.mod_eq_of_lt u.isLt]
    refine ⟨fun h => ?_, Or.inr h2⟩
    have hv := congrArg Fin.val h; dsimp [n2] at hv
    by_cases h0 : u.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hlt : u.val - 1 < k := by omega
      rw [show u.val + k - 1 = (u.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt] at hv; omega
  have hne12 : n1 ≠ n2 := fun h => by
    have hv := congrArg Fin.val h; dsimp [n1, n2] at hv
    by_cases h0 : u.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · by_cases hq : u.val = k - 1
      · have hlt : k - 2 < k := by omega
        rw [hq, show k - 1 + 1 = k by omega, Nat.mod_self,
          show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt] at hv; omega
      · have hlt1 : u.val + 1 < k := by omega
        have hlt2 : u.val - 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt1, show u.val + k - 1 = (u.val - 1) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv; omega
  have hv1 : (LoopGraph.cycle k).Adj v n1 := by
    rcases hall n1 with ⟨_, hv1⟩ | ⟨hnu, _⟩
    · exact hv1
    · exact absurd hn1 hnu
  have hv2 : (LoopGraph.cycle k).Adj v n2 := by
    rcases hall n2 with ⟨_, hv2⟩ | ⟨hnu, _⟩
    · exact hv2
    · exact absurd hn2 hnu
  have hP2 := (LoopGraph.hasPropertyP2_iff.mp (cycle_hasPropertyP2_of_ne_four hk3 hk4)) u v huv
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype] at hP2
  have hle1 : (Finset.univ.filter fun w : Fin k =>
      (LoopGraph.cycle k).Adj u w ∧ (LoopGraph.cycle k).Adj v w).card ≤ 1 := by exact_mod_cast hP2
  have hsub : ({n1, n2} : Finset (Fin k)) ⊆ Finset.univ.filter fun w : Fin k =>
      (LoopGraph.cycle k).Adj u w ∧ (LoopGraph.cycle k).Adj v w := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with rfl | rfl
    · exact ⟨hn1, hv1⟩
    · exact ⟨hn2, hv2⟩
  have hge2 : 2 ≤ ({n1, n2} : Finset (Fin k)).card := by rw [Finset.card_pair hne12]
  have := hge2.trans (Finset.card_le_card hsub)
  omega

private theorem twoLoopPath3_hasDistinctNeighborhoods :
    (LoopGraph.twoLoopPath 3).HasDistinctNeighborhoods := by
  rw [LoopGraph.hasDistinctNeighborhoods_iff]
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | exact ⟨0, by simp only [LoopGraph.twoLoopPath_adj]; decide⟩
    | exact ⟨1, by simp only [LoopGraph.twoLoopPath_adj]; decide⟩

private theorem twoLoopPath4_hasDistinctNeighborhoods :
    (LoopGraph.twoLoopPath 4).HasDistinctNeighborhoods := by
  rw [LoopGraph.hasDistinctNeighborhoods_iff]
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | exact ⟨0, by simp only [LoopGraph.twoLoopPath_adj]; decide⟩
    | exact ⟨1, by simp only [LoopGraph.twoLoopPath_adj]; decide⟩

private theorem mem_P_eq_of_iso {q₁ q₂ d : ℕ} {H₁ : LoopGraph (Fin q₁)} {H₂ : LoopGraph (Fin q₂)}
    (e : H₁.Iso H₂) (hP : ListHColoringDiamEq H₂ d ∈ P (FinListGraph.enc q₂)) :
    ListHColoringDiamEq H₁ d ∈ P (FinListGraph.enc q₁) := by
  simpa using mem_P_of_iso e true (by simpa using hP)

private theorem mem_P_le_of_iso {q₁ q₂ d : ℕ} {H₁ : LoopGraph (Fin q₁)} {H₂ : LoopGraph (Fin q₂)}
    (e : H₁.Iso H₂) (hP : ListHColoringDiamLe H₂ d ∈ P (FinListGraph.enc q₂)) :
    ListHColoringDiamLe H₁ d ∈ P (FinListGraph.enc q₁) := by
  simpa using mem_P_of_iso e false (by simpa using hP)

/-! ### Part 4: Headline Section 5.1 dichotomy theorems (`main.tex:799-816`) -/

/-- Section 5.1 diameter-2 dichotomy (`main.tex:799-807`): for any fixed `H ∈ ℋ`,
`List H-Coloring` on `n`-vertex diameter-2 graphs can be solved:
1. in polynomial time if `H ∉ {C_3, C_5, P*_3}`,
2. in time `2 ^ O(n^(1/3) * (log n)^2)` if `H ∈ {C_3, C_5}`,
3. in time `2 ^ O(n^(1/2) * (log n)^(1/2))` if `H = P*_3`. -/
theorem thm_ext_diam2 {q : ℕ} (H : LoopGraph (Fin q)) (hH : H.InFamilyH) :
    (¬ H.Isomorphic (LoopGraph.cycle 3) ∧ ¬ H.Isomorphic (LoopGraph.cycle 5) ∧
        ¬ H.Isomorphic (LoopGraph.twoLoopPath 3) →
      ListHColoringDiamEq H 2 ∈ P (FinListGraph.enc q) ∧
        ListHColoringDiamLe H 2 ∈ P (FinListGraph.enc q)) ∧
    (H.Isomorphic (LoopGraph.cycle 3) ∨ H.Isomorphic (LoopGraph.cycle 5) →
      ∃ C : ℝ, 0 < C ∧
        DecidableInTimeO (ListHColoringDiamEq H 2) (FinListGraph.enc q)
          (fun I => 2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2)) ∧
        DecidableInTimeO (ListHColoringDiamLe H 2) (FinListGraph.enc q)
          (fun I => 2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2))) ∧
    (H.Isomorphic (LoopGraph.twoLoopPath 3) →
      ∃ C : ℝ, 0 < C ∧
        DecidableInTimeO (ListHColoringDiamEq H 2) (FinListGraph.enc q)
          (fun I =>
            2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2))) ∧
        DecidableInTimeO (ListHColoringDiamLe H 2) (FinListGraph.enc q)
          (fun I =>
            2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2)))) := by
  have hP1_H : H.HasPropertyP1 := (LoopGraph.inFamilyH_iff.mp hH).2.2
  simp only [LoopGraph.isomorphic_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hnc3, hnc5, hnp3⟩
    rcases inFamilyH_classification H hH with hq2 | ⟨hq3, hcls⟩
    · exact ⟨listHColoringDiamEq_mem_P_of_card_le_two hq2 H (by omega) (by omega),
        listHColoringDiamLe_mem_P_of_card_le_two hq2 H (by omega)⟩
    · simp only [LoopGraph.isomorphic_iff] at hcls
      rcases hcls with h | h | h | h
      · -- `H ≃ C_q` with `q ≥ 3`, `q ≠ 3`, `q ≠ 5`.
        obtain ⟨e⟩ := h
        by_cases hq4 : q = 4
        · subst hq4
          exact ⟨mem_P_eq_of_iso e (listHColoringDiamEq_C4_mem_P (by omega) (by omega)),
            mem_P_le_of_iso e (listHColoringDiamLe_C4_mem_P (by omega))⟩
        · have hq6 : 2 * 2 + 2 ≤ q := by
            have hne3 : q ≠ 3 := fun h => by subst h; exact hnc3 ⟨e⟩
            have hne5 : q ≠ 5 := fun h => by subst h; exact hnc5 ⟨e⟩
            omega
          exact ⟨mem_P_eq_of_iso e
              (by simpa using listHColoringDiam_cycle_mem_P (by omega) (by omega) hq6 true),
            mem_P_le_of_iso e
              (by simpa using listHColoringDiam_cycle_mem_P (by omega) (by omega) hq6 false)⟩
      · -- `H ≃ P_q`
        obtain ⟨e⟩ := h
        exact ⟨mem_P_eq_of_iso e
            (listHColoringDiamEq_path_mem_P (by omega) (by omega) (by omega)),
          mem_P_le_of_iso e (listHColoringDiamLe_path_mem_P (by omega) (by omega))⟩
      · -- `H ≃ oneLoopPath q`
        obtain ⟨e⟩ := h
        exact ⟨mem_P_eq_of_iso e
            (listHColoringDiamEq_oneLoopPath_mem_P (by omega) (by omega) (by omega)),
          mem_P_le_of_iso e (listHColoringDiamLe_oneLoopPath_mem_P (by omega) (by omega))⟩
      · -- `H ≃ twoLoopPath q` with `q ≠ 3`, so `q ≥ 4 = 2 + 2`.
        obtain ⟨e⟩ := h
        have hq4 : 2 + 2 ≤ q := by
          have hne3 : q ≠ 3 := fun h => by subst h; exact hnp3 ⟨e⟩
          omega
        exact ⟨mem_P_eq_of_iso e
            (by simpa using listHColoringDiam_twoLoopPath_mem_P (by omega) (by omega) hq4 true),
          mem_P_le_of_iso e
            (by simpa using listHColoringDiam_twoLoopPath_mem_P (by omega) (by omega) hq4 false)⟩
  · intro hiso
    have ⟨hq3, hP1, hP2, hP3⟩ :
        3 ≤ q ∧ H.HasPropertyP1 ∧ H.HasPropertyP2 ∧ H.HasPropertyP3 := by
      rcases hiso with h | h
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hP1_H,
          hasPropertyP2_of_iso e (cycle_hasPropertyP2_of_ne_four le_rfl (by decide)),
          hasPropertyP3_of_iso e (cycle_hasPropertyP3 3)⟩
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hP1_H,
          hasPropertyP2_of_iso e (cycle_hasPropertyP2_of_ne_four (by decide) (by decide)),
          hasPropertyP3_of_iso e (cycle_hasPropertyP3 5)⟩
    obtain ⟨C1, hC1, hdec1⟩ := thm_diam2_p123_eq hq3 H hP1 hP2 hP3
    obtain ⟨C2, hC2, hdec2⟩ := thm_diam2_p123_le hq3 H hP1 hP2 hP3
    refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_, ?_⟩
    · refine hdec1.mono 1 (fun I => ?_) (fun _ => by positivity)
      have h1 : (2 : ℝ) ^ (C1 * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2) ≤
          (2 : ℝ) ^ (max C1 C2 * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnn : (0 : ℝ) ≤ (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2 := by positivity
          have hle := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hnn
          linarith)
      linarith
    · refine hdec2.mono 1 (fun I => ?_) (fun _ => by positivity)
      have h1 : (2 : ℝ) ^ (C2 * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2) ≤
          (2 : ℝ) ^ (max C1 C2 * (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnn : (0 : ℝ) ≤ (I.n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ 2 := by positivity
          have hle := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hnn
          linarith)
      linarith
  · rintro ⟨e⟩
    have hq := card_eq_of_iso e
    have hDN := hasDistinctNeighborhoods_of_iso e twoLoopPath3_hasDistinctNeighborhoods
    obtain ⟨C1, hC1, hdec1⟩ :=
      thm_diam3_general_eq (by omega) H hP1_H hDN (d := 2) le_rfl (by omega)
    obtain ⟨C2, hC2, hdec2⟩ :=
      thm_diam3_general_le (by omega) H hP1_H hDN (d := 2) le_rfl (by omega)
    refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_, ?_⟩
    · refine hdec1.mono 1 (fun I => ?_) (fun _ => by positivity)
      have hnorm : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
      rw [hnorm]
      have h1 : (2 : ℝ) ^ (C1 * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2)) ≤
          (2 : ℝ) ^
            (max C1 C2 * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnn :
              (0 : ℝ) ≤ (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2) := by
            rcases Nat.eq_zero_or_pos I.n with h0 | hpos
            · simp [h0]
            · have hlog : 0 ≤ Real.log (I.n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
              positivity
          have hle := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hnn
          linarith)
      linarith
    · refine hdec2.mono 1 (fun I => ?_) (fun _ => by positivity)
      have hnorm : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
      rw [hnorm]
      have h1 : (2 : ℝ) ^ (C2 * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2)) ≤
          (2 : ℝ) ^
            (max C1 C2 * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnn :
              (0 : ℝ) ≤ (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2) := by
            rcases Nat.eq_zero_or_pos I.n with h0 | hpos
            · simp [h0]
            · have hlog : 0 ≤ Real.log (I.n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
              positivity
          have hle := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hnn
          linarith)
      linarith

/-- Section 5.1 diameter-3 dichotomy (`main.tex:809-816`): for any fixed `H ∈ ℋ`,
`List H-Coloring` on `n`-vertex diameter-3 graphs can be solved:
1. in polynomial time if `H ∉ {C_3, C_5, C_6, C_7, P*_3, P*_4}`,
2. in time `2 ^ O(n^(2/3) * (log n)^(2/3))` if `H ∈ {C_3, C_5, C_6, C_7, P*_3, P*_4}`. -/
theorem thm_ext_diam3 {q : ℕ} (H : LoopGraph (Fin q)) (hH : H.InFamilyH) :
    (¬ H.Isomorphic (LoopGraph.cycle 3) ∧ ¬ H.Isomorphic (LoopGraph.cycle 5) ∧
        ¬ H.Isomorphic (LoopGraph.cycle 6) ∧ ¬ H.Isomorphic (LoopGraph.cycle 7) ∧
        ¬ H.Isomorphic (LoopGraph.twoLoopPath 3) ∧ ¬ H.Isomorphic (LoopGraph.twoLoopPath 4) →
      ListHColoringDiamEq H 3 ∈ P (FinListGraph.enc q) ∧
        ListHColoringDiamLe H 3 ∈ P (FinListGraph.enc q)) ∧
    (H.Isomorphic (LoopGraph.cycle 3) ∨ H.Isomorphic (LoopGraph.cycle 5) ∨
        H.Isomorphic (LoopGraph.cycle 6) ∨ H.Isomorphic (LoopGraph.cycle 7) ∨
        H.Isomorphic (LoopGraph.twoLoopPath 3) ∨ H.Isomorphic (LoopGraph.twoLoopPath 4) →
      ∃ C : ℝ, 0 < C ∧
        DecidableInTimeO (ListHColoringDiamEq H 3) (FinListGraph.enc q)
          (fun I =>
            2 ^ (C * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3))) ∧
        DecidableInTimeO (ListHColoringDiamLe H 3) (FinListGraph.enc q)
          (fun I =>
            2 ^ (C * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3)))) := by
  have hP1_H : H.HasPropertyP1 := (LoopGraph.inFamilyH_iff.mp hH).2.2
  simp only [LoopGraph.isomorphic_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hnc3, hnc5, hnc6, hnc7, hnp3, hnp4⟩
    rcases inFamilyH_classification H hH with hq2 | ⟨hq3, hcls⟩
    · exact ⟨listHColoringDiamEq_mem_P_of_card_le_two hq2 H (by omega) le_rfl,
        listHColoringDiamLe_mem_P_of_card_le_two hq2 H le_rfl⟩
    · simp only [LoopGraph.isomorphic_iff] at hcls
      rcases hcls with h | h | h | h
      · obtain ⟨e⟩ := h
        by_cases hq4 : q = 4
        · subst hq4
          exact ⟨mem_P_eq_of_iso e (listHColoringDiamEq_C4_mem_P (by omega) le_rfl),
            mem_P_le_of_iso e (listHColoringDiamLe_C4_mem_P le_rfl)⟩
        · have hq8 : 2 * 3 + 2 ≤ q := by
            have hne3 : q ≠ 3 := fun h => by subst h; exact hnc3 ⟨e⟩
            have hne5 : q ≠ 5 := fun h => by subst h; exact hnc5 ⟨e⟩
            have hne6 : q ≠ 6 := fun h => by subst h; exact hnc6 ⟨e⟩
            have hne7 : q ≠ 7 := fun h => by subst h; exact hnc7 ⟨e⟩
            omega
          exact ⟨mem_P_eq_of_iso e
              (by simpa using listHColoringDiam_cycle_mem_P (by omega) le_rfl hq8 true),
            mem_P_le_of_iso e
              (by simpa using listHColoringDiam_cycle_mem_P (by omega) le_rfl hq8 false)⟩
      · obtain ⟨e⟩ := h
        exact ⟨mem_P_eq_of_iso e (listHColoringDiamEq_path_mem_P (by omega) (by omega) le_rfl),
          mem_P_le_of_iso e (listHColoringDiamLe_path_mem_P (by omega) le_rfl)⟩
      · obtain ⟨e⟩ := h
        exact ⟨mem_P_eq_of_iso e
            (listHColoringDiamEq_oneLoopPath_mem_P (by omega) (by omega) le_rfl),
          mem_P_le_of_iso e (listHColoringDiamLe_oneLoopPath_mem_P (by omega) le_rfl)⟩
      · obtain ⟨e⟩ := h
        have hq5 : 3 + 2 ≤ q := by
          have hne3 : q ≠ 3 := fun h => by subst h; exact hnp3 ⟨e⟩
          have hne4 : q ≠ 4 := fun h => by subst h; exact hnp4 ⟨e⟩
          omega
        exact ⟨mem_P_eq_of_iso e
            (by simpa using listHColoringDiam_twoLoopPath_mem_P (by omega) le_rfl hq5 true),
          mem_P_le_of_iso e
            (by simpa using listHColoringDiam_twoLoopPath_mem_P (by omega) le_rfl hq5 false)⟩
  · intro hiso
    have ⟨hq1, hDN⟩ : 1 ≤ q ∧ H.HasDistinctNeighborhoods := by
      rcases hiso with h | h | h | h | h | h
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hasDistinctNeighborhoods_of_iso e
          (cycle_hasDistinctNeighborhoods le_rfl (by decide))⟩
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hasDistinctNeighborhoods_of_iso e
          (cycle_hasDistinctNeighborhoods (by decide) (by decide))⟩
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hasDistinctNeighborhoods_of_iso e
          (cycle_hasDistinctNeighborhoods (by decide) (by decide))⟩
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hasDistinctNeighborhoods_of_iso e
          (cycle_hasDistinctNeighborhoods (by decide) (by decide))⟩
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hasDistinctNeighborhoods_of_iso e twoLoopPath3_hasDistinctNeighborhoods⟩
      · obtain ⟨e⟩ := h
        have hq := card_eq_of_iso e
        exact ⟨by omega, hasDistinctNeighborhoods_of_iso e twoLoopPath4_hasDistinctNeighborhoods⟩
    obtain ⟨C1, hC1, hdec1⟩ :=
      thm_diam3_general_eq hq1 H hP1_H hDN (d := 3) (by omega) le_rfl
    obtain ⟨C2, hC2, hdec2⟩ :=
      thm_diam3_general_le hq1 H hP1_H hDN (d := 3) (by omega) le_rfl
    refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_, ?_⟩
    · refine hdec1.mono 1 (fun I => ?_) (fun _ => by positivity)
      have hnorm : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 : ℝ) / 3 := by norm_num
      rw [hnorm]
      have h1 : (2 : ℝ) ^ (C1 * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
          (2 : ℝ) ^
            (max C1 C2 * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnn :
              (0 : ℝ) ≤ (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3) := by
            rcases Nat.eq_zero_or_pos I.n with h0 | hpos
            · simp [h0]
            · have hlog : 0 ≤ Real.log (I.n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
              positivity
          have hle := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hnn
          linarith)
      linarith
    · refine hdec2.mono 1 (fun I => ?_) (fun _ => by positivity)
      have hnorm : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 : ℝ) / 3 := by norm_num
      rw [hnorm]
      have h1 : (2 : ℝ) ^ (C2 * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3)) ≤
          (2 : ℝ) ^
            (max C1 C2 * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hnn :
              (0 : ℝ) ≤ (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3) := by
            rcases Nat.eq_zero_or_pos I.n with h0 | hpos
            · simp [h0]
            · have hlog : 0 ≤ Real.log (I.n : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
              positivity
          have hle := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hnn
          linarith)
      linarith

/-! ### Part 5: Unconditional non-degenerate joint-hypothesis witnesses -/

private theorem adj_of_bool {q : ℕ} (I : FinListGraph q) {u v : Fin I.n}
    (h : I.adj u v = true) : I.toSimpleGraph.Adj u v :=
  (FinListGraph.toSimpleGraph_adj I u v).mpr h

private theorem not_adj_of_bool {q : ℕ} (I : FinListGraph q) {u v : Fin I.n}
    (h : I.adj u v = false) : ¬ I.toSimpleGraph.Adj u v := by
  rw [FinListGraph.toSimpleGraph_adj]; simp [h]

private theorem cycle_toSimple_adj {k : ℕ} {u v : Fin k}
    (h : u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)) :
    (LoopGraph.cycle k).toSimpleGraph.Adj u v := by
  rw [LoopGraph.toSimpleGraph_adj, LoopGraph.cycle_adj]; exact ⟨h.1, h⟩

private theorem twoLoopPath_toSimple_adj {k : ℕ} {u v : Fin k}
    (h1 : u ≠ v) (h2 : u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    (LoopGraph.twoLoopPath k).toSimpleGraph.Adj u v := by
  rw [LoopGraph.toSimpleGraph_adj, LoopGraph.twoLoopPath_adj]; exact ⟨h1, Or.inl h2⟩

/-- Non-degenerate 5-cycle instance witnessing both membership in `ListThreeColoringDiamEq 2` and
all joint hypotheses of `lemma_technical` (degree `2 ≤ 5^(2/3)`, full 2-ball, common-neighbor
bound `≤ 5^(2/3)`, and a proper 3-coloring with a color class of size `2 ≥ 5 / 3`). -/
private def witnessC5Inst : FinListGraph 3 where
  n := 5
  adj u v := decide (u ≠ v ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))
  adj_symm u v := by fin_cases u <;> fin_cases v <;> decide
  adj_irrefl u := by fin_cases u <;> decide
  list _ _ := true

/-- Non-3-colorable 5-vertex diameter-2 graph (`K₄` plus one leaf attached to vertex `0`). -/
private def witnessK4LeafInst : FinListGraph 3 where
  n := 5
  adj u v := decide (u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (u.val = 0 ∧ v.val = 4) ∨
    (u.val = 4 ∧ v.val = 0)))
  adj_symm u v := by fin_cases u <;> fin_cases v <;> decide
  adj_irrefl u := by fin_cases u <;> decide
  list _ _ := true

/-- Non-degenerate 4-vertex path `P₄` witnessing `ListThreeColoringDiamEq 3`. -/
private def witnessP4Inst : FinListGraph 3 where
  n := 4
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  adj_symm u v := by fin_cases u <;> fin_cases v <;> decide
  adj_irrefl u := by fin_cases u <;> decide
  list _ _ := true

private theorem edist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edist u v ≤ 1 := by
  simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons h .nil)

private theorem edist_le_two_of_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.edist u v ≤ 2 := by
  have h := SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (.cons h2 .nil))
  exact h.trans (by norm_num)

private theorem edist_le_three_of_adj {V : Type*} {G : SimpleGraph V} {u w₁ w₂ v : V}
    (h1 : G.Adj u w₁) (h2 : G.Adj w₁ w₂) (h3 : G.Adj w₂ v) : G.edist u v ≤ 3 := by
  have h := SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (.cons h2 (.cons h3 .nil)))
  exact h.trans (by norm_num)

private theorem witnessC5_diam : witnessC5Inst.toSimpleGraph.ediam = 2 := by
  have hle : witnessC5Inst.toSimpleGraph.ediam ≤ 2 := by
    refine iSup_le fun u => iSup_le fun v => ?_
    fin_cases u <;> fin_cases v
    all_goals first
      | (rw [SimpleGraph.edist_self]; exact bot_le)
      | exact (edist_le_one_of_adj (adj_of_bool witnessC5Inst (by decide))).trans (by norm_num)
      | exact edist_le_two_of_adj (w := (0 : Fin 5))
          (adj_of_bool witnessC5Inst (by decide)) (adj_of_bool witnessC5Inst (by decide))
      | exact edist_le_two_of_adj (w := (1 : Fin 5))
          (adj_of_bool witnessC5Inst (by decide)) (adj_of_bool witnessC5Inst (by decide))
      | exact edist_le_two_of_adj (w := (2 : Fin 5))
          (adj_of_bool witnessC5Inst (by decide)) (adj_of_bool witnessC5Inst (by decide))
      | exact edist_le_two_of_adj (w := (3 : Fin 5))
          (adj_of_bool witnessC5Inst (by decide)) (adj_of_bool witnessC5Inst (by decide))
      | exact edist_le_two_of_adj (w := (4 : Fin 5))
          (adj_of_bool witnessC5Inst (by decide)) (adj_of_bool witnessC5Inst (by decide))
  have hge : (2 : ℕ∞) ≤ witnessC5Inst.toSimpleGraph.ediam := by
    refine le_trans ?_ (witnessC5Inst.toSimpleGraph.edist_le_ediam (u := (0 : Fin 5))
      (v := (2 : Fin 5)))
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw⟩ := witnessC5Inst.toSimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (by decide) hlt.le)
    have hlen : w.length < 2 := by exact_mod_cast (hw ▸ hlt : (w.length : ℕ∞) < 2)
    cases w with
    | cons h1 rest =>
      cases rest with
      | nil => exact not_adj_of_bool witnessC5Inst (by decide) h1
      | cons _ rest2 =>
        have : rest2.length + 2 < 2 := hlen
        omega
  exact le_antisymm hle hge

private theorem witnessK4_diam_nocol :
    witnessK4LeafInst.toSimpleGraph.ediam = 2 ∧
      witnessK4LeafInst ∉ ListThreeColoringDiamEq 2 := by
  have hdiam : witnessK4LeafInst.toSimpleGraph.ediam = 2 := by
    have hle : witnessK4LeafInst.toSimpleGraph.ediam ≤ 2 := by
      refine iSup_le fun u => iSup_le fun v => ?_
      fin_cases u <;> fin_cases v
      all_goals first
        | (rw [SimpleGraph.edist_self]; exact bot_le)
        | exact (edist_le_one_of_adj (adj_of_bool witnessK4LeafInst (by decide))).trans
            (by norm_num)
        | exact edist_le_two_of_adj (w := (0 : Fin 5))
            (adj_of_bool witnessK4LeafInst (by decide)) (adj_of_bool witnessK4LeafInst (by decide))
    have hge : (2 : ℕ∞) ≤ witnessK4LeafInst.toSimpleGraph.ediam := by
      refine le_trans ?_ (witnessK4LeafInst.toSimpleGraph.edist_le_ediam (u := (4 : Fin 5))
        (v := (1 : Fin 5)))
      by_contra hlt
      push Not at hlt
      obtain ⟨w, hw⟩ := witnessK4LeafInst.toSimpleGraph.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (by decide) hlt.le)
      have hlen : w.length < 2 := by exact_mod_cast (hw ▸ hlt : (w.length : ℕ∞) < 2)
      cases w with
      | cons h1 rest =>
        cases rest with
        | nil => exact not_adj_of_bool witnessK4LeafInst (by decide) h1
        | cons _ rest2 =>
          have : rest2.length + 2 < 2 := hlen
          omega
    exact le_antisymm hle hge
  refine ⟨hdiam, fun hmem => ?_⟩
  rw [mem_listThreeColoringDiamEq, hasListColoring_iff] at hmem
  obtain ⟨c, _⟩ := hmem.2
  have h01 : c (0 : Fin 5) ≠ c (1 : Fin 5) :=
    c.valid (adj_of_bool witnessK4LeafInst (u := (0 : Fin 5)) (v := (1 : Fin 5)) (by decide))
  have h02 : c (0 : Fin 5) ≠ c (2 : Fin 5) :=
    c.valid (adj_of_bool witnessK4LeafInst (u := (0 : Fin 5)) (v := (2 : Fin 5)) (by decide))
  have h03 : c (0 : Fin 5) ≠ c (3 : Fin 5) :=
    c.valid (adj_of_bool witnessK4LeafInst (u := (0 : Fin 5)) (v := (3 : Fin 5)) (by decide))
  have h12 : c (1 : Fin 5) ≠ c (2 : Fin 5) :=
    c.valid (adj_of_bool witnessK4LeafInst (u := (1 : Fin 5)) (v := (2 : Fin 5)) (by decide))
  have h13 : c (1 : Fin 5) ≠ c (3 : Fin 5) :=
    c.valid (adj_of_bool witnessK4LeafInst (u := (1 : Fin 5)) (v := (3 : Fin 5)) (by decide))
  have h23 : c (2 : Fin 5) ≠ c (3 : Fin 5) :=
    c.valid (adj_of_bool witnessK4LeafInst (u := (2 : Fin 5)) (v := (3 : Fin 5)) (by decide))
  have hcard : ({c (0 : Fin 5), c (1 : Fin 5), c (2 : Fin 5), c (3 : Fin 5)} :
      Finset (Fin 3)).card ≤ 3 :=
    (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at hcard
  omega

private theorem witnessP4_diam : witnessP4Inst.toSimpleGraph.ediam = 3 := by
  have hle : witnessP4Inst.toSimpleGraph.ediam ≤ 3 := by
    refine iSup_le fun u => iSup_le fun v => ?_
    fin_cases u <;> fin_cases v
    all_goals first
      | (rw [SimpleGraph.edist_self]; exact bot_le)
      | exact (edist_le_one_of_adj (adj_of_bool witnessP4Inst (by decide))).trans (by norm_num)
      | exact (edist_le_two_of_adj (w := (1 : Fin 4))
          (adj_of_bool witnessP4Inst (by decide)) (adj_of_bool witnessP4Inst (by decide))).trans
          (by norm_num)
      | exact (edist_le_two_of_adj (w := (2 : Fin 4))
          (adj_of_bool witnessP4Inst (by decide)) (adj_of_bool witnessP4Inst (by decide))).trans
          (by norm_num)
      | exact edist_le_three_of_adj (w₁ := (1 : Fin 4)) (w₂ := (2 : Fin 4))
          (adj_of_bool witnessP4Inst (by decide)) (adj_of_bool witnessP4Inst (by decide))
          (adj_of_bool witnessP4Inst (by decide))
      | exact edist_le_three_of_adj (w₁ := (2 : Fin 4)) (w₂ := (1 : Fin 4))
          (adj_of_bool witnessP4Inst (by decide)) (adj_of_bool witnessP4Inst (by decide))
          (adj_of_bool witnessP4Inst (by decide))
  have hge : (3 : ℕ∞) ≤ witnessP4Inst.toSimpleGraph.ediam := by
    refine le_trans ?_ (witnessP4Inst.toSimpleGraph.edist_le_ediam (u := (0 : Fin 4))
      (v := (3 : Fin 4)))
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw⟩ := witnessP4Inst.toSimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (by decide) hlt.le)
    have hlen : w.length < 3 := by exact_mod_cast (hw ▸ hlt : (w.length : ℕ∞) < 3)
    cases w with
    | @cons _ x _ h1 rest =>
      cases rest with
      | nil => exact not_adj_of_bool witnessP4Inst (by decide) h1
      | @cons _ y _ h2 rest2 =>
        cases rest2 with
        | nil =>
          have h1' : witnessP4Inst.adj (0 : Fin 4) x = true :=
            (FinListGraph.toSimpleGraph_adj witnessP4Inst (0 : Fin 4) x).mp h1
          have h2' : witnessP4Inst.adj x (3 : Fin 4) = true :=
            (FinListGraph.toSimpleGraph_adj witnessP4Inst x (3 : Fin 4)).mp h2
          fin_cases x <;> simp [witnessP4Inst] at h1' h2'
        | cons _ rest3 =>
          have : rest3.length + 3 < 3 := hlen
          omega
  exact le_antisymm hle hge

private theorem cycle5_inFamilyH : (LoopGraph.cycle 5).InFamilyH := by
  rw [LoopGraph.inFamilyH_iff, LoopGraph.connected_iff]
  refine ⟨inferInstance, ⟨fun u v => ?_⟩, cycle_hasPropertyP1 5 (by decide)⟩
  fin_cases u <;> fin_cases v
  all_goals first
    | exact SimpleGraph.Reachable.refl _
    | exact SimpleGraph.Adj.reachable (cycle_toSimple_adj (by decide))
    | exact (SimpleGraph.Adj.reachable (v := (1 : Fin 5))
        (cycle_toSimple_adj (by decide))).trans
        (SimpleGraph.Adj.reachable (cycle_toSimple_adj (by decide)))
    | exact (SimpleGraph.Adj.reachable (v := (2 : Fin 5))
        (cycle_toSimple_adj (by decide))).trans
        (SimpleGraph.Adj.reachable (cycle_toSimple_adj (by decide)))
    | exact (SimpleGraph.Adj.reachable (v := (3 : Fin 5))
        (cycle_toSimple_adj (by decide))).trans
        (SimpleGraph.Adj.reachable (cycle_toSimple_adj (by decide)))
    | exact (SimpleGraph.Adj.reachable (v := (4 : Fin 5))
        (cycle_toSimple_adj (by decide))).trans
        (SimpleGraph.Adj.reachable (cycle_toSimple_adj (by decide)))
    | exact (SimpleGraph.Adj.reachable (v := (0 : Fin 5))
        (cycle_toSimple_adj (by decide))).trans
        (SimpleGraph.Adj.reachable (cycle_toSimple_adj (by decide)))

private theorem twoLoopPath3_inFamilyH : (LoopGraph.twoLoopPath 3).InFamilyH := by
  rw [LoopGraph.inFamilyH_iff, LoopGraph.connected_iff, LoopGraph.hasPropertyP1_iff]
  refine ⟨inferInstance, ⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    all_goals first
      | exact SimpleGraph.Reachable.refl _
      | exact SimpleGraph.Adj.reachable (twoLoopPath_toSimple_adj (by decide) (by decide))
      | exact (SimpleGraph.Adj.reachable (v := (1 : Fin 3))
          (twoLoopPath_toSimple_adj (by decide) (by decide))).trans
          (SimpleGraph.Adj.reachable (twoLoopPath_toSimple_adj (by decide) (by decide)))
  · intro v
    let instP3 : DecidableRel (LoopGraph.twoLoopPath 3).Adj := fun a b =>
      decidable_of_iff _ (LoopGraph.twoLoopPath_adj a b).symm
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype]
    have hle : ∀ x : Fin 3,
        (Finset.univ.filter fun w : Fin 3 => (LoopGraph.twoLoopPath 3).Adj x w).card ≤ 2 := by
      decide
    exact_mod_cast hle v

/-- Non-degenerate witness proving `ListThreeColoringDiamEq 2` is neither empty nor universal,
`ListThreeColoringDiamEq 3` is nonempty, `C₅` satisfies all joint hypotheses of `lemma_technical`
and `IsReducedH`, and `C₅, P*_3 ∈ ℋ`. -/
theorem nondegenerate_joint_witnesses :
    (∃ I : FinListGraph 3, I.n = 5 ∧ I ∈ ListThreeColoringDiamEq 2 ∧
      IsReducedH I.toSimpleGraph LoopGraph.K3 I.listFinset) ∧
    (∃ I : FinListGraph 3, I.n = 5 ∧ I.toSimpleGraph.ediam = 2 ∧
      I ∉ ListThreeColoringDiamEq 2) ∧
    (∃ I : FinListGraph 3, I.n = 4 ∧ I ∈ ListThreeColoringDiamEq 3) ∧
    (LoopGraph.cycle 5).InFamilyH ∧
    (LoopGraph.twoLoopPath 3).InFamilyH ∧
    (∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (φ : G.Coloring (Fin 3)) (a : Fin 3),
      (∀ v, (G.degree v : ℝ) ≤ (Fintype.card (Fin 5) : ℝ) ^ (2 / 3 : ℝ)) ∧
      (∀ v, (Fintype.card (Fin 5) : ℝ) -
          (1 / 36 : ℝ) * (Fintype.card (Fin 5) : ℝ) ^ (2 / 3 : ℝ) ≤
        ((closedBall G 2 v).ncard : ℝ)) ∧
      (∀ u v, u ≠ v →
        ({w : Fin 5 | ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z}.ncard : ℝ) ≤
          (Fintype.card (Fin 5) : ℝ) ^ (2 / 3 : ℝ)) ∧
      Fintype.card (Fin 5) ≤ 3 * (Finset.univ.filter fun v : Fin 5 => φ v = a).card) := by
  let G5 : SimpleGraph (Fin 5) := witnessC5Inst.toSimpleGraph
  let instG5 : DecidableRel G5.Adj := fun u v =>
    decidable_of_iff (witnessC5Inst.adj u v = true) (FinListGraph.toSimpleGraph_adj _ _ _).symm
  let φC5 : witnessC5Inst.toSimpleGraph.Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk ![0, 1, 0, 1, 2] fun {u v} h => by
      rw [FinListGraph.toSimpleGraph_adj] at h
      fin_cases u <;> fin_cases v <;> simp_all [witnessC5Inst]
  let φ5 : G5.Coloring (Fin 3) := φC5
  let φP4 : witnessP4Inst.toSimpleGraph.Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk ![0, 1, 0, 1] fun {u v} h => by
      rw [FinListGraph.toSimpleGraph_adj] at h
      fin_cases u <;> fin_cases v <;> simp_all [witnessP4Inst]
  have hC5_list : ∀ v : Fin witnessC5Inst.n, witnessC5Inst.listFinset v = Finset.univ := fun v => by
    ext c; rw [FinListGraph.mem_listFinset]; simp [witnessC5Inst]
  have hC5_red : IsReducedH witnessC5Inst.toSimpleGraph LoopGraph.K3 witnessC5Inst.listFinset := by
    rw [isReducedH_iff]
    refine ⟨?_, fun v => by rw [hC5_list]; exact Finset.univ_nonempty,
      ⟨⟨0, by decide⟩, by rw [hC5_list]; simp⟩⟩
    rw [isR1Closed_iff]
    intro v c hv
    rw [hC5_list] at hv
    have := congrArg Finset.card hv
    simp at this
  have h2_le_5 : (2 : ℝ) ≤ (5 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h8 : ((2 : ℝ) ^ (3 : ℝ)) ≤ ((5 : ℝ) ^ (2 : ℝ)) := by norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((5 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
      _ = (5 : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨⟨witnessC5Inst, rfl, mem_listThreeColoringDiamEq.mpr ⟨witnessC5_diam,
      hasListColoring_iff.mpr ⟨φC5, fun v => by rw [hC5_list]; exact Finset.mem_univ _⟩⟩, hC5_red⟩,
    ⟨witnessK4LeafInst, rfl, witnessK4_diam_nocol⟩,
    ⟨witnessP4Inst, rfl, mem_listThreeColoringDiamEq.mpr ⟨witnessP4_diam, hasListColoring_iff.mpr
      ⟨φP4, fun v => by rw [FinListGraph.mem_listFinset]; simp [witnessP4Inst]⟩⟩⟩,
    cycle5_inFamilyH, twoLoopPath3_inFamilyH,
    G5, instG5, φ5, 0, ?_, ?_, ?_, ?_⟩
  · intro v
    have hd : G5.degree v = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    rw [hd, Fintype.card_fin]; exact_mod_cast h2_le_5
  · intro v
    have hball_univ : closedBall G5 2 v = Set.univ := by
      ext u
      rw [mem_closedBall]
      simp only [Set.mem_univ, iff_true]
      exact (G5.edist_le_ediam).trans witnessC5_diam.le
    rw [hball_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have : (0 : ℝ) ≤ (1 / 36 : ℝ) * (5 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · intro u v huv
    have hle2 : ({w : Fin 5 | ∃ z, G5.Adj u z ∧ G5.Adj v z ∧ G5.Adj w z}.ncard) ≤ 2 := by
      rw [Set.ncard_eq_toFinset_card']
      have hcard : ∀ a b : Fin 5, a ≠ b →
          (Finset.univ.filter fun w : Fin 5 => ∃ z : Fin 5,
            G5.Adj a z ∧ G5.Adj b z ∧ G5.Adj w z).card ≤ 2 := by decide
      convert hcard u v huv using 2
      ext w; simp
    have hcast : (({w : Fin 5 | ∃ z, G5.Adj u z ∧ G5.Adj v z ∧ G5.Adj w z}.ncard : ℕ) : ℝ) ≤
        2 := by exact_mod_cast hle2
    rw [Fintype.card_fin]
    exact hcast.trans h2_le_5
  · have hc0 : (Finset.univ.filter fun v : Fin 5 => φ5 v = 0).card = 2 := by decide
    rw [Fintype.card_fin, hc0]; omega

end Extensions

end Papers.arxiv_2104_13860
