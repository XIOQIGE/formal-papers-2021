module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08292.SiAntimatchingDP

import Mathlib.Data.Finset.Max

/-!
# Dynamic Programming for Path-Tree Anti Tai Mappings and General Tree Lower Bound (Section 3.1)

This module formalizes Theorem 3.1 (`thmopt`, `main.tex:395-410`) and Corollary 3.1 (`mainc`,
`main.tex:417-422`) of *Anti Tai Mapping for Unordered Labeled Trees* (`arXiv:2107.08292`):

- **Theorem 3.1 (`thmopt`)**: `gammaDP` defines the path-tree dynamic program `γ(x, u, v)`, and
  `maxWeightAntiTaiPathSubtree_eq_gammaDP` proves exact equality between the maximum weight of an
  anti Tai mapping on `[u, v] × τ(x)` and `γ(x, u, v)` for all nonnegative weights `w`, together
  with the full path-tree specialization `thmopt_pathTree`.
- **Corollary 3.1 (`mainc`)**: `antiTaiLowerDPAux` and `antiTaiLowerDPOpt` define the lower-bound
  dynamic program `f` obtained by replacing `α` with `γ` in the alternating recursion, and
  `antiTaiLowerDPOpt_le_maxWeightAntiTai` proves
  `max (f(r(T₁), r(T₂))) (f(r(T₂), r(T₁))) ≤ maxWeightAntiTai hT₁ r₁ hT₂ r₂ w`.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

/-! ### Theorem 3.1 (`thmopt`): Optimal Path-Tree Anti Tai Mapping DP `γ(x, u, v)` -/

section PathTreeDP

variable {V₁ V₂ R : Type*} [Fintype V₂]
  [AddCommMonoid R] [LinearOrder R]
  {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Dynamic programming table `γ(x, u, v)` of Theorem 3.1 (`main.tex:397-405`) computing the
maximum weight of an anti Tai mapping between the path interval `[u, v]` in `(T₁, r₁)` and the
subtree `τ(x)` in `(T₂, r₂)`. -/
noncomputable def gammaDP (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u v : V₁) : R := by
  classical
  exact w v x +
    if hvu : v = u ∨ ¬ hT₁.IsAncestor r₁ u v then
      ∑ y ∈ (childrenFin hT₂ r₂ x).attach, gammaDP hT₁ r₁ hT₂ r₂ w y.1 u v
    else
      max
        (∑ y ∈ (childrenFin hT₂ r₂ x).attach, gammaDP hT₁ r₁ hT₂ r₂ w y.1 u v)
        (gammaDP hT₁ r₁ hT₂ r₂ w x u (hT₁.treeParent r₁ v))
termination_by T₁.vertexLength r₁ v + (sectorFinset hT₂ r₂ x).card
decreasing_by
  · have hy : hT₂.IsChild r₂ x y.1 := (mem_childrenFin_iff hT₂).mp y.2
    have hlt := card_sectorFinset_lt_of_strictAncestor hT₂ ⟨hy.isAncestor, hy.ne⟩
    omega
  · have hy : hT₂.IsChild r₂ x y.1 := (mem_childrenFin_iff hT₂).mp y.2
    have hlt := card_sectorFinset_lt_of_strictAncestor hT₂ ⟨hy.isAncestor, hy.ne⟩
    omega
  · push Not at hvu
    have hvr : v ≠ r₁ := by
      intro h
      rw [h] at hvu
      exact hvu.1 (hT₁.isAncestor_root_iff.mp hvu.2).symm
    have hlen := hT₁.vertexLength_treeParent_add_one hvr
    omega

/-- Unfolding equation for `gammaDP` when `v = u`. -/
theorem gammaDP_eq_self (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) (u : V₁) :
    gammaDP hT₁ r₁ hT₂ r₂ w x u u =
      w u x + ∑ y ∈ childrenFin hT₂ r₂ x, gammaDP hT₁ r₁ hT₂ r₂ w y u u := by
  rw [gammaDP]
  simp only [true_or, ↓reduceDIte]
  congr 1
  exact Finset.sum_attach (childrenFin hT₂ r₂ x) (fun y ↦ gammaDP hT₁ r₁ hT₂ r₂ w y u u)

/-- Unfolding equation for `gammaDP` when `u < v`. -/
theorem gammaDP_eq_of_strictAncestor (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (x : V₂) {u v : V₁} (huv : StrictAncestor hT₁ r₁ u v) :
    gammaDP hT₁ r₁ hT₂ r₂ w x u v =
      w v x + max
        (∑ y ∈ childrenFin hT₂ r₂ x, gammaDP hT₁ r₁ hT₂ r₂ w y u v)
        (gammaDP hT₁ r₁ hT₂ r₂ w x u (hT₁.treeParent r₁ v)) := by
  rw [gammaDP]
  have hcond : ¬ (v = u ∨ ¬ hT₁.IsAncestor r₁ u v) := by
    push Not
    exact ⟨huv.2.symm, huv.1⟩
  simp only [hcond, ↓reduceDIte]
  congr 2
  exact Finset.sum_attach (childrenFin hT₂ r₂ x) (fun y ↦ gammaDP hT₁ r₁ hT₂ r₂ w y u v)

/-- Maximum weight of an anti Tai mapping restricted to `[u, v] × τ(x)`. -/
noncomputable def maxWeightAntiTaiPathSubtree [Fintype V₁] (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (w : V₁ → V₂ → R) (x : V₂) (u v : V₁) : R :=
  maxWeightOver
    (fun M ↦ IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
      ∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ x p.2) w

omit [Fintype V₂] in
/-- Helper: `(v, x)` forms an anti Tai pair with every distinct pair `(k, l) ∈ [u, v] × τ(x)`. -/
private theorem antiTai_pair_corner {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {v k : V₁} {x l : V₂}
    (hk : hT₁.IsAncestor r₁ k v) (hl : hT₂.IsAncestor r₂ x l) (hne : (k, l) ≠ (v, x)) :
    ((hT₁.IsAncestor r₁ k v ↔ ¬ hT₂.IsAncestor r₂ l x) ∨
      (hT₁.IsAncestor r₁ v k ↔ ¬ hT₂.IsAncestor r₂ x l)) := by
  by_cases hlx : l = x
  · subst hlx
    have hkv : k ≠ v := fun h ↦ hne (Prod.ext h rfl)
    have hnot_vk : ¬ hT₁.IsAncestor r₁ v k := fun hvk ↦ hkv (hT₁.isAncestor_antisymm hk hvk)
    exact Or.inr ⟨fun h ↦ (hnot_vk h).elim, fun h ↦ (h hl).elim⟩
  · have hnot_lx : ¬ hT₂.IsAncestor r₂ l x := fun hlx' ↦ hlx (hT₂.isAncestor_antisymm hlx' hl)
    exact Or.inl ⟨fun _ ↦ hnot_lx, fun _ ↦ hk⟩

/-- Soundness of `gammaDP`: for any `u ≤ v` in `(T₁, r₁)` and any `x ∈ V₂`, there exists a valid
anti Tai mapping `M ⊆ [u, v] × τ(x)` of weight `gammaDP hT₁ r₁ hT₂ r₂ w x u v`. -/
theorem exists_antiTai_eq_gammaDP [Fintype V₁] (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (w : V₁ → V₂ → R) :
    ∀ (x : V₂) (u v : V₁), hT₁.IsAncestor r₁ u v →
      ∃ M : Finset (V₁ × V₂),
        IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ x p.2) ∧
        mappingWeight w M = gammaDP hT₁ r₁ hT₂ r₂ w x u v := by
  classical
  suffices h : ∀ n (x : V₂) (u v : V₁),
      T₁.vertexLength r₁ v + (sectorFinset hT₂ r₂ x).card = n →
      hT₁.IsAncestor r₁ u v →
      ∃ M : Finset (V₁ × V₂),
        IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ x p.2) ∧
        mappingWeight w M = gammaDP hT₁ r₁ hT₂ r₂ w x u v by
    intro x u v huv
    exact h _ x u v rfl huv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x u v hn huv
    -- Helper constructing the children-union mapping `{(v, x)} ∪ ⋃_{y ∈ c(x)} M_y`.
    have hchildren_branch :
        ∃ M : Finset (V₁ × V₂),
          IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
          (∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ x p.2) ∧
          mappingWeight w M =
            w v x + ∑ y ∈ childrenFin hT₂ r₂ x, gammaDP hT₁ r₁ hT₂ r₂ w y u v := by
      have hex : ∀ y : V₂, y ∈ childrenFin hT₂ r₂ x →
          ∃ My : Finset (V₁ × V₂),
            IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (My : Set (V₁ × V₂)) ∧
            (∀ p ∈ My, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ y p.2) ∧
            mappingWeight w My = gammaDP hT₁ r₁ hT₂ r₂ w y u v := by
        intro y hy
        have hxy : hT₂.IsChild r₂ x y := (mem_childrenFin_iff hT₂).mp hy
        have hlt : T₁.vertexLength r₁ v + (sectorFinset hT₂ r₂ y).card < n := by
          have hcard := card_sectorFinset_lt_of_strictAncestor hT₂ ⟨hxy.isAncestor, hxy.ne⟩
          omega
        exact ih _ hlt y u v rfl huv
      let childM : V₂ → Finset (V₁ × V₂) := fun y ↦
        if hy : y ∈ childrenFin hT₂ r₂ x then Classical.choose (hex y hy) else ∅
      have hchildM_anti : ∀ y (hy : y ∈ childrenFin hT₂ r₂ x),
          IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (childM y : Set (V₁ × V₂)) := by
        intro y hy
        simp only [childM, hy, ↓reduceDIte]
        exact (Classical.choose_spec (hex y hy)).1
      have hchildM_sub : ∀ y (hy : y ∈ childrenFin hT₂ r₂ x), ∀ p ∈ childM y,
          p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ y p.2 := by
        intro y hy
        simp only [childM, hy, ↓reduceDIte]
        exact (Classical.choose_spec (hex y hy)).2.1
      have hchildM_w : ∀ y (hy : y ∈ childrenFin hT₂ r₂ x),
          mappingWeight w (childM y) = gammaDP hT₁ r₁ hT₂ r₂ w y u v := by
        intro y hy
        simp only [childM, hy, ↓reduceDIte]
        exact (Classical.choose_spec (hex y hy)).2.2
      let U : Finset (V₁ × V₂) := (childrenFin hT₂ r₂ x).biUnion childM
      have hdisj : Set.PairwiseDisjoint (childrenFin hT₂ r₂ x : Set V₂) childM := by
        intro y₁ hy₁ y₂ hy₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        exact not_comparable_of_mem_sector_child_ne hT₂
          ((mem_childrenFin_iff hT₂).mp hy₁) ((mem_childrenFin_iff hT₂).mp hy₂) hne
          (hchildM_sub y₁ hy₁ p hp₁).2 (hchildM_sub y₂ hy₂ p hp₂).2
          (treeComparable_refl hT₂ r₂ p.2)
      have hnot_vx : (v, x) ∉ U := by
        intro hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨y, hy, hpy⟩ := hmem
        exact hT₂.notMem_sector_of_isChild ((mem_childrenFin_iff hT₂).mp hy)
          (hchildM_sub y hy (v, x) hpy).2
      refine ⟨insert (v, x) U, ?_, ?_, ?_⟩
      · rw [isAntiTaiMapping_iff]
        intro p hp q hq hpq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
        rcases hp with rfl | hpU <;> rcases hq with rfl | hqU
        · exact (hpq rfl).elim
        · rw [Finset.mem_biUnion] at hqU
          obtain ⟨y, hy, hqy⟩ := hqU
          have hsub := hchildM_sub y hy q hqy
          have hpair := antiTai_pair_corner ((mem_pathIntervalFinset_iff hT₁).mp hsub.1).2
            (hT₂.isAncestor_trans ((mem_childrenFin_iff hT₂).mp hy).isAncestor hsub.2)
            (Ne.symm hpq)
          exact hpair.symm
        · rw [Finset.mem_biUnion] at hpU
          obtain ⟨y, hy, hpy⟩ := hpU
          have hsub := hchildM_sub y hy p hpy
          exact antiTai_pair_corner ((mem_pathIntervalFinset_iff hT₁).mp hsub.1).2
            (hT₂.isAncestor_trans ((mem_childrenFin_iff hT₂).mp hy).isAncestor hsub.2) hpq
        · rw [Finset.mem_biUnion] at hpU hqU
          obtain ⟨y₁, hy₁, hpy₁⟩ := hpU
          obtain ⟨y₂, hy₂, hqy₂⟩ := hqU
          by_cases hy : y₁ = y₂
          · subst hy
            exact (isAntiTaiMapping_iff.mp (hchildM_anti y₁ hy₁)) hpy₁ hqy₂ hpq
          · have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 :=
              not_comparable_of_mem_sector_child_ne hT₂
                ((mem_childrenFin_iff hT₂).mp hy₁) ((mem_childrenFin_iff hT₂).mp hy₂) hy
                (hchildM_sub y₁ hy₁ p hpy₁).2 (hchildM_sub y₂ hy₂ q hqy₂).2
            have hcomp1 : TreeComparable hT₁ r₁ p.1 q.1 :=
              treeComparable_of_mem_pathInterval hT₁
                ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y₁ hy₁ p hpy₁).1)
                ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y₂ hy₂ q hqy₂).1)
            rcases hcomp1 with h1 | h2
            · exact Or.inl ⟨fun _ h ↦ hnot2 (Or.inl h), fun _ ↦ h1⟩
            · exact Or.inr ⟨fun _ h ↦ hnot2 (Or.inr h), fun _ ↦ h2⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpU
        · exact ⟨(mem_pathIntervalFinset_iff hT₁).mpr ⟨huv, hT₁.isAncestor_refl r₁ v⟩,
            hT₂.isAncestor_refl r₂ x⟩
        · rw [Finset.mem_biUnion] at hpU
          obtain ⟨y, hy, hpy⟩ := hpU
          have hsub := hchildM_sub y hy p hpy
          exact ⟨hsub.1, hT₂.isAncestor_trans ((mem_childrenFin_iff hT₂).mp hy).isAncestor hsub.2⟩
      · rw [mappingWeight_insert w hnot_vx, mappingWeight_biUnion w hdisj]
        congr 1
        exact Finset.sum_congr rfl fun y hy ↦ hchildM_w y hy
    by_cases hvu : v = u
    · subst hvu
      rw [gammaDP_eq_self]
      exact hchildren_branch
    · have huv_strict : StrictAncestor hT₁ r₁ u v := ⟨huv, Ne.symm hvu⟩
      rw [gammaDP_eq_of_strictAncestor hT₁ r₁ hT₂ r₂ w x huv_strict]
      set b1 := ∑ y ∈ childrenFin hT₂ r₂ x, gammaDP hT₁ r₁ hT₂ r₂ w y u v
      set b2 := gammaDP hT₁ r₁ hT₂ r₂ w x u (hT₁.treeParent r₁ v)
      rcases le_total b1 b2 with hle | hle
      · rw [max_eq_right hle]
        have hvr : v ≠ r₁ := by
          intro h
          rw [h] at huv_strict
          exact huv_strict.2 (hT₁.isAncestor_root_iff.mp huv_strict.1)
        have hlt : T₁.vertexLength r₁ (hT₁.treeParent r₁ v) + (sectorFinset hT₂ r₂ x).card < n := by
          have hlen := hT₁.vertexLength_treeParent_add_one hvr
          omega
        obtain ⟨M', hM', hM'sub, hM'w⟩ :=
          ih _ hlt x u (hT₁.treeParent r₁ v) rfl
            (isAncestor_treeParent_of_strictAncestor hT₁ huv_strict)
        have hnot_vx : (v, x) ∉ M' := fun hmem ↦
          notMem_pathIntervalFinset_parent hT₁ huv_strict (hM'sub (v, x) hmem).1
        refine ⟨insert (v, x) M', ?_, ?_, ?_⟩
        · rw [isAntiTaiMapping_iff]
          intro p hp q hq hpq
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
          rcases hp with rfl | hpM' <;> rcases hq with rfl | hqM'
          · exact (hpq rfl).elim
          · have hsub := hM'sub q hqM'
            have hqv : hT₁.IsAncestor r₁ q.1 v := hT₁.isAncestor_trans
              ((mem_pathIntervalFinset_iff hT₁).mp hsub.1).2 (hT₁.treeParent_isAncestor hvr)
            exact (antiTai_pair_corner hqv hsub.2 (Ne.symm hpq)).symm
          · have hsub := hM'sub p hpM'
            have hpv : hT₁.IsAncestor r₁ p.1 v := hT₁.isAncestor_trans
              ((mem_pathIntervalFinset_iff hT₁).mp hsub.1).2 (hT₁.treeParent_isAncestor hvr)
            exact antiTai_pair_corner hpv hsub.2 hpq
          · exact (isAntiTaiMapping_iff.mp hM') hpM' hqM' hpq
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpM'
          · exact ⟨(mem_pathIntervalFinset_iff hT₁).mpr ⟨huv, hT₁.isAncestor_refl r₁ v⟩,
              hT₂.isAncestor_refl r₂ x⟩
          · have hsub := hM'sub p hpM'
            have hp_int := (mem_pathIntervalFinset_iff hT₁).mp hsub.1
            exact ⟨(mem_pathIntervalFinset_iff hT₁).mpr
              ⟨hp_int.1, hT₁.isAncestor_trans hp_int.2 (hT₁.treeParent_isAncestor hvr)⟩, hsub.2⟩
        · rw [mappingWeight_insert w hnot_vx, hM'w]
      · rw [max_eq_left hle]
        exact hchildren_branch

/-- Optimality of `gammaDP`: for nonnegative weights `w`, every anti Tai mapping
`M ⊆ [u, v] × τ(x)` has weight at most `gammaDP hT₁ r₁ hT₂ r₂ w x u v`. -/
theorem mappingWeight_le_gammaDP [Fintype V₁] [IsOrderedAddMonoid R]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} (hw : ∀ a b, 0 ≤ w a b) :
    ∀ (x : V₂) (u v : V₁) (M : Finset (V₁ × V₂)),
      hT₁.IsAncestor r₁ u v →
      IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) →
      (∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ x p.2) →
      mappingWeight w M ≤ gammaDP hT₁ r₁ hT₂ r₂ w x u v := by
  classical
  suffices h : ∀ n (x : V₂) (u v : V₁) (M : Finset (V₁ × V₂)),
      T₁.vertexLength r₁ v + (sectorFinset hT₂ r₂ x).card = n →
      hT₁.IsAncestor r₁ u v →
      IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) →
      (∀ p ∈ M, p.1 ∈ pathIntervalFinset hT₁ r₁ u v ∧ hT₂.IsAncestor r₂ x p.2) →
      mappingWeight w M ≤ gammaDP hT₁ r₁ hT₂ r₂ w x u v by
    intro x u v M huv hM hMsub
    exact h _ x u v M rfl huv hM hMsub
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x u v M hn huv hM hMsub
    -- Remove `(v, x)` from `M`: `mappingWeight w M ≤ w v x + mappingWeight w (M.erase (v, x))`.
    let M' : Finset (V₁ × V₂) := M.erase (v, x)
    have hM_le_vx : mappingWeight w M ≤ w v x + mappingWeight w M' := by
      by_cases hvx : (v, x) ∈ M
      · have heq : insert (v, x) M' = M := Finset.insert_erase hvx
        rw [← heq, mappingWeight_insert w (Finset.notMem_erase (v, x) M)]
      · have heq : M' = M := Finset.erase_eq_of_notMem hvx
        rw [heq]
        simpa using add_le_add_left (hw v x) (mappingWeight w M)
    -- Helper bounding `M'` when every pair in `M'` has second coordinate strictly below `x`.
    have hbound_children : (∀ p ∈ M', p.2 ≠ x) →
        mappingWeight w M' ≤ ∑ y ∈ childrenFin hT₂ r₂ x, gammaDP hT₁ r₁ hT₂ r₂ w y u v := by
      intro hne_x
      let My : V₂ → Finset (V₁ × V₂) := fun y ↦ M'.filter fun p ↦ hT₂.IsAncestor r₂ y p.2
      have hcover : M' = (childrenFin hT₂ r₂ x).biUnion My := by
        ext p
        simp only [Finset.mem_biUnion, My, Finset.mem_filter]
        constructor
        · intro hp
          have hpM : p ∈ M := Finset.mem_of_mem_erase hp
          have hdesc : p.2 ∈ hT₂.sector r₂ x ∧ p.2 ≠ x := ⟨(hMsub p hpM).2, hne_x p hp⟩
          obtain ⟨y, ⟨hxy, hyp⟩, -⟩ :=
            (hT₂.mem_sector_ne_iff_existsUnique_child (o := r₂) (u := x) (v := p.2)).mp hdesc
          exact ⟨y, (mem_childrenFin_iff hT₂).mpr hxy, hp, hyp⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      have hdisj : Set.PairwiseDisjoint (childrenFin hT₂ r₂ x : Set V₂) My := by
        intro y₁ hy₁ y₂ hy₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        exact not_comparable_of_mem_sector_child_ne hT₂
          ((mem_childrenFin_iff hT₂).mp hy₁) ((mem_childrenFin_iff hT₂).mp hy₂) hne
          (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
          (treeComparable_refl hT₂ r₂ p.2)
      conv_lhs => rw [hcover]
      rw [mappingWeight_biUnion w hdisj]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hxy : hT₂.IsChild r₂ x y := (mem_childrenFin_iff hT₂).mp hy
      have hlt : T₁.vertexLength r₁ v + (sectorFinset hT₂ r₂ y).card < n := by
        have hcard := card_sectorFinset_lt_of_strictAncestor hT₂ ⟨hxy.isAncestor, hxy.ne⟩
        omega
      refine ih _ hlt y u v (My y) rfl huv
        (hM.mono fun p hp ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1) fun p hp ↦ ?_
      have hp' := Finset.mem_filter.mp hp
      exact ⟨(hMsub p (Finset.mem_of_mem_erase hp'.1)).1, hp'.2⟩
    by_cases hvu : v = u
    · subst v
      rw [gammaDP_eq_self]
      refine hM_le_vx.trans (add_le_add le_rfl (hbound_children ?_))
      intro p hp hpx
      have hpM := Finset.mem_of_mem_erase hp
      have hp1 : p.1 = u := by
        have h1 := (hMsub p hpM).1
        rw [pathIntervalFinset_self, Finset.mem_singleton] at h1
        exact h1
      exact (Finset.mem_erase.mp hp).1 (Prod.ext hp1 hpx)
    · have huv_strict : StrictAncestor hT₁ r₁ u v := ⟨huv, Ne.symm hvu⟩
      rw [gammaDP_eq_of_strictAncestor hT₁ r₁ hT₂ r₂ w x huv_strict]
      refine hM_le_vx.trans (add_le_add le_rfl ?_)
      by_cases hex_x : ∃ p ∈ M', p.2 = x
      · -- Some `(k, x) ∈ M'` with `k < v`; hence no `(v, l) ∈ M'` with `x < l` can exist!
        obtain ⟨p₀, hp₀M', hp₀x⟩ := hex_x
        have hp₀M := Finset.mem_of_mem_erase hp₀M'
        have hp₀_ne_v : p₀.1 ≠ v := fun h ↦
          (Finset.mem_erase.mp hp₀M').1 (Prod.ext h hp₀x)
        have hvr : v ≠ r₁ := by
          intro h
          rw [h] at huv_strict
          exact huv_strict.2 (hT₁.isAncestor_root_iff.mp huv_strict.1)
        have hM'_parent : ∀ p ∈ M',
            p.1 ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ v) ∧ hT₂.IsAncestor r₂ x p.2 := by
          intro p hp
          have hpM := Finset.mem_of_mem_erase hp
          have hsub := hMsub p hpM
          refine ⟨?_, hsub.2⟩
          have hp_ne_v : p.1 ≠ v := by
            intro hpv
            have hpx : p.2 ≠ x := fun h ↦ (Finset.mem_erase.mp hp).1 (Prod.ext hpv h)
            have hp₀p_ne : p₀ ≠ p := fun h ↦ hp₀_ne_v (h ▸ hpv)
            have hpair := (isAntiTaiMapping_iff.mp hM) hp₀M hpM hp₀p_ne
            have hk_le_v : hT₁.IsAncestor r₁ p₀.1 p.1 :=
              hpv.symm ▸ ((mem_pathIntervalFinset_iff hT₁).mp (hMsub p₀ hp₀M).1).2
            have hv_not_le_k : ¬ hT₁.IsAncestor r₁ p.1 p₀.1 := fun hvk ↦
              hp₀_ne_v (hT₁.isAncestor_antisymm hk_le_v hvk |>.trans hpv)
            have hx_le_l : hT₂.IsAncestor r₂ p₀.2 p.2 := hp₀x.symm ▸ hsub.2
            have hl_not_le_x : ¬ hT₂.IsAncestor r₂ p.2 p₀.2 := fun hlx ↦
              hpx (hT₂.isAncestor_antisymm (hp₀x ▸ hlx) hsub.2)
            rcases hpair with h1 | h2
            · exact h1.mp hk_le_v hx_le_l
            · exact hv_not_le_k (h2.mpr hl_not_le_x)
          have hp_int := (mem_pathIntervalFinset_iff hT₁).mp hsub.1
          exact (mem_pathIntervalFinset_iff hT₁).mpr
            ⟨hp_int.1, isAncestor_treeParent_of_strictAncestor hT₁ ⟨hp_int.2, hp_ne_v⟩⟩
        have hlt : T₁.vertexLength r₁ (hT₁.treeParent r₁ v) + (sectorFinset hT₂ r₂ x).card < n := by
          have hlen := hT₁.vertexLength_treeParent_add_one hvr
          omega
        refine le_trans ?_ (le_max_right _ _)
        exact ih _ hlt x u (hT₁.treeParent r₁ v) M' rfl
          (isAncestor_treeParent_of_strictAncestor hT₁ huv_strict)
          (hM.mono fun _ hp ↦ Finset.mem_of_mem_erase hp) hM'_parent
      · push Not at hex_x
        exact (hbound_children hex_x).trans (le_max_left _ _)

/-- **Theorem 3.1 (`thmopt`, `main.tex:395-410`)**: For any finite rooted trees `(T₁, r₁)`,
`(T₂, r₂)`, any path interval `[u, v]` in `T₁` (`u ≤ v`), any vertex `x ∈ V₂`, and any
nonnegative weight function `w : V₁ → V₂ → R`, the maximum weight of an anti Tai mapping between
`[u, v]` and `τ(x)` equals `gammaDP hT₁ r₁ hT₂ r₂ w x u v`. -/
theorem maxWeightAntiTaiPathSubtree_eq_gammaDP [Fintype V₁] [IsOrderedAddMonoid R]
    (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    {w : V₁ → V₂ → R} (hw : ∀ a b, 0 ≤ w a b) (x : V₂) {u v : V₁}
    (huv : hT₁.IsAncestor r₁ u v) :
    maxWeightAntiTaiPathSubtree hT₁ r₁ hT₂ r₂ w x u v =
      gammaDP hT₁ r₁ hT₂ r₂ w x u v := by
  obtain ⟨M₀, hM₀, hM₀sub, hM₀w⟩ := exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w x u v huv
  apply le_antisymm
  · refine maxWeightOver_le ?_ fun M hM ↦ mappingWeight_le_gammaDP hw x u v M huv hM.1 hM.2
    rw [← hM₀w]
    exact zero_le_mappingWeight hw M₀
  · rw [← hM₀w]
    exact mappingWeight_le_maxWeightOver w ⟨hM₀, hM₀sub⟩

/-- Full path-tree specialization of **Theorem 3.1 (`thmopt`)**: when `T₁` consists of a single
root-to-leaf path `[r₁, ℓ]`, the optimal anti Tai mapping between `T₁` and `T₂` has weight
`gammaDP hT₁ r₁ hT₂ r₂ w r₂ r₁ ℓ`. -/
theorem thmopt_pathTree [Fintype V₁] [IsOrderedAddMonoid R]
    (hT₁ : T₁.IsTree) (r₁ ℓ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (hpath : ∀ a : V₁, hT₁.IsAncestor r₁ a ℓ)
    {w : V₁ → V₂ → R} (hw : ∀ a b, 0 ≤ w a b) :
    maxWeightAntiTai hT₁ r₁ hT₂ r₂ w = gammaDP hT₁ r₁ hT₂ r₂ w r₂ r₁ ℓ := by
  obtain ⟨M₀, hM₀, _, hM₀w⟩ :=
    exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w r₂ r₁ ℓ (hT₁.isAncestor_root r₁ ℓ)
  apply le_antisymm
  · refine maxWeightAntiTai_le ?_ fun M hM ↦
      mappingWeight_le_gammaDP hw r₂ r₁ ℓ M (hT₁.isAncestor_root r₁ ℓ) hM fun p _ ↦
        ⟨(mem_pathIntervalFinset_iff hT₁).mpr ⟨hT₁.isAncestor_root r₁ p.1, hpath p.1⟩,
          hT₂.isAncestor_root r₂ p.2⟩
    rw [← hM₀w]
    exact zero_le_mappingWeight hw M₀
  · rw [← hM₀w]
    exact mappingWeight_le_maxWeightAntiTai w hM₀

end PathTreeDP

/-! ### Corollary 3.1 (`mainc`): Polynomially Computable Lower Bound for Two General Trees -/

section GeneralTreeLowerBound

variable {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
  [AddCommMonoid R] [LinearOrder R]
  {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- `γ(y, v, v')` for a subtree `τ(y)` in `T₁` and path `[v, v']` in `T₂`. -/
noncomputable def gamma₁ (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (y : V₁) (v v' : V₂) : R :=
  gammaDP hT₂ r₂ hT₁ r₁ (fun b a ↦ w a b) y v v'

/-- `γ(y, u, u')` for a subtree `τ(y)` in `T₂` and path `[u, u']` in `T₁`. -/
noncomputable def gamma₂ (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (y : V₂) (u u' : V₁) : R :=
  gammaDP hT₁ r₁ hT₂ r₂ w y u u'

/-- Realization of `gamma₁` by an anti Tai mapping inside `τ(y) × [v, v']`. -/
theorem exists_antiTai_eq_gamma₁ (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) {y : V₁} {v v' : V₂} (hvv' : hT₂.IsAncestor r₂ v v') :
    ∃ M : Finset (V₁ × V₂),
      IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
      (∀ p ∈ M, hT₁.IsAncestor r₁ y p.1 ∧ p.2 ∈ pathIntervalFinset hT₂ r₂ v v') ∧
      mappingWeight w M = gamma₁ hT₁ r₁ hT₂ r₂ w y v v' := by
  classical
  obtain ⟨M', hM', hM'sub, hM'w⟩ :=
    exists_antiTai_eq_gammaDP hT₂ r₂ hT₁ r₁ (fun b a ↦ w a b) y v v' hvv'
  refine ⟨M'.image Prod.swap, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact isAntiTaiMapping_swap hM'
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨(hM'sub q hq).2, (hM'sub q hq).1⟩
  · rw [mappingWeight_eq_sum, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    simpa [mappingWeight_eq_sum, gamma₁] using hM'w

/-- Alternating lower-bound DP `f(u, v)` of Corollary 3.1 (`mainc`, `main.tex:418-419`). -/
noncomputable def antiTaiLowerDPAux (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (side : Bool) (u : V₁) (v : V₂) : R :=
  match side with
  | false =>
    max
      (maxFinset ((strictSectorFinset hT₁ r₁ u).attach ×ˢ (strictSectorFinset hT₂ r₂ v).attach)
        fun p ↦
          antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true p.1.1 p.2.1 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1.1 x,
                gamma₁ hT₁ r₁ hT₂ r₂ w y v p.2.1)
      (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ gamma₁ hT₁ r₁ hT₂ r₂ w u v v')
  | true =>
    max
      (maxFinset ((strictSectorFinset hT₂ r₂ v).attach ×ˢ (strictSectorFinset hT₁ r₁ u).attach)
        fun p ↦
          antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false p.2.1 p.1.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1.1 x,
                gamma₂ hT₁ r₁ hT₂ r₂ w y u p.2.1)
      (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ gamma₂ hT₁ r₁ hT₂ r₂ w v u u')
termination_by (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card
decreasing_by
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.1.2)
    have h2 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.2.2)
    omega
  · have h1 := card_sectorFinset_lt_of_strictAncestor hT₂
      ((mem_strictSectorFinset_iff hT₂).mp p.1.2)
    have h2 := card_sectorFinset_lt_of_strictAncestor hT₁
      ((mem_strictSectorFinset_iff hT₁).mp p.2.2)
    omega

/-- Top-level lower bound `max (f(r₁, r₂)) (f(r₂, r₁))` of Corollary 3.1 (`mainc`). -/
noncomputable def antiTaiLowerDPOpt (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) : R :=
  max (antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false r₁ r₂)
    (antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true r₁ r₂)

/-- Clean unfolding equation for `antiTaiLowerDPAux` with `side = false`. -/
theorem antiTaiLowerDPAux_false_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false u v =
      max
        (maxFinset (strictSectorFinset hT₁ r₁ u ×ˢ strictSectorFinset hT₂ r₂ v) fun p ↦
          antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
            ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
              ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
                gamma₁ hT₁ r₁ hT₂ r₂ w y v p.2)
        (maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ gamma₁ hT₁ r₁ hT₂ r₂ w u v v') := by
  rw [antiTaiLowerDPAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₁ r₁ u) (strictSectorFinset hT₂ r₂ v)
    fun u' v' ↦ antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true u' v' +
      ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ u'),
        ∑ y ∈ sideChildrenFin hT₁ r₁ u u' x, gamma₁ hT₁ r₁ hT₂ r₂ w y v v'

/-- Clean unfolding equation for `antiTaiLowerDPAux` with `side = true`. -/
theorem antiTaiLowerDPAux_true_eq (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) (u : V₁) (v : V₂) :
    antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true u v =
      max
        (maxFinset (strictSectorFinset hT₂ r₂ v ×ˢ strictSectorFinset hT₁ r₁ u) fun p ↦
          antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
            ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
              ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
                gamma₂ hT₁ r₁ hT₂ r₂ w y u p.2)
        (maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ gamma₂ hT₁ r₁ hT₂ r₂ w v u u') := by
  rw [antiTaiLowerDPAux]
  congr 1
  exact maxFinset_attach_product (strictSectorFinset hT₂ r₂ v) (strictSectorFinset hT₁ r₁ u)
    fun v' u' ↦ antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false u' v' +
      ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ v'),
        ∑ y ∈ sideChildrenFin hT₂ r₂ v v' x, gamma₂ hT₁ r₁ hT₂ r₂ w y u u'

/-- Every value `antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w side u v` is realized by a valid anti Tai
mapping contained in `τ(u) × τ(v)`. -/
theorem exists_antiTai_eq_antiTaiLowerDPAux (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (w : V₁ → V₂ → R) :
    ∀ (side : Bool) (u : V₁) (v : V₂),
      ∃ M : Finset (V₁ × V₂),
        IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, hT₁.IsAncestor r₁ u p.1 ∧ hT₂.IsAncestor r₂ v p.2) ∧
        mappingWeight w M = antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w side u v := by
  classical
  suffices h : ∀ n (side : Bool) (u : V₁) (v : V₂),
      (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card = n →
      ∃ M : Finset (V₁ × V₂),
        IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, hT₁.IsAncestor r₁ u p.1 ∧ hT₂.IsAncestor r₂ v p.2) ∧
        mappingWeight w M = antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w side u v by
    intro side u v
    exact h _ side u v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro side u v hn
    cases side with
    | false =>
      rw [antiTaiLowerDPAux_false_eq]
      let g1 : V₁ × V₂ → R := fun p ↦
        antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
          ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
            ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
              gamma₁ hT₁ r₁ hT₂ r₂ w y v p.2
      set b1 := maxFinset (strictSectorFinset hT₁ r₁ u ×ˢ strictSectorFinset hT₂ r₂ v) g1
      set b2 := maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ gamma₁ hT₁ r₁ hT₂ r₂ w u v v'
      rcases le_total b1 b2 with hle | hle
      · rw [max_eq_right hle]
        have hv : (sectorFinset hT₂ r₂ v).Nonempty :=
          ⟨v, (mem_sectorFinset_iff hT₂).mpr (hT₂.isAncestor_refl r₂ v)⟩
        obtain ⟨v', hv', heq⟩ := exists_mem_maxFinset_eq hv
          (fun v' ↦ gamma₁ hT₁ r₁ hT₂ r₂ w u v v')
        obtain ⟨M, hM, hMsub, hMw⟩ := exists_antiTai_eq_gamma₁ hT₁ r₁ hT₂ r₂ w
          ((mem_sectorFinset_iff hT₂).mp hv')
        refine ⟨M, hM, fun p hp ↦ ⟨(hMsub p hp).1,
          ((mem_pathIntervalFinset_iff hT₂).mp (hMsub p hp).2).1⟩, hMw.trans heq⟩
      · rw [max_eq_left hle]
        by_cases hne : (strictSectorFinset hT₁ r₁ u ×ˢ strictSectorFinset hT₂ r₂ v).Nonempty
        · obtain ⟨⟨u', v'⟩, hmem, heq⟩ := exists_mem_maxFinset_eq hne g1
          rw [Finset.mem_product, mem_strictSectorFinset_iff, mem_strictSectorFinset_iff] at hmem
          dsimp only at hmem
          obtain ⟨huu', hvv'⟩ := hmem
          have hlt : (sectorFinset hT₁ r₁ u').card + (sectorFinset hT₂ r₂ v').card < n := by
            have h1 := card_sectorFinset_lt_of_strictAncestor hT₁ huu'
            have h2 := card_sectorFinset_lt_of_strictAncestor hT₂ hvv'
            omega
          obtain ⟨F, hF, hFsub, hFw⟩ := ih _ hlt true u' v' rfl
          let P := pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ u')
          let childM : V₁ → Finset (V₁ × V₂) := fun y ↦
            Classical.choose (exists_antiTai_eq_gamma₁ hT₁ r₁ hT₂ r₂ w hvv'.isAncestor (y := y))
          have hchildM_anti : ∀ y, IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (childM y : Set (V₁ × V₂)) :=
            fun y ↦ (Classical.choose_spec
              (exists_antiTai_eq_gamma₁ hT₁ r₁ hT₂ r₂ w hvv'.isAncestor (y := y))).1
          have hchildM_sub : ∀ y, ∀ p ∈ childM y,
              hT₁.IsAncestor r₁ y p.1 ∧ p.2 ∈ pathIntervalFinset hT₂ r₂ v v' :=
            fun y ↦ (Classical.choose_spec
              (exists_antiTai_eq_gamma₁ hT₁ r₁ hT₂ r₂ w hvv'.isAncestor (y := y))).2.1
          have hchildM_w : ∀ y, mappingWeight w (childM y) = gamma₁ hT₁ r₁ hT₂ r₂ w y v v' :=
            fun y ↦ (Classical.choose_spec
              (exists_antiTai_eq_gamma₁ hT₁ r₁ hT₂ r₂ w hvv'.isAncestor (y := y))).2.2
          let G : Finset (V₁ × V₂) :=
            P.biUnion fun x ↦ (sideChildrenFin hT₁ r₁ u u' x).biUnion childM
          have hG_mem : ∀ p ∈ G, ∃ x ∈ P, ∃ y ∈ sideChildrenFin hT₁ r₁ u u' x, p ∈ childM y := by
            intro p hp
            simp only [G, Finset.mem_biUnion] at hp
            exact hp
          have hG_disj_y : ∀ x ∈ P,
              Set.PairwiseDisjoint (sideChildrenFin hT₁ r₁ u u' x : Set V₁) childM := by
            intro x hx y₁ hy₁ y₂ hy₂ hne_y
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp₁ hp₂
            exact not_comparable_sideChild_sectors hT₁ huu' hx hx hy₁ hy₂ hne_y
              (hchildM_sub y₁ p hp₁).1 (hchildM_sub y₂ p hp₂).1 (treeComparable_refl hT₁ r₁ p.1)
          have hG_disj_x : Set.PairwiseDisjoint (P : Set V₁)
              (fun x ↦ (sideChildrenFin hT₁ r₁ u u' x).biUnion childM) := by
            intro x₁ hx₁ x₂ hx₂ hne_x
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp₁ hp₂
            rw [Finset.mem_biUnion] at hp₁ hp₂
            obtain ⟨y₁, hy₁, hp₁⟩ := hp₁
            obtain ⟨y₂, hy₂, hp₂⟩ := hp₂
            have hyne : y₁ ≠ y₂ := by
              rintro rfl
              exact hne_x (((mem_sideChildrenFin_iff hT₁).mp hy₁).1.unique_parent
                ((mem_sideChildrenFin_iff hT₁).mp hy₂).1)
            exact not_comparable_sideChild_sectors hT₁ huu' hx₁ hx₂ hy₁ hy₂ hyne
              (hchildM_sub y₁ p hp₁).1 (hchildM_sub y₂ p hp₂).1 (treeComparable_refl hT₁ r₁ p.1)
          have hFG_disj : Disjoint F G := by
            rw [Finset.disjoint_left]
            intro p hpF hpG
            obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
            exact not_comparable_sideChild_sector_target hT₁ huu' hx hy
              (hchildM_sub y p hpY).1 (hFsub p hpF).1 (treeComparable_refl hT₁ r₁ p.1)
          refine ⟨F ∪ G, ?_, ?_, ?_⟩
          · rw [isAntiTaiMapping_iff]
            intro p hp q hq hpq
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp hq
            rcases hp with hpF | hpG <;> rcases hq with hqF | hqG
            · exact (isAntiTaiMapping_iff.mp hF) hpF hqF hpq
            · obtain ⟨x, hx, y, hy, hqY⟩ := hG_mem q hqG
              have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 q.1 := fun h ↦
                not_comparable_sideChild_sector_target hT₁ huu' hx hy
                  (hchildM_sub y q hqY).1 (hFsub p hpF).1 h.symm
              have hle2 : hT₂.IsAncestor r₂ q.2 p.2 := hT₂.isAncestor_trans
                ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y q hqY).2).2 (hFsub p hpF).2
              exact Or.inr ⟨fun h ↦ (hnot1 (Or.inr h)).elim, fun h ↦ (h hle2).elim⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 q.1 :=
                not_comparable_sideChild_sector_target hT₁ huu' hx hy
                  (hchildM_sub y p hpY).1 (hFsub q hqF).1
              have hle2 : hT₂.IsAncestor r₂ p.2 q.2 := hT₂.isAncestor_trans
                ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y p hpY).2).2 (hFsub q hqF).2
              exact Or.inl ⟨fun h ↦ (hnot1 (Or.inl h)).elim, fun h ↦ (h hle2).elim⟩
            · obtain ⟨x₁, hx₁, y₁, hy₁, hpY⟩ := hG_mem p hpG
              obtain ⟨x₂, hx₂, y₂, hy₂, hqY⟩ := hG_mem q hqG
              by_cases hy : y₁ = y₂
              · subst hy
                exact (isAntiTaiMapping_iff.mp (hchildM_anti y₁)) hpY hqY hpq
              · have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 q.1 :=
                  not_comparable_sideChild_sectors hT₁ huu' hx₁ hx₂ hy₁ hy₂ hy
                    (hchildM_sub y₁ p hpY).1 (hchildM_sub y₂ q hqY).1
                have hcomp2 : TreeComparable hT₂ r₂ p.2 q.2 :=
                  treeComparable_of_mem_pathInterval hT₂
                    ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y₁ p hpY).2)
                    ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y₂ q hqY).2)
                rcases hcomp2 with h1 | h2
                · exact Or.inl ⟨fun h ↦ (hnot1 (Or.inl h)).elim, fun h ↦ (h h1).elim⟩
                · exact Or.inr ⟨fun h ↦ (hnot1 (Or.inr h)).elim, fun h ↦ (h h2).elim⟩
          · intro p hp
            rcases Finset.mem_union.mp hp with hpF | hpG
            · exact ⟨hT₁.isAncestor_trans huu'.isAncestor (hFsub p hpF).1,
                hT₂.isAncestor_trans hvv'.isAncestor (hFsub p hpF).2⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hx' := (mem_pathIntervalFinset_iff hT₁).mp hx
              have hy' := (mem_sideChildrenFin_iff hT₁).mp hy
              exact ⟨hT₁.isAncestor_trans hx'.1 (hT₁.isAncestor_trans hy'.1.isAncestor
                (hchildM_sub y p hpY).1),
                ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y p hpY).2).1⟩
          · rw [mappingWeight_union w hFG_disj, hFw]
            have hGw : mappingWeight w G =
                ∑ x ∈ P, ∑ y ∈ sideChildrenFin hT₁ r₁ u u' x,
                  gamma₁ hT₁ r₁ hT₂ r₂ w y v v' := by
              rw [mappingWeight_biUnion w hG_disj_x]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [mappingWeight_biUnion w (hG_disj_y x hx)]
              exact Finset.sum_congr rfl fun y _ ↦ hchildM_w y
            rw [hGw]
            exact heq
        · have hb1 : b1 = 0 := maxFinset_of_not_nonempty hne _
          refine ⟨∅, by simpa using isAntiTaiMapping_empty hT₁ r₁ hT₂ r₂, by simp, by simp [hb1]⟩
    | true =>
      rw [antiTaiLowerDPAux_true_eq]
      let g2 : V₂ × V₁ → R := fun p ↦
        antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
          ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
            ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
              gamma₂ hT₁ r₁ hT₂ r₂ w y u p.2
      set b1 := maxFinset (strictSectorFinset hT₂ r₂ v ×ˢ strictSectorFinset hT₁ r₁ u) g2
      set b2 := maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ gamma₂ hT₁ r₁ hT₂ r₂ w v u u'
      rcases le_total b1 b2 with hle | hle
      · rw [max_eq_right hle]
        have hu : (sectorFinset hT₁ r₁ u).Nonempty :=
          ⟨u, (mem_sectorFinset_iff hT₁).mpr (hT₁.isAncestor_refl r₁ u)⟩
        obtain ⟨u', hu', heq⟩ := exists_mem_maxFinset_eq hu
          (fun u' ↦ gamma₂ hT₁ r₁ hT₂ r₂ w v u u')
        obtain ⟨M, hM, hMsub, hMw⟩ := exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w v u u'
          ((mem_sectorFinset_iff hT₁).mp hu')
        refine ⟨M, hM, fun p hp ↦ ⟨((mem_pathIntervalFinset_iff hT₁).mp
          (hMsub p hp).1).1, (hMsub p hp).2⟩, hMw.trans heq⟩
      · rw [max_eq_left hle]
        by_cases hne : (strictSectorFinset hT₂ r₂ v ×ˢ strictSectorFinset hT₁ r₁ u).Nonempty
        · obtain ⟨⟨v', u'⟩, hmem, heq⟩ := exists_mem_maxFinset_eq hne g2
          rw [Finset.mem_product, mem_strictSectorFinset_iff, mem_strictSectorFinset_iff] at hmem
          dsimp only at hmem
          obtain ⟨hvv', huu'⟩ := hmem
          have hlt : (sectorFinset hT₁ r₁ u').card + (sectorFinset hT₂ r₂ v').card < n := by
            have h1 := card_sectorFinset_lt_of_strictAncestor hT₂ hvv'
            have h2 := card_sectorFinset_lt_of_strictAncestor hT₁ huu'
            omega
          obtain ⟨F, hF, hFsub, hFw⟩ := ih _ hlt false u' v' rfl
          let P := pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ v')
          let childM : V₂ → Finset (V₁ × V₂) := fun y ↦
            Classical.choose (exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w y u u' huu'.isAncestor)
          have hchildM_anti : ∀ y, IsAntiTaiMapping hT₁ r₁ hT₂ r₂ (childM y : Set (V₁ × V₂)) :=
            fun y ↦ (Classical.choose_spec
              (exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w y u u' huu'.isAncestor)).1
          have hchildM_sub : ∀ y, ∀ p ∈ childM y,
              p.1 ∈ pathIntervalFinset hT₁ r₁ u u' ∧ hT₂.IsAncestor r₂ y p.2 :=
            fun y ↦ (Classical.choose_spec
              (exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w y u u' huu'.isAncestor)).2.1
          have hchildM_w : ∀ y, mappingWeight w (childM y) = gamma₂ hT₁ r₁ hT₂ r₂ w y u u' :=
            fun y ↦ (Classical.choose_spec
              (exists_antiTai_eq_gammaDP hT₁ r₁ hT₂ r₂ w y u u' huu'.isAncestor)).2.2
          let G : Finset (V₁ × V₂) :=
            P.biUnion fun x ↦ (sideChildrenFin hT₂ r₂ v v' x).biUnion childM
          have hG_mem : ∀ p ∈ G, ∃ x ∈ P, ∃ y ∈ sideChildrenFin hT₂ r₂ v v' x, p ∈ childM y := by
            intro p hp
            simp only [G, Finset.mem_biUnion] at hp
            exact hp
          have hG_disj_y : ∀ x ∈ P,
              Set.PairwiseDisjoint (sideChildrenFin hT₂ r₂ v v' x : Set V₂) childM := by
            intro x hx y₁ hy₁ y₂ hy₂ hne_y
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp₁ hp₂
            exact not_comparable_sideChild_sectors hT₂ hvv' hx hx hy₁ hy₂ hne_y
              (hchildM_sub y₁ p hp₁).2 (hchildM_sub y₂ p hp₂).2 (treeComparable_refl hT₂ r₂ p.2)
          have hG_disj_x : Set.PairwiseDisjoint (P : Set V₂)
              (fun x ↦ (sideChildrenFin hT₂ r₂ v v' x).biUnion childM) := by
            intro x₁ hx₁ x₂ hx₂ hne_x
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp₁ hp₂
            rw [Finset.mem_biUnion] at hp₁ hp₂
            obtain ⟨y₁, hy₁, hp₁⟩ := hp₁
            obtain ⟨y₂, hy₂, hp₂⟩ := hp₂
            have hyne : y₁ ≠ y₂ := by
              rintro rfl
              exact hne_x (((mem_sideChildrenFin_iff hT₂).mp hy₁).1.unique_parent
                ((mem_sideChildrenFin_iff hT₂).mp hy₂).1)
            exact not_comparable_sideChild_sectors hT₂ hvv' hx₁ hx₂ hy₁ hy₂ hyne
              (hchildM_sub y₁ p hp₁).2 (hchildM_sub y₂ p hp₂).2 (treeComparable_refl hT₂ r₂ p.2)
          have hFG_disj : Disjoint F G := by
            rw [Finset.disjoint_left]
            intro p hpF hpG
            obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
            exact not_comparable_sideChild_sector_target hT₂ hvv' hx hy
              (hchildM_sub y p hpY).2 (hFsub p hpF).2 (treeComparable_refl hT₂ r₂ p.2)
          refine ⟨F ∪ G, ?_, ?_, ?_⟩
          · rw [isAntiTaiMapping_iff]
            intro p hp q hq hpq
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp hq
            rcases hp with hpF | hpG <;> rcases hq with hqF | hqG
            · exact (isAntiTaiMapping_iff.mp hF) hpF hqF hpq
            · obtain ⟨x, hx, y, hy, hqY⟩ := hG_mem q hqG
              have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 := fun h ↦
                not_comparable_sideChild_sector_target hT₂ hvv' hx hy
                  (hchildM_sub y q hqY).2 (hFsub p hpF).2 h.symm
              have hle1 : hT₁.IsAncestor r₁ q.1 p.1 := hT₁.isAncestor_trans
                ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y q hqY).1).2 (hFsub p hpF).1
              exact Or.inr ⟨fun _ h ↦ hnot2 (Or.inr h), fun _ ↦ hle1⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 :=
                not_comparable_sideChild_sector_target hT₂ hvv' hx hy
                  (hchildM_sub y p hpY).2 (hFsub q hqF).2
              have hle1 : hT₁.IsAncestor r₁ p.1 q.1 := hT₁.isAncestor_trans
                ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y p hpY).1).2 (hFsub q hqF).1
              exact Or.inl ⟨fun _ h ↦ hnot2 (Or.inl h), fun _ ↦ hle1⟩
            · obtain ⟨x₁, hx₁, y₁, hy₁, hpY⟩ := hG_mem p hpG
              obtain ⟨x₂, hx₂, y₂, hy₂, hqY⟩ := hG_mem q hqG
              by_cases hy : y₁ = y₂
              · subst hy
                exact (isAntiTaiMapping_iff.mp (hchildM_anti y₁)) hpY hqY hpq
              · have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 :=
                  not_comparable_sideChild_sectors hT₂ hvv' hx₁ hx₂ hy₁ hy₂ hy
                    (hchildM_sub y₁ p hpY).2 (hchildM_sub y₂ q hqY).2
                have hcomp1 : TreeComparable hT₁ r₁ p.1 q.1 :=
                  treeComparable_of_mem_pathInterval hT₁
                    ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y₁ p hpY).1)
                    ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y₂ q hqY).1)
                rcases hcomp1 with h1 | h2
                · exact Or.inl ⟨fun _ h ↦ hnot2 (Or.inl h), fun _ ↦ h1⟩
                · exact Or.inr ⟨fun _ h ↦ hnot2 (Or.inr h), fun _ ↦ h2⟩
          · intro p hp
            rcases Finset.mem_union.mp hp with hpF | hpG
            · exact ⟨hT₁.isAncestor_trans huu'.isAncestor (hFsub p hpF).1,
                hT₂.isAncestor_trans hvv'.isAncestor (hFsub p hpF).2⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hx' := (mem_pathIntervalFinset_iff hT₂).mp hx
              have hy' := (mem_sideChildrenFin_iff hT₂).mp hy
              exact ⟨((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y p hpY).1).1,
                hT₂.isAncestor_trans hx'.1 (hT₂.isAncestor_trans hy'.1.isAncestor
                  (hchildM_sub y p hpY).2)⟩
          · rw [mappingWeight_union w hFG_disj, hFw]
            have hGw : mappingWeight w G =
                ∑ x ∈ P, ∑ y ∈ sideChildrenFin hT₂ r₂ v v' x,
                  gamma₂ hT₁ r₁ hT₂ r₂ w y u u' := by
              rw [mappingWeight_biUnion w hG_disj_x]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [mappingWeight_biUnion w (hG_disj_y x hx)]
              exact Finset.sum_congr rfl fun y _ ↦ hchildM_w y
            rw [hGw]
            exact heq
        · have hb1 : b1 = 0 := maxFinset_of_not_nonempty hne _
          refine ⟨∅, by simpa using isAntiTaiMapping_empty hT₁ r₁ hT₂ r₂, by simp, by simp [hb1]⟩

/-- **Corollary 3.1 (`mainc`, `main.tex:417-422`)**: For any two finite rooted trees `(T₁, r₁)`
and `(T₂, r₂)` and any weight function `w : V₁ → V₂ → R`, the alternating `γ`-DP provides a valid
lower bound on the maximum-weight anti Tai mapping:
`max (f(r₁, r₂)) (f(r₂, r₁)) ≤ maxWeightAntiTai hT₁ r₁ hT₂ r₂ w`. -/
theorem antiTaiLowerDPOpt_le_maxWeightAntiTai (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (w : V₁ → V₂ → R) :
    antiTaiLowerDPOpt hT₁ r₁ hT₂ r₂ w ≤ maxWeightAntiTai hT₁ r₁ hT₂ r₂ w := by
  unfold antiTaiLowerDPOpt
  refine max_le ?_ ?_
  · obtain ⟨M, hM, _, hMw⟩ :=
      exists_antiTai_eq_antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w false r₁ r₂
    rw [← hMw]
    exact mappingWeight_le_maxWeightAntiTai w hM
  · obtain ⟨M, hM, _, hMw⟩ :=
      exists_antiTai_eq_antiTaiLowerDPAux hT₁ r₁ hT₂ r₂ w true r₁ r₂
    rw [← hMw]
    exact mappingWeight_le_maxWeightAntiTai w hM

end GeneralTreeLowerBound

end Papers.arxiv_2107_08292
