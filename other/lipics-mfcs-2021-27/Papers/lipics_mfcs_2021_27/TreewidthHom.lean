module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.Defs
public import Papers.lipics_mfcs_2021_27.FTreeEquitable
public import Papers.lipics_mfcs_2021_27.TreewidthHomBasics

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Treewidth Homomorphism Counts and `k`-th Level Fractional Isomorphism (Claim 12 & Lemma 3)

Proves Appendix C of Butti and Dalmau (MFCS 2021):
- **Claim 12** (`claim_12`): for `k ≥ 1` and a signature `σ` of maximum arity at most `k`,
  equality of homomorphism counts from all finite `σ`-structures of treewidth `< k` into `A` and
  `B` is equivalent to equality of homomorphism counts from all finite `σ_k^*`-ftrees into `A_k^*`
  and `B_k^*`.
- **Lemma 3** (`lemma_3`): combining `theorem_2` and `claim_12`, `A ≡_k B` if and only if
  `homCount Q A = homCount Q B` for every finite `σ`-structure `Q` of treewidth `< k`.
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Acyclicity via Parent-Depth Orientation and Forest Factorization -/
/-! ### 3. Claim 12 Converse Direction: `σ_k^*`-FTrees Imply Treewidth `< k` -/

/-- Depth of `v` in a tree `G` rooted at `r₀`: length of the unique path from `r₀` to `v`. -/
private noncomputable def treeDepth {V : Type*} {G : SimpleGraph V}
    (hTree : G.IsTree) (r₀ v : V) : ℕ :=
  (hTree.existsUnique_path r₀ v).choose.length

/-- Parent of `v ≠ r₀` in a tree `G` rooted at `r₀`: the neighbor of `v` on the unique path from
`v` to `r₀`. -/
private noncomputable def treeParent {V : Type*} {G : SimpleGraph V}
    (hTree : G.IsTree) (r₀ v : V) : V :=
  match (hTree.existsUnique_path r₀ v).choose.reverse with
  | .nil => v
  | .cons (v := w) _ _ => w

private theorem treeParent_adj_and_depth {V : Type*} {G : SimpleGraph V}
    (hTree : G.IsTree) (r₀ v : V) (hv : v ≠ r₀) :
    G.Adj v (treeParent hTree r₀ v) ∧
      treeDepth hTree r₀ (treeParent hTree r₀ v) + 1 = treeDepth hTree r₀ v := by
  let p := (hTree.existsUnique_path r₀ v).choose
  have hp : p.IsPath := (hTree.existsUnique_path r₀ v).choose_spec.1
  have hrev_path : p.reverse.IsPath := hp.reverse
  dsimp only [treeParent, treeDepth]
  change G.Adj v (match p.reverse with | .nil => v | .cons (v := w) _ _ => w) ∧
    (hTree.existsUnique_path r₀
      (match p.reverse with | .nil => v | .cons (v := w) _ _ => w)).choose.length + 1 =
      p.length
  cases hpr : p.reverse with
  | nil => exact (hv rfl).elim
  | cons hadj tail =>
    rename_i w
    have htail_path : tail.IsPath := by
      rw [hpr] at hrev_path; exact hrev_path.of_cons
    have hw_path : tail.reverse.IsPath := htail_path.reverse
    have huniq : (hTree.existsUnique_path r₀ w).choose = tail.reverse :=
      (hTree.existsUnique_path r₀ w).choose_spec.2 tail.reverse hw_path |>.symm
    refine ⟨hadj, ?_⟩
    rw [huniq, SimpleGraph.Walk.length_reverse]
    have hlen : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
    rw [hpr] at hlen; simpa using hlen

private theorem treeParent_unique_adj {V : Type*} {G : SimpleGraph V}
    (hTree : G.IsTree) (r₀ u v : V) (hadj : G.Adj u v) :
    (u ≠ r₀ ∧ treeParent hTree r₀ u = v) ∨ (v ≠ r₀ ∧ treeParent hTree r₀ v = u) := by
  classical
  let pu := (hTree.existsUnique_path r₀ u).choose
  let pv := (hTree.existsUnique_path r₀ v).choose
  have hpu : pu.IsPath := (hTree.existsUnique_path r₀ u).choose_spec.1
  have hpv : pv.IsPath := (hTree.existsUnique_path r₀ v).choose_spec.1
  by_cases huv : v ∈ pu.support
  · -- `v` is on the path from `r₀` to `u`, so `v` is the parent of `u`!
    have hu_ne : u ≠ r₀ := by
      intro h; subst u
      have hpu0 : pu = .nil :=
        ((hTree.existsUnique_path r₀ r₀).choose_spec.2 .nil SimpleGraph.Walk.IsPath.nil).symm
      rw [hpu0] at huv
      simp at huv
      exact hadj.ne huv.symm
    left
    refine ⟨hu_ne, ?_⟩
    have htail_eq : pu = pv.concat hadj.symm := by
      have hpath : (pv.concat hadj.symm).IsPath := by
        -- If `u ∈ pv.support`, then `u` and `v` would form a cycle with `pu` and `pv`.
        have hu_not_pv : u ∉ pv.support := by
          intro hu_pv
          have hsub1 : (pu.takeUntil v huv).IsPath := hpu.takeUntil huv
          have hsub2 : (pv.takeUntil u hu_pv).IsPath := hpv.takeUntil hu_pv
          have hpv_eq : pv = pu.takeUntil v huv :=
            (hTree.existsUnique_path r₀ v).choose_spec.2 _ hsub1 |>.symm
          have hpu_eq : pu = pv.takeUntil u hu_pv :=
            (hTree.existsUnique_path r₀ u).choose_spec.2 _ hsub2 |>.symm
          have hlen1 : pv.length ≤ pu.length := by
            rw [hpv_eq]; exact SimpleGraph.Walk.length_takeUntil_le_length _ _
          have hlen2 : pu.length ≤ pv.length := by
            rw [hpu_eq]; exact SimpleGraph.Walk.length_takeUntil_le_length _ _
          have hlen_eq : (pu.takeUntil v huv).length = pu.length := by
            rw [← hpv_eq]; omega
          have hv_eq_u : v = u := by
            have hdrop := SimpleGraph.Walk.take_spec pu huv
            have hlen_drop : (pu.dropUntil v huv).length = 0 := by
              have h1 := congrArg SimpleGraph.Walk.length hdrop
              rw [SimpleGraph.Walk.length_append, hlen_eq] at h1; omega
            generalize hd : pu.dropUntil v huv = w at hlen_drop
            cases w with
            | nil => rfl
            | cons _ _ => simp at hlen_drop
          exact hadj.ne hv_eq_u.symm
        exact hpv.concat hu_not_pv hadj.symm
      exact (hTree.existsUnique_path r₀ u).choose_spec.2 _ hpath |>.symm
    dsimp only [treeParent]
    change (match pu.reverse with | .nil => u | .cons (v := w) _ _ => w) = v
    rw [htail_eq, SimpleGraph.Walk.reverse_concat]
  · -- `v ∉ pu.support`, so `pv = pu.concat hadj` and `u` is the parent of `v`!
    have hv_ne : v ≠ r₀ := by
      intro h; subst v; exact huv pu.start_mem_support
    right
    refine ⟨hv_ne, ?_⟩
    have hpv_eq : pv = pu.concat hadj :=
      (hTree.existsUnique_path r₀ v).choose_spec.2 _ (hpu.concat huv hadj) |>.symm
    dsimp only [treeParent]
    change (match pv.reverse with | .nil => v | .cons (v := w) _ _ => w) = u
    rw [hpv_eq, SimpleGraph.Walk.reverse_concat]

/-- Given a tree decomposition `D` of a nonempty structure `Q` of width `< k` (`1 ≤ k`), produce
a tree decomposition `D'` on the same tree whose bags are all nonempty and still have size `≤ k`. -/
private theorem exists_nonempty_bag_treeDecomp {σ : RelSignature.{u}} {N n : ℕ}
    {Q : RelStructure σ (Fin N)} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (D : TreeDecomposition Q (Fin n)) (hw : D.width < k) :
    ∃ D' : TreeDecomposition Q (Fin n),
      D'.tree = D.tree ∧ (∀ v, (D'.bag v).Nonempty) ∧ (∀ v, (D'.bag v).card ≤ k) := by
  classical
  have hle : ∀ v, (D.bag v).card ≤ k :=
    (TreeDecomposition.width_lt_iff D (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)).1 hw
  obtain ⟨r₀, hr₀⟩ := D.exists_mem_bag ⟨0, hN⟩
  have hdep_lt : ∀ v, v ≠ r₀ → treeDepth D.isTree r₀ (treeParent D.isTree r₀ v) <
      treeDepth D.isTree r₀ v := fun v hv ↦ by
    have := (treeParent_adj_and_depth D.isTree r₀ v hv).2; omega
  -- Define `fillAux` by well-founded recursion on `treeDepth D.isTree r₀ v`.
  let fillStep : ∀ d : ℕ, (∀ m < d, ∀ v : Fin n, treeDepth D.isTree r₀ v = m → Finset (Fin N)) →
      ∀ v : Fin n, treeDepth D.isTree r₀ v = d → Finset (Fin N) := fun d ih v hd ↦
    if hne : (D.bag v).Nonempty then D.bag v
    else
      if hv : v = r₀ then D.bag v
      else
        let p := treeParent D.isTree r₀ v
        let bp := ih (treeDepth D.isTree r₀ p) (hd ▸ hdep_lt v hv) p rfl
        if hbp : bp.Nonempty then {hbp.choose} else {⟨0, hN⟩}
  let fillAux : ∀ d : ℕ, ∀ v : Fin n, treeDepth D.isTree r₀ v = d → Finset (Fin N) :=
    WellFounded.fix Nat.lt_wfRel.wf fillStep
  let bag' : Fin n → Finset (Fin N) := fun v ↦ fillAux (treeDepth D.isTree r₀ v) v rfl
  have hbag'_props : ∀ d (v : Fin n), treeDepth D.isTree r₀ v = d →
      (bag' v).Nonempty ∧ (bag' v).card ≤ k ∧ D.bag v ⊆ bag' v ∧
      (∀ a ∈ bag' v, a ∈ D.bag v ∨ (v ≠ r₀ ∧ a ∈ bag' (treeParent D.isTree r₀ v))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hd
      have hdef : bag' v =
          if hne : (D.bag v).Nonempty then D.bag v
          else
            if hv : v = r₀ then D.bag v
            else
              let p := treeParent D.isTree r₀ v
              let bp := bag' p
              if hbp : bp.Nonempty then {hbp.choose} else {⟨0, hN⟩} := by
        dsimp only [bag', fillAux]
        rw [WellFounded.fix_eq]
      rw [hdef]
      by_cases hne : (D.bag v).Nonempty
      · rw [dite_eq_left hne]
        exact ⟨hne, hle v, Finset.Subset.refl _, fun a ha ↦ Or.inl ha⟩
      · rw [dite_eq_right hne]
        have hv : v ≠ r₀ := fun heq ↦ hne ⟨⟨0, hN⟩, heq ▸ hr₀⟩
        rw [dite_eq_right hv]
        have hlt : treeDepth D.isTree r₀ (treeParent D.isTree r₀ v) < d := hd ▸ hdep_lt v hv
        have hp := ih _ hlt (treeParent D.isTree r₀ v) rfl
        dsimp only
        rw [dite_eq_left hp.1]
        refine ⟨Finset.singleton_nonempty _, by simpa using hk, ?_, ?_⟩
        · have hEmp : D.bag v = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
          rw [hEmp]; exact Finset.empty_subset _
        · intro a ha
          rw [Finset.mem_singleton] at ha
          exact Or.inr ⟨hv, ha ▸ hp.1.choose_spec⟩
  have hbag'_ne : ∀ v, (bag' v).Nonempty := fun v ↦ (hbag'_props _ v rfl).1
  have hbag'_le : ∀ v, (bag' v).card ≤ k := fun v ↦ (hbag'_props _ v rfl).2.1
  have hbag'_sub : ∀ v, D.bag v ⊆ bag' v := fun v ↦ (hbag'_props _ v rfl).2.2.1
  have hbag'_parent : ∀ v a, a ∈ bag' v →
      a ∈ D.bag v ∨ (v ≠ r₀ ∧ a ∈ bag' (treeParent D.isTree r₀ v)) :=
    fun v a ha ↦ (hbag'_props _ v rfl).2.2.2 a ha
  -- Every node with `a ∈ bag' v` can walk up in `D.tree.induce {u | a ∈ bag' u}` to a bag in `D`.
  have hreach_orig : ∀ a : Fin N, ∀ d (v : Fin n), treeDepth D.isTree r₀ v = d →
      ∀ hv : a ∈ bag' v, ∃ (u : Fin n) (hu : a ∈ D.bag u),
        (D.tree.induce {w | a ∈ bag' w}).Reachable ⟨v, hv⟩ ⟨u, hbag'_sub u hu⟩ := by
    intro a d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hd hv
      rcases hbag'_parent v a hv with horig | ⟨hne, hp⟩
      · exact ⟨v, horig, SimpleGraph.Reachable.refl _⟩
      · have hlt : treeDepth D.isTree r₀ (treeParent D.isTree r₀ v) < d := hd ▸ hdep_lt v hne
        obtain ⟨u, hu, hr⟩ := ih _ hlt (treeParent D.isTree r₀ v) rfl hp
        have hadj : (D.tree.induce {w | a ∈ bag' w}).Adj ⟨v, hv⟩
            ⟨treeParent D.isTree r₀ v, hp⟩ := (treeParent_adj_and_depth D.isTree r₀ v hne).1
        exact ⟨u, hu, hadj.reachable.trans hr⟩
  refine ⟨{
    tree := D.tree
    isTree := D.isTree
    bag := bag'
    exists_mem_bag := fun a ↦
      let ⟨v, hv⟩ := D.exists_mem_bag a
      ⟨v, hbag'_sub v hv⟩
    exists_constraint_mem_bag := fun c ↦
      let ⟨v, hv⟩ := D.exists_constraint_mem_bag c
      ⟨v, fun i ↦ hbag'_sub v (hv i)⟩
    preconnected_bag := fun a ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ by
      obtain ⟨u₁, hu₁, hr₁⟩ := hreach_orig a _ v₁ rfl hv₁
      obtain ⟨u₂, hu₂, hr₂⟩ := hreach_orig a _ v₂ rfl hv₂
      obtain ⟨w⟩ := D.preconnected_bag a ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      let incl : D.tree.induce {x | a ∈ D.bag x} →g D.tree.induce {x | a ∈ bag' x} :=
        ⟨fun x ↦ ⟨x.1, hbag'_sub x.1 x.2⟩, fun h ↦ h⟩
      exact hr₁.trans ((w.map incl).reachable.trans hr₂.symm)
  }, rfl, hbag'_ne, hbag'_le⟩

/-- Vertex carrier of the acyclic `σ_k^*`-structure `T_Q` built from a nonempty-bag tree
decomposition `D` of `Q`. -/
private inductive TWCarrier {σ : RelSignature.{u}} {N n : ℕ}
    {Q : RelStructure σ (Fin N)} (D : TreeDecomposition Q (Fin n)) (r₀ : Fin n) : Type u where
  | bagNode (v : Fin n)
  | edgeNode (v : Fin n) (hv : v ≠ r₀)
      (hinter : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty)
  | conSubNode (c : Constraint Q)
  | conNode (c : Constraint Q)

private noncomputable instance instFintypeTWCarrier {σ : RelSignature.{u}} {N n : ℕ}
    {Q : RelStructure σ (Fin N)} (D : TreeDecomposition Q (Fin n)) (r₀ : Fin n) :
    Fintype (TWCarrier D r₀) := by
  classical
  let e : TWCarrier D r₀ ≃
      (Fin n ⊕ {v : Fin n // v ≠ r₀ ∧ (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty}) ⊕
      (Constraint Q ⊕ Constraint Q) :=
    { toFun
        | .bagNode v => .inl (.inl v)
        | .edgeNode v hv hi => .inl (.inr ⟨v, hv, hi⟩)
        | .conSubNode c => .inr (.inl c)
        | .conNode c => .inr (.inr c)
      invFun
        | .inl (.inl v) => .bagNode v
        | .inl (.inr ⟨v, hv, hi⟩) => .edgeNode v hv hi
        | .inr (.inl c) => .conSubNode c
        | .inr (.inr c) => .conNode c
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with (v | ⟨v, hv, hi⟩) | (c | c) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private def twBagJ {σ : RelSignature.{u}} {N n k : ℕ} {Q : RelStructure σ (Fin N)}
    {D : TreeDecomposition Q (Fin n)} (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (v : Fin n) : Fin k :=
  ⟨(D.bag v).card - 1, by have := hDle v; have := Finset.card_pos.2 (hDne v); omega⟩

private theorem twBagJ_succ {σ : RelSignature.{u}} {N n k : ℕ} {Q : RelStructure σ (Fin N)}
    {D : TreeDecomposition Q (Fin n)} (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (v : Fin n) :
    (twBagJ hDne hDle v).1 + 1 = (D.bag v).card := by
  have := Finset.card_pos.2 (hDne v); dsimp only [twBagJ]; omega

private noncomputable def twBagEquiv {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (hDne : ∀ v, (D.bag v).Nonempty) (hDle : ∀ v, (D.bag v).card ≤ k) (v : Fin n) :
    Fin ((twBagJ hDne hDle v).1 + 1) ≃ ↥(D.bag v) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, twBagJ_succ hDne hDle v])

private noncomputable def twBagEnum {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (hDne : ∀ v, (D.bag v).Nonempty) (hDle : ∀ v, (D.bag v).card ≤ k)
    (v : Fin n) (i : Fin ((twBagJ hDne hDle v).1 + 1)) : Fin N :=
  (twBagEquiv hDne hDle v i).1

private noncomputable def twEdgeJ {σ : RelSignature.{u}} {N n k : ℕ} {Q : RelStructure σ (Fin N)}
    {D : TreeDecomposition Q (Fin n)} (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ v : Fin n)
    (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty) : Fin k :=
  ⟨(D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).card - 1, by
    have h1 : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).card ≤ (D.bag v).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 := hDle v
    have h3 := Finset.card_pos.2 hi
    omega⟩

private theorem twEdgeJ_succ {σ : RelSignature.{u}} {N n k : ℕ} {Q : RelStructure σ (Fin N)}
    {D : TreeDecomposition Q (Fin n)} (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ v : Fin n)
    (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty) :
    (twEdgeJ hDle r₀ v hi).1 + 1 = (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).card := by
  have := Finset.card_pos.2 hi; dsimp only [twEdgeJ]; omega

private noncomputable def twEdgeEquiv {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ v : Fin n)
    (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty) :
    Fin ((twEdgeJ hDle r₀ v hi).1 + 1) ≃ ↥(D.bag v ∩ D.bag (treeParent D.isTree r₀ v)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, twEdgeJ_succ hDle r₀ v hi])

private noncomputable def twEdgeEnum {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ v : Fin n)
    (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty)
    (i : Fin ((twEdgeJ hDle r₀ v hi).1 + 1)) : Fin N :=
  (twEdgeEquiv hDle r₀ v hi i).1

private noncomputable def twEdgeIdxV {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (hDne : ∀ v, (D.bag v).Nonempty) (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ v : Fin n)
    (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty)
    (i : Fin ((twEdgeJ hDle r₀ v hi).1 + 1)) : Fin ((twBagJ hDne hDle v).1 + 1) :=
  (twBagEquiv hDne hDle v).symm
    ⟨twEdgeEnum hDle r₀ v hi i, Finset.inter_subset_left (twEdgeEquiv hDle r₀ v hi i).2⟩

private noncomputable def twEdgeIdxP {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (hDne : ∀ v, (D.bag v).Nonempty) (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ v : Fin n)
    (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty)
    (i : Fin ((twEdgeJ hDle r₀ v hi).1 + 1)) :
    Fin ((twBagJ hDne hDle (treeParent D.isTree r₀ v)).1 + 1) :=
  (twBagEquiv hDne hDle (treeParent D.isTree r₀ v)).symm
    ⟨twEdgeEnum hDle r₀ v hi i, Finset.inter_subset_right (twEdgeEquiv hDle r₀ v hi i).2⟩

private noncomputable def twConBag {σ : RelSignature.{u}} {N n : ℕ}
    {Q : RelStructure σ (Fin N)} (D : TreeDecomposition Q (Fin n)) (c : Constraint Q) : Fin n :=
  (D.exists_constraint_mem_bag c).choose

private theorem twConBag_mem {σ : RelSignature.{u}} {N n : ℕ}
    {Q : RelStructure σ (Fin N)} (D : TreeDecomposition Q (Fin n)) (c : Constraint Q)
    (i : Fin (σ.arity c.rel)) : c.tuple i ∈ D.bag (twConBag D c) :=
  (D.exists_constraint_mem_bag c).choose_spec i

private def twConJ {σ : RelSignature.{u}} {k : ℕ} (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    (R : σ.Rel) : Fin k :=
  ⟨σ.arity R - 1, by have := σ.arity_pos R; have := har R; omega⟩

private theorem twConJ_succ {σ : RelSignature.{u}} {k : ℕ} (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    (R : σ.Rel) : (twConJ har R).1 + 1 = σ.arity R := by
  have := σ.arity_pos R; dsimp only [twConJ]; omega

private def twConIdxSelf {σ : RelSignature.{u}} {k : ℕ} (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    (R : σ.Rel) (i : Fin ((twConJ har R).1 + 1)) : Fin (σ.arity R) :=
  (twConJ_succ har R) ▸ i

private noncomputable def twConIdxBag {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (c : Constraint Q)
    (i : Fin ((twConJ har c.rel).1 + 1)) : Fin ((twBagJ hDne hDle (twConBag D c)).1 + 1) :=
  (twBagEquiv hDne hDle (twConBag D c)).symm
    ⟨c.tuple (twConIdxSelf har c.rel i), twConBag_mem D c _⟩

private def twStarPred {σ : RelSignature.{u}} {N n k : ℕ} {Q : RelStructure σ (Fin N)}
    {D : TreeDecomposition Q (Fin n)} (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    (hDne : ∀ v, (D.bag v).Nonempty) (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n) :
    ∀ Rs : StarRel σ k, (Fin ((starSignature σ k).arity Rs) → TWCarrier D r₀) → Prop
  | .tupleEq j S, u =>
    S = ∅ ∧ ∃ v : Fin n, twBagJ hDne hDle v = j ∧ u 0 = .bagNode v
  | .tupleProj j j' idx, u =>
    (∃ (v : Fin n) (hv : v ≠ r₀) (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty)
        (hj : twBagJ hDne hDle v = j) (hj' : twEdgeJ hDle r₀ v hi = j'),
        (∀ s, idx s = hj ▸ twEdgeIdxV hDne hDle r₀ v hi (hj'.symm ▸ s)) ∧
        u 0 = .bagNode v ∧ u 1 = .edgeNode v hv hi) ∨
    (∃ (v : Fin n) (hv : v ≠ r₀) (hi : (D.bag v ∩ D.bag (treeParent D.isTree r₀ v)).Nonempty)
        (hj : twBagJ hDne hDle (treeParent D.isTree r₀ v) = j) (hj' : twEdgeJ hDle r₀ v hi = j'),
        (∀ s, idx s = hj ▸ twEdgeIdxP hDne hDle r₀ v hi (hj'.symm ▸ s)) ∧
        u 0 = .bagNode (treeParent D.isTree r₀ v) ∧ u 1 = .edgeNode v hv hi) ∨
    (∃ (c : Constraint Q) (hj : twBagJ hDne hDle (twConBag D c) = j) (hj' : twConJ har c.rel = j'),
        (∀ s, idx s = hj ▸ twConIdxBag har hDne hDle c (hj'.symm ▸ s)) ∧
        u 0 = .bagNode (twConBag D c) ∧ u 1 = .conSubNode c)
  | .conEq _ _, _ => False
  | .conProj R j idx, u =>
    ∃ (c : Constraint Q) (_ : c.rel = R) (hj : twConJ har R = j),
      (∀ s, idx s = twConIdxSelf har R (hj.symm ▸ s)) ∧
      u 0 = .conNode c ∧ u 1 = .conSubNode c

private noncomputable def twStarStruct {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n) :
    RelStructure (starSignature σ k) (TWCarrier D r₀) := by
  classical
  exact { rel := fun Rs ↦ Finset.univ.filter (twStarPred har hDne hDle r₀ Rs) }

private theorem mem_twStarStruct {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {Rs : (starSignature σ k).Rel}
    {u : Fin ((starSignature σ k).arity Rs) → TWCarrier D r₀} :
    u ∈ (twStarStruct har hDne hDle r₀).rel Rs ↔ twStarPred har hDne hDle r₀ Rs u := by
  classical
  simp only [twStarStruct, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem isAcyclic_twStarStruct {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n) :
    (factorGraph (twStarStruct har hDne hDle r₀)).IsAcyclic := by
  classical
  let TQ := twStarStruct har hDne hDle r₀
  let par : Fin n → Fin n := treeParent D.isTree r₀
  let dep : Fin n → ℕ := treeDepth D.isTree r₀
  let mkEdgeCon₁ : ∀ (v : Fin n) (hv : v ≠ r₀) (hi : (D.bag v ∩ D.bag (par v)).Nonempty),
      Constraint TQ := fun v hv hi ↦
    ⟨.tupleProj (twBagJ hDne hDle v) (twEdgeJ hDle r₀ v hi) (twEdgeIdxV hDne hDle r₀ v hi),
      ![.bagNode v, .edgeNode v hv hi],
      (mem_twStarStruct har hDne hDle r₀).2
        (Or.inl ⟨v, hv, hi, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩)⟩
  let mkEdgeCon₂ : ∀ (v : Fin n) (hv : v ≠ r₀) (hi : (D.bag v ∩ D.bag (par v)).Nonempty),
      Constraint TQ := fun v hv hi ↦
    ⟨.tupleProj (twBagJ hDne hDle (par v)) (twEdgeJ hDle r₀ v hi) (twEdgeIdxP hDne hDle r₀ v hi),
      ![.bagNode (par v), .edgeNode v hv hi],
      (mem_twStarStruct har hDne hDle r₀).2
        (Or.inr (Or.inl ⟨v, hv, hi, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩))⟩
  let mkConBagCon : Constraint Q → Constraint TQ := fun c ↦
    ⟨.tupleProj (twBagJ hDne hDle (twConBag D c)) (twConJ har c.rel)
        (twConIdxBag har hDne hDle c),
      ![.bagNode (twConBag D c), .conSubNode c],
      (mem_twStarStruct har hDne hDle r₀).2
        (Or.inr (Or.inr ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩))⟩
  let mkConLinkCon : Constraint Q → Constraint TQ := fun c ↦
    ⟨.conProj c.rel (twConJ har c.rel) (twConIdxSelf har c.rel),
      ![.conNode c, .conSubNode c],
      (mem_twStarStruct har hDne hDle r₀).2 ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩⟩
  let nodePar : TWCarrier D r₀ ⊕ Constraint TQ → Option (TWCarrier D r₀ ⊕ Constraint TQ)
    | .inl (.bagNode v) =>
      if hv : v ≠ r₀ then
        if hi : (D.bag v ∩ D.bag (par v)).Nonempty then
          some (.inr (mkEdgeCon₁ v hv hi))
        else none
      else none
    | .inl (.edgeNode v hv hi) => some (.inr (mkEdgeCon₂ v hv hi))
    | .inl (.conSubNode c) => some (.inr (mkConBagCon c))
    | .inl (.conNode c) => some (.inr (mkConLinkCon c))
    | .inr c =>
      match c.rel, c.tuple, c.mem with
      | .tupleEq _ _, u, _ => some (.inl (u 0))
      | .tupleProj _ _ _, u, _ =>
        if _ : ∃ (v : Fin n) (hv : v ≠ r₀) (hi : (D.bag v ∩ D.bag (par v)).Nonempty),
            u 0 = .bagNode v ∧ u 1 = .edgeNode v hv hi then
          some (.inl (u 1))
        else
          some (.inl (u 0))
      | .conEq _ _, _, hm => ((mem_twStarStruct har hDne hDle r₀).1 hm).elim
      | .conProj _ _ _, u, _ => some (.inl (u 1))
  let nodeDep : TWCarrier D r₀ ⊕ Constraint TQ → ℕ
    | .inl (.bagNode v) => 4 * dep v
    | .inl (.edgeNode v _ _) => 4 * dep v - 2
    | .inl (.conSubNode c) => 4 * dep (twConBag D c) + 2
    | .inl (.conNode c) => 4 * dep (twConBag D c) + 4
    | .inr c =>
      match c.rel, c.tuple, c.mem with
      | .tupleEq _ _, u, _ =>
        match u 0 with
        | .bagNode v => 4 * dep v + 1
        | _ => 0
      | .tupleProj _ _ _, u, _ =>
        match u 0, u 1 with
        | .bagNode v, .edgeNode v' _ _ =>
          if v = v' then 4 * dep v - 1 else 4 * dep v' - 3
        | .bagNode v, .conSubNode _ => 4 * dep v + 1
        | _, _ => 0
      | .conEq _ _, _, hm => ((mem_twStarStruct har hDne hDle r₀).1 hm).elim
      | .conProj _ _ _, u, _ =>
        match u 1 with
        | .conSubNode cQ => 4 * dep (twConBag D cQ) + 3
        | _ => 0
  refine isAcyclic_of_parent_depth nodePar nodeDep ?_ ?_
  · have horient : ∀ (x : TWCarrier D r₀) (c : Constraint TQ),
        (factorGraph TQ).Adj (.inl x) (.inr c) →
        nodePar (.inl x) = some (.inr c) ∨ nodePar (.inr c) = some (.inl x) := by
      intro x c hadj
      rcases (factorGraph_adj_inl_inr TQ x c).1 hadj with ⟨i, hi⟩
      rcases c with ⟨Rs, u, hm⟩
      dsimp only at i hi
      cases Rs with
      | tupleEq j S =>
        right; rw [Fin.eq_zero i] at hi; rw [← hi]
      | conEq R S => exact ((mem_twStarStruct har hDne hDle r₀).1 hm).elim
      | conProj R j idx =>
        rcases (mem_twStarStruct har hDne hDle r₀).1 hm with ⟨cQ, hR, hj, hidx, hu0, hu1⟩
        fin_cases i
        · left
          change u 0 = x at hi
          rw [← hi, hu0]
          dsimp only [nodePar]
          congr 2
          subst hR; subst hj
          have hidx_eq : idx = twConIdxSelf har cQ.rel := funext fun s ↦ hidx s
          subst hidx_eq
          refine Constraint.ext rfl (heq_of_eq (funext fun s ↦ ?_))
          fin_cases s
          · exact hu0.symm
          · exact hu1.symm
        · right; change u 1 = x at hi; rw [← hi]
      | tupleProj j j' idx =>
        rcases (mem_twStarStruct har hDne hDle r₀).1 hm with
          ⟨v, hv, hinter, hj, hj', hidx, hu0, hu1⟩ |
          ⟨v, hv, hinter, hj, hj', hidx, hu0, hu1⟩ |
          ⟨cQ, hj, hj', hidx, hu0, hu1⟩
        · fin_cases i
          · left
            change u 0 = x at hi
            rw [← hi, hu0]
            dsimp only [nodePar]
            rw [dite_eq_left hv, dite_eq_left hinter]
            congr 2
            subst hj; subst hj'
            have hidx_eq : idx = twEdgeIdxV hDne hDle r₀ v hinter := funext fun s ↦ hidx s
            subst hidx_eq
            refine Constraint.ext rfl (heq_of_eq (funext fun s ↦ ?_))
            fin_cases s
            · exact hu0.symm
            · exact hu1.symm
          · right
            change u 1 = x at hi
            have hex : ∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
                (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
                u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ :=
              ⟨v, hv, hinter, hu0, hu1⟩
            change (if _ : ∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
                (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
                u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ then
              some (Sum.inl (u 1)) else some (Sum.inl (u 0))) = some (Sum.inl x)
            rw [dite_eq_left hex, hi]
        · have hne_vp : par v ≠ v := (treeParent_adj_and_depth D.isTree r₀ v hv).1.ne.symm
          fin_cases i
          · right
            change u 0 = x at hi
            have hnot : ¬∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
                (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
                u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ := by
              rintro ⟨v₁, _, _, h0, h1⟩
              rw [hu0] at h0; rw [hu1] at h1
              have hvv₁ : par v = v₁ := by cases h0; rfl
              have hv₁v : v = v₁ := by cases h1; rfl
              exact hne_vp (hvv₁.trans hv₁v.symm)
            change (if _ : ∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
                (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
                u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ then
              some (Sum.inl (u 1)) else some (Sum.inl (u 0))) = some (Sum.inl x)
            rw [dite_eq_right hnot, hi]
          · left
            change u 1 = x at hi
            rw [← hi, hu1]
            dsimp only [nodePar]
            congr 2
            subst hj; subst hj'
            have hidx_eq : idx = twEdgeIdxP hDne hDle r₀ v hinter := funext fun s ↦ hidx s
            subst hidx_eq
            refine Constraint.ext rfl (heq_of_eq (funext fun s ↦ ?_))
            fin_cases s
            · exact hu0.symm
            · exact hu1.symm
        · fin_cases i
          · right
            change u 0 = x at hi
            have hnot : ¬∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
                (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
                u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ := by
              rintro ⟨_, _, _, _, h1⟩; rw [hu1] at h1; cases h1
            change (if _ : ∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
                (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
                u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ then
              some (Sum.inl (u 1)) else some (Sum.inl (u 0))) = some (Sum.inl x)
            rw [dite_eq_right hnot, hi]
          · left
            change u 1 = x at hi
            rw [← hi, hu1]
            dsimp only [nodePar]
            congr 2
            subst hj; subst hj'
            have hidx_eq : idx = twConIdxBag har hDne hDle cQ := funext fun s ↦ hidx s
            subst hidx_eq
            refine Constraint.ext rfl (heq_of_eq (funext fun s ↦ ?_))
            fin_cases s
            · exact hu0.symm
            · exact hu1.symm
    intro a b hadj
    cases a with
    | inl x =>
      cases b with
      | inl y => exact (not_factorGraph_adj_inl_inl TQ x y hadj).elim
      | inr c => exact horient x c hadj
    | inr c =>
      cases b with
      | inl x => exact (horient x c hadj.symm).symm
      | inr c' => exact (not_factorGraph_adj_inr_inr TQ c c' hadj).elim
  · intro a b hpar
    cases a with
    | inl x =>
      cases x with
      | bagNode v =>
        dsimp only [nodePar] at hpar
        split_ifs at hpar with hv hi
        have hb := Option.some.inj hpar; subst hb
        have hdp : dep (par v) + 1 = dep v := (treeParent_adj_and_depth D.isTree r₀ v hv).2
        simp only [nodeDep, mkEdgeCon₁, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
        omega
      | edgeNode v hv hi =>
        dsimp only [nodePar] at hpar
        have hb := Option.some.inj hpar; subst hb
        have hne_vp : par v ≠ v := (treeParent_adj_and_depth D.isTree r₀ v hv).1.ne.symm
        have hdp : dep (par v) + 1 = dep v := (treeParent_adj_and_depth D.isTree r₀ v hv).2
        simp only [nodeDep, mkEdgeCon₂, Matrix.cons_val_zero, Matrix.cons_val_one, hne_vp,
          ite_false]
        omega
      | conSubNode c =>
        dsimp only [nodePar] at hpar
        have hb := Option.some.inj hpar; subst hb
        simp only [nodeDep, mkConBagCon, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      | conNode c =>
        dsimp only [nodePar] at hpar
        have hb := Option.some.inj hpar; subst hb
        simp only [nodeDep, mkConLinkCon, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
    | inr c =>
      rcases c with ⟨Rs, u, hm⟩
      cases Rs with
      | conEq R S => exact ((mem_twStarStruct har hDne hDle r₀).1 hm).elim
      | tupleEq j S =>
        dsimp only [nodePar] at hpar
        have hb := Option.some.inj hpar; subst hb
        rcases (mem_twStarStruct har hDne hDle r₀).1 hm with ⟨_, v, _, hu0⟩
        simp only [nodeDep, hu0]; omega
      | conProj R j idx =>
        dsimp only [nodePar] at hpar
        have hb := Option.some.inj hpar; subst hb
        rcases (mem_twStarStruct har hDne hDle r₀).1 hm with ⟨cQ, _, _, _, _, hu1⟩
        simp only [nodeDep, hu1]; omega
      | tupleProj j j' idx =>
        dsimp only [nodePar] at hpar
        rcases (mem_twStarStruct har hDne hDle r₀).1 hm with
          ⟨v, hv, hinter, _, _, _, hu0, hu1⟩ |
          ⟨v, hv, hinter, _, _, _, hu0, hu1⟩ |
          ⟨cQ, _, _, _, hu0, hu1⟩
        · have hex : ∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
              (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
              u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ := ⟨v, hv, hinter, hu0, hu1⟩
          simp only [hex, dite_true] at hpar
          have hb := Option.some.inj hpar; subst hb
          have hdp : dep (par v) + 1 = dep v := (treeParent_adj_and_depth D.isTree r₀ v hv).2
          simp only [nodeDep, hu0, hu1, ite_true]; omega
        · have hne_vp : par v ≠ v := (treeParent_adj_and_depth D.isTree r₀ v hv).1.ne.symm
          have hnot : ¬∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
              (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
              u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ := by
            rintro ⟨v₁, _, _, h0, h1⟩
            rw [hu0] at h0; rw [hu1] at h1
            have hvv₁ : par v = v₁ := by cases h0; rfl
            have hv₁v : v = v₁ := by cases h1; rfl
            exact hne_vp (hvv₁.trans hv₁v.symm)
          simp only [hnot, dite_false] at hpar
          have hb := Option.some.inj hpar; subst hb
          have hne_vp' : treeParent D.isTree r₀ v ≠ v := hne_vp
          have hdp : dep (treeParent D.isTree r₀ v) + 1 = dep v :=
            (treeParent_adj_and_depth D.isTree r₀ v hv).2
          simp only [nodeDep, hu0, hu1, hne_vp', ite_false]; omega
        · have hnot : ¬∃ (v₁ : Fin n) (hv₁ : v₁ ≠ r₀)
              (hi₁ : (D.bag v₁ ∩ D.bag (par v₁)).Nonempty),
              u 0 = .bagNode v₁ ∧ u 1 = .edgeNode v₁ hv₁ hi₁ := by
            rintro ⟨_, _, _, _, h1⟩; rw [hu1] at h1; cases h1
          simp only [hnot, dite_false] at hpar
          have hb := Option.some.inj hpar; subst hb
          simp only [nodeDep, hu0, hu1]; omega

private theorem twBagTup_exists {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {γ : Type} [Fintype γ] {X : RelStructure σ γ}
    (f : RelHom (twStarStruct har hDne hDle r₀) (starStructure X k)) (v : Fin n) :
    ∃ t : Fin ((twBagJ hDne hDle v).1 + 1) → γ,
      f (.bagNode v) = .tuple (twBagJ hDne hDle v) t := by
  have hm : (fun _ : Fin 1 ↦ TWCarrier.bagNode v) ∈
      (twStarStruct har hDne hDle r₀).rel (.tupleEq (twBagJ hDne hDle v) ∅) :=
    (mem_twStarStruct har hDne hDle r₀).2 ⟨rfl, v, rfl, rfl⟩
  rcases (mem_starStructure_tupleEq X k _ _ _).1 (f.map_rel hm) with ⟨t, h0, _⟩
  exact ⟨t, h0⟩

private noncomputable def twBagTup {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {γ : Type} [Fintype γ] {X : RelStructure σ γ}
    (f : RelHom (twStarStruct har hDne hDle r₀) (starStructure X k)) (v : Fin n) :
    Fin ((twBagJ hDne hDle v).1 + 1) → γ :=
  (twBagTup_exists har hDne hDle r₀ f v).choose

private theorem twBagTup_spec {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {γ : Type} [Fintype γ] {X : RelStructure σ γ}
    (f : RelHom (twStarStruct har hDne hDle r₀) (starStructure X k)) (v : Fin n) :
    f (.bagNode v) = .tuple (twBagJ hDne hDle v) (twBagTup har hDne hDle r₀ f v) :=
  (twBagTup_exists har hDne hDle r₀ f v).choose_spec

private theorem twBag_agree_parent {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {γ : Type} [Fintype γ] {X : RelStructure σ γ}
    (f : RelHom (twStarStruct har hDne hDle r₀) (starStructure X k))
    (a : Fin N) (u w : Fin n) (hu : a ∈ D.bag u) (hw : a ∈ D.bag w)
    (hne : u ≠ r₀) (hpar : treeParent D.isTree r₀ u = w) :
    twBagTup har hDne hDle r₀ f u ((twBagEquiv hDne hDle u).symm ⟨a, hu⟩) =
    twBagTup har hDne hDle r₀ f w ((twBagEquiv hDne hDle w).symm ⟨a, hw⟩) := by
  subst hpar
  have hinter : (D.bag u ∩ D.bag (treeParent D.isTree r₀ u)).Nonempty :=
    ⟨a, Finset.mem_inter.2 ⟨hu, hw⟩⟩
  have hm1 : (![.bagNode u, .edgeNode u hne hinter] : Fin 2 → TWCarrier D r₀) ∈
      (twStarStruct har hDne hDle r₀).rel (.tupleProj (twBagJ hDne hDle u)
        (twEdgeJ hDle r₀ u hinter) (twEdgeIdxV hDne hDle r₀ u hinter)) :=
    (mem_twStarStruct har hDne hDle r₀).2
      (Or.inl ⟨u, hne, hinter, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩)
  have hm2 : (![.bagNode (treeParent D.isTree r₀ u), .edgeNode u hne hinter] :
      Fin 2 → TWCarrier D r₀) ∈
      (twStarStruct har hDne hDle r₀).rel
        (.tupleProj (twBagJ hDne hDle (treeParent D.isTree r₀ u))
          (twEdgeJ hDle r₀ u hinter) (twEdgeIdxP hDne hDle r₀ u hinter)) :=
    (mem_twStarStruct har hDne hDle r₀).2
      (Or.inr (Or.inl ⟨u, hne, hinter, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩))
  rcases (mem_starStructure_tupleProj X k _ _ _ _).1 (f.map_rel hm1) with ⟨t1, h10, h11⟩
  rcases (mem_starStructure_tupleProj X k _ _ _ _).1 (f.map_rel hm2) with ⟨t2, h20, h21⟩
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21
  have ht1 : t1 = twBagTup har hDne hDle r₀ f u :=
    (eq_of_heq (StarCarrier.tuple.inj
      ((twBagTup_spec har hDne hDle r₀ f u).symm.trans h10)).2).symm
  have ht2 : t2 = twBagTup har hDne hDle r₀ f (treeParent D.isTree r₀ u) :=
    (eq_of_heq (StarCarrier.tuple.inj
      ((twBagTup_spec har hDne hDle r₀ f (treeParent D.isTree r₀ u)).symm.trans h20)).2).symm
  have heqE : t1 ∘ twEdgeIdxV hDne hDle r₀ u hinter =
      t2 ∘ twEdgeIdxP hDne hDle r₀ u hinter :=
    eq_of_heq (StarCarrier.tuple.inj (h11.symm.trans h21)).2
  let idxA := (twEdgeEquiv hDle r₀ u hinter).symm ⟨a, Finset.mem_inter.2 ⟨hu, hw⟩⟩
  have hval := congrFun heqE idxA
  rw [ht1, ht2] at hval
  have happ : (twEdgeEquiv hDle r₀ u hinter) idxA = ⟨a, Finset.mem_inter.2 ⟨hu, hw⟩⟩ :=
    (twEdgeEquiv hDle r₀ u hinter).apply_symm_apply ⟨a, Finset.mem_inter.2 ⟨hu, hw⟩⟩
  have happ_val : ((twEdgeEquiv hDle r₀ u hinter) idxA).1 = a := congrArg Subtype.val happ
  have h1idx : twEdgeIdxV hDne hDle r₀ u hinter idxA =
      (twBagEquiv hDne hDle u).symm ⟨a, hu⟩ := by
    dsimp only [twEdgeIdxV, twEdgeEnum]; congr 1; exact Subtype.ext happ_val
  have h2idx : twEdgeIdxP hDne hDle r₀ u hinter idxA =
      (twBagEquiv hDne hDle (treeParent D.isTree r₀ u)).symm ⟨a, hw⟩ := by
    dsimp only [twEdgeIdxP, twEdgeEnum]; congr 1; exact Subtype.ext happ_val
  simpa only [Function.comp_apply, h1idx, h2idx] using hval

private theorem bag_const_of_parent_eq {σ : RelSignature.{u}} {N n : ℕ}
    {Q : RelStructure σ (Fin N)} (D : TreeDecomposition Q (Fin n)) (r₀ : Fin n)
    {γ : Type} (a : Fin N) (g : ∀ v : Fin n, a ∈ D.bag v → γ)
    (hstep : ∀ (u w : Fin n) (hu : a ∈ D.bag u) (hw : a ∈ D.bag w),
      u ≠ r₀ → treeParent D.isTree r₀ u = w → g u hu = g w hw)
    (v₁ v₂ : Fin n) (h₁ : a ∈ D.bag v₁) (h₂ : a ∈ D.bag v₂) :
    g v₁ h₁ = g v₂ h₂ := by
  let S : Set (Fin n) := {v | a ∈ D.bag v}
  have hwalk : ∀ {x y : ↥S}, (D.tree.induce S).Walk x y → g x.1 x.2 = g y.1 y.2 := fun w ↦ by
    induction w with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      rcases treeParent_unique_adj D.isTree r₀ x.1 y.1 hadj with ⟨hne, hp⟩ | ⟨hne, hp⟩
      · exact (hstep x.1 y.1 x.2 y.2 hne hp).trans ih
      · exact (hstep y.1 x.1 y.2 x.2 hne hp).symm.trans ih
  obtain ⟨w⟩ := D.preconnected_bag a ⟨v₁, h₁⟩ ⟨v₂, h₂⟩
  exact hwalk w

private theorem twBag_agree {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {γ : Type} [Fintype γ] {X : RelStructure σ γ}
    (f : RelHom (twStarStruct har hDne hDle r₀) (starStructure X k))
    (a : Fin N) (v₁ v₂ : Fin n) (h₁ : a ∈ D.bag v₁) (h₂ : a ∈ D.bag v₂) :
    twBagTup har hDne hDle r₀ f v₁ ((twBagEquiv hDne hDle v₁).symm ⟨a, h₁⟩) =
    twBagTup har hDne hDle r₀ f v₂ ((twBagEquiv hDne hDle v₂).symm ⟨a, h₂⟩) :=
  bag_const_of_parent_eq D r₀ a
    (fun v hv ↦ twBagTup har hDne hDle r₀ f v ((twBagEquiv hDne hDle v).symm ⟨a, hv⟩))
    (fun u w hu hw hne hp ↦ twBag_agree_parent har hDne hDle r₀ f a u w hu hw hne hp)
    v₁ v₂ h₁ h₂

private theorem twStarStruct_homEquiv {σ : RelSignature.{u}} {N n k : ℕ}
    {Q : RelStructure σ (Fin N)} {D : TreeDecomposition Q (Fin n)}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (hDne : ∀ v, (D.bag v).Nonempty)
    (hDle : ∀ v, (D.bag v).card ≤ k) (r₀ : Fin n)
    {γ : Type} [Fintype γ] (X : RelStructure σ γ) :
    Nonempty (RelHom Q X ≃ RelHom (twStarStruct har hDne hDle r₀) (starStructure X k)) := by
  classical
  let TQ := twStarStruct har hDne hDle r₀
  let toFun : RelHom Q X → RelHom TQ (starStructure X k) := fun h ↦
    { toFun
        | .bagNode v => .tuple (twBagJ hDne hDle v) (fun i ↦ h (twBagEnum hDne hDle v i))
        | .edgeNode v _ hi => .tuple (twEdgeJ hDle r₀ v hi) (fun i ↦ h (twEdgeEnum hDle r₀ v hi i))
        | .conSubNode c =>
          .tuple (twConJ har c.rel) (fun i ↦ h (c.tuple (twConIdxSelf har c.rel i)))
        | .conNode c => .constraint ⟨c.rel, fun i ↦ h (c.tuple i), h.map_rel c.mem⟩
      map_rel := fun {Rs} {u} hu ↦ by
        have hu' := (mem_twStarStruct har hDne hDle r₀).1 hu
        cases Rs with
        | conEq _ _ => exact hu'.elim
        | tupleEq j S =>
          rcases hu' with ⟨rfl, v, rfl, hu0⟩
          rw [mem_starStructure_tupleEq]
          exact ⟨fun i ↦ h (twBagEnum hDne hDle v i), by simp [hu0],
            fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
        | tupleProj j j' idx =>
          rw [mem_starStructure_tupleProj]
          rcases hu' with
            ⟨v, hv, hi, rfl, rfl, hidx, hu0, hu1⟩ |
            ⟨v, hv, hi, rfl, rfl, hidx, hu0, hu1⟩ |
            ⟨c, rfl, rfl, hidx, hu0, hu1⟩
          · refine ⟨fun i ↦ h (twBagEnum hDne hDle v i), by simp [hu0], ?_⟩
            simp only [Function.comp_apply, hu1]
            congr 1; funext s
            dsimp only [Function.comp_apply]
            rw [hidx s]
            dsimp only [twBagEnum, twEdgeIdxV]
            rw [(twBagEquiv hDne hDle v).apply_symm_apply]
          · refine ⟨fun i ↦ h (twBagEnum hDne hDle (treeParent D.isTree r₀ v) i),
              by simp [hu0], ?_⟩
            simp only [Function.comp_apply, hu1]
            congr 1; funext s
            dsimp only [Function.comp_apply]
            rw [hidx s]
            dsimp only [twBagEnum, twEdgeIdxP]
            rw [(twBagEquiv hDne hDle (treeParent D.isTree r₀ v)).apply_symm_apply]
          · refine ⟨fun i ↦ h (twBagEnum hDne hDle (twConBag D c) i), by simp [hu0], ?_⟩
            simp only [Function.comp_apply, hu1]
            congr 1; funext s
            dsimp only [Function.comp_apply]
            rw [hidx s]
            dsimp only [twBagEnum, twConIdxBag, twConIdxSelf]
            rw [(twBagEquiv hDne hDle (twConBag D c)).apply_symm_apply]
        | conProj R j idx =>
          rw [mem_starStructure_conProj]
          rcases hu' with ⟨c, hR, hj, hidx, hu0, hu1⟩
          subst hR; subst hj
          refine ⟨fun i ↦ h (c.tuple i), h.map_rel c.mem, by simp [hu0], ?_⟩
          simp only [Function.comp_apply, hu1]
          congr 1; funext s
          dsimp only [Function.comp_apply]
          rw [hidx s] }
  have hcast : ∀ {m n' : ℕ} (h : m = n') (x : Fin n'), h ▸ (h.symm ▸ x) = x := by
    rintro m _ rfl x; rfl
  let invFun : RelHom TQ (starStructure X k) → RelHom Q X := fun f ↦
    { toFun := fun a ↦
        let v := (D.exists_mem_bag a).choose
        twBagTup har hDne hDle r₀ f v
          ((twBagEquiv hDne hDle v).symm ⟨a, (D.exists_mem_bag a).choose_spec⟩)
      map_rel := fun {R} {t} ht ↦ by
        let c : Constraint Q := ⟨R, t, ht⟩
        have hm1 : (![.bagNode (twConBag D c), .conSubNode c] : Fin 2 → TWCarrier D r₀) ∈
            TQ.rel (.tupleProj (twBagJ hDne hDle (twConBag D c)) (twConJ har R)
              (twConIdxBag har hDne hDle c)) :=
          (mem_twStarStruct har hDne hDle r₀).2
            (Or.inr (Or.inr ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩))
        have hm2 : (![.conNode c, .conSubNode c] : Fin 2 → TWCarrier D r₀) ∈
            TQ.rel (.conProj R (twConJ har R) (twConIdxSelf har R)) :=
          (mem_twStarStruct har hDne hDle r₀).2 ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩
        rcases (mem_starStructure_tupleProj X k _ _ _ _).1 (f.map_rel hm1) with ⟨tb, hb0, hb1⟩
        rcases (mem_starStructure_conProj X k _ _ _ _).1 (f.map_rel hm2) with
          ⟨tc, htc, hc0, hc1⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
        have htb : tb = twBagTup har hDne hDle r₀ f (twConBag D c) :=
          (eq_of_heq (StarCarrier.tuple.inj
            ((twBagTup_spec har hDne hDle r₀ f (twConBag D c)).symm.trans hb0)).2).symm
        have heqSub : tb ∘ twConIdxBag har hDne hDle c = tc ∘ twConIdxSelf har R :=
          eq_of_heq (StarCarrier.tuple.inj (hb1.symm.trans hc1)).2
        have hfun : (fun i : Fin (σ.arity R) ↦
            twBagTup har hDne hDle r₀ f (D.exists_mem_bag (t i)).choose
              ((twBagEquiv hDne hDle _).symm
                ⟨t i, (D.exists_mem_bag (t i)).choose_spec⟩)) = tc := by
          funext i
          rw [twBag_agree har hDne hDle r₀ f (t i) _ (twConBag D c)
            (D.exists_mem_bag (t i)).choose_spec (twConBag_mem D c i)]
          let i' : Fin ((twConJ har R).1 + 1) := (twConJ_succ har R).symm ▸ i
          have hi' : twConIdxSelf har R i' = i := hcast (twConJ_succ har R) i
          have hval := congrFun heqSub i'
          rw [htb] at hval
          have hidx : twConIdxBag har hDne hDle c i' =
              (twBagEquiv hDne hDle (twConBag D c)).symm ⟨t i, twConBag_mem D c i⟩ := by
            dsimp only [twConIdxBag]
            congr 1; apply Subtype.ext; change t (twConIdxSelf har R i') = t i; rw [hi']
          simpa only [Function.comp_apply, hidx, hi'] using hval
        change (fun i : Fin (σ.arity R) ↦
            twBagTup har hDne hDle r₀ f (D.exists_mem_bag (t i)).choose
              ((twBagEquiv hDne hDle _).symm
                ⟨t i, (D.exists_mem_bag (t i)).choose_spec⟩)) ∈ X.rel R
        rw [hfun]; exact htc }
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }⟩
  · intro h; ext a
    let v := (D.exists_mem_bag a).choose
    have hv := (D.exists_mem_bag a).choose_spec
    have ht : twBagTup har hDne hDle r₀ (toFun h) v = fun i ↦ h (twBagEnum hDne hDle v i) :=
      (eq_of_heq (StarCarrier.tuple.inj (twBagTup_spec har hDne hDle r₀ (toFun h) v)).2).symm
    change twBagTup har hDne hDle r₀ (toFun h) v ((twBagEquiv hDne hDle v).symm ⟨a, hv⟩) = h a
    rw [ht]
    dsimp only [twBagEnum]
    rw [(twBagEquiv hDne hDle v).apply_symm_apply]
  · intro f; ext x
    have hbag_val : ∀ (v : Fin n) (i : Fin ((twBagJ hDne hDle v).1 + 1)),
        (invFun f) (twBagEnum hDne hDle v i) = twBagTup har hDne hDle r₀ f v i := by
      intro v i
      change twBagTup har hDne hDle r₀ f (D.exists_mem_bag (twBagEnum hDne hDle v i)).choose
        ((twBagEquiv hDne hDle _).symm
          ⟨twBagEnum hDne hDle v i, (D.exists_mem_bag _).choose_spec⟩) =
        twBagTup har hDne hDle r₀ f v i
      rw [twBag_agree har hDne hDle r₀ f (twBagEnum hDne hDle v i) _ v
        (D.exists_mem_bag _).choose_spec (twBagEquiv hDne hDle v i).2]
      congr 1
      exact (twBagEquiv hDne hDle v).symm_apply_apply i
    cases x with
    | bagNode v =>
      change StarCarrier.tuple (twBagJ hDne hDle v)
        (fun i ↦ (invFun f) (twBagEnum hDne hDle v i)) = f (.bagNode v)
      rw [twBagTup_spec har hDne hDle r₀ f v]
      congr 1; funext i; exact hbag_val v i
    | edgeNode v hv hi =>
      have hm1 : (![.bagNode v, .edgeNode v hv hi] : Fin 2 → TWCarrier D r₀) ∈
          TQ.rel (.tupleProj (twBagJ hDne hDle v) (twEdgeJ hDle r₀ v hi)
            (twEdgeIdxV hDne hDle r₀ v hi)) :=
        (mem_twStarStruct har hDne hDle r₀).2
          (Or.inl ⟨v, hv, hi, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩)
      rcases (mem_starStructure_tupleProj X k _ _ _ _).1 (f.map_rel hm1) with ⟨t1, h10, h11⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
      have ht1 : t1 = twBagTup har hDne hDle r₀ f v :=
        (eq_of_heq (StarCarrier.tuple.inj
          ((twBagTup_spec har hDne hDle r₀ f v).symm.trans h10)).2).symm
      change StarCarrier.tuple (twEdgeJ hDle r₀ v hi)
          (fun i ↦ (invFun f) (twEdgeEnum hDle r₀ v hi i)) = f.toFun (.edgeNode v hv hi)
      rw [h11, ht1]; congr 1; funext s
      have h1 := hbag_val v (twEdgeIdxV hDne hDle r₀ v hi s)
      dsimp only [twBagEnum, twEdgeIdxV] at h1
      rw [(twBagEquiv hDne hDle v).apply_symm_apply] at h1
      exact h1
    | conSubNode c =>
      have hm1 : (![.bagNode (twConBag D c), .conSubNode c] : Fin 2 → TWCarrier D r₀) ∈
          TQ.rel (.tupleProj (twBagJ hDne hDle (twConBag D c)) (twConJ har c.rel)
            (twConIdxBag har hDne hDle c)) :=
        (mem_twStarStruct har hDne hDle r₀).2
          (Or.inr (Or.inr ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩))
      rcases (mem_starStructure_tupleProj X k _ _ _ _).1 (f.map_rel hm1) with ⟨t1, h10, h11⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
      have ht1 : t1 = twBagTup har hDne hDle r₀ f (twConBag D c) :=
        (eq_of_heq (StarCarrier.tuple.inj
          ((twBagTup_spec har hDne hDle r₀ f (twConBag D c)).symm.trans h10)).2).symm
      change StarCarrier.tuple (twConJ har c.rel)
          (fun i ↦ (invFun f) (c.tuple (twConIdxSelf har c.rel i))) = f.toFun (.conSubNode c)
      rw [h11, ht1]; congr 1; funext s
      have h1 := hbag_val (twConBag D c) (twConIdxBag har hDne hDle c s)
      dsimp only [twBagEnum, twConIdxBag, twConIdxSelf] at h1 ⊢
      rw [(twBagEquiv hDne hDle (twConBag D c)).apply_symm_apply] at h1
      exact h1
    | conNode c =>
      have hm1 : (![.bagNode (twConBag D c), .conSubNode c] : Fin 2 → TWCarrier D r₀) ∈
          TQ.rel (.tupleProj (twBagJ hDne hDle (twConBag D c)) (twConJ har c.rel)
            (twConIdxBag har hDne hDle c)) :=
        (mem_twStarStruct har hDne hDle r₀).2
          (Or.inr (Or.inr ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩))
      have hm2 : (![.conNode c, .conSubNode c] : Fin 2 → TWCarrier D r₀) ∈
          TQ.rel (.conProj c.rel (twConJ har c.rel) (twConIdxSelf har c.rel)) :=
        (mem_twStarStruct har hDne hDle r₀).2 ⟨c, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩
      rcases (mem_starStructure_tupleProj X k _ _ _ _).1 (f.map_rel hm1) with ⟨t1, h10, h11⟩
      rcases (mem_starStructure_conProj X k _ _ _ _).1 (f.map_rel hm2) with ⟨tc, htc, hc0, hc1⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      have ht1 : t1 = twBagTup har hDne hDle r₀ f (twConBag D c) :=
        (eq_of_heq (StarCarrier.tuple.inj
          ((twBagTup_spec har hDne hDle r₀ f (twConBag D c)).symm.trans h10)).2).symm
      have heqSub : t1 ∘ twConIdxBag har hDne hDle c = tc ∘ twConIdxSelf har c.rel :=
        eq_of_heq (StarCarrier.tuple.inj (h11.symm.trans hc1)).2
      change StarCarrier.constraint ⟨c.rel, fun i ↦ (invFun f) (c.tuple i), _⟩ =
        f.toFun (.conNode c)
      rw [hc0]; congr 1
      refine Constraint.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      let i' : Fin ((twConJ har c.rel).1 + 1) := (twConJ_succ har c.rel).symm ▸ i
      have hi' : twConIdxSelf har c.rel i' = i := hcast (twConJ_succ har c.rel) i
      have h1 := hbag_val (twConBag D c) (twConIdxBag har hDne hDle c i')
      dsimp only [twBagEnum, twConIdxBag] at h1
      rw [(twBagEquiv hDne hDle (twConBag D c)).apply_symm_apply] at h1
      have h2 := congrFun heqSub i'
      rw [ht1] at h2
      dsimp only [Function.comp_apply] at h2
      change (invFun f) (c.tuple i) = tc i
      rw [← hi', ← h2]; exact h1

/-- Claim 12 `(2) → (1)`: if `A_k^*` and `B_k^*` have the same homomorphism counts from all finite
`σ_k^*`-ftrees (where `∀ R, σ.arity R ≤ k` and `1 ≤ k`), then `A` and `B` have the same
homomorphism counts from all finite `σ`-structures of treewidth `< k`. -/
private theorem homCount_treewidth_of_starFTree {σ : RelSignature.{u}}
    {α β : Type} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hFT : ∀ (M : ℕ) (T : RelStructure (starSignature σ k) (Fin M)),
      IsFTree T → homCount T (starStructure A k) = homCount T (starStructure B k)) :
    ∀ (N : ℕ) (Q : RelStructure σ (Fin N)),
      HasTreewidthLt Q k → homCount Q A = homCount Q B := by
  classical
  intro N Q hTW
  by_cases hN : N = 0
  · subst hN
    have h1 : ∀ {γ : Type} (X : RelStructure σ γ), homCount Q X = 1 := fun X ↦ by
      rw [homCount_eq_card]
      refine (Nat.card_congr
        { toFun := fun _ ↦ Unit.unit
          invFun := fun _ ↦ ⟨fun i ↦ i.elim0, fun {R} {t} _ ↦ (t ⟨0, σ.arity_pos R⟩).elim0⟩
          left_inv := fun f ↦ by ext i; exact i.elim0
          right_inv := fun _ ↦ rfl }).trans Nat.card_unique
    rw [h1 A, h1 B]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    rcases hasTreewidthLt_iff.1 hTW with ⟨n, D₀, hD₀w⟩
    obtain ⟨D, _, hDne, hDle⟩ := exists_nonempty_bag_treeDecomp hNpos hk D₀ hD₀w
    obtain ⟨r₀, _⟩ := D.exists_mem_bag ⟨0, hNpos⟩
    obtain ⟨eA⟩ := twStarStruct_homEquiv har hDne hDle r₀ A
    obtain ⟨eB⟩ := twStarStruct_homEquiv har hDne hDle r₀ B
    rw [homCount_eq_card, Nat.card_congr eA, homCount_eq_card, Nat.card_congr eB,
      ← homCount_eq_card, ← homCount_eq_card]
    exact homCount_eq_of_isAcyclic hFT (twStarStruct har hDne hDle r₀)
      (isAcyclic_twStarStruct har hDne hDle r₀)

/-! ### 4. Claim 12 and Lemma 3 -/

/-- **Claim 12** (Butti–Dalmau, MFCS 2021, Appendix C): for `k ≥ 1` and a finite relational
signature `σ` whose relations all have arity at most `k`, two finite `σ`-structures `A` and `B`
have equal homomorphism counts from all finite `σ`-structures of treewidth `< k` if and only if
their star transforms `A_k^*` and `B_k^*` have equal homomorphism counts from all finite
`σ_k^*`-ftrees. -/
theorem claim_12 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    (A : RelStructure σ α) (B : RelStructure σ β) :
    (∀ (N : ℕ) (Q : RelStructure σ (Fin N)),
      HasTreewidthLt Q k → homCount Q A = homCount Q B) ↔
    (∀ (M : ℕ) (T : RelStructure (starSignature σ k) (Fin M)),
      IsFTree T → homCount T (starStructure A k) = homCount T (starStructure B k)) := by
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  let A' := A.reindex eA
  let B' := B.reindex eB
  have hQ : ∀ (N : ℕ) (Q : RelStructure σ (Fin N)),
      (homCount Q A = homCount Q B) ↔ (homCount Q A' = homCount Q B') := fun N Q ↦ by
    rw [homCount_congr_right Q (A.reindexIso eA), homCount_congr_right Q (B.reindexIso eB)]
  have hT : ∀ (M : ℕ) (T : RelStructure (starSignature σ k) (Fin M)),
      (homCount T (starStructure A k) = homCount T (starStructure B k)) ↔
      (homCount T (starStructure A' k) = homCount T (starStructure B' k)) := fun M T ↦ by
    rw [homCount_congr_right T (starStructureIso (A.reindexIso eA) k),
      homCount_congr_right T (starStructureIso (B.reindexIso eB) k)]
  constructor
  · intro hTW M T hFT
    exact (hT M T).2 (homCount_starFTree_of_treewidth hk har
      (fun N Q hQtw ↦ (hQ N Q).1 (hTW N Q hQtw)) M T hFT)
  · intro hFT N Q hQtw
    exact (hQ N Q).2 (homCount_treewidth_of_starFTree hk har
      (fun M T hTft ↦ (hT M T).1 (hFT M T hTft)) N Q hQtw)

/-- **Lemma 3** (Butti–Dalmau, MFCS 2021): for `k ≥ 1` and a finite relational signature `σ` whose
relations all have arity at most `k`, two finite `σ`-structures `A` and `B` are `k`-th level
fractionally isomorphic (`A ≡_k B`) if and only if they have the same homomorphism count from every
finite `σ`-structure of treewidth `< k`. -/
theorem lemma_3 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    (A : RelStructure σ α) (B : RelStructure σ β) :
    FracIsoK k A B ↔
      ∀ (N : ℕ) (Q : RelStructure σ (Fin N)),
        HasTreewidthLt Q k → homCount Q A = homCount Q B := by
  have h2 := (theorem_2 (starStructure A k) (starStructure B k)).out 1 4
  rw [fracIsoK_iff, h2, ← claim_12 hk har A B]

end Papers.lipics_mfcs_2021_27
