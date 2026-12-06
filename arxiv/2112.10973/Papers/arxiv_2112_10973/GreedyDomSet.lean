module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import Papers.arxiv_2112_10973.SparseDomSet
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3.1: Greedy Algorithms for Minimum Congestion Dominating Sets

Formalizes the greedy algorithm results of Section 3.3.1 (`main.tex:515-568`) of *Minimizing
Congestion for Balanced Dominators* (`arXiv:2112.10973`):

- Theorem `thm:dom-degree-unbounded` (`main.tex:537-549`): `\AlgDegree` does not approximate
  `MCDS` (`algDegree_bicliqueWithLeaves_gap`, `algDegree_does_not_approximate`).
- Theorem `thm:approx-ratio-greedy` (`main.tex:556-559`): `\AlgRatio` achieves the Chvátal
  harmonic guarantee `H(max_v |N^r[v]|)` for arbitrary tie-breaking
  (`algRatioTrace_approx_harmonic`) and for the deterministic
  `Cslib.Algorithms.Lean.SetCover.greedy` implementation (`algRatio_correct_and_harmonic`),
  yielding the `O(√(Δ^r))`-approximation bound (`algRatioTrace_approx_sqrt_pow`,
  `algRatio_approx_sqrt_pow`).
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph

section GreedyAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices not yet `r`-dominated by `D`. -/
noncomputable def uncoveredVerts (G : SimpleGraph V) (r : ℕ) (D : Finset V) : Finset V :=
  Finset.univ \ D.biUnion (closedBall G r)

/-- Membership in `uncoveredVerts G r D`. -/
@[simp]
theorem mem_uncoveredVerts {G : SimpleGraph V} {r : ℕ} {D : Finset V} {w : V} :
    w ∈ uncoveredVerts G r D ↔ ∀ u ∈ D, w ∉ closedBall G r u := by
  simp [uncoveredVerts]

/-- `uncoveredVerts G r D = ∅` iff `D` is an `r`-dominating set. -/
theorem uncoveredVerts_eq_empty_iff {G : SimpleGraph V} {r : ℕ} {D : Finset V} :
    uncoveredVerts G r D = ∅ ↔ IsRDominatingSet G r D := by
  rw [Finset.eq_empty_iff_forall_notMem, isRDominatingSet_iff]
  constructor
  · intro h v
    have hv := h v
    rw [mem_uncoveredVerts] at hv
    push Not at hv
    obtain ⟨u, huD, hvu⟩ := hv
    exact ⟨u, huD, mem_closedBall_comm.mp hvu⟩
  · intro h v hv
    rw [mem_uncoveredVerts] at hv
    obtain ⟨u, huD, huv⟩ := h v
    exact hv u huD (mem_closedBall_comm.mp huv)

/-- Execution trace of `\AlgDegree` with arbitrary tie-breaking (`main.tex:517-528`):
starting from `D = ∅`, while `uncoveredVerts G r D` is nonempty, append a vertex `v` maximizing
`|N^r[v] ∩ uncoveredVerts G r D|`, stopping once `D` is `r`-dominating. -/
inductive IsAlgDegreeTraceFrom (G : SimpleGraph V) (r : ℕ) : Finset V → List V → Prop
  | done {D : Finset V} (hD : IsRDominatingSet G r D) : IsAlgDegreeTraceFrom G r D []
  | step {D : Finset V} {v : V} {rest : List V}
      (hne : (uncoveredVerts G r D).Nonempty)
      (hmax : ∀ w : V, (closedBall G r w ∩ uncoveredVerts G r D).card ≤
        (closedBall G r v ∩ uncoveredVerts G r D).card)
      (hrest : IsAlgDegreeTraceFrom G r (insert v D) rest) :
      IsAlgDegreeTraceFrom G r D (v :: rest)

/-- `seq` is a valid execution trace of `\AlgDegree` on `(G, r)`. -/
def IsAlgDegreeTrace (G : SimpleGraph V) (r : ℕ) (seq : List V) : Prop :=
  IsAlgDegreeTraceFrom G r ∅ seq

/-- Characterization of `IsAlgDegreeTrace` in terms of `IsAlgDegreeTraceFrom`. -/
theorem isAlgDegreeTrace_iff {G : SimpleGraph V} {r : ℕ} {seq : List V} :
    IsAlgDegreeTrace G r seq ↔ IsAlgDegreeTraceFrom G r ∅ seq := Iff.rfl

/-- The output of any `IsAlgDegreeTrace` is an `r`-dominating set. -/
theorem IsAlgDegreeTraceFrom.isRDominatingSet {G : SimpleGraph V} {r : ℕ} {D : Finset V}
    {seq : List V} (h : IsAlgDegreeTraceFrom G r D seq) :
    IsRDominatingSet G r (D ∪ seq.toFinset) := by
  induction h with
  | done hD => simpa using hD
  | @step D v rest _ _ _ ih =>
    have hEq : insert v D ∪ rest.toFinset = D ∪ (v :: rest).toFinset := by
      ext x; simp
    rwa [← hEq]

/-- The `4k`-vertex biclique-with-leaves graph `G_k` from the proof of
Theorem `thm:dom-degree-unbounded` (`main.tex:542-548`):
- `(false, false, i)` is `a_i ∈ A`,
- `(false, true, i)` is `b_i ∈ B`,
- `(true, false, i)` is the leaf `x_{a_i}` attached to `a_i`,
- `(true, true, i)` is the leaf `x_{b_i}` attached to `b_i`. -/
def bicliqueWithLeaves (k : ℕ) : SimpleGraph (Bool × Bool × Fin k) where
  Adj u v :=
    (u.1 = false ∧ v.1 = false ∧ u.2.1 ≠ v.2.1) ∨
    (u.1 ≠ v.1 ∧ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨-, -, h3⟩ | ⟨h1, -⟩
    · exact h3 rfl
    · exact h1 rfl⟩

/-- Core set `A ∪ B` in `bicliqueWithLeaves k`. -/
private def bicliqueCore (k : ℕ) : Finset (Bool × Bool × Fin k) :=
  Finset.univ.filter fun u ↦ u.1 = false

/-- Leaf set `{x_v | v ∈ A ∪ B}` in `bicliqueWithLeaves k`. -/
private def bicliqueLeaves (k : ℕ) : Finset (Bool × Bool × Fin k) :=
  Finset.univ.filter fun u ↦ u.1 = true

/-- In `bicliqueWithLeaves k`, `bicliqueLeaves k` is a `1`-perfect code. -/
private theorem bicliqueLeaves_isRPerfectCode (k : ℕ) :
    IsRPerfectCode (bicliqueWithLeaves k) 1 (bicliqueLeaves k) := by
  rw [isRPerfectCode_iff]
  intro v
  rw [rCongestion_eq_card_inter]
  have hsing : closedBall (bicliqueWithLeaves k) 1 v ∩ bicliqueLeaves k = {(true, v.2)} := by
    ext u
    rw [Finset.mem_inter, mem_closedBall_one_iff, Finset.mem_singleton]
    simp only [bicliqueLeaves, Finset.mem_filter, Finset.mem_univ, true_and, bicliqueWithLeaves]
    constructor
    · rintro ⟨rfl | (⟨-, hu0, -⟩ | ⟨-, heq⟩), hu1⟩
      · exact Prod.ext hu1 rfl
      · rw [hu1] at hu0; cases hu0
      · exact Prod.ext hu1 heq.symm
    · rintro rfl
      refine ⟨?_, rfl⟩
      cases hv : v.1
      · exact Or.inr (Or.inr ⟨by simp, rfl⟩)
      · exact Or.inl (Prod.ext hv.symm rfl)
  rw [hsing, Finset.card_singleton]

/-- Closed `1`-neighborhood size of every core vertex in `bicliqueWithLeaves k` is `k + 2`. -/
private theorem card_closedBall_bicliqueCore {k : ℕ} {v : Bool × Bool × Fin k}
    (hv : v.1 = false) :
    (closedBall (bicliqueWithLeaves k) 1 v).card = k + 2 := by
  have hEq : closedBall (bicliqueWithLeaves k) 1 v =
      insert v (insert (true, v.2)
        (Finset.univ.filter fun u : Bool × Bool × Fin k ↦ u.1 = false ∧ u.2.1 ≠ v.2.1)) := by
    ext u
    simp only [mem_closedBall_one_iff, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, bicliqueWithLeaves]
    constructor
    · rintro (rfl | ⟨-, hu0, hne⟩ | ⟨hne, heq⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hu0, hne.symm⟩)
      · right; left
        cases hu : u.1
        · exact absurd (hv.trans hu.symm) hne
        · exact Prod.ext hu heq.symm
    · rintro (rfl | rfl | ⟨hu0, hne⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨by simp [hv], rfl⟩)
      · exact Or.inr (Or.inl ⟨hv, hu0, hne.symm⟩)
  rw [hEq]
  have hnot1 : v ∉ insert (true, v.2)
      (Finset.univ.filter fun u : Bool × Bool × Fin k ↦ u.1 = false ∧ u.2.1 ≠ v.2.1) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨fun h ↦ by have := congrArg Prod.fst h; simp [hv] at this, fun h ↦ h.2 rfl⟩
  have hnot2 : (true, v.2) ∉
      (Finset.univ.filter fun u : Bool × Bool × Fin k ↦ u.1 = false ∧ u.2.1 ≠ v.2.1) := by
    simp
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
  have hcard : (Finset.univ.filter fun u : Bool × Bool × Fin k ↦
      u.1 = false ∧ u.2.1 ≠ v.2.1).card = k := by
    have hbij : (Finset.univ.filter fun u : Bool × Bool × Fin k ↦
        u.1 = false ∧ u.2.1 ≠ v.2.1) =
        Finset.univ.image fun j : Fin k ↦ (false, !v.2.1, j) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hu1, hu2⟩
        refine ⟨u.2.2, Prod.ext hu1.symm (Prod.ext ?_ rfl)⟩
        cases hv2 : v.2.1 <;> cases hu2' : u.2.1 <;> simp_all
      · rintro ⟨j, rfl⟩
        exact ⟨rfl, by cases v.2.1 <;> simp⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Closed `1`-neighborhood of a leaf `(true, side, i)` in `bicliqueWithLeaves k` has size `2`. -/
private theorem closedBall_bicliqueLeaf {k : ℕ} (side : Bool) (i : Fin k) :
    closedBall (bicliqueWithLeaves k) 1 (true, side, i) =
      {(true, side, i), (false, side, i)} := by
  ext u
  simp only [mem_closedBall_one_iff, Finset.mem_insert, Finset.mem_singleton, bicliqueWithLeaves]
  constructor
  · rintro (rfl | ⟨h0, -, -⟩ | ⟨hne, heq⟩)
    · exact Or.inl rfl
    · cases h0
    · right
      cases hu : u.1
      · exact Prod.ext hu heq.symm
      · exact absurd hu.symm hne
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨by simp, rfl⟩)

/-- **Theorem `thm:dom-degree-unbounded`** (`main.tex:537-549`):
for every `k ≥ 2`, `\AlgDegree` admits a valid execution on the `4k`-vertex graph
`bicliqueWithLeaves k` whose output `D` satisfies
`avgRCongestion (bicliqueWithLeaves k) 1 D = (4k) / 8 + 1` while `mac (bicliqueWithLeaves k) 1 = 1`.
-/
theorem algDegree_bicliqueWithLeaves_gap {k : ℕ} (hk : 2 ≤ k) :
    ∃ seq : List (Bool × Bool × Fin k),
      IsAlgDegreeTrace (bicliqueWithLeaves k) 1 seq ∧
      avgRCongestion (bicliqueWithLeaves k) 1 seq.toFinset =
        (Fintype.card (Bool × Bool × Fin k) : ℝ) / 8 + 1 ∧
      mac (bicliqueWithLeaves k) 1 = 1 := by
  let G := bicliqueWithLeaves k
  have hkpos : 0 < k := by omega
  let i0 : Fin k := ⟨0, hkpos⟩
  let u0 : Bool × Bool × Fin k := (false, false, i0)
  let v0 : Bool × Bool × Fin k := (false, true, i0)
  let restCore : List (Bool × Bool × Fin k) :=
    ((bicliqueCore k).erase v0).erase u0 |>.toList
  let seq := u0 :: v0 :: restCore
  have hseq_finset : seq.toFinset = bicliqueCore k := by
    ext x
    simp only [seq, restCore, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
      Finset.mem_toList, Finset.mem_erase, bicliqueCore, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | ⟨-, -, hx⟩)
      · rfl
      · rfl
      · exact hx
    · intro hx
      by_cases h1 : x = u0
      · exact Or.inl h1
      · by_cases h2 : x = v0
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2, hx⟩)
  have htail : ∀ (L : List (Bool × Bool × Fin k)) (D : Finset (Bool × Bool × Fin k)),
      u0 ∈ D → v0 ∈ D → D ⊆ bicliqueCore k →
      (∀ x ∈ L, x ∈ bicliqueCore k ∧ x ∉ D) →
      L.Nodup →
      D ∪ L.toFinset = bicliqueCore k →
      IsAlgDegreeTraceFrom G 1 D L := by
    intro L
    induction L with
    | nil =>
      intro D _ _ _ _ _ hEq
      have hDc : D = bicliqueCore k := by simpa using hEq
      subst hDc
      refine IsAlgDegreeTraceFrom.done ?_
      rw [isRDominatingSet_iff]
      intro w
      refine ⟨(false, w.2), by simp [bicliqueCore], ?_⟩
      rw [mem_closedBall_one_iff]
      cases hw : w.1
      · exact Or.inl (Prod.ext hw.symm rfl)
      · exact Or.inr (Or.inr ⟨by simp [hw], rfl⟩)
    | cons a tl ih =>
      intro D hu0 hv0 hDsub hLmem hLnodup hEq
      have ha_core : a ∈ bicliqueCore k := (hLmem a List.mem_cons_self).1
      have ha_notD : a ∉ D := (hLmem a List.mem_cons_self).2
      have ha0 : a.1 = false := (Finset.mem_filter.mp ha_core).2
      have huncov_char : ∀ x : Bool × Bool × Fin k,
          x ∈ uncoveredVerts G 1 D ↔ x.1 = true ∧ (false, x.2) ∉ D := by
        intro x
        rw [mem_uncoveredVerts]
        constructor
        · intro hx
          have hx1 : x.1 = true := by
            cases hx1' : x.1
            · cases hx2' : x.2.1
              · exfalso
                apply hx v0 hv0
                rw [mem_closedBall_one_iff]
                exact Or.inr (Or.inl ⟨rfl, hx1', by simp [v0, hx2']⟩)
              · exfalso
                apply hx u0 hu0
                rw [mem_closedBall_one_iff]
                exact Or.inr (Or.inl ⟨rfl, hx1', by simp [u0, hx2']⟩)
            · rfl
          refine ⟨hx1, fun h0D ↦ hx (false, x.2) h0D ?_⟩
          rw [mem_closedBall_one_iff]
          exact Or.inr (Or.inr ⟨by simp [hx1], rfl⟩)
        · rintro ⟨hx1, h0notD⟩ y hyD hyx
          have hy0 : y.1 = false := (Finset.mem_filter.mp (hDsub hyD)).2
          rw [mem_closedBall_one_iff] at hyx
          rcases hyx with rfl | ⟨-, h1, -⟩ | ⟨-, heq⟩
          · rw [hx1] at hy0; cases hy0
          · rw [hx1] at h1; cases h1
          · have hyeq : (false, x.2) = y := Prod.ext hy0.symm heq.symm
            exact h0notD (hyeq ▸ hyD)
      have ha_leaf_uncov : (true, a.2) ∈ uncoveredVerts G 1 D := by
        rw [huncov_char]
        have haeq : (false, a.2) = a := Prod.ext ha0.symm rfl
        exact ⟨rfl, haeq ▸ ha_notD⟩
      have hne : (uncoveredVerts G 1 D).Nonempty := ⟨(true, a.2), ha_leaf_uncov⟩
      have hcov_a : 1 ≤ (closedBall G 1 a ∩ uncoveredVerts G 1 D).card := by
        refine Finset.card_pos.mpr ⟨(true, a.2), Finset.mem_inter.mpr ⟨?_, ha_leaf_uncov⟩⟩
        rw [mem_closedBall_one_iff]
        exact Or.inr (Or.inr ⟨by simp [ha0], rfl⟩)
      have hcov_le_one : ∀ w : Bool × Bool × Fin k,
          (closedBall G 1 w ∩ uncoveredVerts G 1 D).card ≤ 1 := by
        intro w
        have hsub : closedBall G 1 w ∩ uncoveredVerts G 1 D ⊆ {(true, w.2)} := by
          intro x hx
          rw [Finset.mem_inter, mem_closedBall_one_iff, huncov_char] at hx
          rw [Finset.mem_singleton]
          rcases hx.1 with rfl | ⟨-, hx0, -⟩ | ⟨-, heq⟩
          · exact Prod.ext hx.2.1 rfl
          · rw [hx.2.1] at hx0; cases hx0
          · exact Prod.ext hx.2.1 heq.symm
        exact (Finset.card_le_card hsub).trans (by simp)
      refine IsAlgDegreeTraceFrom.step hne (fun w ↦ (hcov_le_one w).trans hcov_a) ?_
      rw [List.nodup_cons] at hLnodup
      refine ih (insert a D) (Finset.mem_insert_of_mem hu0) (Finset.mem_insert_of_mem hv0)
        (Finset.insert_subset ha_core hDsub) (fun x hx ↦ ?_) hLnodup.2 ?_
      · refine ⟨(hLmem x (List.mem_cons_of_mem a hx)).1, ?_⟩
        intro hxins
        rcases Finset.mem_insert.mp hxins with rfl | hxD
        · exact hLnodup.1 hx
        · exact (hLmem x (List.mem_cons_of_mem a hx)).2 hxD
      · rw [← hEq]
        ext x
        simp
  have hstep1_max : ∀ w : Bool × Bool × Fin k,
      (closedBall G 1 w ∩ uncoveredVerts G 1 ∅).card ≤
      (closedBall G 1 u0 ∩ uncoveredVerts G 1 ∅).card := by
    intro w
    have hU : uncoveredVerts G 1 ∅ = Finset.univ := by simp [uncoveredVerts]
    rw [hU, Finset.inter_univ, Finset.inter_univ, card_closedBall_bicliqueCore (v := u0) rfl]
    cases hw : w.1
    · rw [card_closedBall_bicliqueCore hw]
    · have hweq : w = (true, w.2.1, w.2.2) := Prod.ext hw rfl
      rw [hweq, closedBall_bicliqueLeaf]
      exact Finset.card_le_two.trans (by omega)
  have hstep2_max : ∀ w : Bool × Bool × Fin k,
      (closedBall G 1 w ∩ uncoveredVerts G 1 {u0}).card ≤
      (closedBall G 1 v0 ∩ uncoveredVerts G 1 {u0}).card := by
    have hv0_card : (closedBall G 1 v0 ∩ uncoveredVerts G 1 {u0}).card = k := by
      have hset : closedBall G 1 v0 ∩ uncoveredVerts G 1 {u0} =
          insert (true, true, i0)
            (Finset.univ.filter fun x : Bool × Bool × Fin k ↦
              x.1 = false ∧ x.2.1 = false ∧ x.2.2 ≠ i0) := by
        ext x
        rcases x with ⟨b1, b2, j⟩
        simp only [Finset.mem_inter, mem_closedBall_one_iff, mem_uncoveredVerts,
          Finset.mem_singleton, forall_eq, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and, G, bicliqueWithLeaves, u0, v0]
        cases b1 <;> cases b2 <;> simp [Prod.mk.injEq, eq_comm]
      rw [hset, Finset.card_insert_of_notMem (by simp)]
      have hfilt : (Finset.univ.filter fun x : Bool × Bool × Fin k ↦
          x.1 = false ∧ x.2.1 = false ∧ x.2.2 ≠ i0).card = k - 1 := by
        have hbij : (Finset.univ.filter fun x : Bool × Bool × Fin k ↦
            x.1 = false ∧ x.2.1 = false ∧ x.2.2 ≠ i0) =
            (Finset.univ.erase i0).image fun j : Fin k ↦ (false, false, j) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_erase, and_true]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨x.2.2, h3, Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨rfl, rfl, hj⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hv0_card]
    intro w
    cases hw0 : w.1
    · cases hs0 : w.2.1
      · have hsub : closedBall G 1 w ∩ uncoveredVerts G 1 {u0} ⊆ {w, (true, w.2)} := by
          intro x hx
          rw [Finset.mem_inter, mem_closedBall_one_iff, mem_uncoveredVerts] at hx
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hx.1 with rfl | ⟨-, hx0, hne⟩ | ⟨hne, heq⟩
          · exact Or.inl rfl
          · exfalso
            apply hx.2 u0 (Finset.mem_singleton_self u0)
            rw [mem_closedBall_one_iff]
            exact Or.inr (Or.inl ⟨rfl, hx0, by simp [u0, ← hs0, hne]⟩)
          · right
            have hx1 : x.1 = true := by cases h : x.1 <;> simp_all
            exact Prod.ext hx1 heq.symm
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans hk)
      · have hsub : closedBall G 1 w ∩ uncoveredVerts G 1 {u0} ⊆
            ((closedBall G 1 w).erase w).erase u0 := by
          intro x hx
          rw [Finset.mem_inter, mem_uncoveredVerts] at hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx.1⟩⟩
          · rintro rfl
            exact hx.2 u0 (Finset.mem_singleton_self u0) (self_mem_closedBall G 1 u0)
          · rintro rfl
            apply hx.2 u0 (Finset.mem_singleton_self u0)
            rw [mem_closedBall_one_iff]
            exact Or.inr (Or.inl ⟨rfl, hw0, by simp [u0, hs0]⟩)
        have hwu : w ≠ u0 := fun h ↦ by
          have := congrArg (fun p : Bool × Bool × Fin k ↦ p.2.1) h
          simp [u0, hs0] at this
        have hu0_mem : u0 ∈ (closedBall G 1 w).erase w := by
          refine Finset.mem_erase.mpr ⟨hwu.symm, mem_closedBall_one_iff.mpr ?_⟩
          exact Or.inr (Or.inl ⟨hw0, rfl, by simp [u0, hs0]⟩)
        calc (closedBall G 1 w ∩ uncoveredVerts G 1 {u0}).card
            ≤ (((closedBall G 1 w).erase w).erase u0).card := Finset.card_le_card hsub
          _ = (closedBall G 1 w).card - 2 := by
              rw [Finset.card_erase_of_mem hu0_mem,
                Finset.card_erase_of_mem (self_mem_closedBall G 1 w)]
              omega
          _ = k := by rw [card_closedBall_bicliqueCore hw0]; omega
    · have hweq : w = (true, w.2.1, w.2.2) := Prod.ext hw0 rfl
      rw [hweq]
      calc (closedBall G 1 (true, w.2.1, w.2.2) ∩ uncoveredVerts G 1 {u0}).card
          ≤ (closedBall G 1 (true, w.2.1, w.2.2)).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ ≤ 2 := by rw [closedBall_bicliqueLeaf]; exact Finset.card_le_two
        _ ≤ k := hk
  have htrace : IsAlgDegreeTrace G 1 seq := by
    refine IsAlgDegreeTraceFrom.step ⟨u0, by simp [uncoveredVerts]⟩ hstep1_max ?_
    have hne2 : (uncoveredVerts G 1 {u0}).Nonempty := by
      refine ⟨(true, true, i0), ?_⟩
      simp only [mem_uncoveredVerts, Finset.mem_singleton, forall_eq, mem_closedBall_one_iff,
        G, bicliqueWithLeaves, u0]
      simp [Prod.mk.injEq]
    refine IsAlgDegreeTraceFrom.step hne2 hstep2_max ?_
    refine htail restCore {v0, u0} (by simp) (by simp)
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [bicliqueCore, u0, v0])
      (fun x hx ↦ ?_) (Finset.nodup_toList _) ?_
    · simp only [restCore, Finset.mem_toList, Finset.mem_erase] at hx
      exact ⟨hx.2.2, by simp [hx.1, hx.2.1]⟩
    · ext x
      simp only [restCore, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset, Finset.mem_toList, Finset.mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨-, -, hx⟩)
        · simp [bicliqueCore, v0]
        · simp [bicliqueCore, u0]
        · exact hx
      · intro hx
        by_cases h1 : x = u0
        · exact Or.inl (Or.inr h1)
        · by_cases h2 : x = v0
          · exact Or.inl (Or.inl h2)
          · exact Or.inr ⟨h1, h2, hx⟩
  refine ⟨seq, htrace, ?_, ?_⟩
  · rw [hseq_finset, avgRCongestion_eq_sum_closedBall]
    have hcardV : Fintype.card (Bool × Bool × Fin k) = 4 * k := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have hcardCore : (bicliqueCore k).card = 2 * k := by
      have hbij : bicliqueCore k =
          Finset.univ.image fun p : Bool × Fin k ↦ (false, p) := by
        ext x
        simp only [bicliqueCore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨x.2, Prod.ext hx.symm rfl⟩
        · rintro ⟨p, rfl⟩; rfl
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hsum : ∑ u ∈ bicliqueCore k, ((closedBall G 1 u).card : ℝ) =
        (2 * k : ℝ) * (k + 2 : ℝ) := by
      calc ∑ u ∈ bicliqueCore k, ((closedBall G 1 u).card : ℝ)
          = ∑ _u ∈ bicliqueCore k, ((k + 2 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [card_closedBall_bicliqueCore (Finset.mem_filter.mp hu).2]
        _ = ((bicliqueCore k).card : ℝ) * (k + 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        _ = (2 * k : ℝ) * (k + 2 : ℝ) := by rw [hcardCore]; push_cast; rfl
    rw [hsum, hcardV]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk_ne]
    ring
  · have : Nonempty (Bool × Bool × Fin k) := ⟨u0⟩
    exact (exists_isRPerfectCode_iff_mac_eq_one G 1).mp ⟨bicliqueLeaves k,
      bicliqueLeaves_isRPerfectCode k⟩

/-- **Theorem `thm:dom-degree-unbounded`** (`main.tex:537-549`):
`\AlgDegree` has unbounded approximation ratio for `MCDS` (for every constant `C`, there exists a
graph and a valid `\AlgDegree` trace whose output has average congestion exceeding `C * mac`). -/
theorem algDegree_does_not_approximate (C : ℝ) :
    ∃ (k : ℕ) (seq : List (Bool × Bool × Fin k)),
      IsAlgDegreeTrace (bicliqueWithLeaves k) 1 seq ∧
      C * mac (bicliqueWithLeaves k) 1 <
        avgRCongestion (bicliqueWithLeaves k) 1 seq.toFinset := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let k := max 2 (2 * m)
  obtain ⟨seq, htrace, havg, hmac⟩ := algDegree_bicliqueWithLeaves_gap (k := k) (le_max_left 2 _)
  refine ⟨k, seq, htrace, ?_⟩
  rw [hmac, mul_one, havg]
  have hcard : (Fintype.card (Bool × Bool × Fin k) : ℝ) = 4 * (k : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  have hkm : (2 * m : ℝ) ≤ k := by exact_mod_cast le_max_right 2 (2 * m)
  rw [hcard]
  linarith

/-- Execution trace of `\AlgRatio` with arbitrary tie-breaking (`main.tex:523-528`):
while `uncoveredVerts G r D` is nonempty, append a vertex `v` maximizing
`|N^r[v] ∩ uncoveredVerts G r D| / |N^r[v]|`. -/
inductive IsAlgRatioTraceFrom (G : SimpleGraph V) (r : ℕ) : Finset V → List V → Prop
  | done {D : Finset V} (hD : IsRDominatingSet G r D) : IsAlgRatioTraceFrom G r D []
  | step {D : Finset V} {v : V} {rest : List V}
      (hne : (uncoveredVerts G r D).Nonempty)
      (hmax : ∀ w : V,
        ((closedBall G r w ∩ uncoveredVerts G r D).card : ℝ) / ((closedBall G r w).card : ℝ) ≤
        ((closedBall G r v ∩ uncoveredVerts G r D).card : ℝ) / ((closedBall G r v).card : ℝ))
      (hrest : IsAlgRatioTraceFrom G r (insert v D) rest) :
      IsAlgRatioTraceFrom G r D (v :: rest)

/-- `seq` is a valid execution trace of `\AlgRatio` on `(G, r)`. -/
def IsAlgRatioTrace (G : SimpleGraph V) (r : ℕ) (seq : List V) : Prop :=
  IsAlgRatioTraceFrom G r ∅ seq

/-- Characterization of `IsAlgRatioTrace` in terms of `IsAlgRatioTraceFrom`. -/
theorem isAlgRatioTrace_iff {G : SimpleGraph V} {r : ℕ} {seq : List V} :
    IsAlgRatioTrace G r seq ↔ IsAlgRatioTraceFrom G r ∅ seq := Iff.rfl

/-- Every `IsAlgRatioTrace` outputs an `r`-dominating set. -/
theorem IsAlgRatioTraceFrom.isRDominatingSet {G : SimpleGraph V} {r : ℕ} {D : Finset V}
    {seq : List V} (h : IsAlgRatioTraceFrom G r D seq) :
    IsRDominatingSet G r (D ∪ seq.toFinset) := by
  induction h with
  | done hD => simpa using hD
  | @step D v rest _ _ _ ih =>
    have hEq : insert v D ∪ rest.toFinset = D ∪ (v :: rest).toFinset := by
      ext x; simp
    rwa [← hEq]

/-- Deterministic `\AlgRatio` implemented directly via `Cslib.Algorithms.Lean.SetCover.greedy`
with sets `S v = closedBall G r v` and weights `w v = |closedBall G r v|`. -/
noncomputable def algRatio (G : SimpleGraph V) (r : ℕ) (order : List V) : List V :=
  Cslib.Algorithms.Lean.SetCover.greedy (closedBall G r)
    (fun v ↦ ((closedBall G r v).card : ℝ)) order Finset.univ

/-- Maximum closed `r`-neighborhood size `max_{v ∈ V} |N^r[v]|`. -/
noncomputable def maxBallCard (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Finset.univ.sup fun v ↦ (closedBall G r v).card

/-- Chvátal charging lemma for any valid `IsAlgRatioTraceFrom` (arbitrary tie-breaking). -/
private theorem sum_algRatioTraceFrom_le_harmonic {G : SimpleGraph V} {r : ℕ} {D : Finset V}
    {seq : List V} (htrace : IsAlgRatioTraceFrom G r D seq) {C : Finset V}
    (hC : IsRDominatingSet G r C) :
    (seq.map fun v ↦ ((closedBall G r v).card : ℝ)).sum ≤
      ∑ u ∈ C, ((closedBall G r u).card : ℝ) *
        (harmonic (closedBall G r u ∩ uncoveredVerts G r D).card : ℝ) := by
  induction htrace with
  | done _ =>
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (harmonic_nonneg _))
  | @step D v rest hne hmax _ ih =>
    rw [List.map_cons, List.sum_cons]
    set R := uncoveredVerts G r D with hR
    set A := closedBall G r v ∩ R with hA
    have hA_ne : A.Nonempty := by
      obtain ⟨x, hxR⟩ := hne
      have hx_pos : (0 : ℝ) < ((closedBall G r x ∩ R).card : ℝ) / ((closedBall G r x).card : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨x, Finset.mem_inter.mpr ⟨self_mem_closedBall G r x, hxR⟩⟩))
          (Nat.cast_pos.mpr (card_closedBall_pos G r x))
      have hv_pos : (0 : ℝ) < (A.card : ℝ) / ((closedBall G r v).card : ℝ) :=
        hx_pos.trans_le (hmax x)
      have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by
        have hbv : (0 : ℝ) < (closedBall G r v).card :=
          Nat.cast_pos.mpr (card_closedBall_pos G r v)
        exact (div_pos_iff_of_pos_right hbv).mp hv_pos
      exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
    set ρ : ℝ := ((closedBall G r v).card : ℝ) / (A.card : ℝ) with hρ
    have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
    have hρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hApos.le
    have hmin : ∀ u : V, (closedBall G r u ∩ R).Nonempty →
        ρ ≤ ((closedBall G r u).card : ℝ) / ((closedBall G r u ∩ R).card : ℝ) := by
      intro u hu_ne
      have h1 := hmax u
      have hbu : (0 : ℝ) < (closedBall G r u).card :=
        Nat.cast_pos.mpr (card_closedBall_pos G r u)
      have hbv : (0 : ℝ) < (closedBall G r v).card :=
        Nat.cast_pos.mpr (card_closedBall_pos G r v)
      have huA : (0 : ℝ) < (closedBall G r u ∩ R).card := Nat.cast_pos.mpr hu_ne.card_pos
      rw [div_le_div_iff₀ hbu hbv] at h1
      rw [hρ, div_le_div_iff₀ hApos huA]
      linarith
    have hR' : uncoveredVerts G r (insert v D) = R \ closedBall G r v := by
      ext w
      simp [uncoveredVerts, R, and_comm]
    have hcovA : ∀ a ∈ A, (1 : ℝ) ≤ ∑ u ∈ C with a ∈ closedBall G r u, (1 : ℝ) := by
      intro a _
      obtain ⟨u, huC, hua⟩ := isRDominatingSet_iff.mp hC a
      have hpos : 0 < (C.filter fun u ↦ a ∈ closedBall G r u).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, mem_closedBall_comm.mp hua⟩⟩
      simpa using (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos))
    have hwi : ((closedBall G r v).card : ℝ) ≤
        ∑ u ∈ C, ρ * ((closedBall G r u ∩ A).card : ℝ) := by
      have hcount : ∑ u ∈ C, ((closedBall G r u ∩ A).card : ℝ) =
          ∑ a ∈ A, ∑ u ∈ C with a ∈ closedBall G r u, (1 : ℝ) := by
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      have hA1 : (A.card : ℝ) ≤ ∑ a ∈ A, ∑ u ∈ C with a ∈ closedBall G r u, (1 : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        exact Finset.sum_le_sum hcovA
      calc ((closedBall G r v).card : ℝ) = ρ * A.card := by
            rw [hρ, div_mul_cancel₀ _ hApos.ne']
        _ ≤ ρ * ∑ u ∈ C, ((closedBall G r u ∩ A).card : ℝ) := by
            rw [hcount]
            exact mul_le_mul_of_nonneg_left hA1 hρ0
        _ = ∑ u ∈ C, ρ * ((closedBall G r u ∩ A).card : ℝ) := Finset.mul_sum _ _ _
    have hstep : ∀ u ∈ C, ρ * ((closedBall G r u ∩ A).card : ℝ) ≤
        ((closedBall G r u).card : ℝ) * (harmonic (closedBall G r u ∩ R).card : ℝ) -
        ((closedBall G r u).card : ℝ) *
          (harmonic (closedBall G r u ∩ (R \ closedBall G r v)).card : ℝ) := by
      intro u _
      have hsplit : (closedBall G r u ∩ R).card =
          (closedBall G r u ∩ (R \ closedBall G r v)).card + (closedBall G r u ∩ A).card := by
        simpa only [Finset.inter_sdiff_assoc, Finset.inter_assoc,
          Finset.inter_comm R (closedBall G r v)] using
          (Finset.card_sdiff_add_card_inter (closedBall G r u ∩ R) (closedBall G r v)).symm
      rcases (closedBall G r u ∩ A).eq_empty_or_nonempty with huA | huA
      · simp [hsplit, huA]
      set a := (closedBall G r u ∩ R).card with ha
      set b := (closedBall G r u ∩ (R \ closedBall G r v)).card with hb
      have huR : (closedBall G r u ∩ R).Nonempty :=
        huA.mono (Finset.inter_subset_inter_left Finset.inter_subset_right)
      have hρu : ρ ≤ ((closedBall G r u).card : ℝ) / (a : ℝ) := hmin u huR
      have hH : ((a : ℝ) - b) / a ≤ (harmonic a : ℝ) - (harmonic b : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr
          (sub_div_le_harmonic_sub (a := a) (b := b) (by omega))
      have hc : ((closedBall G r u ∩ A).card : ℝ) = (a : ℝ) - b := by
        rw [hsplit]; push_cast; ring
      have hab : (0 : ℝ) ≤ (a : ℝ) - b := hc ▸ Nat.cast_nonneg _
      rw [hc, ← mul_sub]
      calc ρ * ((a : ℝ) - b) ≤ (((closedBall G r u).card : ℝ) / (a : ℝ)) * ((a : ℝ) - b) :=
            mul_le_mul_of_nonneg_right hρu hab
        _ = ((closedBall G r u).card : ℝ) * (((a : ℝ) - b) / (a : ℝ)) := by ring
        _ ≤ ((closedBall G r u).card : ℝ) * ((harmonic a : ℝ) - (harmonic b : ℝ)) :=
            mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    rw [hR'] at ih
    calc ((closedBall G r v).card : ℝ) +
          (rest.map fun u ↦ ((closedBall G r u).card : ℝ)).sum
        ≤ ∑ u ∈ C, ρ * ((closedBall G r u ∩ A).card : ℝ) +
            ∑ u ∈ C, ((closedBall G r u).card : ℝ) *
              (harmonic (closedBall G r u ∩ (R \ closedBall G r v)).card : ℝ) :=
          add_le_add hwi ih
      _ ≤ ∑ u ∈ C, (((closedBall G r u).card : ℝ) * (harmonic (closedBall G r u ∩ R).card : ℝ) -
            ((closedBall G r u).card : ℝ) *
              (harmonic (closedBall G r u ∩ (R \ closedBall G r v)).card : ℝ)) +
            ∑ u ∈ C, ((closedBall G r u).card : ℝ) *
              (harmonic (closedBall G r u ∩ (R \ closedBall G r v)).card : ℝ) :=
          add_le_add_left (Finset.sum_le_sum hstep) _
      _ = ∑ u ∈ C, ((closedBall G r u).card : ℝ) * (harmonic (closedBall G r u ∩ R).card : ℝ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ sub_add_cancel _ _

/-- Summing a nonnegative function over `l.toFinset` is at most summing over `l`. -/
private theorem sum_toFinset_le_list_sum {W : Type*} [DecidableEq W] (f : W → ℝ)
    (hf : ∀ v, 0 ≤ f v) (l : List W) :
    ∑ u ∈ l.toFinset, f u ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hf a]
    · rw [Finset.sum_insert ha]
      linarith

/-- **Harmonic approximation guarantee for any valid `\AlgRatio` trace** (arbitrary tie-breaking):
`avgRCongestion G r seq.toFinset ≤ harmonic (maxBallCard G r) * mac G r`. -/
theorem algRatioTrace_approx_harmonic (G : SimpleGraph V) (r : ℕ) {seq : List V}
    (htrace : IsAlgRatioTrace G r seq) :
    avgRCongestion G r seq.toFinset ≤ (harmonic (maxBallCard G r) : ℝ) * mac G r := by
  obtain ⟨C, hC, hCeq⟩ := exists_isRDominatingSet_avgRCongestion_eq_mac G r
  have h1 := sum_algRatioTraceFrom_le_harmonic htrace hC
  have hU : uncoveredVerts G r ∅ = Finset.univ := by simp [uncoveredVerts]
  rw [hU] at h1
  have htoFinset := sum_toFinset_le_list_sum (fun v ↦ ((closedBall G r v).card : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) seq
  have hbound : ∑ u ∈ seq.toFinset, ((closedBall G r u).card : ℝ) ≤
      (harmonic (maxBallCard G r) : ℝ) * ∑ u ∈ C, ((closedBall G r u).card : ℝ) := by
    calc ∑ u ∈ seq.toFinset, ((closedBall G r u).card : ℝ)
        ≤ (seq.map fun v ↦ ((closedBall G r v).card : ℝ)).sum := htoFinset
      _ ≤ ∑ u ∈ C, ((closedBall G r u).card : ℝ) *
            (harmonic (closedBall G r u ∩ Finset.univ).card : ℝ) := h1
      _ ≤ ∑ u ∈ C, ((closedBall G r u).card : ℝ) * (harmonic (maxBallCard G r) : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Finset.inter_univ]
          exact Rat.cast_le.mpr (harmonic_mono
            (Finset.le_sup (f := fun v ↦ (closedBall G r v).card) (Finset.mem_univ u)))
      _ = (harmonic (maxBallCard G r) : ℝ) * ∑ u ∈ C, ((closedBall G r u).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  rw [← hCeq, avgRCongestion_eq_sum_closedBall, avgRCongestion_eq_sum_closedBall, mul_div_assoc']
  exact div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)

/-- **Deterministic `\AlgRatio` covers `V` and satisfies the harmonic bound** via
`Cslib.Algorithms.Lean.SetCover.greedy`. -/
theorem algRatio_correct_and_harmonic (G : SimpleGraph V) (r : ℕ) {order : List V}
    (horder : ∀ v : V, v ∈ order) :
    IsRDominatingSet G r (algRatio G r order).toFinset ∧
      avgRCongestion G r (algRatio G r order).toFinset ≤
        (harmonic (maxBallCard G r) : ℝ) * mac G r := by
  have hcov : ∀ a ∈ (Finset.univ : Finset V), ∃ j ∈ order, a ∈ closedBall G r j :=
    fun a _ ↦ ⟨a, horder a, self_mem_closedBall G r a⟩
  constructor
  · rw [isRDominatingSet_iff]
    intro v
    obtain ⟨u, hu, hvu⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers (𝕜 := ℝ)
      (w := fun w ↦ ((closedBall G r w).card : ℝ)) hcov v (Finset.mem_univ v)
    exact ⟨u, List.mem_toFinset.mpr hu, mem_closedBall_comm.mp hvu⟩
  · obtain ⟨C, hC, hCeq⟩ := exists_isRDominatingSet_avgRCongestion_eq_mac G r
    have hsum_le := sum_toFinset_le_list_sum (fun v ↦ ((closedBall G r v).card : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) (algRatio G r order)
    have hcslib := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul (𝕜 := ℝ)
      (S := closedBall G r) (w := fun v ↦ ((closedBall G r v).card : ℝ)) (J := order)
      (U := Finset.univ) (C := C) (d := maxBallCard G r)
      (fun j _ ↦ Nat.cast_nonneg _) (fun j _ ↦ horder j)
      (fun a _ ↦ by
        obtain ⟨u, huC, hua⟩ := isRDominatingSet_iff.mp hC a
        exact ⟨u, huC, mem_closedBall_comm.mp hua⟩)
      (fun j _ ↦ by
        rw [Finset.inter_univ]
        exact Finset.le_sup (f := fun v ↦ (closedBall G r v).card) (Finset.mem_univ j))
    rw [← hCeq, avgRCongestion_eq_sum_closedBall, avgRCongestion_eq_sum_closedBall, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hsum_le.trans hcslib) (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- Bounding `harmonic (maxBallCard G r)` by `4 * Real.sqrt ((max 1 (maxDegree G)) ^ r)`. -/
private theorem harmonic_maxBallCard_le_four_sqrt (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) :
    (harmonic (maxBallCard G r) : ℝ) ≤ 4 * Real.sqrt ((max 1 (maxDegree G) : ℝ) ^ r) := by
  classical
  set D := maxDegree G with hD_def
  by_cases hr0 : r = 0
  · subst hr0
    have hmb : maxBallCard G 0 ≤ 1 := by
      unfold maxBallCard
      refine Finset.sup_le fun v _ ↦ ?_
      simp
    have hH : (harmonic (maxBallCard G 0) : ℝ) ≤ 1 := by
      have := (Rat.cast_le (K := ℝ)).mpr (harmonic_mono hmb)
      simpa [harmonic_succ] using this
    simp only [pow_zero, Real.sqrt_one, mul_one]
    linarith
  · by_cases hD0 : D = 0
    · have hmb : maxBallCard G r ≤ 1 := by
        unfold maxBallCard
        refine Finset.sup_le fun v _ ↦ ?_
        have hball : closedBall G r v = {v} := by
          ext u
          rw [mem_closedBall, Finset.mem_singleton]
          constructor
          · intro hed
            by_contra huv
            obtain ⟨p, -⟩ := SimpleGraph.exists_walk_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hed)
            cases p with
            | nil => exact huv rfl
            | @cons _ w _ hadj _ =>
              have hdeg : 0 < G.degree v :=
                G.card_neighborFinset_eq_degree v ▸
                  Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩
              have hle : G.degree v ≤ D := degree_le_maxDegree G v
              omega
          · rintro rfl; simp
        rw [hball, Finset.card_singleton]
      have hH : (harmonic (maxBallCard G r) : ℝ) ≤ 1 := by
        have := (Rat.cast_le (K := ℝ)).mpr (harmonic_mono hmb)
        simpa [harmonic_succ] using this
      have hsq : (1 : ℝ) ≤ Real.sqrt ((max 1 (D : ℝ)) ^ r) := by
        rw [Real.one_le_sqrt]
        exact one_le_pow₀ (le_max_left 1 _)
      linarith
    · by_cases hD1 : D = 1
      · have hmb : maxBallCard G r ≤ 2 := by
          unfold maxBallCard
          refine Finset.sup_le fun v _ ↦ ?_
          have hsub : closedBall G r v ⊆ insert v (G.neighborFinset v) := by
            intro u hu
            rw [mem_closedBall] at hu
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hu
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
            cases hlen : p.length with
            | zero =>
              have h0 : G.edist v u = 0 := by rw [← hp, hlen]; rfl
              exact Or.inl (SimpleGraph.edist_eq_zero_iff.mp h0).symm
            | succ n =>
              cases n with
              | zero =>
                have h1 : G.edist v u = 1 := by rw [← hp, hlen]; rfl
                exact Or.inr (SimpleGraph.edist_eq_one_iff_adj.mp h1)
              | succ m =>
                exfalso
                classical
                have hsph := SimpleGraph.card_edist_eq_add_one_le
                  (hD := fun x ↦ hD_def ▸ degree_le_maxDegree G x) v (m + 1)
                have hzero : D * (D - 1) ^ (m + 1) = 0 := by simp [hD1]
                rw [hzero] at hsph
                have hmem : u ∈ (Finset.univ.filter fun w ↦ G.edist v w = (m + 1 : ℕ) + 1) := by
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ u, ?_⟩
                  rw [← hp, hlen]
                  push_cast
                  rfl
                have hpos : 0 < (Finset.univ.filter fun w ↦ G.edist v w = (m + 1 : ℕ) + 1).card :=
                  Finset.card_pos.mpr ⟨u, hmem⟩
                omega
          calc (closedBall G r v).card ≤ (insert v (G.neighborFinset v)).card :=
                Finset.card_le_card hsub
            _ ≤ 1 + (G.neighborFinset v).card := by
                have := Finset.card_insert_le v (G.neighborFinset v); omega
            _ = 1 + G.degree v := by rw [G.card_neighborFinset_eq_degree]
            _ ≤ 1 + D := Nat.add_le_add_left (hD_def ▸ degree_le_maxDegree G v) 1
            _ = 2 := by omega
        have hH : (harmonic (maxBallCard G r) : ℝ) ≤ 3 / 2 := by
          have := (Rat.cast_le (K := ℝ)).mpr (harmonic_mono hmb)
          have h2 : (harmonic 2 : ℝ) = 3 / 2 := by
            norm_num [harmonic_succ]
          linarith
        have hsq : (1 : ℝ) ≤ Real.sqrt ((max 1 (D : ℝ)) ^ r) := by
          rw [Real.one_le_sqrt]
          exact one_le_pow₀ (le_max_left 1 _)
        linarith
      · have hD2 : 2 ≤ D := by omega
        have hmb : maxBallCard G r ≤ D ^ (2 * r) := by
          classical
          unfold maxBallCard
          refine Finset.sup_le fun v _ ↦ ?_
          have hball := SimpleGraph.card_edist_le_le
            (hD := fun x ↦ hD_def ▸ degree_le_maxDegree G x) v r
          have hcard_eq : (closedBall G r v).card = #{u | G.edist v u ≤ r} := by
            congr 1
            ext u
            simp
          rw [hcard_eq]
          calc #{u | G.edist v u ≤ r} ≤ (D + 1) ^ r := hball
            _ ≤ (D * D) ^ r := Nat.pow_le_pow_left (by nlinarith) r
            _ = D ^ (2 * r) := by rw [← pow_two, ← pow_mul]
        have hHlog : (harmonic (maxBallCard G r) : ℝ) ≤ 1 + Real.log ((D ^ (2 * r) : ℕ) : ℝ) := by
          have h1 : (harmonic (maxBallCard G r) : ℝ) ≤ (harmonic (D ^ (2 * r)) : ℝ) :=
            Rat.cast_le.mpr (harmonic_mono hmb)
          exact h1.trans (harmonic_le_one_add_log (D ^ (2 * r)))
        set x : ℝ := Real.sqrt ((D : ℝ) ^ r) with hx
        have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
        have hxpos : 0 < x := Real.sqrt_pos.mpr (pow_pos hDpos r)
        have hx4 : x ^ 4 = ((D ^ (2 * r) : ℕ) : ℝ) := by
          have hx2 : x ^ 2 = (D : ℝ) ^ r := Real.sq_sqrt (pow_nonneg hDpos.le r)
          calc x ^ 4 = (x ^ 2) ^ 2 := by ring
            _ = ((D : ℝ) ^ r) ^ 2 := by rw [hx2]
            _ = (D : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
            _ = ((D ^ (2 * r) : ℕ) : ℝ) := by push_cast; rfl
        have hlog : Real.log ((D ^ (2 * r) : ℕ) : ℝ) ≤ 4 * (x - 1) := by
          rw [← hx4, Real.log_pow]
          have hle : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
          push_cast
          linarith
        have hmaxD : max (1 : ℝ) (D : ℝ) = (D : ℝ) :=
          max_eq_right (by exact_mod_cast (by omega : 1 ≤ D))
        rw [hmaxD]
        linarith

/-- **Theorem `thm:approx-ratio-greedy`** (`main.tex:556-559`):
for every finite graph `G` with `1 ≤ maxDegree G` (or `r = 0`), any valid execution trace
of `\AlgRatio` (with arbitrary tie-breaking) produces an `r`-dominating set with average congestion
at most `4 * √(Δ^r) * mac^r(G)`. -/
theorem algRatioTrace_approx_sqrt_pow (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hdeg : 1 ≤ maxDegree G ∨ r = 0) {seq : List V} (htrace : IsAlgRatioTrace G r seq) :
    avgRCongestion G r seq.toFinset ≤
      4 * Real.sqrt ((maxDegree G : ℝ) ^ r) * mac G r := by
  have h1 := algRatioTrace_approx_harmonic G r htrace
  have h2 := harmonic_maxBallCard_le_four_sqrt G r
  have hmac0 : 0 ≤ mac G r := by
    rw [mac_eq_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmax : (max (1 : ℝ) (maxDegree G : ℝ)) ^ r = (maxDegree G : ℝ) ^ r := by
    rcases hdeg with hD | rfl
    · rw [max_eq_right (by exact_mod_cast hD)]
    · simp
  rw [hmax] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hmac0)

/-- **Theorem `thm:approx-ratio-greedy` for deterministic `\AlgRatio`** (`main.tex:556-559`):
the executable `\AlgRatio` based on `Cslib.Algorithms.Lean.SetCover.greedy` produces an
`r`-dominating set achieving `avgRCongestion ≤ 4 * √(max(1, Δ)^r) * mac^r(G)`. -/
theorem algRatio_approx_sqrt_pow (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    {order : List V} (horder : ∀ v : V, v ∈ order) :
    IsRDominatingSet G r (algRatio G r order).toFinset ∧
      avgRCongestion G r (algRatio G r order).toFinset ≤
        4 * Real.sqrt ((max 1 (maxDegree G) : ℝ) ^ r) * mac G r := by
  obtain ⟨hdom, hharm⟩ := algRatio_correct_and_harmonic G r horder
  have hmac0 : 0 ≤ mac G r := by
    rw [mac_eq_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hdom, hharm.trans (mul_le_mul_of_nonneg_right
    (harmonic_maxBallCard_le_four_sqrt G r) hmac0)⟩

end GreedyAlgorithms

end Papers.arxiv_2112_10973
