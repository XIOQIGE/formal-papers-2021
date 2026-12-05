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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2104_13860.Edwards
import Papers.arxiv_2104_13860.PolyTimeSolvers

/-!
# Classification of the family `ℋ` and polynomial-time distance splitting (Section 5.1)

This module formalizes the structural classification of connected graphs in `ℋ` and the
distance-splitting observation (`main.tex:753-798`) of Dębski, Piecyk, and Rzążewski
(`arXiv:2104.13860`).

## Main results

* `Papers.arxiv_2104_13860.inFamilyH_classification`: every `H : LoopGraph (Fin q)` in `ℋ` has
  `q ≤ 2` or is isomorphic to `C_q`, `P_q`, `oneLoopPath q`, or `P*_q` (`twoLoopPath q`).
* `Papers.arxiv_2104_13860.hasListHomomorphism_split_of_edist_gt`: distance-splitting reduction
  when `H` has vertices `x, y` at distance `> diam(G)`.
* `Papers.arxiv_2104_13860.listHColoringDiam_cycle_mem_P` and
  `Papers.arxiv_2104_13860.listHColoringDiam_twoLoopPath_mem_P`: polynomial-time solvability
  for sufficiently long cycles and two-loop paths on bounded-diameter inputs.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Turing.MultiTapeTM FinListGraph

section FamilyH

/-! ### Part 1: Structural classification of the family `ℋ` (`InFamilyH`) -/

private theorem closed_component_eq_univ {q : ℕ} (S : SimpleGraph (Fin q)) (hconn : S.Connected)
    (A : Finset (Fin q)) (hne : A.Nonempty) (hclosed : ∀ x ∈ A, ∀ y, S.Adj x y → y ∈ A) :
    A = Finset.univ := by
  ext z
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨a, ha⟩ := hne
  have hr : S.Reachable a z := hconn a z
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)

private theorem deg_add_loop_le_two {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    [DecidableRel H.toSimpleGraph.Adj] (hP1 : H.HasPropertyP1) (v : Fin q) :
    H.toSimpleGraph.degree v + (if H.Adj v v then 1 else 0) ≤ 2 := by
  have hcard : (Finset.univ.filter fun w : Fin q => H.Adj v w).card ≤ 2 := by
    have h := LoopGraph.hasPropertyP1_iff.mp hP1 v
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype] at h
    exact_mod_cast h
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let N : Finset (Fin q) := H.toSimpleGraph.neighborFinset v
  let Lp : Finset (Fin q) := if H.Adj v v then {v} else ∅
  have hdisj : Disjoint N Lp := by
    rw [Finset.disjoint_left]
    intro x hxN hxL
    rw [SimpleGraph.mem_neighborFinset] at hxN
    dsimp only [Lp] at hxL
    split_ifs at hxL with hvv
    · rw [Finset.mem_singleton.mp hxL] at hxN
      exact H.toSimpleGraph.loopless.irrefl v hxN
    · exact Finset.notMem_empty _ hxL
  have hunion : N ∪ Lp = Finset.univ.filter fun w : Fin q => H.Adj v w := by
    ext w
    simp only [Finset.mem_union, N, SimpleGraph.mem_neighborFinset, LoopGraph.toSimpleGraph_adj,
      Lp, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hvv
    · simp only [Finset.mem_singleton]
      constructor
      · rintro (⟨_, h⟩ | rfl)
        · exact h
        · exact hvv
      · intro h
        by_cases hvw : v = w
        · exact Or.inr hvw.symm
        · exact Or.inl ⟨hvw, h⟩
    · simp only [Finset.notMem_empty, or_false]
      exact ⟨fun h => h.2, fun h => ⟨fun hvw => hvv (hvw ▸ h), h⟩⟩
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard_u
  have hLp : Lp.card = if H.Adj v v then 1 else 0 := by
    dsimp [Lp]; split_ifs <;> simp
  change N.card + (if H.Adj v v then 1 else 0) ≤ 2
  omega

private theorem degree_pos_of_connected {q : ℕ} (hq : 2 ≤ q) (S : SimpleGraph (Fin q))
    [DecidableRel S.Adj] (hconn : S.Connected) (v : Fin q) : 1 ≤ S.degree v := by
  have hex : ∃ w : Fin q, w ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨w, hwne⟩ := hex
  obtain ⟨wk⟩ := hconn v w
  cases wk with
  | nil => exact absurd rfl hwne
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, by rw [SimpleGraph.mem_neighborFinset]; exact hadj⟩

private noncomputable def stepNext {q : ℕ} (S : SimpleGraph (Fin q)) [DecidableRel S.Adj]
    (prev cur : Fin q) : Fin q :=
  ((S.neighborFinset cur).erase prev).toList.headD cur

private theorem stepNext_spec {q : ℕ} (S : SimpleGraph (Fin q)) [DecidableRel S.Adj]
    {prev cur : Fin q} (hadj : S.Adj prev cur) (hdeg : S.degree cur = 2) :
    S.Adj cur (stepNext S prev cur) ∧ stepNext S prev cur ≠ prev := by
  have hmem : prev ∈ S.neighborFinset cur := by
    rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
  have hcard : ((S.neighborFinset cur).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hlen : ((S.neighborFinset cur).erase prev).toList.length = 1 := by
    rw [Finset.length_toList, hcard]
  cases hl : ((S.neighborFinset cur).erase prev).toList with
  | nil => rw [hl] at hlen; simp at hlen
  | cons w rest =>
    have hw_mem : w ∈ (S.neighborFinset cur).erase prev := by
      rw [← Finset.mem_toList, hl]; simp
    have hstep : stepNext S prev cur = w := by unfold stepNext; rw [hl]; rfl
    rw [hstep]
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw_mem
    exact ⟨hw_mem.2, hw_mem.1⟩

private noncomputable def graphWalk {q : ℕ} (S : SimpleGraph (Fin q)) [DecidableRel S.Adj]
    (v0 v1 : Fin q) : ℕ → Fin q
  | 0 => v0
  | 1 => v1
  | n + 2 => stepNext S (graphWalk S v0 v1 n) (graphWalk S v0 v1 (n + 1))

private theorem neighbor_eq_of_deg_two {q : ℕ} (S : SimpleGraph (Fin q)) [DecidableRel S.Adj]
    {x a b y : Fin q} (hdeg : S.degree x = 2) (hab : a ≠ b)
    (ha : S.Adj x a) (hb : S.Adj x b) (hy : S.Adj x y) : y = a ∨ y = b := by
  have hsub : ({a, b} : Finset (Fin q)) ⊆ S.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset (Fin q)).card = (S.neighborFinset x).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have heq : S.neighborFinset x = {a, b} := (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  have hy_in : y ∈ ({a, b} : Finset (Fin q)) := by
    rw [← heq, SimpleGraph.mem_neighborFinset]; exact hy
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hy_in

private theorem neighbor_eq_of_deg_one {q : ℕ} (S : SimpleGraph (Fin q)) [DecidableRel S.Adj]
    {x a y : Fin q} (hdeg : S.degree x = 1) (ha : S.Adj x a) (hy : S.Adj x y) : y = a := by
  have hsub : ({a} : Finset (Fin q)) ⊆ S.neighborFinset x := by
    intro z hz; rw [Finset.mem_singleton.mp hz, SimpleGraph.mem_neighborFinset]; exact ha
  have hcard : ({a} : Finset (Fin q)).card = (S.neighborFinset x).card := by
    rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have heq : S.neighborFinset x = {a} := (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  have hy_in : y ∈ ({a} : Finset (Fin q)) := by
    rw [← heq, SimpleGraph.mem_neighborFinset]; exact hy
  exact Finset.mem_singleton.mp hy_in

/-- Classification of finite connected graphs satisfying `(P1)` (`main.tex:776-789`):
every `H : LoopGraph (Fin q)` in `ℋ` has at most 2 vertices or is isomorphic to `C_q`, `P_q`,
`oneLoopPath q`, or `P*_q` (`twoLoopPath q`). -/
theorem inFamilyH_classification {q : ℕ} (H : LoopGraph (Fin q)) (hH : H.InFamilyH) :
    q ≤ 2 ∨
      (3 ≤ q ∧
        (H.Isomorphic (LoopGraph.cycle q) ∨
         H.Isomorphic (LoopGraph.path q) ∨
         H.Isomorphic (LoopGraph.oneLoopPath q) ∨
         H.Isomorphic (LoopGraph.twoLoopPath q))) := by
  classical
  by_cases hq2 : q ≤ 2
  · exact Or.inl hq2
  · right
    have hq3 : 3 ≤ q := by omega
    refine ⟨hq3, ?_⟩
    obtain ⟨_, hconn, hP1⟩ := LoopGraph.inFamilyH_iff.mp hH
    let S := H.toSimpleGraph
    have hconnS : S.Connected := LoopGraph.connected_iff.mp hconn
    have hdeg_le : ∀ v : Fin q, S.degree v ≤ 2 := fun v => by
      have := deg_add_loop_le_two H hP1 v; dsimp only [S]; split_ifs at this <;> omega
    have hdeg_pos : ∀ v : Fin q, 1 ≤ S.degree v := degree_pos_of_connected (by omega) S hconnS
    have hloop_deg : ∀ v : Fin q, S.degree v = 2 → ¬ H.Adj v v := fun v hd hvv => by
      have := deg_add_loop_le_two H hP1 v
      dsimp only [S] at hd
      simp [hvv] at this
      omega
    by_cases hend : ∃ v0 : Fin q, S.degree v0 = 1
    · -- Path family: start from a degree-1 endpoint `v0`.
      obtain ⟨v0, hv0_deg⟩ := hend
      have hne0 : (S.neighborFinset v0).Nonempty := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hv0_deg]; omega)
      obtain ⟨v1, hv1_mem⟩ := hne0
      have hv01 : S.Adj v0 v1 := (SimpleGraph.mem_neighborFinset S v0 v1).mp hv1_mem
      let f := graphWalk S v0 v1
      have hwalk : ∀ k < q,
          (∀ i ≤ k, ∀ j ≤ k, i ≠ j → f i ≠ f j) ∧
          (∀ i < k, S.Adj (f i) (f (i + 1))) ∧
          (∀ i, 0 < i → i < k → S.degree (f i) = 2) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun i hi j hj hne => by omega, fun i hi => by omega, fun i h1 h2 => by omega⟩
        | succ k ih =>
          intro hk
          cases k with
          | zero =>
            refine ⟨?_, ?_, fun i h1 h2 => by omega⟩
            · intro i hi j hj hne
              have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact S.ne_of_adj hv01
              · exact (S.ne_of_adj hv01).symm
            · intro i hi
              have : i = 0 := by omega
              subst this; exact hv01
          | succ k =>
            obtain ⟨hinj, hadj, hdeg_int⟩ := ih (by omega)
            have hdeg_last : S.degree (f (k + 1)) = 2 := by
              have hle := hdeg_le (f (k + 1))
              have hge := hdeg_pos (f (k + 1))
              by_contra hne2
              have hdeg1 : S.degree (f (k + 1)) = 1 := by omega
              let A : Finset (Fin q) := (Finset.range (k + 2)).image f
              have hcl : ∀ x ∈ A, ∀ y, S.Adj x y → y ∈ A := by
                intro x hx y hxy
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                have hilt : i < k + 2 := Finset.mem_range.mp hi
                by_cases hi0 : i = 0
                · subst hi0
                  have hy : y = f 1 := neighbor_eq_of_deg_one S hv0_deg hv01 hxy
                  exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hy.symm⟩
                · by_cases hik : i = k + 1
                  · subst hik
                    have hprev : S.Adj (f (k + 1)) (f k) := (hadj k (by omega)).symm
                    have hy : y = f k := neighbor_eq_of_deg_one S hdeg1 hprev hxy
                    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hy.symm⟩
                  · have hdi : S.degree (f i) = 2 := hdeg_int i (by omega) (by omega)
                    have h1 : S.Adj (f i) (f (i - 1)) := by
                      have := (hadj (i - 1) (by omega)).symm
                      rwa [show i - 1 + 1 = i by omega] at this
                    have h2 : S.Adj (f i) (f (i + 1)) := hadj i (by omega)
                    have hne : f (i - 1) ≠ f (i + 1) := hinj (i - 1) (by omega) (i + 1) (by omega)
                      (by omega)
                    rcases neighbor_eq_of_deg_two S hdi hne h1 h2 hxy with rfl | rfl
                    · exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
                    · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
              have huniv := closed_component_eq_univ S hconnS A
                ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩ hcl
              have hcard := congrArg Finset.card huniv
              rw [Finset.card_univ, Fintype.card_fin] at hcard
              have hle_img : A.card ≤ k + 2 :=
                (Finset.card_image_le (f := f) (s := Finset.range (k + 2))).trans_eq
                  (Finset.card_range (k + 2))
              omega
            have hstep := stepNext_spec S (hadj k (by omega)) hdeg_last
            have hf_next : f (k + 2) = stepNext S (f k) (f (k + 1)) := rfl
            rw [← hf_next] at hstep
            have hnew : ∀ i ≤ k + 1, f (k + 2) ≠ f i := by
              intro i hi heq
              by_cases hi1 : i = k + 1
              · subst hi1; exact S.ne_of_adj hstep.1 heq.symm
              · by_cases hik : i = k
                · subst hik; exact hstep.2 heq
                · by_cases hi0 : i = 0
                  · subst hi0
                    have h0 : S.Adj (f 0) (f (k + 1)) := heq ▸ hstep.1.symm
                    have h1 : f (k + 1) = f 1 := neighbor_eq_of_deg_one S hv0_deg hv01 h0
                    exact hinj (k + 1) le_rfl 1 (by omega) (by omega) h1
                  · have hdi : S.degree (f i) = 2 := hdeg_int i (by omega) (by omega)
                    have h1 : S.Adj (f i) (f (i - 1)) := by
                      have := (hadj (i - 1) (by omega)).symm
                      rwa [show i - 1 + 1 = i by omega] at this
                    have h2 : S.Adj (f i) (f (i + 1)) := hadj i (by omega)
                    have hne : f (i - 1) ≠ f (i + 1) := hinj (i - 1) (by omega) (i + 1) (by omega)
                      (by omega)
                    have hfi : S.Adj (f i) (f (k + 1)) := heq ▸ hstep.1.symm
                    rcases neighbor_eq_of_deg_two S hdi hne h1 h2 hfi with hEq | hEq
                    · exact hinj (k + 1) le_rfl (i - 1) (by omega) (by omega) hEq
                    · exact hinj (k + 1) le_rfl (i + 1) (by omega) (by omega) hEq
            refine ⟨?_, ?_, ?_⟩
            · intro i hi j hj hne
              by_cases hik : i = k + 2
              · subst hik; exact hnew j (by omega)
              · by_cases hjk : j = k + 2
                · subst hjk; exact (hnew i (by omega)).symm
                · exact hinj i (by omega) j (by omega) hne
            · intro i hi
              by_cases hik : i = k + 1
              · subst hik; exact hstep.1
              · exact hadj i (by omega)
            · intro i h1 h2
              by_cases hik : i = k + 1
              · subst hik; exact hdeg_last
              · exact hdeg_int i h1 (by omega)
      obtain ⟨hinj, hadj, hdeg_int⟩ := hwalk (q - 1) (by omega)
      let fFin : Fin q → Fin q := fun i => f i.val
      have hfFin_inj : Function.Injective fFin := fun i j h => by
        by_contra hne
        exact hinj i.val (by omega) j.val (by omega) (fun hv => hne (Fin.ext hv)) h
      have hfFin_bij : Function.Bijective fFin :=
        (Fintype.bijective_iff_injective_and_card fFin).mpr ⟨hfFin_inj, rfl⟩
      let e : Fin q ≃ Fin q := Equiv.ofBijective fFin hfFin_bij
      have hS_iff : ∀ i j : Fin q,
          S.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        intro i j
        constructor
        · intro h
          by_cases hi0 : i.val = 0
          · have h1 : e i = v0 := by change f i.val = v0; rw [hi0]; rfl
            have heq : e j = f 1 := neighbor_eq_of_deg_one S hv0_deg hv01 (h1 ▸ h)
            have hj1 : j = ⟨1, by omega⟩ := hfFin_inj heq
            left; rw [hi0, hj1]
          · by_cases hiq : i.val = q - 1
            · by_cases hj0 : j.val = 0
              · have h1 : e j = v0 := by change f j.val = v0; rw [hj0]; rfl
                have heq : e i = f 1 := neighbor_eq_of_deg_one S hv0_deg hv01 (h1 ▸ h.symm)
                have : i = ⟨1, by omega⟩ := hfFin_inj heq
                have := congrArg Fin.val this; dsimp only at this; omega
              · by_cases hjq : j.val = q - 1
                · exact absurd (Fin.ext (hiq.trans hjq.symm)) (S.ne_of_adj h ∘ congrArg e)
                · have hdj : S.degree (f j.val) = 2 := hdeg_int j.val (by omega) (by omega)
                  have h1 : S.Adj (f j.val) (f (j.val - 1)) := by
                    have := (hadj (j.val - 1) (by omega)).symm
                    rwa [show j.val - 1 + 1 = j.val by omega] at this
                  have h2 : S.Adj (f j.val) (f (j.val + 1)) := hadj j.val (by omega)
                  have hne : f (j.val - 1) ≠ f (j.val + 1) :=
                    hinj (j.val - 1) (by omega) (j.val + 1) (by omega) (by omega)
                  rcases neighbor_eq_of_deg_two S hdj hne h1 h2 h.symm with hEq | hEq
                  · have : i.val = j.val - 1 := by
                      have := hfFin_inj (a₁ := i) (a₂ := ⟨j.val - 1, by omega⟩) hEq
                      exact congrArg Fin.val this
                    omega
                  · have : i.val = j.val + 1 := by
                      have := hfFin_inj (a₁ := i) (a₂ := ⟨j.val + 1, by omega⟩) hEq
                      exact congrArg Fin.val this
                    exact Or.inr this.symm
            · have hdi : S.degree (f i.val) = 2 := hdeg_int i.val (by omega) (by omega)
              have h1 : S.Adj (f i.val) (f (i.val - 1)) := by
                have := (hadj (i.val - 1) (by omega)).symm
                rwa [show i.val - 1 + 1 = i.val by omega] at this
              have h2 : S.Adj (f i.val) (f (i.val + 1)) := hadj i.val (by omega)
              have hne : f (i.val - 1) ≠ f (i.val + 1) :=
                hinj (i.val - 1) (by omega) (i.val + 1) (by omega) (by omega)
              rcases neighbor_eq_of_deg_two S hdi hne h1 h2 h with hEq | hEq
              · have : j.val = i.val - 1 := by
                  have := hfFin_inj (a₁ := j) (a₂ := ⟨i.val - 1, by omega⟩) hEq
                  exact congrArg Fin.val this
                right; omega
              · have : j.val = i.val + 1 := by
                  have := hfFin_inj (a₁ := j) (a₂ := ⟨i.val + 1, by omega⟩) hEq
                  exact congrArg Fin.val this
                left; omega
        · rintro (h | h)
          · have := hadj i.val (by omega)
            simpa only [e, Equiv.ofBijective_apply, fFin, h] using this
          · have := (hadj j.val (by omega)).symm
            simpa only [e, Equiv.ofBijective_apply, fFin, h] using this
      have hH_iff : ∀ i j : Fin q,
          H.Adj (e i) (e j) ↔
            (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨ (i = j ∧ H.Adj (e i) (e i)) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e i ≠ e j := fun h => hij (e.injective h)
          have := hS_iff i j
          simp only [S, LoopGraph.toSimpleGraph_adj, hne, ne_eq, not_false_eq_true,
            true_and] at this
          simp [hij, this]
      have hno_int : ∀ i : Fin q, 0 < i.val → i.val < q - 1 → ¬ H.Adj (e i) (e i) := fun i h1 h2 =>
        hloop_deg (e i) (hdeg_int i.val h1 h2)
      -- Split on loops at the two endpoints `e 0` and `e (q - 1)`.
      by_cases hl0 : H.Adj (e ⟨0, by omega⟩) (e ⟨0, by omega⟩)
      · by_cases hl1 : H.Adj (e ⟨q - 1, by omega⟩) (e ⟨q - 1, by omega⟩)
        · -- `twoLoopPath q`
          right; right; right
          refine LoopGraph.isomorphic_iff.mpr ⟨LoopGraph.Iso.symm ⟨e, fun {i j} => ?_⟩⟩
          rw [hH_iff i j, LoopGraph.twoLoopPath_adj]
          constructor
          · rintro (h | ⟨rfl, hii⟩)
            · exact Or.inl h
            · by_cases hi0 : i.val = 0
              · exact Or.inr (Or.inl ⟨hi0, hi0⟩)
              · by_cases hiq : i.val = q - 1
                · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
                · exact absurd hii (hno_int i (by omega) (by omega))
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl h
            · have hi : i = ⟨0, by omega⟩ := Fin.ext h1
              have hj : j = ⟨0, by omega⟩ := Fin.ext h2
              rw [hi, hj]; exact Or.inr ⟨rfl, hl0⟩
            · have hq1 : q - 1 < q := by omega
              have hi : i = ⟨q - 1, hq1⟩ := Fin.ext (by dsimp only; omega)
              have hj : j = ⟨q - 1, hq1⟩ := Fin.ext (by dsimp only; omega)
              subst hi; subst hj; exact Or.inr ⟨rfl, hl1⟩
        · -- `oneLoopPath q` (loop at `0` only)
          right; right; left
          refine LoopGraph.isomorphic_iff.mpr ⟨LoopGraph.Iso.symm ⟨e, fun {i j} => ?_⟩⟩
          rw [hH_iff i j, LoopGraph.oneLoopPath_adj]
          constructor
          · rintro (h | ⟨rfl, hii⟩)
            · exact Or.inl h
            · by_cases hi0 : i.val = 0
              · exact Or.inr ⟨hi0, hi0⟩
              · by_cases hiq : i.val = q - 1
                · have hi : i = ⟨q - 1, by omega⟩ := Fin.ext hiq
                  exact absurd (hi ▸ hii) hl1
                · exact absurd hii (hno_int i (by omega) (by omega))
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · have hi : i = ⟨0, by omega⟩ := Fin.ext h1
              have hj : j = ⟨0, by omega⟩ := Fin.ext h2
              rw [hi, hj]; exact Or.inr ⟨rfl, hl0⟩
      · by_cases hl1 : H.Adj (e ⟨q - 1, by omega⟩) (e ⟨q - 1, by omega⟩)
        · -- `oneLoopPath q` (loop at `q - 1` only; reverse `Fin q`)
          right; right; left
          let rev : Fin q ≃ Fin q := Fin.revPerm
          let e' : Fin q ≃ Fin q := rev.trans e
          refine LoopGraph.isomorphic_iff.mpr ⟨LoopGraph.Iso.symm ⟨e', fun {i j} => ?_⟩⟩
          have hrev_val : ∀ x : Fin q, (rev x).val = q - 1 - x.val := fun x => by
            change x.rev.val = _; rw [Fin.val_rev]; omega
          rw [show e' i = e (rev i) from rfl, show e' j = e (rev j) from rfl,
            hH_iff (rev i) (rev j), LoopGraph.oneLoopPath_adj]
          have hadj_rev : ((rev i).val + 1 = (rev j).val ∨ (rev j).val + 1 = (rev i).val) ↔
              (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
            rw [hrev_val i, hrev_val j]; omega
          rw [hadj_rev]
          constructor
          · rintro (h | ⟨heq, hii⟩)
            · exact Or.inl h
            · have hij : i = j := rev.injective heq
              subst hij
              by_cases hi0 : i.val = 0
              · exact Or.inr ⟨hi0, hi0⟩
              · by_cases hiq : i.val = q - 1
                · have hr0 : rev i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [hrev_val]; omega)
                  exact absurd (hr0 ▸ hii) hl0
                · exact absurd hii (hno_int (rev i) (by rw [hrev_val]; omega)
                    (by rw [hrev_val]; omega))
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · have hi : rev i = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp only; rw [hrev_val]; omega)
              have hj : rev j = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp only; rw [hrev_val]; omega)
              rw [hi, hj]; exact Or.inr ⟨rfl, hl1⟩
        · -- `path q` (loopless)
          right; left
          refine LoopGraph.isomorphic_iff.mpr ⟨LoopGraph.Iso.symm ⟨e, fun {i j} => ?_⟩⟩
          rw [hH_iff i j, LoopGraph.path_adj]
          constructor
          · rintro (h | ⟨rfl, hii⟩)
            · exact h
            · by_cases hi0 : i.val = 0
              · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
                exact absurd (hi ▸ hii) hl0
              · by_cases hiq : i.val = q - 1
                · have hi : i = ⟨q - 1, by omega⟩ := Fin.ext hiq
                  exact absurd (hi ▸ hii) hl1
                · exact absurd hii (hno_int i (by omega) (by omega))
          · exact Or.inl
    · -- Cycle family: every vertex has `S.degree v = 2`, hence `H` is loopless and 2-regular.
      left
      push Not at hend
      have hall2 : ∀ v : Fin q, S.degree v = 2 := fun v => by
        have := hdeg_le v; have := hdeg_pos v; have := hend v; omega
      have hloopless : ∀ v : Fin q, ¬ H.Adj v v := fun v => hloop_deg v (hall2 v)
      let v0 : Fin q := ⟨0, by omega⟩
      have hne0 : (S.neighborFinset v0).Nonempty := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hall2 v0]; omega)
      obtain ⟨v1, hv1_mem⟩ := hne0
      have hv01 : S.Adj v0 v1 := (SimpleGraph.mem_neighborFinset S v0 v1).mp hv1_mem
      let f := graphWalk S v0 v1
      have hwalk : ∀ k < q,
          (∀ i ≤ k, ∀ j ≤ k, i ≠ j → f i ≠ f j) ∧
          (∀ i < k, S.Adj (f i) (f (i + 1))) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun i hi j hj hne => by omega, fun i hi => by omega⟩
        | succ k ih =>
          intro hk
          cases k with
          | zero =>
            refine ⟨?_, ?_⟩
            · intro i hi j hj hne
              have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact S.ne_of_adj hv01
              · exact (S.ne_of_adj hv01).symm
            · intro i hi
              have : i = 0 := by omega
              subst this; exact hv01
          | succ k =>
            obtain ⟨hinj, hadj⟩ := ih (by omega)
            have hstep := stepNext_spec S (hadj k (by omega)) (hall2 (f (k + 1)))
            have hf_next : f (k + 2) = stepNext S (f k) (f (k + 1)) := rfl
            rw [← hf_next] at hstep
            have hnew : ∀ i ≤ k + 1, f (k + 2) ≠ f i := by
              intro i hi heq
              by_cases hi1 : i = k + 1
              · subst hi1; exact S.ne_of_adj hstep.1 heq.symm
              · by_cases hik : i = k
                · subst hik; exact hstep.2 heq
                · by_cases hi0 : i = 0
                  · subst hi0
                    have hclose : S.Adj (f (k + 1)) (f 0) := heq ▸ hstep.1
                    let A : Finset (Fin q) := (Finset.range (k + 2)).image f
                    have hcl : ∀ x ∈ A, ∀ y, S.Adj x y → y ∈ A := by
                      intro x hx y hxy
                      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
                      have hjlt : j < k + 2 := Finset.mem_range.mp hj
                      by_cases hj0 : j = 0
                      · subst hj0
                        have hne : f 1 ≠ f (k + 1) := hinj 1 (by omega) (k + 1) le_rfl (by omega)
                        rcases neighbor_eq_of_deg_two S (hall2 (f 0)) hne hv01 hclose.symm hxy with
                          rfl | rfl
                        · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
                        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
                      · by_cases hjk : j = k + 1
                        · subst hjk
                          have hne : f k ≠ f 0 := hinj k (by omega) 0 (by omega) (by omega)
                          rcases neighbor_eq_of_deg_two S (hall2 (f (k + 1))) hne
                              (hadj k (by omega)).symm hclose hxy with rfl | rfl
                          · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
                          · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
                        · have h1 : S.Adj (f j) (f (j - 1)) := by
                            have := (hadj (j - 1) (by omega)).symm
                            rwa [show j - 1 + 1 = j by omega] at this
                          have h2 : S.Adj (f j) (f (j + 1)) := hadj j (by omega)
                          have hne : f (j - 1) ≠ f (j + 1) :=
                            hinj (j - 1) (by omega) (j + 1) (by omega) (by omega)
                          rcases neighbor_eq_of_deg_two S (hall2 (f j)) hne h1 h2 hxy with
                            rfl | rfl
                          · exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
                          · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩
                    have huniv := closed_component_eq_univ S hconnS A
                      ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩ hcl
                    have hcard := congrArg Finset.card huniv
                    rw [Finset.card_univ, Fintype.card_fin] at hcard
                    have hle_img : A.card ≤ k + 2 :=
                      (Finset.card_image_le (f := f) (s := Finset.range (k + 2))).trans_eq
                        (Finset.card_range (k + 2))
                    omega
                  · have h1 : S.Adj (f i) (f (i - 1)) := by
                      have := (hadj (i - 1) (by omega)).symm
                      rwa [show i - 1 + 1 = i by omega] at this
                    have h2 : S.Adj (f i) (f (i + 1)) := hadj i (by omega)
                    have hne : f (i - 1) ≠ f (i + 1) :=
                      hinj (i - 1) (by omega) (i + 1) (by omega) (by omega)
                    have hfi : S.Adj (f i) (f (k + 1)) := heq ▸ hstep.1.symm
                    rcases neighbor_eq_of_deg_two S (hall2 (f i)) hne h1 h2 hfi with hEq | hEq
                    · exact hinj (k + 1) le_rfl (i - 1) (by omega) (by omega) hEq
                    · exact hinj (k + 1) le_rfl (i + 1) (by omega) (by omega) hEq
            refine ⟨?_, ?_⟩
            · intro i hi j hj hne
              by_cases hik : i = k + 2
              · subst hik; exact hnew j (by omega)
              · by_cases hjk : j = k + 2
                · subst hjk; exact (hnew i (by omega)).symm
                · exact hinj i (by omega) j (by omega) hne
            · intro i hi
              by_cases hik : i = k + 1
              · subst hik; exact hstep.1
              · exact hadj i (by omega)
      obtain ⟨hinj, hadj⟩ := hwalk (q - 1) (by omega)
      let fFin : Fin q → Fin q := fun i => f i.val
      have hfFin_inj : Function.Injective fFin := fun i j h => by
        by_contra hne
        exact hinj i.val (by omega) j.val (by omega) (fun hv => hne (Fin.ext hv)) h
      have hfFin_bij : Function.Bijective fFin :=
        (Fintype.bijective_iff_injective_and_card fFin).mpr ⟨hfFin_inj, rfl⟩
      let e : Fin q ≃ Fin q := Equiv.ofBijective fFin hfFin_bij
      -- Show `S.Adj (f (q - 1)) (f 0)`.
      have hwrap : S.Adj (f (q - 1)) (f 0) := by
        have hprev : S.Adj (f (q - 2)) (f (q - 1)) := by
          have := hadj (q - 2) (by omega)
          rwa [show q - 2 + 1 = q - 1 by omega] at this
        have hstep := stepNext_spec S hprev (hall2 (f (q - 1)))
        set w := stepNext S (f (q - 2)) (f (q - 1))
        obtain ⟨j, hj⟩ := e.surjective w
        have hj_eq : w = f j.val := hj.symm
        by_cases hj0 : j.val = 0
        · rw [hj_eq, hj0] at hstep; exact hstep.1
        · exfalso
          by_cases hjq1 : j.val = q - 1
          · exact S.ne_of_adj hstep.1 (by rw [hj_eq, hjq1])
          · by_cases hjq2 : j.val = q - 2
            · exact hstep.2 (by rw [hj_eq, hjq2])
            · have h1 : S.Adj (f j.val) (f (j.val - 1)) := by
                have := (hadj (j.val - 1) (by omega)).symm
                rwa [show j.val - 1 + 1 = j.val by omega] at this
              have h2 : S.Adj (f j.val) (f (j.val + 1)) := hadj j.val (by omega)
              have hne : f (j.val - 1) ≠ f (j.val + 1) :=
                hinj (j.val - 1) (by omega) (j.val + 1) (by omega) (by omega)
              rcases neighbor_eq_of_deg_two S (hall2 (f j.val)) hne h1 h2
                  (hj_eq ▸ hstep.1.symm) with hEq | hEq
              · exact hinj (q - 1) le_rfl (j.val - 1) (by omega) (by omega) hEq
              · exact hinj (q - 1) le_rfl (j.val + 1) (by omega) (by omega) hEq
      refine LoopGraph.isomorphic_iff.mpr ⟨LoopGraph.Iso.symm ⟨e, fun {i j} => ?_⟩⟩
      rw [LoopGraph.cycle_adj]
      have hstep_mod : ∀ a : Fin q, S.Adj (e a) (e ⟨(a.val + 1) % q, Nat.mod_lt _ (by omega)⟩) := by
        intro a
        change S.Adj (f a.val) (f ((a.val + 1) % q))
        by_cases ha : a.val + 1 < q
        · rw [Nat.mod_eq_of_lt ha]; exact hadj a.val (by omega)
        · have haq : a.val = q - 1 := by omega
          rw [haq, show q - 1 + 1 = q by omega, Nat.mod_self]; exact hwrap
      constructor
      · intro hijH
        have hne : i ≠ j := fun h => hloopless (e i) (h ▸ hijH)
        refine ⟨hne, ?_⟩
        have hS : S.Adj (e i) (e j) := ⟨fun h => hne (e.injective h), hijH⟩
        let nxt : Fin q := ⟨(i.val + 1) % q, Nat.mod_lt _ (by omega)⟩
        let prv : Fin q := ⟨(i.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
        have hprv_nxt : (prv.val + 1) % q = i.val := by
          dsimp [prv]
          by_cases hi0 : i.val = 0
          · rw [hi0, zero_add, show (q - 1) % q = q - 1 from Nat.mod_eq_of_lt (by omega),
              show q - 1 + 1 = q by omega, Nat.mod_self]
          · have hlt : i.val - 1 < q := by omega
            rw [show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hlt, show i.val - 1 + 1 = i.val by omega,
              Nat.mod_eq_of_lt i.isLt]
        have h1 : S.Adj (e i) (e nxt) := hstep_mod i
        have h2 : S.Adj (e i) (e prv) := by
          have := (hstep_mod prv).symm
          have hmk : (⟨(prv.val + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = i :=
            Fin.ext hprv_nxt
          rwa [hmk] at this
        have hne_np : e nxt ≠ e prv := fun h => by
          have hnp := congrArg Fin.val (e.injective h)
          dsimp [nxt, prv] at hnp
          by_cases hi0 : i.val = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hnp; omega
          · by_cases hiq : i.val = q - 1
            · rw [hiq, show q - 1 + 1 = q by omega, Nat.mod_self,
                show q - 1 + q - 1 = (q - 2) + q by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hnp; omega
            · rw [Nat.mod_eq_of_lt (by omega),
                show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hnp; omega
        rcases neighbor_eq_of_deg_two S (hall2 (e i)) hne_np h1 h2 hS with hEq | hEq
        · left; exact (congrArg Fin.val (e.injective hEq)).symm
        · right; rw [e.injective hEq]; exact hprv_nxt
      · rintro ⟨_, h1 | h2⟩
        · have := hstep_mod i
          have hj : (⟨(i.val + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = j := Fin.ext h1
          rw [hj] at this; exact this.2
        · have := (hstep_mod j).symm
          have hi : (⟨(j.val + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = i := Fin.ext h2
          rw [hi] at this; exact this.2

/-! ### Part 2: Distance-splitting observation (`main.tex:791-796`) and poly-time reductions -/

private theorem edist_map_le_of_isListHom {V C : Type*} {G : SimpleGraph V} {H : LoopGraph C}
    {L : V → Finset C} {φ : V → C} (hφ : IsListHomomorphism G H L φ) (u v : V) :
    H.edist (φ u) (φ v) ≤ G.edist u v := by
  rw [LoopGraph.edist_eq]
  by_cases htop : G.edist u v = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top htop
    rw [← hw]
    clear hw htop
    induction w with
    | nil => simp
    | @cons a b c hadj rest ih =>
      have hH : H.Adj (φ a) (φ b) := (isListHomomorphism_iff.mp hφ).1 a b hadj
      by_cases hab : φ a = φ b
      · rw [hab]
        exact ih.trans (by simp [SimpleGraph.Walk.length_cons])
      · have hS : H.toSimpleGraph.Adj (φ a) (φ b) := ⟨hab, hH⟩
        calc H.toSimpleGraph.edist (φ a) (φ c)
            ≤ H.toSimpleGraph.edist (φ a) (φ b) + H.toSimpleGraph.edist (φ b) (φ c) :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + rest.length := add_le_add
              (by simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hS .nil)) ih
          _ = ((SimpleGraph.Walk.cons hadj rest).length : ℕ∞) := by
              simp [SimpleGraph.Walk.length_cons, add_comm]

/-- Distance-splitting observation (`main.tex:791-796`): if `H` has two vertices `x, y` with
`H.edist x y > d ≥ G.ediam`, then no homomorphism from `G` to `H` can use both `x` and `y`, so
`(G, L)` splits into `(G, L_x)` and `(G, L_y)` with `x` (resp. `y`) removed from every list. -/
theorem hasListHomomorphism_split_of_edist_gt {V C : Type*} [DecidableEq C]
    (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C) {d : ℕ}
    (hdiam : G.ediam ≤ d) {x y : C} (hxy : (d : ℕ∞) < H.edist x y) :
    HasListHomomorphism G H L ↔
      HasListHomomorphism G H (fun v => (L v).erase x) ∨
        HasListHomomorphism G H (fun v => (L v).erase y) := by
  simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
  constructor
  · rintro ⟨φ, h1, h2⟩
    have hφ : IsListHomomorphism G H L φ := isListHomomorphism_iff.mpr ⟨h1, h2⟩
    by_cases hx : ∃ u, φ u = x
    · right
      obtain ⟨u, hu⟩ := hx
      refine ⟨φ, h1, fun v => ?_⟩
      rw [Finset.mem_erase]
      refine ⟨fun hv => ?_, h2 v⟩
      have hdist := edist_map_le_of_isListHom hφ u v
      rw [hu, hv] at hdist
      exact not_le_of_gt hxy (hdist.trans (G.edist_le_ediam.trans hdiam))
    · left
      push Not at hx
      exact ⟨φ, h1, fun v => Finset.mem_erase.mpr ⟨hx v, h2 v⟩⟩
  · rintro (⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩)
    · exact ⟨φ, h1, fun v => Finset.erase_subset x (L v) (h2 v)⟩
    · exact ⟨φ, h1, fun v => Finset.erase_subset y (L v) (h2 v)⟩

/-- Deleting a color `x` from every list is equivalent to mapping into `H.deleteVertex x`. -/
theorem hasListHomomorphism_deleteVertex_iff {V C : Type*} [DecidableEq C]
    (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C) (x : C) :
    HasListHomomorphism G H (fun v => (L v).erase x) ↔
      HasListHomomorphism G (H.deleteVertex x)
        (fun v => ((L v).erase x).attach.map
          ⟨fun c => ⟨c.1, (Finset.mem_erase.mp c.2).1⟩,
            fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) := by
  simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
  constructor
  · rintro ⟨φ, h1, h2⟩
    refine ⟨fun v => ⟨φ v, (Finset.mem_erase.mp (h2 v)).1⟩, fun u v huv => h1 u v huv, fun v => ?_⟩
    rw [Finset.mem_map]
    exact ⟨⟨φ v, h2 v⟩, Finset.mem_attach _ _, rfl⟩
  · rintro ⟨ψ, h1, h2⟩
    refine ⟨fun v => (ψ v).1, fun u v huv => h1 u v huv, fun v => ?_⟩
    obtain ⟨⟨c, hc⟩, _, heq⟩ := Finset.mem_map.mp (h2 v)
    have : (ψ v).1 = c := congrArg Subtype.val heq.symm
    dsimp only; rwa [this]

private theorem cycle_edist_gt {k d : ℕ} (hk : 2 * d + 2 ≤ k) :
    (d : ℕ∞) < (LoopGraph.cycle k).edist ⟨0, by omega⟩ ⟨d + 1, by omega⟩ := by
  rw [LoopGraph.edist_eq]
  by_contra hle
  push Not at hle
  obtain ⟨w, hw⟩ := (LoopGraph.cycle k).toSimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle)
  have hlen : w.length ≤ d := by exact_mod_cast (hw ▸ hle : (w.length : ℕ∞) ≤ d)
  have hwalk_bound : ∀ {a b : Fin k} (wk : (LoopGraph.cycle k).toSimpleGraph.Walk a b),
      min b.val (k - b.val) ≤ min a.val (k - a.val) + wk.length := by
    intro a b wk
    induction wk with
    | nil => simp
    | @cons x y z hadj rest ih =>
      have hstep : min y.val (k - y.val) ≤ min x.val (k - x.val) + 1 := by
        have hcyc := ((LoopGraph.cycle_adj x y).mp hadj.2).2
        have hx := x.isLt; have hy := y.isLt
        rcases hcyc with h1 | h2
        · by_cases hx1 : x.val + 1 < k
          · rw [Nat.mod_eq_of_lt hx1] at h1; omega
          · have hxq : x.val = k - 1 := by omega
            rw [hxq, show k - 1 + 1 = k by omega, Nat.mod_self] at h1; omega
        · by_cases hy1 : y.val + 1 < k
          · rw [Nat.mod_eq_of_lt hy1] at h2; omega
          · have hyq : y.val = k - 1 := by omega
            rw [hyq, show k - 1 + 1 = k by omega, Nat.mod_self] at h2; omega
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hb := hwalk_bound w
  dsimp only at hb
  omega

private theorem twoLoopPath_edist_gt {k d : ℕ} (hk : d + 2 ≤ k) :
    (d : ℕ∞) < (LoopGraph.twoLoopPath k).edist ⟨0, by omega⟩ ⟨k - 1, by omega⟩ := by
  rw [LoopGraph.edist_eq]
  by_contra hle
  push Not at hle
  obtain ⟨w, hw⟩ := (LoopGraph.twoLoopPath k).toSimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle)
  have hlen : w.length ≤ d := by exact_mod_cast (hw ▸ hle : (w.length : ℕ∞) ≤ d)
  have hwalk_bound : ∀ {a b : Fin k} (wk : (LoopGraph.twoLoopPath k).toSimpleGraph.Walk a b),
      b.val ≤ a.val + wk.length := by
    intro a b wk
    induction wk with
    | nil => simp
    | @cons x y z hadj rest ih =>
      have hstep : y.val ≤ x.val + 1 := by
        rcases (LoopGraph.twoLoopPath_adj x y).mp hadj.2 with (h1 | h2) | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · exact absurd (Fin.ext (h1.trans h2.symm)) hadj.1
        · exact absurd (Fin.ext (by omega)) hadj.1
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hb := hwalk_bound w
  dsimp only at hb
  omega

private def rawRemapColors (q m : ℕ) (tbl : List ℕ) (r : RawInstance) : RawInstance :=
  (r.1, r.2.1,
    (List.range r.1).flatMap fun u =>
      (List.range m).map fun c => rawHasColor q r u (tbl.getD c 0))

private theorem computableInPolyTime_rawRemapColors (q m : ℕ) (tbl : List ℕ) :
    ComputableInPolyTime (rawRemapColors q m tbl) encRaw encRaw := by
  unfold rawRemapColors
  have hn : ComputableInPolyTime (fun r : RawInstance => r.1) encRaw encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encBits encBits)
  have hadj : ComputableInPolyTime (fun r : RawInstance => r.2.1) encRaw encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
  have hlist : ComputableInPolyTime
      (fun r : RawInstance =>
        (List.range r.1).flatMap fun u =>
          (List.range m).map fun c => rawHasColor q r u (tbl.getD c 0)) encRaw encBits := by
    refine ComputableInPolyTime.listToBits.comp ?_
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encBool)
      (ComputableInPolyTime.range.comp hn) ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
      (ComputableInPolyTime.const (List.range m)) ?_
    let e2 := encPair encRaw encUnary
    have hr := (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst e2 encUnary)
    have hu := (ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst e2 encUnary)
    have hc := ComputableInPolyTime.snd e2 encUnary
    have htbl : ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => tbl.getD p.2 0)
        (encPair e2 encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const tbl) hc 0
    exact computableInPolyTime_rawHasColor' q hr hu htbl
  exact hn.prod (hadj.prod hlist)

private def remapFinListGraph {q m : ℕ} (I : FinListGraph q) (f : Fin m → Fin q) :
    FinListGraph m where
  n := I.n
  adj := I.adj
  adj_symm := I.adj_symm
  adj_irrefl := I.adj_irrefl
  list u c := I.list u (f c)

private theorem rawRemapColors_toRaw {q m : ℕ} (I : FinListGraph q) (f : Fin m → Fin q) :
    rawRemapColors q m ((List.finRange m).map fun c => (f c).val) I.toRaw =
      (remapFinListGraph I f).toRaw := by
  have h1 : (rawRemapColors q m ((List.finRange m).map fun c => (f c).val) I.toRaw).1 =
      (remapFinListGraph I f).toRaw.1 := rfl
  have h2 : (rawRemapColors q m ((List.finRange m).map fun c => (f c).val) I.toRaw).2.1 =
      (remapFinListGraph I f).toRaw.2.1 := rfl
  refine Prod.ext h1 (Prod.ext h2 ?_)
  apply List.ext_getElem
  · rw [rawRemapColors, flatMap_range_map_range_length, toRaw_list_length]; rfl
  · intro idx hlt1 hlt2
    have hlen : (rawRemapColors q m ((List.finRange m).map fun c => (f c).val) I.toRaw).2.2.length =
        I.n * m := flatMap_range_map_range_length _ _ _
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      rw [hlen, Nat.mul_zero] at hlt1
      omega
    set u := idx / m
    set c := idx % m
    have hu : u < I.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hlen]; exact hlt1)
    have hc : c < m := Nat.mod_lt _ hm_pos
    have hidx : u * m + c = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx m
    have hget1 : (rawRemapColors q m ((List.finRange m).map fun c => (f c).val) I.toRaw).2.2.getD
        (u * m + c) false = I.list ⟨u, hu⟩ (f ⟨c, hc⟩) := by
      change rawHasColor m
        (rawRemapColors q m ((List.finRange m).map fun c => (f c).val) I.toRaw) u c = _
      rw [rawHasColor_eq_getD]
      unfold rawRemapColors
      dsimp only
      rw [toRaw_fst, flatMap_range_map_range_getD I.n m _ hu hc]
      have htbl : (((List.finRange m).map fun c => (f c).val).getD c 0) = (f ⟨c, hc⟩).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hc])]
        simp
      rw [htbl]
      exact toRaw_list_getD I ⟨u, hu⟩ (f ⟨c, hc⟩)
    have hget2 : (remapFinListGraph I f).toRaw.2.2.getD (u * m + c) false =
        I.list ⟨u, hu⟩ (f ⟨c, hc⟩) := toRaw_list_getD (remapFinListGraph I f) ⟨u, hu⟩ ⟨c, hc⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hget1 hget2
    simp only [Option.getD_some] at hget1 hget2
    simpa only [hidx] using hget1.trans hget2.symm

/-- Polynomial-time transfer of `ListHColoringDiamEq` and `ListHColoringDiamLe` across target
graph isomorphisms. -/
theorem mem_P_of_iso {q₁ q₂ d : ℕ} {H₁ : LoopGraph (Fin q₁)} {H₂ : LoopGraph (Fin q₂)}
    (e : H₁.Iso H₂) (exactDiam : Bool)
    (hP : (if exactDiam then ListHColoringDiamEq H₂ d else ListHColoringDiamLe H₂ d) ∈
      P (FinListGraph.enc q₂)) :
    (if exactDiam then ListHColoringDiamEq H₁ d else ListHColoringDiamLe H₁ d) ∈
      P (FinListGraph.enc q₁) := by
  obtain ⟨f, hf_poly, hf_spec⟩ := hP
  let tbl : List ℕ := (List.finRange q₂).map fun c => (e.toEquiv.symm c).val
  have hg_poly : ComputableInPolyTime (fun I : FinListGraph q₁ =>
      f (remapFinListGraph I e.toEquiv.symm)) (FinListGraph.enc q₁) encBool := by
    have hraw : ComputableInPolyTime (rawRemapColors q₁ q₂ tbl) encRaw encRaw :=
      computableInPolyTime_rawRemapColors q₁ q₂ tbl
    have hf_raw : ComputableInPolyTime
        (fun I : FinListGraph q₁ => f (remapFinListGraph I e.toEquiv.symm))
        (FinListGraph.enc q₁) encBool := by
      have h1 : ComputableInPolyTime (fun I : FinListGraph q₁ => remapFinListGraph I e.toEquiv.symm)
          (FinListGraph.enc q₁) (FinListGraph.enc q₂) := by
        obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := hraw
        refine ⟨t, s, ht, hs, k, St, hfin, tm, fun I => ?_⟩
        have h := htm I.toRaw
        have heq : rawRemapColors q₁ q₂ tbl I.toRaw = (remapFinListGraph I e.toEquiv.symm).toRaw :=
          rawRemapColors_toRaw I e.toEquiv.symm
        rw [heq] at h
        simpa only [FinListGraph.enc_apply] using h
      exact hf_poly.comp h1
    exact hf_raw
  refine ⟨fun I => f (remapFinListGraph I e.toEquiv.symm), hg_poly, fun I => ?_⟩
  rw [← hf_spec (remapFinListGraph I e.toEquiv.symm)]
  have hhom : HasListHomomorphism I.toSimpleGraph H₁ I.listFinset ↔
      HasListHomomorphism (remapFinListGraph I e.toEquiv.symm).toSimpleGraph H₂
        (remapFinListGraph I e.toEquiv.symm).listFinset := by
    rw [hasListHomomorphism_iso_iff I.toSimpleGraph e I.listFinset]
    have hL : (fun v => (I.listFinset v).map e.toEquiv.toEmbedding) =
        (remapFinListGraph I e.toEquiv.symm).listFinset := by
      funext v; ext c
      simp only [Finset.mem_map, FinListGraph.mem_listFinset, Equiv.toEmbedding_apply,
        remapFinListGraph]
      exact ⟨fun ⟨a, ha, h⟩ => by rw [← h, Equiv.symm_apply_apply]; exact ha,
        fun hc => ⟨e.toEquiv.symm c, hc, Equiv.apply_symm_apply _ _⟩⟩
    rw [hL]; rfl
  cases exactDiam
  · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe]
    exact and_congr Iff.rfl hhom
  · simp only [ite_true, mem_listHColoringDiamEq]
    exact and_congr Iff.rfl hhom

/-- Polynomial-time solver for `List C_k-Coloring` on graphs of diameter `≤ d` or `= d`
(`1 ≤ d ≤ 3`) whenever `k ≥ 2d + 2` (by distance-splitting into `P_{k-1}`). -/
theorem listHColoringDiam_cycle_mem_P {k d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hk : 2 * d + 2 ≤ k) (exactDiam : Bool) :
    (if exactDiam then ListHColoringDiamEq (LoopGraph.cycle k) d
     else ListHColoringDiamLe (LoopGraph.cycle k) d) ∈ P (FinListGraph.enc k) := by
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨d + 1, by omega⟩
  let fx : Fin (k - 1) → Fin k := fun c => ⟨(c.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let fy : Fin (k - 1) → Fin k := fun c => ⟨(d + 2 + c.val) % k, Nat.mod_lt _ (by omega)⟩
  let tblX : List ℕ := (List.finRange (k - 1)).map fun c => (fx c).val
  let tblY : List ℕ := (List.finRange (k - 1)).map fun c => (fy c).val
  let diamChk : RawInstance → Bool :=
    fun r => if exactDiam then rawCheckDiamEq d r else rawCheckDiamLe d r
  have hdiamChk : ComputableInPolyTime diamChk encRaw encBool := by
    cases exactDiam
    · exact computableInPolyTime_rawCheckDiamLe d
    · exact computableInPolyTime_rawCheckDiamEq d
  let solver : RawInstance → Bool := fun r =>
    diamChk r &&
      (rawSolvePathFamily (k - 1) true (rawRemapColors k (k - 1) tblX r) ||
        rawSolvePathFamily (k - 1) true (rawRemapColors k (k - 1) tblY r))
  have hsolver : ComputableInPolyTime solver encRaw encBool :=
    ComputableInPolyTime.bool_and.comp
      (hdiamChk.prod (ComputableInPolyTime.bool_or.comp
        (((computableInPolyTime_rawSolvePathFamily (k - 1) true).comp
            (computableInPolyTime_rawRemapColors k (k - 1) tblX)).prod
          ((computableInPolyTime_rawSolvePathFamily (k - 1) true).comp
            (computableInPolyTime_rawRemapColors k (k - 1) tblY)))))
  refine mem_P_of_raw hsolver fun I => ?_
  have hhom_shift : ∀ (shift : ℕ) (hshift : shift < k),
      let f : Fin (k - 1) → Fin k := fun c => ⟨(shift + 1 + c.val) % k, Nat.mod_lt _ (by omega)⟩
      HasListHomomorphism I.toSimpleGraph (LoopGraph.cycle k)
          (fun v => (I.listFinset v).erase ⟨shift, hshift⟩) ↔
        HasListHomomorphism (remapFinListGraph I f).toSimpleGraph (LoopGraph.path (k - 1))
          (remapFinListGraph I f).listFinset := by
    intro shift hshift f
    have hfinj : Function.Injective f := fun a b h => by
      have hv := congrArg Fin.val h
      dsimp [f] at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases h1 : shift + 1 + a.val < k <;> by_cases h2 : shift + 1 + b.val < k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1, show shift + 1 + b.val = (shift + 1 + b.val - k) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt h2, show shift + 1 + a.val = (shift + 1 + a.val - k) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show shift + 1 + a.val = (shift + 1 + a.val - k) + k by omega,
          show shift + 1 + b.val = (shift + 1 + b.val - k) + k by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
    have hfne : ∀ a : Fin (k - 1), f a ≠ ⟨shift, hshift⟩ := fun a h => by
      have hv := congrArg Fin.val h; dsimp [f] at hv; have ha := a.isLt
      by_cases h1 : shift + 1 + a.val < k
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show shift + 1 + a.val = (shift + 1 + a.val - k) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hfsurj : ∀ z : Fin k, z ≠ ⟨shift, hshift⟩ → ∃ a : Fin (k - 1), f a = z := fun z hz => by
      have hzne : z.val ≠ shift := fun h => hz (Fin.ext h)
      have hzlt := z.isLt
      by_cases hgt : shift < z.val
      · refine ⟨⟨z.val - shift - 1, by omega⟩, Fin.ext ?_⟩
        dsimp [f]; rw [show shift + 1 + (z.val - shift - 1) = z.val by omega, Nat.mod_eq_of_lt hzlt]
      · refine ⟨⟨z.val + k - shift - 1, by omega⟩, Fin.ext ?_⟩
        dsimp [f]
        rw [show shift + 1 + (z.val + k - shift - 1) = z.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hzlt]
    have hadj_f : ∀ a b : Fin (k - 1),
        (LoopGraph.cycle k).Adj (f a) (f b) ↔ (LoopGraph.path (k - 1)).Adj a b := fun a b => by
      rw [LoopGraph.cycle_adj, LoopGraph.path_adj]
      have ha := a.isLt; have hb := b.isLt
      have hmod_step : ∀ c : Fin (k - 1),
          ((f c).val + 1) % k = (shift + 1 + (c.val + 1)) % k := fun c => by
        dsimp [f]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · rw [hmod_step a] at h1
          have h1' : (shift + 1 + (a.val + 1)) % k = (shift + 1 + b.val) % k := h1
          by_cases ha_top : a.val + 1 = k - 1
          · rw [ha_top, show shift + 1 + (k - 1) = shift + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hshift] at h1'
            exact absurd (Fin.ext h1'.symm) (hfne b)
          · have : f ⟨a.val + 1, by omega⟩ = f b := Fin.ext h1'
            left; exact congrArg Fin.val (hfinj this)
        · rw [hmod_step b] at h2
          have h2' : (shift + 1 + (b.val + 1)) % k = (shift + 1 + a.val) % k := h2
          by_cases hb_top : b.val + 1 = k - 1
          · rw [hb_top, show shift + 1 + (k - 1) = shift + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hshift] at h2'
            exact absurd (Fin.ext h2'.symm) (hfne a)
          · have : f ⟨b.val + 1, by omega⟩ = f a := Fin.ext h2'
            right; exact congrArg Fin.val (hfinj this)
      · rintro (h1 | h2)
        · refine ⟨fun h => by have := congrArg Fin.val (hfinj h); omega, Or.inl ?_⟩
          rw [hmod_step a, h1]
        · refine ⟨fun h => by have := congrArg Fin.val (hfinj h); omega, Or.inr ?_⟩
          rw [hmod_step b, h2]
    simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
    constructor
    · rintro ⟨φ, h1, h2⟩
      have hex : ∀ v, ∃ a : Fin (k - 1), f a = φ v := fun v =>
        hfsurj (φ v) (Finset.mem_erase.mp (h2 v)).1
      choose ψ hψ using hex
      refine ⟨ψ, fun u v huv => (hadj_f _ _).mp (by rw [hψ u, hψ v]; exact h1 u v huv), fun v => ?_⟩
      rw [FinListGraph.mem_listFinset]
      change I.list v (f (ψ v)) = true
      rw [hψ v]
      exact (FinListGraph.mem_listFinset _ _ _).mp (Finset.mem_erase.mp (h2 v)).2
    · rintro ⟨ψ, h1, h2⟩
      refine ⟨fun v => f (ψ v), fun u v huv => (hadj_f _ _).mpr (h1 u v huv), fun v => ?_⟩
      rw [Finset.mem_erase, FinListGraph.mem_listFinset]
      exact ⟨hfne (ψ v), (FinListGraph.mem_listFinset (remapFinListGraph I f) v (ψ v)).mp (h2 v)⟩
  have hx_iff : rawSolvePathFamily (k - 1) true (rawRemapColors k (k - 1) tblX I.toRaw) = true ↔
      HasListHomomorphism I.toSimpleGraph (LoopGraph.cycle k)
        (fun v => (I.listFinset v).erase x) := by
    have hfx_eq : fx = fun c : Fin (k - 1) => ⟨(0 + 1 + c.val) % k, Nat.mod_lt _ (by omega)⟩ := by
      funext c; ext; dsimp [fx]; congr 1; omega
    rw [show tblX = (List.finRange (k - 1)).map fun c => (fx c).val from rfl,
      rawRemapColors_toRaw I fx, rawSolvePathFamily_eq_true_iff (by omega) true]
    simp only [ite_true]
    rw [hfx_eq]
    exact (hhom_shift 0 (by omega)).symm
  have hy_iff : rawSolvePathFamily (k - 1) true (rawRemapColors k (k - 1) tblY I.toRaw) = true ↔
      HasListHomomorphism I.toSimpleGraph (LoopGraph.cycle k)
        (fun v => (I.listFinset v).erase y) := by
    have hfy_eq : fy =
        fun c : Fin (k - 1) => ⟨((d + 1) + 1 + c.val) % k, Nat.mod_lt _ (by omega)⟩ := by
      funext c; ext; dsimp [fy]
    rw [show tblY = (List.finRange (k - 1)).map fun c => (fy c).val from rfl,
      rawRemapColors_toRaw I fy, rawSolvePathFamily_eq_true_iff (by omega) true]
    simp only [ite_true]
    rw [hfy_eq]
    exact (hhom_shift (d + 1) (by omega)).symm
  dsimp only [solver]
  rw [Bool.and_eq_true, Bool.or_eq_true, hx_iff, hy_iff]
  cases exactDiam
  · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe, diamChk,
      rawCheckDiamLe_eq_true_iff I hd3]
    constructor
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.cycle k)
        I.listFinset hd (cycle_edist_gt hk)).mp hh⟩
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.cycle k)
        I.listFinset hd (cycle_edist_gt hk)).mpr hh⟩
  · simp only [ite_true, mem_listHColoringDiamEq, diamChk,
      rawCheckDiamEq_eq_true_iff I hd1 hd3]
    constructor
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.cycle k)
        I.listFinset hd.le (cycle_edist_gt hk)).mp hh⟩
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.cycle k)
        I.listFinset hd.le (cycle_edist_gt hk)).mpr hh⟩

/-- Polynomial-time solver for `List P*_k-Coloring` on graphs of diameter `≤ d` or `= d`
(`1 ≤ d ≤ 3`) whenever `k ≥ d + 2` (by distance-splitting into `oneLoopPath (k - 1)`). -/
theorem listHColoringDiam_twoLoopPath_mem_P {k d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hk : d + 2 ≤ k) (exactDiam : Bool) :
    (if exactDiam then ListHColoringDiamEq (LoopGraph.twoLoopPath k) d
     else ListHColoringDiamLe (LoopGraph.twoLoopPath k) d) ∈ P (FinListGraph.enc k) := by
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨k - 1, by omega⟩
  let fx : Fin (k - 1) → Fin k := fun c => ⟨k - 1 - c.val, by omega⟩
  let fy : Fin (k - 1) → Fin k := fun c => ⟨c.val, by omega⟩
  let tblX : List ℕ := (List.finRange (k - 1)).map fun c => (fx c).val
  let tblY : List ℕ := (List.finRange (k - 1)).map fun c => (fy c).val
  let diamChk : RawInstance → Bool :=
    fun r => if exactDiam then rawCheckDiamEq d r else rawCheckDiamLe d r
  have hdiamChk : ComputableInPolyTime diamChk encRaw encBool := by
    cases exactDiam
    · exact computableInPolyTime_rawCheckDiamLe d
    · exact computableInPolyTime_rawCheckDiamEq d
  let solver : RawInstance → Bool := fun r =>
    diamChk r &&
      (rawSolvePathFamily (k - 1) false (rawRemapColors k (k - 1) tblX r) ||
        rawSolvePathFamily (k - 1) false (rawRemapColors k (k - 1) tblY r))
  have hsolver : ComputableInPolyTime solver encRaw encBool :=
    ComputableInPolyTime.bool_and.comp
      (hdiamChk.prod (ComputableInPolyTime.bool_or.comp
        (((computableInPolyTime_rawSolvePathFamily (k - 1) false).comp
            (computableInPolyTime_rawRemapColors k (k - 1) tblX)).prod
          ((computableInPolyTime_rawSolvePathFamily (k - 1) false).comp
            (computableInPolyTime_rawRemapColors k (k - 1) tblY)))))
  refine mem_P_of_raw hsolver fun I => ?_
  have hx_iff : rawSolvePathFamily (k - 1) false (rawRemapColors k (k - 1) tblX I.toRaw) = true ↔
      HasListHomomorphism I.toSimpleGraph (LoopGraph.twoLoopPath k)
        (fun v => (I.listFinset v).erase x) := by
    rw [show tblX = (List.finRange (k - 1)).map fun c => (fx c).val from rfl,
      rawRemapColors_toRaw I fx, rawSolvePathFamily_eq_true_iff (by omega) false]
    simp only [Bool.false_eq_true, ite_false]
    have hadj : ∀ a b : Fin (k - 1),
        (LoopGraph.twoLoopPath k).Adj (fx a) (fx b) ↔ (LoopGraph.oneLoopPath (k - 1)).Adj a b := by
      intro a b
      rw [LoopGraph.twoLoopPath_adj, LoopGraph.oneLoopPath_adj]
      have ha := a.isLt; have hb := b.isLt; dsimp [fx]; omega
    simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
    constructor
    · rintro ⟨ψ, h1, h2⟩
      refine ⟨fun v => fx (ψ v), fun u v huv => (hadj _ _).mpr (h1 u v huv), fun v => ?_⟩
      rw [Finset.mem_erase, FinListGraph.mem_listFinset]
      refine ⟨fun h => by
          have := congrArg Fin.val h; dsimp [fx, x] at this; have := (ψ v).isLt; omega,
        (FinListGraph.mem_listFinset (remapFinListGraph I fx) v (ψ v)).mp (h2 v)⟩
    · rintro ⟨φ, h1, h2⟩
      have hpos : ∀ v, 1 ≤ (φ v).val := fun v => by
        have hne := (Finset.mem_erase.mp (h2 v)).1
        have : (φ v).val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      refine ⟨fun v => ⟨k - 1 - (φ v).val, by have := hpos v; omega⟩,
        fun u v huv => ?_, fun v => ?_⟩
      · refine (hadj _ _).mp ?_
        have hfx : ∀ w, fx ⟨k - 1 - (φ w).val, by have := hpos w; omega⟩ = φ w := fun w =>
          Fin.ext (by dsimp [fx]; have := (φ w).isLt; omega)
        rw [hfx u, hfx v]; exact h1 u v huv
      · rw [FinListGraph.mem_listFinset]
        change I.list v (fx ⟨k - 1 - (φ v).val, by have := hpos v; omega⟩) = true
        have hfx : fx ⟨k - 1 - (φ v).val, by have := hpos v; omega⟩ = φ v :=
          Fin.ext (by dsimp [fx]; have := (φ v).isLt; omega)
        rw [hfx]
        exact (FinListGraph.mem_listFinset _ _ _).mp (Finset.mem_erase.mp (h2 v)).2
  have hy_iff : rawSolvePathFamily (k - 1) false (rawRemapColors k (k - 1) tblY I.toRaw) = true ↔
      HasListHomomorphism I.toSimpleGraph (LoopGraph.twoLoopPath k)
        (fun v => (I.listFinset v).erase y) := by
    rw [show tblY = (List.finRange (k - 1)).map fun c => (fy c).val from rfl,
      rawRemapColors_toRaw I fy, rawSolvePathFamily_eq_true_iff (by omega) false]
    simp only [Bool.false_eq_true, ite_false]
    have hadj : ∀ a b : Fin (k - 1),
        (LoopGraph.twoLoopPath k).Adj (fy a) (fy b) ↔ (LoopGraph.oneLoopPath (k - 1)).Adj a b := by
      intro a b
      rw [LoopGraph.twoLoopPath_adj, LoopGraph.oneLoopPath_adj]
      have ha := a.isLt; have hb := b.isLt; dsimp [fy]; omega
    simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
    constructor
    · rintro ⟨ψ, h1, h2⟩
      refine ⟨fun v => fy (ψ v), fun u v huv => (hadj _ _).mpr (h1 u v huv), fun v => ?_⟩
      rw [Finset.mem_erase, FinListGraph.mem_listFinset]
      refine ⟨fun h => by
          have := congrArg Fin.val h; dsimp [fy, y] at this; have := (ψ v).isLt; omega,
        (FinListGraph.mem_listFinset (remapFinListGraph I fy) v (ψ v)).mp (h2 v)⟩
    · rintro ⟨φ, h1, h2⟩
      have hlt : ∀ v, (φ v).val < k - 1 := fun v => by
        have hne := (Finset.mem_erase.mp (h2 v)).1
        have : (φ v).val ≠ k - 1 := fun h => hne (Fin.ext h)
        have := (φ v).isLt; omega
      refine ⟨fun v => ⟨(φ v).val, hlt v⟩, fun u v huv => (hadj _ _).mp (h1 u v huv), fun v => ?_⟩
      rw [FinListGraph.mem_listFinset]
      exact (FinListGraph.mem_listFinset I v (φ v)).mp (Finset.mem_erase.mp (h2 v)).2
  dsimp only [solver]
  rw [Bool.and_eq_true, Bool.or_eq_true, hx_iff, hy_iff]
  cases exactDiam
  · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe, diamChk,
      rawCheckDiamLe_eq_true_iff I hd3]
    constructor
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.twoLoopPath k)
        I.listFinset hd (twoLoopPath_edist_gt hk)).mp hh⟩
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.twoLoopPath k)
        I.listFinset hd (twoLoopPath_edist_gt hk)).mpr hh⟩
  · simp only [ite_true, mem_listHColoringDiamEq, diamChk,
      rawCheckDiamEq_eq_true_iff I hd1 hd3]
    constructor
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.twoLoopPath k)
        I.listFinset hd.le (twoLoopPath_edist_gt hk)).mp hh⟩
    · rintro ⟨hd, hh⟩
      exact ⟨hd, (hasListHomomorphism_split_of_edist_gt I.toSimpleGraph (LoopGraph.twoLoopPath k)
        I.listFinset hd.le (twoLoopPath_edist_gt hk)).mpr hh⟩


end FamilyH

end Papers.arxiv_2104_13860
