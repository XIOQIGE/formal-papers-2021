module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2112_03605.EdgeRemovalEmbeddingCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 3.2: Edge Removal for Embedding

Flat `FinLTS` serialization `edgeEmbFinLTS`, exact isomorphism `edgeEmbFinLTS_equiv`,
polynomial-time computability `computableInPolyTime_edgeEmbFinLTS`, and **Theorem
`the:edge_removal_embedding`**: `EdgeRemovalEmbedding` is `NP`-complete.

## Main definitions

* `edgeEmbFinLTS`: flat `FinLTS` serialization of the Section 3.2 / 5.2 gadget LTS.
* `edgeEmbReduce`: polynomial-time reduction from `HittingSet` to edge/state removal for embedding.

## Main results

* `edgeEmbFinLTS_equiv`: `edgeEmbFinLTS H` is well-formed, reachable, and isomorphic to
  `eeDetLTS` whenever `H` is hittable.
* `computableInPolyTime_edgeEmbFinLTS`: polynomial-time computability of `edgeEmbFinLTS`.
* `edgeRemoval_embedding_npComplete`: **Theorem `the:edge_removal_embedding`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
/-! ### Flat `FinLTS` serialization, exact isomorphism, and polynomial-time computability -/

/-- State offset of the `i`-th family of `T_{i,j}` gadgets in `edgeEmbFinLTS`. -/
@[expose] def eeTBase (n : ℕ) (Cs : List (List ℕ)) (i : ℕ) : ℕ :=
  (n + 1) * ((Cs.take i).map (·.length + 2)).sum

/-- Total number of `T_{i,j}` states in `edgeEmbFinLTS`. -/
@[expose] def eeTotalT (n : ℕ) (Cs : List (List ℕ)) : ℕ :=
  (n + 1) * (Cs.map (·.length + 2)).sum

/-- State offset of the `i`-th family of `D_{i,j}` gadgets in `edgeEmbFinLTS`. -/
@[expose] def eeDBase (n : ℕ) (Cs : List (List ℕ)) (i : ℕ) : ℕ :=
  (n + 1) * ((Cs.take i).map (·.length + 1)).sum

/-- Total number of `D_{i,j}` states in `edgeEmbFinLTS`. -/
@[expose] def eeTotalD (n : ℕ) (Cs : List (List ℕ)) : ℕ :=
  (n + 1) * (Cs.map (·.length + 1)).sum

/-- Flat state index of `t(i, j, k)` in `edgeEmbFinLTS`. -/
@[expose] def eeIdxT (n : ℕ) (Cs : List (List ℕ)) (i j k : ℕ) : ℕ :=
  1 + eeTBase n Cs i + j * ((Cs.getD i []).length + 2) + k

/-- Flat state index of `d(i, j, k)` in `edgeEmbFinLTS`. -/
@[expose] def eeIdxD (n : ℕ) (Cs : List (List ℕ)) (i j k : ℕ) : ℕ :=
  1 + eeTotalT n Cs + eeDBase n Cs i + j * ((Cs.getD i []).length + 1) + k

/-- Flat state index of `f(r, b)` in `edgeEmbFinLTS`. -/
@[expose] def eeIdxF (n : ℕ) (Cs : List (List ℕ)) (r b : ℕ) : ℕ :=
  1 + eeTotalT n Cs + eeTotalD n Cs + 2 * r + b

/-- Flat `FinLTS` serialization of the Section 3.2 / 5.2 gadget LTS. -/
@[expose] def edgeEmbFinLTS (H : HittingSetSystem) : FinLTS :=
  let n := H.numElements
  let Cs := cleanHSSets H
  let m := Cs.length
  let totalT := eeTotalT n Cs
  let totalD := eeTotalD n Cs
  let initEdges : List FinEdge :=
    ((List.range m).flatMap fun i =>
      (List.range (n + 1)).map fun j =>
        (0, n + 1 + m + i * (n + 1) + j, eeIdxT n Cs i j 0)) ++
    ((List.range m).flatMap fun i =>
      (List.range (n + 1)).map fun j =>
        (0, n + 1 + m + m * (n + 1) + i * (n + 1) + j, eeIdxD n Cs i j 0)) ++
    ((List.range n).map fun r =>
      (0, n + 1 + m + 2 * m * (n + 1) + r, eeIdxF n Cs r 0))
  let tEdges : List FinEdge :=
    (List.range m).flatMap fun i =>
      let C := Cs.getD i []
      (List.range (n + 1)).flatMap fun j =>
        (List.range (C.length + 1)).map fun k =>
          let ev := if k = 0 then n + 1 + i else C.getD (k - 1) 0
          (eeIdxT n Cs i j k, ev, eeIdxT n Cs i j (k + 1))
  let dEdges : List FinEdge :=
    (List.range m).flatMap fun i =>
      let C := Cs.getD i []
      (List.range (n + 1)).flatMap fun j =>
        (List.range (C.length + 1)).map fun k =>
          if k < C.length then
            (eeIdxD n Cs i j k, n, eeIdxD n Cs i j (k + 1))
          else
            (eeIdxD n Cs i j k, n + 1 + i, eeIdxD n Cs i j 0)
  let fEdges : List FinEdge :=
    (List.range n).flatMap fun r =>
      [(eeIdxF n Cs r 0, r, eeIdxF n Cs r 1), (eeIdxF n Cs r 0, n, eeIdxF n Cs r 1)]
  { numStates := 1 + totalT + totalD + 2 * n
    numEvents := 2 * n + 1 + m + 2 * m * (n + 1)
    init := 0
    edges := initEdges ++ tEdges ++ dEdges ++ fEdges }

private lemma eeBase_succ (c : ℕ) (n : ℕ) (Cs : List (List ℕ)) {i : ℕ} (hi : i < Cs.length) :
    (n + 1) * ((Cs.take (i + 1)).map (·.length + c)).sum =
      (n + 1) * ((Cs.take i).map (·.length + c)).sum + (n + 1) * (Cs[i].length + c) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton, Nat.mul_add]

private lemma eeBase_mono (c : ℕ) (n : ℕ) (Cs : List (List ℕ)) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    (n + 1) * ((Cs.take i₁).map (·.length + c)).sum ≤
      (n + 1) * ((Cs.take i₂).map (·.length + c)).sum := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < Cs.length
    · rw [eeBase_succ c n Cs hm]; omega
    · rw [List.take_of_length_le (show Cs.length ≤ m + 1 by omega)]
      rw [List.take_of_length_le (show Cs.length ≤ m by omega)] at ih
      exact ih

private lemma eeIdx_lt_total {c n : ℕ} {Cs : List (List ℕ)} {i j k : ℕ}
    (hi : i < Cs.length) (hj : j < n + 1) (hk : k < Cs[i].length + c) :
    (n + 1) * ((Cs.take i).map (·.length + c)).sum + j * ((Cs.getD i []).length + c) + k <
      (n + 1) * (Cs.map (·.length + c)).sum := by
  rw [List.getD_eq_getElem _ _ hi]
  have hstep : (j + 1) * (Cs[i].length + c) ≤ (n + 1) * (Cs[i].length + c) :=
    Nat.mul_le_mul_right _ hj
  have hexp : (j + 1) * (Cs[i].length + c) = j * (Cs[i].length + c) + (Cs[i].length + c) := by ring
  have hle : (n + 1) * ((Cs.take (i + 1)).map (·.length + c)).sum ≤
      (n + 1) * ((Cs.take Cs.length).map (·.length + c)).sum :=
    eeBase_mono c n Cs hi
  rw [eeBase_succ c n Cs hi, List.take_length] at hle
  omega

private lemma eeIdx_inj {c n : ℕ} {Cs : List (List ℕ)} {i₁ i₂ j₁ j₂ k₁ k₂ : ℕ}
    (hi₁ : i₁ < Cs.length) (hi₂ : i₂ < Cs.length)
    (hj₁ : j₁ < n + 1) (hj₂ : j₂ < n + 1)
    (hk₁ : k₁ < Cs[i₁].length + c) (hk₂ : k₂ < Cs[i₂].length + c)
    (heq : (n + 1) * ((Cs.take i₁).map (·.length + c)).sum +
        j₁ * ((Cs.getD i₁ []).length + c) + k₁ =
      (n + 1) * ((Cs.take i₂).map (·.length + c)).sum +
        j₂ * ((Cs.getD i₂ []).length + c) + k₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at heq
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (j₁ + 1) * (Cs[i₁].length + c) ≤ (n + 1) * (Cs[i₁].length + c) :=
        Nat.mul_le_mul_right _ hj₁
      have h2 : (j₁ + 1) * (Cs[i₁].length + c) = j₁ * (Cs[i₁].length + c) + (Cs[i₁].length + c) :=
        by ring
      have h3 := eeBase_mono c n Cs hlt
      rw [eeBase_succ c n Cs hi₁] at h3
      omega
    · have h1 : (j₂ + 1) * (Cs[i₂].length + c) ≤ (n + 1) * (Cs[i₂].length + c) :=
        Nat.mul_le_mul_right _ hj₂
      have h2 : (j₂ + 1) * (Cs[i₂].length + c) = j₂ * (Cs[i₂].length + c) + (Cs[i₂].length + c) :=
        by ring
      have h3 := eeBase_mono c n Cs hgt
      rw [eeBase_succ c n Cs hi₂] at h3
      omega
  subst hi_eq
  have hrem : j₁ * (Cs[i₁].length + c) + k₁ = j₂ * (Cs[i₁].length + c) + k₂ := by omega
  have hw : 0 < Cs[i₁].length + c := by omega
  have hj_eq : j₁ = j₂ := by
    rw [mul_comm j₁, mul_comm j₂] at hrem
    have hdiv := congrArg (· / (Cs[i₁].length + c)) hrem
    rw [Nat.mul_add_div hw, Nat.mul_add_div hw, Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂] at hdiv
    simpa using hdiv
  exact ⟨rfl, hj_eq, by subst hj_eq; omega⟩

/-- Canonical flat state index bijection for `edgeEmbFinLTS H`. -/
@[expose] def eeStateToFin (H : HittingSetSystem) :
    EEState H.numElements (cleanHSSets H) → Fin (edgeEmbFinLTS H).numStates
  | .init => ⟨0, by simp only [edgeEmbFinLTS]; omega⟩
  | .t i j k =>
    ⟨eeIdxT H.numElements (cleanHSSets H) i.1 j.1 k.1, by
      have h := eeIdx_lt_total (c := 2) i.2 j.2 k.2
      simp only [edgeEmbFinLTS, eeIdxT, eeTBase, eeTotalT] at h ⊢; omega⟩
  | .d i j k =>
    ⟨eeIdxD H.numElements (cleanHSSets H) i.1 j.1 k.1, by
      have h := eeIdx_lt_total (c := 1) i.2 j.2 k.2
      simp only [edgeEmbFinLTS, eeIdxD, eeDBase, eeTotalD] at h ⊢; omega⟩
  | .f r b =>
    ⟨eeIdxF H.numElements (cleanHSSets H) r.1 b.1, by
      simp only [edgeEmbFinLTS, eeIdxF]; omega⟩

theorem eeStateToFin_f_val (H : HittingSetSystem) (r : Fin H.numElements) (b : Fin 2) :
    (eeStateToFin H (.f r b)).1 = eeIdxF H.numElements (cleanHSSets H) r.1 b.1 :=
  rfl

/-- Canonical flat event index bijection for `edgeEmbFinLTS H`. -/
@[expose] def eeEventToFin (H : HittingSetSystem) :
    EEEvent H.numElements (cleanHSSets H) → Fin (edgeEmbFinLTS H).numEvents
  | .var r => ⟨r.1, by simp only [edgeEmbFinLTS]; omega⟩
  | .a => ⟨H.numElements, by simp only [edgeEmbFinLTS]; omega⟩
  | .kEv i => ⟨H.numElements + 1 + i.1, by simp only [edgeEmbFinLTS]; omega⟩
  | .u i j =>
    ⟨H.numElements + 1 + (cleanHSSets H).length + i.1 * (H.numElements + 1) + j.1, by
      have hmul : (i.1 + 1) * (H.numElements + 1) ≤
          (cleanHSSets H).length * (H.numElements + 1) := Nat.mul_le_mul_right _ i.2
      have hexp : (i.1 + 1) * (H.numElements + 1) =
          i.1 * (H.numElements + 1) + (H.numElements + 1) := by ring
      have h2 : 2 * (cleanHSSets H).length * (H.numElements + 1) =
          (cleanHSSets H).length * (H.numElements + 1) +
            (cleanHSSets H).length * (H.numElements + 1) := by ring
      simp only [edgeEmbFinLTS]; omega⟩
  | .v i j =>
    ⟨H.numElements + 1 + (cleanHSSets H).length +
        (cleanHSSets H).length * (H.numElements + 1) + i.1 * (H.numElements + 1) + j.1, by
      have hmul : (i.1 + 1) * (H.numElements + 1) ≤
          (cleanHSSets H).length * (H.numElements + 1) := Nat.mul_le_mul_right _ i.2
      have hexp : (i.1 + 1) * (H.numElements + 1) =
          i.1 * (H.numElements + 1) + (H.numElements + 1) := by ring
      have h2 : 2 * (cleanHSSets H).length * (H.numElements + 1) =
          (cleanHSSets H).length * (H.numElements + 1) +
            (cleanHSSets H).length * (H.numElements + 1) := by ring
      simp only [edgeEmbFinLTS]; omega⟩
  | .w r =>
    ⟨H.numElements + 1 + (cleanHSSets H).length +
        2 * (cleanHSSets H).length * (H.numElements + 1) + r.1, by
      simp only [edgeEmbFinLTS]; omega⟩

private lemma eeStateToFin_bijective (H : HittingSetSystem) :
    Function.Bijective (eeStateToFin H) := by
  let n := H.numElements
  let Cs := cleanHSSets H
  have hinj : Function.Injective (eeStateToFin H) := by
    intro s₁ s₂ heq
    have hval := congrArg Fin.val heq
    cases s₁ <;> cases s₂ <;> simp only [eeStateToFin, eeIdxT, eeIdxD, eeIdxF] at hval
    all_goals try rfl
    · have := eeIdx_lt_total (c := 2) ‹Fin (cleanHSSets H).length›.2
        ‹Fin (H.numElements + 1)›.2 ‹Fin _›.2
      dsimp only [n, Cs, eeTBase, eeTotalT] at *; omega
    · have := eeIdx_lt_total (c := 1) ‹Fin (cleanHSSets H).length›.2
        ‹Fin (H.numElements + 1)›.2 ‹Fin _›.2
      dsimp only [n, Cs, eeDBase, eeTotalD] at *; omega
    · omega
    · have := eeIdx_lt_total (c := 2) ‹Fin (cleanHSSets H).length›.2
        ‹Fin (H.numElements + 1)›.2 ‹Fin _›.2
      dsimp only [n, Cs, eeTBase, eeTotalT] at *; omega
    · rename_i i₁ j₁ k₁ i₂ j₂ k₂
      obtain ⟨hi, hj, hk⟩ := eeIdx_inj (c := 2) i₁.2 i₂.2 j₁.2 j₂.2 k₁.2 k₂.2
        (by dsimp only [n, Cs, eeTBase] at hval; omega)
      have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      exact congrArg₂ (EEState.t i₁) (Fin.ext hj) (Fin.ext hk)
    · rename_i i₁ j₁ k₁ i₂ j₂ k₂
      have := eeIdx_lt_total (c := 2) i₁.2 j₁.2 k₁.2
      dsimp only [n, Cs, eeTBase, eeTotalT] at *; omega
    · rename_i i₁ j₁ k₁ r₂ b₂
      have := eeIdx_lt_total (c := 2) i₁.2 j₁.2 k₁.2
      dsimp only [n, Cs, eeTBase, eeTotalT] at *; omega
    · omega
    · rename_i i₁ j₁ k₁ i₂ j₂ k₂
      have := eeIdx_lt_total (c := 2) i₂.2 j₂.2 k₂.2
      dsimp only [n, Cs, eeTBase, eeTotalT] at *; omega
    · rename_i i₁ j₁ k₁ i₂ j₂ k₂
      obtain ⟨hi, hj, hk⟩ := eeIdx_inj (c := 1) i₁.2 i₂.2 j₁.2 j₂.2 k₁.2 k₂.2
        (by dsimp only [n, Cs, eeDBase] at hval; omega)
      have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      exact congrArg₂ (EEState.d i₁) (Fin.ext hj) (Fin.ext hk)
    · rename_i i₁ j₁ k₁ r₂ b₂
      have := eeIdx_lt_total (c := 1) i₁.2 j₁.2 k₁.2
      dsimp only [n, Cs, eeDBase, eeTotalD] at *; omega
    · omega
    · rename_i r₁ b₁ i₂ j₂ k₂
      have := eeIdx_lt_total (c := 2) i₂.2 j₂.2 k₂.2
      dsimp only [n, Cs, eeTBase, eeTotalT] at *; omega
    · rename_i r₁ b₁ i₂ j₂ k₂
      have := eeIdx_lt_total (c := 1) i₂.2 j₂.2 k₂.2
      dsimp only [n, Cs, eeDBase, eeTotalD] at *; omega
    · rename_i r₁ b₁ r₂ b₂
      exact congrArg₂ EEState.f (Fin.ext (by omega)) (Fin.ext (by omega))
  have find_block : ∀ (c : ℕ) (x : ℕ), x < (n + 1) * (Cs.map (·.length + c)).sum →
      ∃ i : ℕ, i < Cs.length ∧
        (n + 1) * ((Cs.take i).map (·.length + c)).sum ≤ x ∧
        x < (n + 1) * ((Cs.take (i + 1)).map (·.length + c)).sum := by
    intro c x hx
    have haux : ∀ k, k ≤ Cs.length → x < (n + 1) * ((Cs.take k).map (·.length + c)).sum →
        ∃ i < k, (n + 1) * ((Cs.take i).map (·.length + c)).sum ≤ x ∧
          x < (n + 1) * ((Cs.take (i + 1)).map (·.length + c)).sum := by
      intro k
      induction k with
      | zero => intro _ h0; simp at h0
      | succ m ih =>
        intro hm hlt
        by_cases hlast : (n + 1) * ((Cs.take m).map (·.length + c)).sum ≤ x
        · exact ⟨m, by omega, hlast, hlt⟩
        · obtain ⟨i, hi, hlo, hhi⟩ := ih (by omega) (by omega)
          exact ⟨i, by omega, hlo, hhi⟩
    exact haux Cs.length le_rfl (by rwa [List.take_length])
  refine ⟨hinj, fun s => ?_⟩
  rcases s with ⟨v, hv⟩
  simp only [edgeEmbFinLTS] at hv
  by_cases h0 : v = 0
  · exact ⟨.init, Fin.ext (by simp [eeStateToFin, h0])⟩
  · by_cases hT : v < 1 + eeTotalT n Cs
    · obtain ⟨i, hi, hlo, hhi⟩ := find_block 2 (v - 1) (by dsimp only [eeTotalT] at hT; omega)
      rw [eeBase_succ 2 n Cs hi] at hhi
      let rem := v - 1 - eeTBase n Cs i
      let W := Cs[i].length + 2
      have hrem_lt : rem < (n + 1) * W := by dsimp only [rem, W, eeTBase]; omega
      let j := rem / W
      let k := rem % W
      have hj : j < n + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hk : k < W := Nat.mod_lt rem (by dsimp only [W]; omega)
      refine ⟨.t ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩, Fin.ext ?_⟩
      dsimp only [n, Cs] at hi hj hk hlo hhi ⊢
      simp only [eeStateToFin, eeIdxT, List.getD_eq_getElem _ _ hi]
      have hdiv := Nat.div_add_mod rem W
      have hcomm : j * W = W * j := mul_comm _ _
      dsimp only [n, Cs, rem, W, j, k, eeTBase] at *; omega
    · by_cases hD : v < 1 + eeTotalT n Cs + eeTotalD n Cs
      · obtain ⟨i, hi, hlo, hhi⟩ :=
          find_block 1 (v - 1 - eeTotalT n Cs) (by dsimp only [eeTotalD] at hD; omega)
        rw [eeBase_succ 1 n Cs hi] at hhi
        let rem := v - 1 - eeTotalT n Cs - eeDBase n Cs i
        let W := Cs[i].length + 1
        have hrem_lt : rem < (n + 1) * W := by dsimp only [rem, W, eeDBase]; omega
        let j := rem / W
        let k := rem % W
        have hj : j < n + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hk : k < W := Nat.mod_lt rem (by dsimp only [W]; omega)
        refine ⟨.d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩, Fin.ext ?_⟩
        dsimp only [n, Cs] at hi hj hk hlo hhi ⊢
        simp only [eeStateToFin, eeIdxD, List.getD_eq_getElem _ _ hi]
        have hdiv := Nat.div_add_mod rem W
        have hcomm : j * W = W * j := mul_comm _ _
        dsimp only [n, Cs, rem, W, j, k, eeDBase] at *; omega
      · let rem := v - (1 + eeTotalT n Cs + eeTotalD n Cs)
        refine ⟨.f ⟨rem / 2, by dsimp only [n, Cs, rem] at *; omega⟩
          ⟨rem % 2, by dsimp only [rem]; omega⟩, Fin.ext ?_⟩
        simp only [eeStateToFin, eeIdxF]; dsimp only [n, Cs, rem] at *; omega

private lemma eeEventToFin_bijective (H : HittingSetSystem) :
    Function.Bijective (eeEventToFin H) := by
  let n := H.numElements
  let Cs := cleanHSSets H
  have hmul_lt : ∀ (i : Fin Cs.length) (j : Fin (n + 1)),
      i.1 * (n + 1) + j.1 < Cs.length * (n + 1) := fun i j => by
    have h1 : (i.1 + 1) * (n + 1) ≤ Cs.length * (n + 1) := Nat.mul_le_mul_right _ i.2
    have h2 : (i.1 + 1) * (n + 1) = i.1 * (n + 1) + (n + 1) := by ring
    omega
  have hinj_ij : ∀ {i₁ i₂ : Fin Cs.length} {j₁ j₂ : Fin (n + 1)},
      i₁.1 * (n + 1) + j₁.1 = i₂.1 * (n + 1) + j₂.1 → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ hrem
    have hi : i₁.1 = i₂.1 := by
      rw [mul_comm i₁.1, mul_comm i₂.1] at hrem
      have hdiv := congrArg (· / (n + 1)) hrem
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2] at hdiv
      simpa using hdiv
    rw [hi] at hrem
    exact ⟨Fin.ext hi, Fin.ext (by omega)⟩
  have h2m : 2 * Cs.length * (n + 1) = Cs.length * (n + 1) + Cs.length * (n + 1) := by ring
  have hinj : Function.Injective (eeEventToFin H) := by
    intro e₁ e₂ heq
    have hval := congrArg Fin.val heq
    cases e₁ <;> cases e₂ <;> simp only [eeEventToFin] at hval
    · exact congrArg EEEvent.var (Fin.ext hval)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact congrArg EEEvent.kEv (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rename_i i₁ j₁ i₂ j₂
      have hij := hinj_ij (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂ := j₂) (by dsimp only [n, Cs]; omega)
      rcases hij with ⟨rfl, rfl⟩; rfl
    · rename_i i₁ j₁ i₂ j₂
      have := hmul_lt i₁ j₁; dsimp only [n, Cs] at *; omega
    · rename_i i₁ j₁ r₂
      have := hmul_lt i₁ j₁; dsimp only [n, Cs] at *; omega
    · omega
    · omega
    · omega
    · rename_i i₁ j₁ i₂ j₂
      have := hmul_lt i₂ j₂; dsimp only [n, Cs] at *; omega
    · rename_i i₁ j₁ i₂ j₂
      have hij := hinj_ij (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂ := j₂) (by dsimp only [n, Cs]; omega)
      rcases hij with ⟨rfl, rfl⟩; rfl
    · rename_i i₁ j₁ r₂
      have := hmul_lt i₁ j₁; dsimp only [n, Cs] at *; omega
    · omega
    · omega
    · omega
    · rename_i r₁ i₂ j₂
      have := hmul_lt i₂ j₂; dsimp only [n, Cs] at *; omega
    · rename_i r₁ i₂ j₂
      have := hmul_lt i₂ j₂; dsimp only [n, Cs] at *; omega
    · exact congrArg EEEvent.w (Fin.ext (by omega))
  refine ⟨hinj, fun e => ?_⟩
  rcases e with ⟨v, hv⟩
  simp only [edgeEmbFinLTS] at hv
  by_cases h1 : v < n
  · exact ⟨.var ⟨v, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : v = n
    · exact ⟨.a, Fin.ext (by dsimp only [n] at h2; simp [eeEventToFin, h2])⟩
    · by_cases h3 : v < n + 1 + Cs.length
      · exact ⟨.kEv ⟨v - (n + 1), by dsimp only [n, Cs] at *; omega⟩,
          Fin.ext (by simp only [eeEventToFin]; dsimp only [n, Cs] at *; omega)⟩
      · by_cases h4 : v < n + 1 + Cs.length + Cs.length * (n + 1)
        · let rem := v - (n + 1 + Cs.length)
          let i := rem / (n + 1)
          let j := rem % (n + 1)
          have hi : i < Cs.length :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp only [n, Cs, rem] at *; omega)
          have hj : j < n + 1 := Nat.mod_lt rem (by omega)
          refine ⟨.u ⟨i, hi⟩ ⟨j, hj⟩, Fin.ext ?_⟩
          simp only [eeEventToFin]
          have hdiv := Nat.div_add_mod rem (n + 1)
          have hcomm : i * (n + 1) = (n + 1) * i := mul_comm _ _
          dsimp only [n, Cs, rem, i, j] at *; omega
        · by_cases h5 : v < n + 1 + Cs.length + 2 * Cs.length * (n + 1)
          · let rem := v - (n + 1 + Cs.length + Cs.length * (n + 1))
            let i := rem / (n + 1)
            let j := rem % (n + 1)
            have hi : i < Cs.length :=
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp only [n, Cs, rem] at *; omega)
            have hj : j < n + 1 := Nat.mod_lt rem (by omega)
            refine ⟨.v ⟨i, hi⟩ ⟨j, hj⟩, Fin.ext ?_⟩
            simp only [eeEventToFin]
            have hdiv := Nat.div_add_mod rem (n + 1)
            have hcomm : i * (n + 1) = (n + 1) * i := mul_comm _ _
            dsimp only [n, Cs, rem, i, j] at *; omega
          · exact ⟨.w ⟨v - (n + 1 + Cs.length + 2 * Cs.length * (n + 1)),
              by dsimp only [n, Cs] at *; omega⟩,
              Fin.ext (by simp only [eeEventToFin]; dsimp only [n, Cs] at *; omega)⟩

/-- `edgeEmbFinLTS H` is well-formed, reachable, and canonically isomorphic (via `eeStateToFin` /
`eeEventToFin`) to `eeDetLTS` whenever `H` is hittable. -/
theorem edgeEmbFinLTS_equiv_maps {H : HittingSetSystem} (hH : H.Hittable) :
    let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
      fun _C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    ∃ (hwf : (edgeEmbFinLTS H).WellFormed)
      (eS : EEState H.numElements (cleanHSSets H) ≃ Fin (edgeEmbFinLTS H).numStates)
      (eE : EEEvent H.numElements (cleanHSSets H) ≃ Fin (edgeEmbFinLTS H).numEvents),
      eS (eeDetLTS H.numElements (cleanHSSets H) hbd).init =
        ((edgeEmbFinLTS H).toDetLTS hwf.1).init ∧
      (∀ s e s', (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s' ↔
        ((edgeEmbFinLTS H).toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s')) ∧
      ((edgeEmbFinLTS H).toDetLTS hwf.1).IsReachable ∧
      (∀ s, (eS s).1 = (eeStateToFin H s).1) ∧
      (∀ e, (eE e).1 = (eeEventToFin H e).1) := by
  intro hbd
  let n := H.numElements
  let Cs := cleanHSSets H
  let A := edgeEmbFinLTS H
  let eS : EEState n Cs ≃ Fin A.numStates := Equiv.ofBijective _ (eeStateToFin_bijective H)
  let eE : EEEvent n Cs ≃ Fin A.numEvents := Equiv.ofBijective _ (eeEventToFin_bijective H)
  have hmem_iff : ∀ t : FinEdge, t ∈ A.edges ↔
      ∃ s e s', (eeDetLTS n Cs hbd).HasEdge s e s' ∧
        t = ((eS s).1, (eE e).1, (eS s').1) := by
    intro t
    have heS : ∀ s, (eS s).1 = (eeStateToFin H s).1 := fun _ => rfl
    have heE : ∀ e, (eE e).1 = (eeEventToFin H e).1 := fun _ => rfl
    constructor
    · intro ht
      simp only [A, edgeEmbFinLTS, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (((((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | ⟨r, hr, rfl⟩) |
        ⟨i, hi, j, hj, k, hk, rfl⟩) | ⟨i, hi, j, hj, k, hk, rfl⟩) |
        ⟨r, hr, (rfl | rfl)⟩)
      · exact ⟨.init, .u ⟨i, hi⟩ ⟨j, hj⟩, .t ⟨i, hi⟩ ⟨j, hj⟩ ⟨0, by omega⟩, rfl, rfl⟩
      · exact ⟨.init, .v ⟨i, hi⟩ ⟨j, hj⟩, .d ⟨i, hi⟩ ⟨j, hj⟩ ⟨0, by omega⟩, rfl, rfl⟩
      · exact ⟨.init, .w ⟨r, hr⟩, .f ⟨r, hr⟩ 0, rfl, rfl⟩
      · rw [List.getD_eq_getElem _ _ hi] at hk
        refine ⟨.t ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by dsimp only [Cs]; omega⟩, eeTStepEvent hbd ⟨i, hi⟩ k hk,
          .t ⟨i, hi⟩ ⟨j, hj⟩ ⟨k + 1, by dsimp only [Cs]; omega⟩, by
            dsimp only [Cs]
            simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_t, hk, ↓reduceDIte, ↓reduceIte], ?_⟩
        simp only [heS, heE, eeStateToFin, eeTStepEvent_eq_dite, List.getD_eq_getElem _ _ hi,
          Prod.mk.injEq, true_and, and_true]
        by_cases hk0 : k = 0
        · simp [hk0, eeEventToFin]
        · have hq : k - 1 < (cleanHSSets H)[i].length := by omega
          simp only [hk0, ↓reduceIte, ↓reduceDIte, eeEventToFin]
          rw [List.getD_eq_getElem _ _ hq]
      · rw [List.getD_eq_getElem _ _ hi] at hk
        by_cases hkl : k < (cleanHSSets H)[i].length
        · refine ⟨.d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by dsimp only [Cs]; omega⟩, .a,
            .d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k + 1, by dsimp only [Cs]; omega⟩,
            by dsimp only [Cs]
               simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_d, hkl, ↓reduceDIte, ↓reduceIte], ?_⟩
          simp only [heS, heE, eeStateToFin, eeEventToFin, List.getD_eq_getElem _ _ hi, hkl,
            ↓reduceIte]
        · refine ⟨.d ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by dsimp only [Cs]; omega⟩, .kEv ⟨i, hi⟩,
            .d ⟨i, hi⟩ ⟨j, hj⟩ ⟨0, by dsimp only [Cs]; omega⟩,
            by dsimp only [Cs]
               simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_d, hkl, ↓reduceDIte, ↓reduceIte], ?_⟩
          simp only [heS, heE, eeStateToFin, eeEventToFin, List.getD_eq_getElem _ _ hi, hkl,
            ↓reduceIte]
      · exact ⟨.f ⟨r, hr⟩ 0, .var ⟨r, hr⟩, .f ⟨r, hr⟩ 1,
          by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f], rfl⟩
      · exact ⟨.f ⟨r, hr⟩ 0, .a, .f ⟨r, hr⟩ 1,
          by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f], rfl⟩
    · rintro ⟨s, e, s', htr, ht⟩
      simp only [A, edgeEmbFinLTS, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rw [ht]
      cases s with
      | init =>
        cases e <;>
          simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_init, Option.some.injEq,
            reduceCtorEq] at htr
        · subst htr; rename_i i j
          left; left; left; left; left; exact ⟨i.1, i.2, j.1, j.2, rfl⟩
        · subst htr; rename_i i j
          left; left; left; left; right; exact ⟨i.1, i.2, j.1, j.2, rfl⟩
        · subst htr; rename_i r
          left; left; left; right; exact ⟨r.1, r.2, rfl⟩
      | t i j k =>
        simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_t] at htr
        split_ifs at htr with hk heq
        · simp only [Option.some.injEq] at htr; subst htr; subst heq
          left; left; right
          refine ⟨i.1, i.2, j.1, j.2, k.1, by rwa [List.getD_eq_getElem _ _ i.2], ?_⟩
          have hS1 : (eS (.t i j k)).1 = eeIdxT n Cs i.1 j.1 k.1 := heS (.t i j k)
          have hS2 : (eS (.t i j ⟨k.1 + 1, by dsimp only [Cs] at hk ⊢; omega⟩)).1 =
              eeIdxT n Cs i.1 j.1 (k.1 + 1) := heS _
          have hE1 : (eE (eeTStepEvent hbd i k.1 hk)).1 =
              (eeEventToFin H (eeTStepEvent hbd i k.1 hk)).1 := heE _
          rw [hS1, hS2, hE1]
          simp only [Prod.mk.injEq, eeTStepEvent_eq_dite]
          dsimp only [n, Cs] at hk ⊢
          rw [List.getD_eq_getElem _ _ i.2]
          by_cases hk0 : k.1 = 0
          · simp [hk0, eeEventToFin]
          · have hq : k.1 - 1 < (cleanHSSets H)[i.1].length := by omega
            simp only [hk0, ↓reduceIte, ↓reduceDIte, eeEventToFin]
            rw [List.getD_eq_getElem _ _ hq]
            simp
      | d i j k =>
        simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_d] at htr
        split_ifs at htr with hk heq1 heq2
        · simp only [Option.some.injEq] at htr; subst htr; subst heq1
          left; right
          refine ⟨i.1, i.2, j.1, j.2, k.1, by rw [List.getD_eq_getElem _ _ i.2]; omega, ?_⟩
          have hS1 : (eS (.d i j k)).1 = eeIdxD n Cs i.1 j.1 k.1 := heS _
          have hS2 : (eS (.d i j ⟨k.1 + 1, by dsimp only [Cs] at hk ⊢; omega⟩)).1 =
              eeIdxD n Cs i.1 j.1 (k.1 + 1) := heS _
          have hE1 : (eE .a).1 = n := heE .a
          rw [hS1, hS2, hE1]
          rw [List.getD_eq_getElem _ _ i.2]
          dsimp only [n, Cs] at hk ⊢
          simp only [hk, ↓reduceIte]
        · simp only [Option.some.injEq] at htr; subst htr; subst heq2
          left; right
          refine ⟨i.1, i.2, j.1, j.2, k.1, by rw [List.getD_eq_getElem _ _ i.2]; omega, ?_⟩
          have hS1 : (eS (.d i j k)).1 = eeIdxD n Cs i.1 j.1 k.1 := heS _
          have hS2 : (eS (.d i j ⟨0, by dsimp only [Cs]; omega⟩)).1 =
              eeIdxD n Cs i.1 j.1 0 := heS _
          have hE1 : (eE (.kEv i)).1 = n + 1 + i.1 := heE _
          rw [hS1, hS2, hE1]
          rw [List.getD_eq_getElem _ _ i.2]
          dsimp only [n, Cs] at hk ⊢
          simp only [hk, ↓reduceIte]
      | f r b =>
        fin_cases b
        · cases e with
          | var r' =>
            simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_f, ↓reduceIte] at htr
            split_ifs at htr with hr
            · rcases hr.symm with rfl; simp only [Option.some.injEq] at htr; subst htr
              right; exact ⟨r.1, r.2, Or.inl rfl⟩
          | a =>
            simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_f, ↓reduceIte, Option.some.injEq] at htr
            subst htr; right; exact ⟨r.1, r.2, Or.inr rfl⟩
          | _ => simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f] at htr
        · simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f] at htr
  -- Prove `A.WellFormed` via disjoint source/event ranges.
  have hwf : A.WellFormed := by
    refine ⟨by simp [A, edgeEmbFinLTS], ?_, ?_, ?_⟩
    · intro t ht; obtain ⟨s, e, s', _, rfl⟩ := (hmem_iff t).mp ht
      exact ⟨(eS s).2, (eE e).2, (eS s').2⟩
    · intro t₁ ht₁ t₂ ht₂ h1 h2
      obtain ⟨s₁, e₁, s₁', htr₁, rfl⟩ := (hmem_iff t₁).mp ht₁
      obtain ⟨s₂, e₂, s₂', htr₂, rfl⟩ := (hmem_iff t₂).mp ht₂
      have hs : s₁ = s₂ := eS.injective (Fin.ext h1)
      have he : e₁ = e₂ := eE.injective (Fin.ext h2)
      subst hs; subst he
      have hs' := DetLTS.hasEdge_unique htr₁ htr₂; subst hs'; rfl
    · simp only [A, edgeEmbFinLTS]
      have hpair_nodup : ∀ (off : ℕ) (f : ℕ → ℕ → ℕ),
          ((List.range Cs.length).flatMap fun i =>
            (List.range (n + 1)).map fun j =>
              (0, off + i * (n + 1) + j, f i j)).Nodup := fun off f => by
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => List.nodup_range.map fun j₁ j₂ h => by
          simp only [Prod.mk.injEq] at h; omega,
          List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_⟩
        intro t ht1 ht2
        obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨j₂, hj₂, heq⟩ := List.mem_map.mp ht2
        simp only [List.mem_range] at hj₁ hj₂
        simp only [Prod.mk.injEq] at heq
        have hrem : i₁ * (n + 1) + j₁ = i₂ * (n + 1) + j₂ := by omega
        rw [mul_comm i₁, mul_comm i₂] at hrem
        have hdiv := congrArg (· / (n + 1)) hrem
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hdiv
        exact hne (by simpa using hdiv)
      have hnd_init :
          (((List.range Cs.length).flatMap fun i =>
              (List.range (n + 1)).map fun j =>
                (0, n + 1 + Cs.length + i * (n + 1) + j, eeIdxT n Cs i j 0)) ++
            ((List.range Cs.length).flatMap fun i =>
              (List.range (n + 1)).map fun j =>
                (0, n + 1 + Cs.length + Cs.length * (n + 1) + i * (n + 1) + j,
                  eeIdxD n Cs i j 0)) ++
            ((List.range n).map fun r =>
              (0, n + 1 + Cs.length + 2 * Cs.length * (n + 1) + r, eeIdxF n Cs r 0))).Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hpair_nodup _ _, hpair_nodup _ _, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩,
          List.nodup_range.map fun r₁ r₂ h => by simp only [Prod.mk.injEq] at h; omega,
          fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
        · obtain ⟨i₁, hi₁, ht₁'⟩ := List.mem_flatMap.mp ht₁
          obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp ht₁'
          obtain ⟨i₂, hi₂, ht₂'⟩ := List.mem_flatMap.mp ht₂
          obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp ht₂'
          simp only [List.mem_range] at hi₁ hj₁ hi₂ hj₂
          simp only [Prod.mk.injEq] at heq
          have h1 : (i₁ + 1) * (n + 1) ≤ Cs.length * (n + 1) := Nat.mul_le_mul_right _ hi₁
          have h2 : (i₁ + 1) * (n + 1) = i₁ * (n + 1) + (n + 1) := by ring
          omega
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht₂
          simp only [List.mem_range] at hr
          rcases List.mem_append.mp ht₁ with h | h
          · obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp h
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'
            simp only [List.mem_range] at hi hj; simp only [Prod.mk.injEq] at heq
            have h1 : (i + 1) * (n + 1) ≤ Cs.length * (n + 1) := Nat.mul_le_mul_right _ hi
            have h2 : (i + 1) * (n + 1) = i * (n + 1) + (n + 1) := by ring
            have h2m : 2 * Cs.length * (n + 1) = Cs.length * (n + 1) + Cs.length * (n + 1) :=
              by ring
            omega
          · obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp h
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'
            simp only [List.mem_range] at hi hj; simp only [Prod.mk.injEq] at heq
            have h1 : (i + 1) * (n + 1) ≤ Cs.length * (n + 1) := Nat.mul_le_mul_right _ hi
            have h2 : (i + 1) * (n + 1) = i * (n + 1) + (n + 1) := by ring
            have h2m : 2 * Cs.length * (n + 1) = Cs.length * (n + 1) + Cs.length * (n + 1) :=
              by ring
            omega
      have hnd_T : ((List.range Cs.length).flatMap fun i =>
          (List.range (n + 1)).flatMap fun j =>
            (List.range ((Cs.getD i []).length + 1)).map fun k =>
              (eeIdxT n Cs i j k, if k = 0 then n + 1 + i else (Cs.getD i []).getD (k - 1) 0,
                eeIdxT n Cs i j (k + 1))).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i hi => ?_, List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun j _ => List.nodup_range.map fun k₁ k₂ h => by
            simp only [Prod.mk.injEq, eeIdxT] at h; omega,
            List.nodup_range.pairwise_of_forall_ne fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
          intro t ht1 ht2
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
          simp only [List.mem_range] at hi hj₁ hj₂ hk₁ hk₂
          dsimp only [n, Cs] at hi hj₁ hj₂ hk₁ hk₂ heq ⊢
          rw [List.getD_eq_getElem _ _ hi] at hk₁ hk₂
          simp only [Prod.mk.injEq, eeIdxT, eeTBase] at heq
          rw [List.getD_eq_getElem _ _ hi] at heq
          exact hne (eeIdx_inj (c := 2) (k₁ := k₁) (k₂ := k₂) hi hi hj₁ hj₂ (by omega) (by omega)
            (by rw [List.getD_eq_getElem _ _ hi]; omega)).2.1
        · intro t ht1 ht2
          obtain ⟨j₁, hj₁, ht1'⟩ := List.mem_flatMap.mp ht1
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1'
          obtain ⟨j₂, hj₂, ht2'⟩ := List.mem_flatMap.mp ht2
          obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2'
          simp only [List.mem_range] at hi₁ hi₂ hj₁ hj₂ hk₁ hk₂
          dsimp only [n, Cs] at hi₁ hi₂ hj₁ hj₂ hk₁ hk₂ heq ⊢
          rw [List.getD_eq_getElem _ _ hi₁] at hk₁; rw [List.getD_eq_getElem _ _ hi₂] at hk₂
          simp only [Prod.mk.injEq, eeIdxT, eeTBase] at heq
          rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at heq
          exact hne (eeIdx_inj (c := 2) (k₁ := k₁) (k₂ := k₂) hi₁ hi₂ hj₁ hj₂
            (by omega) (by omega) (by
              rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]; omega)).1
      have hnd_D : ((List.range Cs.length).flatMap fun i =>
          (List.range (n + 1)).flatMap fun j =>
            (List.range ((Cs.getD i []).length + 1)).map fun k =>
              if k < (Cs.getD i []).length then (eeIdxD n Cs i j k, n, eeIdxD n Cs i j (k + 1))
              else (eeIdxD n Cs i j k, n + 1 + i, eeIdxD n Cs i j 0)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i hi => ?_, List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun j _ => List.nodup_range.map fun k₁ k₂ h => by
            have hsrc := congrArg Prod.fst h
            split_ifs at hsrc <;> simp only [eeIdxD] at hsrc <;> omega,
            List.nodup_range.pairwise_of_forall_ne fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
          intro t ht1 ht2
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
          simp only [List.mem_range] at hi hj₁ hj₂ hk₁ hk₂
          dsimp only [n, Cs] at hi hj₁ hj₂ hk₁ hk₂ heq ⊢
          rw [List.getD_eq_getElem _ _ hi] at hk₁ hk₂
          have hsrc := congrArg Prod.fst heq
          split_ifs at hsrc <;> simp only [eeIdxD, eeDBase] at hsrc <;>
            (rw [List.getD_eq_getElem _ _ hi] at hsrc
             exact hne (eeIdx_inj (c := 1) (k₁ := k₁) (k₂ := k₂) hi hi hj₁ hj₂
               (by omega) (by omega) (by rw [List.getD_eq_getElem _ _ hi]; omega)).2.1)
        · intro t ht1 ht2
          obtain ⟨j₁, hj₁, ht1'⟩ := List.mem_flatMap.mp ht1
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1'
          obtain ⟨j₂, hj₂, ht2'⟩ := List.mem_flatMap.mp ht2
          obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2'
          simp only [List.mem_range] at hi₁ hi₂ hj₁ hj₂ hk₁ hk₂
          dsimp only [n, Cs] at hi₁ hi₂ hj₁ hj₂ hk₁ hk₂ heq ⊢
          rw [List.getD_eq_getElem _ _ hi₁] at hk₁; rw [List.getD_eq_getElem _ _ hi₂] at hk₂
          have hsrc := congrArg Prod.fst heq
          split_ifs at hsrc <;> simp only [eeIdxD, eeDBase] at hsrc <;>
            (rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hsrc
             exact hne (eeIdx_inj (c := 1) (k₁ := k₁) (k₂ := k₂) hi₁ hi₂ hj₁ hj₂
               (by omega) (by omega) (by
                 rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]; omega)).1)
      have hnd_F : ((List.range n).flatMap fun r =>
          [(eeIdxF n Cs r 0, r, eeIdxF n Cs r 1),
           (eeIdxF n Cs r 0, n, eeIdxF n Cs r 1)]).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun r hr => ?_, List.nodup_range.pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_⟩
        · simp only [List.mem_range] at hr
          simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_self, and_true]
          intro h; omega
        · intro t ht1 ht2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2
          rcases ht1 with rfl | rfl <;> rcases ht2 with h | h <;>
            simp only [Prod.mk.injEq, eeIdxF] at h <;> omega
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨hnd_init, hnd_T, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩, hnd_D, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩,
        hnd_F, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
      · have hs1 : t₁.1 = 0 := by
          simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht₁
          rcases ht₁ with ((⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) <;> rfl
        obtain ⟨i, _, ht2'⟩ := List.mem_flatMap.mp ht₂
        obtain ⟨j, _, ht2''⟩ := List.mem_flatMap.mp ht2'
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht2''
        have := congrArg Prod.fst heq; simp only [hs1, eeIdxT] at this; omega
      · obtain ⟨i, hi, ht2'⟩ := List.mem_flatMap.mp ht₂
        obtain ⟨j, hj, ht2''⟩ := List.mem_flatMap.mp ht2'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht2''
        have hs2 : 1 + eeTotalT n Cs ≤ (if k < (Cs.getD i []).length then
            (eeIdxD n Cs i j k, n, eeIdxD n Cs i j (k + 1))
            else (eeIdxD n Cs i j k, n + 1 + i, eeIdxD n Cs i j 0)).1 := by
          split_ifs <;> simp only [eeIdxD] <;> omega
        rcases List.mem_append.mp ht₁ with h | h
        · have hs1 : t₁.1 = 0 := by
            simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
            rcases h with ((⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) <;> rfl
          have := congrArg Prod.fst heq; dsimp only [n, Cs] at *; omega
        · obtain ⟨i₁, hi₁, h1⟩ := List.mem_flatMap.mp h
          obtain ⟨j₁, hj₁, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp h2
          simp only [List.mem_range] at hi₁ hj₁ hk₁
          rw [List.getD_eq_getElem _ _ hi₁] at hk₁
          have hlt := eeIdx_lt_total (c := 2) (k := k₁) hi₁ hj₁ (by dsimp only [n, Cs] at *; omega)
          have := congrArg Prod.fst heq
          dsimp only [n, Cs] at *
          simp only [eeIdxT, eeTBase, eeTotalT] at hlt this hs2
          rw [List.getD_eq_getElem _ _ hi₁] at hlt this; omega
      · obtain ⟨r, _, ht2'⟩ := List.mem_flatMap.mp ht₂
        have hs2 : 1 + eeTotalT n Cs + eeTotalD n Cs ≤ t₂.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2'
          rcases ht2' with rfl | rfl <;> dsimp only [n, Cs] <;> simp only [eeIdxF] <;> omega
        rcases List.mem_append.mp ht₁ with h | h
        · rcases List.mem_append.mp h with h1 | h1
          · have hs1 : t₁.1 = 0 := by
              simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h1
              rcases h1 with ((⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) <;> rfl
            have := congrArg Prod.fst heq; omega
          · obtain ⟨i₁, hi₁, h2⟩ := List.mem_flatMap.mp h1
            obtain ⟨j₁, hj₁, h3⟩ := List.mem_flatMap.mp h2
            obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp h3
            simp only [List.mem_range] at hi₁ hj₁ hk₁
            rw [List.getD_eq_getElem _ _ hi₁] at hk₁
            have hlt := eeIdx_lt_total (c := 2) (k := k₁) hi₁ hj₁
              (by dsimp only [n, Cs] at *; omega)
            have := congrArg Prod.fst heq
            dsimp only [n, Cs] at *
            simp only [eeIdxT, eeTBase, eeTotalT] at hlt this hs2
            rw [List.getD_eq_getElem _ _ hi₁] at hlt this; omega
        · obtain ⟨i₁, hi₁, h2⟩ := List.mem_flatMap.mp h
          obtain ⟨j₁, hj₁, h3⟩ := List.mem_flatMap.mp h2
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp h3
          simp only [List.mem_range] at hi₁ hj₁ hk₁
          rw [List.getD_eq_getElem _ _ hi₁] at hk₁
          have hlt := eeIdx_lt_total (c := 1) (k := k₁) hi₁ hj₁
            (by dsimp only [n, Cs] at *; omega)
          have hs1 : (if k₁ < (Cs.getD i₁ []).length then
              (eeIdxD n Cs i₁ j₁ k₁, n, eeIdxD n Cs i₁ j₁ (k₁ + 1))
              else (eeIdxD n Cs i₁ j₁ k₁, n + 1 + i₁, eeIdxD n Cs i₁ j₁ 0)).1 <
              1 + eeTotalT n Cs + eeTotalD n Cs := by
            dsimp only [n, Cs] at *
            split_ifs <;> simp only [eeIdxD, eeDBase, eeTotalD] at hlt ⊢ <;>
              (rw [List.getD_eq_getElem _ _ hi₁] at hlt ⊢; omega)
          have := congrArg Prod.fst heq; dsimp only [n, Cs] at *; omega
  have hinit : eS (eeDetLTS n Cs hbd).init = (A.toDetLTS hwf.1).init := Fin.ext rfl
  have hedge : ∀ s e s', (eeDetLTS n Cs hbd).HasEdge s e s' ↔
      (A.toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s') := by
    intro s e s'
    rw [FinLTS.toDetLTS_hasEdge_iff hwf]
    constructor
    · intro h; exact (hmem_iff _).mpr ⟨s, e, s', h, rfl⟩
    · intro h
      obtain ⟨s₁, e₁, s₁', htr, heq⟩ := (hmem_iff _).mp h
      simp only [Prod.mk.injEq] at heq
      have hs := eS.injective (Fin.ext heq.1)
      have he := eE.injective (Fin.ext heq.2.1)
      have hs' := eS.injective (Fin.ext heq.2.2)
      subst hs; subst he; subst hs'; exact htr
  exact ⟨hwf, eS, eE, hinit, hedge,
    isReachable_of_equiv eS eE hinit hedge (eeDetLTS_isReachable n Cs hbd),
    fun _ => rfl, fun _ => rfl⟩

/-- `edgeEmbFinLTS H` is well-formed, reachable, and isomorphic to `eeDetLTS` whenever `H` is
hittable. -/
theorem edgeEmbFinLTS_equiv {H : HittingSetSystem} (hH : H.Hittable) :
    let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
      fun _C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    ∃ (hwf : (edgeEmbFinLTS H).WellFormed)
      (eS : EEState H.numElements (cleanHSSets H) ≃ Fin (edgeEmbFinLTS H).numStates)
      (eE : EEEvent H.numElements (cleanHSSets H) ≃ Fin (edgeEmbFinLTS H).numEvents),
      eS (eeDetLTS H.numElements (cleanHSSets H) hbd).init =
        ((edgeEmbFinLTS H).toDetLTS hwf.1).init ∧
      (∀ s e s', (eeDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s' ↔
        ((edgeEmbFinLTS H).toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s')) ∧
      ((edgeEmbFinLTS H).toDetLTS hwf.1).IsReachable := by
  obtain ⟨hwf, eS, eE, hinit, hedge, hreach, _, _⟩ := edgeEmbFinLTS_equiv_maps hH
  exact ⟨hwf, eS, eE, hinit, hedge, hreach⟩

/-! ### Polynomial-time computability of `edgeEmbFinLTS` and Theorem `the:edge_removal_embedding` -/

open Turing.MultiTapeTM ComputableInPolyTime

private lemma poly_eeTakeSum {α : Type} {encIn : α ↪ List Bool} (c : ℕ)
    {fCs : α → List (List ℕ)} {fi : α → ℕ}
    (hCs : ComputableInPolyTime fCs encIn (encList (encList encUnary)))
    (hi : ComputableInPolyTime fi encIn encUnary) :
    ComputableInPolyTime (fun x => ((fCs x).take (fi x)).map (·.length + c) |>.sum)
      encIn encUnary := by
  have htake := listTakeWithInput hCs hi
  have hlen : ComputableInPolyTime (fun x => ((fCs x).take (fi x)).map (·.length + c))
      encIn (encList encUnary) := by
    refine mapWithInput htake ?_
    exact unary_add.comp (((length (enc := encUnary)).comp (snd _ _)).prod (const c))
  have hflat : ComputableInPolyTime
      (fun x => (((fCs x).take (fi x)).map (·.length + c) |>.flatMap List.range).length)
      encIn encUnary :=
    (length (enc := encUnary)).comp (flatMapWithInput hlen (range.comp (snd _ _)))
  exact hflat.of_enc_eq fun x => by
    congr 1; simp [List.length_flatMap, List.map_map, Function.comp_def]

@[fun_prop] theorem computableInPolyTime_edgeEmbFinLTS :
    ComputableInPolyTime edgeEmbFinLTS encHittingSetSystem encFinLTS := by
  have hn := computableInPolyTime_hsNumElements
  have hsets := computableInPolyTime_hsSets
  have hCs : ComputableInPolyTime cleanHSSets encHittingSetSystem
      (encList (encList encUnary)) :=
    (mapWithInput hsets
      (filterWithInput (range.comp (hn.comp (fst _ _)))
        (ComputableInPolyTime.contains ((snd _ _).comp (fst _ _)) (snd _ _)))).of_enc_eq
      fun H => by rw [cleanHSSets_eq_map]
  have hm := (length (enc := encList encUnary)).comp hCs
  have hn1 := unary_add.comp (hn.prod (const 1))
  have htotT : ComputableInPolyTime (fun H => eeTotalT H.numElements (cleanHSSets H))
      encHittingSetSystem encUnary := by
    have hsum : ComputableInPolyTime (fun H => ((cleanHSSets H).map (·.length + 2)).sum)
        encHittingSetSystem encUnary :=
      (poly_eeTakeSum 2 hCs hm).of_enc_eq fun H => by simp [List.take_length]
    exact unary_mul.comp (hn1.prod hsum)
  have htotD : ComputableInPolyTime (fun H => eeTotalD H.numElements (cleanHSSets H))
      encHittingSetSystem encUnary := by
    have hsum : ComputableInPolyTime (fun H => ((cleanHSSets H).map (·.length + 1)).sum)
        encHittingSetSystem encUnary :=
      (poly_eeTakeSum 1 hCs hm).of_enc_eq fun H => by simp [List.take_length]
    exact unary_mul.comp (hn1.prod hsum)
  have h2n := unary_mul.comp ((const 2).prod hn)
  have hnumS : ComputableInPolyTime (fun H => (edgeEmbFinLTS H).numStates)
      encHittingSetSystem encUnary :=
    unary_add.comp ((unary_add.comp ((unary_add.comp ((const 1).prod htotT)).prod htotD)).prod h2n)
  have hmn1 := unary_mul.comp (hm.prod hn1)
  have h2mn1 := unary_mul.comp ((unary_mul.comp ((const 2).prod hm)).prod hn1)
  have hnumE : ComputableInPolyTime (fun H => (edgeEmbFinLTS H).numEvents)
      encHittingSetSystem encUnary :=
    unary_add.comp ((unary_add.comp ((unary_add.comp (h2n.prod (const 1))).prod hm)).prod h2mn1)
  have hmkEdge : ∀ {γ : Type} {eIn : γ ↪ List Bool} {f₁ f₂ f₃ : γ → ℕ},
      ComputableInPolyTime f₁ eIn encUnary → ComputableInPolyTime f₂ eIn encUnary →
      ComputableInPolyTime f₃ eIn encUnary →
      ComputableInPolyTime (fun x => (f₁ x, f₂ x, f₃ x)) eIn encFinEdge := fun h1 h2 h3 =>
    h1.prod (h2.prod h3)
  have hIdxT_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem}
      {fi fj fk : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem →
      ComputableInPolyTime fi eIn encUnary → ComputableInPolyTime fj eIn encUnary →
      ComputableInPolyTime fk eIn encUnary →
      ComputableInPolyTime (fun x => eeIdxT (fH x).numElements (cleanHSSets (fH x))
        (fi x) (fj x) (fk x)) eIn encUnary := fun hH hi hj hk => by
    have hbase := unary_mul.comp ((hn1.comp hH).prod (poly_eeTakeSum 2 (hCs.comp hH) hi))
    have hCi := listGetDWithInput (hCs.comp hH) hi []
    have hlenC := unary_add.comp (((length (enc := encUnary)).comp hCi).prod (const 2))
    exact unary_add.comp ((unary_add.comp ((unary_add.comp ((const 1).prod hbase)).prod
      (unary_mul.comp (hj.prod hlenC)))).prod hk)
  have hIdxD_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem}
      {fi fj fk : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem →
      ComputableInPolyTime fi eIn encUnary → ComputableInPolyTime fj eIn encUnary →
      ComputableInPolyTime fk eIn encUnary →
      ComputableInPolyTime (fun x => eeIdxD (fH x).numElements (cleanHSSets (fH x))
        (fi x) (fj x) (fk x)) eIn encUnary := fun hH hi hj hk => by
    have hbase := unary_mul.comp ((hn1.comp hH).prod (poly_eeTakeSum 1 (hCs.comp hH) hi))
    have hCi := listGetDWithInput (hCs.comp hH) hi []
    have hlenC := unary_add.comp (((length (enc := encUnary)).comp hCi).prod (const 1))
    exact unary_add.comp ((unary_add.comp ((unary_add.comp
      ((unary_add.comp ((const 1).prod (htotT.comp hH))).prod hbase)).prod
      (unary_mul.comp (hj.prod hlenC)))).prod hk)
  have hIdxF_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem}
      {fr fb : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem →
      ComputableInPolyTime fr eIn encUnary → ComputableInPolyTime fb eIn encUnary →
      ComputableInPolyTime (fun x => eeIdxF (fH x).numElements (cleanHSSets (fH x))
        (fr x) (fb x)) eIn encUnary := fun hH hr hb =>
    unary_add.comp ((unary_add.comp ((unary_add.comp
      ((unary_add.comp ((const 1).prod (htotT.comp hH))).prod (htotD.comp hH))).prod
      (unary_mul.comp ((const 2).prod hr)))).prod hb)
  -- Init edges
  set E1 := encPair encHittingSetSystem encUnary
  set E2 := encPair E1 encUnary
  set E3 := encPair E2 encUnary
  have hInitU : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range (H.numElements + 1)).map fun j =>
          (0, H.numElements + 1 + (cleanHSSets H).length + i * (H.numElements + 1) + j,
            eeIdxT H.numElements (cleanHSSets H) i j 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    refine mapWithInput (range.comp (hn1.comp (fst encHittingSetSystem encUnary))) ?_
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hj := snd E1 encUnary
    have hev := unary_add.comp ((unary_add.comp ((unary_add.comp
      ((hn1.comp hH).prod (hm.comp hH))).prod (unary_mul.comp (hi.prod (hn1.comp hH))))).prod hj)
    exact hmkEdge (const 0) hev (hIdxT_gen hH hi hj (const 0))
  have hInitV : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range (H.numElements + 1)).map fun j =>
          (0, H.numElements + 1 + (cleanHSSets H).length +
              (cleanHSSets H).length * (H.numElements + 1) + i * (H.numElements + 1) + j,
            eeIdxD H.numElements (cleanHSSets H) i j 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    refine mapWithInput (range.comp (hn1.comp (fst encHittingSetSystem encUnary))) ?_
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hj := snd E1 encUnary
    have hev := unary_add.comp ((unary_add.comp ((unary_add.comp ((unary_add.comp
      ((hn1.comp hH).prod (hm.comp hH))).prod (hmn1.comp hH))).prod
      (unary_mul.comp (hi.prod (hn1.comp hH))))).prod hj)
    exact hmkEdge (const 0) hev (hIdxD_gen hH hi hj (const 0))
  have hInitW : ComputableInPolyTime (fun H =>
      (List.range H.numElements).map fun r =>
        (0, H.numElements + 1 + (cleanHSSets H).length +
            2 * (cleanHSSets H).length * (H.numElements + 1) + r,
          eeIdxF H.numElements (cleanHSSets H) r 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine mapWithInput (range.comp hn) ?_
    have hH := fst encHittingSetSystem encUnary
    have hr := snd encHittingSetSystem encUnary
    have hev := unary_add.comp ((unary_add.comp ((unary_add.comp
      ((hn1.comp hH).prod (hm.comp hH))).prod (h2mn1.comp hH))).prod hr)
    exact hmkEdge (const 0) hev (hIdxF_gen hH hr (const 0))
  -- T edges
  have hTEdges : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range (H.numElements + 1)).flatMap fun j =>
          (List.range (((cleanHSSets H).getD i []).length + 1)).map fun k =>
            (eeIdxT H.numElements (cleanHSSets H) i j k,
              if k = 0 then H.numElements + 1 + i else ((cleanHSSets H).getD i []).getD (k - 1) 0,
              eeIdxT H.numElements (cleanHSSets H) i j (k + 1)))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    refine flatMapWithInput (range.comp (hn1.comp (fst encHittingSetSystem encUnary))) ?_
    have hCi2 := listGetDWithInput (hCs.comp ((fst encHittingSetSystem encUnary).comp
      (fst E1 encUnary))) ((snd encHittingSetSystem encUnary).comp (fst E1 encUnary)) []
    refine mapWithInput (range.comp (unary_add.comp
      (((length (enc := encUnary)).comp hCi2).prod (const 1)))) ?_
    have hH := ((fst encHittingSetSystem encUnary).comp (fst E1 encUnary)).comp (fst E2 encUnary)
    have hi := ((snd encHittingSetSystem encUnary).comp (fst E1 encUnary)).comp (fst E2 encUnary)
    have hj := (snd E1 encUnary).comp (fst E2 encUnary)
    have hk := snd E2 encUnary
    have hCi := listGetDWithInput (hCs.comp hH) hi []
    have hk0 := unary_eq' hk (const 0)
    have hev : ComputableInPolyTime (fun p : ((HittingSetSystem × ℕ) × ℕ) × ℕ =>
        if p.2 = 0 then p.1.1.1.numElements + 1 + p.1.1.2
        else ((cleanHSSets p.1.1.1).getD p.1.1.2 []).getD (p.2 - 1) 0) E3 encUnary :=
      (hk0.ite' (unary_add.comp ((hn1.comp hH).prod hi))
        (listGetDWithInput hCi
          (unary_sub.comp (hk.prod (const 1))) 0)).of_enc_eq
        fun p => by
          dsimp only [Function.comp_apply]
          by_cases h : p.2 = 0 <;> simp [h]
    exact hmkEdge (hIdxT_gen hH hi hj hk) hev
      (hIdxT_gen hH hi hj (unary_add.comp (hk.prod (const 1))))
  -- D edges
  have hDEdges : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range (H.numElements + 1)).flatMap fun j =>
          (List.range (((cleanHSSets H).getD i []).length + 1)).map fun k =>
            if k < ((cleanHSSets H).getD i []).length then
              (eeIdxD H.numElements (cleanHSSets H) i j k, H.numElements,
                eeIdxD H.numElements (cleanHSSets H) i j (k + 1))
            else
              (eeIdxD H.numElements (cleanHSSets H) i j k, H.numElements + 1 + i,
                eeIdxD H.numElements (cleanHSSets H) i j 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    refine flatMapWithInput (range.comp (hn1.comp (fst encHittingSetSystem encUnary))) ?_
    have hCi2 := listGetDWithInput (hCs.comp ((fst encHittingSetSystem encUnary).comp
      (fst E1 encUnary))) ((snd encHittingSetSystem encUnary).comp (fst E1 encUnary)) []
    refine mapWithInput (range.comp (unary_add.comp
      (((length (enc := encUnary)).comp hCi2).prod (const 1)))) ?_
    have hH := ((fst encHittingSetSystem encUnary).comp (fst E1 encUnary)).comp (fst E2 encUnary)
    have hi := ((snd encHittingSetSystem encUnary).comp (fst E1 encUnary)).comp (fst E2 encUnary)
    have hj := (snd E1 encUnary).comp (fst E2 encUnary)
    have hk := snd E2 encUnary
    have hCi := listGetDWithInput (hCs.comp hH) hi []
    have hlt := unary_lt.comp (hk.prod ((length (enc := encUnary)).comp hCi))
    have hbr1 := hmkEdge (hIdxD_gen hH hi hj hk) (hn.comp hH)
      (hIdxD_gen hH hi hj (unary_add.comp (hk.prod (const 1))))
    have hbr2 := hmkEdge (hIdxD_gen hH hi hj hk) (unary_add.comp ((hn1.comp hH).prod hi))
      (hIdxD_gen hH hi hj (const 0))
    exact (hlt.ite' hbr1 hbr2).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      by_cases h : p.2 < ((cleanHSSets p.1.1.1).getD p.1.1.2 []).length <;> simp
  -- F edges
  have hFEdges : ComputableInPolyTime (fun H =>
      (List.range H.numElements).flatMap fun r =>
        [(eeIdxF H.numElements (cleanHSSets H) r 0, r, eeIdxF H.numElements (cleanHSSets H) r 1),
         (eeIdxF H.numElements (cleanHSSets H) r 0, H.numElements,
           eeIdxF H.numElements (cleanHSSets H) r 1)])
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hn) ?_
    have hH := fst encHittingSetSystem encUnary
    have hr := snd encHittingSetSystem encUnary
    have he1 := hmkEdge (hIdxF_gen hH hr (const 0)) hr (hIdxF_gen hH hr (const 1))
    have he2 := hmkEdge (hIdxF_gen hH hr (const 0)) (hn.comp hH) (hIdxF_gen hH hr (const 1))
    exact ComputableInPolyTime.cons' he1 (ComputableInPolyTime.cons' he2 (const []))
  have hEdges : ComputableInPolyTime (fun H => (edgeEmbFinLTS H).edges)
      encHittingSetSystem (encList encFinEdge) :=
    (listAppend encFinEdge).comp (((listAppend encFinEdge).comp (((listAppend encFinEdge).comp
      (((listAppend encFinEdge).comp (((listAppend encFinEdge).comp
        (hInitU.prod hInitV)).prod hInitW)).prod hTEdges)).prod hDEdges)).prod hFEdges)
  have htuple := hnumS.prod (hnumE.prod ((const (encOut := encUnary) 0).prod hEdges))
  exact htuple.of_enc_eq fun _ => rfl

/-- Decision-problem reduction from `HittingSet` to `EdgeRemovalEmbedding` (and
`StateRemovalEmbedding`). -/
@[expose] def edgeEmbReduce (inst : HittingSetInstance) : FinLTS × ℕ :=
  if inst.system.hittableBool then (edgeEmbFinLTS inst.system, inst.bound)
  else (⟨0, 0, 0, []⟩, 0)

theorem eeEventToFin_var_val (H : HittingSetSystem) (r : Fin H.numElements) :
    (eeEventToFin H (.var r)).1 = r.1 :=
  rfl

theorem eeEventToFin_a_val (H : HittingSetSystem) :
    (eeEventToFin H .a).1 = H.numElements :=
  rfl

theorem edgeEmbReduce_eq_ite (inst : HittingSetInstance) :
    edgeEmbReduce inst =
      if inst.system.hittableBool then (edgeEmbFinLTS inst.system, inst.bound)
      else (⟨0, 0, 0, []⟩, 0) :=
  rfl

theorem edgeEmbReduce_snd_le (inst : HittingSetInstance) :
    (edgeEmbReduce inst).2 ≤ inst.bound := by
  unfold edgeEmbReduce
  split_ifs <;> simp

theorem computableInPolyTime_edgeEmbReduce :
    ComputableInPolyTime edgeEmbReduce encHittingSet encRemovalInstance := by
  have hsys := computableInPolyTime_hsInstSystem
  have hbd := computableInPolyTime_hsInstBound
  have hchk := HittingSetSystem.computableInPolyTime_hittableBool.comp hsys
  have hyes := (computableInPolyTime_edgeEmbFinLTS.comp hsys).prod hbd
  exact (hchk.ite' hyes (const (⟨0, 0, 0, []⟩, 0))).of_enc_eq fun _ =>
    congrArg encRemovalInstance rfl

theorem edgeEmbReduce_mem_iff (inst : HittingSetInstance) :
    edgeEmbReduce inst ∈ EdgeRemovalEmbedding ↔ inst ∈ HittingSet := by
  unfold edgeEmbReduce
  by_cases hhit : inst.system.hittableBool = true
  · simp only [hhit, ↓reduceIte]
    have hH : inst.system.Hittable :=
      (HittingSetSystem.hittableBool_eq_true_iff inst.system).mp hhit
    obtain ⟨hwf, eS, eE, hinit, hedge, hreach⟩ := edgeEmbFinLTS_equiv hH
    let hbd : ∀ C ∈ cleanHSSets inst.system, 1 ≤ C.length ∧ ∀ x ∈ C, x < inst.system.numElements :=
      fun C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    simp only [mem_EdgeRemovalEmbedding_iff, mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf', _, B, hBe, hcard, hsep⟩
      by_cases hlam : inst.system.numElements < inst.bound
      · obtain ⟨Z, hZ⟩ := hH
        have hsub : Z ⊆ Finset.range inst.system.numElements := fun x hx =>
          Finset.mem_range.mpr (hZ.1 x hx)
        have hZc : Z.card ≤ inst.system.numElements := by simpa using Finset.card_le_card hsub
        exact ⟨Z, hZ, hZc.trans hlam.le⟩
      · have hinit' : eS.symm ((edgeEmbFinLTS inst.system).toDetLTS hwf.1).init =
            (eeDetLTS inst.system.numElements (cleanHSSets inst.system) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s',
            ((edgeEmbFinLTS inst.system).toDetLTS hwf.1).HasEdge s e s' ↔
              (eeDetLTS inst.system.numElements (cleanHSSets inst.system) hbd).HasEdge
                (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B .embedding
        have hB'e : B'.IsEdgeRemoval := hprops.2.1 hBe
        have hB'card : B'.removedEdges.ncard ≤ inst.bound := by rw [hprops.2.2.2.2.1]; exact hcard
        have hB'ssp : B'.toDetLTS.HasSSP := hprops.2.2.2.2.2.2.2.mp hsep
        obtain ⟨Z, _, _, hZ, hZc⟩ := edge_removal_ssp_implies_hs hH hbd hB'e
          (hB'card.trans (Nat.le_of_not_lt hlam)) hB'ssp
        exact ⟨Z, hZ, hZc.trans hB'card⟩
    · rintro ⟨Z, hZ, hZcard⟩
      obtain ⟨B, hBe, hBcard, hssp⟩ := edge_removal_hs_implies_ssp hH hbd hZ
      let B' := transportSubLTS eS eE hinit hedge B
      have hprops := transportSubLTS_props eS eE hinit hedge B .embedding
      exact ⟨hwf, hreach, B', hprops.2.1 hBe,
        by rw [hprops.2.2.2.2.1, hBcard]; exact hZcard, hprops.2.2.2.2.2.2.2.mp hssp⟩
  · have hf : inst.system.hittableBool = false := Bool.eq_false_iff.mpr hhit
    simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_EdgeRemovalEmbedding_iff,
      mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf, _⟩; exact absurd hwf.1 (by simp)
    · rintro ⟨Z, hZ, _⟩
      exact absurd ((HittingSetSystem.hittableBool_eq_true_iff _).mpr ⟨Z, hZ⟩) hhit

/-- **Theorem `the:edge_removal_embedding`**: Edge Removal for Embedding is `NP`-complete. -/
theorem edgeRemoval_embedding_npComplete :
    NPComplete encRemovalInstance EdgeRemovalEmbedding :=
  ⟨RemovalProblem_mem_NP .edge .embedding,
    HittingSet_npHard.trans
      ⟨edgeEmbReduce, computableInPolyTime_edgeEmbReduce,
        fun inst => (edgeEmbReduce_mem_iff inst).symm⟩⟩

end Papers.arxiv_2112_03605
