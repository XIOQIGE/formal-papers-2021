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
public import Papers.arxiv_2112_03605.EdgeRemovalRealizationRegions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 3.1: Edge Removal for Language-Simulation and Realization

Flat `FinLTS` serialization `edgeRealFinLTS`, exact isomorphism `edgeRealFinLTS_equiv`,
polynomial-time computability `computableInPolyTime_edgeRealFinLTS`, and **Theorem 2
(`the:edge_removal_realization`)**: `EdgeRemovalLangSim` and `EdgeRemovalRealization` are
`NP`-complete.

## Main definitions

* `edgeRealFinLTS`: flat `FinLTS` serialization of the Section 3.1 / 5.1 gadget LTS.
* `edgeRealReduce`: polynomial-time reduction from `HittingSet` to edge/state removal.

## Main results

* `edgeRealFinLTS_equiv`: `edgeRealFinLTS H` is well-formed, reachable, and isomorphic to
  `erDetLTS` whenever `H` is hittable.
* `computableInPolyTime_edgeRealFinLTS`: polynomial-time computability of `edgeRealFinLTS`.
* `edgeRemoval_realization_npComplete`: **Theorem `the:edge_removal_realization`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
/-! ### Flat `FinLTS` serialization, exact isomorphism, and polynomial-time computability -/

/-- State offset `tBase n Ps i` of the `i`-th family of `T_{i,j}` gadgets. -/
@[expose] def erTBase (n : ℕ) (Ps : List (List ℕ)) (i : ℕ) : ℕ :=
  (n + 1) * ((Ps.take i).map (·.length + 2)).sum

/-- Total number of `T_{i,j}` states across all `i < Ps.length`. -/
@[expose] def erTotalT (n : ℕ) (Ps : List (List ℕ)) : ℕ :=
  (n + 1) * (Ps.map (·.length + 2)).sum

/-- Flat state index of `t(i, j, k)` inside `edgeRealFinLTS`. -/
@[expose] def erIdxT (n : ℕ) (Ps : List (List ℕ)) (i j k : ℕ) : ℕ :=
  1 + erTBase n Ps i + j * ((Ps.getD i []).length + 2) + k

/-- Flat state index of `f(r, b)` inside `edgeRealFinLTS`. -/
@[expose] def erIdxF (n : ℕ) (Ps : List (List ℕ)) (r b : ℕ) : ℕ :=
  1 + erTotalT n Ps + 2 * r + b

/-- Flat state index of `fy(c, b)` inside `edgeRealFinLTS`. -/
@[expose] def erIdxFy (n : ℕ) (Ps : List (List ℕ)) (c b : ℕ) : ℕ :=
  1 + erTotalT n Ps + 2 * n + 2 * c + b

/-- Flat `FinLTS` serialization of the Section 3.1 / 5.1 gadget LTS for a `HittingSetSystem`. -/
@[expose] def edgeRealFinLTS (H : HittingSetSystem) : FinLTS :=
  let n := H.numElements
  let Ps := paddedHSSets H
  let m := Ps.length
  let totalT := erTotalT n Ps
  let numS := 1 + totalT + 2 * n + 2 * (n + 1)
  let numE := 3 * n + 2 + m * (n + 1) + (n + 1)
  let uEv (i j : ℕ) : ℕ := 2 * n + 2 + i * (n + 1) + j
  let vEv (r : ℕ) : ℕ := 2 * n + 2 + m * (n + 1) + r
  let vyEv (c : ℕ) : ℕ := 3 * n + 2 + m * (n + 1) + c
  let initEdges : List FinEdge :=
    ((List.range m).flatMap fun i =>
      (List.range (n + 1)).map fun j => (0, uEv i j, erIdxT n Ps i j 0)) ++
    ((List.range n).map fun r => (0, vEv r, erIdxF n Ps r 0)) ++
    ((List.range (n + 1)).map fun c => (0, vyEv c, erIdxFy n Ps c 0))
  let tEdges : List FinEdge :=
    (List.range m).flatMap fun i =>
      let P := Ps.getD i []
      let mi := P.length
      (List.range (n + 1)).flatMap fun j =>
        (List.range (mi + 1)).map fun k =>
          let ev := if k < mi then P.getD k 0 else P.getD 0 0
          (erIdxT n Ps i j k, ev, erIdxT n Ps i j (k + 1))
  let fEdges : List FinEdge :=
    (List.range n).flatMap fun r =>
      (erIdxF n Ps r 0, r, erIdxF n Ps r 1) ::
        (List.range (n + 1)).map fun h => (erIdxF n Ps r 0, n + 1 + h, erIdxF n Ps r 1)
  let fyEdges : List FinEdge :=
    (List.range (n + 1)).flatMap fun c =>
      (erIdxFy n Ps c 0, n, erIdxFy n Ps c 1) ::
        (List.range (n + 1)).map fun h => (erIdxFy n Ps c 0, n + 1 + h, erIdxFy n Ps c 1)
  ⟨numS, numE, 0, initEdges ++ tEdges ++ fEdges ++ fyEdges⟩

private lemma erTBase_succ (n : ℕ) (Ps : List (List ℕ)) {i : ℕ} (hi : i < Ps.length) :
    erTBase n Ps (i + 1) = erTBase n Ps i + (n + 1) * (Ps[i].length + 2) := by
  unfold erTBase
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton, Nat.mul_add]

private lemma erTBase_le_total (n : ℕ) (Ps : List (List ℕ)) (i : ℕ) :
    erTBase n Ps i ≤ erTotalT n Ps := by
  unfold erTBase erTotalT
  refine Nat.mul_le_mul_left _ ?_
  have hsub := (List.take_sublist i Ps).map (·.length + 2)
  exact hsub.sum_le_sum (fun _ _ => Nat.zero_le _)

private lemma erTBase_mono (n : ℕ) (Ps : List (List ℕ)) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    erTBase n Ps i₁ ≤ erTBase n Ps i₂ := by
  unfold erTBase
  refine Nat.mul_le_mul_left _ ?_
  have htake : Ps.take i₁ = (Ps.take i₂).take i₁ := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [htake]
  exact ((List.take_sublist i₁ (Ps.take i₂)).map (·.length + 2)).sum_le_sum
    (fun _ _ => Nat.zero_le _)

private lemma erIdxT_lt_total {n : ℕ} {Ps : List (List ℕ)} {i j k : ℕ}
    (hi : i < Ps.length) (hj : j < n + 1) (hk : k < Ps[i].length + 2) :
    erTBase n Ps i + j * ((Ps.getD i []).length + 2) + k < erTotalT n Ps := by
  rw [List.getD_eq_getElem _ _ hi]
  have h1 : erTBase n Ps i + j * (Ps[i].length + 2) + k < erTBase n Ps (i + 1) := by
    rw [erTBase_succ n Ps hi]
    have hmul : (j + 1) * (Ps[i].length + 2) ≤ (n + 1) * (Ps[i].length + 2) :=
      Nat.mul_le_mul_right _ hj
    have hexp : (j + 1) * (Ps[i].length + 2) = j * (Ps[i].length + 2) + (Ps[i].length + 2) := by
      ring
    omega
  exact h1.trans_le (erTBase_le_total n Ps (i + 1))

private lemma erIdxT_inj {n : ℕ} {Ps : List (List ℕ)} {i₁ i₂ j₁ j₂ k₁ k₂ : ℕ}
    (hi₁ : i₁ < Ps.length) (hi₂ : i₂ < Ps.length)
    (hj₁ : j₁ < n + 1) (hj₂ : j₂ < n + 1)
    (hk₁ : k₁ < Ps[i₁].length + 2) (hk₂ : k₂ < Ps[i₂].length + 2)
    (heq : erIdxT n Ps i₁ j₁ k₁ = erIdxT n Ps i₂ j₂ k₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : erTBase n Ps i₁ + j₁ * ((Ps.getD i₁ []).length + 2) + k₁ <
          erTBase n Ps (i₁ + 1) := by
        rw [List.getD_eq_getElem _ _ hi₁, erTBase_succ n Ps hi₁]
        have : (j₁ + 1) * (Ps[i₁].length + 2) ≤ (n + 1) * (Ps[i₁].length + 2) :=
          Nat.mul_le_mul_right _ hj₁
        have : (j₁ + 1) * (Ps[i₁].length + 2) = j₁ * (Ps[i₁].length + 2) + (Ps[i₁].length + 2) := by
          ring
        omega
      have h2 := erTBase_mono n Ps (show i₁ + 1 ≤ i₂ by omega)
      unfold erIdxT at heq; omega
    · have h1 : erTBase n Ps i₂ + j₂ * ((Ps.getD i₂ []).length + 2) + k₂ <
          erTBase n Ps (i₂ + 1) := by
        rw [List.getD_eq_getElem _ _ hi₂, erTBase_succ n Ps hi₂]
        have : (j₂ + 1) * (Ps[i₂].length + 2) ≤ (n + 1) * (Ps[i₂].length + 2) :=
          Nat.mul_le_mul_right _ hj₂
        have : (j₂ + 1) * (Ps[i₂].length + 2) = j₂ * (Ps[i₂].length + 2) + (Ps[i₂].length + 2) := by
          ring
        omega
      have h2 := erTBase_mono n Ps (show i₂ + 1 ≤ i₁ by omega)
      unfold erIdxT at heq; omega
  subst hi
  unfold erIdxT at heq
  rw [List.getD_eq_getElem _ _ hi₁] at heq
  set W := Ps[i₁].length + 2
  have hrem : j₁ * W + k₁ = j₂ * W + k₂ := by omega
  have hj : j₁ = j₂ := by
    rw [mul_comm j₁, mul_comm j₂] at hrem
    have hdiv := congrArg (· / W) hrem
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂] at hdiv
    simpa using hdiv
  subst hj
  exact ⟨rfl, rfl, by omega⟩

/-- Exact encoding map `ERState → Fin (edgeRealFinLTS H).numStates`. -/
@[expose] def erStateToFin (H : HittingSetSystem) :
    ERState H.numElements (paddedHSSets H) → Fin (edgeRealFinLTS H).numStates
  | .init => ⟨0, by simp [edgeRealFinLTS]⟩
  | .t i j k =>
    ⟨erIdxT H.numElements (paddedHSSets H) i.1 j.1 k.1, by
      have h := erIdxT_lt_total i.2 j.2 k.2
      simp only [edgeRealFinLTS, erIdxT]; omega⟩
  | .f r b =>
    ⟨erIdxF H.numElements (paddedHSSets H) r.1 b.1, by
      simp only [edgeRealFinLTS, erIdxF]; omega⟩
  | .fy c b =>
    ⟨erIdxFy H.numElements (paddedHSSets H) c.1 b.1, by
      simp only [edgeRealFinLTS, erIdxFy]; omega⟩

theorem erStateToFin_f_val (H : HittingSetSystem) (r : Fin H.numElements) (b : Fin 2) :
    (erStateToFin H (.f r b)).1 = erIdxF H.numElements (paddedHSSets H) r.1 b.1 :=
  rfl

/-- Exact encoding map `EREvent → Fin (edgeRealFinLTS H).numEvents`. -/
@[expose] def erEventToFin (H : HittingSetSystem) :
    EREvent H.numElements (paddedHSSets H) → Fin (edgeRealFinLTS H).numEvents
  | .var r => ⟨r.1, by simp only [edgeRealFinLTS]; omega⟩
  | .dummyY => ⟨H.numElements, by simp only [edgeRealFinLTS]; omega⟩
  | .a h => ⟨H.numElements + 1 + h.1, by simp only [edgeRealFinLTS]; omega⟩
  | .u i j =>
    ⟨2 * H.numElements + 2 + i.1 * (H.numElements + 1) + j.1, by
      have hmul : (i.1 + 1) * (H.numElements + 1) ≤
          (paddedHSSets H).length * (H.numElements + 1) :=
        Nat.mul_le_mul_right _ i.2
      have hexp : (i.1 + 1) * (H.numElements + 1) =
          i.1 * (H.numElements + 1) + (H.numElements + 1) := by ring
      simp only [edgeRealFinLTS]; omega⟩
  | .v r =>
    ⟨2 * H.numElements + 2 + (paddedHSSets H).length * (H.numElements + 1) + r.1, by
      simp only [edgeRealFinLTS]; omega⟩
  | .vy c =>
    ⟨3 * H.numElements + 2 + (paddedHSSets H).length * (H.numElements + 1) + c.1, by
      simp only [edgeRealFinLTS]; omega⟩

private lemma erStateToFin_bijective (H : HittingSetSystem) :
    Function.Bijective (erStateToFin H) := by
  let n := H.numElements
  let Ps := paddedHSSets H
  have hinj : Function.Injective (erStateToFin H) := by
    intro s₁ s₂ heq
    have hval := congrArg Fin.val heq
    cases s₁ <;> cases s₂ <;> simp only [erStateToFin, erIdxT, erIdxF, erIdxFy] at hval
    all_goals try rfl
    · rename_i i j k
      have := erIdxT_lt_total i.2 j.2 k.2; omega
    · omega
    · omega
    · rename_i i j k
      have := erIdxT_lt_total i.2 j.2 k.2; omega
    · rename_i i₁ j₁ k₁ i₂ j₂ k₂
      obtain ⟨hi, hj, hk⟩ := erIdxT_inj i₁.2 i₂.2 j₁.2 j₂.2 k₁.2 k₂.2 hval
      have hi' : i₁ = i₂ := Fin.ext hi
      subst hi'
      exact congrArg₂ (ERState.t i₁) (Fin.ext hj) (Fin.ext hk)
    · rename_i i j k _ _
      have := erIdxT_lt_total i.2 j.2 k.2; omega
    · rename_i i j k _ _
      have := erIdxT_lt_total i.2 j.2 k.2; omega
    · omega
    · rename_i _ _ i j k
      have := erIdxT_lt_total i.2 j.2 k.2; omega
    · rename_i r₁ b₁ r₂ b₂
      exact congrArg₂ ERState.f (Fin.ext (by omega)) (Fin.ext (by omega))
    · omega
    · omega
    · rename_i _ _ i j k
      have := erIdxT_lt_total i.2 j.2 k.2; omega
    · omega
    · rename_i c₁ b₁ c₂ b₂
      exact congrArg₂ ERState.fy (Fin.ext (by omega)) (Fin.ext (by omega))
  refine ⟨hinj, fun s => ?_⟩
  rcases s with ⟨v, hv⟩
  simp only [edgeRealFinLTS] at hv
  by_cases h0 : v = 0
  · exact ⟨.init, Fin.ext (by simp [erStateToFin, h0])⟩
  · by_cases hT : v < 1 + erTotalT n Ps
    · -- Find unique `i < Ps.length` with `erTBase n Ps i ≤ v - 1 < erTBase n Ps (i + 1)`.
      have hex_i : ∃ i : ℕ, i < Ps.length ∧ erTBase n Ps i ≤ v - 1 ∧
          v - 1 < erTBase n Ps (i + 1) := by
        have haux : ∀ k, k ≤ Ps.length → v - 1 < erTBase n Ps k →
            ∃ i < k, erTBase n Ps i ≤ v - 1 ∧ v - 1 < erTBase n Ps (i + 1) := by
          intro k
          induction k with
          | zero => intro _ hlt0; simp [erTBase] at hlt0
          | succ m ih =>
            intro hm hlt
            by_cases hlast : erTBase n Ps m ≤ v - 1
            · exact ⟨m, by omega, hlast, hlt⟩
            · obtain ⟨i, hi, hlo, hhi⟩ := ih (by omega) (by omega)
              exact ⟨i, by omega, hlo, hhi⟩
        exact haux Ps.length le_rfl (by unfold erTBase erTotalT at *; rw [List.take_length]; omega)
      obtain ⟨i, hi, hlo, hhi⟩ := hex_i
      rw [erTBase_succ n Ps hi] at hhi
      let rem := v - 1 - erTBase n Ps i
      let W := Ps[i].length + 2
      have hrem_lt : rem < (n + 1) * W := by dsimp only [rem, W]; omega
      let j := rem / W
      let k := rem % W
      have hj : j < n + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hk : k < W := Nat.mod_lt rem (by dsimp only [W]; omega)
      refine ⟨.t ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩, Fin.ext ?_⟩
      dsimp only [n, Ps] at hi hj hk hlo hhi ⊢
      simp only [erStateToFin, erIdxT, List.getD_eq_getElem _ _ hi]
      have hdiv := Nat.div_add_mod rem W
      have hcomm : j * W = W * j := mul_comm _ _
      dsimp only [n, Ps, rem, W, j, k] at *; omega
    · by_cases hF : v < 1 + erTotalT n Ps + 2 * n
      · let rem := v - (1 + erTotalT n Ps)
        refine ⟨.f ⟨rem / 2, by dsimp only [n, Ps, rem] at *; omega⟩
          ⟨rem % 2, by dsimp only [rem]; omega⟩, Fin.ext ?_⟩
        simp only [erStateToFin, erIdxF]; dsimp only [n, Ps, rem] at *; omega
      · let rem := v - (1 + erTotalT n Ps + 2 * n)
        refine ⟨.fy ⟨rem / 2, by dsimp only [n, Ps, rem] at *; omega⟩
          ⟨rem % 2, by dsimp only [rem]; omega⟩, Fin.ext ?_⟩
        simp only [erStateToFin, erIdxFy]; dsimp only [n, Ps, rem] at *; omega

private lemma erEventToFin_bijective (H : HittingSetSystem) :
    Function.Bijective (erEventToFin H) := by
  let n := H.numElements
  let Ps := paddedHSSets H
  have hinj : Function.Injective (erEventToFin H) := by
    intro e₁ e₂ heq
    have hval := congrArg Fin.val heq
    cases e₁ <;> cases e₂ <;> simp only [erEventToFin] at hval
    all_goals try rfl
    · exact congrArg EREvent.var (Fin.ext hval)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact congrArg EREvent.a (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rename_i i₁ j₁ i₂ j₂
      have hrem : i₁.1 * (n + 1) + j₁.1 = i₂.1 * (n + 1) + j₂.1 := by dsimp only [n, Ps] at *; omega
      have hi : i₁.1 = i₂.1 := by
        rw [mul_comm i₁.1, mul_comm i₂.1] at hrem
        have hdiv := congrArg (· / (n + 1)) hrem
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2] at hdiv
        simpa using hdiv
      rw [hi] at hrem
      exact congrArg₂ EREvent.u (Fin.ext hi) (Fin.ext (by omega))
    · rename_i i₁ j₁ _
      have hmul : (i₁.1 + 1) * (n + 1) ≤ Ps.length * (n + 1) := Nat.mul_le_mul_right _ i₁.2
      have : (i₁.1 + 1) * (n + 1) = i₁.1 * (n + 1) + (n + 1) := by ring
      dsimp only [n, Ps] at *; omega
    · rename_i i₁ j₁ _
      have hmul : (i₁.1 + 1) * (n + 1) ≤ Ps.length * (n + 1) := Nat.mul_le_mul_right _ i₁.2
      have : (i₁.1 + 1) * (n + 1) = i₁.1 * (n + 1) + (n + 1) := by ring
      dsimp only [n, Ps] at *; omega
    · omega
    · omega
    · omega
    · rename_i _ i₂ j₂
      have hmul : (i₂.1 + 1) * (n + 1) ≤ Ps.length * (n + 1) := Nat.mul_le_mul_right _ i₂.2
      have : (i₂.1 + 1) * (n + 1) = i₂.1 * (n + 1) + (n + 1) := by ring
      dsimp only [n, Ps] at *; omega
    · exact congrArg EREvent.v (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · rename_i _ i₂ j₂
      have hmul : (i₂.1 + 1) * (n + 1) ≤ Ps.length * (n + 1) := Nat.mul_le_mul_right _ i₂.2
      have : (i₂.1 + 1) * (n + 1) = i₂.1 * (n + 1) + (n + 1) := by ring
      dsimp only [n, Ps] at *; omega
    · omega
    · exact congrArg EREvent.vy (Fin.ext (by omega))
  refine ⟨hinj, fun e => ?_⟩
  rcases e with ⟨v, hv⟩
  simp only [edgeRealFinLTS] at hv
  by_cases h1 : v < n
  · exact ⟨.var ⟨v, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : v = n
    · exact ⟨.dummyY, Fin.ext (by simp [erEventToFin, h2, n])⟩
    · by_cases h3 : v < 2 * n + 2
      · exact ⟨.a ⟨v - (n + 1), by omega⟩, Fin.ext (by simp [erEventToFin]; omega)⟩
      · by_cases h4 : v < 2 * n + 2 + Ps.length * (n + 1)
        · let rem := v - (2 * n + 2)
          let i := rem / (n + 1)
          let j := rem % (n + 1)
          have hi : i < Ps.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
          have hj : j < n + 1 := Nat.mod_lt rem (by omega)
          refine ⟨.u ⟨i, hi⟩ ⟨j, hj⟩, Fin.ext ?_⟩
          simp only [erEventToFin]
          have hdiv := Nat.div_add_mod rem (n + 1)
          have hcomm : i * (n + 1) = (n + 1) * i := mul_comm _ _
          dsimp only [n, Ps, rem, i, j] at *; omega
        · by_cases h5 : v < 3 * n + 2 + Ps.length * (n + 1)
          · exact ⟨.v ⟨v - (2 * n + 2 + Ps.length * (n + 1)), by omega⟩,
              Fin.ext (by simp [erEventToFin]; dsimp only [n, Ps] at *; omega)⟩
          · exact ⟨.vy ⟨v - (3 * n + 2 + Ps.length * (n + 1)), by dsimp only [n, Ps] at *; omega⟩,
              Fin.ext (by simp [erEventToFin]; dsimp only [n, Ps] at *; omega)⟩

/-- `edgeRealFinLTS H` is well-formed, reachable, and canonically isomorphic (via `erStateToFin` /
`erEventToFin`) to `erDetLTS` whenever `H` is hittable. -/
theorem edgeRealFinLTS_equiv_maps {H : HittingSetSystem} (hH : H.Hittable) :
    let hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1 :=
      fun _P hP => let hp := paddedHSSets_props hH hP; ⟨hp.1, hp.2.2.1⟩
    ∃ (hwf : (edgeRealFinLTS H).WellFormed)
      (eS : ERState H.numElements (paddedHSSets H) ≃ Fin (edgeRealFinLTS H).numStates)
      (eE : EREvent H.numElements (paddedHSSets H) ≃ Fin (edgeRealFinLTS H).numEvents),
      eS (erDetLTS H.numElements (paddedHSSets H) hbd).init =
        ((edgeRealFinLTS H).toDetLTS hwf.1).init ∧
      (∀ s e s', (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge s e s' ↔
        ((edgeRealFinLTS H).toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s')) ∧
      ((edgeRealFinLTS H).toDetLTS hwf.1).IsReachable ∧
      (∀ s, (eS s).1 = (erStateToFin H s).1) ∧
      (∀ e, (eE e).1 = (erEventToFin H e).1) := by
  intro hbd
  let n := H.numElements
  let Ps := paddedHSSets H
  let A := edgeRealFinLTS H
  let eS : ERState n Ps ≃ Fin A.numStates := Equiv.ofBijective _ (erStateToFin_bijective H)
  let eE : EREvent n Ps ≃ Fin A.numEvents := Equiv.ofBijective _ (erEventToFin_bijective H)
  have hmem_iff : ∀ t : FinEdge, t ∈ A.edges ↔
      ∃ s e s', (erDetLTS n Ps hbd).HasEdge s e s' ∧
        t = ((eS s).1, (eE e).1, (eS s').1) := by
    intro t
    have heS : ∀ s, (eS s).1 = (erStateToFin H s).1 := fun _ => rfl
    have heE : ∀ e, (eE e).1 = (erEventToFin H e).1 := fun _ => rfl
    constructor
    · intro ht
      simp only [A, edgeRealFinLTS, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_cons] at ht
      rcases ht with (((((⟨i, hi, j, hj, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨c, hc, rfl⟩) |
        ⟨i, hi, j, hj, k, hk, rfl⟩) | ⟨r, hr, (rfl | ⟨h, hh, rfl⟩)⟩) |
        ⟨c, hc, (rfl | ⟨h, hh, rfl⟩)⟩)
      · exact ⟨.init, .u ⟨i, hi⟩ ⟨j, hj⟩, .t ⟨i, hi⟩ ⟨j, hj⟩ ⟨0, by omega⟩, rfl, rfl⟩
      · exact ⟨.init, .v ⟨r, hr⟩, .f ⟨r, hr⟩ 0, rfl, rfl⟩
      · exact ⟨.init, .vy ⟨c, hc⟩, .fy ⟨c, hc⟩ 0, rfl, rfl⟩
      · have hP := hbd Ps[i] (List.getElem_mem hi)
        rw [List.getD_eq_getElem _ _ hi] at hk
        refine ⟨.t ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by dsimp only [Ps] at hk ⊢; omega⟩,
          erStepEvent hbd ⟨i, hi⟩ k hk,
          .t ⟨i, hi⟩ ⟨j, hj⟩ ⟨k + 1, by dsimp only [Ps] at hk ⊢; omega⟩, by
            dsimp only [Ps]
            simp only [DetLTS.hasEdge_iff, erDetLTS_delta_t, hk, ↓reduceDIte, ↓reduceIte], ?_⟩
        simp only [heS, heE, erStateToFin, erStepEvent_eq_dite, erElemEvent_eq_dite,
          List.getD_eq_getElem _ _ hi, Prod.mk.injEq, true_and, and_true]
        dsimp only [n, Ps] at hk hP ⊢
        by_cases hlt : k < (paddedHSSets H)[i].length
        · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ hlt]
          have hlt_n := hP.2 _ (List.getElem_mem hlt)
          by_cases hn1 : (paddedHSSets H)[i][k]'hlt < H.numElements
          · simp [hn1, erEventToFin]
          · simp only [hn1, ↓reduceDIte, erEventToFin]; omega
        · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by omega : 0 < (paddedHSSets H)[i].length)]
          have h0n := (paddedHSSets_props hH (List.getElem_mem hi)).2.2.2.1 (by omega)
          simp [h0n, erEventToFin]
      · exact ⟨.f ⟨r, hr⟩ 0, .var ⟨r, hr⟩, .f ⟨r, hr⟩ 1,
          by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f], rfl⟩
      · exact ⟨.f ⟨r, hr⟩ 0, .a ⟨h, hh⟩, .f ⟨r, hr⟩ 1,
          by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f], rfl⟩
      · exact ⟨.fy ⟨c, hc⟩ 0, .dummyY, .fy ⟨c, hc⟩ 1,
          by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy], rfl⟩
      · exact ⟨.fy ⟨c, hc⟩ 0, .a ⟨h, hh⟩, .fy ⟨c, hc⟩ 1,
          by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy], rfl⟩
    · rintro ⟨s, e, s', htr, ht⟩
      simp only [A, edgeRealFinLTS, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_cons]
      rw [ht]
      cases s with
      | init =>
        cases e <;>
          simp only [DetLTS.hasEdge_iff, erDetLTS_delta_init, Option.some.injEq,
            reduceCtorEq] at htr
        · subst htr; rename_i i j
          left; left; left; left; left; exact ⟨i.1, i.2, j.1, j.2, rfl⟩
        · subst htr; rename_i r
          left; left; left; left; right; exact ⟨r.1, r.2, rfl⟩
        · subst htr; rename_i c
          left; left; left; right; exact ⟨c.1, c.2, rfl⟩
      | t i j k =>
        simp only [DetLTS.hasEdge_iff, erDetLTS_delta_t] at htr
        split_ifs at htr with hk heq
        · simp only [Option.some.injEq] at htr
          subst htr; subst heq
          left; left; right
          refine ⟨i.1, i.2, j.1, j.2, k.1, by rwa [List.getD_eq_getElem _ _ i.2], ?_⟩
          have hP := hbd Ps[i.1] (List.getElem_mem i.2)
          have hS1 : (eS (.t i j k)).1 = erIdxT n Ps i.1 j.1 k.1 := heS _
          have hS2 : (eS (.t i j ⟨k.1 + 1, by dsimp only [Ps] at hk ⊢; omega⟩)).1 =
              erIdxT n Ps i.1 j.1 (k.1 + 1) := heS _
          have hE1 : (eE (erStepEvent hbd i k.1 hk)).1 =
              (erEventToFin H (erStepEvent hbd i k.1 hk)).1 := heE _
          rw [hS1, hS2, hE1]
          simp only [Prod.mk.injEq, erStepEvent_eq_dite, erElemEvent_eq_dite]
          rw [List.getD_eq_getElem _ _ i.2]
          dsimp only [n, Ps] at hk hP ⊢
          by_cases hlt : k.1 < (paddedHSSets H)[i.1].length
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ hlt]
            have hlt_n := hP.2 _ (List.getElem_mem hlt)
            by_cases hn1 : (paddedHSSets H)[i.1][k.1]'hlt < H.numElements
            · simp [hn1, erEventToFin]
            · simp only [hn1, ↓reduceDIte, erEventToFin]; exact ⟨trivial, by omega, trivial⟩
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
            have h0pos : 0 < (paddedHSSets H)[i.1].length := by have := hP.1; omega
            rw [List.getD_eq_getElem _ _ h0pos]
            have h0n : (paddedHSSets H)[i.1][0]'h0pos < H.numElements :=
              (paddedHSSets_props hH (List.getElem_mem i.2)).2.2.2.1 h0pos
            simp [h0n, erEventToFin]
      | f r b =>
        fin_cases b
        · cases e with
          | var r' =>
            simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, ↓reduceIte] at htr
            split_ifs at htr with hr
            · rcases hr.symm with rfl; simp only [Option.some.injEq] at htr; subst htr
              left; right; exact ⟨r.1, r.2, Or.inl rfl⟩
          | a h =>
            simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, ↓reduceIte, Option.some.injEq] at htr
            subst htr; left; right; exact ⟨r.1, r.2, Or.inr ⟨h.1, h.2, rfl⟩⟩
          | _ => simp [DetLTS.hasEdge_iff, erDetLTS_delta_f] at htr
        · simp [DetLTS.hasEdge_iff, erDetLTS_delta_f] at htr
      | fy c b =>
        fin_cases b
        · cases e with
          | dummyY =>
            simp only [DetLTS.hasEdge_iff, erDetLTS_delta_fy, ↓reduceIte, Option.some.injEq] at htr
            subst htr; right; exact ⟨c.1, c.2, Or.inl rfl⟩
          | a h =>
            simp only [DetLTS.hasEdge_iff, erDetLTS_delta_fy, ↓reduceIte, Option.some.injEq] at htr
            subst htr; right; exact ⟨c.1, c.2, Or.inr ⟨h.1, h.2, rfl⟩⟩
          | _ => simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy] at htr
        · simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy] at htr
  -- Prove `A.WellFormed`: bounds, determinism, and `Nodup`.
  have hwf : A.WellFormed := by
    refine ⟨by simp [A, edgeRealFinLTS], ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, e, s', _, rfl⟩ := (hmem_iff t).mp ht
      exact ⟨(eS s).2, (eE e).2, (eS s').2⟩
    · intro t₁ ht₁ t₂ ht₂ h1 h2
      obtain ⟨s₁, e₁, s₁', htr₁, rfl⟩ := (hmem_iff t₁).mp ht₁
      obtain ⟨s₂, e₂, s₂', htr₂, rfl⟩ := (hmem_iff t₂).mp ht₂
      have hs : s₁ = s₂ := eS.injective (Fin.ext h1)
      have he : e₁ = e₂ := eE.injective (Fin.ext h2)
      subst hs; subst he
      have hs' := DetLTS.hasEdge_unique htr₁ htr₂
      subst hs'; rfl
    · -- `Nodup` of `initEdges ++ tEdges ++ fEdges ++ fyEdges` by disjoint source-state ranges.
      simp only [A, edgeRealFinLTS]
      have hnd_u : ((List.range Ps.length).flatMap fun i =>
          (List.range (n + 1)).map fun j =>
            (0, 2 * n + 2 + i * (n + 1) + j, erIdxT n Ps i j 0)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => (List.nodup_range.map fun j₁ j₂ h => by
          simp only [Prod.mk.injEq] at h; omega),
          List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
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
      have hnd_v : ((List.range n).map fun r =>
          (0, 2 * n + 2 + Ps.length * (n + 1) + r, erIdxF n Ps r 0)).Nodup :=
        List.nodup_range.map fun r₁ r₂ h => by simp only [Prod.mk.injEq] at h; omega
      have hnd_vy : ((List.range (n + 1)).map fun c =>
          (0, 3 * n + 2 + Ps.length * (n + 1) + c, erIdxFy n Ps c 0)).Nodup :=
        List.nodup_range.map fun c₁ c₂ h => by simp only [Prod.mk.injEq] at h; omega
      have hnd_init : (((List.range Ps.length).flatMap fun i =>
          (List.range (n + 1)).map fun j =>
            (0, 2 * n + 2 + i * (n + 1) + j, erIdxT n Ps i j 0)) ++
          ((List.range n).map fun r =>
            (0, 2 * n + 2 + Ps.length * (n + 1) + r, erIdxF n Ps r 0)) ++
          ((List.range (n + 1)).map fun c =>
            (0, 3 * n + 2 + Ps.length * (n + 1) + c, erIdxFy n Ps c 0))).Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hnd_u, hnd_v, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩, hnd_vy, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
        · obtain ⟨i, hi, ht₁'⟩ := List.mem_flatMap.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht₁'
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht₂
          simp only [List.mem_range] at hi hj hr
          simp only [Prod.mk.injEq] at heq
          have hmul : (i + 1) * (n + 1) ≤ Ps.length * (n + 1) := Nat.mul_le_mul_right _ hi
          have : (i + 1) * (n + 1) = i * (n + 1) + (n + 1) := by ring
          omega
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht₂
          simp only [List.mem_range] at hc
          rcases List.mem_append.mp ht₁ with h | h
          · obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp h
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'
            simp only [List.mem_range] at hi hj
            simp only [Prod.mk.injEq] at heq
            have hmul : (i + 1) * (n + 1) ≤ Ps.length * (n + 1) := Nat.mul_le_mul_right _ hi
            have : (i + 1) * (n + 1) = i * (n + 1) + (n + 1) := by ring
            omega
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
            simp only [List.mem_range] at hr
            simp only [Prod.mk.injEq] at heq; omega
      have hnd_t : ((List.range Ps.length).flatMap fun i =>
          (List.range (n + 1)).flatMap fun j =>
            (List.range ((Ps.getD i []).length + 1)).map fun k =>
              (erIdxT n Ps i j k,
                if k < (Ps.getD i []).length then (Ps.getD i []).getD k 0
                else (Ps.getD i []).getD 0 0,
                erIdxT n Ps i j (k + 1))).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i hi => ?_,
          List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        · have hi' : i < Ps.length := List.mem_range.mp hi
          rw [List.nodup_flatMap]
          refine ⟨fun j hj => List.nodup_range.map fun k₁ k₂ h => by
              simp only [Prod.mk.injEq, erIdxT] at h; omega,
            List.nodup_range.pairwise_of_forall_ne fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
          intro t ht1 ht2
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
          simp only [List.mem_range] at hj₁ hj₂ hk₁ hk₂
          rw [List.getD_eq_getElem _ _ hi'] at hk₁ hk₂
          simp only [Prod.mk.injEq] at heq
          exact hne (erIdxT_inj (k₁ := k₁) (k₂ := k₂) hi' hi' hj₁ hj₂
            (by omega) (by omega) heq.1.symm).2.1
        · intro t ht1 ht2
          obtain ⟨j₁, hj₁, ht1'⟩ := List.mem_flatMap.mp ht1
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1'
          obtain ⟨j₂, hj₂, ht2'⟩ := List.mem_flatMap.mp ht2
          obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2'
          simp only [List.mem_range] at hi₁ hi₂ hj₁ hj₂ hk₁ hk₂
          rw [List.getD_eq_getElem _ _ hi₁] at hk₁
          rw [List.getD_eq_getElem _ _ hi₂] at hk₂
          simp only [Prod.mk.injEq] at heq
          exact hne (erIdxT_inj (k₁ := k₁) (k₂ := k₂) hi₁ hi₂ hj₁ hj₂
            (by omega) (by omega) heq.1.symm).1
      have hnd_f : ((List.range n).flatMap fun r =>
          (erIdxF n Ps r 0, r, erIdxF n Ps r 1) ::
            (List.range (n + 1)).map fun h =>
              (erIdxF n Ps r 0, n + 1 + h, erIdxF n Ps r 1)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun r hr => ?_,
          List.nodup_range.pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm => ?_, List.nodup_range.map fun h₁ h₂ h => by
            simp only [Prod.mk.injEq] at h; omega⟩
          obtain ⟨h, _, heq⟩ := List.mem_map.mp hm
          simp only [List.mem_range] at hr
          simp only [Prod.mk.injEq] at heq; omega
        · intro t ht1 ht2
          rcases List.mem_cons.mp ht1 with rfl | h1 <;>
            rcases List.mem_cons.mp ht2 with h2 | h2
          · simp only [Prod.mk.injEq, erIdxF] at h2; omega
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
            simp only [Prod.mk.injEq, erIdxF] at heq; omega
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            simp only [Prod.mk.injEq, erIdxF] at h2; omega
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
            simp only [Prod.mk.injEq, erIdxF] at heq; omega
      have hnd_fy : ((List.range (n + 1)).flatMap fun c =>
          (erIdxFy n Ps c 0, n, erIdxFy n Ps c 1) ::
            (List.range (n + 1)).map fun h =>
              (erIdxFy n Ps c 0, n + 1 + h, erIdxFy n Ps c 1)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun c _ => ?_,
          List.nodup_range.pairwise_of_forall_ne fun c₁ _ c₂ _ hne => ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm => ?_, List.nodup_range.map fun h₁ h₂ h => by
            simp only [Prod.mk.injEq] at h; omega⟩
          obtain ⟨h, _, heq⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at heq; omega
        · intro t ht1 ht2
          rcases List.mem_cons.mp ht1 with rfl | h1 <;>
            rcases List.mem_cons.mp ht2 with h2 | h2
          · simp only [Prod.mk.injEq, erIdxFy] at h2; omega
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
            simp only [Prod.mk.injEq, erIdxFy] at heq; omega
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            simp only [Prod.mk.injEq, erIdxFy] at h2; omega
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
            simp only [Prod.mk.injEq, erIdxFy] at heq; omega
      have hsrc_init : ∀ t : FinEdge, t ∈
          ((List.range Ps.length).flatMap fun i =>
            (List.range (n + 1)).map fun j =>
              (0, 2 * n + 2 + i * (n + 1) + j, erIdxT n Ps i j 0)) ++
          ((List.range n).map fun r =>
            (0, 2 * n + 2 + Ps.length * (n + 1) + r, erIdxF n Ps r 0)) ++
          ((List.range (n + 1)).map fun c =>
            (0, 3 * n + 2 + Ps.length * (n + 1) + c, erIdxFy n Ps c 0)) → t.1 = 0 := by
        intro t ht
        simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht
        rcases ht with ((⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> rfl
      have hsrc_t : ∀ t : FinEdge, t ∈
          ((List.range Ps.length).flatMap fun i =>
            (List.range (n + 1)).flatMap fun j =>
              (List.range ((Ps.getD i []).length + 1)).map fun k =>
                (erIdxT n Ps i j k,
                  if k < (Ps.getD i []).length then (Ps.getD i []).getD k 0
                  else (Ps.getD i []).getD 0 0,
                  erIdxT n Ps i j (k + 1))) → 1 ≤ t.1 ∧ t.1 < 1 + erTotalT n Ps := by
        intro t ht
        obtain ⟨i, hi, ht'⟩ := List.mem_flatMap.mp ht
        obtain ⟨j, hj, ht''⟩ := List.mem_flatMap.mp ht'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht''
        simp only [List.mem_range] at hi hj hk
        rw [List.getD_eq_getElem _ _ hi] at hk
        have hlt := erIdxT_lt_total (k := k) hi hj (by omega)
        simp only [erIdxT]; omega
      have hsrc_f : ∀ t : FinEdge, t ∈
          ((List.range n).flatMap fun r =>
            (erIdxF n Ps r 0, r, erIdxF n Ps r 1) ::
              (List.range (n + 1)).map fun h =>
                (erIdxF n Ps r 0, n + 1 + h, erIdxF n Ps r 1)) →
          1 + erTotalT n Ps ≤ t.1 ∧ t.1 < 1 + erTotalT n Ps + 2 * n := by
        intro t ht
        obtain ⟨r, hr, ht'⟩ := List.mem_flatMap.mp ht
        simp only [List.mem_range] at hr
        rcases List.mem_cons.mp ht' with rfl | h'
        · simp only [erIdxF]; omega
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'
          simp only [erIdxF]; omega
      have hsrc_fy : ∀ t : FinEdge, t ∈
          ((List.range (n + 1)).flatMap fun c =>
            (erIdxFy n Ps c 0, n, erIdxFy n Ps c 1) ::
              (List.range (n + 1)).map fun h =>
                (erIdxFy n Ps c 0, n + 1 + h, erIdxFy n Ps c 1)) →
          1 + erTotalT n Ps + 2 * n ≤ t.1 := by
        intro t ht
        obtain ⟨c, _, ht'⟩ := List.mem_flatMap.mp ht
        rcases List.mem_cons.mp ht' with rfl | h'
        · simp only [erIdxFy]; omega
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'
          simp only [erIdxFy]; omega
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨hnd_init, hnd_t, fun t₁ ht₁ t₂ ht₂ heq => by
          have := hsrc_init t₁ ht₁; have := hsrc_t t₂ ht₂; subst heq; omega⟩,
        hnd_f, fun t₁ ht₁ t₂ ht₂ heq => by
          have := hsrc_f t₂ ht₂; subst heq
          rcases List.mem_append.mp ht₁ with h | h
          · have := hsrc_init t₁ h; omega
          · have := hsrc_t t₁ h; omega⟩,
        hnd_fy, fun t₁ ht₁ t₂ ht₂ heq => by
          have := hsrc_fy t₂ ht₂; subst heq
          rcases List.mem_append.mp ht₁ with h | h
          · rcases List.mem_append.mp h with h' | h'
            · have := hsrc_init t₁ h'; omega
            · have := hsrc_t t₁ h'; omega
          · have := hsrc_f t₁ h; omega⟩
  have hinit : eS (erDetLTS n Ps hbd).init = (A.toDetLTS hwf.1).init :=
    Fin.ext rfl
  have hedge : ∀ s e s', (erDetLTS n Ps hbd).HasEdge s e s' ↔
      (A.toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s') := by
    intro s e s'
    rw [FinLTS.toDetLTS_hasEdge_iff hwf, hmem_iff]
    constructor
    · intro h; exact ⟨s, e, s', h, rfl⟩
    · rintro ⟨s₁, e₁, s₁', htr, heq⟩
      simp only [Prod.mk.injEq] at heq
      have h1 : s = s₁ := eS.injective (Fin.ext heq.1)
      have h2 : e = e₁ := eE.injective (Fin.ext heq.2.1)
      have h3 : s' = s₁' := eS.injective (Fin.ext heq.2.2)
      subst h1; subst h2; subst h3; exact htr
  exact ⟨hwf, eS, eE, hinit, hedge,
    isReachable_of_equiv eS eE hinit hedge (erDetLTS_isReachable n Ps hbd),
    fun _ => rfl, fun _ => rfl⟩

/-- `edgeRealFinLTS H` is well-formed, reachable, and isomorphic to `erDetLTS` whenever `H` is
hittable. -/
theorem edgeRealFinLTS_equiv {H : HittingSetSystem} (hH : H.Hittable) :
    let hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1 :=
      fun _P hP => let hp := paddedHSSets_props hH hP; ⟨hp.1, hp.2.2.1⟩
    ∃ (hwf : (edgeRealFinLTS H).WellFormed)
      (eS : ERState H.numElements (paddedHSSets H) ≃ Fin (edgeRealFinLTS H).numStates)
      (eE : EREvent H.numElements (paddedHSSets H) ≃ Fin (edgeRealFinLTS H).numEvents),
      eS (erDetLTS H.numElements (paddedHSSets H) hbd).init =
        ((edgeRealFinLTS H).toDetLTS hwf.1).init ∧
      (∀ s e s', (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge s e s' ↔
        ((edgeRealFinLTS H).toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s')) ∧
      ((edgeRealFinLTS H).toDetLTS hwf.1).IsReachable := by
  obtain ⟨hwf, eS, eE, hinit, hedge, hreach, _, _⟩ := edgeRealFinLTS_equiv_maps hH
  exact ⟨hwf, eS, eE, hinit, hedge, hreach⟩

open Turing.MultiTapeTM ComputableInPolyTime

/-- Polynomial-time computability of `edgeRealFinLTS`. -/
@[fun_prop] theorem computableInPolyTime_edgeRealFinLTS :
    ComputableInPolyTime edgeRealFinLTS encHittingSetSystem encFinLTS := by
  have hn := computableInPolyTime_hsNumElements
  have hsets := computableInPolyTime_hsSets
  have hclean :
      ComputableInPolyTime cleanHSSets encHittingSetSystem (encList (encList encUnary)) := by
    refine (mapWithInput hsets
      (filterWithInput (range.comp (hn.comp (fst _ _)))
        (ComputableInPolyTime.contains ((snd _ _).comp (fst _ _)) (snd _ _)))).of_enc_eq
      fun H => by rw [cleanHSSets_eq_map]
  have hPs :
      ComputableInPolyTime paddedHSSets encHittingSetSystem (encList (encList encUnary)) := by
    refine (mapWithInput hclean ?_).of_enc_eq fun H => by rw [paddedHSSets_eq_map]
    set E1 := encPair encHittingSetSystem (encList encUnary)
    have hM := snd encHittingSetSystem (encList encUnary)
    have hlen := (length (enc := encUnary)).comp hM
    have h1 := unary_eq' hlen (const 1)
    have happ := (listAppend encUnary).comp
      (hM.prod ((ComputableInPolyTime.cons encUnary).comp
        ((hn.comp (fst encHittingSetSystem _)).prod (const []))))
    exact (h1.ite' happ hM).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      rw [padSingletonSet_eq_ite]
      by_cases h : p.2.length = 1 <;> simp [h]
  have hm : ComputableInPolyTime (fun H => (paddedHSSets H).length)
      encHittingSetSystem encUnary := (length (enc := encList encUnary)).comp hPs
  have hn1 : ComputableInPolyTime (fun H => H.numElements + 1) encHittingSetSystem encUnary :=
    unary_add.comp (hn.prod (const 1))
  have hsum : ComputableInPolyTime (fun l : List (List ℕ) => (l.map (·.length + 2)).sum)
      (encList (encList encUnary)) encUnary := by
    have hlens : ComputableInPolyTime (fun l : List (List ℕ) => l.map (·.length + 2))
        (encList (encList encUnary)) (encList encUnary) :=
      mapWithInput id' (unary_add.comp (((length (enc := encUnary)).comp (snd _ _)).prod (const 2)))
    have hflat : ComputableInPolyTime
        (fun l : List (List ℕ) => ((l.map (·.length + 2)).flatMap List.range).length)
        (encList (encList encUnary)) encUnary :=
      (length (enc := encUnary)).comp (flatMapWithInput hlens (range.comp (snd _ _)))
    exact hflat.of_enc_eq fun l => by
      congr 1; simp [List.length_flatMap, List.map_map, Function.comp_def]
  have htotalT : ComputableInPolyTime (fun H => erTotalT H.numElements (paddedHSSets H))
      encHittingSetSystem encUnary :=
    (unary_mul.comp (hn1.prod (hsum.comp hPs))).of_enc_eq fun _ => rfl
  have hnumS : ComputableInPolyTime (fun H => (edgeRealFinLTS H).numStates)
      encHittingSetSystem encUnary := by
    have h1 := unary_add.comp ((const 1).prod htotalT)
    have h2 := unary_add.comp (h1.prod (unary_mul.comp ((const 2).prod hn)))
    have h3 := unary_add.comp (h2.prod (unary_mul.comp ((const 2).prod hn1)))
    exact h3.of_enc_eq fun _ => rfl
  have hnumE : ComputableInPolyTime (fun H => (edgeRealFinLTS H).numEvents)
      encHittingSetSystem encUnary := by
    have h1 := unary_add.comp ((unary_mul.comp ((const 3).prod hn)).prod (const 2))
    have h2 := unary_add.comp (h1.prod (unary_mul.comp (hm.prod hn1)))
    have h3 := unary_add.comp (h2.prod hn1)
    exact h3.of_enc_eq fun _ => rfl
  have hTBase : ComputableInPolyTime (fun p : HittingSetSystem × ℕ =>
      erTBase p.1.numElements (paddedHSSets p.1) p.2)
      (encPair encHittingSetSystem encUnary) encUnary := by
    have htake : ComputableInPolyTime (fun p : HittingSetSystem × ℕ =>
        (paddedHSSets p.1).take p.2) (encPair encHittingSetSystem encUnary)
        (encList (encList encUnary)) :=
      listTakeWithInput (hPs.comp (fst _ _)) (snd _ _)
    exact (unary_mul.comp ((hn1.comp (fst _ _)).prod (hsum.comp htake))).of_enc_eq fun _ => rfl
  have hIdxT : ComputableInPolyTime (fun p : ((HittingSetSystem × ℕ) × ℕ) × ℕ =>
      erIdxT p.1.1.1.numElements (paddedHSSets p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encHittingSetSystem encUnary) encUnary) encUnary) encUnary := by
    set E1 := encPair encHittingSetSystem encUnary
    set E2 := encPair E1 encUnary
    set E3 := encPair E2 encUnary
    have hH := (fst encHittingSetSystem encUnary).comp ((fst E1 encUnary).comp (fst E2 encUnary))
    have hi := (snd encHittingSetSystem encUnary).comp ((fst E1 encUnary).comp (fst E2 encUnary))
    have hj := (snd E1 encUnary).comp (fst E2 encUnary)
    have hk := snd E2 encUnary
    have hbase := hTBase.comp (hH.prod hi)
    have hP := listGetDWithInput (hPs.comp hH) hi []
    have hW := unary_add.comp (((length (enc := encUnary)).comp hP).prod (const 2))
    have h1 := unary_add.comp ((const 1).prod hbase)
    have h2 := unary_add.comp (h1.prod (unary_mul.comp (hj.prod hW)))
    exact (unary_add.comp (h2.prod hk)).of_enc_eq fun _ => rfl
  have hIdxF : ComputableInPolyTime (fun p : (HittingSetSystem × ℕ) × ℕ =>
      erIdxF p.1.1.numElements (paddedHSSets p.1.1) p.1.2 p.2)
      (encPair (encPair encHittingSetSystem encUnary) encUnary) encUnary := by
    set E1 := encPair encHittingSetSystem encUnary
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hr := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hb := snd E1 encUnary
    have h1 := unary_add.comp ((const 1).prod (htotalT.comp hH))
    have h2 := unary_add.comp (h1.prod (unary_mul.comp ((const 2).prod hr)))
    exact (unary_add.comp (h2.prod hb)).of_enc_eq fun _ => rfl
  have hIdxFy : ComputableInPolyTime (fun p : (HittingSetSystem × ℕ) × ℕ =>
      erIdxFy p.1.1.numElements (paddedHSSets p.1.1) p.1.2 p.2)
      (encPair (encPair encHittingSetSystem encUnary) encUnary) encUnary := by
    set E1 := encPair encHittingSetSystem encUnary
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hc := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hb := snd E1 encUnary
    have h1 := unary_add.comp ((const 1).prod (htotalT.comp hH))
    have h2 := unary_add.comp (h1.prod (unary_mul.comp ((const 2).prod (hn.comp hH))))
    have h3 := unary_add.comp (h2.prod (unary_mul.comp ((const 2).prod hc)))
    exact (unary_add.comp (h3.prod hb)).of_enc_eq fun _ => rfl
  -- Now construct each of the 4 edge lists in polynomial time.
  have hInitU : ComputableInPolyTime (fun H =>
      (List.range (paddedHSSets H).length).flatMap fun i =>
        (List.range (H.numElements + 1)).map fun j =>
          (0, 2 * H.numElements + 2 + i * (H.numElements + 1) + j,
            erIdxT H.numElements (paddedHSSets H) i j 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    refine mapWithInput (range.comp (hn1.comp (fst _ _))) ?_
    set E1 := encPair encHittingSetSystem encUnary
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hj := snd E1 encUnary
    have hev := unary_add.comp
      ((unary_add.comp
        ((unary_add.comp ((unary_mul.comp ((const 2).prod (hn.comp hH))).prod (const 2))).prod
          (unary_mul.comp (hi.prod (hn1.comp hH))))).prod hj)
    have hdst := hIdxT.comp (((hH.prod hi).prod hj).prod (const 0))
    exact ((const 0).prod (hev.prod hdst)).of_enc_eq fun _ => rfl
  have hInitV : ComputableInPolyTime (fun H =>
      (List.range H.numElements).map fun r =>
        (0, 2 * H.numElements + 2 + (paddedHSSets H).length * (H.numElements + 1) + r,
          erIdxF H.numElements (paddedHSSets H) r 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine mapWithInput (range.comp hn) ?_
    have hH := fst encHittingSetSystem encUnary
    have hr := snd encHittingSetSystem encUnary
    have hev := unary_add.comp
      ((unary_add.comp
        ((unary_add.comp ((unary_mul.comp ((const 2).prod (hn.comp hH))).prod (const 2))).prod
          (unary_mul.comp ((hm.comp hH).prod (hn1.comp hH))))).prod hr)
    have hdst := hIdxF.comp ((hH.prod hr).prod (const 0))
    exact ((const 0).prod (hev.prod hdst)).of_enc_eq fun _ => rfl
  have hInitVy : ComputableInPolyTime (fun H =>
      (List.range (H.numElements + 1)).map fun c =>
        (0, 3 * H.numElements + 2 + (paddedHSSets H).length * (H.numElements + 1) + c,
          erIdxFy H.numElements (paddedHSSets H) c 0))
      encHittingSetSystem (encList encFinEdge) := by
    refine mapWithInput (range.comp hn1) ?_
    have hH := fst encHittingSetSystem encUnary
    have hc := snd encHittingSetSystem encUnary
    have hev := unary_add.comp
      ((unary_add.comp
        ((unary_add.comp ((unary_mul.comp ((const 3).prod (hn.comp hH))).prod (const 2))).prod
          (unary_mul.comp ((hm.comp hH).prod (hn1.comp hH))))).prod hc)
    have hdst := hIdxFy.comp ((hH.prod hc).prod (const 0))
    exact ((const 0).prod (hev.prod hdst)).of_enc_eq fun _ => rfl
  have hTEdges : ComputableInPolyTime (fun H =>
      (List.range (paddedHSSets H).length).flatMap fun i =>
        (List.range (H.numElements + 1)).flatMap fun j =>
          (List.range (((paddedHSSets H).getD i []).length + 1)).map fun k =>
            (erIdxT H.numElements (paddedHSSets H) i j k,
              if k < ((paddedHSSets H).getD i []).length then
                ((paddedHSSets H).getD i []).getD k 0
              else ((paddedHSSets H).getD i []).getD 0 0,
              erIdxT H.numElements (paddedHSSets H) i j (k + 1)))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    set E1 := encPair encHittingSetSystem encUnary
    refine flatMapWithInput (range.comp (hn1.comp (fst _ _))) ?_
    set E2 := encPair E1 encUnary
    have hH2 := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi2 := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hP2 := listGetDWithInput (hPs.comp hH2) hi2 []
    have hmi1 := unary_add.comp (((length (enc := encUnary)).comp hP2).prod (const 1))
    refine mapWithInput (range.comp hmi1) ?_
    set E3 := encPair E2 encUnary
    have hH := hH2.comp (fst E2 encUnary)
    have hi := hi2.comp (fst E2 encUnary)
    have hj := (snd E1 encUnary).comp (fst E2 encUnary)
    have hk := snd E2 encUnary
    have hP := hP2.comp (fst E2 encUnary)
    have hsrc := hIdxT.comp (((hH.prod hi).prod hj).prod hk)
    have hdst := hIdxT.comp (((hH.prod hi).prod hj).prod (unary_add.comp (hk.prod (const 1))))
    have hev : ComputableInPolyTime (fun p : ((HittingSetSystem × ℕ) × ℕ) × ℕ =>
        if p.2 < ((paddedHSSets p.1.1.1).getD p.1.1.2 []).length then
          ((paddedHSSets p.1.1.1).getD p.1.1.2 []).getD p.2 0
        else ((paddedHSSets p.1.1.1).getD p.1.1.2 []).getD 0 0) E3 encUnary :=
      ((unary_lt.comp (hk.prod ((length (enc := encUnary)).comp hP))).ite'
        (listGetDWithInput hP hk 0) (listGetDWithInput hP (const 0) 0)).of_enc_eq fun p =>
          congrArg encUnary (by
            dsimp only [Function.comp_apply]
            by_cases h : p.2 < ((paddedHSSets p.1.1.1).getD p.1.1.2 []).length <;> simp)
    exact (hsrc.prod (hev.prod hdst)).of_enc_eq fun _ => congrArg encFinEdge rfl
  have hFEdges : ComputableInPolyTime (fun H =>
      (List.range H.numElements).flatMap fun r =>
        (erIdxF H.numElements (paddedHSSets H) r 0, r,
          erIdxF H.numElements (paddedHSSets H) r 1) ::
          (List.range (H.numElements + 1)).map fun h =>
            (erIdxF H.numElements (paddedHSSets H) r 0, H.numElements + 1 + h,
              erIdxF H.numElements (paddedHSSets H) r 1))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hn) ?_
    set E1 := encPair encHittingSetSystem encUnary
    have hH := fst encHittingSetSystem encUnary
    have hr := snd encHittingSetSystem encUnary
    have hhead : ComputableInPolyTime (fun p : HittingSetSystem × ℕ =>
        (erIdxF p.1.numElements (paddedHSSets p.1) p.2 0, p.2,
          erIdxF p.1.numElements (paddedHSSets p.1) p.2 1)) E1 encFinEdge :=
      ((hIdxF.comp (id'.prod (const 0))).prod
        (hr.prod (hIdxF.comp (id'.prod (const 1))))).of_enc_eq fun _ => congrArg encFinEdge rfl
    have htail : ComputableInPolyTime (fun p : HittingSetSystem × ℕ =>
        (List.range (p.1.numElements + 1)).map fun h =>
          (erIdxF p.1.numElements (paddedHSSets p.1) p.2 0, p.1.numElements + 1 + h,
            erIdxF p.1.numElements (paddedHSSets p.1) p.2 1)) E1 (encList encFinEdge) := by
      refine mapWithInput (range.comp (hn1.comp hH)) ?_
      have hsrc := hIdxF.comp ((fst E1 encUnary).prod (const 0))
      have hdst := hIdxF.comp ((fst E1 encUnary).prod (const 1))
      have hev := unary_add.comp ((hn1.comp (hH.comp (fst E1 encUnary))).prod (snd E1 encUnary))
      exact (hsrc.prod (hev.prod hdst)).of_enc_eq fun _ => congrArg encFinEdge rfl
    exact ((ComputableInPolyTime.cons encFinEdge).comp (hhead.prod htail)).of_enc_eq fun _ =>
      congrArg (encList encFinEdge) rfl
  have hFyEdges : ComputableInPolyTime (fun H =>
      (List.range (H.numElements + 1)).flatMap fun c =>
        (erIdxFy H.numElements (paddedHSSets H) c 0, H.numElements,
          erIdxFy H.numElements (paddedHSSets H) c 1) ::
          (List.range (H.numElements + 1)).map fun h =>
            (erIdxFy H.numElements (paddedHSSets H) c 0, H.numElements + 1 + h,
              erIdxFy H.numElements (paddedHSSets H) c 1))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hn1) ?_
    set E1 := encPair encHittingSetSystem encUnary
    have hH := fst encHittingSetSystem encUnary
    have hhead : ComputableInPolyTime (fun p : HittingSetSystem × ℕ =>
        (erIdxFy p.1.numElements (paddedHSSets p.1) p.2 0, p.1.numElements,
          erIdxFy p.1.numElements (paddedHSSets p.1) p.2 1)) E1 encFinEdge :=
      ((hIdxFy.comp (id'.prod (const 0))).prod
        ((hn.comp hH).prod (hIdxFy.comp (id'.prod (const 1))))).of_enc_eq fun _ =>
          congrArg encFinEdge rfl
    have htail : ComputableInPolyTime (fun p : HittingSetSystem × ℕ =>
        (List.range (p.1.numElements + 1)).map fun h =>
          (erIdxFy p.1.numElements (paddedHSSets p.1) p.2 0, p.1.numElements + 1 + h,
            erIdxFy p.1.numElements (paddedHSSets p.1) p.2 1)) E1 (encList encFinEdge) := by
      refine mapWithInput (range.comp (hn1.comp hH)) ?_
      have hsrc := hIdxFy.comp ((fst E1 encUnary).prod (const 0))
      have hdst := hIdxFy.comp ((fst E1 encUnary).prod (const 1))
      have hev := unary_add.comp ((hn1.comp (hH.comp (fst E1 encUnary))).prod (snd E1 encUnary))
      exact (hsrc.prod (hev.prod hdst)).of_enc_eq fun _ => congrArg encFinEdge rfl
    exact ((ComputableInPolyTime.cons encFinEdge).comp (hhead.prod htail)).of_enc_eq fun _ =>
      congrArg (encList encFinEdge) rfl
  have hInit := (listAppend encFinEdge).comp
    (((listAppend encFinEdge).comp (hInitU.prod hInitV)).prod hInitVy)
  have hedges : ComputableInPolyTime (fun H => (edgeRealFinLTS H).edges)
      encHittingSetSystem (encList encFinEdge) :=
    ((listAppend encFinEdge).comp
      (((listAppend encFinEdge).comp
        (((listAppend encFinEdge).comp (hInit.prod hTEdges)).prod hFEdges)).prod
        hFyEdges)).of_enc_eq fun _ => congrArg (encList encFinEdge) rfl
  exact (encFinLTS_mk_polyTime hnumS hnumE (const (encOut := encUnary) 0) hedges).of_enc_eq
    fun _ => congrArg encFinLTS rfl

/-! ### Theorem 2 (`the:edge_removal_realization`) -/

/-- Decision-problem reduction from `HittingSet` to `EdgeRemovalLangSim` / `EdgeRemovalRealization`
(and `StateRemovalLangSim` / `StateRemovalRealization`). -/
@[expose] def edgeRealReduce (inst : HittingSetInstance) : FinLTS × ℕ :=
  if inst.system.hittableBool then (edgeRealFinLTS inst.system, inst.bound)
  else (⟨0, 0, 0, []⟩, 0)

theorem erEventToFin_var_val (H : HittingSetSystem) (r : Fin H.numElements) :
    (erEventToFin H (.var r)).1 = r.1 :=
  rfl

theorem edgeRealReduce_eq_ite (inst : HittingSetInstance) :
    edgeRealReduce inst =
      if inst.system.hittableBool then (edgeRealFinLTS inst.system, inst.bound)
      else (⟨0, 0, 0, []⟩, 0) :=
  rfl

theorem edgeRealReduce_snd_le (inst : HittingSetInstance) :
    (edgeRealReduce inst).2 ≤ inst.bound := by
  unfold edgeRealReduce
  split_ifs <;> simp

theorem computableInPolyTime_edgeRealReduce :
    ComputableInPolyTime edgeRealReduce encHittingSet encRemovalInstance := by
  have hsys := computableInPolyTime_hsInstSystem
  have hbd := computableInPolyTime_hsInstBound
  have hchk := HittingSetSystem.computableInPolyTime_hittableBool.comp hsys
  have hyes := (computableInPolyTime_edgeRealFinLTS.comp hsys).prod hbd
  exact (hchk.ite' hyes (const (⟨0, 0, 0, []⟩, 0))).of_enc_eq fun _ =>
    congrArg encRemovalInstance rfl

theorem edgeRealReduce_mem_iff (inst : HittingSetInstance) (impl : ImplKind)
    (himpl : impl = .langSim ∨ impl = .realization) :
    edgeRealReduce inst ∈ RemovalProblem .edge impl ↔ inst ∈ HittingSet := by
  unfold edgeRealReduce
  by_cases hhit : inst.system.hittableBool = true
  · simp only [hhit, ↓reduceIte]
    have hH : inst.system.Hittable :=
      (HittingSetSystem.hittableBool_eq_true_iff inst.system).mp hhit
    obtain ⟨hwf, eS, eE, hinit, hedge, hreach⟩ := edgeRealFinLTS_equiv hH
    set hbd : ∀ P ∈ paddedHSSets inst.system,
        2 ≤ P.length ∧ ∀ x ∈ P, x < inst.system.numElements + 1 :=
      fun P hP => let hp := paddedHSSets_props hH hP; ⟨hp.1, hp.2.2.1⟩
    simp only [mem_RemovalProblem_edge_iff, mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf', _, B, hBe, hcard, hsep⟩
      by_cases hlam : inst.system.numElements < inst.bound
      · obtain ⟨Z, hZ⟩ := hH
        have hsub : Z ⊆ Finset.range inst.system.numElements := fun x hx =>
          Finset.mem_range.mpr (hZ.1 x hx)
        have hZc : Z.card ≤ inst.system.numElements := by simpa using Finset.card_le_card hsub
        exact ⟨Z, hZ, hZc.trans hlam.le⟩
      · have hinit' : eS.symm ((edgeRealFinLTS inst.system).toDetLTS hwf.1).init =
            (erDetLTS inst.system.numElements (paddedHSSets inst.system) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s',
            ((edgeRealFinLTS inst.system).toDetLTS hwf.1).HasEdge s e s' ↔
              (erDetLTS inst.system.numElements (paddedHSSets inst.system) hbd).HasEdge
                (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B impl
        have hB'e : B'.IsEdgeRemoval := hprops.2.1 hBe
        have hB'card : B'.removedEdges.ncard ≤ inst.bound := by rw [hprops.2.2.2.2.1]; exact hcard
        have hB'sep : B'.toDetLTS.HasSepProp impl := hprops.2.2.2.2.2.2.2.mp hsep
        have hB'essp : B'.toDetLTS.HasESSP := by
          rcases himpl with rfl | rfl
          · exact hB'sep
          · exact hB'sep.2
        obtain ⟨Z, _, _, hZ, hZc⟩ := edge_removal_essp_implies_hs hH hbd hB'e
          (hB'card.trans (Nat.le_of_not_lt hlam)) hB'essp
        exact ⟨Z, hZ, hZc.trans hB'card⟩
    · rintro ⟨Z, hZ, hZcard⟩
      obtain ⟨B, hBe, hBcard, hssp, hessp⟩ := edge_removal_hs_implies_essp_and_ssp hH hbd hZ
      let B' := transportSubLTS eS eE hinit hedge B
      have hprops := transportSubLTS_props eS eE hinit hedge B impl
      have hB'sep : B'.toDetLTS.HasSepProp impl := hprops.2.2.2.2.2.2.2.mp (by
        rcases himpl with rfl | rfl
        · exact hessp
        · exact ⟨hssp, hessp⟩)
      exact ⟨hwf, hreach, B', hprops.2.1 hBe,
        by rw [hprops.2.2.2.2.1, hBcard]; exact hZcard, hB'sep⟩
  · have hf : inst.system.hittableBool = false := Bool.eq_false_iff.mpr hhit
    simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_RemovalProblem_edge_iff,
      mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf, _⟩
      exact absurd hwf.1 (by decide)
    · rintro ⟨Z, hZ, _⟩
      exact absurd ((HittingSetSystem.hittableBool_eq_true_iff _).mpr ⟨Z, hZ⟩) hhit

/-- **Theorem 2 (`the:edge_removal_realization`)**: Edge Removal for Language-Simulation and Edge
Removal for Realization are `NP`-complete. -/
theorem edgeRemoval_realization_npComplete :
    NPComplete encRemovalInstance EdgeRemovalLangSim ∧
      NPComplete encRemovalInstance EdgeRemovalRealization := by
  refine ⟨⟨RemovalProblem_mem_NP .edge .langSim, ?_⟩,
    ⟨RemovalProblem_mem_NP .edge .realization, ?_⟩⟩
  · exact HittingSet_npHard.trans
      ⟨edgeRealReduce, computableInPolyTime_edgeRealReduce,
        fun inst => (edgeRealReduce_mem_iff inst .langSim (Or.inl rfl)).symm⟩
  · exact HittingSet_npHard.trans
      ⟨edgeRealReduce, computableInPolyTime_edgeRealReduce,
        fun inst => (edgeRealReduce_mem_iff inst .realization (Or.inr rfl)).symm⟩

end Papers.arxiv_2112_03605
