module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Dal Lago, Reinhard Kahle, and Isabel
   Oitavem, "A Recursion-Theoretic Characterization of the Probabilistic Class PP",
   lipics-mfcs-2021-35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_35.Defs
public import Papers.lipics_mfcs_2021_35.STPSoundness
public import Papers.lipics_mfcs_2021_35.LowerBound
public import Papers.lipics_mfcs_2021_35.Lemma9Clock
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.PP
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Algebra.BigOperators.Fin

/-!
# Upper Bound and Characterization: `PP = ℬ(ST_PP)` (Sections 4.2–4.3)

This module formalizes Sections 4.2 and 4.3 of Dal Lago, Kahle, and Oitavem (MFCS 2021), proving
that the boolean part of `ST_PP` is contained in `PP` and combining this with Section 4.1 to obtain
the recursion-theoretic characterization `PP = ℬ(ST_PP)`.

## Main results

* `lemma9`: **Lemma 9** — for any boolean-valued function `G` in `P`, the `p = ε` slice
  `F_ε(z, x̄) = TR[⊞](G)(ε, z, x̄; )` belongs to `PP` (the explicit clock bound
  `6 * |z| + t_G(|z| + ∑ |x_i|) + 1` is proved in `Lemma9Clock.lean` as `lemma9_clock`).
* `proposition10_lastBit`: for every `f ∈ ST_PP(m; n)`, testing whether the last bit of `f(x̄; ȳ)`
  is `1` belongs to `PP`.
* `proposition10`, `proposition10_unary`: **Proposition 10** — `ℬ(ST_PP) ⊆ PP`.
* `theorem11`, `theorem11_unary`: **Theorem 11** — `ℬ(ST_PP) = PP` for every normal arity `m` and
  in the unary specialization `ℬ_1(ST_PP) = PP encBits`.
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Auxiliary polytime and `PP` closure lemmas -/

private theorem length_frame_ub (w : Word) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [frame]; omega

private theorem length_encPi_word_ub {m : ℕ} (x : Fin m → Word) :
    (encPi encBits x).length = 2 * (∑ i : Fin m, (x i).length) + m := by
  rw [encPi_apply]
  have hlist : ∀ l : List Word,
      (encList encBits l).length = 2 * (l.map List.length).sum + l.length := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons a as ih =>
      simp only [encList_cons, encBits_apply, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons, ih, length_frame_ub]
      omega
  rw [hlist, List.map_ofFn, List.length_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m)).symm (fun i : Fin m => (x i).length),
    Fintype.card_fin]

private theorem computableInPolyTime_lastBit :
    ComputableInPolyTime lastBit encBits encBool := by
  have hrev : ComputableInPolyTime (fun w : Word => w.reverse) encBits encBits :=
    ComputableInPolyTime.bitsReverse
  have hhead : ComputableInPolyTime (fun w : Word => w.headD false) encBits encBool :=
    ComputableInPolyTime.headD (encA := encBool) false
  have hcomp := hhead.comp hrev
  have heq : (fun w : Word => w.reverse.headD false) = lastBit :=
    (funext lastBit_eq_reverse_headD).symm
  exact heq ▸ hcomp

private theorem mem_PP_piecewise {α : Type} {enc : α ↪ List Bool}
    {c : α → Bool} {A₁ A₂ : Set α}
    (hc : ComputableInPolyTime c enc encBool)
    (hA₁ : A₁ ∈ Cslib.Complexity.PP enc) (hA₂ : A₂ ∈ Cslib.Complexity.PP enc) :
    {a | if c a = true then a ∈ A₁ else a ∈ A₂} ∈ Cslib.Complexity.PP enc := by
  obtain ⟨p₁, V₁, hV₁, hdec₁⟩ := hA₁
  obtain ⟨p₂, V₂, hV₂, hdec₂⟩ := hA₂
  let p : Polynomial ℕ := p₁ + p₂
  let len₁ : α → ℕ := fun a => p₁.eval (enc a).length
  let len₂ : α → ℕ := fun a => p₂.eval (enc a).length
  have hlen₁ : ComputableInPolyTime len₁ enc encUnary :=
    (ComputableInPolyTime.unary_eval p₁).comp (ComputableInPolyTime.encoding_length enc)
  have hlen₂ : ComputableInPolyTime len₂ enc encUnary :=
    (ComputableInPolyTime.unary_eval p₂).comp (ComputableInPolyTime.encoding_length enc)
  let V : α × List Bool → Bool := fun x =>
    if c x.1 = true then V₁ (x.1, x.2.take (len₁ x.1)) else V₂ (x.1, x.2.take (len₂ x.1))
  have hV : ComputableInPolyTime V (encPair enc encBits) encBool := by
    have hV₁' : ComputableInPolyTime (fun x : α × List Bool => V₁ (x.1, x.2.take (len₁ x.1)))
        (encPair enc encBits) encBool :=
      hV₁.comp ((ComputableInPolyTime.fst enc encBits).prod
        (.bitsTakeWithInput (.snd enc encBits) (hlen₁.comp (.fst enc encBits))))
    have hV₂' : ComputableInPolyTime (fun x : α × List Bool => V₂ (x.1, x.2.take (len₂ x.1)))
        (encPair enc encBits) encBool :=
      hV₂.comp ((ComputableInPolyTime.fst enc encBits).prod
        (.bitsTakeWithInput (.snd enc encBits) (hlen₂.comp (.fst enc encBits))))
    exact ComputableInPolyTime.ite' (hc.comp (.fst enc encBits)) hV₁' hV₂'
  refine ⟨p, V, hV, fun a => ?_⟩
  have hp : p.eval (enc a).length = len₁ a + len₂ a := by
    simp [p, len₁, len₂]
  rw [hp]
  change (if c a = true then a ∈ A₁ else a ∈ A₂) ↔ _
  by_cases hca : c a = true
  · simp only [hca, ↓reduceIte]
    have hle : len₁ a ≤ len₁ a + len₂ a := Nat.le_add_right _ _
    have hcnt : acceptCount V a (len₁ a + len₂ a) =
        2 ^ (len₁ a + len₂ a - len₁ a) * acceptCount V₁ a (len₁ a) :=
      acceptCount_eq_two_pow_mul_of_take hle (fun w => by simp [V, hca])
    rw [hcnt, hdec₁ a, ← pow_sub_mul_pow 2 hle, mul_left_comm 2]
    exact (Nat.mul_lt_mul_left (by positivity)).symm
  · simp only [hca]
    have hle : len₂ a ≤ len₁ a + len₂ a := Nat.le_add_left _ _
    have hcnt : acceptCount V a (len₁ a + len₂ a) =
        2 ^ (len₁ a + len₂ a - len₂ a) * acceptCount V₂ a (len₂ a) :=
      acceptCount_eq_two_pow_mul_of_take hle (fun w => by simp [V, hca])
    rw [hcnt, hdec₂ a, ← pow_sub_mul_pow 2 hle, mul_left_comm 2]
    exact (Nat.mul_lt_mul_left (by positivity)).symm

/-! ### Section 4.2: Lemma 9 (`TR[⊞]` of a boolean `P` base function is in `PP`) -/

/-- **Lemma 9** (membership in `PP`): let `G : SortedFun (m + 2) 0` be a boolean-valued function in
`P`, and let `F := TR[⊞](G)`. Then the `p = ε` slice `F_ε(z, x̄) = F(ε, z, x̄; )` belongs to `PP`
(Section 4.2). -/
theorem lemma9 {m : ℕ} {G : SortedFun (m + 2) 0} (hBool : IsBooleanValued G)
    (hG : {u : Fin (m + 2) → Word | G u ![] = [true]} ∈ Cslib.Complexity.P (encPi encBits)) :
    {u : Fin (m + 1) → Word | treeRecBoxplus G (Fin.cons [] u) ![] = [true]} ∈
      Cslib.Complexity.PP (encPi encBits) := by
  obtain ⟨gBool, hgPT, hgSpec⟩ := hG
  have hLastEq : ∀ u : Fin (m + 2) → Word, lastBit (G u ![]) = gBool u := by
    intro u
    rcases hBool u ![] with h0 | h1
    · have hgf : gBool u = false := by
        cases h : gBool u
        · rfl
        · exfalso
          have hmem : G u ![] = [true] := (hgSpec u).mpr h
          rw [h0] at hmem
          cases hmem
      rw [h0, hgf]; rfl
    · have hgt : gBool u = true := (hgSpec u).mp h1
      rw [h1, hgt]; rfl
  let V : (Fin (m + 1) → Word) × Word → Bool := fun p =>
    gBool (Fin.cons (p.2.take (p.1 0).length) (Fin.cons [] (fun i : Fin m => p.1 i.succ)))
  have hV : ComputableInPolyTime V (encPair (encPi encBits) encBits) encBool := by
    have hLen : ComputableInPolyTime (fun p : (Fin (m + 1) → Word) × Word => (p.1 0).length)
        (encPair (encPi encBits) encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp
        ((ComputableInPolyTime.pi_apply encBits 0).comp (.fst (encPi encBits) encBits))
    have hTake : ComputableInPolyTime
        (fun p : (Fin (m + 1) → Word) × Word => p.2.take (p.1 0).length)
        (encPair (encPi encBits) encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (.snd (encPi encBits) encBits) hLen
    have hArg : ComputableInPolyTime
        (fun p : (Fin (m + 1) → Word) × Word =>
          (Fin.cons (p.2.take (p.1 0).length) (Fin.cons [] (fun i : Fin m => p.1 i.succ)) :
            Fin (m + 2) → Word))
        (encPair (encPi encBits) encBits) (encPi encBits) := by
      refine ComputableInPolyTime.pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hTake
      · refine Fin.cases ?_ (fun r => ?_) j
        · exact ComputableInPolyTime.const []
        · exact (ComputableInPolyTime.pi_apply encBits r.succ).comp (.fst (encPi encBits) encBits)
    exact hgPT.comp hArg
  refine ⟨Polynomial.X, V, hV, fun u => ?_⟩
  have hEval : Polynomial.X.eval (encPi encBits u).length = (encPi encBits u).length := by simp
  rw [hEval]
  have hle : (u 0).length ≤ (encPi encBits u).length := by
    rw [length_encPi_word_ub]
    have h0 : (u 0).length ≤ ∑ i : Fin (m + 1), (u i).length :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => (u i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
    omega
  let V0 : (Fin (m + 1) → Word) × Word → Bool := fun p =>
    gBool (Fin.cons p.2 (Fin.cons [] (fun i : Fin m => p.1 i.succ)))
  have hcnt : acceptCount V u (encPi encBits u).length =
      2 ^ ((encPi encBits u).length - (u 0).length) * acceptCount V0 u (u 0).length :=
    acceptCount_eq_two_pow_mul_of_take hle (fun _ => rfl)
  rw [hcnt, ← pow_sub_mul_pow 2 hle, mul_left_comm 2,
    (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ ((encPi encBits u).length - (u 0).length)))]
  change treeRecBoxplus G (Fin.cons [] u) ![] = [true] ↔ _
  have huEq : (Fin.cons [] u : Fin (m + 2) → Word) =
      Fin.cons [] (Fin.cons (u 0) (fun i : Fin m => u i.succ)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun _ => rfl) j
  rw [huEq]
  by_cases hz : u 0 = []
  · rw [hz, treeRecBoxplus_nil]
    simp only [List.length_nil, pow_zero]
    have hAcc0 : acceptCount V0 u 0 =
        if gBool (Fin.cons [] (Fin.cons [] (fun i => u i.succ))) = true then 1 else 0 := by
      unfold acceptCount
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [huniv, Finset.filter_singleton]
      simp only [V0, List.ofFn_zero]
      split_ifs <;> simp
    have hg0 : G (Fin.cons [] (Fin.cons [] (fun i => u i.succ))) ![] = [true] ↔
        gBool (Fin.cons [] (Fin.cons [] (fun i => u i.succ))) = true := hgSpec _
    rw [hAcc0, hg0]
    cases gBool (Fin.cons [] (Fin.cons [] (fun i => u i.succ))) <;> simp
  · rw [treeRecBoxplus_nil_eq G (fun i => u i.succ) hz]
    have hAccEq : acceptCount
        (fun p : (Fin m → Word) × Word => lastBit (G (Fin.cons p.2 (Fin.cons [] p.1)) ![]))
        (fun i => u i.succ) (u 0).length = acceptCount V0 u (u 0).length := by
      unfold acceptCount
      congr 1
      ext w
      simp [V0, hLastEq]
    rw [hAccEq]
    split_ifs with hlt
    · exact ⟨fun _ => hlt, fun _ => rfl⟩
    · exact ⟨(fun h => by cases h), fun h => absurd h hlt⟩

/-! ### Section 4.2: Proposition 10 (`ℬ(ST_PP) ⊆ PP`) -/

/-- Structural induction of **Proposition 10**: for every `f ∈ ST_PP(m; n)`, testing whether the
last bit of `f(x̄; ȳ)` is `1` belongs to `PP` (Section 4.2). -/
theorem proposition10_lastBit {m n : ℕ} {f : SortedFun m n} (hf : MemSTPP f) :
    {p : (Fin m → Word) × (Fin n → Word) | lastBit (f p.1 p.2) = true} ∈
      Cslib.Complexity.PP (encPair (encPi encBits) (encPi encBits)) := by
  induction hf with
  | @of_stp m' n' f' h =>
    apply Cslib.Complexity.P_subset_PP
    exact ⟨fun p => lastBit (f' p.1 p.2), computableInPolyTime_lastBit.comp h.computableInPolyTime,
      fun _ => Iff.rfl⟩
  | @compP m' n' k l h r s hh hr hs ihh =>
    let φ : (Fin m' → Word) × (Fin n' → Word) → (Fin k → Word) × (Fin l → Word) :=
      fun p => (fun i => r i p.1 ![], fun j => s j p.1 p.2)
    have hφ : ComputableInPolyTime φ
        (encPair (encPi encBits) (encPi encBits))
        (encPair (encPi encBits) (encPi encBits)) := by
      have hR : ComputableInPolyTime (fun p : (Fin m' → Word) × (Fin n' → Word) =>
          fun i : Fin k => r i p.1 ![])
          (encPair (encPi encBits) (encPi encBits)) (encPi encBits) := by
        refine ComputableInPolyTime.pi fun i => ?_
        exact ((hr i).computableInPolyTime_normal).comp (.fst (encPi encBits) (encPi encBits))
      have hS : ComputableInPolyTime (fun p : (Fin m' → Word) × (Fin n' → Word) =>
          fun j : Fin l => s j p.1 p.2)
          (encPair (encPi encBits) (encPi encBits)) (encPi encBits) :=
        ComputableInPolyTime.pi fun j => (hs j).computableInPolyTime
      exact hR.prod hS
    have hRed : PolyTimeReducible
        (encPair (encPi encBits) (encPi encBits))
        (encPair (encPi encBits) (encPi encBits))
        {p | lastBit (sortedComp h r s p.1 p.2) = true}
        {q | lastBit (h q.1 q.2) = true} :=
      ⟨φ, hφ, fun _ => Iff.rfl⟩
    exact hRed.mem_PP ihh
  | @trBoxplus m' g hg =>
    let gBool : SortedFun (m' + 2) 0 := fun u _ => [lastBit (g u ![])]
    have hgBool : IsBooleanValued gBool := fun u _ => by
      cases lastBit (g u ![]) <;> simp [gBool]
    have hgP : {u : Fin (m' + 2) → Word | gBool u ![] = [true]} ∈
        Cslib.Complexity.P (encPi encBits) :=
      ⟨fun u => lastBit (g u ![]), computableInPolyTime_lastBit.comp hg.computableInPolyTime_normal,
        fun u => by simp [gBool]⟩
    have hLem9 : {v : Fin (m' + 1) → Word | treeRecBoxplus gBool (Fin.cons [] v) ![] = [true]} ∈
        Cslib.Complexity.PP (encPi encBits) := lemma9 hgBool hgP
    let A_eps : Set ((Fin (m' + 2) → Word) × (Fin 0 → Word)) :=
      {p | treeRecBoxplus gBool (Fin.cons [] (fun i : Fin (m' + 1) => p.1 i.succ)) ![] = [true]}
    have hA_eps : A_eps ∈ Cslib.Complexity.PP (encPair (encPi encBits) (encPi encBits)) := by
      have hRed : PolyTimeReducible
          (encPair (encPi encBits) (encPi encBits)) (encPi encBits)
          A_eps {v : Fin (m' + 1) → Word | treeRecBoxplus gBool (Fin.cons [] v) ![] = [true]} := by
        refine ⟨fun p i => p.1 i.succ, ?_, fun _ => Iff.rfl⟩
        exact ComputableInPolyTime.pi fun i =>
          (ComputableInPolyTime.pi_apply encBits i.succ).comp (.fst (encPi encBits) (encPi encBits))
      exact hRed.mem_PP hLem9
    let A_base : Set ((Fin (m' + 2) → Word) × (Fin 0 → Word)) :=
      {p | lastBit (g p.1 ![]) = true}
    have hA_base : A_base ∈ Cslib.Complexity.PP (encPair (encPi encBits) (encPi encBits)) :=
      Cslib.Complexity.P_subset_PP
        ⟨fun p => lastBit (g p.1 ![]),
          (computableInPolyTime_lastBit.comp hg.computableInPolyTime_normal).comp
            (.fst (encPi encBits) (encPi encBits)),
          fun _ => Iff.rfl⟩
    have hA_empty : (∅ : Set ((Fin (m' + 2) → Word) × (Fin 0 → Word))) ∈
        Cslib.Complexity.PP (encPair (encPi encBits) (encPi encBits)) :=
      Cslib.Complexity.P_subset_PP Cslib.Complexity.empty_mem_P
    let cZ : (Fin (m' + 2) → Word) × (Fin 0 → Word) → Bool := fun p => (p.1 1).isEmpty
    let cP : (Fin (m' + 2) → Word) × (Fin 0 → Word) → Bool := fun p => (p.1 0).isEmpty
    have hcZ : ComputableInPolyTime cZ (encPair (encPi encBits) (encPi encBits)) encBool :=
      ComputableInPolyTime.bitsIsEmpty.comp
        ((ComputableInPolyTime.pi_apply encBits 1).comp (.fst (encPi encBits) (encPi encBits)))
    have hcP : ComputableInPolyTime cP (encPair (encPi encBits) (encPi encBits)) encBool :=
      ComputableInPolyTime.bitsIsEmpty.comp
        ((ComputableInPolyTime.pi_apply encBits 0).comp (.fst (encPi encBits) (encPi encBits)))
    have hComb : {p | if cZ p = true then p ∈ A_base
        else if cP p = true then p ∈ A_eps else p ∈ (∅ : Set _)} ∈
        Cslib.Complexity.PP (encPair (encPi encBits) (encPi encBits)) :=
      mem_PP_piecewise hcZ hA_base (mem_PP_piecewise hcP hA_eps hA_empty)
    have hSetEq :
        {p : (Fin (m' + 2) → Word) × (Fin 0 → Word) |
          if cZ p = true then p ∈ A_base
          else if cP p = true then p ∈ A_eps else p ∈ (∅ : Set _)} =
        {p | lastBit (treeRecBoxplus g p.1 p.2) = true} := by
      ext ⟨u, y⟩
      have hy : y = ![] := funext fun j => j.elim0
      subst hy
      have hu : u = Fin.cons (u 0) (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ)) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun _ => rfl) j
      change (if (u 1).isEmpty = true then lastBit (g u ![]) = true
        else if (u 0).isEmpty = true then
          treeRecBoxplus gBool (Fin.cons [] (fun i : Fin (m' + 1) => u i.succ)) ![] = [true]
        else False) ↔ lastBit (treeRecBoxplus g u ![]) = true
      cases hz : u 1 with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        conv_rhs => rw [hu, hz]
        rw [treeRecBoxplus_nil, ← hz, ← hu]
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hzNe : u 1 ≠ [] := by simp [hz]
        cases hp : u 0 with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          have hConsEq : (Fin.cons [] (fun i : Fin (m' + 1) => u i.succ) : Fin (m' + 2) → Word) =
              Fin.cons [] (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ)) := by
            funext i
            refine Fin.cases rfl (fun j => ?_) i
            refine Fin.cases rfl (fun _ => rfl) j
          have hu0 : u = Fin.cons [] (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ)) := by
            conv_lhs => rw [hu, hp]
          rw [hConsEq]
          conv_rhs => rw [hu0]
          have hSame : treeRecBoxplus g
              (Fin.cons [] (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ))) ![] =
              treeRecBoxplus gBool
                (Fin.cons [] (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ))) ![] :=
            treeRecBoxplus_nil_eq_of_lastBit_eq
              (fun p xs => by simp [gBool])
              (fun i => u i.succ.succ) hzNe
          rw [hSame]
          have hBit : treeRecBoxplus gBool
              (Fin.cons [] (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ))) ![] = [false] ∨
              treeRecBoxplus gBool
                (Fin.cons [] (Fin.cons (u 1) (fun i : Fin m' => u i.succ.succ))) ![] = [true] := by
            rw [treeRecBoxplus_nil_eq gBool _ hzNe]
            split_ifs <;> simp
          rcases hBit with h0 | h1
          · simp [h0]
          · simp [h1]
        | cons a as =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hpNe : u 0 ≠ [] := by simp [hp]
          conv_rhs => rw [hu]
          rw [lastBit_treeRecBoxplus_of_ne_nil g (fun i => u i.succ.succ) hpNe hzNe]
          simp
    exact hSetEq ▸ hComb

/-- **Proposition 10**: `ℬ(ST_PP) ⊆ PP` for every normal arity `m` (Section 4.2). -/
theorem proposition10 (m : ℕ) :
    booleanPartNormal (STPP m 0) ⊆ Cslib.Complexity.PP (encPi (Index := Fin m) encBits) := by
  rintro A ⟨f, hfSTPP, hfBool, hfSpec⟩
  have hLast : {p : (Fin m → Word) × (Fin 0 → Word) | lastBit (f p.1 p.2) = true} ∈
      Cslib.Complexity.PP (encPair (encPi encBits) (encPi encBits)) :=
    proposition10_lastBit hfSTPP
  have hRed : PolyTimeReducible
      (encPi (Index := Fin m) encBits)
      (encPair (encPi encBits) (encPi encBits))
      A {p : (Fin m → Word) × (Fin 0 → Word) | lastBit (f p.1 p.2) = true} := by
    refine ⟨fun x => (x, ![]),
      (ComputableInPolyTime.id' (encIn := encPi encBits)).prod (.const ![]), fun x => ?_⟩
    change x ∈ A ↔ lastBit (f x ![]) = true
    rw [hfSpec x]
    rcases hfBool x ![] with h0 | h1
    · simp [h0]
    · simp [h1]
  exact hRed.mem_PP hLast

/-- Unary specialization of **Proposition 10**: `ℬ_1(ST_PP) ⊆ PP encBits`. -/
theorem proposition10_unary : booleanPartUnary ⊆ Cslib.Complexity.PP encBits := by
  rintro A ⟨f, hfSTPP, hfBool, hfSpec⟩
  have hA1 : {x : Fin 1 → Word | x 0 ∈ A} ∈ Cslib.Complexity.PP (encPi (Index := Fin 1) encBits) :=
    proposition10 1 ⟨f, hfSTPP, hfBool, fun x => by
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      conv_rhs => rw [hx]
      exact hfSpec (x 0)⟩
  have hRed : PolyTimeReducible encBits (encPi (Index := Fin 1) encBits)
      A {x : Fin 1 → Word | x 0 ∈ A} :=
    ⟨fun w _ => w, ComputableInPolyTime.pi fun _ => ComputableInPolyTime.id', fun _ => Iff.rfl⟩
  exact hRed.mem_PP hA1

/-! ### Section 4.3: Theorem 11 (`PP = ℬ(ST_PP)`) -/

/-- **Theorem 11**: `ST_PP` characterizes `PP`, i.e., `ℬ(ST_PP) = PP`, for every normal arity `m`
(Section 4.3). -/
theorem theorem11 (m : ℕ) :
    booleanPartNormal (STPP m 0) = Cslib.Complexity.PP (encPi (Index := Fin m) encBits) :=
  Set.Subset.antisymm (proposition10 m) (proposition8 m)

/-- Unary specialization of **Theorem 11**: `ℬ_1(ST_PP) = PP encBits` (Section 4.3). -/
theorem theorem11_unary : booleanPartUnary = Cslib.Complexity.PP encBits :=
  Set.Subset.antisymm proposition10_unary proposition8_unary

/-! ### Non-vacuity and concrete domain witnesses -/

/-- Concrete evaluation witness for `⊞` (Section 3.1):
`xorPlusW [false, true] [true] = [true, false, false]` (`2 + 2 = 4`),
`boxplus [] [true] [false, true] [true] = [true]` (`4 > 2^1`), and
`boxplus [] [true] [false, false] [true] = [false]` (`2 ≤ 2^1`). -/
example : xorPlusW [false, true] [true] = [true, false, false] ∧
    boxplus [] [true] [false, true] [true] = [true] ∧
    boxplus [] [true] [false, false] [true] = [false] := by
  decide

/-- Non-degenerate witness that `booleanPartUnary` (`= PP encBits` by `theorem11_unary`) contains
a nontrivial language separating non-empty words ending in `1` from those ending in `0` or `ε`. -/
theorem witness_nontrivial_mem_booleanPartUnary :
    {w : Word | lastBit w = true} ∈ booleanPartUnary ∧
      ([true] : Word) ∈ {w : Word | lastBit w = true} ∧
      ([false] : Word) ∉ {w : Word | lastBit w = true} := by
  refine ⟨?_, rfl, by decide⟩
  rw [theorem11_unary]
  exact Cslib.Complexity.P_subset_PP ⟨lastBit, computableInPolyTime_lastBit, fun _ => Iff.rfl⟩

/-- Non-degenerate joint witness for `lemma9`: with `G(p, z) := [lastBit p]` (`IsBooleanValued`
and in `P`), `F_ε([true]) = [false]` (exactly half of the `2` length-`1` paths end in `1`, so the
strict majority tie rejects), while `F_ε` belongs to `PP`. -/
theorem witness_lemma9_nontrivial :
    let G : SortedFun 2 0 := fun u _ => [lastBit (u 0)]
    IsBooleanValued G ∧
      {u : Fin 2 → Word | G u ![] = [true]} ∈ Cslib.Complexity.P (encPi encBits) ∧
      {u : Fin 1 → Word | treeRecBoxplus G (Fin.cons [] u) ![] = [true]} ∈
        Cslib.Complexity.PP (encPi encBits) ∧
      treeRecBoxplus G (Fin.cons [] (fun _ : Fin 1 => ([true] : Word))) ![] = [false] := by
  dsimp only
  have hBool : IsBooleanValued (fun (u : Fin 2 → Word) (_ : Fin 0 → Word) => [lastBit (u 0)]) :=
    fun u _ => by cases lastBit (u 0) <;> simp
  have hP : {u : Fin 2 → Word | [lastBit (u 0)] = [true]} ∈ Cslib.Complexity.P (encPi encBits) :=
    ⟨fun u => lastBit (u 0),
      computableInPolyTime_lastBit.comp (ComputableInPolyTime.pi_apply encBits 0),
      fun u => by cases lastBit (u 0) <;> simp⟩
  refine ⟨hBool, hP, lemma9 hBool hP, ?_⟩
  have harg : (Fin.cons [] (fun _ : Fin 1 => ([true] : Word)) : Fin 2 → Word) =
      Fin.cons [] (Fin.cons [true] Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun r => r.elim0) j
  rw [harg, treeRecBoxplus_nil_eq (fun u _ => [lastBit (u 0)]) Fin.elim0 (by decide)]
  decide

end Papers.lipics_mfcs_2021_35
