module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Samir Kabbaj,
   "Independence, infinite dimension, and operators", arXiv:2107.11834,
   https://arxiv.org/abs/2107.11834. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11834.ModelTheory
public import Papers.arxiv_2107_11834.Orbits

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Countable Extensions of the Christensen–Hasannasab Criterion

This module formalizes Section 5 (`\label{sectionOnlyPossibleCountableExtensions}`,
Proposition `\label{propCharacPEiPhiOrbPhi}`) of Nizar El Idrissi and Samir Kabbaj,
*Independence, infinite dimension, and operators* (`arXiv:2107.11834`).

For a vector space `E` of at least countable infinite dimension over a field `K`, a countably
infinite index type `I`, and a self-map `ϕ : I → I`, the generalized Christensen–Hasannasab
property `shiftIndependenceProp K E e ϕ` holds for every family `e : I → E` if and only if
some point `a : I` has full forward orbit `forwardOrbit ϕ a = Set.univ` (equivalently, by
`exists_forwardOrbit_eq_univ_iff_conj_succ`, `ϕ` is conjugate to `Nat.succ` on `ℕ`).

## Main declarations

- `shiftIndependenceProp`: the property `P((e_i)_{i ∈ I}, ϕ)` asserting that any family
  `e : I → E` spanning an infinite-dimensional subspace and admitting a linear shift
  `T : Submodule.span K (Set.range e) →ₗ[K] E` with `T (e i) = e (ϕ i)` is linearly independent,
  with `shiftIndependenceProp_def` and `shiftIndependenceProp_iff`.
- `exists_nat_linearIndependent_of_aleph0_le_rank`: extracts an infinite linearly independent
  sequence `a : ℕ → E` from `Cardinal.aleph0 ≤ Module.rank K E`.
- `forall_cofinite_forwardOrbit_of_forall_shiftIndependenceProp`: Step 1 of `(→)`, showing that
  universality of `shiftIndependenceProp` forces every forward orbit of `ϕ` to be cofinite.
- `forall_shiftIndependenceProp_iff_exists_forwardOrbit_eq_univ`: main characterization showing
  `(∀ e : I → E, shiftIndependenceProp K E e ϕ) ↔ ∃ a : I, forwardOrbit ϕ a = Set.univ`.

## Source correspondence

- `shiftIndependenceProp`, `shiftIndependenceProp_def`, `shiftIndependenceProp_iff`:
  Section 5, definition of `P((e_i)_{i ∈ I}, ϕ)` in `\label{propCharacPEiPhiOrbPhi}`.
- `exists_nat_linearIndependent_of_aleph0_le_rank`: extraction of an infinite free sequence in an
  infinite-dimensional vector space used in both steps of `\label{propCharacPEiPhiOrbPhi}`.
- `forall_cofinite_forwardOrbit_of_forall_shiftIndependenceProp`: Step 1 of `(→)` in the proof
  of `\label{propCharacPEiPhiOrbPhi}`.
- `forall_shiftIndependenceProp_iff_exists_forwardOrbit_eq_univ`:
  Section 5, Proposition `\label{propCharacPEiPhiOrbPhi}`.

## Formalization Notes

In the proof of `\label{propCharacPEiPhiOrbPhi}` (`article.tex`, Section 5), the final
contradiction of `(→)` assumes `b ∈ I \ Orb_ϕ(a)` and writes `e_b = a_{n(b) - m(b)} =
e_{\phi^{n(b)}(a)}` with `b ≠ \phi^{n(b)}(a)`. Since `e_{\phi^k(a)} = a_k` for all `k ∈ ℕ`,
the matching orbit element is `j = \phi^{n(b) - m(b)}(a)` rather than `\phi^{n(b)}(a)` (when
`m(b) > 0`, as holds for `b ∉ Orb_ϕ(a)`, these indices differ). The proof here uses
`j = ϕ^[n b - m b] a`.
-/

public section

namespace Papers.arxiv_2107_11834

/-- The generalized Christensen–Hasannasab shift-independence property `P(e, ϕ)` for a family
`e : I → E` and index self-map `ϕ : I → I`: if `e` spans a subspace of infinite rank and admits
a linear map `T : Submodule.span K (Set.range e) →ₗ[K] E` satisfying `T (e i) = e (ϕ i)` for
all `i : I`, then `e` is `K`-linearly independent. -/
@[expose] def shiftIndependenceProp (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    {I : Type*} (e : I → E) (ϕ : I → I) : Prop :=
  (∃ T : Submodule.span K (Set.range e) →ₗ[K] E,
    ∀ i : I, T ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i)) ∧
    Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e)) →
    LinearIndependent K e

/-- Unfolding equality for `shiftIndependenceProp`. -/
theorem shiftIndependenceProp_def (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    {I : Type*} (e : I → E) (ϕ : I → I) :
    shiftIndependenceProp K E e ϕ =
      ((∃ T : Submodule.span K (Set.range e) →ₗ[K] E,
        ∀ i : I, T ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i)) ∧
        Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e)) →
        LinearIndependent K e) :=
  rfl

/-- Characterization of `shiftIndependenceProp` as an implication. -/
@[simp, grind =]
theorem shiftIndependenceProp_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {I : Type*} {e : I → E} {ϕ : I → I} :
    shiftIndependenceProp K E e ϕ ↔
      ((∃ T : Submodule.span K (Set.range e) →ₗ[K] E,
        ∀ i : I, T ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i)) ∧
        Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e)) →
        LinearIndependent K e) :=
  Iff.rfl

/-- An infinite-dimensional vector space `E` over a field `K` (satisfying `ℵ₀ ≤ rank K E`) admits
a `K`-linearly independent sequence `a : ℕ → E`. -/
theorem exists_nat_linearIndependent_of_aleph0_le_rank
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (hE : Cardinal.aleph0 ≤ Module.rank K E) :
    ∃ a : ℕ → E, LinearIndependent K a := by
  let b := Module.Free.chooseBasis K E
  have hcard : Cardinal.aleph0 ≤ Cardinal.mk (Module.Free.ChooseBasisIndex K E) := by
    rw [← Module.Free.rank_eq_card_chooseBasisIndex K E]
    exact hE
  have hinf : Infinite (Module.Free.ChooseBasisIndex K E) := Cardinal.infinite_iff.mpr hcard
  let emb : ℕ ↪ Module.Free.ChooseBasisIndex K E := Infinite.natEmbedding _
  exact ⟨fun n ↦ b (emb n), b.linearIndependent.comp emb emb.injective⟩

private lemma aleph0_le_rank_span_nat
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {v : ℕ → E} (hv : LinearIndependent K v) :
    Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range v)) :=
  (hv.codRestrict (Submodule.span K (Set.range v))
    fun n ↦ Submodule.subset_span ⟨n, rfl⟩).aleph0_le_rank

private lemma exists_linearMap_of_span_eq_span_nat
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {I : Type*} {e : I → E} {v : ℕ → E} (hv : LinearIndependent K v)
    (hspan : Submodule.span K (Set.range e) = Submodule.span K (Set.range v))
    (w : ℕ → E) :
    ∃ T : Submodule.span K (Set.range e) →ₗ[K] E,
      ∀ n : ℕ, ∀ hvn : v n ∈ Submodule.span K (Set.range e),
        T ⟨v n, hvn⟩ = w n := by
  let B : Module.Basis ℕ K (Submodule.span K (Set.range v)) := Module.Basis.span hv
  let T₀ : Submodule.span K (Set.range v) →ₗ[K] E := B.constr K w
  let T : Submodule.span K (Set.range e) →ₗ[K] E :=
    T₀.comp (LinearEquiv.ofEq _ _ hspan).toLinearMap
  refine ⟨T, fun n hvn ↦ ?_⟩
  have heq : (LinearEquiv.ofEq _ _ hspan) ⟨v n, hvn⟩ = B n := by
    ext
    simp [B, Module.Basis.span_apply]
  change T₀ ((LinearEquiv.ofEq _ _ hspan) ⟨v n, hvn⟩) = w n
  rw [heq]
  exact B.constr_basis K w n

/-- If `I` is countable, `E` has infinite rank, and `shiftIndependenceProp K E e ϕ` holds for
every family `e : I → E`, then every forward orbit `forwardOrbit ϕ b` is cofinite in `I`. -/
theorem forall_cofinite_forwardOrbit_of_forall_shiftIndependenceProp
    {K E I : Type*} [Field K] [AddCommGroup E] [Module K E] [Countable I]
    (hE : Cardinal.aleph0 ≤ Module.rank K E) {ϕ : I → I}
    (hP : ∀ e : I → E, shiftIndependenceProp K E e ϕ) (b : I) :
    (forwardOrbit ϕ b)ᶜ.Finite := by
  classical
  by_contra hnot
  have hinf : (forwardOrbit ϕ b)ᶜ.Infinite := hnot
  obtain ⟨a, ha⟩ := exists_nat_linearIndependent_of_aleph0_le_rank hE
  have hsub_inf : Infinite ↥(forwardOrbit ϕ b)ᶜ := hinf.to_subtype
  obtain ⟨d⟩ := Cardinal.denumerable_iff.mpr (Cardinal.mk_eq_aleph0 ↥(forwardOrbit ϕ b)ᶜ)
  let u : ↥(forwardOrbit ϕ b)ᶜ ≃ ℕ := d.eqv
  let e : I → E := fun i ↦ if hi : i ∈ forwardOrbit ϕ b then 0 else a (u ⟨i, hi⟩)
  have hspan : Submodule.span K (Set.range e) = Submodule.span K (Set.range a) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i, rfl⟩
      dsimp only [e]
      split_ifs with hi
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨u ⟨i, hi⟩, rfl⟩
    · rintro _ ⟨n, rfl⟩
      let x := u.symm n
      refine ⟨x.1, ?_⟩
      dsimp only [e]
      split_ifs with hx
      · exact absurd hx x.2
      · exact congrArg a (u.apply_symm_apply n)
  have hrank : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e)) := by
    rw [hspan]
    exact aleph0_le_rank_span_nat ha
  obtain ⟨T, hTv⟩ := exists_linearMap_of_span_eq_span_nat ha hspan
    (fun n ↦ e (ϕ (u.symm n).1))
  have hTe : ∀ i : I, T ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i) := by
    intro i
    by_cases hi : i ∈ forwardOrbit ϕ b
    · have hei : e i = 0 := by
        dsimp only [e]
        split_ifs
        rfl
      have hzero : (⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ :
          Submodule.span K (Set.range e)) = 0 :=
        Subtype.ext hei
      have hphi : ϕ i ∈ forwardOrbit ϕ b := mapsTo_forwardOrbit ϕ b hi
      have hephi : e (ϕ i) = 0 := by
        dsimp only [e]
        split_ifs
        rfl
      rw [hzero, map_zero, hephi]
    · have hei : e i = a (u ⟨i, hi⟩) := by
        dsimp only [e]
        split_ifs
        rfl
      have ha_mem : a (u ⟨i, hi⟩) ∈ Submodule.span K (Set.range e) := by
        rw [← hei]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hsub_eq : (⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ :
          Submodule.span K (Set.range e)) = ⟨a (u ⟨i, hi⟩), ha_mem⟩ :=
        Subtype.ext hei
      rw [hsub_eq, hTv (u ⟨i, hi⟩) ha_mem]
      exact congrArg (fun x : ↥(forwardOrbit ϕ b)ᶜ ↦ e (ϕ x.1)) (u.symm_apply_apply ⟨i, hi⟩)
  have hli : LinearIndependent K e := (shiftIndependenceProp_iff.mp (hP e)) ⟨⟨T, hTe⟩, hrank⟩
  have heb : e b = 0 := by
    dsimp only [e]
    split_ifs with hb
    · rfl
    · exact absurd (self_mem_forwardOrbit ϕ b) hb
  exact hli.ne_zero b heb

private lemma exists_min_compl_ncard_forwardOrbit
    {I : Type*} [Nonempty I] (ϕ : I → I) :
    ∃ a : I, ∀ x : I, (forwardOrbit ϕ a)ᶜ.ncard ≤ (forwardOrbit ϕ x)ᶜ.ncard := by
  classical
  let x₀ : I := Classical.arbitrary I
  have hex : ∃ k : ℕ, ∃ y : I, (forwardOrbit ϕ y)ᶜ.ncard = k :=
    ⟨(forwardOrbit ϕ x₀)ᶜ.ncard, x₀, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  refine ⟨a, fun x ↦ ?_⟩
  rw [ha]
  exact Nat.find_min' hex ⟨x, rfl⟩

private lemma exists_iterate_eq_of_cofinite
    {I : Type*} [Infinite I] {ϕ : I → I} (a b : I)
    (ha : (forwardOrbit ϕ a)ᶜ.Finite) (hb : (forwardOrbit ϕ b)ᶜ.Finite) :
    ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a := by
  obtain ⟨n, m, hnm⟩ :=
    exists_iterate_eq_of_infinite_of_cofinite (infinite_forwardOrbit_of_cofinite ha) hb
  exact ⟨m, n, hnm.symm⟩

private lemma exists_sum_iterate_eq
    {I : Type*} {ϕ : I → I} {a b : I}
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) :
    ∃ s : ℕ, ∃ m n : ℕ, m + n = s ∧ ϕ^[m] b = ϕ^[n] a :=
  let ⟨m, n, hmn⟩ := h
  ⟨m + n, m, n, rfl, hmn⟩

private noncomputable def minMeet
    {I : Type*} (ϕ : I → I) (a b : I) (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) : ℕ × ℕ := by
  classical
  let spec := Nat.find_spec (exists_sum_iterate_eq h)
  exact (Classical.choose spec, Classical.choose (Classical.choose_spec spec))

private lemma minMeet_eq
    {I : Type*} {ϕ : I → I} {a b : I} (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) :
    ϕ^[(minMeet ϕ a b h).1] b = ϕ^[(minMeet ϕ a b h).2] a := by
  classical
  let spec := Nat.find_spec (exists_sum_iterate_eq h)
  exact (Classical.choose_spec (Classical.choose_spec spec)).2

private lemma minMeet_sum_le
    {I : Type*} {ϕ : I → I} {a b : I} (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a)
    (m n : ℕ) (hmn : ϕ^[m] b = ϕ^[n] a) :
    (minMeet ϕ a b h).1 + (minMeet ϕ a b h).2 ≤ m + n := by
  classical
  let hs := exists_sum_iterate_eq h
  let spec := Nat.find_spec hs
  have hsum : (minMeet ϕ a b h).1 + (minMeet ϕ a b h).2 = Nat.find hs :=
    (Classical.choose_spec (Classical.choose_spec spec)).1
  rw [hsum]
  exact Nat.find_min' hs ⟨m, n, rfl, hmn⟩

private lemma minMeet_le_of_eq
    {I : Type*} {ϕ : I → I} {a b : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite) (hb_inf : (forwardOrbit ϕ b).Infinite)
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) {p q : ℕ} (hpq : ϕ^[p] b = ϕ^[q] a) :
    (minMeet ϕ a b h).1 ≤ p ∧ (minMeet ϕ a b h).2 ≤ q := by
  set m := (minMeet ϕ a b h).1
  set n := (minMeet ϕ a b h).2
  have hmn : ϕ^[m] b = ϕ^[n] a := minMeet_eq h
  have hmin : m + n ≤ p + q := minMeet_sum_le h p q hpq
  have ha_inj := injective_iterate_of_infinite_forwardOrbit ha_inf
  have hb_inj := injective_iterate_of_infinite_forwardOrbit hb_inf
  constructor
  · by_contra! hpm
    have heq : ϕ^[n] a = ϕ^[(m - p) + q] a := by
      rw [Function.iterate_add_apply, ← hpq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hpm.le, hmn]
    have hnq : n = (m - p) + q := ha_inj heq
    omega
  · by_contra! hqn
    have heq : ϕ^[m] b = ϕ^[(n - q) + p] b := by
      rw [Function.iterate_add_apply, hpq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hqn.le, ← hmn]
    have hmp : m = (n - q) + p := hb_inj heq
    omega

private lemma minMeet_eq_of_sum_le
    {I : Type*} {ϕ : I → I} {a b : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite) (hb_inf : (forwardOrbit ϕ b).Infinite)
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) {p q : ℕ}
    (hpq : ϕ^[p] b = ϕ^[q] a)
    (hle : p + q ≤ (minMeet ϕ a b h).1 + (minMeet ϕ a b h).2) :
    (minMeet ϕ a b h).1 = p ∧ (minMeet ϕ a b h).2 = q := by
  have hcomp := minMeet_le_of_eq ha_inf hb_inf h hpq
  exact ⟨by omega, by omega⟩

private lemma minMeet_iterate_right
    {I : Type*} {ϕ : I → I} {a : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite) {k : ℕ}
    (hk_inf : (forwardOrbit ϕ (ϕ^[k] a)).Infinite)
    (h : ∃ m n : ℕ, ϕ^[m] (ϕ^[k] a) = ϕ^[n] a) :
    (minMeet ϕ a (ϕ^[k] a) h).1 = 0 ∧ (minMeet ϕ a (ϕ^[k] a) h).2 = k := by
  have heq : ϕ^[0] (ϕ^[k] a) = ϕ^[k] a := rfl
  have hm0 : (minMeet ϕ a (ϕ^[k] a) h).1 = 0 :=
    Nat.eq_zero_of_le_zero (minMeet_le_of_eq ha_inf hk_inf h heq).1
  have hmn : ϕ^[(minMeet ϕ a (ϕ^[k] a) h).1] (ϕ^[k] a) =
      ϕ^[(minMeet ϕ a (ϕ^[k] a) h).2] a := minMeet_eq h
  rw [hm0, Function.iterate_zero_apply] at hmn
  have hn : (minMeet ϕ a (ϕ^[k] a) h).2 = k :=
    (injective_iterate_of_infinite_forwardOrbit ha_inf hmn).symm
  exact ⟨hm0, hn⟩

private lemma minMeet_succ_left
    {I : Type*} {ϕ : I → I} {a b : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite)
    (hfb_inf : (forwardOrbit ϕ (ϕ b)).Infinite)
    (hb : b ∉ forwardOrbit ϕ a)
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a)
    (h' : ∃ m n : ℕ, ϕ^[m] (ϕ b) = ϕ^[n] a) :
    (minMeet ϕ a (ϕ b) h').1 = (minMeet ϕ a b h).1 - 1 ∧
      (minMeet ϕ a (ϕ b) h').2 = (minMeet ϕ a b h).2 := by
  set m := (minMeet ϕ a b h).1
  set n := (minMeet ϕ a b h).2
  have hm_pos : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.lt_one_iff.mp hm0
    have hmn := minMeet_eq h
    rw [show (minMeet ϕ a b h).1 = 0 from hm_zero, Function.iterate_zero_apply] at hmn
    exact hb (mem_forwardOrbit.mpr ⟨n, hmn.symm⟩)
  have heq : ϕ^[m - 1] (ϕ b) = ϕ^[n] a := by
    calc
      ϕ^[m - 1] (ϕ b) = ϕ^[(m - 1) + 1] b := (Function.iterate_succ_apply ϕ (m - 1) b).symm
      _ = ϕ^[m] b := by rw [Nat.sub_add_cancel hm_pos]
      _ = ϕ^[n] a := minMeet_eq h
  refine minMeet_eq_of_sum_le ha_inf hfb_inf h' heq ?_
  have heq' : ϕ^[(minMeet ϕ a (ϕ b) h').1 + 1] b = ϕ^[(minMeet ϕ a (ϕ b) h').2] a := by
    rw [Function.iterate_succ_apply]
    exact minMeet_eq h'
  have hsum := minMeet_sum_le h ((minMeet ϕ a (ϕ b) h').1 + 1) (minMeet ϕ a (ϕ b) h').2 heq'
  omega

private lemma sdiff_forwardOrbit_left_ncard
    {I : Type*} {ϕ : I → I} {a b : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite) (hb_inf : (forwardOrbit ϕ b).Infinite)
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) :
    (forwardOrbit ϕ b \ forwardOrbit ϕ a).ncard = (minMeet ϕ a b h).1 := by
  set m := (minMeet ϕ a b h).1
  set n := (minMeet ϕ a b h).2
  have heq : forwardOrbit ϕ b \ forwardOrbit ϕ a =
      (fun k : ℕ ↦ ϕ^[k] b) '' (Finset.range m : Set ℕ) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hxb, hxa⟩
      obtain ⟨k, rfl⟩ := mem_forwardOrbit.mp hxb
      refine ⟨k, ?_, rfl⟩
      by_contra! hmk
      apply hxa
      have hk_eq : ϕ^[k] b = ϕ^[(k - m) + n] a := by
        calc
          ϕ^[k] b = ϕ^[(k - m) + m] b := by rw [Nat.sub_add_cancel hmk]
          _ = ϕ^[k - m] (ϕ^[m] b) := Function.iterate_add_apply ϕ (k - m) m b
          _ = ϕ^[k - m] (ϕ^[n] a) := by rw [minMeet_eq h]
          _ = ϕ^[(k - m) + n] a := (Function.iterate_add_apply ϕ (k - m) n a).symm
      rw [hk_eq]
      exact iterate_mem_forwardOrbit ϕ a ((k - m) + n)
    · rintro ⟨k, hkm, rfl⟩
      refine ⟨iterate_mem_forwardOrbit ϕ b k, fun hxa ↦ ?_⟩
      obtain ⟨l, hl⟩ := mem_forwardOrbit.mp hxa
      have hle := minMeet_le_of_eq ha_inf hb_inf h hl.symm
      exact (Nat.not_le_of_gt hkm) hle.1
  rw [heq, Set.ncard_image_of_injective _ (injective_iterate_of_infinite_forwardOrbit hb_inf),
    Set.ncard_coe_finset, Finset.card_range]

private lemma sdiff_forwardOrbit_right_ncard
    {I : Type*} {ϕ : I → I} {a b : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite) (hb_inf : (forwardOrbit ϕ b).Infinite)
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) :
    (forwardOrbit ϕ a \ forwardOrbit ϕ b).ncard = (minMeet ϕ a b h).2 := by
  set m := (minMeet ϕ a b h).1
  set n := (minMeet ϕ a b h).2
  have heq : forwardOrbit ϕ a \ forwardOrbit ϕ b =
      (fun l : ℕ ↦ ϕ^[l] a) '' (Finset.range n : Set ℕ) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hxa, hxb⟩
      obtain ⟨l, rfl⟩ := mem_forwardOrbit.mp hxa
      refine ⟨l, ?_, rfl⟩
      by_contra! hnl
      apply hxb
      have hl_eq : ϕ^[l] a = ϕ^[(l - n) + m] b := by
        calc
          ϕ^[l] a = ϕ^[(l - n) + n] a := by rw [Nat.sub_add_cancel hnl]
          _ = ϕ^[l - n] (ϕ^[n] a) := Function.iterate_add_apply ϕ (l - n) n a
          _ = ϕ^[l - n] (ϕ^[m] b) := by rw [← minMeet_eq h]
          _ = ϕ^[(l - n) + m] b := (Function.iterate_add_apply ϕ (l - n) m b).symm
      rw [hl_eq]
      exact iterate_mem_forwardOrbit ϕ b ((l - n) + m)
    · rintro ⟨l, hln, rfl⟩
      refine ⟨iterate_mem_forwardOrbit ϕ a l, fun hxb ↦ ?_⟩
      obtain ⟨k, hk⟩ := mem_forwardOrbit.mp hxb
      have hle := minMeet_le_of_eq ha_inf hb_inf h hk
      exact (Nat.not_le_of_gt hln) hle.2
  rw [heq, Set.ncard_image_of_injective _ (injective_iterate_of_infinite_forwardOrbit ha_inf),
    Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_compl_eq_ncard_sdiff_add
    {I : Type*} (A B : Set I) (hA : Aᶜ.Finite) :
    Aᶜ.ncard = (B \ A).ncard + (Aᶜ ∩ Bᶜ).ncard := by
  have hunion : (B \ A) ∪ (Aᶜ ∩ Bᶜ) = Aᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_inter_iff]
    by_cases hxB : x ∈ B <;> simp [hxB]
  have hdisj : Disjoint (B \ A) (Aᶜ ∩ Bᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hfin1 : (B \ A).Finite := hA.subset fun _ hx ↦ hx.2
  have hfin2 : (Aᶜ ∩ Bᶜ).Finite := hA.inter_of_left Bᶜ
  nth_rw 1 [← hunion]
  rw [Set.ncard_union_eq hdisj hfin1 hfin2]

private lemma minMeet_fst_le_snd
    {I : Type*} {ϕ : I → I} {a b : I}
    (ha_inf : (forwardOrbit ϕ a).Infinite) (hb_inf : (forwardOrbit ϕ b).Infinite)
    (ha_cof : (forwardOrbit ϕ a)ᶜ.Finite) (hb_cof : (forwardOrbit ϕ b)ᶜ.Finite)
    (hmin : (forwardOrbit ϕ a)ᶜ.ncard ≤ (forwardOrbit ϕ b)ᶜ.ncard)
    (h : ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a) :
    (minMeet ϕ a b h).1 ≤ (minMeet ϕ a b h).2 := by
  have hA := ncard_compl_eq_ncard_sdiff_add (forwardOrbit ϕ a) (forwardOrbit ϕ b) ha_cof
  have hB := ncard_compl_eq_ncard_sdiff_add (forwardOrbit ϕ b) (forwardOrbit ϕ a) hb_cof
  rw [Set.inter_comm (forwardOrbit ϕ b)ᶜ (forwardOrbit ϕ a)ᶜ] at hB
  rw [sdiff_forwardOrbit_left_ncard ha_inf hb_inf h] at hA
  rw [sdiff_forwardOrbit_right_ncard ha_inf hb_inf h] at hB
  omega

/-- Characterization of countable extensions of the Christensen–Hasannasab criterion: when `E`
has infinite rank and `I` is countably infinite, `shiftIndependenceProp K E e ϕ` holds for all
families `e : I → E` if and only if some point `a : I` has full forward orbit under `ϕ`. -/
theorem forall_shiftIndependenceProp_iff_exists_forwardOrbit_eq_univ
    {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Infinite I] [Countable I]
    (hE : Cardinal.aleph0 ≤ Module.rank K E) (ϕ : I → I) :
    (∀ e : I → E, shiftIndependenceProp K E e ϕ) ↔ ∃ a : I, forwardOrbit ϕ a = Set.univ := by
  classical
  constructor
  · intro hP
    have hcof : ∀ x : I, (forwardOrbit ϕ x)ᶜ.Finite :=
      forall_cofinite_forwardOrbit_of_forall_shiftIndependenceProp hE hP
    have hinf : ∀ x : I, (forwardOrbit ϕ x).Infinite :=
      fun x ↦ infinite_forwardOrbit_of_cofinite (hcof x)
    obtain ⟨a, ha_min⟩ := exists_min_compl_ncard_forwardOrbit ϕ
    have hex : ∀ b : I, ∃ m n : ℕ, ϕ^[m] b = ϕ^[n] a :=
      fun b ↦ exists_iterate_eq_of_cofinite a b (hcof a) (hcof b)
    let m : I → ℕ := fun b ↦ (minMeet ϕ a b (hex b)).1
    let n : I → ℕ := fun b ↦ (minMeet ϕ a b (hex b)).2
    have hmn_le : ∀ b : I, m b ≤ n b := fun b ↦
      minMeet_fst_le_snd (hinf a) (hinf b) (hcof a) (hcof b) (ha_min b) (hex b)
    have hmeet_iter : ∀ k : ℕ, m (ϕ^[k] a) = 0 ∧ n (ϕ^[k] a) = k := fun k ↦
      minMeet_iterate_right (hinf a) (hinf (ϕ^[k] a)) (hex (ϕ^[k] a))
    obtain ⟨v, hv⟩ := exists_nat_linearIndependent_of_aleph0_le_rank hE
    let e : I → E := fun i ↦ v (n i - m i)
    have hrange : Set.range e = Set.range v := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨n i - m i, rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨ϕ^[k] a, ?_⟩
        obtain ⟨hm0, hnk⟩ := hmeet_iter k
        simp [e, hm0, hnk]
    have hspan : Submodule.span K (Set.range e) = Submodule.span K (Set.range v) := by
      rw [hrange]
    have hrank : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e)) := by
      rw [hspan]
      exact aleph0_le_rank_span_nat hv
    obtain ⟨T, hTv⟩ := exists_linearMap_of_span_eq_span_nat hv hspan (fun k ↦ v (k + 1))
    have hTe : ∀ i : I, T ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i) := by
      intro i
      have hvi_mem : v (n i - m i) ∈ Submodule.span K (Set.range e) :=
        Submodule.subset_span ⟨i, rfl⟩
      change T ⟨v (n i - m i), hvi_mem⟩ = v (n (ϕ i) - m (ϕ i))
      rw [hTv (n i - m i) hvi_mem]
      refine congrArg v ?_
      by_cases hi : i ∈ forwardOrbit ϕ a
      · obtain ⟨k, rfl⟩ := mem_forwardOrbit.mp hi
        obtain ⟨hm0, hnk⟩ := hmeet_iter k
        have hphi : ϕ (ϕ^[k] a) = ϕ^[k + 1] a := (Function.iterate_succ_apply' ϕ k a).symm
        have hm_phi : m (ϕ (ϕ^[k] a)) = 0 := by
          rw [hphi]
          exact (hmeet_iter (k + 1)).1
        have hn_phi : n (ϕ (ϕ^[k] a)) = k + 1 := by
          rw [hphi]
          exact (hmeet_iter (k + 1)).2
        omega
      · obtain ⟨hm_phi, hn_phi⟩ := minMeet_succ_left (hinf a) (hinf (ϕ i))
          hi (hex i) (hex (ϕ i))
        have hm_pos : 1 ≤ m i := by
          by_contra! hm0
          have hm_zero : m i = 0 := Nat.lt_one_iff.mp hm0
          have hmn_eq := minMeet_eq (hex i)
          change ϕ^[m i] i = ϕ^[n i] a at hmn_eq
          rw [hm_zero, Function.iterate_zero_apply] at hmn_eq
          exact hi (mem_forwardOrbit.mpr ⟨n i, hmn_eq.symm⟩)
        have hle := hmn_le i
        change m (ϕ i) = m i - 1 at hm_phi
        change n (ϕ i) = n i at hn_phi
        omega
    have hli : LinearIndependent K e := (shiftIndependenceProp_iff.mp (hP e)) ⟨⟨T, hTe⟩, hrank⟩
    refine ⟨a, ?_⟩
    ext b
    simp only [Set.mem_univ, iff_true]
    by_contra hb
    let j : I := ϕ^[n b - m b] a
    have hbj : b ≠ j := fun h ↦ hb (h ▸ iterate_mem_forwardOrbit ϕ a (n b - m b))
    have heq : e b = e j := by
      obtain ⟨hm0, hnk⟩ := hmeet_iter (n b - m b)
      simp [e, j, hm0, hnk]
    exact hbj (hli.injective heq)
  · rintro ⟨a, ha⟩ e
    obtain ⟨α, hα⟩ := (exists_forwardOrbit_eq_univ_iff_conj_succ ϕ).mp ⟨a, ha⟩
    rw [shiftIndependenceProp_iff]
    rintro ⟨⟨T, hT⟩, hdim⟩
    let f : ℕ → E := fun n ↦ e (α n)
    have hrange : Set.range f = Set.range e := by
      change Set.range (e ∘ α) = Set.range e
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    have hspan : Submodule.span K (Set.range f) = Submodule.span K (Set.range e) := by
      rw [hrange]
    let Tf : Submodule.span K (Set.range f) →ₗ[K] E :=
      T.comp (LinearEquiv.ofEq _ _ hspan).toLinearMap
    have hTf : ∀ n : ℕ, Tf ⟨f n, Submodule.subset_span ⟨n, rfl⟩⟩ = f (n + 1) := by
      intro n
      have hsub : (LinearEquiv.ofEq _ _ hspan) ⟨f n, Submodule.subset_span ⟨n, rfl⟩⟩ =
          ⟨e (α n), Submodule.subset_span ⟨α n, rfl⟩⟩ :=
        Subtype.ext rfl
      change T ((LinearEquiv.ofEq _ _ hspan) ⟨f n, Submodule.subset_span ⟨n, rfl⟩⟩) = f (n + 1)
      rw [hsub, hT (α n), ← hα n]
    have hdim_f : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range f)) := by
      rw [hspan]
      exact hdim
    have hli_f : LinearIndependent K f :=
      linearIndependent_of_shift_of_infinite_rank ⟨Tf, hTf⟩ hdim_f
    have hcomp : e = f ∘ α.symm := by
      ext i
      simp [f]
    rw [hcomp]
    exact hli_f.comp α.symm α.symm.injective

end Papers.arxiv_2107_11834
