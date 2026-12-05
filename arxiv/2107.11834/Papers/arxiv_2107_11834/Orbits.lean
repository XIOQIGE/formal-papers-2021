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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Range

/-!
# Forward Orbits, Conjugacy to the Successor, and Almost-Invariant Finite Sets

This module formalizes the forward-orbit definitions and combinatorial orbit lemmas for self-maps
`ϕ : I → I` from Nizar El Idrissi and Samir Kabbaj,
*Independence, infinite dimension, and operators* (`arXiv:2107.11834`).

## Main declarations

- `forwardOrbit`: the forward orbit `Set.range (fun n : ℕ ↦ ϕ^[n] a)` of a point `a : I` under `ϕ`.
- `injective_iterate_of_infinite_forwardOrbit`: an infinite forward orbit has pairwise distinct
  iterates `ϕ^[n] a`.
- `exists_iterate_eq_of_infinite_of_cofinite`: an infinite forward orbit and a cofinite forward
  orbit must intersect.
- `exists_forwardOrbit_eq_univ_iff_conj_succ`: on an infinite type `I`, `ϕ` admits a full
  forward orbit `forwardOrbit ϕ a = Set.univ` if and only if `ϕ` is conjugate to `Nat.succ` via
  a bijection `α : ℕ ≃ I`.
- `cofinite_forwardOrbit_iterate` and `cofinite_forwardOrbit_of_iterate_eq`: cofiniteness of
  forward orbits is preserved under passing forward and backward along iterates of `ϕ`.
- `forall_cofinite_forwardOrbit_of_eq_univ`: if some forward orbit equals `Set.univ`, then every
  forward orbit of `ϕ` is cofinite.
- `exists_almost_invariant_finset_of_forwardOrbit_eq_univ`: if `I` is infinite and `ϕ` has a
  full forward orbit, every nonempty finite subset `s` embeds into a nonempty finite subset `G s`
  with a distinguished element `u s ∈ s` such that `ϕ '' (G s \ {u s}) ⊆ G s`.

## Source correspondence

- `forwardOrbit`, `forwardOrbit_def`, `mem_forwardOrbit`, `iterate_mem_forwardOrbit`,
  `self_mem_forwardOrbit`, `mapsTo_forwardOrbit`, `forwardOrbit_iterate_subset`:
  Notation section.
- `injective_iterate_of_infinite_forwardOrbit`: `\label{lemmaDistinct}`.
- `exists_iterate_eq_of_infinite_of_cofinite`: `\label{lemmaTwoOrbCofAndInfExistPeriods}`.
- `exists_forwardOrbit_eq_univ_iff_conj_succ`: `\label{lemmaOrbPhiIConjugate}` (generalized
  from countably infinite `I` to arbitrary `[Infinite I]`).
- `cofinite_forwardOrbit_iterate` and `cofinite_forwardOrbit_of_iterate_eq`:
  `\label{lemmaOrbCofAlmostAllOrbCof}` (parts 1 and 2).
- `forall_cofinite_forwardOrbit_of_eq_univ`: `\label{corollaryOrbPhiIAllOrbCof}`.
- `exists_almost_invariant_finset_of_forwardOrbit_eq_univ`:
  `\label{lemmaCharacOrbPhiIAlmostPreservation}`. Note that the paper's standing hypothesis
  `∀ b, (forwardOrbit ϕ b).Infinite` is omitted because it follows automatically from
  `[Infinite I]` and `∃ a, forwardOrbit ϕ a = Set.univ` via
  `forall_cofinite_forwardOrbit_of_eq_univ`, yielding a strictly more general statement without
  unused hypotheses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11834

/-- The forward orbit of `a` under a self-map `ϕ : I → I`, consisting of all iterates
`ϕ^[n] a` for `n : ℕ`. -/
@[expose] def forwardOrbit {I : Type*} (ϕ : I → I) (a : I) : Set I :=
  Set.range (fun n : ℕ ↦ ϕ^[n] a)

/-- Unfolding characterization of `forwardOrbit`. -/
theorem forwardOrbit_def {I : Type*} (ϕ : I → I) (a : I) :
    forwardOrbit ϕ a = Set.range (fun n : ℕ ↦ ϕ^[n] a) :=
  rfl

@[simp, grind =]
theorem mem_forwardOrbit {I : Type*} {ϕ : I → I} {a x : I} :
    x ∈ forwardOrbit ϕ a ↔ ∃ n : ℕ, ϕ^[n] a = x :=
  Iff.rfl

/-- Every iterate `ϕ^[n] a` belongs to the forward orbit of `a` under `ϕ`. -/
theorem iterate_mem_forwardOrbit {I : Type*} (ϕ : I → I) (a : I) (n : ℕ) :
    ϕ^[n] a ∈ forwardOrbit ϕ a :=
  ⟨n, rfl⟩

/-- The base point `a` belongs to its own forward orbit under `ϕ`. -/
theorem self_mem_forwardOrbit {I : Type*} (ϕ : I → I) (a : I) :
    a ∈ forwardOrbit ϕ a :=
  ⟨0, rfl⟩

/-- The forward orbit of `a` under `ϕ` is invariant under `ϕ`. -/
theorem mapsTo_forwardOrbit {I : Type*} (ϕ : I → I) (a : I) :
    Set.MapsTo ϕ (forwardOrbit ϕ a) (forwardOrbit ϕ a) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' ϕ n a⟩

/-- The forward orbit of `a` under `ϕ` is invariant under every iterate `ϕ^[n]`. -/
theorem mapsTo_iterate_forwardOrbit {I : Type*} (ϕ : I → I) (a : I) (n : ℕ) :
    Set.MapsTo (ϕ^[n]) (forwardOrbit ϕ a) (forwardOrbit ϕ a) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨n + m, Function.iterate_add_apply ϕ n m a⟩

/-- The forward orbit of an iterate `ϕ^[n] a` is contained in the forward orbit of `a`. -/
theorem forwardOrbit_iterate_subset {I : Type*} (ϕ : I → I) (a : I) (n : ℕ) :
    forwardOrbit ϕ (ϕ^[n] a) ⊆ forwardOrbit ϕ a := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m + n, Function.iterate_add_apply ϕ m n a⟩

/-- If `b` lies in the forward orbit of `a`, then the forward orbit of `b` is contained in that
of `a`. -/
theorem forwardOrbit_subset_of_mem {I : Type*} {ϕ : I → I} {a b : I}
    (hb : b ∈ forwardOrbit ϕ a) :
    forwardOrbit ϕ b ⊆ forwardOrbit ϕ a := by
  obtain ⟨n, rfl⟩ := hb
  exact forwardOrbit_iterate_subset ϕ a n

/-- Decomposition of `forwardOrbit ϕ a` into the forward orbit of `ϕ^[n] a` and the initial
finite segment `a, ϕ a, ..., ϕ^[n - 1] a`. -/
theorem forwardOrbit_eq_forwardOrbit_iterate_union {I : Type*} (ϕ : I → I) (a : I) (n : ℕ) :
    forwardOrbit ϕ a =
      forwardOrbit ϕ (ϕ^[n] a) ∪ (Set.range (fun k : Fin n ↦ ϕ^[k.1] a)) := by
  ext x
  simp only [mem_forwardOrbit, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hmn : m < n
    · exact Or.inr ⟨⟨m, hmn⟩, rfl⟩
    · refine Or.inl ⟨m - n, ?_⟩
      rw [← Function.iterate_add_apply ϕ (m - n) n a, Nat.sub_add_cancel (Nat.not_lt.mp hmn)]
  · rintro (⟨m, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨m + n, Function.iterate_add_apply ϕ m n a⟩
    · exact ⟨k.1, rfl⟩

/-- On an infinite type `I`, every cofinite forward orbit is infinite. -/
theorem infinite_forwardOrbit_of_cofinite {I : Type*} [Infinite I] {ϕ : I → I} {a : I}
    (ha : (forwardOrbit ϕ a)ᶜ.Finite) :
    (forwardOrbit ϕ a).Infinite :=
  compl_compl (forwardOrbit ϕ a) ▸ ha.infinite_compl

private lemma iterate_periodic_of_lt {I : Type*} {a : I} {ϕ : I → I} {p q : ℕ}
    (hpq : p < q) (heq : ϕ^[p] a = ϕ^[q] a) :
    (forwardOrbit ϕ a).Finite := by
  classical
  let d := q - p
  have hd : 0 < d := Nat.sub_pos_of_lt hpq
  have hpd : p + d = q := Nat.add_sub_of_le hpq.le
  have hper : ∀ k : ℕ, ϕ^[p + k * d] a = ϕ^[p] a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : p + (k + 1) * d = d + (p + k * d) := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_comm (p + k * d) d]
      rw [hidx, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
        Nat.add_comm d p, hpd, ← heq]
  have hsub : forwardOrbit ϕ a ⊆ ((Finset.range q).image (fun k ↦ ϕ^[k] a) : Set I) := by
    rintro _ ⟨e, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    by_cases hep : e < p
    · exact ⟨e, Finset.mem_range.mpr (lt_trans hep hpq), rfl⟩
    · have hle : p ≤ e := Nat.not_lt.mp hep
      let k := (e - p) / d
      let r := (e - p) % d
      have hdiv : d * k + r = e - p := Nat.div_add_mod (e - p) d
      have he_eq : e = r + (p + k * d) := by
        calc
          e = p + (e - p) := (Nat.add_sub_of_le hle).symm
          _ = p + (d * k + r) := by rw [hdiv]
          _ = r + (p + k * d) := by
            rw [Nat.mul_comm d k, ← Nat.add_assoc, Nat.add_comm (p + k * d) r]
      have hrp : r + p < q := by
        calc
          r + p < d + p := Nat.add_lt_add_right (Nat.mod_lt (e - p) hd) p
          _ = q := by rw [Nat.add_comm d p, hpd]
      refine ⟨r + p, Finset.mem_range.mpr hrp, ?_⟩
      change ϕ^[r + p] a = ϕ^[e] a
      rw [he_eq, Function.iterate_add_apply ϕ r (p + k * d) a, hper k,
        ← Function.iterate_add_apply]
  exact (Finset.finite_toSet _).subset hsub

/-- If the forward orbit of `a` under `ϕ` is infinite, then the iterates `ϕ^[n] a` for `n : ℕ`
are pairwise distinct. -/
theorem injective_iterate_of_infinite_forwardOrbit {I : Type*} {a : I} {ϕ : I → I}
    (ha : (forwardOrbit ϕ a).Infinite) :
    Function.Injective (fun n : ℕ ↦ ϕ^[n] a) := by
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact False.elim (ha (iterate_periodic_of_lt hlt hmn))
  · rfl
  · exact False.elim (ha (iterate_periodic_of_lt hgt hmn.symm))

/-- If the forward orbit of `a` under `ϕ` is infinite and the forward orbit of `b` under `ϕ` is
cofinite, then the two forward orbits meet at some iterates `ϕ^[m] a = ϕ^[n] b`. -/
theorem exists_iterate_eq_of_infinite_of_cofinite {I : Type*} {a b : I} {ϕ : I → I}
    (ha : (forwardOrbit ϕ a).Infinite) (hb : (forwardOrbit ϕ b)ᶜ.Finite) :
    ∃ m n : ℕ, ϕ^[m] a = ϕ^[n] b := by
  by_contra h
  push Not at h
  have hsub : forwardOrbit ϕ a ⊆ (forwardOrbit ϕ b)ᶜ := by
    rintro _ ⟨m, rfl⟩ ⟨n, hn⟩
    exact h m n hn.symm
  exact ha (hb.subset hsub)

/-- On an infinite type `I`, there exists `a : I` whose forward orbit under `ϕ` is all of `I`
if and only if `ϕ` is conjugate to `Nat.succ` via a bijection `α : ℕ ≃ I`. -/
theorem exists_forwardOrbit_eq_univ_iff_conj_succ {I : Type*} [Infinite I] (ϕ : I → I) :
    (∃ a : I, forwardOrbit ϕ a = Set.univ) ↔
      ∃ α : ℕ ≃ I, ∀ n : ℕ, α (n + 1) = ϕ (α n) := by
  constructor
  · rintro ⟨a, ha⟩
    have ha_inf : (forwardOrbit ϕ a).Infinite := ha ▸ Set.infinite_univ
    have hinj : Function.Injective (fun n : ℕ ↦ ϕ^[n] a) :=
      injective_iterate_of_infinite_forwardOrbit ha_inf
    have hsurj : Function.Surjective (fun n : ℕ ↦ ϕ^[n] a) := by
      intro x
      have hx : x ∈ forwardOrbit ϕ a := ha.symm ▸ Set.mem_univ x
      exact hx
    refine ⟨Equiv.ofBijective (fun n : ℕ ↦ ϕ^[n] a) ⟨hinj, hsurj⟩, fun n ↦ ?_⟩
    exact Function.iterate_succ_apply' ϕ n a
  · rintro ⟨α, hα⟩
    have hiter : ∀ n : ℕ, ϕ^[n] (α 0) = α n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, ← hα n]
    refine ⟨α 0, ?_⟩
    ext x
    simp only [mem_forwardOrbit, Set.mem_univ, iff_true]
    exact ⟨α.symm x, by rw [hiter, α.apply_symm_apply]⟩

/-- If the forward orbit of `a` under `ϕ` is cofinite, then the forward orbit of any forward
iterate `b = ϕ^[n] a` is also cofinite. -/
theorem cofinite_forwardOrbit_iterate {I : Type*} {a b : I} {ϕ : I → I}
    (ha : (forwardOrbit ϕ a)ᶜ.Finite) {n : ℕ} (hb : b = ϕ^[n] a) :
    (forwardOrbit ϕ b)ᶜ.Finite := by
  subst hb
  have hfin : (Set.range (fun k : Fin n ↦ ϕ^[k.1] a)).Finite := Set.finite_range _
  have hsub : (forwardOrbit ϕ (ϕ^[n] a))ᶜ ⊆
      (forwardOrbit ϕ a)ᶜ ∪ Set.range (fun k : Fin n ↦ ϕ^[k.1] a) := by
    intro x hx
    by_cases hx_fin : x ∈ Set.range (fun k : Fin n ↦ ϕ^[k.1] a)
    · exact Or.inr hx_fin
    · refine Or.inl fun hxa ↦ ?_
      rw [forwardOrbit_eq_forwardOrbit_iterate_union ϕ a n] at hxa
      exact hxa.elim hx hx_fin
  exact (ha.union hfin).subset hsub

/-- If the forward orbit of `a` under `ϕ` is cofinite and `a = ϕ^[n] b`, then the forward orbit
of `b` is also cofinite. -/
theorem cofinite_forwardOrbit_of_iterate_eq {I : Type*} {a b : I} {ϕ : I → I}
    (ha : (forwardOrbit ϕ a)ᶜ.Finite) {n : ℕ} (hb : a = ϕ^[n] b) :
    (forwardOrbit ϕ b)ᶜ.Finite := by
  have hsub : forwardOrbit ϕ a ⊆ forwardOrbit ϕ b := by
    rw [hb]
    exact forwardOrbit_iterate_subset ϕ b n
  exact ha.subset (Set.compl_subset_compl.mpr hsub)

/-- If some point `a : I` has full forward orbit `forwardOrbit ϕ a = Set.univ`, then every
point `b : I` has a cofinite forward orbit under `ϕ`. -/
theorem forall_cofinite_forwardOrbit_of_eq_univ {I : Type*} {a : I} {ϕ : I → I}
    (ha : forwardOrbit ϕ a = Set.univ) (b : I) :
    (forwardOrbit ϕ b)ᶜ.Finite := by
  have ha_cof : (forwardOrbit ϕ a)ᶜ.Finite := by
    rw [ha, Set.compl_univ]
    exact Set.finite_empty
  have hb : b ∈ forwardOrbit ϕ a := ha.symm ▸ Set.mem_univ b
  obtain ⟨n, hn⟩ := hb
  exact cofinite_forwardOrbit_iterate ha_cof hn.symm

/-- On an infinite type `I`, if some point `a : I` has full forward orbit `Set.univ`, then
every point `b : I` has an infinite forward orbit under `ϕ`. -/
theorem forall_infinite_forwardOrbit_of_eq_univ {I : Type*} [Infinite I] {a : I} {ϕ : I → I}
    (ha : forwardOrbit ϕ a = Set.univ) (b : I) :
    (forwardOrbit ϕ b).Infinite :=
  infinite_forwardOrbit_of_cofinite (forall_cofinite_forwardOrbit_of_eq_univ ha b)

/-- If `I` is infinite and `ϕ : I → I` admits a full forward orbit `Set.univ`, then there exist
maps `u` selecting an element `u s ∈ s` and `G` enlarging each nonempty finite subset `s` to a
nonempty finite subset `G s` that is `ϕ`-invariant away from `u s`. -/
theorem exists_almost_invariant_finset_of_forwardOrbit_eq_univ {I : Type*} [Infinite I]
    {ϕ : I → I} (h : ∃ a : I, forwardOrbit ϕ a = Set.univ) :
    ∃ (u : {s : Finset I // s.Nonempty} → I)
      (G : {s : Finset I // s.Nonempty} → {s : Finset I // s.Nonempty}),
      ∀ s : {s : Finset I // s.Nonempty},
        u s ∈ s.1 ∧ s.1 ⊆ (G s).1 ∧ ϕ '' (((G s).1 : Set I) \ {u s}) ⊆ ((G s).1 : Set I) := by
  classical
  obtain ⟨α, hα⟩ := (exists_forwardOrbit_eq_univ_iff_conj_succ ϕ).mp h
  let n : {s : Finset I // s.Nonempty} → ℕ :=
    fun s ↦ (s.1.image α.symm).max' (s.2.image α.symm)
  let u : {s : Finset I // s.Nonempty} → I := fun s ↦ α (n s)
  let G : {s : Finset I // s.Nonempty} → {s : Finset I // s.Nonempty} :=
    fun s ↦ ⟨(Finset.range (n s + 1)).image α,
      ⟨α 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩⟩
  refine ⟨u, G, fun s ↦ ⟨?_, ?_, ?_⟩⟩
  · have hn : n s ∈ s.1.image α.symm := Finset.max'_mem _ (s.2.image α.symm)
    obtain ⟨y, hy, hyn⟩ := Finset.mem_image.mp hn
    change α (n s) ∈ s.1
    rw [← hyn, α.apply_symm_apply]
    exact hy
  · intro x hx
    refine Finset.mem_image.mpr ⟨α.symm x, Finset.mem_range.mpr ?_, α.apply_symm_apply x⟩
    exact Nat.lt_succ_of_le (Finset.le_max' _ _ (Finset.mem_image_of_mem α.symm hx))
  · rintro _ ⟨x, ⟨hxG, hxu⟩, rfl⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxG)
    have hkne : k ≠ n s := fun hkn ↦ hxu (by simp [u, hkn])
    have hklt : k < n s := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkne
    rw [← hα k]
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hklt), rfl⟩)

end Papers.arxiv_2107_11834
