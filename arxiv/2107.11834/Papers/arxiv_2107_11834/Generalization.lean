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

public import Mathlib.Basic.Rel
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2107_11834.Orbits

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Relational Span-Induction Criterion and Specializations

This module formalizes Section 6 of Nizar El Idrissi
and Samir Kabbaj, *Independence, infinite dimension, and operators* (`arXiv:2107.11834`).

Using Mathlib's binary relation carrier `SetRel X Y` (`Set (X × Y)`), we define relational
iterates `relPow R n` (`R^0 = SetRel.id`, `R^(n+1) = R ○ R^n`) and prove Proposition 6.1
(`linearIndependent_of_rel_span_induction`), which deduces linear independence of a family
`e : I → E` from an inductive span-containment property along a relation `R` on an auxiliary
index set `J` modulo a finite-dimensional subspace `V`. We then deduce both Example 6.1
(`linearIndependent_of_shift_of_infinite_rank_via_rel`, recovering the Christensen–Hasannasab
criterion) and Example 6.2 (`linearIndependent_of_full_orbit_shift_of_infinite_rank`, covering
index shifts `ϕ : I → I` possessing a full forward orbit) as direct specializations.

## Main declarations

- `relPow`: relational power `R^n` of an endorelation `R : SetRel X X`, together with
  `relPow_zero`, `relPow_succ`, `relPow_one`, `relPow_succ_right`, `relPow_add`,
  `relPow_zero_image_singleton`, and `mem_relPow_succ_image_singleton`.
- `linearIndependent_of_rel_span_induction`: main relational span-induction criterion
  (Proposition 6.1).
- `linearIndependent_of_shift_of_infinite_rank_via_rel`: specialization to `ℕ`-indexed shifts
  `T (e n) = e (n + 1)` (Example 6.1).
- `linearIndependent_of_full_orbit_shift_of_infinite_rank`: specialization to `I`-indexed shifts
  `T (e i) = e (ϕ i)` where `ϕ` has a full forward orbit (Example 6.2).

## Source correspondence

- `relPow`, `relPow_zero`, `relPow_succ`, `relPow_succ_right`, `relPow_zero_image_singleton`,
  `mem_relPow_succ_image_singleton`: Section 6, Definition 6.1 (binary relations, direct images,
  identity relation, relational composition, and relational powers).
- `linearIndependent_of_rel_span_induction`: Section 6, Proposition 6.1.
  The ambient assumptions `[Infinite J]` and `∀ j ∈ J₀, R.image {j} ⊆ J₀` are omitted because
  they are not needed in the proof (condition 4 forces `J` to be infinite whenever `I` is
  nonempty, and condition 3 is used only via `∀ j, ∃ n, (relPow R n).image {j} ⊆ J₀`), yielding
  a strictly more general statement.
- `linearIndependent_of_shift_of_infinite_rank_via_rel`: Section 6, Example 6.1.
- `linearIndependent_of_full_orbit_shift_of_infinite_rank`: Section 6, Example 6.2 (generalized
  from countably infinite `I` to arbitrary `[Infinite I]`).

## Formalization Notes

In the proof of Proposition 6.1 (`article.tex`, Section 6, line 437), the displayed sum writes
`T(I^*, j'') f_{i''}` where `f_{i''}` is a typographical slip for `e_{i''}`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11834

section RelationalPowers

/-- The `n`-th relational iterate `R^n` of a binary relation `R : SetRel X X`, defined by
`relPow R 0 = SetRel.id` and `relPow R (n + 1) = SetRel.comp R (relPow R n)`. -/
def relPow {X : Type*} (R : SetRel X X) : ℕ → SetRel X X
  | 0 => SetRel.id
  | n + 1 => SetRel.comp R (relPow R n)

@[simp]
theorem relPow_zero {X : Type*} (R : SetRel X X) :
    relPow R 0 = SetRel.id :=
  rfl

@[simp]
theorem relPow_succ {X : Type*} (R : SetRel X X) (n : ℕ) :
    relPow R (n + 1) = SetRel.comp R (relPow R n) :=
  rfl

theorem relPow_one {X : Type*} (R : SetRel X X) :
    relPow R 1 = R :=
  SetRel.comp_id R

/-- Right-associative unfolding of `relPow R (n + 1)` as `SetRel.comp (relPow R n) R`. -/
theorem relPow_succ_right {X : Type*} (R : SetRel X X) (n : ℕ) :
    relPow R (n + 1) = SetRel.comp (relPow R n) R := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      relPow R (n + 2) = SetRel.comp R (relPow R (n + 1)) := rfl
      _ = SetRel.comp R (SetRel.comp (relPow R n) R) := by rw [ih]
      _ = SetRel.comp (SetRel.comp R (relPow R n)) R := (SetRel.comp_assoc _ _ _).symm
      _ = SetRel.comp (relPow R (n + 1)) R := rfl

/-- Additivity of relational powers: `relPow R (m + n) = SetRel.comp (relPow R m) (relPow R n)`. -/
theorem relPow_add {X : Type*} (R : SetRel X X) (m n : ℕ) :
    relPow R (m + n) = SetRel.comp (relPow R m) (relPow R n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      relPow R (m + 1 + n) = relPow R ((m + n) + 1) := by rw [Nat.add_right_comm]
      _ = SetRel.comp R (relPow R (m + n)) := rfl
      _ = SetRel.comp R (SetRel.comp (relPow R m) (relPow R n)) := by rw [ih]
      _ = SetRel.comp (SetRel.comp R (relPow R m)) (relPow R n) := (SetRel.comp_assoc _ _ _).symm
      _ = SetRel.comp (relPow R (m + 1)) (relPow R n) := rfl

theorem relPow_zero_image_singleton {X : Type*} (R : SetRel X X) (x : X) :
    (relPow R 0).image {x} = {x} := by
  ext y
  simp [eq_comm]

/-- Membership in the direct image of `{x}` under `relPow R (n + 1)` factors through an
intermediate element in `(relPow R n).image {x}`. -/
theorem mem_relPow_succ_image_singleton {X : Type*} (R : SetRel X X) (n : ℕ) (x z : X) :
    z ∈ (relPow R (n + 1)).image {x} ↔
      ∃ y ∈ (relPow R n).image {x}, z ∈ R.image {y} := by
  rw [relPow_succ_right]
  simp only [SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left, SetRel.mem_comp]

end RelationalPowers

section SpanInductionCriterion

/-- Relational span-induction criterion for linear independence (Proposition 6.1): if for every
nonempty finite index subset `s`, `u s ∈ s ⊆ G s`, linear maps `T s j : span (e '' G s) →ₗ[K] E`
satisfy the relational step condition modulo a finite-dimensional subspace `V` along a relation
`R` whose iterates eventually map every `j : J` into a fixed finite subset `J₀`, and each
orbit `{T s j (e i) | j : J}` spans a space of infinite rank, then `e` is linearly
independent. -/
theorem linearIndependent_of_rel_span_induction
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) [FiniteDimensional K V]
    (e : I → E)
    (u : {s : Finset I // s.Nonempty} → I)
    (G : {s : Finset I // s.Nonempty} → {s : Finset I // s.Nonempty})
    (hu : ∀ s : {s : Finset I // s.Nonempty}, u s ∈ s.1)
    (hG : ∀ s : {s : Finset I // s.Nonempty}, s.1 ⊆ (G s).1)
    (T : (s : {s : Finset I // s.Nonempty}) → J →
      Submodule.span K (e '' ((G s).1 : Set I)) →ₗ[K] E)
    (J₀ : Finset J) (R : SetRel J J)
    (hR : ∀ j : J, ∃ n : ℕ, (relPow R n).image {j} ⊆ (J₀ : Set J))
    (hdim : ∀ (s : {s : Finset I // s.Nonempty}) (i : I) (hi : i ∈ (G s).1),
      Cardinal.aleph0 ≤ Module.rank K
        (Submodule.span K (Set.range fun j : J ↦
          T s j ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩)))
    (hstep : ∀ (s : {s : Finset I // s.Nonempty}) (j : J) (i : I)
      (hi : i ∈ (G s).1), i ≠ u s →
      T s j ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ ∈
        Submodule.span K
          {x : E | ∃ j' ∈ R.image {j}, ∃ (i' : I) (hi' : i' ∈ (G s).1),
            T s j' ⟨e i', Submodule.subset_span ⟨i', hi', rfl⟩⟩ = x} ⊔ V) :
    LinearIndependent K e := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra! hne
  let s₀ : Finset I := s.filter (fun i ↦ c i ≠ 0)
  have hs₀_ne : s₀.Nonempty := by
    obtain ⟨i₀, his₀, hci₀⟩ := hne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨his₀, hci₀⟩⟩
  have hsum₀ : ∑ i ∈ s₀, c i • e i = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i his his₀ ↦ ?_
    have hci : c i = 0 := by
      by_contra h0
      exact his₀ (Finset.mem_filter.mpr ⟨his, h0⟩)
    simp [hci]
  let S : {s : Finset I // s.Nonempty} := ⟨s₀, hs₀_ne⟩
  let u₀ : I := u S
  have hu₀_mem : u₀ ∈ s₀ := hu S
  have hcu₀ : c u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2
  have hiG : ∀ i ∈ s₀, i ∈ (G S).1 := fun i hi ↦ hG S hi
  have hu₀G : u₀ ∈ (G S).1 := hiG u₀ hu₀_mem
  have heu₀ : e u₀ = ∑ i ∈ s₀.erase u₀, (-(c i / c u₀)) • e i := by
    rw [← Finset.add_sum_erase s₀ (fun i ↦ c i • e i) hu₀_mem] at hsum₀
    have h1 : c u₀ • e u₀ = -∑ i ∈ s₀.erase u₀, c i • e i := eq_neg_of_add_eq_zero_left hsum₀
    calc
      e u₀ = (c u₀)⁻¹ • (c u₀ • e u₀) := (inv_smul_smul₀ hcu₀ (e u₀)).symm
      _ = (c u₀)⁻¹ • (-∑ i ∈ s₀.erase u₀, c i • e i) := by rw [h1]
      _ = -((c u₀)⁻¹ • ∑ i ∈ s₀.erase u₀, c i • e i) := smul_neg _ _
      _ = -∑ i ∈ s₀.erase u₀, ((c u₀)⁻¹ * c i) • e i := by
        rw [Finset.smul_sum]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [smul_smul]
      _ = ∑ i ∈ s₀.erase u₀, (-(c i / c u₀)) • e i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← neg_smul, div_eq_inv_mul]
  have hTu₀ : ∀ j : J, T S j ⟨e u₀, Submodule.subset_span ⟨u₀, hu₀G, rfl⟩⟩ =
      ∑ i ∈ (s₀.erase u₀).attach, (-(c i.1 / c u₀)) •
        T S j ⟨e i.1, Submodule.subset_span ⟨i.1, hiG i.1 (Finset.mem_of_mem_erase i.2), rfl⟩⟩ := by
    intro j
    have hsub : (⟨e u₀, Submodule.subset_span ⟨u₀, hu₀G, rfl⟩⟩ :
        Submodule.span K (e '' ((G S).1 : Set I))) =
        ∑ i ∈ (s₀.erase u₀).attach, (-(c i.1 / c u₀)) •
          ⟨e i.1, Submodule.subset_span ⟨i.1, hiG i.1 (Finset.mem_of_mem_erase i.2), rfl⟩⟩ := by
      ext
      push_cast
      rw [heu₀, ← Finset.sum_attach (s₀.erase u₀)]
    rw [hsub, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  let M : Set J → Submodule K E := fun A ↦
    Submodule.span K
      {x : E | ∃ j' ∈ A, ∃ (i' : I) (hi' : i' ∈ (G S).1),
        T S j' ⟨e i', Submodule.subset_span ⟨i', hi', rfl⟩⟩ = x}
  have hM_mono : Monotone M := fun _ _ hAB ↦
    Submodule.span_mono fun _ ⟨j', hj', i', hi', hx⟩ ↦ ⟨j', hAB hj', i', hi', hx⟩
  have hind : ∀ (n : ℕ) (j : J) (i : I) (hi : i ∈ (G S).1) (hiu : i ≠ u₀),
      T S j ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ ∈ M ((relPow R n).image {j}) ⊔ V := by
    intro n
    induction n with
    | zero =>
      intro j i hi _
      refine Submodule.mem_sup_left (Submodule.subset_span ?_)
      refine ⟨j, ?_, i, hi, rfl⟩
      simp
    | succ n ih =>
      intro j i hi hiu
      have hprev := ih j i hi hiu
      have hsub_sup : M ((relPow R n).image {j}) ⊔ V ≤ M ((relPow R (n + 1)).image {j}) ⊔ V := by
        refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
        rintro _ ⟨j', hj', i', hi', rfl⟩
        have hstep_j' : ∀ (k : I) (hk : k ∈ (G S).1) (hku : k ≠ u₀),
            T S j' ⟨e k, Submodule.subset_span ⟨k, hk, rfl⟩⟩ ∈
              M ((relPow R (n + 1)).image {j}) ⊔ V := by
          intro k hk hku
          have hk_mem := hstep S j' k hk hku
          have hM_sub : M (R.image {j'}) ≤ M ((relPow R (n + 1)).image {j}) := by
            refine hM_mono fun j'' hj'' ↦ ?_
            exact (mem_relPow_succ_image_singleton R n j j'').mpr ⟨j', hj', hj''⟩
          exact sup_le_sup_right hM_sub V hk_mem
        by_cases hi'u : i' = u₀
        · subst hi'u
          rw [hTu₀ j']
          refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
          exact hstep_j' k.1 (hiG k.1 (Finset.mem_of_mem_erase k.2)) (Finset.ne_of_mem_erase k.2)
        · exact hstep_j' i' hi' hi'u
      exact hsub_sup hprev
  have hu₀_in_J₀ : ∀ j : J,
      T S j ⟨e u₀, Submodule.subset_span ⟨u₀, hu₀G, rfl⟩⟩ ∈ M (J₀ : Set J) ⊔ V := by
    intro j
    obtain ⟨n_j, hn_j⟩ := hR j
    rw [hTu₀ j]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    have hk_mem :=
      hind n_j j k.1 (hiG k.1 (Finset.mem_of_mem_erase k.2)) (Finset.ne_of_mem_erase k.2)
    exact sup_le_sup_right (hM_mono hn_j) V hk_mem
  have hspan_le :
      Submodule.span K (Set.range fun j : J ↦
        T S j ⟨e u₀, Submodule.subset_span ⟨u₀, hu₀G, rfl⟩⟩) ≤ M (J₀ : Set J) ⊔ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hu₀_in_J₀ j
  have hgen_fin :
      {x : E | ∃ j' ∈ (J₀ : Set J), ∃ (i' : I) (hi' : i' ∈ (G S).1),
        T S j' ⟨e i', Submodule.subset_span ⟨i', hi', rfl⟩⟩ = x}.Finite := by
    let f : J₀ × (G S).1 → E := fun p ↦
      T S p.1.1 ⟨e p.2.1, Submodule.subset_span ⟨p.2.1, p.2.2, rfl⟩⟩
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨j', hj', i', hi', rfl⟩
    exact ⟨⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩, rfl⟩
  have hM_fd : FiniteDimensional K (M (J₀ : Set J)) :=
    FiniteDimensional.span_of_finite K hgen_fin
  have hsup_fd : FiniteDimensional K ((M (J₀ : Set J) ⊔ V : Submodule K E)) := by
    have hrange : LinearMap.range ((M (J₀ : Set J)).subtype.coprod V.subtype) =
        M (J₀ : Set J) ⊔ V := by
      ext x
      simp only [LinearMap.mem_range, Prod.exists, LinearMap.coprod_apply, Submodule.coe_subtype,
        Submodule.mem_sup]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
    rw [← hrange]
    infer_instance
  have hrk_lt : Module.rank K
      (Submodule.span K (Set.range fun j : J ↦
        T S j ⟨e u₀, Submodule.subset_span ⟨u₀, hu₀G, rfl⟩⟩)) < Cardinal.aleph0 :=
    lt_of_le_of_lt (Submodule.rank_mono hspan_le)
      (Module.rank_lt_aleph0 K ((M (J₀ : Set J) ⊔ V : Submodule K E)))
  exact not_le_of_gt hrk_lt (hdim S u₀ hu₀G)

end SpanInductionCriterion

section Specializations

private lemma rank_span_image_cofinite
    {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    (e : I → E) {A : Set I} (hA : Aᶜ.Finite)
    (hdim : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e))) :
    Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (e '' A)) := by
  have hrange : Set.range e = e '' A ∪ e '' Aᶜ := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
  have hspan_eq :
      Submodule.span K (Set.range e) =
        Submodule.span K (e '' A) ⊔ Submodule.span K (e '' Aᶜ) := by
    rw [hrange, Submodule.span_union]
  have hfin_compl : FiniteDimensional K (Submodule.span K (e '' Aᶜ)) :=
    FiniteDimensional.span_of_finite K (hA.image e)
  by_contra! hlt
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  have hfd_A : FiniteDimensional K (Submodule.span K (e '' A)) :=
    Module.finite_of_rank_eq_nat hn
  have hfd_sup : FiniteDimensional K
      ((Submodule.span K (e '' A) ⊔ Submodule.span K (e '' Aᶜ) : Submodule K E)) := by
    have hrange' : LinearMap.range
        ((Submodule.span K (e '' A)).subtype.coprod (Submodule.span K (e '' Aᶜ)).subtype) =
        Submodule.span K (e '' A) ⊔ Submodule.span K (e '' Aᶜ) := by
      ext x
      simp only [LinearMap.mem_range, Prod.exists, LinearMap.coprod_apply, Submodule.coe_subtype,
        Submodule.mem_sup]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
    rw [← hrange']
    infer_instance
  rw [← hspan_eq] at hfd_sup
  exact not_le_of_gt (Module.rank_lt_aleph0 K (Submodule.span K (Set.range e))) hdim

private noncomputable def shiftEndOfRange
    {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    {e : I → E} {ϕ : I → I}
    (S : Submodule.span K (Set.range e) →ₗ[K] E)
    (hS : ∀ i : I, S ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i)) :
    Submodule.span K (Set.range e) →ₗ[K] Submodule.span K (Set.range e) := by
  refine S.codRestrict (Submodule.span K (Set.range e)) fun w ↦ ?_
  rcases w with ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [hS i]
    exact Submodule.subset_span ⟨ϕ i, rfl⟩
  | zero =>
    change S 0 ∈ Submodule.span K (Set.range e)
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    have heq : (⟨x + y, Submodule.add_mem _ hx hy⟩ : Submodule.span K (Set.range e)) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [heq, map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    have heq : (⟨c • x, Submodule.smul_mem _ c hx⟩ : Submodule.span K (Set.range e)) =
        c • ⟨x, hx⟩ := rfl
    rw [heq, map_smul]
    exact Submodule.smul_mem _ c ihx

private lemma shiftEndOfRange_iterate_apply
    {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    {e : I → E} {ϕ : I → I}
    (S : Submodule.span K (Set.range e) →ₗ[K] E)
    (hS : ∀ i : I, S ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i))
    (m : ℕ) (i : I) :
    ((shiftEndOfRange S hS)^[m] ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ : E) = e (ϕ^[m] i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : shiftEndOfRange S hS ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ =
        ⟨e (ϕ i), Submodule.subset_span ⟨ϕ i, rfl⟩⟩ :=
      Subtype.ext (hS i)
    rw [h1]
    exact ih (ϕ i)

private def shiftRelNat : SetRel ℕ ℕ :=
  {(0, 0)} ∪ {p : ℕ × ℕ | ∃ m : ℕ, p = (m + 1, m)}

private lemma mem_shiftRelNat_zero {z : ℕ} :
    z ∈ shiftRelNat.image {0} ↔ z = 0 := by
  simp [shiftRelNat, eq_comm]

private lemma mem_shiftRelNat_succ {m z : ℕ} :
    z ∈ shiftRelNat.image {m + 1} ↔ z = m := by
  simp [shiftRelNat, eq_comm]

private lemma relPow_shiftRelNat_image_subset (n : ℕ) :
    (relPow shiftRelNat n).image {n} ⊆ ({0} : Finset ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro z hz
    simp only [relPow_succ, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left,
      SetRel.mem_comp] at hz
    obtain ⟨y, hny, hyz⟩ := hz
    have hy_eq : y = n :=
      mem_shiftRelNat_succ.mp (by simpa [SetRel.mem_image] using hny)
    subst hy_eq
    exact ih (by simpa [SetRel.mem_image] using hyz)

private lemma nat_succ_iterate (m i : ℕ) :
    Nat.succ^[m] i = i + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    omega

/-- Specialization of `linearIndependent_of_rel_span_induction` to `ℕ`-indexed shift sequences
`T (e n) = e (n + 1)` (Example 6.1, recovering the Christensen–Hasannasab criterion). -/
theorem linearIndependent_of_shift_of_infinite_rank_via_rel
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {e : ℕ → E}
    (hS : ∃ S : Submodule.span K (Set.range e) →ₗ[K] E,
      ∀ n : ℕ, S ⟨e n, Submodule.subset_span ⟨n, rfl⟩⟩ = e (n + 1))
    (hdim : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e))) :
    LinearIndependent K e := by
  obtain ⟨S, hSe⟩ := hS
  let S' := shiftEndOfRange S hSe
  let u : {s : Finset ℕ // s.Nonempty} → ℕ := fun s ↦ s.1.max' s.2
  let G : {s : Finset ℕ // s.Nonempty} → {s : Finset ℕ // s.Nonempty} := fun s ↦
    ⟨Finset.range (u s + 1), ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩⟩
  have hu : ∀ s : {s : Finset ℕ // s.Nonempty}, u s ∈ s.1 := fun s ↦ Finset.max'_mem s.1 s.2
  have hG : ∀ s : {s : Finset ℕ // s.Nonempty}, s.1 ⊆ (G s).1 := fun s x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s.1 x hx))
  let incl : (s : {s : Finset ℕ // s.Nonempty}) →
      Submodule.span K (e '' ((G s).1 : Set ℕ)) →ₗ[K] Submodule.span K (Set.range e) := fun s ↦
    Submodule.inclusion (Submodule.span_mono (Set.image_subset_range e _))
  let T : (s : {s : Finset ℕ // s.Nonempty}) → ℕ →
      Submodule.span K (e '' ((G s).1 : Set ℕ)) →ₗ[K] E := fun s m ↦
    ((Submodule.span K (Set.range e)).subtype.comp (S' ^ m)).comp (incl s)
  have hT_apply : ∀ (s : {s : Finset ℕ // s.Nonempty}) (m : ℕ) (i : ℕ) (hi : i ∈ (G s).1),
      T s m ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ = e (i + m) := by
    intro s m i hi
    change (((S' ^ m) ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ :
      Submodule.span K (Set.range e)) : E) = e (i + m)
    rw [pow_apply_eq_iterate, shiftEndOfRange_iterate_apply S hSe m i, nat_succ_iterate]
  refine linearIndependent_of_rel_span_induction (⊥ : Submodule K E) e u G hu hG T {0}
    shiftRelNat (fun j ↦ ⟨j, relPow_shiftRelNat_image_subset j⟩) ?_ ?_
  · intro s i hi
    have hrange : (Set.range fun j : ℕ ↦ T s j ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩) =
        e '' ({k : ℕ | i ≤ k} : Set ℕ) := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨i + j, Nat.le_add_right i j, (hT_apply s j i hi).symm⟩
      · rintro ⟨k, hik, rfl⟩
        refine ⟨k - i, ?_⟩
        rw [hT_apply s (k - i) i hi, Nat.add_sub_of_le hik]
    rw [hrange]
    refine rank_span_image_cofinite e ?_ hdim
    have hcompl : ({k : ℕ | i ≤ k} : Set ℕ)ᶜ = (Finset.range i : Set ℕ) := by
      ext k
      simp
    rw [hcompl]
    exact Finset.finite_toSet _
  · intro s j i hi hiu
    have hilt : i < u s :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hiu
    have hi1 : i + 1 ∈ (G s).1 :=
      Finset.mem_range.mpr (Nat.succ_lt_succ hilt)
    refine Submodule.mem_sup_left (Submodule.subset_span ?_)
    cases j with
    | zero =>
      exact ⟨0, mem_shiftRelNat_zero.mpr rfl, i, hi, rfl⟩
    | succ m =>
      refine ⟨m, mem_shiftRelNat_succ.mpr rfl, i + 1, hi1, ?_⟩
      rw [hT_apply s m (i + 1) hi1, hT_apply s (m + 1) i hi]
      congr 1
      omega

/-- Specialization of `linearIndependent_of_rel_span_induction` to families `e : I → E` indexed by
an infinite type `I` with a shift operator `S (e i) = e (ϕ i)` where `ϕ` admits a full forward
orbit `forwardOrbit ϕ a = Set.univ` (Example 6.2). -/
theorem linearIndependent_of_full_orbit_shift_of_infinite_rank
    {K E I : Type*} [Field K] [AddCommGroup E] [Module K E] [Infinite I]
    {e : I → E} {ϕ : I → I} (horb : ∃ a : I, forwardOrbit ϕ a = Set.univ)
    (hS : ∃ S : Submodule.span K (Set.range e) →ₗ[K] E,
      ∀ i : I, S ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ = e (ϕ i))
    (hdim : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e))) :
    LinearIndependent K e := by
  obtain ⟨S, hSe⟩ := hS
  obtain ⟨u, G, huG⟩ := exists_almost_invariant_finset_of_forwardOrbit_eq_univ horb
  let S' := shiftEndOfRange S hSe
  let incl : (s : {s : Finset I // s.Nonempty}) →
      Submodule.span K (e '' ((G s).1 : Set I)) →ₗ[K] Submodule.span K (Set.range e) := fun s ↦
    Submodule.inclusion (Submodule.span_mono (Set.image_subset_range e _))
  let T : (s : {s : Finset I // s.Nonempty}) → ℕ →
      Submodule.span K (e '' ((G s).1 : Set I)) →ₗ[K] E := fun s m ↦
    ((Submodule.span K (Set.range e)).subtype.comp (S' ^ m)).comp (incl s)
  have hT_apply : ∀ (s : {s : Finset I // s.Nonempty}) (m : ℕ) (i : I) (hi : i ∈ (G s).1),
      T s m ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ = e (ϕ^[m] i) := by
    intro s m i hi
    change (((S' ^ m) ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ :
      Submodule.span K (Set.range e)) : E) = e (ϕ^[m] i)
    rw [pow_apply_eq_iterate, shiftEndOfRange_iterate_apply S hSe m i]
  refine linearIndependent_of_rel_span_induction (⊥ : Submodule K E) e u G
    (fun s ↦ (huG s).1) (fun s ↦ (huG s).2.1) T {0} shiftRelNat
    (fun j ↦ ⟨j, relPow_shiftRelNat_image_subset j⟩) ?_ ?_
  · intro s i hi
    have hrange : (Set.range fun j : ℕ ↦ T s j ⟨e i, Submodule.subset_span ⟨i, hi, rfl⟩⟩) =
        e '' forwardOrbit ϕ i := by
      ext x
      simp only [Set.mem_range, Set.mem_image, mem_forwardOrbit]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨ϕ^[j] i, ⟨j, rfl⟩, (hT_apply s j i hi).symm⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, hT_apply s j i hi⟩
    rw [hrange]
    obtain ⟨a, ha⟩ := horb
    exact rank_span_image_cofinite e (forall_cofinite_forwardOrbit_of_eq_univ ha i) hdim
  · intro s j i hi hiu
    refine Submodule.mem_sup_left (Submodule.subset_span ?_)
    cases j with
    | zero =>
      exact ⟨0, mem_shiftRelNat_zero.mpr rfl, i, hi, rfl⟩
    | succ m =>
      have hphi : ϕ i ∈ (G s).1 :=
        Finset.mem_coe.mp ((huG s).2.2 ⟨i, ⟨Finset.mem_coe.mpr hi, hiu⟩, rfl⟩)
      refine ⟨m, mem_shiftRelNat_succ.mpr rfl, ϕ i, hphi, ?_⟩
      rw [hT_apply s m (ϕ i) hphi, hT_apply s (m + 1) i hi, Function.iterate_succ_apply]

end Specializations

end Papers.arxiv_2107_11834
