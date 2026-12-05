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
public import Papers.lipics_mfcs_2021_27.FractionalHom
public import Papers.lipics_mfcs_2021_27.FractionalIsoGraph
public import Papers.lipics_mfcs_2021_27.RationalLP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Applications to CSPs, Symmetric Polymorphisms, and the Strict Sherali-Adams Hierarchy

Formalizes Section 4 and Appendix A of Butti and Dalmau (MFCS 2021):
- **Lemma 10** (`lemma_10`): full four-way equivalence between closure of `CSP(B)` under `≡₁`,
  decidability by `SA¹`, decidability by `BLP`, and existence of symmetric polymorphisms of `B`
  of all positive arities (proved unconditionally via `theorem_5`, an elementary pigeonhole
  loopless lift, and `BLPIntSolution`).
- **Lemma 11** (`lemma_11_part1`, `lemma_11_part2`): interleaving between the strict Sherali-Adams
  polytope hierarchy `P^k(A, B)` and the combinatorial LP hierarchy `SA^k(A, B)`.
- Concrete intended-domain joint non-vacuity witnesses (`witness_c6_k3k3_k2` and
  `witness_order_symmetric_polymorphism`).
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Helper Lemmas for Lemma 10 -/

/-- Pull back a `BLP` solution along a homomorphism `h : A → A'`. -/
private theorem isBLPFeasible_of_hom_left {σ : RelSignature.{u}}
    {α α' : Type*} {β : Type w} [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {A' : RelStructure σ α'} {B : RelStructure σ β}
    (h : IsHomomorphic A A') (hBLP : IsBLPFeasible A' B) : IsBLPFeasible A B := by
  rcases isHomomorphic_iff.1 h with ⟨f⟩
  rcases isBLPFeasible_iff.1 hBLP with ⟨sol⟩
  refine isBLPFeasible_iff.2 ⟨{
    pVar := fun a b ↦ sol.pVar (f a) b
    pCon := fun c t ↦ sol.pCon ⟨c.rel, f ∘ c.tuple, f.map_rel c.mem⟩ t
    pVar_nonneg := fun a b ↦ sol.pVar_nonneg (f a) b
    pCon_nonneg := fun c t ↦ sol.pCon_nonneg ⟨c.rel, f ∘ c.tuple, f.map_rel c.mem⟩ t
    pVar_sum := fun a ↦ sol.pVar_sum (f a)
    pCon_sum := fun c ↦ sol.pCon_sum ⟨c.rel, f ∘ c.tuple, f.map_rel c.mem⟩
    marginal := fun c i b ↦ sol.marginal ⟨c.rel, f ∘ c.tuple, f.map_rel c.mem⟩ i b
  }⟩

/-- Feasibility of `SA¹(A, B)` implies feasibility of `BLP(A, B)`. -/
private theorem isBLPFeasible_of_isSA1Feasible {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hSA : IsSAFeasible 1 A B) : IsBLPFeasible A B := by
  classical
  rcases isSAFeasible_iff.1 hSA with ⟨sol⟩
  have h1 : ∀ a : α, 1 ≤ ({a} : Finset α).card := fun _ ↦ by simp
  have hk : ∀ a : α, ({a} : Finset α).card ≤ 1 := fun _ ↦ by simp
  let pV : α → β → ℝ := fun a b ↦ sol.pVar {a} (h1 a) (hk a) (fun _ ↦ b)
  let pC : ∀ (c : Constraint A), {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel} → ℝ :=
    fun c t ↦
      ∑ g ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun g ↦ (fun i ↦ g ⟨c.tuple i, tuple_mem_constraintVars c i⟩) = t.1), sol.pCon c g
  have hsum_pCon : ∀ c : Constraint A, ∑ g : ↥(constraintVars c) → β, sol.pCon c g = 1 := by
    intro c
    obtain ⟨a₀, ha₀⟩ := constraintVars_nonempty c
    have hfib : ∑ b : β, ∑ g ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun g ↦ g ⟨a₀, ha₀⟩ = b), sol.pCon c g =
        ∑ g : ↥(constraintVars c) → β, sol.pCon c g :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [← hfib]
    have hvar : ∑ b : β, pV a₀ b = 1 := by
      have hs := sol.sa1 {a₀} (h1 a₀) (hk a₀)
      let e : (↥({a₀} : Finset α) → β) ≃ β :=
        { toFun := fun f ↦ f ⟨a₀, Finset.mem_singleton_self a₀⟩
          invFun := fun b _ ↦ b
          left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by
            have hx' : x = a₀ := Finset.mem_singleton.1 hx
            subst hx'; rfl
          right_inv := fun _ ↦ rfl }
      rw [← hs]
      exact (Fintype.sum_equiv e (fun f ↦ sol.pVar {a₀} (h1 a₀) (hk a₀) f) (fun b ↦ pV a₀ b)
        (fun f ↦ by
          dsimp only [pV, e]
          congr 1; funext ⟨x, hx⟩
          have hx' : x = a₀ := Finset.mem_singleton.1 hx
          subst hx'; rfl)).symm
    rw [← hvar]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsa3 := sol.sa3 c {a₀} (h1 a₀) (hk a₀) (Finset.singleton_subset_iff.2 ha₀) (fun _ ↦ b)
    dsimp only [pV]
    rw [hsa3]
    congr 1; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h ⟨x, hx⟩
      have hx' : x = a₀ := Finset.mem_singleton.1 hx
      subst hx'; exact h
    · intro h; exact h ⟨a₀, Finset.mem_singleton_self a₀⟩
  refine isBLPFeasible_iff.2 ⟨{
    pVar := pV
    pCon := pC
    pVar_nonneg := fun a b ↦ sol.pVar_nonneg {a} (h1 a) (hk a) (fun _ ↦ b)
    pCon_nonneg := fun c t ↦ Finset.sum_nonneg fun g _ ↦ sol.pCon_nonneg c g
    pVar_sum := fun a ↦ by
      have hs := sol.sa1 {a} (h1 a) (hk a)
      let e : (↥({a} : Finset α) → β) ≃ β :=
        { toFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
          invFun := fun b _ ↦ b
          left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by
            have hx' : x = a := Finset.mem_singleton.1 hx; subst hx'; rfl
          right_inv := fun _ ↦ rfl }
      rw [← hs]
      exact (Fintype.sum_equiv e _ _ fun f ↦ by
        dsimp only [pV, e]; congr 1; funext ⟨x, hx⟩
        have hx' : x = a := Finset.mem_singleton.1 hx; subst hx'; rfl).symm
    pCon_sum := fun c ↦ by
      rw [← hsum_pCon c]
      let eval : (↥(constraintVars c) → β) → (Fin (σ.arity c.rel) → β) :=
        fun g i ↦ g ⟨c.tuple i, tuple_mem_constraintVars c i⟩
      have hfib : ∑ t : Fin (σ.arity c.rel) → β,
          ∑ g ∈ Finset.univ.filter (fun g ↦ eval g = t), sol.pCon c g =
          ∑ g : ↥(constraintVars c) → β, sol.pCon c g :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      rw [← hfib]
      change ∑ t : ↥(B.rel c.rel), ∑ g ∈ Finset.univ.filter (fun g ↦ eval g = t.1), sol.pCon c g = _
      rw [Finset.sum_coe_sort (B.rel c.rel)
        (fun t ↦ ∑ g ∈ Finset.univ.filter (fun g ↦ eval g = t), sol.pCon c g)]
      rw [Finset.sum_subset (Finset.subset_univ (B.rel c.rel))]
      intro t _ ht
      exact Finset.sum_eq_zero fun g hg ↦
        sol.sa4 c g (by change eval g ∉ B.rel c.rel; rw [(Finset.mem_filter.1 hg).2]; exact ht)
    marginal := fun c i b ↦ by
      have hsa3 := sol.sa3 c {c.tuple i} (h1 _) (hk _)
        (Finset.singleton_subset_iff.2 (tuple_mem_constraintVars c i)) (fun _ ↦ b)
      dsimp only [pV]
      rw [hsa3]
      let eval : (↥(constraintVars c) → β) → (Fin (σ.arity c.rel) → β) :=
        fun g j ↦ g ⟨c.tuple j, tuple_mem_constraintVars c j⟩
      have hset : (Finset.univ : Finset (↥(constraintVars c) → β)).filter
          (fun g ↦ ∀ u : ↥({c.tuple i} : Finset α),
            g ⟨u.1, (Finset.singleton_subset_iff.2 (tuple_mem_constraintVars c i)) u.2⟩ = b) =
          (Finset.univ : Finset (↥(constraintVars c) → β)).filter (fun g ↦ eval g i = b) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval]
        constructor
        · intro h; exact h ⟨c.tuple i, Finset.mem_singleton_self _⟩
        · intro h ⟨x, hx⟩
          have hx' : x = c.tuple i := Finset.mem_singleton.1 hx
          subst hx'; exact h
      rw [hset]
      have hfib : ∑ t : Fin (σ.arity c.rel) → β,
          ∑ g ∈ (Finset.univ.filter (fun g ↦ eval g i = b)).filter (fun g ↦ eval g = t),
            sol.pCon c g =
          ∑ g ∈ Finset.univ.filter (fun g ↦ eval g i = b), sol.pCon c g :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      rw [← hfib]
      symm
      change ∑ t : ↥(B.rel c.rel),
        (if t.1 i = b then ∑ g ∈ Finset.univ.filter (fun g ↦ eval g = t.1), sol.pCon c g else 0) = _
      rw [Finset.sum_coe_sort (B.rel c.rel) (fun t ↦
        if t i = b then ∑ g ∈ Finset.univ.filter (fun g ↦ eval g = t), sol.pCon c g else 0)]
      rw [← Finset.sum_subset (Finset.subset_univ (B.rel c.rel)) (f := fun t ↦
        ∑ g ∈ (Finset.univ.filter (fun g ↦ eval g i = b)).filter (fun g ↦ eval g = t),
          sol.pCon c g)]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        by_cases hti : t i = b
        · simp only [hti, ite_true]
          congr 1; ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨by rw [h]; exact hti, h⟩, fun ⟨_, h⟩ ↦ h⟩
        · simp only [hti, ite_false]
          symm; refine Finset.sum_eq_zero fun g hg ↦ ?_
          rcases Finset.mem_filter.1 hg with ⟨hg1, hgt⟩
          have := (Finset.mem_filter.1 hg1).2
          rw [hgt] at this; exact (hti this).elim
      · intro t _ ht
        refine Finset.sum_eq_zero fun g hg ↦
          sol.sa4 c g (by change eval g ∉ B.rel c.rel; rw [(Finset.mem_filter.1 hg).2]; exact ht)
  }⟩

/-- On a loopless structure `A`, `BLP(A, B)` feasibility implies `SA¹(A, B)` feasibility. -/
private theorem isSA1Feasible_of_isBLPFeasible_loopless {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hL : IsLoopless A) (hBLP : IsBLPFeasible A B) : IsSAFeasible 1 A B := by
  classical
  rcases isBLPFeasible_iff.1 hBLP with ⟨sol⟩
  have hsingle : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ 1 → ∃ a : α, V = {a} := by
    intro V h1 hk
    exact Finset.card_eq_one.1 (le_antisymm hk h1)
  have hmem_var : ∀ (c : Constraint A), Function.Injective c.tuple :=
    fun c ↦ (isLoopless_iff.1 hL) c.rel c.tuple c.mem
  -- For a loopless constraint c, `Fin (σ.arity c.rel) ≃ ↥(constraintVars c)`!
  let conEquiv : ∀ c : Constraint A, Fin (σ.arity c.rel) ≃ ↥(constraintVars c) := fun c ↦
    Equiv.ofBijective (fun i ↦ ⟨c.tuple i, tuple_mem_constraintVars c i⟩)
      ⟨fun i₁ i₂ h ↦ hmem_var c (congrArg Subtype.val h),
       fun ⟨a, ha⟩ ↦ by
         rcases mem_constraintVars_iff.1 ha with ⟨i, hi⟩
         exact ⟨i, Subtype.ext hi⟩⟩
  let pV : ∀ (V : Finset α), 1 ≤ V.card → V.card ≤ 1 → (↥V → β) → ℝ := fun V h1 hk f ↦
    let a := (hsingle V h1 hk).choose
    sol.pVar a (f ⟨a, by rw [(hsingle V h1 hk).choose_spec]; exact Finset.mem_singleton_self a⟩)
  let pC : ∀ (c : Constraint A), (↥(constraintVars c) → β) → ℝ := fun c g ↦
    let t : Fin (σ.arity c.rel) → β := fun i ↦ g ⟨c.tuple i, tuple_mem_constraintVars c i⟩
    if ht : t ∈ B.rel c.rel then sol.pCon c ⟨t, ht⟩ else 0
  have hpV_eq : ∀ (a : α) (h1 : 1 ≤ ({a} : Finset α).card) (hk : ({a} : Finset α).card ≤ 1)
      (f : ↥({a} : Finset α) → β),
      pV {a} h1 hk f = sol.pVar a (f ⟨a, Finset.mem_singleton_self a⟩) := by
    intro a h1 hk f
    dsimp only [pV]
    have hEq : (hsingle {a} h1 hk).choose = a :=
      Finset.singleton_injective (hsingle {a} h1 hk).choose_spec.symm
    have hmem : (hsingle {a} h1 hk).choose ∈ ({a} : Finset α) := by
      rw [hEq]; exact Finset.mem_singleton_self a
    have hsub : (⟨(hsingle {a} h1 hk).choose, hmem⟩ : ↥({a} : Finset α)) =
        ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext hEq
    rw [hsub, hEq]
  refine isSAFeasible_iff.2 ⟨{
    pVar := pV
    pCon := pC
    pVar_nonneg := fun V h1 hk f ↦ sol.pVar_nonneg _ _
    pVar_le_one := fun V h1 hk f ↦ by
      have hsum := sol.pVar_sum (hsingle V h1 hk).choose
      calc pV V h1 hk f ≤ ∑ b : β, sol.pVar (hsingle V h1 hk).choose b :=
            Finset.single_le_sum (fun b _ ↦ sol.pVar_nonneg _ b) (Finset.mem_univ _)
        _ = 1 := hsum
    pCon_nonneg := fun c g ↦ by
      dsimp only [pC]; split_ifs
      · exact sol.pCon_nonneg c _
      · exact le_refl 0
    pCon_le_one := fun c g ↦ by
      dsimp only [pC]; split_ifs with ht
      · calc sol.pCon c ⟨_, ht⟩ ≤ ∑ t, sol.pCon c t :=
              Finset.single_le_sum (fun t _ ↦ sol.pCon_nonneg c t) (Finset.mem_univ _)
          _ = 1 := sol.pCon_sum c
      · norm_num
    sa1 := fun V h1 hk ↦ by
      obtain ⟨a, rfl⟩ := hsingle V h1 hk
      let e : (↥({a} : Finset α) → β) ≃ β :=
        { toFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
          invFun := fun b _ ↦ b
          left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by
            have hx' := Finset.mem_singleton.1 hx; subst hx'; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e (fun f ↦ pV {a} h1 hk f) (fun b ↦ sol.pVar a b)
        (fun f ↦ hpV_eq a h1 hk f)]
      exact sol.pVar_sum a
    sa2 := fun U V hU1 hVk hUV f ↦ by
      obtain ⟨a, rfl⟩ := hsingle U hU1 ((Finset.card_le_card hUV).trans hVk)
      obtain ⟨a', rfl⟩ := hsingle V (hU1.trans (Finset.card_le_card hUV)) hVk
      have haa : a = a' := Finset.mem_singleton.1 (hUV (Finset.mem_singleton_self a))
      subst haa
      symm
      rw [Finset.sum_eq_single f]
      · intro g hg hne
        exfalso; apply hne
        have h1 := (Finset.mem_filter.1 hg).2
        funext u; exact h1 u
      · intro hnot
        exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ f, fun _ ↦ rfl⟩)
    sa3 := fun c U hU1 hUk hUc f ↦ by
      obtain ⟨a, rfl⟩ := hsingle U hU1 hUk
      rw [hpV_eq a hU1 hUk f]
      have ha_mem : a ∈ constraintVars c := hUc (Finset.mem_singleton_self a)
      rcases mem_constraintVars_iff.1 ha_mem with ⟨i, hi⟩
      let b := f ⟨a, Finset.mem_singleton_self a⟩
      have hmarg := sol.marginal c i b
      rw [hi] at hmarg
      rw [hmarg]
      -- Equiv between `(↥(constraintVars c) → β)` and `(Fin (σ.arity c.rel) → β)` via `conEquiv c`
      let eFun : (↥(constraintVars c) → β) ≃ (Fin (σ.arity c.rel) → β) :=
        Equiv.arrowCongr (conEquiv c).symm (Equiv.refl β)
      have heFun : ∀ g j, eFun g j = g ⟨c.tuple j, tuple_mem_constraintVars c j⟩ := fun g j ↦ by
        dsimp only [eFun, Equiv.arrowCongr, Equiv.refl]
        rfl
      have hcoe : ∑ t : ↥(B.rel c.rel), (if t.1 i = b then sol.pCon c t else 0) =
          ∑ t ∈ B.rel c.rel,
            if ht : t ∈ B.rel c.rel then if t i = b then sol.pCon c ⟨t, ht⟩ else 0 else 0 := by
        rw [← Finset.sum_coe_sort (B.rel c.rel)]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
      rw [hcoe]
      have hsub_eq : ∑ t ∈ B.rel c.rel,
          (if ht : t ∈ B.rel c.rel then if t i = b then sol.pCon c ⟨t, ht⟩ else 0 else 0) =
          ∑ t : Fin (σ.arity c.rel) → β,
            if ht : t ∈ B.rel c.rel then if t i = b then sol.pCon c ⟨t, ht⟩ else 0 else 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _)]
        intro t _ ht; simp [ht]
      rw [hsub_eq]
      symm
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv eFun _ _ fun g ↦ ?_
      have hpred : (∀ u : ↥({a} : Finset α), g ⟨u.1, hUc u.2⟩ = f u) ↔ eFun g i = b := by
        rw [heFun g i]
        constructor
        · intro h
          have h1 := h ⟨a, Finset.mem_singleton_self a⟩
          have hsub : (⟨c.tuple i, tuple_mem_constraintVars c i⟩ : ↥(constraintVars c)) =
              ⟨a, ha_mem⟩ := Subtype.ext hi
          rw [hsub]; exact h1
        · intro h ⟨x, hx⟩
          have hx' : x = a := Finset.mem_singleton.1 hx
          have hsub : (⟨x, hUc hx⟩ : ↥(constraintVars c)) =
              ⟨c.tuple i, tuple_mem_constraintVars c i⟩ := Subtype.ext (hx'.trans hi.symm)
          have hfx : f ⟨x, hx⟩ = b := congrArg f (Subtype.ext hx')
          rw [hsub, hfx]; exact h
      have hfun_eq : (fun j ↦ g ⟨c.tuple j, tuple_mem_constraintVars c j⟩) = eFun g :=
        funext fun j ↦ (heFun g j).symm
      dsimp only [pC]
      rw [hfun_eq]
      by_cases hp : eFun g i = b
      · have hp' : ∀ u : ↥({a} : Finset α), g ⟨u.1, hUc u.2⟩ = f u := hpred.2 hp
        rw [ite_eq_left_of_eq_true _ _ (eq_true hp')]
        by_cases hmem : eFun g ∈ B.rel c.rel
        · rw [dite_eq_left hmem, dite_eq_left hmem, ite_eq_left_of_eq_true _ _ (eq_true hp)]
        · rw [dite_eq_right hmem, dite_eq_right hmem]
      · have hp' : ¬∀ u : ↥({a} : Finset α), g ⟨u.1, hUc u.2⟩ = f u := fun h ↦ hp (hpred.1 h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hp')]
        by_cases hmem : eFun g ∈ B.rel c.rel
        · rw [dite_eq_left hmem, ite_eq_right_of_eq_false _ _ (eq_false hp)]
        · rw [dite_eq_right hmem]
    sa4 := fun c g hbad ↦ by
      dsimp only [pC]; simp [hbad]
  }⟩

/-- Elementary pigeonhole loopless lift: for any finite `A` and finite nonempty `B`, there exists
a finite loopless structure `A'` with `A' → A` such that `A' → B` implies `A → B`. -/
private theorem exists_loopless_lift {σ : RelSignature.{u}}
    {N : ℕ} {β : Type w} [Finite β]
    (A : RelStructure σ (Fin N)) (B : RelStructure σ β) :
    ∃ (N' : ℕ) (A' : RelStructure σ (Fin N')),
      IsLoopless A' ∧ IsHomomorphic A' A ∧ (IsHomomorphic A' B → IsHomomorphic A B) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  let M : ℕ := Fintype.card β * σ.maxArity + 1
  let Alift : RelStructure σ (Fin N × Fin M) := {
    rel := fun R ↦ Finset.univ.filter fun t : Fin (σ.arity R) → Fin N × Fin M ↦
      (fun i ↦ (t i).1) ∈ A.rel R ∧ Function.Injective (fun i ↦ (t i).2)
  }
  have hL : IsLoopless Alift := by
    rw [isLoopless_iff]
    intro R t ht i₁ i₂ heq
    have hinj := (Finset.mem_filter.1 ht).2.2
    exact hinj (congrArg Prod.snd heq)
  have hproj : IsHomomorphic Alift A := isHomomorphic_iff.2 ⟨{
    toFun := Prod.fst
    map_rel := fun {R} {t} ht ↦ (Finset.mem_filter.1 ht).2.1
  }⟩
  have hreflect : IsHomomorphic Alift B → IsHomomorphic A B := by
    intro hAB
    rcases isHomomorphic_iff.1 hAB with ⟨h'⟩
    -- Pigeonhole on each fiber `{a} × Fin M`: pick `col a : β` appearing `> σ.maxArity` times.
    have hpig : ∀ a : Fin N, ∃ b : β,
        σ.maxArity < (Finset.univ.filter (fun m : Fin M ↦ h' (a, m) = b)).card := by
      intro a
      by_contra hno
      push Not at hno
      have hpart : (Finset.univ : Finset (Fin M)).card =
          ∑ b : β, (Finset.univ.filter (fun m : Fin M ↦ h' (a, m) = b)).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun m : Fin M ↦ h' (a, m))
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      have hle : ∑ b : β, (Finset.univ.filter (fun m : Fin M ↦ h' (a, m) = b)).card ≤
          Fintype.card β * σ.maxArity := by
        calc ∑ b : β, (Finset.univ.filter (fun m : Fin M ↦ h' (a, m) = b)).card
            ≤ ∑ _b : β, σ.maxArity := Finset.sum_le_sum fun b _ ↦ hno b
          _ = Fintype.card β * σ.maxArity := by simp
      have hM : (Finset.univ : Finset (Fin M)).card = M := Finset.card_fin M
      omega
    let col : Fin N → β := fun a ↦ (hpig a).choose
    have hcol : ∀ a : Fin N,
        σ.maxArity < (Finset.univ.filter (fun m : Fin M ↦ h' (a, m) = col a)).card :=
      fun a ↦ (hpig a).choose_spec
    refine isHomomorphic_iff.2 ⟨{
      toFun := col
      map_rel := fun {R} {t} ht ↦ by
        have har : σ.arity R ≤ σ.maxArity := σ.arity_le_maxArity R
        -- Greedily pick pairwise distinct indices `j : Fin (σ.arity R) → Fin M` in each fiber
        have hpick : ∀ (r : ℕ) (hr : r ≤ σ.arity R),
            ∃ j : Fin r → Fin M, Function.Injective j ∧
              ∀ i : Fin r, h' (t ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, j i) =
                col (t ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) := by
          intro r
          induction r with
          | zero => intro _; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
          | succ r ih =>
            intro hr
            obtain ⟨j₀, hj₀_inj, hj₀_col⟩ := ih (Nat.le_of_succ_le hr)
            let lastIdx : Fin (σ.arity R) := ⟨r, hr⟩
            let used : Finset (Fin M) := Finset.univ.image j₀
            let avail : Finset (Fin M) :=
              Finset.univ.filter (fun m : Fin M ↦ h' (t lastIdx, m) = col (t lastIdx))
            have hused_le : used.card ≤ r := (Finset.card_image_le).trans (by simp)
            have havail_gt : r < avail.card := lt_of_le_of_lt (by omega) (hcol (t lastIdx))
            have hdiff_ne : (avail \ used).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub : avail ⊆ used := Finset.sdiff_eq_empty_iff_subset.1 hemp
              have := Finset.card_le_card hsub
              omega
            obtain ⟨m₀, hm₀⟩ := hdiff_ne
            have hm₀_av : h' (t lastIdx, m₀) = col (t lastIdx) :=
              (Finset.mem_filter.1 (Finset.mem_sdiff.1 hm₀).1).2
            have hm₀_not : m₀ ∉ used := (Finset.mem_sdiff.1 hm₀).2
            let j : Fin (r + 1) → Fin M := fun i ↦
              if h : i.1 < r then j₀ ⟨i.1, h⟩ else m₀
            refine ⟨j, ?_, ?_⟩
            · intro i₁ i₂ heq
              dsimp only [j] at heq
              by_cases h₁ : i₁.1 < r <;> by_cases h₂ : i₂.1 < r
              · simp only [h₁, h₂, dite_true] at heq
                have h12 : (⟨i₁.1, h₁⟩ : Fin r) = ⟨i₂.1, h₂⟩ := hj₀_inj heq
                exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h12)
              · simp only [h₁, h₂, dite_true, dite_false] at heq
                exact (hm₀_not (Finset.mem_image.2 ⟨⟨i₁.1, h₁⟩, Finset.mem_univ _, heq⟩)).elim
              · simp only [h₁, h₂, dite_true, dite_false] at heq
                exact (hm₀_not (Finset.mem_image.2
                  ⟨⟨i₂.1, h₂⟩, Finset.mem_univ _, heq.symm⟩)).elim
              · exact Fin.ext (by omega)
            · intro i
              dsimp only [j]
              by_cases hi : i.1 < r
              · simp only [hi, dite_true]
                exact hj₀_col ⟨i.1, hi⟩
              · simp only [hi, dite_false]
                have hi_lt : i.1 < r + 1 := i.2
                have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin (σ.arity R)) = lastIdx :=
                  Fin.ext (by dsimp only [lastIdx]; omega)
                rw [hi_eq]; exact hm₀_av
        obtain ⟨j, hj_inj, hj_col⟩ := hpick (σ.arity R) (le_refl _)
        have hmem_lift : (fun i : Fin (σ.arity R) ↦ (t i, j i)) ∈ Alift.rel R :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, hj_inj⟩
        have hmap := h'.map_rel hmem_lift
        have heq : (fun i ↦ h' (t i, j i)) = fun i ↦ col (t i) := funext fun i ↦ hj_col i
        change (fun i ↦ col (t i)) ∈ B.rel R
        rw [← heq]; exact hmap
    }⟩
  let e := Fintype.equivFin (Fin N × Fin M)
  let A' := Alift.reindex e
  refine ⟨Fintype.card (Fin N × Fin M), A', ?_, ?_, ?_⟩
  · rw [isLoopless_iff]
    intro R t ht i₁ i₂ heq
    have ht' := (Alift.reindexIso e).symm.toRelHom.map_rel ht
    exact (isLoopless_iff.1 hL) R _ ht' (congrArg (Alift.reindexIso e).symm.toRelHom.toFun heq)
  · exact (isHomomorphic_iff.2 ⟨(Alift.reindexIso e).symm.toRelHom⟩).trans hproj
  · intro hA'B
    exact hreflect ((isHomomorphic_iff.2 ⟨(Alift.reindexIso e).toRelHom⟩).trans hA'B)

/-- Tuple construction with prescribed multiplicities. -/
private theorem exists_tuple_of_nat_counts {γ : Type*} [Fintype γ] [DecidableEq γ]
    {m : ℕ} (cnt : γ → ℕ) (hsum : ∑ x : γ, cnt x = m) :
    ∃ t : Fin m → γ, ∀ x : γ, (Finset.univ.filter (fun i : Fin m ↦ t i = x)).card = cnt x := by
  have hcard : Fintype.card (Σ x : γ, Fin (cnt x)) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using hsum
  let e : Fin m ≃ (Σ x : γ, Fin (cnt x)) := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, fun x ↦ ?_⟩
  symm
  calc cnt x = (Finset.univ : Finset (Fin (cnt x))).card := (Finset.card_fin _).symm
    _ = (Finset.univ.filter (fun i : Fin m ↦ (e i).1 = x)).card := by
        refine Finset.card_bij (fun k _ ↦ e.symm ⟨x, k⟩) ?_ ?_ ?_
        · intro k _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩
        · intro k₁ _ k₂ _ heq
          exact eq_of_heq (Sigma.mk.inj (e.symm.injective heq)).2
        · intro i hi
          have hx : (e i).1 = x := (Finset.mem_filter.1 hi).2
          have hpair : (⟨x, hx ▸ (e i).2⟩ : Σ y : γ, Fin (cnt y)) = e i := by
            generalize (e i) = p at hx ⊢
            rcases p with ⟨x', k'⟩; dsimp only at hx; subst hx; rfl
          refine ⟨hx ▸ (e i).2, Finset.mem_univ _, ?_⟩
          apply e.injective; rw [e.apply_symm_apply]; exact hpair

/-- Two `m`-tuples with the same multiplicities differ by a permutation of `Fin m`. -/
private theorem exists_perm_of_counts_eq {β : Type*} [DecidableEq β] {m : ℕ}
    (t₁ t₂ : Fin m → β)
    (h : ∀ b : β, (Finset.univ.filter (fun i : Fin m ↦ t₁ i = b)).card =
      (Finset.univ.filter (fun i : Fin m ↦ t₂ i = b)).card) :
    ∃ τ : Equiv.Perm (Fin m), t₂ = t₁ ∘ τ := by
  classical
  have hbij : ∀ b : β, Nonempty ({i : Fin m // t₂ i = b} ≃ {i : Fin m // t₁ i = b}) := fun b ↦
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact (h b).symm)⟩
  let eqB : ∀ b : β, {i : Fin m // t₂ i = b} ≃ {i : Fin m // t₁ i = b} :=
    fun b ↦ Classical.choice (hbij b)
  let τFun : Fin m → Fin m := fun i ↦ (eqB (t₂ i) ⟨i, rfl⟩).1
  have hτ_val : ∀ i : Fin m, t₁ (τFun i) = t₂ i := fun i ↦ (eqB (t₂ i) ⟨i, rfl⟩).2
  have hτ_inj : Function.Injective τFun := by
    intro i₁ i₂ heq
    have hb : t₂ i₁ = t₂ i₂ := by rw [← hτ_val i₁, ← hτ_val i₂, heq]
    have hEq2 : (eqB (t₂ i₁) ⟨i₂, hb.symm⟩).1 = τFun i₂ := by
      have haux : ∀ (b : β) (hb' : t₂ i₂ = b), (eqB b ⟨i₂, hb'⟩).1 = (eqB (t₂ i₂) ⟨i₂, rfl⟩).1 := by
        rintro b rfl; rfl
      exact haux (t₂ i₁) hb.symm
    have hsub : eqB (t₂ i₁) ⟨i₁, rfl⟩ = eqB (t₂ i₁) ⟨i₂, hb.symm⟩ := by
      apply Subtype.ext
      change τFun i₁ = (eqB (t₂ i₁) ⟨i₂, hb.symm⟩).1
      rw [hEq2, heq]
    exact congrArg Subtype.val ((eqB (t₂ i₁)).injective hsub)
  exact ⟨Equiv.ofBijective τFun (Finite.injective_iff_bijective.1 hτ_inj),
    funext fun i ↦ (hτ_val i).symm⟩

/-! ### 2. Lemma 10 -/

/-- **Lemma 10** (Butti–Dalmau, MFCS 2021): for every fixed finite relational structure `B`, the
following four conditions are equivalent:
1. `CSP(B)` is closed under fractional isomorphism `≡₁`;
2. `SA¹` decides `CSP(B)`;
3. `BLP` decides `CSP(B)`;
4. `B` admits symmetric polymorphisms of all positive arities. -/
theorem lemma_10 {σ : RelSignature.{u}}
    {β : Type w} [Fintype β] [DecidableEq β]
    (B : RelStructure σ β) :
    List.TFAE [
      ∀ (N₁ N₂ : ℕ) (A₁ : RelStructure σ (Fin N₁)) (A₂ : RelStructure σ (Fin N₂)),
        FracIso A₁ A₂ → (IsHomomorphic A₁ B ↔ IsHomomorphic A₂ B),
      ∀ (N : ℕ) (A : RelStructure σ (Fin N)),
        IsSAFeasible 1 A B ↔ IsHomomorphic A B,
      ∀ (N : ℕ) (A : RelStructure σ (Fin N)),
        IsBLPFeasible A B ↔ IsHomomorphic A B,
      ∀ m : ℕ, 1 ≤ m → ∃ f : (Fin m → β) → β, IsSymmetricPolymorphism B m f
    ] := by
  classical
  have hhom_sa1 : ∀ {N : ℕ} (A : RelStructure σ (Fin N)),
      IsHomomorphic A B → IsSAFeasible 1 A B := fun A hhom ↦ by
    let e := Fintype.equivFin β
    refine ((theorem_5 A B).out 1 4).2 (hasThreeStepFracHom_iff.2
      ⟨Fintype.card β, Fintype.card β, B.reindex e, B.reindex e,
        hhom.trans (isHomomorphic_iff.2 ⟨(B.reindexIso e).toRelHom⟩), FracIso.refl _,
        isHomomorphic_iff.2 ⟨(B.reindexIso e).symm.toRelHom⟩⟩)
  tfae_have 1 → 2 := by
    intro hclosed N A
    refine ⟨fun hSA ↦ ?_, hhom_sa1 A⟩
    rcases hasThreeStepFracHom_iff.1 (((theorem_5 A B).out 1 4).1 hSA) with
      ⟨N₁, N₂, X₁, X₂, hAX₁, hFI, hX₂B⟩
    exact hAX₁.trans ((hclosed N₁ N₂ X₁ X₂ hFI).2 hX₂B)
  tfae_have 2 → 1 := by
    intro hSA1 N₁ N₂ A₁ A₂ hFI
    have hstep : ∀ {M₁ M₂ : ℕ} (C₁ : RelStructure σ (Fin M₁)) (C₂ : RelStructure σ (Fin M₂)),
        FracIso C₁ C₂ → IsHomomorphic C₂ B → IsHomomorphic C₁ B := by
      intro M₁ M₂ C₁ C₂ hC hC₂B
      exact (hSA1 M₁ C₁).1 (((theorem_5 C₁ B).out 1 4).2 (hasThreeStepFracHom_iff.2
        ⟨M₁, M₂, C₁, C₂, IsHomomorphic.refl C₁, hC, hC₂B⟩))
    exact ⟨hstep A₂ A₁ (FracIso.symm hFI), hstep A₁ A₂ hFI⟩
  tfae_have 3 → 2 := by
    intro hBLP N A
    exact ⟨fun hSA ↦ (hBLP N A).1 (isBLPFeasible_of_isSA1Feasible hSA), hhom_sa1 A⟩
  tfae_have 2 → 3 := by
    intro hSA1 N A
    refine ⟨fun hBLP ↦ ?_, fun hhom ↦ isBLPFeasible_of_isSA1Feasible (hhom_sa1 A hhom)⟩
    by_cases hβ : IsEmpty β
    · by_cases hN : N = 0
      · subst hN
        exact isHomomorphic_iff.2 ⟨⟨fun i ↦ i.elim0, fun {R} {t} _ ↦ (t ⟨0, σ.arity_pos R⟩).elim0⟩⟩
      · rcases isBLPFeasible_iff.1 hBLP with ⟨sol⟩
        have hsum := sol.pVar_sum ⟨0, Nat.pos_of_ne_zero hN⟩
        have hzero : ∑ b : β, sol.pVar ⟨0, Nat.pos_of_ne_zero hN⟩ b = 0 :=
          Finset.sum_eq_zero fun b _ ↦ (hβ.false b).elim
        linarith
    · have : Nonempty β := not_isEmpty_iff.1 hβ
      obtain ⟨N', A', hL, hA'A, hrefl⟩ := exists_loopless_lift A B
      have hBLP' : IsBLPFeasible A' B := isBLPFeasible_of_hom_left hA'A hBLP
      have hSA' : IsSAFeasible 1 A' B := isSA1Feasible_of_isBLPFeasible_loopless hL hBLP'
      exact hrefl ((hSA1 N' A').1 hSA')
  tfae_have 4 → 3 := by
    intro hSym N A
    refine ⟨fun hBLP ↦ ?_, fun hhom ↦ isBLPFeasible_of_isSA1Feasible (hhom_sa1 A hhom)⟩
    obtain ⟨sol⟩ := exists_blpIntSolution_of_isBLPFeasible hBLP
    let m := sol.den
    obtain ⟨f, hfsym_all⟩ := hSym m sol.den_pos
    rcases isSymmetricPolymorphism_iff.1 hfsym_all with ⟨hfsym, hfpol⟩
    let tVar : Fin N → Fin m → β :=
      fun a ↦ (exists_tuple_of_nat_counts (sol.nVar a) (sol.sum_nVar a)).choose
    have htVar : ∀ (a : Fin N) (b : β),
        (Finset.univ.filter (fun i : Fin m ↦ tVar a i = b)).card = sol.nVar a b :=
      fun a ↦ (exists_tuple_of_nat_counts (sol.nVar a) (sol.sum_nVar a)).choose_spec
    refine isHomomorphic_iff.2 ⟨{
      toFun := fun a ↦ f (tVar a)
      map_rel := fun {R} {t} ht ↦ by
        let c : Constraint A := ⟨R, t, ht⟩
        obtain ⟨tCon, htCon⟩ := exists_tuple_of_nat_counts (sol.nCon c) (sol.sum_nCon c)
        have hperm : ∀ s : Fin (σ.arity R), ∃ τ : Equiv.Perm (Fin m),
            tVar (t s) = (fun i : Fin m ↦ (tCon i).1 s) ∘ τ := fun s ↦ by
          refine exists_perm_of_counts_eq _ _ fun b ↦ ?_
          rw [htVar (t s) b, sol.marginal c s b]
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter (fun i : Fin m ↦ (tCon i).1 s = b))
            (t := Finset.univ.filter
              (fun u : {u : Fin (σ.arity R) → β // u ∈ B.rel R} ↦ u.1 s = b))
            (f := tCon)
            (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
          rw [hfib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [← htCon u]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.1 hu).2, h⟩⟩
        have hfeq : (fun s : Fin (σ.arity R) ↦ f (tVar (t s))) =
            fun s ↦ f (fun i : Fin m ↦ (tCon i).1 s) := by
          funext s
          rcases hperm s with ⟨τ, hτ⟩
          rw [hτ, hfsym τ]
        change (fun s ↦ f (tVar (t s))) ∈ B.rel R
        rw [hfeq]
        exact hfpol R (fun i ↦ (tCon i).1) (fun i ↦ (tCon i).2)
    }⟩
  tfae_have 3 → 4 := by
    intro hBLP m hm
    by_cases hβ : IsEmpty β
    · refine ⟨fun x ↦ x ⟨0, hm⟩, isSymmetricPolymorphism_iff.2
        ⟨fun _ x ↦ (hβ.false (x ⟨0, hm⟩)).elim,
         fun _ t _ ↦ (hβ.false (t ⟨0, hm⟩ ⟨0, σ.arity_pos _⟩)).elim⟩⟩
    · let MSet := {cnt : β → Fin (m + 1) // ∑ b : β, (cnt b).1 = m}
      let Am : RelStructure σ MSet := {
        rel := fun R ↦ Finset.univ.filter fun u : Fin (σ.arity R) → MSet ↦
          ∃ T : Fin m → {t : Fin (σ.arity R) → β // t ∈ B.rel R},
            ∀ (s : Fin (σ.arity R)) (b : β),
              (Finset.univ.filter (fun i : Fin m ↦ (T i).1 s = b)).card = ((u s).1 b).1
      }
      have hBLP_Am : IsBLPFeasible Am B := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        let witnessT : ∀ c : Constraint Am,
            Fin m → {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel} :=
          fun c ↦ (Finset.mem_filter.1 c.mem).2.choose
        have hwitnessT : ∀ (c : Constraint Am) (s : Fin (σ.arity c.rel)) (b : β),
            (Finset.univ.filter (fun i : Fin m ↦ (witnessT c i).1 s = b)).card =
              ((c.tuple s).1 b).1 :=
          fun c ↦ (Finset.mem_filter.1 c.mem).2.choose_spec
        refine isBLPFeasible_iff.2 ⟨{
          pVar := fun cnt b ↦ ((cnt.1 b).1 : ℝ) / (m : ℝ)
          pCon := fun c t ↦
            ((Finset.univ.filter (fun i : Fin m ↦ witnessT c i = t)).card : ℝ) / (m : ℝ)
          pVar_nonneg := fun cnt b ↦ div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
          pCon_nonneg := fun c t ↦ div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
          pVar_sum := fun cnt ↦ by
            rw [← Finset.sum_div, ← Nat.cast_sum, cnt.2, div_self hm_ne]
          pCon_sum := fun c ↦ by
            rw [← Finset.sum_div, ← Nat.cast_sum]
            have hpart : ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
                (Finset.univ.filter (fun i : Fin m ↦ witnessT c i = t)).card = m := by
              rw [← Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
                (t := Finset.univ) (f := witnessT c) (fun _ _ ↦ Finset.mem_univ _),
                Finset.card_fin]
            rw [hpart, div_self hm_ne]
          marginal := fun c s b ↦ by
            rw [← hwitnessT c s b]
            have hfib := Finset.card_eq_sum_card_fiberwise
              (s := Finset.univ.filter (fun i : Fin m ↦ (witnessT c i).1 s = b))
              (t := Finset.univ.filter
                (fun t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel} ↦ t.1 s = b))
              (f := witnessT c)
              (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
            rw [hfib, Nat.cast_sum, Finset.sum_div, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            congr 3; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.1 ht).2, h⟩⟩
        }⟩
      let e := Fintype.equivFin MSet
      let Am' := Am.reindex e
      have hBLP_Am' : IsBLPFeasible Am' B :=
        isBLPFeasible_of_hom_left (isHomomorphic_iff.2 ⟨(Am.reindexIso e).symm.toRelHom⟩) hBLP_Am
      rcases isHomomorphic_iff.1 ((hBLP _ Am').1 hBLP_Am') with ⟨h'⟩
      let h : RelHom Am B := h'.comp (Am.reindexIso e).toRelHom
      let multOf : (Fin m → β) → MSet := fun x ↦
        ⟨fun b ↦ ⟨(Finset.univ.filter (fun i : Fin m ↦ x i = b)).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩,
          by
            rw [← Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
              (t := Finset.univ) (f := x) (fun _ _ ↦ Finset.mem_univ _), Finset.card_fin]⟩
      refine ⟨fun x ↦ h (multOf x), isSymmetricPolymorphism_iff.2 ⟨?_, ?_⟩⟩
      · intro τ x
        congr 1; apply Subtype.ext; funext b; apply Fin.ext
        dsimp only [multOf]
        refine Finset.card_bij (fun i _ ↦ τ i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
        · intro i₁ _ i₂ _ heq; exact τ.injective heq
        · intro j hj
          exact ⟨τ.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.1 hj).2⟩, τ.apply_symm_apply j⟩
      · intro R t ht
        have hmem : (fun s : Fin (σ.arity R) ↦ multOf (fun i : Fin m ↦ t i s)) ∈ Am.rel R := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun i ↦ ⟨t i, ht i⟩, fun s b ↦ rfl⟩⟩
        exact h.map_rel hmem
  tfae_finish

/-! ### 3. Lemma 11 (Interleaving of `P^k` and `SA^k`, Appendix A) -/

/-- The graph `{(a, f a) | a ∈ V}` of a partial assignment `f : ↥V → β`. -/
private def assignGraph {α : Type v} {β : Type w} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (f : ↥V → β) : Finset (α × β) :=
  (Finset.univ : Finset ↥V).image fun u ↦ (u.1, f u)

private theorem card_assignGraph {α : Type v} {β : Type w} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (f : ↥V → β) : (assignGraph V f).card = V.card := by
  unfold assignGraph
  rw [Finset.card_image_of_injective]
  · simp
  · intro u₁ u₂ h; exact Subtype.ext (congrArg Prod.fst h)

private theorem mem_assignGraph {α : Type v} {β : Type w} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (f : ↥V → β) (p : α × β) :
    p ∈ assignGraph V f ↔ ∃ h : p.1 ∈ V, f ⟨p.1, h⟩ = p.2 := by
  unfold assignGraph
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hEq⟩
    have h1 : a = p.1 := congrArg Prod.fst hEq
    have h2 : f ⟨a, ha⟩ = p.2 := congrArg Prod.snd hEq
    subst h1; exact ⟨ha, h2⟩
  · rintro ⟨ha, h2⟩
    exact ⟨⟨p.1, ha⟩, Prod.ext rfl h2⟩

/-- **Lemma 11 (Part 1)** (Butti–Dalmau, MFCS 2021, Appendix A): if `k ≥ 1`, all relations in `σ`
have arity at most `k`, and the strict `k`-th Sherali-Adams polytope `P^k(A, B)` is nonempty,
then `SA^k(A, B)` is feasible. -/
theorem lemma_11_part1 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k) (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hP : ∃ x : α × β → ℝ, MemSheraliAdamsPolytope k A B x) :
    IsSAFeasible k A B := by
  rcases hP with ⟨x, hmem⟩
  rcases memSheraliAdamsPolytope_iff.1 hmem with ⟨y, hy, _⟩
  rcases memSheraliAdamsLift_iff.1 hy with ⟨hy0, hineq⟩
  have hterm_empty_none : ∀ I : Finset (α × β), evalLiftTerm y I ∅ none = y I := fun I ↦ by
    simp [evalLiftTerm_none]
  have hterm_empty_some : ∀ (I : Finset (α × β)) (p : α × β),
      evalLiftTerm y I ∅ (some p) = y (insert p I) := fun I p ↦ by
    simp [evalLiftTerm_some]
  -- Nonnegativity and monotonicity `y (insert p I) ≤ y I` for `|I| ≤ k - 1`
  have hy_nonneg_insert : ∀ (I : Finset (α × β)) (p : α × β), I.card ≤ k - 1 →
      0 ≤ y (insert p I) := fun I p hI ↦ by
    have h1 := hineq I ∅ (Finset.disjoint_empty_right I) (by simpa using hI) (.nonneg p.1 p.2)
    rw [evalLiftedIneq_nonneg, hterm_empty_some] at h1; exact h1
  have hy_le_insert : ∀ (I : Finset (α × β)) (p : α × β), I.card ≤ k - 1 →
      y (insert p I) ≤ y I := fun I p hI ↦ by
    have h1 := hineq I ∅ (Finset.disjoint_empty_right I) (by simpa using hI) (.leOne p.1 p.2)
    rw [evalLiftedIneq_leOne, hterm_empty_none, hterm_empty_some] at h1; linarith
  have hy_le_one : ∀ K : Finset (α × β), K.card ≤ k → y K ≤ 1 := by
    intro K
    induction K using Finset.induction with
    | empty => intro _; rw [hy0]
    | insert p S hp ih =>
      intro hcard
      rw [Finset.card_insert_of_notMem hp] at hcard
      have hS : S.card ≤ k - 1 := by omega
      exact (hy_le_insert S p hS).trans (ih (by omega))
  have hy_nonneg : ∀ K : Finset (α × β), 1 ≤ K.card → K.card ≤ k → 0 ≤ y K := by
    intro K hK1 hKk
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
    have hcard : (K.erase p).card ≤ k - 1 := by
      rw [Finset.card_erase_of_mem hp]; omega
    have h1 := hy_nonneg_insert (K.erase p) p hcard
    rwa [Finset.insert_erase hp] at h1
  -- One-step sum identity: for `|I| ≤ k - 1`, `∑ b : β, y (insert (a, b) I) = y I`.
  have hsum_step : ∀ (I : Finset (α × β)) (a : α), I.card ≤ k - 1 →
      ∑ b : β, y (insert (a, b) I) = y I := by
    intro I a hI
    have hge := hineq I ∅ (Finset.disjoint_empty_right I) (by simpa using hI) (.sumGe a)
    have hle := hineq I ∅ (Finset.disjoint_empty_right I) (by simpa using hI) (.sumLe a)
    rw [evalLiftedIneq_sumGe, hterm_empty_none] at hge
    rw [evalLiftedIneq_sumLe, hterm_empty_none] at hle
    simp only [hterm_empty_some] at hge hle
    linarith
  -- General marginal consistency on assignGraph for ANY `U ⊆ V` with `V.card ≤ k`!
  have hmarg : ∀ (n : ℕ) (U V : Finset α) (hUV : U ⊆ V), V.card ≤ k → (V \ U).card = n →
      ∀ f : ↥U → β, y (assignGraph U f) =
        ∑ g ∈ (Finset.univ : Finset (↥V → β)).filter (fun g ↦ ∀ u : ↥U, g ⟨u.1, hUV u.2⟩ = f u),
          y (assignGraph V g) := by
    intro n
    induction n with
    | zero =>
      intro U V hUV _ hdiff f
      have hEq : V = U := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.card_eq_zero.1 hdiff)) hUV
      subst hEq
      rw [Finset.sum_eq_single f]
      · intro g hg hne
        exfalso; apply hne; funext u; exact (Finset.mem_filter.1 hg).2 u
      · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ f, fun _ ↦ rfl⟩)).elim
    | succ n ih =>
      intro U V hUV hVk hdiff f
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (V \ U).card)
      have haV : a ∈ V := (Finset.mem_sdiff.1 ha).1
      have haU : a ∉ U := (Finset.mem_sdiff.1 ha).2
      have hU_lt : U.card ≤ k - 1 := by
        have : U.card + 1 ≤ V.card := by
          rw [← Finset.card_insert_of_notMem haU]
          exact Finset.card_le_card (Finset.insert_subset haV hUV)
        omega
      let U' := insert a U
      have hU'V : U' ⊆ V := Finset.insert_subset haV hUV
      have hdiff' : (V \ U').card = n := by
        have h1 : V \ U' = (V \ U).erase a := by ext x; simp [U']; tauto
        rw [h1, Finset.card_erase_of_mem ha, hdiff]; omega
      rw [← hsum_step (assignGraph U f) a (by rw [card_assignGraph]; exact hU_lt)]
      -- For each `b : β`, define the unique extension `fExt b : ↥U' → β` of `f` by `a ↦ b`.
      let fExt : β → (↥U' → β) := fun b ⟨x, hx⟩ ↦
        if h : x ∈ U then f ⟨x, h⟩ else b
      have hgr_ext : ∀ b : β, assignGraph U' (fExt b) = insert (a, b) (assignGraph U f) := by
        intro b; ext ⟨x, y'⟩
        simp only [mem_assignGraph, Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, hy'⟩
          by_cases hU : x ∈ U
          · right; exact ⟨hU, by simpa [fExt, hU] using hy'⟩
          · left
            have hxa : x = a := by
              rcases Finset.mem_insert.1 hx with rfl | h
              · rfl
              · exact (hU h).elim
            exact ⟨hxa, by simpa [fExt, hU] using hy'.symm⟩
        · rintro (⟨hxa, hyb⟩ | ⟨hxU, hy'⟩)
          · subst hxa; subst hyb
            refine ⟨Finset.mem_insert_self x U, ?_⟩
            simp [fExt, haU]
          · refine ⟨Finset.mem_insert_of_mem hxU, ?_⟩
            simp [fExt, hxU, hy']
      have hstep : ∑ b : β, y (insert (a, b) (assignGraph U f)) =
          ∑ b : β, ∑ g ∈ (Finset.univ : Finset (↥V → β)).filter
            (fun g ↦ ∀ u : ↥U', g ⟨u.1, hU'V u.2⟩ = fExt b u), y (assignGraph V g) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hgr_ext b]
        exact ih U' V hU'V hVk hdiff' (fExt b)
      rw [hstep]
      -- Partition `g` extending `f` by `g ⟨a, haV⟩ = b`!
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun g : ↥V → β ↦ g ⟨a, haV⟩)
        (t := (Finset.univ : Finset β))
        (fun _ _ ↦ Finset.mem_univ _) (fun g ↦ y (assignGraph V g))]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun u ↦ ?_, ?_⟩
        · have := h ⟨u.1, Finset.mem_insert_of_mem u.2⟩
          simpa [fExt, u.2] using this
        · have := h ⟨a, Finset.mem_insert_self a U⟩
          simpa [fExt, haU] using this
      · rintro ⟨hU, ha_eq⟩ ⟨x, hx⟩
        by_cases hxU : x ∈ U
        · simp only [fExt, hxU, dite_true]; exact hU ⟨x, hxU⟩
        · have hxa : x = a := (Finset.mem_insert.1 hx).resolve_right hxU
          subst hxa; simp only [fExt, haU, dite_false]; exact ha_eq
  have hcon_card : ∀ c : Constraint A, (constraintVars c).card ≤ k := fun c ↦
    (card_constraintVars_le c).trans (har c.rel)
  refine isSAFeasible_iff.2 ⟨{
    pVar := fun V _ _ f ↦ y (assignGraph V f)
    pCon := fun c f ↦ y (assignGraph (constraintVars c) f)
    pVar_nonneg := fun V h1 hVk f ↦ hy_nonneg _ (by rw [card_assignGraph]; exact h1)
      (by rw [card_assignGraph]; exact hVk)
    pVar_le_one := fun V _ hVk f ↦ hy_le_one _ (by rw [card_assignGraph]; exact hVk)
    pCon_nonneg := fun c f ↦ hy_nonneg _
      (by rw [card_assignGraph]; exact Finset.card_pos.2 (constraintVars_nonempty c))
      (by rw [card_assignGraph]; exact hcon_card c)
    pCon_le_one := fun c f ↦ hy_le_one _ (by rw [card_assignGraph]; exact hcon_card c)
    sa1 := fun V _ hVk ↦ by
      let f0 : ↥(∅ : Finset α) → β := fun u ↦ (Finset.notMem_empty u.1 u.2).elim
      have h0 := hmarg (V \ ∅).card ∅ V (Finset.empty_subset V) hVk rfl f0
      have hgr0 : assignGraph (∅ : Finset α) f0 = ∅ := by
        ext p; simp [mem_assignGraph]
      rw [hgr0, hy0] at h0
      rw [h0]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext g; simp
    sa2 := fun U V _ hVk hUV f ↦ hmarg (V \ U).card U V hUV hVk rfl f
    sa3 := fun c U _ _ hUc f ↦ hmarg (constraintVars c \ U).card U (constraintVars c) hUc
      (hcon_card c) rfl f
    sa4 := fun c f hbad ↦ by
      obtain ⟨a₀, ha₀⟩ := constraintVars_nonempty c
      let K := assignGraph (constraintVars c) f
      let p₀ : α × β := (a₀, f ⟨a₀, ha₀⟩)
      have hp₀ : p₀ ∈ K := (mem_assignGraph _ _ _).2 ⟨ha₀, rfl⟩
      let I := K.erase p₀
      have hI_card : I.card ≤ k - 1 := by
        rw [Finset.card_erase_of_mem hp₀, card_assignGraph]
        have := hcon_card c
        omega
      have hf_ineq := hineq I ∅ (Finset.disjoint_empty_right I) (by simpa using hI_card)
        (.forbid c f hbad)
      rw [evalLiftedIneq_forbid, hterm_empty_none] at hf_ineq
      simp only [hterm_empty_some] at hf_ineq
      have hsum_eval : ∑ a : ↥(constraintVars c), y (insert (a.1, f a) I) =
          ((constraintVars c).card - 1 : ℝ) * y I + y K := by
        let u₀ : ↥(constraintVars c) := ⟨a₀, ha₀⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
        have h0 : insert (u₀.1, f u₀) I = K := Finset.insert_erase hp₀
        have hrest : ∑ a ∈ Finset.univ.erase u₀, y (insert (a.1, f a) I) =
            ((constraintVars c).card - 1 : ℝ) * y I := by
          have hterm : ∀ a ∈ Finset.univ.erase u₀, y (insert (a.1, f a) I) = y I := by
            intro a ha
            have hne : a ≠ u₀ := (Finset.mem_erase.1 ha).1
            have hmemI : (a.1, f a) ∈ I := Finset.mem_erase.2
              ⟨fun h ↦ hne (Subtype.ext (congrArg Prod.fst h)),
               (mem_assignGraph _ _ _).2 ⟨a.2, rfl⟩⟩
            rw [Finset.insert_eq_of_mem hmemI]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul]
          have hpos : 1 ≤ (constraintVars c).card := Finset.card_pos.2 ⟨a₀, ha₀⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
        rw [h0, hrest, add_comm]
      rw [hsum_eval] at hf_ineq
      have hnonneg : 0 ≤ y K := hy_nonneg K
        (by rw [card_assignGraph]; exact Finset.card_pos.2 ⟨a₀, ha₀⟩)
        (by rw [card_assignGraph]; exact hcon_card c)
      linarith
  }⟩

/-- **Lemma 11 (Part 2)** (Butti–Dalmau, MFCS 2021, Appendix A): for `k ≥ 1` and a nonempty
finite signature `σ` of maximum arity `r = σ.maxArity`, feasibility of `SA^{k + r - 1}(A, B)`
implies nonemptiness of the strict `k`-th Sherali-Adams polytope `P^k(A, B)`. -/
theorem lemma_11_part2 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hσ : Nonempty σ.Rel) (hk : 1 ≤ k) {A : RelStructure σ α} {B : RelStructure σ β}
    (hSA : IsSAFeasible (k + σ.maxArity - 1) A B) :
    ∃ x : α × β → ℝ, MemSheraliAdamsPolytope k A B x := by
  classical
  rcases isSAFeasible_iff.1 hSA with ⟨sol⟩
  have hr_pos : 1 ≤ σ.maxArity := σ.maxArity_pos hσ
  let Kmax := k + σ.maxArity - 1
  -- Define `y K`: `1` if `K = ∅`; `sol.pVar (K.image Prod.fst) _ _ f` if `K` is a nonempty
  -- functional set of size `≤ Kmax`; `0` otherwise.
  let IsFunc : Finset (α × β) → Prop :=
    fun K ↦ ∀ p₁ ∈ K, ∀ p₂ ∈ K, p₁.1 = p₂.1 → p₁.2 = p₂.2
  let y : Finset (α × β) → ℝ := fun K ↦
    if hE : K = ∅ then 1
    else if hF : IsFunc K ∧ K.card ≤ Kmax then
      let U := K.image Prod.fst
      have hU1 : 1 ≤ U.card := Finset.card_pos.2 ((Finset.nonempty_iff_ne_empty.2 hE).image _)
      have hUk : U.card ≤ Kmax := Finset.card_image_le.trans hF.2
      let f : ↥U → β := fun u ↦ (Finset.mem_image.1 u.2).choose.2
      sol.pVar U hU1 hUk f
    else 0
  have hy_empty : y ∅ = 1 := by simp [y]
  -- Integral indicator `yg V g K`: `1` if `K ⊆ graph(g)`, else `0`.
  let xg : ∀ (V : Finset α), (↥V → β) → α × β → ℝ := fun V g p ↦
    if h : p.1 ∈ V then if g ⟨p.1, h⟩ = p.2 then 1 else 0 else 0
  let yg : ∀ (V : Finset α), (↥V → β) → Finset (α × β) → ℝ := fun V g K ↦
    if ∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 then 1 else 0
  have hyg_union : ∀ (V : Finset α) (g : ↥V → β) (K₁ K₂ : Finset (α × β)),
      yg V g (K₁ ∪ K₂) = yg V g K₁ * yg V g K₂ := by
    intro V g K₁ K₂
    dsimp only [yg]
    by_cases h1 : ∀ p ∈ K₁, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 <;>
      by_cases h2 : ∀ p ∈ K₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2
    · have h12 : ∀ p ∈ K₁ ∪ K₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := fun p hp ↦ by
        rcases Finset.mem_union.1 hp with hp1 | hp2
        · exact h1 p hp1
        · exact h2 p hp2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h12), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2), mul_one]
    · have h12 : ¬∀ p ∈ K₁ ∪ K₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := fun h ↦
        h2 fun p hp ↦ h p (Finset.mem_union_right K₁ hp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h12), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · have h12 : ¬∀ p ∈ K₁ ∪ K₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := fun h ↦
        h1 fun p hp ↦ h p (Finset.mem_union_left K₂ hp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h12),
        ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        zero_mul]
    · have h12 : ¬∀ p ∈ K₁ ∪ K₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := fun h ↦
        h1 fun p hp ↦ h p (Finset.mem_union_left K₂ hp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h12),
        ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        mul_zero]
  have hyg_insert : ∀ (V : Finset α) (g : ↥V → β) (p : α × β) (K : Finset (α × β)),
      yg V g (insert p K) = xg V g p * yg V g K := by
    intro V g p K
    rw [← Finset.singleton_union, hyg_union]
    congr 1
    dsimp only [yg, xg]
    by_cases hp : p.1 ∈ V
    · rw [dite_eq_left hp]
      by_cases hg : g ⟨p.1, hp⟩ = p.2
      · have hall : ∀ q ∈ ({p} : Finset (α × β)), ∃ h : q.1 ∈ V, g ⟨q.1, h⟩ = q.2 := by
          intro q hq; rw [Finset.mem_singleton.1 hq]; exact ⟨hp, hg⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hg)]
      · have hno : ¬∀ q ∈ ({p} : Finset (α × β)), ∃ h : q.1 ∈ V, g ⟨q.1, h⟩ = q.2 := by
          intro h; rcases h p (Finset.mem_singleton_self p) with ⟨_, h'⟩; exact hg h'
        rw [ite_eq_right_of_eq_false _ _ (eq_false hno), ite_eq_right_of_eq_false _ _ (eq_false hg)]
    · rw [dite_eq_right hp]
      have hno : ¬∀ q ∈ ({p} : Finset (α × β)), ∃ h : q.1 ∈ V, g ⟨q.1, h⟩ = q.2 := by
        intro h; rcases h p (Finset.mem_singleton_self p) with ⟨hp', _⟩; exact hp hp'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
  have hyg_prod : ∀ (V : Finset α) (g : ↥V → β) (S : Finset (α × β)),
      yg V g S = ∏ p ∈ S, xg V g p := by
    intro V g S
    induction S using Finset.induction with
    | empty => simp [yg]
    | insert p S hp ih =>
      rw [hyg_insert, Finset.prod_insert hp, ih]
  have heval_yg_none : ∀ (V : Finset α) (g : ↥V → β) (I J : Finset (α × β)),
      evalLiftTerm (yg V g) I J none = yg V g I * ∏ p ∈ J, (1 - xg V g p) := by
    intro V g I J
    rw [evalLiftTerm_none]
    have h1 : ∀ S ∈ J.powerset, (-1 : ℝ) ^ S.card * yg V g (I ∪ S) =
        yg V g I * ∏ p ∈ S, (-xg V g p) := fun S _ ↦ by
      rw [hyg_union, hyg_prod V g S, Finset.prod_neg]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    have h2 : ∏ p ∈ J, (1 - xg V g p) = ∏ p ∈ J, (-xg V g p + 1) :=
      Finset.prod_congr rfl fun p _ ↦ by ring
    rw [h2, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ by simp
  have heval_yg_some : ∀ (V : Finset α) (g : ↥V → β) (I J : Finset (α × β)) (q : α × β),
      evalLiftTerm (yg V g) I J (some q) = xg V g q * evalLiftTerm (yg V g) I J none := by
    intro V g I J q
    rw [evalLiftTerm_some, evalLiftTerm_none, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [hyg_insert]; ring
  -- Convex combination identity: for `1 ≤ |V| ≤ Kmax` and `K.image Prod.fst ⊆ V`,
  -- `y K = ∑ g : ↥V → β, sol.pVar V h1 hle g * yg V g K`.
  have hconv : ∀ (V : Finset α) (hV1 : 1 ≤ V.card) (hVk : V.card ≤ Kmax)
      (K : Finset (α × β)), (∀ p ∈ K, p.1 ∈ V) →
      y K = ∑ g : ↥V → β, sol.pVar V hV1 hVk g * yg V g K := by
    intro V hV1 hVk K hKV
    by_cases hE : K = ∅
    · subst hE
      rw [hy_empty]
      simp only [yg, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ite_true, mul_one]
      exact (sol.sa1 V hV1 hVk).symm
    · by_cases hFunc : IsFunc K
      · have hKcard : K.card ≤ Kmax := by
          have hinj : Set.InjOn Prod.fst (K : Set (α × β)) := fun p₁ hp₁ p₂ hp₂ h1 ↦
            Prod.ext h1 (hFunc p₁ hp₁ p₂ hp₂ h1)
          calc K.card = (K.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ V.card := Finset.card_le_card fun a ha ↦ by
                rcases Finset.mem_image.1 ha with ⟨p, hp, rfl⟩; exact hKV p hp
            _ ≤ Kmax := hVk
        have hF : IsFunc K ∧ K.card ≤ Kmax := ⟨hFunc, hKcard⟩
        dsimp only [y]
        rw [dite_eq_right hE, dite_eq_left hF]
        let U := K.image Prod.fst
        have hUV : U ⊆ V := fun a ha ↦ by
          rcases Finset.mem_image.1 ha with ⟨p, hp, rfl⟩; exact hKV p hp
        have hU1 : 1 ≤ U.card := Finset.card_pos.2 ((Finset.nonempty_iff_ne_empty.2 hE).image _)
        let f : ↥U → β := fun u ↦ (Finset.mem_image.1 u.2).choose.2
        have hf_mem : ∀ u : ↥U, (u.1, f u) ∈ K := fun u ↦ by
          have h1 := (Finset.mem_image.1 u.2).choose_spec
          have hp : (u.1, f u) = (Finset.mem_image.1 u.2).choose := Prod.ext h1.2.symm rfl
          rw [hp]; exact h1.1
        rw [sol.sa2 U V hU1 hVk hUV f, Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hiff : (∀ u : ↥U, g ⟨u.1, hUV u.2⟩ = f u) ↔
            (∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2) := by
          constructor
          · intro h p hp
            have hpU : p.1 ∈ U := Finset.mem_image.2 ⟨p, hp, rfl⟩
            refine ⟨hKV p hp, (h ⟨p.1, hpU⟩).trans ?_⟩
            exact hFunc _ (hf_mem ⟨p.1, hpU⟩) p hp rfl
          · intro h ⟨a, ha⟩
            rcases h (a, f ⟨a, ha⟩) (hf_mem ⟨a, ha⟩) with ⟨_, hg⟩
            exact hg
        dsimp only [yg]
        by_cases hcond : ∀ u : ↥U, g ⟨u.1, hUV u.2⟩ = f u
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
            ite_eq_left_of_eq_true _ _ (eq_true (hiff.1 hcond)), mul_one]
        · have hnot : ¬∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := fun h ↦ hcond (hiff.2 h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
            ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
      · have hnotF : ¬(IsFunc K ∧ K.card ≤ Kmax) := fun h ↦ hFunc h.1
        dsimp only [y]
        rw [dite_eq_right hE, dite_eq_right hnotF]
        symm
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        have hnotg : ¬∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := by
          intro h
          apply hFunc
          intro p₁ hp₁ p₂ hp₂ h1
          rcases h p₁ hp₁ with ⟨hV1', hg1⟩
          rcases h p₂ hp₂ with ⟨hV2', hg2⟩
          rw [← hg1, ← hg2]; congr 1; exact Subtype.ext h1
        dsimp only [yg]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnotg), mul_zero]
  -- Verify `MemSheraliAdamsLift k A B y`!
  refine ⟨fun p ↦ y {p}, memSheraliAdamsPolytope_iff.2
    ⟨y, memSheraliAdamsLift_iff.2 ⟨hy_empty, ?_⟩, fun _ ↦ rfl⟩⟩
  intro I J _ hIJ ineq
  -- Build variable set `V` of size `1 ≤ |V| ≤ Kmax` covering `I ∪ J` and `ineq`.
  let VIJ : Finset α := (I ∪ J).image Prod.fst
  let Vineq : Finset α :=
    match ineq with
    | .nonneg a _ => {a}
    | .leOne a _ => {a}
    | .sumGe a => {a}
    | .sumLe a => {a}
    | .forbid c _ _ => constraintVars c
  let V : Finset α := VIJ ∪ Vineq
  have hVineq_ne : Vineq.Nonempty := by
    cases ineq with
    | nonneg a _ | leOne a _ | sumGe a | sumLe a => exact Finset.singleton_nonempty a
    | forbid c _ _ => exact constraintVars_nonempty c
  have hVineq_le : Vineq.card ≤ σ.maxArity := by
    cases ineq with
    | nonneg _ _ | leOne _ _ | sumGe _ | sumLe _ => dsimp only [Vineq]; simpa using hr_pos
    | forbid c _ _ => exact (card_constraintVars_le c).trans (σ.arity_le_maxArity c.rel)
  have hV1 : 1 ≤ V.card := Finset.card_pos.2 (hVineq_ne.mono Finset.subset_union_right)
  have hVk : V.card ≤ Kmax := by
    calc V.card ≤ VIJ.card + Vineq.card := Finset.card_union_le _ _
      _ ≤ (I ∪ J).card + σ.maxArity := Nat.add_le_add Finset.card_image_le hVineq_le
      _ ≤ (k - 1) + σ.maxArity := Nat.add_le_add_right hIJ _
      _ = Kmax := by dsimp only [Kmax]; omega
  -- Linearity of `evalLiftTerm` under `hconv`:
  have hterm_conv : ∀ v : Option (α × β), (∀ p, v = some p → p.1 ∈ V) →
      evalLiftTerm y I J v =
        ∑ g : ↥V → β, sol.pVar V hV1 hVk g * evalLiftTerm (yg V g) I J v := by
    intro v hv
    cases v with
    | none =>
      rw [evalLiftTerm_none]
      have h1 : ∀ S ∈ J.powerset, (-1 : ℝ) ^ S.card * y (I ∪ S) =
          ∑ g : ↥V → β, sol.pVar V hV1 hVk g * ((-1 : ℝ) ^ S.card * yg V g (I ∪ S)) := by
        intro S hS
        rw [hconv V hV1 hVk (I ∪ S) (fun p hp ↦ Finset.mem_union_left _ (Finset.mem_image.2
          ⟨p, by
            rcases Finset.mem_union.1 hp with hpI | hpS
            · exact Finset.mem_union_left J hpI
            · exact Finset.mem_union_right I (Finset.mem_powerset.1 hS hpS), rfl⟩)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [evalLiftTerm_none, Finset.mul_sum]
    | some q =>
      rw [evalLiftTerm_some]
      have hqV : q.1 ∈ V := hv q rfl
      have h1 : ∀ S ∈ J.powerset, (-1 : ℝ) ^ S.card * y (insert q (I ∪ S)) =
          ∑ g : ↥V → β, sol.pVar V hV1 hVk g * ((-1 : ℝ) ^ S.card * yg V g (insert q (I ∪ S))) := by
        intro S hS
        rw [hconv V hV1 hVk (insert q (I ∪ S)) (fun p hp ↦ by
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · exact hqV
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, by
              rcases Finset.mem_union.1 hp' with hpI | hpS
              · exact Finset.mem_union_left J hpI
              · exact Finset.mem_union_right I (Finset.mem_powerset.1 hS hpS), rfl⟩)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [evalLiftTerm_some, Finset.mul_sum]
  have hwt_nonneg : ∀ g : ↥V → β, 0 ≤ evalLiftTerm (yg V g) I J none := fun g ↦ by
    rw [heval_yg_none]
    refine mul_nonneg ?_ (Finset.prod_nonneg fun p _ ↦ ?_)
    · dsimp only [yg]; split_ifs <;> norm_num
    · dsimp only [xg]; split_ifs <;> norm_num
  -- Check each of the 5 inequality constructors!
  cases ineq with
  | nonneg a b =>
    have haV : a ∈ V := Finset.mem_union_right _ (Finset.mem_singleton_self a)
    rw [evalLiftedIneq_nonneg, hterm_conv (some (a, b)) (fun _ h ↦ by cases h; exact haV)]
    refine Finset.sum_nonneg fun g _ ↦ mul_nonneg (sol.pVar_nonneg V hV1 hVk g) ?_
    rw [heval_yg_some]
    refine mul_nonneg ?_ (hwt_nonneg g)
    dsimp only [xg]; split_ifs <;> norm_num
  | leOne a b =>
    have haV : a ∈ V := Finset.mem_union_right _ (Finset.mem_singleton_self a)
    rw [evalLiftedIneq_leOne, hterm_conv none (fun _ h ↦ by cases h),
      hterm_conv (some (a, b)) (fun _ h ↦ by cases h; exact haV), ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    rw [heval_yg_some]
    have hfac : sol.pVar V hV1 hVk g * evalLiftTerm (yg V g) I J none -
        sol.pVar V hV1 hVk g * (xg V g (a, b) * evalLiftTerm (yg V g) I J none) =
        sol.pVar V hV1 hVk g * ((1 - xg V g (a, b)) * evalLiftTerm (yg V g) I J none) := by ring
    rw [hfac]
    refine mul_nonneg (sol.pVar_nonneg V hV1 hVk g) (mul_nonneg ?_ (hwt_nonneg g))
    dsimp only [xg]; split_ifs <;> norm_num
  | sumGe a =>
    have haV : a ∈ V := Finset.mem_union_right _ (Finset.mem_singleton_self a)
    rw [evalLiftedIneq_sumGe, hterm_conv none (fun _ h ↦ by cases h)]
    have hsum : ∑ b : β, evalLiftTerm y I J (some (a, b)) =
        ∑ g : ↥V → β, sol.pVar V hV1 hVk g *
          ((∑ b : β, xg V g (a, b)) * evalLiftTerm (yg V g) I J none) := by
      have h1 : ∀ b : β, evalLiftTerm y I J (some (a, b)) =
          ∑ g : ↥V → β, sol.pVar V hV1 hVk g * (xg V g (a, b) * evalLiftTerm (yg V g) I J none) :=
        fun b ↦ by
          rw [hterm_conv (some (a, b)) (fun _ h ↦ by cases h; exact haV)]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [heval_yg_some]
      rw [Finset.sum_congr rfl (fun b _ ↦ h1 b), Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    have hxg_sum : ∑ b : β, xg V g (a, b) = 1 := by
      rw [Finset.sum_eq_single (g ⟨a, haV⟩)]
      · simp [xg, haV]
      · intro b _ hb; simp [xg, haV, Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hxg_sum, one_mul, sub_self]
  | sumLe a =>
    have haV : a ∈ V := Finset.mem_union_right _ (Finset.mem_singleton_self a)
    rw [evalLiftedIneq_sumLe, hterm_conv none (fun _ h ↦ by cases h)]
    have hsum : ∑ b : β, evalLiftTerm y I J (some (a, b)) =
        ∑ g : ↥V → β, sol.pVar V hV1 hVk g *
          ((∑ b : β, xg V g (a, b)) * evalLiftTerm (yg V g) I J none) := by
      have h1 : ∀ b : β, evalLiftTerm y I J (some (a, b)) =
          ∑ g : ↥V → β, sol.pVar V hV1 hVk g * (xg V g (a, b) * evalLiftTerm (yg V g) I J none) :=
        fun b ↦ by
          rw [hterm_conv (some (a, b)) (fun _ h ↦ by cases h; exact haV)]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [heval_yg_some]
      rw [Finset.sum_congr rfl (fun b _ ↦ h1 b), Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    have hxg_sum : ∑ b : β, xg V g (a, b) = 1 := by
      rw [Finset.sum_eq_single (g ⟨a, haV⟩)]
      · simp [xg, haV]
      · intro b _ hb; simp [xg, haV, Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hxg_sum, one_mul, sub_self]
  | forbid c f hbad =>
    have hcV : constraintVars c ⊆ V := Finset.subset_union_right
    rw [evalLiftedIneq_forbid, hterm_conv none (fun _ h ↦ by cases h), Finset.mul_sum]
    have hsum : ∑ a : ↥(constraintVars c), evalLiftTerm y I J (some (a.1, f a)) =
        ∑ g : ↥V → β, sol.pVar V hV1 hVk g *
          ((∑ a : ↥(constraintVars c), xg V g (a.1, f a)) * evalLiftTerm (yg V g) I J none) := by
      have h1 : ∀ a : ↥(constraintVars c), evalLiftTerm y I J (some (a.1, f a)) =
          ∑ g : ↥V → β, sol.pVar V hV1 hVk g *
            (xg V g (a.1, f a) * evalLiftTerm (yg V g) I J none) := fun a ↦ by
        rw [hterm_conv (some (a.1, f a)) (fun _ h ↦ by cases h; exact hcV a.2)]
        exact Finset.sum_congr rfl fun g _ ↦ by rw [heval_yg_some]
      rw [Finset.sum_congr rfl (fun a _ ↦ h1 a), Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    by_cases hpos : sol.pVar V hV1 hVk g = 0
    · simp [hpos]
    · have hgt : 0 < sol.pVar V hV1 hVk g :=
        lt_of_le_of_ne (sol.pVar_nonneg V hV1 hVk g) (Ne.symm hpos)
      -- `g` cannot agree with `f` on `constraintVars c`, as `sol.sa4` forces weight `0`.
      have hnotall : ¬∀ a : ↥(constraintVars c), g ⟨a.1, hcV a.2⟩ = f a := by
        intro hall
        have hc1 : 1 ≤ (constraintVars c).card := Finset.card_pos.2 (constraintVars_nonempty c)
        have hck : (constraintVars c).card ≤ Kmax :=
          (Finset.card_le_card hcV).trans hVk
        have h1 : sol.pVar (constraintVars c) hc1 hck f = sol.pCon c f := by
          rw [sol.sa3 c (constraintVars c) hc1 hck (Finset.Subset.refl _) f]
          rw [Finset.sum_eq_single f]
          · intro g' hg' hne; exfalso; apply hne; funext u; exact (Finset.mem_filter.1 hg').2 u
          · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ f, fun _ ↦ rfl⟩)).elim
        have h2 : sol.pVar (constraintVars c) hc1 hck f = 0 := h1.trans (sol.sa4 c f hbad)
        have h3 := sol.sa2 (constraintVars c) V hc1 hVk hcV f
        rw [h2] at h3
        have hle : sol.pVar V hV1 hVk g ≤
            ∑ g' ∈ (Finset.univ : Finset (↥V → β)).filter
              (fun g' ↦ ∀ u : ↥(constraintVars c), g' ⟨u.1, hcV u.2⟩ = f u),
              sol.pVar V hV1 hVk g' :=
          Finset.single_le_sum (fun g' _ ↦ sol.pVar_nonneg V hV1 hVk g')
            (Finset.mem_filter.2 ⟨Finset.mem_univ g, hall⟩)
        linarith
      push Not at hnotall
      rcases hnotall with ⟨a₀, ha₀⟩
      have hsum_le : ∑ a : ↥(constraintVars c), xg V g (a.1, f a) ≤
          ((constraintVars c).card - 1 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have hzero : xg V g (a₀.1, f a₀) = 0 := by simp [xg, hcV a₀.2, ha₀]
        rw [hzero, zero_add]
        calc ∑ a ∈ Finset.univ.erase a₀, xg V g (a.1, f a)
            ≤ ∑ _a ∈ Finset.univ.erase a₀, (1 : ℝ) :=
              Finset.sum_le_sum fun a _ ↦ by dsimp only [xg]; split_ifs <;> norm_num
          _ = ((constraintVars c).card - 1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
                Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
              have hpos_c : 1 ≤ (constraintVars c).card :=
                Finset.card_pos.2 (constraintVars_nonempty c)
              rw [Nat.cast_sub hpos_c, Nat.cast_one]
      have hfac : ((constraintVars c).card - 1 : ℝ) *
          (sol.pVar V hV1 hVk g * evalLiftTerm (yg V g) I J none) -
          sol.pVar V hV1 hVk g *
            ((∑ a : ↥(constraintVars c), xg V g (a.1, f a)) * evalLiftTerm (yg V g) I J none) =
          sol.pVar V hV1 hVk g *
            ((((constraintVars c).card - 1 : ℝ) -
              ∑ a : ↥(constraintVars c), xg V g (a.1, f a)) *
              evalLiftTerm (yg V g) I J none) := by ring
      rw [hfac]
      exact mul_nonneg (le_of_lt hgt) (mul_nonneg (by linarith) (hwt_nonneg g))

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- The 6-cycle graph `C₆` on `Fin 6`. -/
def cycle6Graph : RelStructure graphSignature (Fin 6) where
  rel _ := Finset.univ.filter fun t : Fin 2 → Fin 6 ↦
    (t 0).1 + 1 = (t 1).1 ∨ (t 1).1 + 1 = (t 0).1 ∨
    ((t 0).1 = 5 ∧ (t 1).1 = 0) ∨ ((t 0).1 = 0 ∧ (t 1).1 = 5)

/-- The disjoint union of two triangles `K₃ ⊔ K₃` on `Fin 6` (`{0, 1, 2}` and `{3, 4, 5}`). -/
def twoTrianglesGraph : RelStructure graphSignature (Fin 6) where
  rel _ := Finset.univ.filter fun t : Fin 2 → Fin 6 ↦
    t 0 ≠ t 1 ∧ (((t 0).1 < 3 ∧ (t 1).1 < 3) ∨ (3 ≤ (t 0).1 ∧ 3 ≤ (t 1).1))

/-- The complete graph `K₂` on `Fin 2`. -/
def complete2Graph : RelStructure graphSignature (Fin 2) where
  rel _ := Finset.univ.filter fun t : Fin 2 → Fin 2 ↦ t 0 ≠ t 1

/-- Joint intended-domain witness exercising Theorem 2 (graph case), Theorem 5, and Lemma 10:
`C₆` and `K₃ ⊔ K₃` are non-isomorphic undirected graphs that are fractionally isomorphic
(`C₆ ≡₁ K₃ ⊔ K₃`); moreover `C₆ → K₂` and `SA¹(K₃ ⊔ K₃, K₂)` is feasible while `K₃ ⊔ K₃ ↛ K₂`,
witnessing that `CSP(K₂)` is not closed under `≡₁` and `K₂` does not admit symmetric polymorphisms
of all arities. -/
theorem witness_c6_k3k3_k2 :
    IsGraphStructure cycle6Graph ∧
    IsGraphStructure twoTrianglesGraph ∧
    IsGraphStructure complete2Graph ∧
    FracIso cycle6Graph twoTrianglesGraph ∧
    ¬Nonempty (RelIso cycle6Graph twoTrianglesGraph) ∧
    IsHomomorphic cycle6Graph complete2Graph ∧
    ¬IsHomomorphic twoTrianglesGraph complete2Graph ∧
    IsSAFeasible 1 twoTrianglesGraph complete2Graph ∧
    ¬(∀ m : ℕ, 1 ≤ m → ∃ f : (Fin m → Fin 2) → Fin 2,
      IsSymmetricPolymorphism complete2Graph m f) := by
  have hC6 : IsGraphStructure cycle6Graph := by
    rw [isGraphStructure_iff]
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · simp only [cycle6Graph, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
      omega
    · simp only [cycle6Graph, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      omega
  have hT : IsGraphStructure twoTrianglesGraph := by
    rw [isGraphStructure_iff]
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · simp only [twoTrianglesGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
      exact ⟨h.1.symm, by omega⟩
    · simp only [twoTrianglesGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h.1 rfl
  have hK2 : IsGraphStructure complete2Graph := by
    rw [isGraphStructure_iff]
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · simp only [complete2Graph, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
      exact h.symm
    · simp only [complete2Graph, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h rfl
  have hFI : FracIso cycle6Graph twoTrianglesGraph := by
    rw [fracIso_iff_exists_doublyStochastic_adjMatrix hC6 hT]
    let X : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 6
    refine ⟨X, ?_, ?_⟩
    · rw [isDoublyStochastic_iff, isLeftStochastic_iff, isRightStochastic_iff]
      refine ⟨⟨fun _ _ ↦ by norm_num [X], fun _ ↦ by simp [X]⟩,
        ⟨fun _ _ ↦ by norm_num [X], fun _ ↦ by simp [X]⟩⟩
    · ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hdegC6 : ∀ v : Fin 6, ∑ u : Fin 6, adjMatrix cycle6Graph u v = 2 := by
        intro v
        have hval : ∀ u : Fin 6, adjMatrix cycle6Graph u v =
            if (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 5 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 5))
            then 1 else 0 := fun u ↦ by
          by_cases h : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 5 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 5)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
            exact adjMatrix_apply_of_mem (A := cycle6Graph)
              (Finset.mem_filter.2 ⟨Finset.mem_univ ![u, v], by
                simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h⟩)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
            exact adjMatrix_apply_of_not_mem (A := cycle6Graph) (fun hm ↦ h (by
              simpa [cycle6Graph, Matrix.cons_val_zero, Matrix.cons_val_one] using
                (Finset.mem_filter.1 hm).2))
        simp only [hval]
        fin_cases v <;> (rw [Fin.sum_univ_six]; norm_num)
      have hdegT : ∀ u : Fin 6, ∑ v : Fin 6, adjMatrix twoTrianglesGraph u v = 2 := by
        intro u
        have hval : ∀ v : Fin 6, adjMatrix twoTrianglesGraph u v =
            if (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))) then 1 else 0 := fun v ↦ by
          by_cases h : u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
            exact adjMatrix_apply_of_mem (A := twoTrianglesGraph)
              (Finset.mem_filter.2 ⟨Finset.mem_univ ![u, v], by
                simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h⟩)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
            exact adjMatrix_apply_of_not_mem (A := twoTrianglesGraph) (fun hm ↦ h (by
              simpa [twoTrianglesGraph, Matrix.cons_val_zero, Matrix.cons_val_one] using
                (Finset.mem_filter.1 hm).2))
        simp only [hval]
        fin_cases u <;> (rw [Fin.sum_univ_six]; norm_num)
      calc ∑ u : Fin 6, X i u * adjMatrix cycle6Graph u j
          = ((1 : ℝ) / 6) * ∑ u : Fin 6, adjMatrix cycle6Graph u j := by simp [X, Finset.mul_sum]
        _ = ((1 : ℝ) / 6) * 2 := by rw [hdegC6 j]
        _ = (∑ v : Fin 6, adjMatrix twoTrianglesGraph i v) * ((1 : ℝ) / 6) := by rw [hdegT i]; ring
        _ = ∑ v : Fin 6, adjMatrix twoTrianglesGraph i v * X v j := by simp [X, Finset.sum_mul]
  have hnotIso : ¬Nonempty (RelIso cycle6Graph twoTrianglesGraph) := by
    rintro ⟨e⟩
    let g := e.symm.toRelHom.toFun
    have hpull : ∀ u v : Fin 6, ![u, v] ∈ twoTrianglesGraph.rel () →
        ![g u, g v] ∈ cycle6Graph.rel () := fun u v huv ↦ by
      have h := e.symm.toRelHom.map_rel huv
      have heq : (g ∘ ![u, v]) = ![g u, g v] := funext fun i ↦ by fin_cases i <;> rfl
      rwa [heq] at h
    have hab := hpull 0 1 (by simp [twoTrianglesGraph])
    have hbc := hpull 1 2 (by simp [twoTrianglesGraph])
    have hca := hpull 2 0 (by simp [twoTrianglesGraph])
    simp only [cycle6Graph, Finset.mem_filter, Finset.mem_univ, true_and,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hab hbc hca
    omega
  have hC6_K2 : IsHomomorphic cycle6Graph complete2Graph := isHomomorphic_iff.2 ⟨{
    toFun := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩
    map_rel := fun {R} {t} ht ↦ by
      cases R
      simp only [cycle6Graph, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [complete2Graph, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval; omega
  }⟩
  have hT_not_K2 : ¬IsHomomorphic twoTrianglesGraph complete2Graph := by
    intro hhom
    rcases isHomomorphic_iff.1 hhom with ⟨f⟩
    have hne : ∀ u v : Fin 6, ![u, v] ∈ twoTrianglesGraph.rel () → (f.toFun u).1 ≠ (f.toFun v).1 :=
      fun u v huv hval ↦ by
        have := f.map_rel (R := ()) (t := ![u, v]) huv
        exact (by simpa [complete2Graph] using this : f.toFun u ≠ f.toFun v) (Fin.ext hval)
    have ne01 := hne 0 1 (by simp [twoTrianglesGraph])
    have ne12 := hne 1 2 (by simp [twoTrianglesGraph])
    have ne20 := hne 2 0 (by simp [twoTrianglesGraph])
    have h0 := (f.toFun 0).2; have h1 := (f.toFun 1).2; have h2 := (f.toFun 2).2
    omega
  have hSA_T_K2 : IsSAFeasible 1 twoTrianglesGraph complete2Graph := by
    have h3 : HasThreeStepFracHom twoTrianglesGraph complete2Graph :=
      (hasThreeStepFracHom_iff (σ := graphSignature)).2
        ⟨6, 6, twoTrianglesGraph, cycle6Graph, IsHomomorphic.refl twoTrianglesGraph,
          FracIso.symm hFI, hC6_K2⟩
    exact ((theorem_5 twoTrianglesGraph complete2Graph).out 1 4).2 h3
  have hnotSym : ¬(∀ m : ℕ, 1 ≤ m → ∃ f : (Fin m → Fin 2) → Fin 2,
      IsSymmetricPolymorphism complete2Graph m f) := by
    intro hsym
    have hclosed := ((lemma_10 complete2Graph).out 4 1).1 hsym
    exact hT_not_K2 ((hclosed 6 6 cycle6Graph twoTrianglesGraph hFI).1 hC6_K2)
  exact ⟨hC6, hT, hK2, hFI, hnotIso, hC6_K2, hT_not_K2, hSA_T_K2, hnotSym⟩

/-- The directed order structure `(Fin 2, ≤)` over `graphSignature`. -/
def order2Struct : RelStructure graphSignature (Fin 2) where
  rel _ := Finset.univ.filter fun t : Fin 2 → Fin 2 ↦ (t 0).1 ≤ (t 1).1

/-- Joint intended-domain positive witness for Lemma 10: `(Fin 2, ≤)` admits the `m`-ary minimum
symmetric polymorphism for every `m ≥ 1`, hence `CSP(Fin 2, ≤)` is closed under `≡₁`, decided by
`SA¹`, and decided by `BLP`. -/
theorem witness_order_symmetric_polymorphism :
    (∀ m : ℕ, 1 ≤ m → ∃ f : (Fin m → Fin 2) → Fin 2,
      IsSymmetricPolymorphism order2Struct m f) ∧
    (∀ (N : ℕ) (A : RelStructure graphSignature (Fin N)),
      IsSAFeasible 1 A order2Struct ↔ IsHomomorphic A order2Struct) ∧
    (∀ (N : ℕ) (A : RelStructure graphSignature (Fin N)),
      IsBLPFeasible A order2Struct ↔ IsHomomorphic A order2Struct) := by
  classical
  have hsym : ∀ m : ℕ, 1 ≤ m → ∃ f : (Fin m → Fin 2) → Fin 2,
      IsSymmetricPolymorphism order2Struct m f := by
    intro m _
    refine ⟨fun x ↦ if ∃ i : Fin m, x i = 0 then 0 else 1,
      isSymmetricPolymorphism_iff.2 ⟨?_, ?_⟩⟩
    · intro τ x
      have hiff : (∃ i : Fin m, x (τ i) = 0) ↔ (∃ i : Fin m, x i = 0) :=
        ⟨fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨τ.symm i, by simpa using hi⟩⟩
      simp only [Function.comp_apply, hiff]
    · intro R t ht
      cases R
      simp only [order2Struct, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      by_cases h0 : ∃ i : Fin m, t i 0 = 0
      · simp only [h0, ite_true, Fin.val_zero]; omega
      · simp only [h0, ite_false]
        have h1 : ¬∃ i : Fin m, t i 1 = 0 := by
          rintro ⟨i, hi⟩
          have hle := ht i
          rw [hi, Fin.val_zero] at hle
          exact h0 ⟨i, Fin.ext (by omega)⟩
        simp only [h1, ite_false]; omega
  exact ⟨hsym, ((lemma_10 order2Struct).out 4 2).1 hsym, ((lemma_10 order2Struct).out 4 3).1 hsym⟩

end Papers.lipics_mfcs_2021_27
