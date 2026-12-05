module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interleaving of `SA^k` and the Lifted Sherali-Adams Polytope `P^k` (Appendix A)

Proves **Lemma `le:SAkrPk`** (`main.tex:589-619`) relating the combinatorial relaxation
`SA^k(A, B)` (`SAFeasible k A B`) to the lifted Sherali-Adams polytope `P^k_L(A, B)`
(`SAPolytopeNonempty k A B`):

1. `saPolytope_imp_saFeasible`: if `1 ≤ k`, every relation of `σ` has arity at most `k`, and
   `P^k(A, B) ≠ ∅`, then `SA^k(A, B)` is feasible.
2. `saFeasible_imp_saPolytope`: if `1 ≤ k`, `1 ≤ r`, every relation of `σ` has arity at most `r`,
   and `SA^{k+r-1}(A, B)` is feasible, then `P^k(A, B) ≠ ∅`.

## Main results

* `saPolytope_imp_saFeasible`: Lemma `le:SAkrPk`, part `(1)`.
* `saFeasible_imp_saPolytope`: Lemma `le:SAkrPk`, part `(2)`.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Graph-set helpers -/

private noncomputable def graphFinset {α : Type v} {β : Type w} (U : Finset α) (f : U → β) :
    Finset (α × β) := by
  classical
  exact Finset.univ.image fun u : U ↦ (u.1, f u)

private lemma mem_graphFinset_iff {α : Type v} {β : Type w} (U : Finset α) (f : U → β)
    (p : α × β) :
    p ∈ graphFinset U f ↔ ∃ h : p.1 ∈ U, f ⟨p.1, h⟩ = p.2 := by
  classical
  unfold graphFinset
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hp⟩
    have h1 : a = p.1 := congrArg Prod.fst hp
    have h2 : f ⟨a, ha⟩ = p.2 := congrArg Prod.snd hp
    subst h1
    exact ⟨ha, h2⟩
  · rintro ⟨h, hf⟩
    exact ⟨⟨p.1, h⟩, Prod.ext rfl hf⟩

private lemma card_graphFinset {α : Type v} {β : Type w} (U : Finset α) (f : U → β) :
    (graphFinset U f).card = U.card := by
  classical
  unfold graphFinset
  rw [Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ Subtype.ext (congrArg Prod.fst h)),
    Finset.card_univ, Fintype.card_coe]

private lemma graphFinset_empty {α : Type v} {β : Type w} (f : (∅ : Finset α) → β) :
    (graphFinset ∅ f : Set (α × β)) = ∅ := by
  ext p
  simp [mem_graphFinset_iff]

private lemma graphFinset_insert {α : Type v} {β : Type w} [DecidableEq α]
    (U : Finset α) (a₀ : α) (f : ↥(insert a₀ U) → β) :
    (graphFinset (insert a₀ U) f : Set (α × β)) =
      (graphFinset U (fun u ↦ f ⟨u.1, Finset.mem_insert_of_mem u.2⟩) : Set (α × β)) ∪
        {(a₀, f ⟨a₀, Finset.mem_insert_self a₀ U⟩)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, mem_graphFinset_iff,
    Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨ha | ha, hb⟩
    · right; subst ha; exact ⟨rfl, hb.symm⟩
    · left; exact ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inr ha, hb⟩
    · exact ⟨Or.inl rfl, rfl⟩

private lemma graphFinset_eq_imp {α : Type v} {β : Type w}
    {U₁ U₂ : Finset α} {f₁ : U₁ → β} {f₂ : U₂ → β}
    (h : (graphFinset U₁ f₁ : Set (α × β)) = (graphFinset U₂ f₂ : Set (α × β))) :
    ∃ hU : U₁ = U₂, ∀ (a : α) (ha : a ∈ U₁), f₁ ⟨a, ha⟩ = f₂ ⟨a, hU ▸ ha⟩ := by
  have hU : U₁ = U₂ := by
    ext a
    constructor
    · intro ha
      have hm : (a, f₁ ⟨a, ha⟩) ∈ (graphFinset U₂ f₂ : Set (α × β)) := by
        rw [← h]; exact (mem_graphFinset_iff U₁ f₁ _).2 ⟨ha, rfl⟩
      exact ((mem_graphFinset_iff U₂ f₂ _).1 hm).1
    · intro ha
      have hm : (a, f₂ ⟨a, ha⟩) ∈ (graphFinset U₁ f₁ : Set (α × β)) := by
        rw [h]; exact (mem_graphFinset_iff U₂ f₂ _).2 ⟨ha, rfl⟩
      exact ((mem_graphFinset_iff U₁ f₁ _).1 hm).1
  subst hU
  refine ⟨rfl, fun a ha ↦ ?_⟩
  have hm : (a, f₁ ⟨a, ha⟩) ∈ (graphFinset U₁ f₂ : Set (α × β)) := by
    rw [← h]; exact (mem_graphFinset_iff U₁ f₁ _).2 ⟨ha, rfl⟩
  exact (((mem_graphFinset_iff U₁ f₂ _).1 hm).2).symm

/-! ### Part (1): `P^k(A, B) ≠ ∅ → SA^k(A, B)` feasible (when `r ≤ k`) -/

/-- **Lemma `le:SAkrPk`, part `(1)`** (`main.tex:589-603`): if `k ≥ 1`, every relation in `σ` has
arity at most `k`, and the lifted Sherali-Adams polytope `P^k_L(A, B)` is nonempty, then
`SA^k(A, B)` is feasible. -/
theorem saPolytope_imp_saFeasible {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    {A : RelStruct σ α} {B : RelStruct σ β}
    (hP : SAPolytopeNonempty k A B) :
    SAFeasible k A B := by
  classical
  obtain ⟨sol⟩ := (saPolytopeNonempty_iff k A B).1 hP
  have hy_nonneg : ∀ (K : Finset (α × β)), K.card ≤ k → 0 ≤ sol.y (K : Set (α × β)) := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | ⟨⟨a, b⟩, hab⟩
    · simp [sol.y_empty]
    · let I := K.erase (a, b)
      have hIcard : I.card + (∅ : Finset (α × β)).card ≤ k - 1 := by
        rw [Finset.card_erase_of_mem hab, Finset.card_empty, add_zero]
        omega
      have hnn := sol.lift_nonneg I ∅ (Finset.disjoint_empty_right I) hIcard a b
      have hset : (I : Set (α × β)) ∪ (∅ : Finset (α × β)) ∪ {(a, b)} = (K : Set (α × β)) := by
        ext p
        simp only [I, Finset.coe_erase, Finset.coe_empty, Set.union_empty, Set.mem_union,
          Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2 ▸ hab),
          fun hp ↦ if hEq : p = (a, b) then Or.inr hEq else Or.inl ⟨hp, hEq⟩⟩
      simpa only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
        one_mul, hset] using hnn
  have hy_le_one : ∀ (n : ℕ) (K : Finset (α × β)), K.card = n → n ≤ k →
      sol.y (K : Set (α × β)) ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro K hK _
      have hKe : K = ∅ := Finset.card_eq_zero.1 hK
      subst hKe; simp [sol.y_empty]
    | succ m ih =>
      intro K hK hmk
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.1 (by omega : 0 < K.card)
      let I := K.erase (a, b)
      have hIeq : I.card = m := by rw [Finset.card_erase_of_mem hab, hK]; omega
      have hIcard : I.card + (∅ : Finset (α × β)).card ≤ k - 1 := by
        rw [hIeq, Finset.card_empty, add_zero]; omega
      have hle := sol.lift_le_one I ∅ (Finset.disjoint_empty_right I) hIcard a b
      have hset : (I : Set (α × β)) ∪ (∅ : Finset (α × β)) ∪ {(a, b)} = (K : Set (α × β)) := by
        ext p
        simp only [I, Finset.coe_erase, Finset.coe_empty, Set.union_empty, Set.mem_union,
          Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2 ▸ hab),
          fun hp ↦ if hEq : p = (a, b) then Or.inr hEq else Or.inl ⟨hp, hEq⟩⟩
      simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
        one_mul, Finset.coe_empty, Set.union_empty] at hle
      have hset' : (I : Set (α × β)) ∪ {(a, b)} = (K : Set (α × β)) := by
        simpa only [Finset.coe_empty, Set.union_empty] using hset
      rw [hset'] at hle
      have hI1 : sol.y (I : Set (α × β)) ≤ 1 := ih I hIeq (by omega)
      linarith
  -- Single-step marginal consistency
  have hstep : ∀ (U : Finset α) (a₀ : α), a₀ ∉ U → U.card ≤ k - 1 → ∀ f : U → β,
      sol.y (graphFinset U f : Set (α × β)) =
        ∑ g : ↥(insert a₀ U) → β,
          if ∀ u : U, g ⟨u.1, Finset.mem_insert_of_mem u.2⟩ = f u then
            sol.y (graphFinset (insert a₀ U) g : Set (α × β))
          else 0 := by
    intro U a₀ ha₀ hUk f
    let I := graphFinset U f
    have hIcard : I.card + (∅ : Finset (α × β)).card ≤ k - 1 := by
      rw [card_graphFinset, Finset.card_empty, add_zero]; exact hUk
    have heq := sol.lift_sum_eq_one I ∅ (Finset.disjoint_empty_right I) hIcard a₀
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      one_mul, Finset.coe_empty, Set.union_empty, sub_eq_zero] at heq
    rw [← heq]
    let extFun : β → (↥(insert a₀ U) → β) := fun b ⟨x, hx⟩ ↦
      if hxU : x ∈ U then f ⟨x, hxU⟩ else b
    have hext_inj : Function.Injective extFun := fun b₁ b₂ h ↦ by
      have h0 := congrFun h ⟨a₀, Finset.mem_insert_self a₀ U⟩
      simpa only [extFun, ha₀, ↓reduceDIte] using h0
    have hext_mem : ∀ b : β, ∀ u : U,
        extFun b ⟨u.1, Finset.mem_insert_of_mem u.2⟩ = f u := fun b u ↦ by
      simp only [extFun, u.2, ↓reduceDIte]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image extFun))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ hext_inj h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [eq_true (hext_mem b), ↓reduceIte]
      rw [graphFinset_insert]
      have hres : (fun u : U ↦ extFun b ⟨u.1, Finset.mem_insert_of_mem u.2⟩) = f :=
        funext (hext_mem b)
      have ha0val : extFun b ⟨a₀, Finset.mem_insert_self a₀ U⟩ = b := by
        simp only [extFun, ha₀, ↓reduceDIte]
      rw [hres, ha0val]
    · intro g _ hnot
      have hne : ¬ ∀ u : U, g ⟨u.1, Finset.mem_insert_of_mem u.2⟩ = f u := by
        intro hall
        apply hnot
        refine Finset.mem_image.2 ⟨g ⟨a₀, Finset.mem_insert_self a₀ U⟩, Finset.mem_univ _, ?_⟩
        ext ⟨x, hx⟩
        dsimp only [extFun]
        split_ifs with hxU
        · exact (hall ⟨x, hxU⟩).symm
        · have hxa : x = a₀ := (Finset.mem_insert.1 hx).resolve_right hxU
          subst hxa; rfl
      simp only [hne, ↓reduceIte]
  -- Multi-step marginal consistency for arbitrary `U ⊆ V` with `V.card ≤ k`
  have hmarg : ∀ (d : ℕ) (U V : Finset α) (hUV : U ⊆ V), (V \ U).card = d → V.card ≤ k →
      ∀ f : U → β,
        sol.y (graphFinset U f : Set (α × β)) =
          ∑ g : V → β,
            if ∀ u : U, g ⟨u.1, hUV u.2⟩ = f u then
              sol.y (graphFinset V g : Set (α × β))
            else 0 := by
    intro d
    induction d with
    | zero =>
      intro U V hUV hd _ f
      have hUVeq : U = V := Finset.Subset.antisymm hUV
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hd))
      subst hUVeq
      rw [Finset.sum_eq_single f]
      · simp
      · intro g _ hg
        have hne : ¬ ∀ u : U, g ⟨u.1, hUV u.2⟩ = f u := fun hall ↦ hg (funext fun u ↦ hall u)
        simp only [hne, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ f)).elim
    | succ d ih =>
      intro U V hUV hd hVk f
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < (V \ U).card)
      obtain ⟨ha₀V, ha₀U⟩ := Finset.mem_sdiff.1 ha₀
      let V' := V.erase a₀
      have hUV' : U ⊆ V' := fun x hx ↦
        Finset.mem_erase.2 ⟨fun hEq ↦ ha₀U (hEq ▸ hx), hUV hx⟩
      have hV'ins : insert a₀ V' = V := Finset.insert_erase ha₀V
      have ha₀V' : a₀ ∉ V' := Finset.notMem_erase a₀ V
      have hV'card : V'.card ≤ k - 1 := by rw [Finset.card_erase_of_mem ha₀V]; omega
      have hdiff : (V' \ U).card = d := by
        have hEq : V' \ U = (V \ U).erase a₀ := by
          ext x; simp only [V', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem ha₀, hd]; omega
      rw [ih U V' hUV' hdiff (by omega) f]
      have hsubst : ∀ (W : Finset α) (_ : insert a₀ V' = W) (hUW : U ⊆ W),
          (∑ g' : V' → β,
            if ∀ u : U, g' ⟨u.1, hUV' u.2⟩ = f u then
              sol.y (graphFinset V' g' : Set (α × β))
            else 0) =
          ∑ g : W → β,
            if ∀ u : U, g ⟨u.1, hUW u.2⟩ = f u then
              sol.y (graphFinset W g : Set (α × β))
            else 0 := by
        rintro _ rfl _
        have hstep' : ∀ g' : V' → β,
            (if ∀ u : U, g' ⟨u.1, hUV' u.2⟩ = f u then
              sol.y (graphFinset V' g' : Set (α × β))
            else 0) =
            ∑ g : ↥(insert a₀ V') → β,
              if (∀ v : V', g ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = g' v) ∧
                  (∀ u : U, g' ⟨u.1, hUV' u.2⟩ = f u) then
                sol.y (graphFinset (insert a₀ V') g : Set (α × β))
              else 0 := fun g' ↦ by
          by_cases hg' : ∀ u : U, g' ⟨u.1, hUV' u.2⟩ = f u
          · simp only [eq_true hg', ↓reduceIte]
            rw [hstep V' a₀ ha₀V' hV'card g']
            refine Finset.sum_congr rfl fun g _ ↦ by simp only [and_true]
          · simp only [eq_false hg', ↓reduceIte]
            exact (Finset.sum_eq_zero fun g _ ↦ by simp only [and_false, ↓reduceIte]).symm
        simp_rw [hstep']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        let g₀ : V' → β := fun v ↦ g ⟨v.1, Finset.mem_insert_of_mem v.2⟩
        rw [Finset.sum_eq_single g₀]
        · have h1 : ∀ v : V', g ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = g₀ v := fun _ ↦ rfl
          simp only [eq_true h1, true_and]
          rfl
        · intro g' _ hg'
          have hne : ¬ ((∀ v : V', g ⟨v.1, Finset.mem_insert_of_mem v.2⟩ = g' v) ∧
              ∀ u : U, g' ⟨u.1, hUV' u.2⟩ = f u) :=
            fun ⟨hall, _⟩ ↦ hg' (funext fun v ↦ (hall v).symm)
          simp only [hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ g₀)).elim
      exact hsubst V hV'ins hUV
  have hc_le : ∀ c : Constraint A, c.varFinset.card ≤ k := fun c ↦ by
    have hcard : c.varFinset.card ≤ σ.arity c.sym := by
      have heq : c.varFinset = Finset.univ.image c.tuple := by
        ext a; simp [Constraint.mem_varFinset_iff]
      rw [heq]; exact Finset.card_image_le.trans (by simp)
    exact hcard.trans (hr c.sym)
  refine (saFeasible_iff k A B).2 ⟨{
    pVar := fun V _ _ f ↦ sol.y (graphFinset V f : Set (α × β))
    pConstr := fun c f ↦ sol.y (graphFinset c.varFinset f : Set (α × β))
    pVar_mem_Icc := fun V _ hVk f ↦
      ⟨hy_nonneg _ (by rw [card_graphFinset]; exact hVk),
       hy_le_one V.card _ (card_graphFinset V f) hVk⟩
    pConstr_mem_Icc := fun c f ↦
      ⟨hy_nonneg _ (by rw [card_graphFinset]; exact hc_le c),
       hy_le_one c.varFinset.card _ (card_graphFinset c.varFinset f) (hc_le c)⟩
    sa1 := fun V _ hVk ↦ by
      rw [finSum_eq_sum]
      let f0 : (∅ : Finset α) → β := fun x ↦ (Finset.notMem_empty x.1 x.2).elim
      have h1 := hmarg (V \ ∅).card ∅ V (Finset.empty_subset V) rfl hVk f0
      rw [graphFinset_empty, sol.y_empty] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have htriv : ∀ u : (∅ : Finset α), g ⟨u.1, Finset.empty_subset V u.2⟩ = f0 u :=
        fun u ↦ (Finset.notMem_empty u.1 u.2).elim
      simp only [eq_true htriv, ↓reduceIte]
    sa2 := fun U V hUV _ _ _ hVk f ↦ by
      rw [finSum_eq_sum, hmarg (V \ U).card U V hUV rfl hVk f]
      exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> rfl
    sa3 := fun c U hUc _ _ f ↦ by
      rw [finSum_eq_sum, hmarg (c.varFinset \ U).card U c.varFinset hUc rfl (hc_le c) f]
      exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> rfl
    sa4 := fun c f hnot ↦ by
      let K := graphFinset c.varFinset f
      have hKcard : K.card = c.varFinset.card := card_graphFinset c.varFinset f
      let u₀ : c.varFinset := ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩, c.tuple_mem_varFinset _⟩
      have hu₀K : (u₀.1, f u₀) ∈ K := (mem_graphFinset_iff c.varFinset f _).2 ⟨u₀.2, rfl⟩
      let I := K.erase (u₀.1, f u₀)
      have hIcard : I.card + (∅ : Finset (α × β)).card ≤ k - 1 := by
        rw [Finset.card_erase_of_mem hu₀K, hKcard, Finset.card_empty, add_zero]
        have := hc_le c; omega
      have hforb := sol.lift_forbid I ∅ (Finset.disjoint_empty_right I) hIcard c f hnot
      simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
        one_mul, Finset.coe_empty, Set.union_empty] at hforb
      have hsum : ∑ u : c.varFinset, sol.y ((I : Set (α × β)) ∪ {(u.1, f u)}) =
          sol.y (K : Set (α × β)) + ((c.varFinset.card : ℝ) - 1) * sol.y (I : Set (α × β)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
        have h0 : (I : Set (α × β)) ∪ {(u₀.1, f u₀)} = (K : Set (α × β)) := by
          ext p
          simp only [I, Finset.coe_erase, Set.mem_union, Set.mem_sdiff, Finset.mem_coe,
            Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2 ▸ hu₀K),
            fun hp ↦ if hEq : p = (u₀.1, f u₀) then Or.inr hEq else Or.inl ⟨hp, hEq⟩⟩
        have hrest : ∀ u ∈ (Finset.univ : Finset c.varFinset).erase u₀,
            (I : Set (α × β)) ∪ {(u.1, f u)} = (I : Set (α × β)) := fun u hu ↦ by
          have hne : u ≠ u₀ := (Finset.mem_erase.1 hu).1
          have hmemI : (u.1, f u) ∈ I := Finset.mem_erase.2
            ⟨fun hEq ↦ hne (Subtype.ext (congrArg Prod.fst hEq)),
             (mem_graphFinset_iff c.varFinset f _).2 ⟨u.2, rfl⟩⟩
          exact Set.union_eq_left.2 (Set.singleton_subset_iff.2 hmemI)
        rw [h0, Finset.sum_congr rfl fun u hu ↦ congrArg sol.y (hrest u hu),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul]
        have hpos : 1 ≤ c.varFinset.card := Finset.card_pos.2 ⟨u₀.1, u₀.2⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hsum] at hforb
      have hnn := hy_nonneg K (by rw [hKcard]; exact hc_le c)
      linarith
  }⟩

/-! ### Part (2): `SA^{k+r-1}(A, B)` feasible `→ P^k(A, B) ≠ ∅` -/

private lemma pVar_congr {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {k : ℕ} {A : RelStruct σ α} {B : RelStruct σ β} (sol : SASolution k A B)
    {U₁ U₂ : Finset α} (h1 : 1 ≤ U₁.card) (hk1 : U₁.card ≤ k)
    (h2 : 1 ≤ U₂.card) (hk2 : U₂.card ≤ k)
    {f₁ : U₁ → β} {f₂ : U₂ → β} (hU : U₁ = U₂)
    (hf : ∀ (a : α) (ha : a ∈ U₁), f₁ ⟨a, ha⟩ = f₂ ⟨a, hU ▸ ha⟩) :
    sol.pVar U₁ h1 hk1 f₁ = sol.pVar U₂ h2 hk2 f₂ := by
  subst hU
  congr 1; funext ⟨a, ha⟩; exact hf a ha

private lemma inclusion_exclusion_prod {γ : Type*}
    (J : Finset γ) (x : γ → ℝ) :
    ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p = ∏ p ∈ J, (1 - x p) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih]
    · have himg : ∑ S ∈ J.powerset.image (insert a), (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p =
          -(x a * ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p) := by
        rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h ↦ by
          have h1 : a ∉ S₁ := fun hm ↦ ha (Finset.mem_powerset.1 hS₁ hm)
          have h2 : a ∉ S₂ := fun hm ↦ ha (Finset.mem_powerset.1 hS₂ hm)
          have := congrArg (fun T : Finset γ ↦ T.erase a) h
          simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun hm ↦ ha (Finset.mem_powerset.1 hS hm)
        rw [Finset.card_insert_of_notMem haS, Finset.prod_insert haS, pow_succ]
        ring
      rw [himg]; ring
    · refine Finset.disjoint_left.2 fun S hS1 hS2 ↦ ?_
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 hS2
      exact ha (Finset.mem_powerset.1 hS1 (Finset.mem_insert_self a T))

/-- **Lemma `le:SAkrPk`, part `(2)`** (`main.tex:589-619`): if `k ≥ 1`, `r ≥ 1`, every relation
in `σ` has arity at most `r`, and `SA^{k+r-1}(A, B)` is feasible, then the lifted Sherali-Adams
polytope `P^k_L(A, B)` is nonempty. -/
theorem saFeasible_imp_saPolytope {σ : RelSig.{u}} {α : Type v} {β : Type w} [Fintype β]
    {k r : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr : ∀ R : σ.Rel, σ.arity R ≤ r)
    {A : RelStruct σ α} {B : RelStruct σ β}
    (hSA : SAFeasible (k + r - 1) A B) :
    SAPolytopeNonempty k A B := by
  classical
  obtain ⟨sol⟩ := (saFeasible_iff (k + r - 1) A B).1 hSA
  let kr := k + r - 1
  let IsValidGraph (K : Set (α × β)) : Prop :=
    ∃ (U : Finset α) (_ : 1 ≤ U.card) (_ : U.card ≤ kr) (f : U → β),
      K = (graphFinset U f : Set (α × β))
  let y : Set (α × β) → ℝ := fun K ↦
    if K = ∅ then 1
    else if h : IsValidGraph K then
      sol.pVar h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
        h.choose_spec.choose_spec.choose_spec.choose
    else 0
  have hy_graph : ∀ (U : Finset α) (h1 : 1 ≤ U.card) (hkr : U.card ≤ kr) (f : U → β),
      y (graphFinset U f : Set (α × β)) = sol.pVar U h1 hkr f := by
    intro U h1 hkr f
    have hne : (graphFinset U f : Set (α × β)) ≠ ∅ := by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
      intro h0
      have hm : (a, f ⟨a, ha⟩) ∈ (∅ : Set (α × β)) :=
        h0 ▸ (mem_graphFinset_iff U f _).2 ⟨ha, rfl⟩
      exact hm
    have hval : IsValidGraph (graphFinset U f : Set (α × β)) := ⟨U, h1, hkr, f, rfl⟩
    dsimp only [y]
    simp only [hne, ↓reduceIte, hval, ↓reduceDIte]
    have hEq := hval.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hU, hf⟩ := graphFinset_eq_imp hEq.symm
    exact pVar_congr sol _ _ h1 hkr hU hf
  -- Indicator assignment `x_g` and monomial `yInd V g` for `g : V → β`
  let xInd (V : Finset α) (g : V → β) (p : α × β) : ℝ :=
    if h : p.1 ∈ V then if g ⟨p.1, h⟩ = p.2 then 1 else 0 else 0
  have hxInd_zero_or_one : ∀ (V : Finset α) (g : V → β) (p : α × β),
      xInd V g p = 0 ∨ xInd V g p = 1 := fun V g p ↦ by
    dsimp only [xInd]; split_ifs <;> simp
  have hxInd_nonneg : ∀ (V : Finset α) (g : V → β) (p : α × β), 0 ≤ xInd V g p := fun V g p ↦ by
    rcases hxInd_zero_or_one V g p with h0 | h1 <;> linarith
  have hxInd_le_one : ∀ (V : Finset α) (g : V → β) (p : α × β), xInd V g p ≤ 1 := fun V g p ↦ by
    rcases hxInd_zero_or_one V g p with h0 | h1 <;> linarith
  have hprod_ind : ∀ (V : Finset α) (g : V → β) (K : Finset (α × β)),
      ∏ p ∈ K, xInd V g p =
        if ∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 then 1 else 0 := fun V g K ↦ by
    by_cases hall : ∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2
    · simp only [eq_true hall, ↓reduceIte]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      obtain ⟨hpV, hgp⟩ := hall p hp
      simp only [xInd, hpV, ↓reduceDIte, hgp, ↓reduceIte]
    · simp only [eq_false hall, ↓reduceIte]
      push Not at hall
      obtain ⟨p, hpK, hnot⟩ := hall
      refine Finset.prod_eq_zero hpK ?_
      dsimp only [xInd]
      split_ifs with hpV hgp
      · exact (hnot hpV hgp).elim
      · rfl
      · rfl
  -- Convex combination identity for any `K : Finset (α × β)` with `K.image Prod.fst ⊆ V`
  have hconvex : ∀ (V : Finset α) (hV1 : 1 ≤ V.card) (hVkr : V.card ≤ kr)
      (K : Finset (α × β)), K.image Prod.fst ⊆ V →
      y (K : Set (α × β)) = ∑ g : V → β, sol.pVar V hV1 hVkr g * ∏ p ∈ K, xInd V g p := by
    intro V hV1 hVkr K hKV
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [Finset.coe_empty, y, ↓reduceIte, Finset.prod_empty, mul_one]
      have hsa1 := sol.sa1 V hV1 hVkr
      rw [finSum_eq_sum] at hsa1
      exact hsa1.symm
    · by_cases hfunc : ∀ a : α, ∀ b₁ b₂ : β, (a, b₁) ∈ K → (a, b₂) ∈ K → b₁ = b₂
      · let U : Finset α := K.image Prod.fst
        have hU1 : 1 ≤ U.card := Finset.card_pos.2 (hKne.image Prod.fst)
        have hUkr : U.card ≤ kr := (Finset.card_le_card hKV).trans hVkr
        have hex : ∀ u : U, ∃ b : β, (u.1, b) ∈ K := fun ⟨a, ha⟩ ↦ by
          obtain ⟨⟨a', b⟩, hpK, hEq⟩ := Finset.mem_image.1 ha
          dsimp only at hEq; subst hEq; exact ⟨b, hpK⟩
        let f : U → β := fun u ↦ (hex u).choose
        have hfK : ∀ u : U, (u.1, f u) ∈ K := fun u ↦ (hex u).choose_spec
        have hKeq : (K : Set (α × β)) = (graphFinset U f : Set (α × β)) := by
          ext ⟨a, b⟩
          rw [Finset.mem_coe, Finset.mem_coe, mem_graphFinset_iff]
          constructor
          · intro hab
            have haU : a ∈ U := Finset.mem_image.2 ⟨(a, b), hab, rfl⟩
            exact ⟨haU, hfunc a (f ⟨a, haU⟩) b (hfK ⟨a, haU⟩) hab⟩
          · rintro ⟨haU, hb⟩; dsimp only at haU hb; rw [← hb]; exact hfK ⟨a, haU⟩
        rw [hKeq, hy_graph U hU1 hUkr f]
        have hsa2 := sol.sa2 U V hKV hU1 hUkr hV1 hVkr f
        rw [finSum_eq_sum] at hsa2
        rw [hsa2]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [hprod_ind]
        have hiff : (∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2) ↔
            ∀ u : U, g ⟨u.1, hKV u.2⟩ = f u := by
          constructor
          · intro hall u
            obtain ⟨_, hgu⟩ := hall (u.1, f u) (hfK u)
            exact hgu
          · intro hall ⟨a, b⟩ hab
            have haU : a ∈ U := Finset.mem_image.2 ⟨(a, b), hab, rfl⟩
            refine ⟨hKV haU, (hall ⟨a, haU⟩).trans (hfunc a (f ⟨a, haU⟩) b (hfK ⟨a, haU⟩) hab)⟩
        by_cases hg : ∀ u : U, g ⟨u.1, hKV u.2⟩ = f u
        · have hhg : ∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := hiff.2 hg
          simp only [eq_true hg, eq_true hhg, ↓reduceIte, mul_one]
        · have hhg : ¬ ∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := fun h ↦ hg (hiff.1 h)
          simp only [eq_false hg, eq_false hhg, ↓reduceIte, mul_zero]
      · push Not at hfunc
        obtain ⟨a, b₁, b₂, h1, h2, hne⟩ := hfunc
        have hKempty : (K : Set (α × β)) ≠ ∅ := fun h0 ↦ by
          have : (a, b₁) ∈ (∅ : Set (α × β)) := h0 ▸ h1; exact this
        have hnotval : ¬ IsValidGraph (K : Set (α × β)) := by
          rintro ⟨U, _, _, f, hEq⟩
          have hm1 : (a, b₁) ∈ (graphFinset U f : Set (α × β)) := hEq ▸ h1
          have hm2 : (a, b₂) ∈ (graphFinset U f : Set (α × β)) := hEq ▸ h2
          obtain ⟨ha1, hf1⟩ := (mem_graphFinset_iff U f _).1 hm1
          obtain ⟨_, hf2⟩ := (mem_graphFinset_iff U f _).1 hm2
          exact hne (hf1.symm.trans hf2)
        have hL : y (K : Set (α × β)) = 0 := by simp [y, hKempty, hnotval]
        rw [hL]
        symm
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        have hnotall : ¬ ∀ p ∈ K, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 := by
          intro hall
          obtain ⟨haV, hg1⟩ := hall (a, b₁) h1
          obtain ⟨_, hg2⟩ := hall (a, b₂) h2
          exact hne (hg1.symm.trans hg2)
        simp only [hprod_ind, eq_false hnotall, ↓reduceIte, mul_zero]
  -- Product of indicator over union `I ∪ S ∪ {p}`
  have hprod_union : ∀ (V : Finset α) (g : V → β) (A₁ A₂ : Finset (α × β)),
      ∏ p ∈ A₁ ∪ A₂, xInd V g p = (∏ p ∈ A₁, xInd V g p) * (∏ p ∈ A₂, xInd V g p) := by
    intro V g A₁ A₂
    rw [hprod_ind, hprod_ind, hprod_ind]
    by_cases h1 : ∀ p ∈ A₁, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2
    · by_cases h2 : ∀ p ∈ A₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2
      · have h12 : ∀ p ∈ A₁ ∪ A₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 :=
          fun p hp ↦ (Finset.mem_union.1 hp).elim (h1 p) (h2 p)
        simp only [eq_true h1, eq_true h2, eq_true h12, ↓reduceIte, mul_one]
      · have h12 : ¬ ∀ p ∈ A₁ ∪ A₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 :=
          fun h ↦ h2 (fun p hp ↦ h p (Finset.mem_union_right A₁ hp))
        simp only [eq_true h1, eq_false h2, eq_false h12, ↓reduceIte, mul_zero]
    · have h12 : ¬ ∀ p ∈ A₁ ∪ A₂, ∃ h : p.1 ∈ V, g ⟨p.1, h⟩ = p.2 :=
        fun h ↦ h1 (fun p hp ↦ h p (Finset.mem_union_left A₂ hp))
      simp only [eq_false h1, eq_false h12, ↓reduceIte, zero_mul]
  have hfactor_nonneg : ∀ (V : Finset α) (g : V → β) (I J : Finset (α × β)),
      0 ≤ (∏ p ∈ I, xInd V g p) * ∏ p ∈ J, (1 - xInd V g p) := fun V g I J ↦
    mul_nonneg (Finset.prod_nonneg fun p _ ↦ hxInd_nonneg V g p)
      (Finset.prod_nonneg fun p _ ↦ sub_nonneg.2 (hxInd_le_one V g p))
  -- Build `SAPolytopeSol k A B`
  refine (saPolytopeNonempty_iff k A B).2 ⟨{
    y := y
    y_empty := by simp [y]
    lift_nonneg := fun I J _ hIJ a b ↦ by
      let V : Finset α := (I ∪ J).image Prod.fst ∪ {a}
      have hV1 : 1 ≤ V.card :=
        Finset.card_pos.2 ⟨a, Finset.mem_union_right _ (Finset.mem_singleton_self a)⟩
      have hVkr : V.card ≤ kr := by
        calc V.card ≤ ((I ∪ J).image Prod.fst).card + ({a} : Finset α).card :=
              Finset.card_union_le _ _
          _ ≤ (I ∪ J).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ I.card + J.card + 1 := Nat.add_le_add_right (Finset.card_union_le I J) 1
          _ ≤ kr := by omega
      have hsub : ∀ S ∈ J.powerset, ((I ∪ S ∪ {(a, b)} : Finset (α × β)).image Prod.fst) ⊆ V :=
        fun S hS x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          rcases Finset.mem_union.1 hp with hpIS | hpa
          · rcases Finset.mem_union.1 hpIS with hpI | hpS
            · exact Finset.mem_union_left _
                (Finset.mem_image.2 ⟨p, Finset.mem_union_left _ hpI, rfl⟩)
            · exact Finset.mem_union_left _ (Finset.mem_image.2
                ⟨p, Finset.mem_union_right _ (Finset.mem_powerset.1 hS hpS), rfl⟩)
          · have hpe : p = (a, b) := Finset.mem_singleton.1 hpa
            subst hpe; exact Finset.mem_union_right _ (Finset.mem_singleton_self a)
      have hterm : ∀ S ∈ J.powerset,
          y ((I : Set _) ∪ (S : Set _) ∪ {(a, b)}) =
            ∑ g : V → β, sol.pVar V hV1 hVkr g *
              ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) * xInd V g (a, b)) := fun S hS ↦ by
        have hcoe : ((I : Set (α × β)) ∪ (S : Set (α × β)) ∪ {(a, b)}) =
            ((I ∪ S ∪ {(a, b)} : Finset (α × β)) : Set (α × β)) := by
          simp [Finset.coe_union]
        rw [hcoe, hconvex V hV1 hVkr _ (hsub S hS)]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [hprod_union, hprod_union, Finset.prod_singleton]
      rw [Finset.sum_congr rfl fun S hS ↦ congrArg ((-1 : ℝ) ^ S.card * ·) (hterm S hS)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun g _ ↦ ?_
      have hfac : ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
          (sol.pVar V hV1 hVkr g *
            ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) * xInd V g (a, b))) =
          sol.pVar V hV1 hVkr g * ((∏ p ∈ I, xInd V g p) * ∏ p ∈ J, (1 - xInd V g p)) *
            xInd V g (a, b) := by
        rw [← inclusion_exclusion_prod J (xInd V g), Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (sol.pVar_mem_Icc V hV1 hVkr g).1 (hfactor_nonneg V g I J))
        (hxInd_nonneg V g (a, b))
    lift_le_one := fun I J _ hIJ a b ↦ by
      let V : Finset α := (I ∪ J).image Prod.fst ∪ {a}
      have hV1 : 1 ≤ V.card :=
        Finset.card_pos.2 ⟨a, Finset.mem_union_right _ (Finset.mem_singleton_self a)⟩
      have hVkr : V.card ≤ kr := by
        calc V.card ≤ ((I ∪ J).image Prod.fst).card + ({a} : Finset α).card :=
              Finset.card_union_le _ _
          _ ≤ (I ∪ J).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ I.card + J.card + 1 := Nat.add_le_add_right (Finset.card_union_le I J) 1
          _ ≤ kr := by omega
      have hsub1 : ∀ S ∈ J.powerset, ((I ∪ S : Finset (α × β)).image Prod.fst) ⊆ V :=
        fun S hS x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          rcases Finset.mem_union.1 hp with hpI | hpS
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, Finset.mem_union_left _ hpI, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨p, Finset.mem_union_right _ (Finset.mem_powerset.1 hS hpS), rfl⟩)
      have hsub2 : ∀ S ∈ J.powerset, ((I ∪ S ∪ {(a, b)} : Finset (α × β)).image Prod.fst) ⊆ V :=
        fun S hS x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          rcases Finset.mem_union.1 hp with hpIS | hpa
          · exact hsub1 S hS (Finset.mem_image.2 ⟨p, hpIS, rfl⟩)
          · have hpe : p = (a, b) := Finset.mem_singleton.1 hpa
            subst hpe; exact Finset.mem_union_right _ (Finset.mem_singleton_self a)
      have hterm : ∀ S ∈ J.powerset,
          y ((I : Set _) ∪ (S : Set _)) - y ((I : Set _) ∪ (S : Set _) ∪ {(a, b)}) =
            ∑ g : V → β, sol.pVar V hV1 hVkr g *
              ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) * (1 - xInd V g (a, b))) :=
        fun S hS ↦ by
          have h1 : ((I : Set (α × β)) ∪ (S : Set (α × β))) = ((I ∪ S : Finset _) : Set _) := by
            simp [Finset.coe_union]
          have h2 : ((I : Set (α × β)) ∪ (S : Set (α × β)) ∪ {(a, b)}) =
              ((I ∪ S ∪ {(a, b)} : Finset _) : Set _) := by simp [Finset.coe_union]
          rw [h2, h1, hconvex V hV1 hVkr _ (hsub1 S hS), hconvex V hV1 hVkr _ (hsub2 S hS),
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hprod_union, hprod_union, hprod_union, Finset.prod_singleton]; ring
      rw [Finset.sum_congr rfl fun S hS ↦ congrArg ((-1 : ℝ) ^ S.card * ·) (hterm S hS)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun g _ ↦ ?_
      have hfac : ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
          (sol.pVar V hV1 hVkr g *
            ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) * (1 - xInd V g (a, b)))) =
          sol.pVar V hV1 hVkr g * ((∏ p ∈ I, xInd V g p) * ∏ p ∈ J, (1 - xInd V g p)) *
            (1 - xInd V g (a, b)) := by
        rw [← inclusion_exclusion_prod J (xInd V g), Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (sol.pVar_mem_Icc V hV1 hVkr g).1 (hfactor_nonneg V g I J))
        (sub_nonneg.2 (hxInd_le_one V g (a, b)))
    lift_sum_eq_one := fun I J _ hIJ a ↦ by
      let V : Finset α := (I ∪ J).image Prod.fst ∪ {a}
      have haV : a ∈ V := Finset.mem_union_right _ (Finset.mem_singleton_self a)
      have hV1 : 1 ≤ V.card := Finset.card_pos.2 ⟨a, haV⟩
      have hVkr : V.card ≤ kr := by
        calc V.card ≤ ((I ∪ J).image Prod.fst).card + ({a} : Finset α).card :=
              Finset.card_union_le _ _
          _ ≤ (I ∪ J).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ I.card + J.card + 1 := Nat.add_le_add_right (Finset.card_union_le I J) 1
          _ ≤ kr := by omega
      have hsub1 : ∀ S ∈ J.powerset, ((I ∪ S : Finset (α × β)).image Prod.fst) ⊆ V :=
        fun S hS x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          rcases Finset.mem_union.1 hp with hpI | hpS
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, Finset.mem_union_left _ hpI, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨p, Finset.mem_union_right _ (Finset.mem_powerset.1 hS hpS), rfl⟩)
      have hsub2 : ∀ S ∈ J.powerset, ∀ b : β,
          ((I ∪ S ∪ {(a, b)} : Finset (α × β)).image Prod.fst) ⊆ V := fun S hS b x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        rcases Finset.mem_union.1 hp with hpIS | hpa
        · exact hsub1 S hS (Finset.mem_image.2 ⟨p, hpIS, rfl⟩)
        · have hpe : p = (a, b) := Finset.mem_singleton.1 hpa
          subst hpe; exact haV
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have h1 : ((I : Set (α × β)) ∪ (S : Set (α × β))) = ((I ∪ S : Finset _) : Set _) := by
        simp [Finset.coe_union]
      have h2 : ∀ b : β, ((I : Set (α × β)) ∪ (S : Set (α × β)) ∪ {(a, b)}) =
          ((I ∪ S ∪ {(a, b)} : Finset _) : Set _) := fun b ↦ by simp [Finset.coe_union]
      have hdiff : (∑ b : β, y ((I : Set _) ∪ (S : Set _) ∪ {(a, b)})) -
          y ((I : Set _) ∪ (S : Set _)) = 0 := by
        simp_rw [h2]
        rw [h1, hconvex V hV1 hVkr _ (hsub1 S hS)]
        have hsumB : ∑ b : β, y ((I ∪ S ∪ {(a, b)} : Finset _) : Set _) =
            ∑ g : V → β, sol.pVar V hV1 hVkr g *
              ((∏ p ∈ I ∪ S, xInd V g p) * ∑ b : β, xInd V g (a, b)) := by
          simp_rw [fun b ↦ hconvex V hV1 hVkr _ (hsub2 S hS b)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          simp_rw [hprod_union, Finset.prod_singleton, ← mul_assoc, ← Finset.mul_sum]
        rw [hsumB]
        have hxsum : ∀ g : V → β, ∑ b : β, xInd V g (a, b) = 1 := fun g ↦ by
          rw [Finset.sum_eq_single (g ⟨a, haV⟩)]
          · simp [xInd, haV]
          · intro b _ hb; simp [xInd, haV, Ne.symm hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hxsum, mul_one]
        exact sub_self _
      rw [hdiff, mul_zero]
    lift_forbid := fun I J _ hIJ c f hnot ↦ by
      let V : Finset α := (I ∪ J).image Prod.fst ∪ c.varFinset
      have hV1 : 1 ≤ V.card := Finset.card_pos.2
        ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩, Finset.mem_union_right _ (c.tuple_mem_varFinset _)⟩
      have hc_le_r : c.varFinset.card ≤ r := by
        have hcard : c.varFinset.card ≤ σ.arity c.sym := by
          have heq : c.varFinset = Finset.univ.image c.tuple := by
            ext a; simp [Constraint.mem_varFinset_iff]
          rw [heq]; exact Finset.card_image_le.trans (by simp)
        exact hcard.trans (hr c.sym)
      have hVkr : V.card ≤ kr := by
        calc V.card ≤ ((I ∪ J).image Prod.fst).card + c.varFinset.card := Finset.card_union_le _ _
          _ ≤ (I ∪ J).card + r := Nat.add_le_add Finset.card_image_le hc_le_r
          _ ≤ I.card + J.card + r := Nat.add_le_add_right (Finset.card_union_le I J) r
          _ ≤ kr := by omega
      have hsub1 : ∀ S ∈ J.powerset, ((I ∪ S : Finset (α × β)).image Prod.fst) ⊆ V :=
        fun S hS x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          rcases Finset.mem_union.1 hp with hpI | hpS
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, Finset.mem_union_left _ hpI, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨p, Finset.mem_union_right _ (Finset.mem_powerset.1 hS hpS), rfl⟩)
      have hsub2 : ∀ S ∈ J.powerset, ∀ u : c.varFinset,
          ((I ∪ S ∪ {(u.1, f u)} : Finset (α × β)).image Prod.fst) ⊆ V := fun S hS u x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        rcases Finset.mem_union.1 hp with hpIS | hpu
        · exact hsub1 S hS (Finset.mem_image.2 ⟨p, hpIS, rfl⟩)
        · have hpe : p = (u.1, f u) := Finset.mem_singleton.1 hpu
          subst hpe; exact Finset.mem_union_right _ u.2
      have hterm : ∀ S ∈ J.powerset,
          ((c.varFinset.card : ℝ) - 1) * y ((I : Set _) ∪ (S : Set _)) -
            ∑ u : c.varFinset, y ((I : Set _) ∪ (S : Set _) ∪ {(u.1, f u)}) =
          ∑ g : V → β, sol.pVar V hV1 hVkr g *
            ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) *
              (((c.varFinset.card : ℝ) - 1) - ∑ u : c.varFinset, xInd V g (u.1, f u))) :=
        fun S hS ↦ by
          have h1 : ((I : Set (α × β)) ∪ (S : Set (α × β))) = ((I ∪ S : Finset _) : Set _) := by
            simp [Finset.coe_union]
          have h2 : ∀ u : c.varFinset, ((I : Set (α × β)) ∪ (S : Set (α × β)) ∪ {(u.1, f u)}) =
              ((I ∪ S ∪ {(u.1, f u)} : Finset _) : Set _) := fun u ↦ by simp [Finset.coe_union]
          simp_rw [h2]
          rw [h1, hconvex V hV1 hVkr _ (hsub1 S hS)]
          have hsumU : ∑ u : c.varFinset, y ((I ∪ S ∪ {(u.1, f u)} : Finset _) : Set _) =
              ∑ g : V → β, sol.pVar V hV1 hVkr g *
                ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) *
                  ∑ u : c.varFinset, xInd V g (u.1, f u)) := by
            simp_rw [fun u ↦ hconvex V hV1 hVkr _ (hsub2 S hS u)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            simp_rw [hprod_union, Finset.prod_singleton, ← Finset.mul_sum]
          rw [hsumU, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hprod_union]; ring
      rw [Finset.sum_congr rfl fun S hS ↦ congrArg ((-1 : ℝ) ^ S.card * ·) (hterm S hS)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun g _ ↦ ?_
      have hfac : ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card *
          (sol.pVar V hV1 hVkr g *
            ((∏ p ∈ I, xInd V g p) * (∏ p ∈ S, xInd V g p) *
              (((c.varFinset.card : ℝ) - 1) - ∑ u : c.varFinset, xInd V g (u.1, f u)))) =
          sol.pVar V hV1 hVkr g * ((∏ p ∈ I, xInd V g p) * ∏ p ∈ J, (1 - xInd V g p)) *
            (((c.varFinset.card : ℝ) - 1) - ∑ u : c.varFinset, xInd V g (u.1, f u)) := by
        rw [← inclusion_exclusion_prod J (xInd V g), Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hfac]
      by_cases hp0 : sol.pVar V hV1 hVkr g = 0
      · rw [hp0, zero_mul, zero_mul]
      · have hp_pos : 0 < sol.pVar V hV1 hVkr g :=
          lt_of_le_of_ne (sol.pVar_mem_Icc V hV1 hVkr g).1 (Ne.symm hp0)
        -- Cannot agree with forbidden `f` on all of `c.varFinset`
        have hnot_all : ¬∀ u : c.varFinset, g ⟨u.1, Finset.mem_union_right _ u.2⟩ = f u := by
          intro hall
          have hcV : c.varFinset ⊆ V := Finset.subset_union_right
          have hc1 : 1 ≤ c.varFinset.card :=
            Finset.card_pos.2 ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩, c.tuple_mem_varFinset _⟩
          have hckr : c.varFinset.card ≤ kr := by omega
          have hsa2 := sol.sa2 c.varFinset V hcV hc1 hckr hV1 hVkr f
          rw [finSum_eq_sum] at hsa2
          have hle_f : sol.pVar V hV1 hVkr g ≤ sol.pVar c.varFinset hc1 hckr f := by
            rw [hsa2]
            have h1 := Finset.single_le_sum (s := Finset.univ)
              (f := fun g' : V → β ↦
                @ite ℝ (∀ u : c.varFinset, g' ⟨u.1, hcV u.2⟩ = f u) (Classical.propDecidable _)
                  (sol.pVar V hV1 hVkr g') 0)
              (fun g' _ ↦ by split_ifs <;> [exact (sol.pVar_mem_Icc V hV1 hVkr g').1; exact le_rfl])
              (Finset.mem_univ g)
            simpa only [eq_true hall, ↓reduceIte] using h1
          have hsa3 := sol.sa3 c c.varFinset Finset.Subset.rfl hc1 hckr f
          rw [finSum_eq_sum] at hsa3
          have heq_c : sol.pVar c.varFinset hc1 hckr f = sol.pConstr c f := by
            rw [hsa3, Finset.sum_eq_single f]
            · simp
            · intro f' _ hf'
              have hne : ¬ ∀ u : c.varFinset, f' ⟨u.1, Finset.Subset.rfl u.2⟩ = f u :=
                fun hall' ↦ hf' (funext fun u ↦ hall' u)
              simp only [eq_false hne, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ f)).elim
          have h0 : sol.pConstr c f = 0 := sol.sa4 c f hnot
          linarith
        push Not at hnot_all
        obtain ⟨u₀, hu₀⟩ := hnot_all
        have hsum_le : ∑ u : c.varFinset, xInd V g (u.1, f u) ≤ (c.varFinset.card : ℝ) - 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
          have hu0_zero : xInd V g (u₀.1, f u₀) = 0 := by
            simp [xInd, hu₀]
          rw [hu0_zero, zero_add]
          calc ∑ u ∈ (Finset.univ : Finset c.varFinset).erase u₀, xInd V g (u.1, f u)
              ≤ ∑ _u ∈ (Finset.univ : Finset c.varFinset).erase u₀, (1 : ℝ) :=
                Finset.sum_le_sum fun u _ ↦ hxInd_le_one V g (u.1, f u)
            _ = (((Finset.univ : Finset c.varFinset).erase u₀).card : ℝ) := by simp
            _ = (c.varFinset.card : ℝ) - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
                  Fintype.card_coe]
                have hpos : 1 ≤ c.varFinset.card := Finset.card_pos.2 ⟨u₀.1, u₀.2⟩
                rw [Nat.cast_sub hpos, Nat.cast_one]
        exact mul_nonneg (mul_nonneg hp_pos.le (hfactor_nonneg V g I J)) (sub_nonneg.2 hsum_le)
  }⟩

end Papers.arxiv_2107_02956
