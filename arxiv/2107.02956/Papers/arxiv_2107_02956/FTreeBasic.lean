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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Factor Trees, Designated Homomorphisms, and Claim 5 (`cl:homproduct`)

Develops the designated homomorphism counting API (`homCountPointed`, `homCountPointedConstraint`,
`CanMapTo`), the branch decomposition `T \ R(t)` of a factor tree (`FTreeBranchIdx`,
`branchStruct`), and Claim 5 (`cl:homproduct`, `main.tex:865-871`), used in Lemmas
`le:partitiontohom` and `le:homtopartition`.

## Main definitions

* `homCountPointed`, `homCountPointedConstraint`: designated homomorphism counts.
* `CanMapTo`: local compatibility of `(t, R(bt))` with `(d, R'(bd))` (`main.tex:838-845`).
* `FTreeBranchIdx`, `branchStruct`, `branchCoord`: the decomposition `T \ R(bt)`.

## Main results

* `homCountPointedConstraint_eq_prod`: Claim 5 (`cl:homproduct`, `main.tex:865-871`).
* `homCountPointed_sum_inl`, `homCountPointed_sum_inr`: connected ftree counts in disjoint unions.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Designated homomorphism counts and `CanMapTo` -/

/-- The number of homomorphisms `Hom(T, t; D, d)` mapping `t ↦ d`. -/
noncomputable def homCountPointed {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    (T : RelStruct σ τ) (t : τ) (D : RelStruct σ δ) (d : δ) : ℕ :=
  Nat.card {h : RelHom T D // h t = d}

/-- Semantic cardinality formula for `homCountPointed`. -/
theorem homCountPointed_eq_card {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    (T : RelStruct σ τ) (t : τ) (D : RelStruct σ δ) (d : δ) :
    homCountPointed T t D d = Nat.card {h : RelHom T D // h t = d} := by
  unfold homCountPointed
  rfl

/-- The number of homomorphisms `Hom(T, t, c; D, d, c')` mapping `t ↦ d` and `c ↦ c'`. -/
noncomputable def homCountPointedConstraint {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    (T : RelStruct σ τ) (t : τ) (c : Constraint T)
    (D : RelStruct σ δ) (d : δ) (c' : Constraint D) : ℕ :=
  Nat.card {h : RelHom T D // h t = d ∧ h.mapConstraint c = c'}

/-- Semantic cardinality formula for `homCountPointedConstraint`. -/
theorem homCountPointedConstraint_eq_card {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    (T : RelStruct σ τ) (t : τ) (c : Constraint T)
    (D : RelStruct σ δ) (d : δ) (c' : Constraint D) :
    homCountPointedConstraint T t c D d c' =
      Nat.card {h : RelHom T D // h t = d ∧ h.mapConstraint c = c'} := by
  unfold homCountPointedConstraint
  rfl

/-- Local mapping compatibility (`main.tex:838-845`): `(t, c)` can be mapped to `(d, c')`. -/
def CanMapTo {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    {T : RelStruct σ τ} {D : RelStruct σ δ}
    (t : τ) (c : Constraint T) (d : δ) (c' : Constraint D) : Prop :=
  ∃ hR : c.sym = c'.sym,
    (∀ s s' : Fin (σ.arity c.sym), c.tuple s = c.tuple s' →
      c'.tuple (Fin.cast (congrArg σ.arity hR) s) =
      c'.tuple (Fin.cast (congrArg σ.arity hR) s')) ∧
    (∀ s : Fin (σ.arity c.sym), c.tuple s = t →
      c'.tuple (Fin.cast (congrArg σ.arity hR) s) = d)

/-- Characterization of `CanMapTo`. -/
theorem canMapTo_iff {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    {T : RelStruct σ τ} {D : RelStruct σ δ}
    (t : τ) (c : Constraint T) (d : δ) (c' : Constraint D) :
    CanMapTo t c d c' ↔
      ∃ hR : c.sym = c'.sym,
        (∀ s s' : Fin (σ.arity c.sym), c.tuple s = c.tuple s' →
          c'.tuple (Fin.cast (congrArg σ.arity hR) s) =
          c'.tuple (Fin.cast (congrArg σ.arity hR) s')) ∧
        (∀ s : Fin (σ.arity c.sym), c.tuple s = t →
          c'.tuple (Fin.cast (congrArg σ.arity hR) s) = d) :=
  Iff.rfl

/-- Extract the relation-symbol equality from `CanMapTo`. -/
theorem CanMapTo.sym_eq {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    {T : RelStruct σ τ} {D : RelStruct σ δ}
    {t : τ} {c : Constraint T} {d : δ} {c' : Constraint D}
    (h : CanMapTo t c d c') : c.sym = c'.sym := by
  rcases h with ⟨hR, _⟩
  exact hR

/-- `h.mapConstraint c = c'` implies `CanMapTo t c (h t) c'`. -/
theorem canMapTo_of_relHom {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    {T : RelStruct σ τ} {D : RelStruct σ δ}
    (h : RelHom T D) (t : τ) (c : Constraint T) (c' : Constraint D)
    (hc : h.mapConstraint c = c') : CanMapTo t c (h t) c' := by
  subst hc
  refine ⟨rfl, fun s s' hss ↦ ?_, fun s hs ↦ ?_⟩
  · change h (c.tuple s) = h (c.tuple s')
    rw [hss]
  · change h (c.tuple s) = h t
    rw [hs]

/-- If `(t, c)` cannot be mapped to `(d, c')`, then `Hom(T, t, c; D, d, c') = 0`. -/
theorem homCountPointedConstraint_eq_zero_of_not_canMapTo {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    {T : RelStruct σ τ} {D : RelStruct σ δ}
    (t : τ) (c : Constraint T) (d : δ) (c' : Constraint D)
    (hnot : ¬CanMapTo t c d c') :
    homCountPointedConstraint T t c D d c' = 0 := by
  unfold homCountPointedConstraint
  have hempty : IsEmpty {h : RelHom T D // h t = d ∧ h.mapConstraint c = c'} :=
    ⟨fun ⟨h, ht, hc⟩ ↦ hnot (ht ▸ canMapTo_of_relHom h t c c' hc)⟩
  exact Nat.card_eq_zero.2 (Or.inl hempty)

/-- `RelHom T D` is finite whenever `τ` and `δ` are finite. -/
noncomputable instance RelHom.instFintype {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    [Fintype τ] [Fintype δ] (T : RelStruct σ τ) (D : RelStruct σ δ) :
    Fintype (RelHom T D) := by
  classical
  exact Fintype.ofInjective (fun h : RelHom T D ↦ (h : τ → δ)) DFunLike.coe_injective

/-- Total homomorphism count decomposes as a sum of pointed homomorphism counts. -/
theorem homCount_eq_sum_homCountPointed {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    [Finite τ] [Fintype δ] (T : RelStruct σ τ) (t : τ) (D : RelStruct σ δ) :
    homCount T D = ∑ d : δ, homCountPointed T t D d := by
  classical
  cases nonempty_fintype τ
  rw [homCount_eq_fintype_card]
  simp only [homCountPointed, Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun h : RelHom T D ↦ h t)).symm

/-- Pointed homomorphism count decomposes over images of a designated constraint. -/
theorem homCountPointed_eq_sum_homCountPointedConstraint {σ : RelSig.{u}} [Fintype σ.Rel]
    {τ : Type v} {δ : Type w} [Finite τ] [Finite δ]
    (T : RelStruct σ τ) (t : τ) (c : Constraint T) (D : RelStruct σ δ) (d : δ) :
    homCountPointed T t D d = ∑ c' : Constraint D, homCountPointedConstraint T t c D d c' := by
  classical
  cases nonempty_fintype τ
  cases nonempty_fintype δ
  simp only [homCountPointed, homCountPointedConstraint, Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨h, ht⟩ ↦ ⟨h.mapConstraint c, ⟨h, ht, rfl⟩⟩
      invFun := fun ⟨_, ⟨h, ht, _⟩⟩ ↦ ⟨h, ht⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨c', ⟨h, ht, hc⟩⟩ ↦ by subst hc; rfl }

/-- Congruence of `homCountPointed` under isomorphisms. -/
theorem homCountPointed_congr {σ : RelSig.{u}} {τ₁ τ₂ δ₁ δ₂ : Type*}
    {T₁ : RelStruct σ τ₁} {T₂ : RelStruct σ τ₂}
    {D₁ : RelStruct σ δ₁} {D₂ : RelStruct σ δ₂}
    (eT : RelIso T₁ T₂) (eD : RelIso D₁ D₂) (t₁ : τ₁) (d₁ : δ₁) :
    homCountPointed T₁ t₁ D₁ d₁ = homCountPointed T₂ (eT t₁) D₂ (eD d₁) := by
  unfold homCountPointed
  apply Nat.card_congr
  refine
    { toFun := fun ⟨h, ht⟩ ↦ ⟨eD.toRelHom.comp (h.comp eT.symm.toRelHom), by
        rw [RelHom.comp_apply, RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.toRelHom_apply,
          RelIso.symm_apply_apply, ht]⟩
      invFun := fun ⟨h, ht⟩ ↦ ⟨eD.symm.toRelHom.comp (h.comp eT.toRelHom), by
        rw [RelHom.comp_apply, RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.toRelHom_apply,
          ht, RelIso.symm_apply_apply]⟩
      left_inv := fun ⟨h, _⟩ ↦ by
        ext x
        change eD.symm.toRelHom.comp ((eD.toRelHom.comp (h.comp eT.symm.toRelHom)).comp eT.toRelHom)
          x = h x
        simp only [RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.symm_apply_apply]
      right_inv := fun ⟨h, _⟩ ↦ by
        ext x
        change eD.toRelHom.comp ((eD.symm.toRelHom.comp (h.comp eT.toRelHom)).comp eT.symm.toRelHom)
          x = h x
        simp only [RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.apply_symm_apply] }

/-- Congruence of `homCountPointedConstraint` under isomorphisms. -/
theorem homCountPointedConstraint_congr {σ : RelSig.{u}} {τ₁ τ₂ δ₁ δ₂ : Type*}
    {T₁ : RelStruct σ τ₁} {T₂ : RelStruct σ τ₂}
    {D₁ : RelStruct σ δ₁} {D₂ : RelStruct σ δ₂}
    (eT : RelIso T₁ T₂) (eD : RelIso D₁ D₂) (t₁ : τ₁) (c₁ : Constraint T₁)
    (d₁ : δ₁) (c'₁ : Constraint D₁) :
    homCountPointedConstraint T₁ t₁ c₁ D₁ d₁ c'₁ =
      homCountPointedConstraint T₂ (eT t₁) (eT.toRelHom.mapConstraint c₁)
        D₂ (eD d₁) (eD.toRelHom.mapConstraint c'₁) := by
  unfold homCountPointedConstraint
  apply Nat.card_congr
  refine
    { toFun := fun ⟨h, ht, hc⟩ ↦ ⟨eD.toRelHom.comp (h.comp eT.symm.toRelHom), by
        rw [RelHom.comp_apply, RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.toRelHom_apply,
          RelIso.symm_apply_apply, ht], by
        rw [RelHom.comp_mapConstraint, RelHom.comp_mapConstraint, RelIso.symm_mapConstraint_apply,
          hc]⟩
      invFun := fun ⟨h, ht, hc⟩ ↦ ⟨eD.symm.toRelHom.comp (h.comp eT.toRelHom), by
        rw [RelHom.comp_apply, RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.toRelHom_apply,
          ht, RelIso.symm_apply_apply], by
        rw [RelHom.comp_mapConstraint, RelHom.comp_mapConstraint, hc,
          RelIso.symm_mapConstraint_apply]⟩
      left_inv := fun ⟨h, _, _⟩ ↦ by
        ext x
        change eD.symm.toRelHom.comp ((eD.toRelHom.comp (h.comp eT.symm.toRelHom)).comp eT.toRelHom)
          x = h x
        simp only [RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.symm_apply_apply]
      right_inv := fun ⟨h, _, _⟩ ↦ by
        ext x
        change eD.toRelHom.comp ((eD.symm.toRelHom.comp (h.comp eT.toRelHom)).comp eT.symm.toRelHom)
          x = h x
        simp only [RelHom.comp_apply, RelIso.toRelHom_apply, RelIso.apply_symm_apply] }

/-! ### Graph isomorphism transfer for `IsTree` and `IsFTree` -/

private lemma list_tail_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

private lemma walk_isCycle_of_injective_hom {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) {v : V} {c : G₁.Walk v v} (hc : c.IsCycle) :
    (c.map f).IsCycle := by
  refine ⟨⟨⟨?_,⟩, ?_⟩, ?_⟩
  · have hnodup : (c.edges.map (Sym2.map f)).Nodup :=
      hc.edges_nodup.map (Sym2.map.injective hf)
    simpa [SimpleGraph.Walk.edges_map] using hnodup
  · intro hnil
    exact hc.ne_nil (by cases c <;> simp_all)
  · have htail : (c.support.tail.map f).Nodup := hc.support_nodup.map hf
    have hsup : (c.map f).support.tail = c.support.tail.map f := by
      rw [SimpleGraph.Walk.support_map, list_tail_map]
    rw [hsup]
    exact htail

/-- Transfer `IsTree` along a graph isomorphism. -/
theorem isTree_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (h₁ : G₁.IsTree) : G₂.IsTree := by
  refine ⟨@SimpleGraph.Connected.mk W G₂ (fun u v ↦ ?_) ⟨e h₁.connected.nonempty.some⟩,
    fun v c hc ↦ ?_⟩
  · obtain ⟨p⟩ := h₁.connected (e.symm u) (e.symm v)
    have hp : G₂.Walk (e (e.symm u)) (e (e.symm v)) := p.map e.toHom
    rw [e.apply_symm_apply, e.apply_symm_apply] at hp
    exact ⟨hp⟩
  · exact h₁.isAcyclic _ (walk_isCycle_of_injective_hom e.symm.toHom e.symm.injective hc)

/-- Transfer `IsFTree` along a relational isomorphism. -/
theorem isFTree_of_relIso {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    {T₁ : RelStruct σ τ₁} {T₂ : RelStruct σ τ₂}
    (e : RelIso T₁ T₂) (h₁ : IsFTree T₁) : IsFTree T₂ := by
  let eC : Constraint T₁ ≃ Constraint T₂ :=
    { toFun := e.toRelHom.mapConstraint
      invFun := e.symm.toRelHom.mapConstraint
      left_inv := RelIso.symm_mapConstraint_apply e
      right_inv := RelIso.apply_mapConstraint_symm e }
  let gIso : factorGraph T₁ ≃g factorGraph T₂ :=
    { toEquiv := e.toEquiv.sumCongr eC
      map_rel_iff' := fun {x y} ↦ by
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [not_factorGraph_adj_inl_inl]
          | inr c =>
            change (factorGraph T₂).Adj (.inl (e a)) (.inr (e.toRelHom.mapConstraint c)) ↔
              (factorGraph T₁).Adj (.inl a) (.inr c)
            rw [factorGraph_adj_inl_inr_iff, factorGraph_adj_inl_inr_iff]
            refine exists_congr fun i ↦ ?_
            change e.toRelHom (c.tuple i) = e a ↔ c.tuple i = a
            rw [RelIso.toRelHom_apply]
            exact e.toEquiv.injective.eq_iff
        | inr c =>
          cases y with
          | inl a =>
            change (factorGraph T₂).Adj (.inr (e.toRelHom.mapConstraint c)) (.inl (e a)) ↔
              (factorGraph T₁).Adj (.inr c) (.inl a)
            rw [factorGraph_adj_inr_inl_iff, factorGraph_adj_inr_inl_iff]
            refine exists_congr fun i ↦ ?_
            change e.toRelHom (c.tuple i) = e a ↔ c.tuple i = a
            rw [RelIso.toRelHom_apply]
            exact e.toEquiv.injective.eq_iff
          | inr c' => simp [not_factorGraph_adj_inr_inr] }
  exact (isFTree_iff _).2 (isTree_of_iso gIso h₁.isTree)

/-- `comapEquiv` preserves `IsFTree`. -/
theorem isFTree_comapEquiv {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    {T : RelStruct σ τ₁} (hT : IsFTree T) (e : τ₂ ≃ τ₁) :
    IsFTree (T.comapEquiv e) :=
  isFTree_of_relIso (T.comapEquivIso e).symm hT

/-! ### Connected ftree homomorphisms into disjoint unions -/

/-- Any homomorphism from an ftree into `A.sum B` sending `t ↦ Sum.inl a` lands entirely in `A`. -/
theorem homCountPointed_sum_inl {σ : RelSig.{u}} {τ α β : Type*}
    {T : RelStruct σ τ} (hT : IsFTree T) (t : τ)
    (A : RelStruct σ α) (B : RelStruct σ β) (a : α) :
    homCountPointed T t (A.sum B) (.inl a) = homCountPointed T t A a := by
  classical
  have hland : ∀ (h : RelHom T (A.sum B)), h t = .inl a → ∀ x : τ, ∃ a' : α, h x = .inl a' := by
    intro h ht x
    obtain ⟨w⟩ := hT.isTree.connected (.inl t) (.inl x)
    have hwalk : ∀ {u v : τ ⊕ Constraint T}, (factorGraph T).Walk u v →
        (match u with
          | .inl y => ∃ a', h y = .inl a'
          | .inr c => ∀ i, ∃ a', h (c.tuple i) = .inl a') →
        (match v with
          | .inl y => ∃ a', h y = .inl a'
          | .inr c => ∀ i, ∃ a', h (c.tuple i) = .inl a') := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u₁ u₂ _ hadj _ ih =>
        intro hu
        apply ih
        cases u₁ with
        | inl y =>
          cases u₂ with
          | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ hadj).elim
          | inr c =>
            rcases (factorGraph_adj_inl_inr_iff T _ _).1 hadj with ⟨i₀, hi₀⟩
            rcases hu with ⟨a₀, ha₀⟩
            have hmem := (A.mem_sum_iff B c.sym (h ∘ c.tuple)).1 (h.map_rel c.mem)
            rcases hmem with ⟨ta, _, hta⟩ | ⟨tb, _, htb⟩
            · intro i; exact ⟨ta i, congrFun hta i⟩
            · exfalso
              have h0 := congrFun htb i₀
              simp only [Function.comp_apply, hi₀, ha₀] at h0
              exact Sum.inl_ne_inr h0
        | inr c =>
          cases u₂ with
          | inr _ => exact (not_factorGraph_adj_inr_inr T _ _ hadj).elim
          | inl y =>
            rcases (factorGraph_adj_inr_inl_iff T _ _).1 hadj with ⟨i₀, hi₀⟩
            exact hi₀ ▸ hu i₀
    exact hwalk w ⟨a, ht⟩
  unfold homCountPointed
  apply Nat.card_congr
  refine
    { toFun := fun ⟨h, ht⟩ ↦
        ⟨{ toFun := fun x ↦ (hland h ht x).choose
           map_rel' := fun R tup htup ↦ by
             have hmem := (A.mem_sum_iff B R (h ∘ tup)).1 (h.map_rel htup)
             rcases hmem with ⟨ta, hta, heq⟩ | ⟨tb, _, heq⟩
             · convert hta using 1
               ext i
               have hi := (hland h ht (tup i)).choose_spec.symm.trans (congrFun heq i)
               exact Sum.inl.inj hi
             · exfalso
               let i₀ : Fin (σ.arity R) := ⟨0, σ.arity_pos R⟩
               have hi := (hland h ht (tup i₀)).choose_spec.symm.trans (congrFun heq i₀)
               exact Sum.inl_ne_inr hi },
         Sum.inl.inj ((hland h ht t).choose_spec.symm.trans ht)⟩
      invFun := fun ⟨h, ht⟩ ↦ ⟨(A.inlHom B).comp h, by
        rw [RelHom.comp_apply, RelStruct.inlHom_apply, ht]⟩
      left_inv := fun ⟨h, ht⟩ ↦ by
        ext x
        change ((A.inlHom B).comp { toFun := fun y ↦ (hland h ht y).choose, map_rel' := _ }) x =
          h x
        rw [RelHom.comp_apply, RelStruct.inlHom_apply]
        exact (hland h ht x).choose_spec.symm
      right_inv := fun ⟨h, ht⟩ ↦ by
        ext x
        have hspec := (hland ((A.inlHom B).comp h) (by
          rw [RelHom.comp_apply, RelStruct.inlHom_apply, ht]) x).choose_spec
        have h1 : ((A.inlHom B).comp h) x = Sum.inl (h x) := by
          rw [RelHom.comp_apply, RelStruct.inlHom_apply]
        exact Sum.inl.inj (h1.symm.trans hspec).symm }

/-- Any homomorphism from an ftree into `A.sum B` sending `t ↦ Sum.inr b` lands entirely in `B`. -/
theorem homCountPointed_sum_inr {σ : RelSig.{u}} {τ α β : Type*}
    {T : RelStruct σ τ} (hT : IsFTree T) (t : τ)
    (A : RelStruct σ α) (B : RelStruct σ β) (b : β) :
    homCountPointed T t (A.sum B) (.inr b) = homCountPointed T t B b := by
  classical
  let eSwap : RelIso (A.sum B) (B.sum A) :=
    { toEquiv := Equiv.sumComm α β
      map_rel_iff' := fun R tup ↦ by
        rw [RelStruct.mem_sum_iff, RelStruct.mem_sum_iff, or_comm]
        constructor
        · rintro (⟨tb, htb, h⟩ | ⟨ta, hta, h⟩)
          · refine Or.inl ⟨tb, htb, ?_⟩
            ext i; have := congrFun h i
            simpa [Equiv.sumComm] using congrArg (Equiv.sumComm α β).symm this
          · refine Or.inr ⟨ta, hta, ?_⟩
            ext i; have := congrFun h i
            simpa [Equiv.sumComm] using congrArg (Equiv.sumComm α β).symm this
        · rintro (⟨tb, htb, h⟩ | ⟨ta, hta, h⟩)
          · refine Or.inl ⟨tb, htb, ?_⟩
            ext i; simp [h]
          · refine Or.inr ⟨ta, hta, ?_⟩
            ext i; simp [h] }
  let eId : RelIso T T := { toEquiv := Equiv.refl τ, map_rel_iff' := fun _ _ ↦ Iff.rfl }
  have h1 := homCountPointed_congr eId eSwap t (.inr b)
  have h2 := homCountPointed_sum_inl hT t B A b
  exact h1.trans h2

/-! ### Tree branch decomposition for arbitrary trees -/

/-- The unique simple path between `u` and `v` in a tree `G`. -/
noncomputable def treePath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) :
    G.Walk u v :=
  (hG.existsUnique_path u v).choose

private lemma treePath_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) :
    (treePath hG u v).IsPath :=
  (hG.existsUnique_path u v).choose_spec.1

private lemma treePath_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p = treePath hG u v :=
  (hG.existsUnique_path u v).choose_spec.2 p hp

/-- The vertices of a tree `G` whose unique path from `u` passes through `v`. -/
def ReachVia {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) : Set V :=
  {x | v ∈ (treePath hG u x).support}

/-- The closed branch `{u} ∪ ReachVia hG u v` rooted at `u` along edge `{u, v}`. -/
def Branch {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) : Set V :=
  {x | x = u ∨ v ∈ (treePath hG u x).support}

private lemma treePath_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {u v : V}
    (hadj : G.Adj u v) : treePath hG u v = .cons hadj .nil :=
  (treePath_unique hG (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
    (by simp [G.ne_of_adj hadj]))).symm

private lemma treePath_eq_cons_of_mem_reachVia {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v x : V} (hadj : G.Adj u v) (hx : x ∈ ReachVia hG u v) :
    ∃ q : G.Walk v x, q.IsPath ∧ u ∉ q.support ∧ treePath hG u x = .cons hadj q ∧
      ∀ w ∈ q.support, w ∈ ReachVia hG u v := by
  classical
  set p := treePath hG u x
  have hp : p.IsPath := treePath_isPath hG u x
  let p₁ : G.Walk u v := p.takeUntil v hx
  let p₂ : G.Walk v x := p.dropUntil v hx
  have hp₁ : p₁.IsPath := hp.takeUntil hx
  have hp₂ : p₂.IsPath := hp.dropUntil hx
  have hp₁_eq : p₁ = .cons hadj .nil := (treePath_unique hG hp₁).trans (treePath_adj hG hadj)
  have hspec : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hx
  rw [hp₁_eq] at hspec
  have hpeq : p = .cons hadj p₂ := hspec.symm
  have hu_not : u ∉ p₂.support := by
    have hnd := hp.support_nodup
    rw [hpeq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  refine ⟨p₂, hp₂, hu_not, hpeq, fun w hw ↦ ?_⟩
  let q' : G.Walk v w := p₂.takeUntil w hw
  have hq' : q'.IsPath := hp₂.takeUntil hw
  have hu_q' : u ∉ q'.support :=
    fun hu ↦ hu_not (SimpleGraph.Walk.support_takeUntil_subset_support _ _ hu)
  have hcons_path : (SimpleGraph.Walk.cons hadj q').IsPath :=
    SimpleGraph.Walk.IsPath.cons hq' hu_q'
  have heq : treePath hG u w = .cons hadj q' := (treePath_unique hG hcons_path).symm
  change v ∈ (treePath hG u w).support
  rw [heq, SimpleGraph.Walk.support_cons]
  exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q')

private lemma lift_walk_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    Nonempty ((G.induce S).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons a b c hab p' ih =>
    have hp' : ∀ w ∈ p'.support, w ∈ S := fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)
    obtain ⟨w'⟩ := ih hp'
    have hab' : (G.induce S).Adj ⟨a, hp a (List.mem_cons_self ..)⟩
        ⟨b, hp' b p'.start_mem_support⟩ := hab
    exact ⟨.cons hab' w'⟩

private lemma isTree_induce_branch {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} (hadj : G.Adj u v) : (G.induce (Branch hG u v)).IsTree := by
  have hreach_u : ∀ y : Branch hG u v,
      (G.induce (Branch hG u v)).Reachable ⟨u, Or.inl rfl⟩ y := by
    rintro ⟨y, rfl | hy⟩
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨q, _, _, hpeq, hqmem⟩ := treePath_eq_cons_of_mem_reachVia hG hadj hy
      have hsup : ∀ w ∈ (treePath hG u y).support, w ∈ Branch hG u v := by
        intro w hw
        rw [hpeq, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (hqmem w hw)
      exact lift_walk_induce (treePath hG u y) hsup
  refine ⟨@SimpleGraph.Connected.mk _ _ (fun x y ↦ (hreach_u x).symm.trans (hreach_u y))
      ⟨⟨u, Or.inl rfl⟩⟩, fun x c hc ↦ ?_⟩
  let emb : G.induce (Branch hG u v) →g G :=
    { toFun := Subtype.val, map_rel' := id }
  exact hG.isAcyclic _ (walk_isCycle_of_injective_hom emb Subtype.val_injective hc)

private lemma adj_mem_branch_of_mem_reachVia {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v x y : V} (hadj : G.Adj u v) (hx : x ∈ ReachVia hG u v) (hxy : G.Adj x y) :
    y ∈ Branch hG u v := by
  obtain ⟨q, _, _, hpeq, hqmem⟩ := treePath_eq_cons_of_mem_reachVia hG hadj hx
  by_cases hy : y ∈ (treePath hG u x).support
  · rw [hpeq, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (hqmem y hy)
  · have hcat : ((treePath hG u x).concat hxy).IsPath :=
      SimpleGraph.Walk.IsPath.concat (treePath_isPath hG u x) hy hxy
    have heq : treePath hG u y = (treePath hG u x).concat hxy := (treePath_unique hG hcat).symm
    right
    rw [heq, SimpleGraph.Walk.support_concat]
    exact List.mem_append_left _ hx

private lemma not_mem_branch_of_adj_ne {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v w : V} (hadj : G.Adj u v) (huw : G.Adj u w) (hne : w ≠ v) :
    w ∉ Branch hG u v := by
  rintro (h | hw)
  · subst h
    exact G.loopless.irrefl _ huw
  · change v ∈ (treePath hG u w).support at hw
    rw [treePath_adj hG huw] at hw
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with h | h
    · subst h; exact G.loopless.irrefl _ hadj
    · exact hne h.symm

/-! ### Branch decomposition `T \ c₀` and Claim 5 (`cl:homproduct`, `main.tex:865-871`) -/

/-- Index set `M` of maximal branches in `T \ c₀`: pairs `(root, constr)` with
`root ∈ c₀.varFinset`, `constr ≠ c₀`, and `root ∈ constr.varFinset`. -/
@[ext]
structure FTreeBranchIdx {σ : RelSig.{u}} {τ : Type v} {T : RelStruct σ τ}
    (c₀ : Constraint T) where
  /-- The shared root vertex `t_m ∈ c₀.varFinset`. -/
  root : τ
  /-- Membership of `root` in `c₀.varFinset`. -/
  root_mem : root ∈ c₀.varFinset
  /-- The adjacent constraint entering the branch. -/
  constr : Constraint T
  /-- The entering constraint is distinct from `c₀`. -/
  constr_ne : constr ≠ c₀
  /-- Membership of `root` in `constr.varFinset`. -/
  root_mem_constr : root ∈ constr.varFinset

noncomputable instance FTreeBranchIdx.instFintype {σ : RelSig.{u}} [Fintype σ.Rel]
    {τ : Type v} [Fintype τ] {T : RelStruct σ τ} (c₀ : Constraint T) :
    Fintype (FTreeBranchIdx c₀) := by
  classical
  exact Fintype.ofInjective (fun m : FTreeBranchIdx c₀ ↦ (m.root, m.constr))
    (fun m₁ m₂ h ↦ FTreeBranchIdx.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

/-- A coordinate `s_m ∈ [arity c₀.sym]` with `c₀.tuple s_m = m.root`. -/
noncomputable def branchCoord {σ : RelSig.{u}} {τ : Type v} {T : RelStruct σ τ}
    (c₀ : Constraint T) (m : FTreeBranchIdx c₀) : Fin (σ.arity c₀.sym) :=
  ((c₀.mem_varFinset_iff m.root).1 m.root_mem).choose

/-- `c₀.tuple (branchCoord c₀ m)` equals the root element `m.root` of branch `m`. -/
theorem branchCoord_spec {σ : RelSig.{u}} {τ : Type v} {T : RelStruct σ τ}
    (c₀ : Constraint T) (m : FTreeBranchIdx c₀) :
    c₀.tuple (branchCoord c₀ m) = m.root :=
  ((c₀.mem_varFinset_iff m.root).1 m.root_mem).choose_spec

/-- The universe of branch `m` in `T \ c₀`. -/
abbrev branchElem {σ : RelSig.{u}} {τ : Type v} (T : RelStruct σ τ) (hT : IsFTree T)
    (c₀ : Constraint T) (m : FTreeBranchIdx c₀) : Type v :=
  {x : τ // (.inl x : τ ⊕ Constraint T) ∈ Branch hT.isTree (.inl m.root) (.inr m.constr)}

/-- The root vertex `t_m` inside `branchElem T hT c₀ m`. -/
def branchRoot {σ : RelSig.{u}} {τ : Type v} (T : RelStruct σ τ) (hT : IsFTree T)
    (c₀ : Constraint T) (m : FTreeBranchIdx c₀) : branchElem T hT c₀ m :=
  ⟨m.root, Or.inl rfl⟩

/-- The underlying element of `branchRoot` is `m.root`. -/
@[simp] theorem branchRoot_val {σ : RelSig.{u}} {τ : Type v} (T : RelStruct σ τ) (hT : IsFTree T)
    (c₀ : Constraint T) (m : FTreeBranchIdx c₀) :
    (branchRoot T hT c₀ m).1 = m.root := by
  unfold branchRoot
  rfl

/-- The branch sub-ftree `T_m` in `T \ c₀` (`main.tex:847-862`). -/
noncomputable def branchStruct {σ : RelSig.{u}} {τ : Type v} [Fintype τ]
    (T : RelStruct σ τ) (hT : IsFTree T)
    (c₀ : Constraint T) (m : FTreeBranchIdx c₀) :
    RelStruct σ (branchElem T hT c₀ m) where
  rel R := by
    classical
    exact Finset.filter
      (fun t : Fin (σ.arity R) → branchElem T hT c₀ m ↦
        ∃ ht : (Subtype.val ∘ t) ∈ T.rel R,
          (.inr (Constraint.mk R (Subtype.val ∘ t) ht) : τ ⊕ Constraint T) ∈
            ReachVia hT.isTree (.inl m.root) (.inr m.constr))
      Finset.univ

/-- Membership characterization for `branchStruct`. -/
theorem mem_branchStruct_iff {σ : RelSig.{u}} {τ : Type v} [Fintype τ]
    (T : RelStruct σ τ) (hT : IsFTree T) (c₀ : Constraint T) (m : FTreeBranchIdx c₀)
    (R : σ.Rel) (t : Fin (σ.arity R) → branchElem T hT c₀ m) :
    t ∈ (branchStruct T hT c₀ m).rel R ↔
      ∃ ht : (Subtype.val ∘ t) ∈ T.rel R,
        (.inr (Constraint.mk R (Subtype.val ∘ t) ht) : τ ⊕ Constraint T) ∈
          ReachVia hT.isTree (.inl m.root) (.inr m.constr) := by
  classical
  unfold branchStruct
  dsimp only
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ t)

private lemma branch_adj {σ : RelSig.{u}} {τ : Type v} {T : RelStruct σ τ}
    {c₀ : Constraint T} (m : FTreeBranchIdx c₀) :
    (factorGraph T).Adj (.inl m.root) (.inr m.constr) :=
  (factorGraph_adj_inl_inr_iff T _ _).2 ((m.constr.mem_varFinset_iff m.root).1 m.root_mem_constr)

/-- Each branch `T_m` in `T \ c₀` is an ftree. -/
theorem isFTree_branchStruct {σ : RelSig.{u}} {τ : Type v} [Fintype τ]
    (T : RelStruct σ τ) (hT : IsFTree T) (c₀ : Constraint T) (m : FTreeBranchIdx c₀) :
    IsFTree (branchStruct T hT c₀ m) := by
  have hadj := branch_adj m
  have htree := isTree_induce_branch hT.isTree hadj
  let hC_equiv : Constraint (branchStruct T hT c₀ m) ≃
      {c : Constraint T // (.inr c : τ ⊕ Constraint T) ∈
        ReachVia hT.isTree (.inl m.root) (.inr m.constr)} :=
    { toFun := fun ⟨R, ⟨t, ht⟩⟩ ↦
        have h := (mem_branchStruct_iff T hT c₀ m R t).1 ht
        ⟨Constraint.mk R (Subtype.val ∘ t) h.choose, h.choose_spec⟩
      invFun := fun ⟨c, hc⟩ ↦
        have hmem : ∀ i, (.inl (c.tuple i) : τ ⊕ Constraint T) ∈
            Branch hT.isTree (.inl m.root) (.inr m.constr) := fun i ↦
          adj_mem_branch_of_mem_reachVia hT.isTree hadj hc
            ((factorGraph_adj_inr_inl_iff T c (c.tuple i)).2 ⟨i, rfl⟩)
        ⟨c.sym, ⟨fun i ↦ ⟨c.tuple i, hmem i⟩,
          (mem_branchStruct_iff T hT c₀ m c.sym _).2 ⟨c.mem, hc⟩⟩⟩
      left_inv := fun ⟨R, ⟨t, ht⟩⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        ext i; rfl
      right_inv := fun ⟨c, hc⟩ ↦ by
        cases c with | mk R t =>
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))) }
  have hrc_of : ∀ {c : Constraint T},
      (.inr c : τ ⊕ Constraint T) ∈ Branch hT.isTree (.inl m.root) (.inr m.constr) →
      (.inr c : τ ⊕ Constraint T) ∈ ReachVia hT.isTree (.inl m.root) (.inr m.constr) := by
    intro c hc
    rcases hc with h | h
    · exact (Sum.inr_ne_inl h).elim
    · exact h
  let gIso : (factorGraph T).induce (Branch hT.isTree (.inl m.root) (.inr m.constr)) ≃g
      factorGraph (branchStruct T hT c₀ m) :=
    { toEquiv :=
        { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
            | .inl x, hx => .inl ⟨x, hx⟩
            | .inr c, hc => .inr (hC_equiv.symm ⟨c, hrc_of hc⟩)
          invFun := fun
            | .inl ⟨x, hx⟩ => ⟨.inl x, hx⟩
            | .inr c => ⟨.inr (hC_equiv c).1, Or.inr (hC_equiv c).2⟩
          left_inv := fun ⟨z, hz⟩ ↦ by
            cases z with
            | inl x => rfl
            | inr c =>
              dsimp only
              simp only [Equiv.apply_symm_apply]
          right_inv := fun z ↦ by
            cases z with
            | inl x => rfl
            | inr c =>
              dsimp only
              exact congrArg Sum.inr (hC_equiv.symm_apply_apply c) }
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        cases u with
        | inl x =>
          cases v with
          | inl y =>
            change (factorGraph (branchStruct T hT c₀ m)).Adj (.inl ⟨x, hu⟩) (.inl ⟨y, hv⟩) ↔
              (factorGraph T).Adj (.inl x) (.inl y)
            simp [not_factorGraph_adj_inl_inl]
          | inr c =>
            change (factorGraph (branchStruct T hT c₀ m)).Adj (.inl ⟨x, hu⟩)
              (.inr (hC_equiv.symm ⟨c, hrc_of hv⟩)) ↔ (factorGraph T).Adj (.inl x) (.inr c)
            rw [factorGraph_adj_inl_inr_iff, factorGraph_adj_inl_inr_iff]
            exact exists_congr fun i ↦ Subtype.ext_iff
        | inr c =>
          cases v with
          | inl x =>
            change (factorGraph (branchStruct T hT c₀ m)).Adj (.inr (hC_equiv.symm ⟨c, hrc_of hu⟩))
              (.inl ⟨x, hv⟩) ↔ (factorGraph T).Adj (.inr c) (.inl x)
            rw [factorGraph_adj_inr_inl_iff, factorGraph_adj_inr_inl_iff]
            exact exists_congr fun i ↦ Subtype.ext_iff
          | inr c' =>
            change (factorGraph (branchStruct T hT c₀ m)).Adj (.inr (hC_equiv.symm ⟨c, hrc_of hu⟩))
              (.inr (hC_equiv.symm ⟨c', hrc_of hv⟩)) ↔ (factorGraph T).Adj (.inr c) (.inr c')
            simp [not_factorGraph_adj_inr_inr] }
  exact (isFTree_iff _).2 (isTree_of_iso gIso htree)

/-- Each branch `T_m` has strictly fewer constraints than `T` (it omits `c₀`). -/
theorem card_constraint_branchStruct_lt {σ : RelSig.{u}} [Fintype σ.Rel] {τ : Type v} [Fintype τ]
    (T : RelStruct σ τ) (hT : IsFTree T) (c₀ : Constraint T) (m : FTreeBranchIdx c₀) :
    Fintype.card (Constraint (branchStruct T hT c₀ m)) < Fintype.card (Constraint T) := by
  classical
  have hadj := branch_adj m
  let emb : Constraint (branchStruct T hT c₀ m) → Constraint T := fun c ↦
    Constraint.mk c.sym (Subtype.val ∘ c.tuple)
      ((mem_branchStruct_iff T hT c₀ m c.sym c.tuple).1 c.mem).choose
  have hinj : Function.Injective emb := by
    intro c₁ c₂ h
    cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
    have hR : R₁ = R₂ := (Sigma.mk.inj h).1
    subst hR
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext i
    exact congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)) i
  have hnot : ∀ c : Constraint (branchStruct T hT c₀ m), emb c ≠ c₀ := by
    intro c heq
    have hmem : (.inr (emb c) : τ ⊕ Constraint T) ∈
        ReachVia hT.isTree (.inl m.root) (.inr m.constr) :=
      ((mem_branchStruct_iff T hT c₀ m c.sym c.tuple).1 c.mem).choose_spec
    rw [heq] at hmem
    have hc₀_adj : (factorGraph T).Adj (.inl m.root) (.inr c₀) :=
      (factorGraph_adj_inl_inr_iff T _ _).2 ((c₀.mem_varFinset_iff m.root).1 m.root_mem)
    have hnot_b := not_mem_branch_of_adj_ne hT.isTree hadj hc₀_adj
      (fun h ↦ m.constr_ne (Sum.inr.inj h).symm)
    exact hnot_b (Or.inr hmem)
  have hsub : Finset.univ.image emb ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro hall
    have hmem : c₀ ∈ Finset.univ.image emb := by rw [hall]; exact Finset.mem_univ c₀
    rcases Finset.mem_image.1 hmem with ⟨c, _, hc⟩
    exact hnot c hc
  calc Fintype.card (Constraint (branchStruct T hT c₀ m))
      = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
    _ < (Finset.univ : Finset (Constraint T)).card := Finset.card_lt_card hsub
    _ = Fintype.card (Constraint T) := Finset.card_univ

private lemma branch_partition_path {σ : RelSig.{u}} {τ : Type v}
    {T : RelStruct σ τ} (hT : IsFTree T) (c₀ : Constraint T)
    {z : τ ⊕ Constraint T} (hz_ne : z ≠ .inr c₀)
    (hz_not : ∀ a ∈ c₀.varFinset, z ≠ .inl a) :
    ∃! m : FTreeBranchIdx c₀, z ∈ ReachVia hT.isTree (.inl m.root) (.inr m.constr) := by
  have hp := treePath_isPath hT.isTree (.inr c₀) z
  generalize hp_eq : treePath hT.isTree (.inr c₀) z = p at hp
  cases p with
  | nil => exact (hz_ne rfl).elim
  | @cons _ u₁ _ h₁ p₁ =>
    cases u₁ with
    | inr _ => exact (not_factorGraph_adj_inr_inr T _ _ h₁).elim
    | inl a =>
      have ha : a ∈ c₀.varFinset :=
        (c₀.mem_varFinset_iff a).2 ((factorGraph_adj_inr_inl_iff T _ _).1 h₁)
      cases p₁ with
      | nil => exact (hz_not a ha rfl).elim
      | @cons _ u₂ _ h₂ p₂ =>
        cases u₂ with
        | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ h₂).elim
        | inr c₁ =>
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          have hc₁_ne : c₁ ≠ c₀ := fun heq ↦ hnd.1.2 (heq ▸ SimpleGraph.Walk.start_mem_support p₂)
          have ha₁ : a ∈ c₁.varFinset :=
            (c₁.mem_varFinset_iff a).2 ((factorGraph_adj_inl_inr_iff T _ _).1 h₂)
          let m₀ : FTreeBranchIdx c₀ := ⟨a, ha, c₁, hc₁_ne, ha₁⟩
          have hp₁_path : (SimpleGraph.Walk.cons h₂ p₂).IsPath := hp.of_cons
          have hp₁_eq : treePath hT.isTree (.inl a) z = .cons h₂ p₂ :=
            (treePath_unique hT.isTree hp₁_path).symm
          refine ⟨m₀, ?_, fun m hm ↦ ?_⟩
          · change (.inr c₁ : τ ⊕ Constraint T) ∈ (treePath hT.isTree (.inl a) z).support
            rw [hp₁_eq, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂)
          · have hadj_m := branch_adj m
            obtain ⟨q, _, _, hqeq, hqmem⟩ :=
              treePath_eq_cons_of_mem_reachVia hT.isTree hadj_m hm
            have hc₀_adj : (factorGraph T).Adj (.inr c₀) (.inl m.root) :=
              (factorGraph_adj_inr_inl_iff T _ _).2 ((c₀.mem_varFinset_iff m.root).1 m.root_mem)
            have hc₀_not_sup : (.inr c₀ : τ ⊕ Constraint T) ∉
                (treePath hT.isTree (.inl m.root) z).support := by
              intro hc₀_in
              rw [hqeq, SimpleGraph.Walk.support_cons, List.mem_cons] at hc₀_in
              rcases hc₀_in with h | hc₀_q
              · exact Sum.inr_ne_inl h
              · have hmem_b := hqmem (.inr c₀) hc₀_q
                have hnot_b := not_mem_branch_of_adj_ne hT.isTree hadj_m hc₀_adj.symm
                  (fun h ↦ m.constr_ne (Sum.inr.inj h).symm)
                exact hnot_b (Or.inr hmem_b)
            have hfull_path :
                (SimpleGraph.Walk.cons hc₀_adj (treePath hT.isTree (.inl m.root) z)).IsPath :=
              SimpleGraph.Walk.IsPath.cons (treePath_isPath hT.isTree (.inl m.root) z) hc₀_not_sup
            have heq_walk :
                SimpleGraph.Walk.cons hc₀_adj (SimpleGraph.Walk.cons hadj_m q) =
                SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ p₂) := by
              rw [← hqeq, ← hp_eq]
              exact treePath_unique hT.isTree hfull_path
            have hsup_eq := congrArg SimpleGraph.Walk.support heq_walk
            simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup_eq
            have ha_eq : m.root = a := Sum.inl.inj hsup_eq.2.1
            have hc_eq : m.constr = c₁ := by
              have hq_sup := hsup_eq.2.2
              cases q <;> cases p₂ <;> simp only [SimpleGraph.Walk.support_nil,
                SimpleGraph.Walk.support_cons, List.cons.injEq] at hq_sup
              · rfl
              · exact Sum.inr.inj hq_sup.1
              · exact Sum.inr.inj hq_sup.1
              · exact Sum.inr.inj hq_sup.1
            exact FTreeBranchIdx.ext ha_eq hc_eq

/-- Claim 5 (`cl:homproduct`, `main.tex:865-871`): if `t ∈ c₀.varFinset` and `(t, c₀)` can be mapped
to `(d, c')`, then `Hom(T, t, c₀; D, d, c') = ∏_{m ∈ M} Hom(T_m, t_m; D, c'[s_m])`. -/
theorem homCountPointedConstraint_eq_prod {σ : RelSig.{u}} [Fintype σ.Rel]
    {τ : Type v} {δ : Type w} [Fintype τ] [Finite δ]
    (T : RelStruct σ τ) (hT : IsFTree T) (t : τ) (c₀ : Constraint T)
    (ht_mem : t ∈ c₀.varFinset)
    (D : RelStruct σ δ) (d : δ) (c' : Constraint D)
    (hmap : CanMapTo t c₀ d c') :
    homCountPointedConstraint T t c₀ D d c' =
      ∏ m : FTreeBranchIdx c₀,
        homCountPointed (branchStruct T hT c₀ m) (branchRoot T hT c₀ m) D
          (c'.tuple (Fin.cast (congrArg σ.arity hmap.sym_eq) (branchCoord c₀ m))) := by
  classical
  cases nonempty_fintype δ
  obtain ⟨hR, hcompat, hroot⟩ := (canMapTo_iff t c₀ d c').1 hmap
  simp only [homCountPointedConstraint, homCountPointed, Nat.card_eq_fintype_card]
  rw [← Fintype.card_pi]
  have hcast_eq : ∀ s : Fin (σ.arity c₀.sym),
      ∀ h : RelHom T D, h.mapConstraint c₀ = c' →
        h (c₀.tuple s) = c'.tuple (Fin.cast (congrArg σ.arity hR) s) := by
    intro s h hc
    cases c₀ with | mk R₁ t₁ => cases c' with | mk R₂ t₂ =>
    dsimp only [Constraint.sym_sigma] at hR
    subst hR
    have hteq : h ∘ t₁.1 = t₂.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hc).2)
    exact congrFun hteq s
  let target : ∀ a : {a : τ // a ∈ c₀.varFinset}, δ := fun a ↦
    c'.tuple (Fin.cast (congrArg σ.arity hR) ((c₀.mem_varFinset_iff a.1).1 a.2).choose)
  have htarget_eq : ∀ s : Fin (σ.arity c₀.sym),
      target ⟨c₀.tuple s, c₀.tuple_mem_varFinset s⟩ =
        c'.tuple (Fin.cast (congrArg σ.arity hR) s) := by
    intro s
    exact hcompat _ s ((c₀.mem_varFinset_iff (c₀.tuple s)).1 (c₀.tuple_mem_varFinset s)).choose_spec
  have hbranch_disj : ∀ (m : FTreeBranchIdx c₀) (a : τ), a ∈ c₀.varFinset → a ≠ m.root →
      (.inl a : τ ⊕ Constraint T) ∉ Branch hT.isTree (.inl m.root) (.inr m.constr) := by
    intro m a ha hne hmem
    rcases hmem with h | hreach
    · exact hne (Sum.inl.inj h)
    · have hc₀_adj1 : (factorGraph T).Adj (.inl m.root) (.inr c₀) :=
        (factorGraph_adj_inl_inr_iff T _ _).2 ((c₀.mem_varFinset_iff m.root).1 m.root_mem)
      have hc₀_adj2 : (factorGraph T).Adj (.inr c₀) (.inl a) :=
        (factorGraph_adj_inr_inl_iff T _ _).2 ((c₀.mem_varFinset_iff a).1 ha)
      have hpath :
          (SimpleGraph.Walk.cons hc₀_adj1 (SimpleGraph.Walk.cons hc₀_adj2 .nil)).IsPath := by
        refine SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)) ?_
        simp [hne.symm]
      have heq := (treePath_unique hT.isTree hpath).symm
      change (.inr m.constr : τ ⊕ Constraint T) ∈
        (treePath hT.isTree (.inl m.root) (.inl a)).support at hreach
      rw [heq] at hreach
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hreach
      rcases hreach with h | h | h
      · exact Sum.inr_ne_inl h
      · exact m.constr_ne (Sum.inr.inj h)
      · exact Sum.inr_ne_inl h
  refine Fintype.card_congr
    { toFun := fun ⟨h, _, hc⟩ m ↦
        ⟨{ toFun := fun x ↦ h x.1
           map_rel' := fun R tup htup ↦
             h.map_rel ((mem_branchStruct_iff T hT c₀ m R tup).1 htup).choose },
         by
           change h (branchRoot T hT c₀ m).1 = _
           rw [branchRoot_val, ← branchCoord_spec c₀ m]
           exact hcast_eq (branchCoord c₀ m) h hc⟩
      invFun := fun f ↦
        let g : τ → δ := fun x ↦
          if hx : x ∈ c₀.varFinset then target ⟨x, hx⟩
          else
            let huniq := branch_partition_path hT c₀ (z := .inl x) Sum.inl_ne_inr
              (fun a ha heq ↦ hx (Sum.inl.inj heq ▸ ha))
            (f huniq.choose).1 ⟨x, Or.inr huniq.choose_spec.1⟩
        have hg_var : ∀ a (ha : a ∈ c₀.varFinset), g a = target ⟨a, ha⟩ := by
          intro a ha; simp only [g, ha, ↓reduceDIte]
        have hg_branch : ∀ (m : FTreeBranchIdx c₀) (x : branchElem T hT c₀ m),
            g x.1 = (f m).1 x := by
          intro m ⟨x, hx⟩
          by_cases hxc : x ∈ c₀.varFinset
          · have hxeq : x = m.root := by
              by_contra hne
              exact hbranch_disj m x hxc hne hx
            subst hxeq
            rw [hg_var _ hxc]
            have h1 := (f m).2
            have hroot_eq : (⟨m.root, hx⟩ : branchElem T hT c₀ m) = branchRoot T hT c₀ m :=
              Subtype.ext rfl
            rw [hroot_eq]
            change target ⟨m.root, hxc⟩ = (f m).1 (branchRoot T hT c₀ m)
            have h2 := htarget_eq (branchCoord c₀ m)
            have hsub : (⟨m.root, hxc⟩ : {a : τ // a ∈ c₀.varFinset}) =
                ⟨c₀.tuple (branchCoord c₀ m), c₀.tuple_mem_varFinset (branchCoord c₀ m)⟩ :=
              Subtype.ext (branchCoord_spec c₀ m).symm
            rw [hsub]
            exact h2.trans h1.symm
          · simp only [g, hxc, ↓reduceDIte]
            set huniq := branch_partition_path hT c₀ (z := .inl x) Sum.inl_ne_inr
              (fun a ha heq ↦ hxc (Sum.inl.inj heq ▸ ha))
            have hxm : (.inl x : τ ⊕ Constraint T) ∈
                ReachVia hT.isTree (.inl m.root) (.inr m.constr) :=
              hx.resolve_left (fun heq ↦ hxc (Sum.inl.inj heq ▸ m.root_mem))
            have hmeq : huniq.choose = m := (huniq.choose_spec.2 m hxm).symm
            subst hmeq
            rfl
        have hg_rel : ∀ (R : σ.Rel) (tup : Fin (σ.arity R) → τ),
            tup ∈ T.rel R → (g ∘ tup) ∈ D.rel R := by
          intro R tup htup
          let c : Constraint T := Constraint.mk R tup htup
          by_cases hc0 : c = c₀
          · cases c₀ with | mk R₀ t₀ =>
            have hRR : R = R₀ := (Sigma.mk.inj hc0).1
            subst hRR
            have hteq : tup = t₀.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hc0).2)
            subst hteq
            cases c' with | mk R' t' =>
            dsimp only [Constraint.sym_sigma] at hR
            subst hR
            have hcomp : g ∘ t₀.1 = t'.1 := by
              ext s
              change g (t₀.1 s) = t'.1 s
              rw [hg_var (t₀.1 s) (Constraint.tuple_mem_varFinset ⟨R, t₀⟩ s)]
              exact htarget_eq s
            rw [hcomp]
            exact t'.2
          · have huniq := branch_partition_path hT c₀ (z := .inr c) (fun h ↦ hc0 (Sum.inr.inj h))
              (fun _ _ h ↦ Sum.inr_ne_inl h)
            let m := huniq.choose
            have hcm : (.inr c : τ ⊕ Constraint T) ∈
                ReachVia hT.isTree (.inl m.root) (.inr m.constr) :=
              huniq.choose_spec.1
            have hmem_tup : ∀ i, (.inl (tup i) : τ ⊕ Constraint T) ∈
                Branch hT.isTree (.inl m.root) (.inr m.constr) := fun i ↦
              adj_mem_branch_of_mem_reachVia hT.isTree (branch_adj m) hcm
                ((factorGraph_adj_inr_inl_iff T c (tup i)).2 ⟨i, rfl⟩)
            let btup : Fin (σ.arity R) → branchElem T hT c₀ m := fun i ↦ ⟨tup i, hmem_tup i⟩
            have hbtup : btup ∈ (branchStruct T hT c₀ m).rel R :=
              (mem_branchStruct_iff T hT c₀ m R btup).2 ⟨htup, hcm⟩
            have hcomp : g ∘ tup = (f m).1 ∘ btup := by
              ext i; exact hg_branch m (btup i)
            rw [hcomp]
            exact (f m).1.map_rel hbtup
        ⟨{ toFun := g, map_rel' := hg_rel },
         by
           obtain ⟨s₀, hs₀⟩ := (c₀.mem_varFinset_iff t).1 ht_mem
           change g t = d
           rw [← hs₀, hg_var _ (c₀.tuple_mem_varFinset s₀), htarget_eq s₀, hroot s₀ hs₀],
         by
           cases c₀ with | mk R₀ t₀ => cases c' with | mk R' t' =>
           dsimp only [Constraint.sym_sigma] at hR
           subst hR
           refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
           ext s
           change g (t₀.1 s) = t'.1 s
           rw [hg_var (t₀.1 s) (Constraint.tuple_mem_varFinset ⟨R₀, t₀⟩ s)]
           exact htarget_eq s⟩
      left_inv := fun ⟨h, _, hc⟩ ↦ by
        ext x
        dsimp only
        by_cases hx : x ∈ c₀.varFinset
        · simp only [hx, ↓reduceDIte]
          obtain ⟨s, hs⟩ := (c₀.mem_varFinset_iff x).1 hx
          subst hs
          exact (htarget_eq s).trans (hcast_eq s h hc).symm
        · simp only [hx, ↓reduceDIte]
          rfl
      right_inv := fun f ↦ by
        funext m
        apply Subtype.ext
        ext ⟨x, hx⟩
        change (if hx' : x ∈ c₀.varFinset then target ⟨x, hx'⟩
          else
            let huniq := branch_partition_path hT c₀ (z := .inl x) Sum.inl_ne_inr
              (fun a ha heq ↦ hx' (Sum.inl.inj heq ▸ ha))
            (f huniq.choose).1 ⟨x, Or.inr huniq.choose_spec.1⟩) = (f m).1 ⟨x, hx⟩
        by_cases hxc : x ∈ c₀.varFinset
        · have hxeq : x = m.root := by
            by_contra hne
            exact hbranch_disj m x hxc hne hx
          subst hxeq
          simp only [hxc, ↓reduceDIte]
          have h1 := (f m).2
          have hroot_eq : (⟨m.root, hx⟩ : branchElem T hT c₀ m) = branchRoot T hT c₀ m :=
            Subtype.ext rfl
          rw [hroot_eq]
          have hsub : (⟨m.root, hxc⟩ : {a : τ // a ∈ c₀.varFinset}) =
              ⟨c₀.tuple (branchCoord c₀ m), c₀.tuple_mem_varFinset (branchCoord c₀ m)⟩ :=
            Subtype.ext (branchCoord_spec c₀ m).symm
          rw [hsub]
          exact (htarget_eq (branchCoord c₀ m)).trans h1.symm
        · simp only [hxc, ↓reduceDIte]
          set huniq := branch_partition_path hT c₀ (z := .inl x) Sum.inl_ne_inr
            (fun a ha heq ↦ hxc (Sum.inl.inj heq ▸ ha))
          have hxm : (.inl x : τ ⊕ Constraint T) ∈
              ReachVia hT.isTree (.inl m.root) (.inr m.constr) :=
            hx.resolve_left (fun heq ↦ hxc (Sum.inl.inj heq ▸ m.root_mem))
          have hmeq : huniq.choose = m := (huniq.choose_spec.2 m hxm).symm
          subst hmeq
          rfl }

end Papers.arxiv_2107_02956
