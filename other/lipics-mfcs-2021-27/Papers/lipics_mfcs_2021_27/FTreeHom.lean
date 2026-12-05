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

public import Papers.lipics_mfcs_2021_27.FTreeBasics
public import Papers.lipics_mfcs_2021_27.FractionalIso

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Theorem 2 `(3) → (4)`: Common Equitable Partition Implies Equal Ftree Homomorphism Counts

Proves that any two finite relational structures admitting a common equitable partition have
identical homomorphism counts from every finite `σ`-ftree
(`homCount_eq_of_hasCommonEquitablePartition`).
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

private theorem cast_fin_trans {σ : RelSignature.{u}} {R₁ R₂ R₃ : σ.Rel}
    (h₁ : R₁ = R₂) (h₂ : R₂ = R₃) (i : Fin (σ.arity R₁)) :
    (h₂ ▸ (h₁ ▸ i) : Fin (σ.arity R₃)) = ((h₁.trans h₂) ▸ i) := by
  subst h₁; subst h₂; rfl

private theorem cast_fin_symm_self {σ : RelSignature.{u}} {R₁ R₂ : σ.Rel}
    (h : R₁ = R₂) (i : Fin (σ.arity R₁)) :
    (h.symm ▸ (h ▸ i) : Fin (σ.arity R₁)) = i := by
  subst h; rfl

private theorem cast_fin_self_symm {σ : RelSignature.{u}} {R₁ R₂ : σ.Rel}
    (h : R₁ = R₂) (i : Fin (σ.arity R₂)) :
    (h ▸ (h.symm ▸ i) : Fin (σ.arity R₂)) = i := by
  subst h; rfl

private theorem walk_concat_snd {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (hp : ¬p.Nil) (h : G.Adj b c) :
    (p.concat h).snd = p.snd := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons _ _ => simp

private theorem walk_not_nil_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hne : a ≠ b) : ¬p.Nil := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => intro h; cases h

/-- Constraints in the same equitable partition class have identical relation symbol, tuple
equality pattern, and coordinate vertex classes. -/
private theorem equitable_constraint_props {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    {m n : ℕ} {pA : α → Fin m} {pB : β → Fin m}
    {qA : Constraint A → Fin n} {qB : Constraint B → Fin n}
    {dParam : Fin n → Fin m → Label σ → ℕ}
    (hdA : ∀ j c i l, qA c = j → Nat.card {a : α // pA a = i ∧ HasLabel A a c l} = dParam j i l)
    (hdB : ∀ j c i l, qB c = j → Nat.card {b : β // pB b = i ∧ HasLabel B b c l} = dParam j i l)
    {j : Fin n} (cA : Constraint A) (cB : Constraint B)
    (hcA : qA cA = j) (hcB : qB cB = j) :
    ∃ hR : cA.rel = cB.rel,
      (∀ u v : Fin (σ.arity cA.rel), cA.tuple u = cA.tuple v ↔
        cB.tuple (hR ▸ u) = cB.tuple (hR ▸ v)) ∧
      (∀ u : Fin (σ.arity cA.rel), pA (cA.tuple u) = pB (cB.tuple (hR ▸ u))) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hfiber : ∀ (u : Fin (σ.arity cA.rel)),
      let S : Finset (Fin (σ.arity cA.rel)) := Finset.univ.filter fun v ↦ cA.tuple v = cA.tuple u
      ∃ b : β, pB b = pA (cA.tuple u) ∧ HasLabel B b cB ⟨cA.rel, S⟩ := by
    intro u S
    have hlabA : HasLabel A (cA.tuple u) cA ⟨cA.rel, S⟩ :=
      hasLabel_iff.2 ⟨rfl, fun v ↦ by simp [S]⟩
    have hpos : 0 < dParam j (pA (cA.tuple u)) ⟨cA.rel, S⟩ := by
      rw [← hdA j cA (pA (cA.tuple u)) ⟨cA.rel, S⟩ hcA, Nat.card_eq_fintype_card,
        Fintype.card_pos_iff]
      exact ⟨⟨cA.tuple u, rfl, hlabA⟩⟩
    rw [← hdB j cB (pA (cA.tuple u)) ⟨cA.rel, S⟩ hcB, Nat.card_eq_fintype_card,
      Fintype.card_pos_iff] at hpos
    obtain ⟨⟨b, hpb, hlabB⟩⟩ := hpos
    exact ⟨b, hpb, hlabB⟩
  have h0 : 0 < σ.arity cA.rel := σ.arity_pos cA.rel
  obtain ⟨b₀, _, hlab₀⟩ := hfiber ⟨0, h0⟩
  obtain ⟨hR_symm, _⟩ := hasLabel_iff.1 hlab₀
  have hR : cA.rel = cB.rel := hR_symm.symm
  refine ⟨hR, ?_, ?_⟩
  · intro u v
    obtain ⟨b, _, hlab⟩ := hfiber u
    obtain ⟨hR', hpos⟩ := hasLabel_iff.1 hlab
    dsimp only at hR'
    have hEqR : hR' = hR.symm := Subsingleton.elim _ _
    have hu_mem : u ∈ Finset.univ.filter (fun w ↦ cA.tuple w = cA.tuple u) := by simp
    have hb_eq : cB.tuple (hR ▸ u) = b := by
      have hpu := (hpos (hR ▸ u)).2
      have hcast : (hR' ▸ (hR ▸ u : Fin (σ.arity cB.rel)) : Fin (σ.arity cA.rel)) = u := by
        rw [hEqR]; exact cast_fin_symm_self hR u
      exact hpu (hcast.symm ▸ hu_mem)
    have hpv := hpos (hR ▸ v)
    have hcastv : (hR' ▸ (hR ▸ v : Fin (σ.arity cB.rel)) : Fin (σ.arity cA.rel)) = v := by
      rw [hEqR]; exact cast_fin_symm_self hR v
    rw [hcastv] at hpv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpv
    rw [hb_eq, eq_comm, ← hpv, eq_comm]
  · intro u
    obtain ⟨b, hpb, hlab⟩ := hfiber u
    obtain ⟨hR', hpos⟩ := hasLabel_iff.1 hlab
    dsimp only at hR'
    have hEqR : hR' = hR.symm := Subsingleton.elim _ _
    have hu_mem : u ∈ Finset.univ.filter (fun w ↦ cA.tuple w = cA.tuple u) := by simp
    have hb_eq : cB.tuple (hR ▸ u) = b := by
      have hpu := (hpos (hR ▸ u)).2
      have hcast : (hR' ▸ (hR ▸ u : Fin (σ.arity cB.rel)) : Fin (σ.arity cA.rel)) = u := by
        rw [hEqR]; exact cast_fin_symm_self hR u
      exact hpu (hcast.symm ▸ hu_mem)
    rw [hb_eq, hpb]

/-- Number of constraints in class `j` whose `S₀`-coordinates all equal `a` depends only on
`pA a`, `j`, `R`, and `S₀`. -/
private theorem card_constraints_matching_coords {σ : RelSignature.{u}}
    {α : Type v} {A : RelStructure σ α}
    {m n : ℕ} {pA : α → Fin m} {qA : Constraint A → Fin n}
    {cParam : Fin m → Fin n → Label σ → ℕ}
    (hcA : ∀ i a j l, pA a = i → Nat.card {c : Constraint A // qA c = j ∧ HasLabel A a c l} =
      cParam i j l)
    (i : Fin m) (a : α) (hpa : pA a = i) (j : Fin n)
    (R : σ.Rel) (S₀ : Finset (Fin (σ.arity R))) :
    Nat.card {c : Constraint A // qA c = j ∧ ∃ hR : c.rel = R,
      ∀ u ∈ S₀, c.tuple (hR.symm ▸ u) = a} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (σ.arity R)))).filter (fun S ↦ S₀ ⊆ S),
        cParam i j ⟨R, S⟩ := by
  classical
  cases nonempty_fintype σ.Rel
  have e : {c : Constraint A // qA c = j ∧ ∃ hR : c.rel = R,
        ∀ u ∈ S₀, c.tuple (hR.symm ▸ u) = a} ≃
      Σ S : {S : Finset (Fin (σ.arity R)) // S₀ ⊆ S},
        {c : Constraint A // qA c = j ∧ HasLabel A a c ⟨R, S.1⟩} :=
    { toFun := fun ⟨c, hq, hex⟩ ↦
        let hR : c.rel = R := hex.choose
        let hcoord : ∀ u ∈ S₀, c.tuple (hR.symm ▸ u) = a := hex.choose_spec
        let Sc : Finset (Fin (σ.arity R)) :=
          Finset.univ.filter fun u ↦ c.tuple (hR.symm ▸ u) = a
        ⟨⟨Sc, fun u hu ↦ Finset.mem_filter.2 ⟨Finset.mem_univ u, hcoord u hu⟩⟩,
          ⟨c, hq, hasLabel_iff.2 ⟨hR, fun u ↦ by
            simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [cast_fin_symm_self hR u]⟩⟩⟩
      invFun := fun ⟨⟨S, hsub⟩, ⟨c, hq, hlab⟩⟩ ↦
        ⟨c, hq, by
          obtain ⟨hR, hpos⟩ := hasLabel_iff.1 hlab
          refine ⟨hR, fun u hu ↦ ?_⟩
          have hpu := (hpos (hR.symm ▸ u)).2
          rw [cast_fin_self_symm hR u] at hpu
          exact hpu (hsub hu)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨S, hsub⟩, ⟨c, hq, hlab⟩⟩ ↦ by
        obtain ⟨hR, hpos⟩ := hasLabel_iff.1 hlab
        have hSeq : Finset.univ.filter
            (fun u : Fin (σ.arity R) ↦ c.tuple (hR.symm ▸ u) = a) = S := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hpu := hpos (hR.symm ▸ u)
          rw [cast_fin_self_symm hR u] at hpu
          exact hpu
        refine Sigma.ext (Subtype.ext hSeq) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hSeq])).2 rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h1 : ∑ S : {S : Finset (Fin (σ.arity R)) // S₀ ⊆ S},
        Fintype.card {c : Constraint A // qA c = j ∧ HasLabel A a c ⟨R, S.1⟩} =
      ∑ S : {S : Finset (Fin (σ.arity R)) // S₀ ⊆ S}, cParam i j ⟨R, S.1⟩ := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact hcA i a j ⟨R, S.1⟩ hpa
  rw [h1]
  exact (Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin (σ.arity R)) ↦ S₀ ⊆ S)
    (p := fun S ↦ S₀ ⊆ S) (fun _ ↦ by simp) (fun S ↦ cParam i j ⟨R, S⟩)).symm

/-- Decomposition of rooted homomorphisms from an ftree `T` across a root-adjacent constraint
`c₀` and its disjoint branches `Tu u`. -/
private theorem homAt_branch_decomp {σ : RelSignature.{u}}
    {γ : Type*} [Fintype γ] [DecidableEq γ] {T : RelStructure σ γ}
    (r : γ) (c₀ : Constraint T) (hr_mem : r ∈ constraintVars c₀)
    (branch : ∀ w : γ ⊕ Constraint T, w ≠ .inr c₀ → ↥(constraintVars c₀))
    (hbranch_root : ∀ u : ↥(constraintVars c₀), branch (.inl u.1) Sum.inl_ne_inr = u)
    (hbranch_adj : ∀ {w₁ w₂ : γ ⊕ Constraint T} (h₁ : w₁ ≠ .inr c₀) (h₂ : w₂ ≠ .inr c₀),
      (factorGraph T).Adj w₁ w₂ → branch w₁ h₁ = branch w₂ h₂)
    (posOf : ↥(constraintVars c₀) → Fin (σ.arity c₀.rel))
    (hposOf : ∀ u, c₀.tuple (posOf u) = u.1)
    {δ : Type*} [Finite δ] (X : RelStructure σ δ) (x : δ) :
    let Tu : ∀ u : ↥(constraintVars c₀),
        RelStructure σ {v : γ // branch (.inl v) Sum.inl_ne_inr = u} :=
      fun u ↦
        { rel := fun R ↦ by
            classical
            exact Finset.univ.filter fun t :
                Fin (σ.arity R) → {v : γ // branch (.inl v) Sum.inl_ne_inr = u} ↦
              ∃ (hm : (fun i ↦ (t i).1) ∈ T.rel R),
                (⟨R, fun i ↦ (t i).1, hm⟩ : Constraint T) ≠ c₀ }
    let S_r : Finset (Fin (σ.arity c₀.rel)) := Finset.univ.filter fun t ↦ c₀.tuple t = r
    homAt T r X x =
      ∑ c : Constraint X,
        @dite ℕ (∃ hR : c.rel = c₀.rel,
          (∀ t ∈ S_r, c.tuple (hR.symm ▸ t) = x) ∧
          (∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
            c.tuple (hR.symm ▸ i₁) = c.tuple (hR.symm ▸ i₂))) (Classical.dec _)
          (fun h ↦ ∏ u : ↥(constraintVars c₀),
            homAt (Tu u) ⟨u.1, hbranch_root u⟩ X (c.tuple (h.choose.symm ▸ posOf u)))
          (fun _ ↦ 0) := by
  classical
  cases nonempty_fintype δ
  intro Tu S_r
  let P (cX : Constraint X) : Prop :=
    ∃ hR : cX.rel = c₀.rel,
      (∀ t ∈ S_r, cX.tuple (hR.symm ▸ t) = x) ∧
      (∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
        cX.tuple (hR.symm ▸ i₁) = cX.tuple (hR.symm ▸ i₂))
  let ValidC := {cX : Constraint X // P cX}
  have hfin_hom : ∀ u : ↥(constraintVars c₀), Finite (RelHom (Tu u) X) := fun u ↦
    Finite.of_injective (fun h : RelHom (Tu u) X ↦ (h : _ → δ))
      (fun h₁ h₂ heq ↦ by ext v; exact congrFun heq v)
  rw [homAt_eq_card]
  have e : {h : RelHom T X // h r = x} ≃
      Σ c : ValidC,
        ∀ u : ↥(constraintVars c₀),
          {h_u : RelHom (Tu u) X //
            h_u ⟨u.1, hbranch_root u⟩ = c.1.tuple (c.2.choose.symm ▸ posOf u)} :=
    { toFun := fun ⟨h, hr⟩ ↦
        let cX : Constraint X := ⟨c₀.rel, h ∘ c₀.tuple, h.map_rel c₀.mem⟩
        have hcX : P cX :=
          ⟨rfl,
            fun t ht ↦ by
              have htr : c₀.tuple t = r := (Finset.mem_filter.1 ht).2
              change h (c₀.tuple t) = x
              rw [htr, hr],
            fun i₁ i₂ hi ↦ by
              change h (c₀.tuple i₁) = h (c₀.tuple i₂)
              rw [hi]⟩
        ⟨⟨cX, hcX⟩, fun u ↦
          ⟨⟨fun v ↦ h v.1, fun {R t} ht ↦ by
              have hmem : (fun i ↦ (t i).1) ∈ T.rel R := ((Finset.mem_filter.1 ht).2).1
              exact h.map_rel hmem⟩,
            by
              change h u.1 = h (c₀.tuple (hcX.choose.symm ▸ posOf u))
              have hR : hcX.choose = rfl := Subsingleton.elim _ _
              rw [hR, hposOf u]⟩⟩
      invFun := fun ⟨⟨cX, hcX⟩, hs⟩ ↦
        let f : γ → δ := fun v ↦ (hs (branch (.inl v) Sum.inl_ne_inr)).1 ⟨v, rfl⟩
        have hfeval : ∀ (v : γ) (u : ↥(constraintVars c₀))
            (hv : branch (.inl v) Sum.inl_ne_inr = u), f v = (hs u).1 ⟨v, hv⟩ := by
          intro v u hv
          subst hv
          rfl
        have hf_c₀ : ∀ i : Fin (σ.arity c₀.rel),
            f (c₀.tuple i) = cX.tuple (hcX.choose.symm ▸ i) := by
          intro i
          let u : ↥(constraintVars c₀) := ⟨c₀.tuple i, tuple_mem_constraintVars c₀ i⟩
          rw [hfeval (c₀.tuple i) u (hbranch_root u), (hs u).2]
          exact hcX.choose_spec.2 (posOf u) i (hposOf u)
        have hfr : f r = x := by
          let u_r : ↥(constraintVars c₀) := ⟨r, hr_mem⟩
          have hpos_r : c₀.tuple (posOf u_r) = r := hposOf u_r
          have hmem_Sr : posOf u_r ∈ S_r := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos_r⟩
          rw [← hpos_r, hf_c₀ (posOf u_r)]
          exact hcX.choose_spec.1 (posOf u_r) hmem_Sr
        have hf_hom : ∀ {R : σ.Rel} {t : Fin (σ.arity R) → γ}, t ∈ T.rel R → f ∘ t ∈ X.rel R := by
          intro R t ht
          let cT : Constraint T := ⟨R, t, ht⟩
          by_cases hcT : cT = c₀
          · cases c₀ with | mk R₀ t₀ m₀ =>
            have hR0 : R = R₀ := congrArg Constraint.rel hcT
            subst hR0
            have ht0 : t = t₀ := by injection hcT
            subst ht0
            have hR_cX : cX.rel = R := hcX.choose
            cases cX with | mk RX tX mX =>
            dsimp only at hR_cX
            subst hR_cX
            have hcomp : f ∘ t = tX := funext fun i ↦ by
              simpa only [Function.comp_apply] using hf_c₀ i
            rw [hcomp]
            exact mX
          · have hcT_ne : (Sum.inr cT : γ ⊕ Constraint T) ≠ .inr c₀ :=
              fun h ↦ hcT (Sum.inr.inj h)
            let u := branch (.inr cT) hcT_ne
            have hcoord : ∀ i : Fin (σ.arity R), branch (.inl (t i)) Sum.inl_ne_inr = u := by
              intro i
              have hadj : (factorGraph T).Adj (.inl (t i)) (.inr cT) :=
                (factorGraph_adj_inl_inr T _ _).2 ⟨i, rfl⟩
              exact hbranch_adj Sum.inl_ne_inr hcT_ne hadj
            let t' : Fin (σ.arity R) → {v : γ // branch (.inl v) Sum.inl_ne_inr = u} :=
              fun i ↦ ⟨t i, hcoord i⟩
            have ht'_mem : t' ∈ (Tu u).rel R :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ht, hcT⟩⟩
            have hcomp : f ∘ t = (hs u).1 ∘ t' := funext fun i ↦ hfeval (t i) u (hcoord i)
            rw [hcomp]
            exact (hs u).1.map_rel ht'_mem
        ⟨⟨f, hf_hom⟩, hfr⟩
      left_inv := fun ⟨h, hr⟩ ↦ by
        apply Subtype.ext; ext v; rfl
      right_inv := fun ⟨⟨cX, hcX⟩, hs⟩ ↦ by
        have hfeval : ∀ (v : γ) (u : ↥(constraintVars c₀))
            (hv : branch (.inl v) Sum.inl_ne_inr = u),
            (hs (branch (.inl v) Sum.inl_ne_inr)).1 ⟨v, rfl⟩ = (hs u).1 ⟨v, hv⟩ := by
          intro v u hv
          subst hv
          rfl
        have hc_eq : (⟨c₀.rel,
            (fun v ↦ (hs (branch (.inl v) Sum.inl_ne_inr)).1 ⟨v, rfl⟩) ∘ c₀.tuple,
            by
              have hR_cX : cX.rel = c₀.rel := hcX.choose
              cases cX with | mk RX tX mX =>
              dsimp only at hR_cX
              subst hR_cX
              have hcomp : (fun v ↦ (hs (branch (.inl v) Sum.inl_ne_inr)).1 ⟨v, rfl⟩) ∘ c₀.tuple =
                  tX := funext fun i ↦ by
                let u : ↥(constraintVars c₀) := ⟨c₀.tuple i, tuple_mem_constraintVars c₀ i⟩
                rw [Function.comp_apply, hfeval (c₀.tuple i) u (hbranch_root u), (hs u).2]
                exact hcX.choose_spec.2 (posOf u) i (hposOf u)
              rw [hcomp]; exact mX⟩ : Constraint X) = cX := by
          have hR_cX : cX.rel = c₀.rel := hcX.choose
          cases cX with | mk RX tX mX =>
          dsimp only at hR_cX
          subst hR_cX
          ext
          · rfl
          · refine heq_of_eq (funext fun i ↦ ?_)
            let u : ↥(constraintVars c₀) := ⟨c₀.tuple i, tuple_mem_constraintVars c₀ i⟩
            dsimp only [Function.comp_apply]
            rw [hfeval (c₀.tuple i) u (hbranch_root u), (hs u).2]
            exact hcX.choose_spec.2 (posOf u) i (hposOf u)
        refine Sigma.ext (Subtype.ext hc_eq) ?_
        refine Function.hfunext rfl fun u₁ u₂ hu ↦ ?_
        cases hu
        refine (Subtype.heq_iff_coe_eq (fun h_u ↦ ?_)).2 (by
          ext ⟨v, hv⟩
          exact hfeval v u₁ hv)
        change h_u ⟨u₁.1, hbranch_root u₁⟩ =
          (hs (branch (.inl (c₀.tuple (posOf u₁))) Sum.inl_ne_inr)).1
            ⟨c₀.tuple (posOf u₁), rfl⟩ ↔ _
        rw [hposOf u₁, hfeval u₁.1 u₁ (hbranch_root u₁), (hs u₁).2] }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hsum_val : ∑ c : ValidC,
        Nat.card (∀ u : ↥(constraintVars c₀),
          {h_u : RelHom (Tu u) X //
            h_u ⟨u.1, hbranch_root u⟩ = c.1.tuple (c.2.choose.symm ▸ posOf u)}) =
      ∑ c : ValidC, ∏ u : ↥(constraintVars c₀),
        homAt (Tu u) ⟨u.1, hbranch_root u⟩ X (c.1.tuple (c.2.choose.symm ▸ posOf u)) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [homAt_eq_card]
  rw [hsum_val]
  have hpart : ∑ c : Constraint X,
        @dite ℕ (P c) (Classical.dec _)
          (fun h ↦ ∏ u : ↥(constraintVars c₀),
            homAt (Tu u) ⟨u.1, hbranch_root u⟩ X (c.tuple (h.choose.symm ▸ posOf u)))
          (fun _ ↦ 0) =
      ∑ c : ValidC, ∏ u : ↥(constraintVars c₀),
        homAt (Tu u) ⟨u.1, hbranch_root u⟩ X (c.1.tuple (c.2.choose.symm ▸ posOf u)) := by
    have hfilt : ∑ c : Constraint X,
        @dite ℕ (P c) (Classical.dec _)
          (fun h ↦ ∏ u : ↥(constraintVars c₀),
            homAt (Tu u) ⟨u.1, hbranch_root u⟩ X (c.tuple (h.choose.symm ▸ posOf u)))
          (fun _ ↦ 0) =
        ∑ c ∈ Finset.univ.filter P,
          @dite ℕ (P c) (Classical.dec _)
            (fun h ↦ ∏ u : ↥(constraintVars c₀),
              homAt (Tu u) ⟨u.1, hbranch_root u⟩ X (c.tuple (h.choose.symm ▸ posOf u)))
            (fun _ ↦ 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : P c
      · dsimp only [P] at h ⊢
        simp only [h, dite_true, ite_true]
      · dsimp only [P] at h ⊢
        simp only [h, dite_false, ite_false]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (c : ValidC) _ ↦ c.1) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c.2⟩
    · intro c₁ _ c₂ _ h; exact Subtype.ext h
    · intro c hc; exact ⟨⟨c, (Finset.mem_filter.1 hc).2⟩, Finset.mem_univ _, rfl⟩
    · intro c _; simp [c.2]
  exact hpart.symm

/-- Core inductive lemma for Theorem 2 `(3) → (4)`: for every finite ftree `T` and root `r`,
the rooted homomorphism count `homAt T r A a` (resp. `B b`) depends only on the vertex partition
class `pA a` (resp. `pB b`) of a common equitable partition. -/
private theorem exists_homAt_eq_of_commonEquitablePartition {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    {m n : ℕ} {pA : α → Fin m} {pB : β → Fin m}
    {qA : Constraint A → Fin n} {qB : Constraint B → Fin n}
    {cParam : Fin m → Fin n → Label σ → ℕ}
    {dParam : Fin n → Fin m → Label σ → ℕ}
    (hqCard : ∀ j, Nat.card {c : Constraint A // qA c = j} =
      Nat.card {c : Constraint B // qB c = j})
    (hcA : ∀ i a j l, pA a = i → Nat.card {c : Constraint A // qA c = j ∧ HasLabel A a c l} =
      cParam i j l)
    (hcB : ∀ i b j l, pB b = i → Nat.card {c : Constraint B // qB c = j ∧ HasLabel B b c l} =
      cParam i j l)
    (hdA : ∀ j c i l, qA c = j → Nat.card {a : α // pA a = i ∧ HasLabel A a c l} = dParam j i l)
    (hdB : ∀ j c i l, qB c = j → Nat.card {b : β // pB b = i ∧ HasLabel B b c l} = dParam j i l) :
    ∀ (M : ℕ) (γ : Type max u v w) [Finite γ] (T : RelStructure σ γ),
      Nat.card (Constraint T) ≤ M → IsFTree T → ∀ (r : γ),
      ∃ f : Fin m → ℕ, (∀ a : α, homAt T r A a = f (pA a)) ∧
        (∀ b : β, homAt T r B b = f (pB b)) := by
  classical
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype α
  cases nonempty_fintype β
  intro M
  induction M with
  | zero =>
    intro γ _ T hcard hT r
    cases nonempty_fintype γ
    rw [Nat.card_eq_fintype_card] at hcard
    have hCempty : IsEmpty (Constraint T) :=
      Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hcard)
    have hsub : ∀ u : γ, u = r := fun u ↦ by
      obtain ⟨p⟩ := (isFTree_iff.1 hT).connected (.inl u) (.inl r)
      cases p with
      | nil => rfl
      | @cons _ v _ hadj _ =>
        cases v with
        | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ hadj).elim
        | inr c => exact (hCempty.false c).elim
    refine ⟨fun _ ↦ 1, fun a ↦ ?_, fun b ↦ ?_⟩
    · rw [homAt_eq_card]
      have e : {h : RelHom T A // h r = a} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨⟨fun _ ↦ a, fun {_ _} ht ↦ (hCempty.false ⟨_, _, ht⟩).elim⟩, rfl⟩
          left_inv := fun ⟨h, hr⟩ ↦ by apply Subtype.ext; ext u; change a = h u; rw [hsub u, hr]
          right_inv := fun ⟨⟩ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
    · rw [homAt_eq_card]
      have e : {h : RelHom T B // h r = b} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨⟨fun _ ↦ b, fun {_ _} ht ↦ (hCempty.false ⟨_, _, ht⟩).elim⟩, rfl⟩
          left_inv := fun ⟨h, hr⟩ ↦ by apply Subtype.ext; ext u; change b = h u; rw [hsub u, hr]
          right_inv := fun ⟨⟩ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  | succ M ih =>
    intro γ _ T hcard hT r
    cases nonempty_fintype γ
    rw [Nat.card_eq_fintype_card] at hcard
    by_cases hC0 : Fintype.card (Constraint T) = 0
    · exact ih γ T (by rw [Nat.card_eq_fintype_card]; omega) hT r
    · have hCpos : 0 < Fintype.card (Constraint T) := Nat.pos_of_ne_zero hC0
      obtain ⟨c_any⟩ := Fintype.card_pos_iff.1 hCpos
      have htree : (factorGraph T).IsTree := isFTree_iff.1 hT
      obtain ⟨p_rc⟩ := htree.connected (.inl r) (.inr c_any)
      have hp_ne : ¬p_rc.Nil := walk_not_nil_of_ne p_rc Sum.inl_ne_inr
      have hadj_rc : (factorGraph T).Adj (.inl r) p_rc.snd := p_rc.adj_snd hp_ne
      cases hsnd : p_rc.snd with
      | inl _ =>
        rw [hsnd] at hadj_rc
        exact (not_factorGraph_adj_inl_inl T _ _ hadj_rc).elim
      | inr c₀ =>
        rw [hsnd] at hadj_rc
        have hr_mem : r ∈ constraintVars c₀ := by
          obtain ⟨i, hi⟩ := (factorGraph_adj_inl_inr T r c₀).1 hadj_rc
          rw [← hi]
          exact tuple_mem_constraintVars c₀ i
        have huniq := (SimpleGraph.isTree_iff_existsUnique_path.1 htree).2
        let pathFrom : ∀ w : γ ⊕ Constraint T, (factorGraph T).Walk (.inr c₀) w :=
          fun w ↦ (huniq (.inr c₀) w).choose
        have hpath_isPath : ∀ w, (pathFrom w).IsPath := fun w ↦ (huniq (.inr c₀) w).choose_spec.1
        have hpath_uniq : ∀ w (p : (factorGraph T).Walk (.inr c₀) w), p.IsPath → p = pathFrom w :=
          fun w p hp ↦ (huniq (.inr c₀) w).choose_spec.2 p hp
        have hbranch_aux : ∀ w : γ ⊕ Constraint T, w ≠ .inr c₀ →
            ∃ u : ↥(constraintVars c₀), (pathFrom w).snd = .inl u.1 := by
          intro w hw
          have hne : ¬(pathFrom w).Nil := walk_not_nil_of_ne (pathFrom w) hw.symm
          have hadj := (pathFrom w).adj_snd hne
          cases hs : (pathFrom w).snd with
          | inr _ =>
            rw [hs] at hadj
            exact (not_factorGraph_adj_inr_inr T _ _ hadj).elim
          | inl u =>
            rw [hs] at hadj
            obtain ⟨i, hi⟩ := (factorGraph_adj_inr_inl T c₀ u).1 hadj
            exact ⟨⟨u, hi ▸ tuple_mem_constraintVars c₀ i⟩, rfl⟩
        let branch : ∀ w : γ ⊕ Constraint T, w ≠ .inr c₀ → ↥(constraintVars c₀) :=
          fun w hw ↦ (hbranch_aux w hw).choose
        have hbranch_snd : ∀ w hw, (pathFrom w).snd = .inl (branch w hw).1 :=
          fun w hw ↦ (hbranch_aux w hw).choose_spec
        have hbranch_root : ∀ u : ↥(constraintVars c₀),
            branch (.inl u.1) Sum.inl_ne_inr = u := by
          intro u
          obtain ⟨i, hi⟩ := mem_constraintVars_iff.1 u.2
          have hadj : (factorGraph T).Adj (.inr c₀) (.inl u.1) :=
            (factorGraph_adj_inr_inl T c₀ u.1).2 ⟨i, hi⟩
          have hp_eq : pathFrom (.inl u.1) = SimpleGraph.Walk.cons hadj .nil :=
            (hpath_uniq (.inl u.1) (.cons hadj .nil) (SimpleGraph.Walk.IsPath.of_adj hadj)).symm
          have hsnd := hbranch_snd (.inl u.1) Sum.inl_ne_inr
          rw [hp_eq] at hsnd
          exact Subtype.ext (Sum.inl.inj hsnd).symm
        have hbranch_adj : ∀ {w₁ w₂ : γ ⊕ Constraint T} (h₁ : w₁ ≠ .inr c₀) (h₂ : w₂ ≠ .inr c₀),
            (factorGraph T).Adj w₁ w₂ → branch w₁ h₁ = branch w₂ h₂ := by
          intro w₁ w₂ h₁ h₂ hadj
          by_cases hmem : w₂ ∈ (pathFrom w₁).support
          · have hcat : pathFrom w₁ = (pathFrom w₂).concat hadj.symm :=
              htree.isAcyclic.path_concat (hpath_isPath w₂) (hpath_isPath w₁) hadj.symm hmem
            have hne₂ : ¬(pathFrom w₂).Nil := walk_not_nil_of_ne (pathFrom w₂) h₂.symm
            have hsnd_eq := walk_concat_snd (pathFrom w₂) hne₂ hadj.symm
            have heq := hbranch_snd w₁ h₁
            rw [hcat, hsnd_eq, hbranch_snd w₂ h₂] at heq
            exact Subtype.ext (Sum.inl.inj heq).symm
          · have hcat : pathFrom w₂ = (pathFrom w₁).concat hadj :=
              (hpath_uniq w₂ ((pathFrom w₁).concat hadj) ((hpath_isPath w₁).concat hmem hadj)).symm
            have hne₁ : ¬(pathFrom w₁).Nil := walk_not_nil_of_ne (pathFrom w₁) h₁.symm
            have hsnd_eq := walk_concat_snd (pathFrom w₁) hne₁ hadj
            have heq := hbranch_snd w₂ h₂
            rw [hcat, hsnd_eq, hbranch_snd w₁ h₁] at heq
            exact Subtype.ext (Sum.inl.inj heq)
        let VBranch (u : ↥(constraintVars c₀)) : Type max u v w :=
          {v : γ // branch (.inl v) Sum.inl_ne_inr = u}
        let Tu (u : ↥(constraintVars c₀)) : RelStructure σ (VBranch u) :=
          { rel := fun R ↦ Finset.univ.filter fun t : Fin (σ.arity R) → VBranch u ↦
              ∃ (hm : (fun i ↦ (t i).1) ∈ T.rel R),
                (⟨R, fun i ↦ (t i).1, hm⟩ : Constraint T) ≠ c₀ }
        have hTu_tree : ∀ u : ↥(constraintVars c₀), IsFTree (Tu u) := by
          intro u
          rw [isFTree_iff]
          let S_u : Set (γ ⊕ Constraint T) := {w | ∃ hw : w ≠ .inr c₀, branch w hw = u}
          have hmem_Tu : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → VBranch u),
              t ∈ (Tu u).rel R ↔ ∃ (hm : (fun i ↦ (t i).1) ∈ T.rel R),
                (⟨R, fun i ↦ (t i).1, hm⟩ : Constraint T) ≠ c₀ := fun R t ↦ by
            simp [Tu]
          let toS : VBranch u ⊕ Constraint (Tu u) → ↥S_u
            | .inl v => ⟨.inl v.1, ⟨Sum.inl_ne_inr, v.2⟩⟩
            | .inr c =>
                let hc := (hmem_Tu c.rel c.tuple).1 c.mem
                let cT : Constraint T := ⟨c.rel, fun i ↦ (c.tuple i).1, hc.1⟩
                have hcT_ne : (Sum.inr cT : γ ⊕ Constraint T) ≠ .inr c₀ :=
                  fun h ↦ hc.2 (Sum.inr.inj h)
                have h0 : 0 < σ.arity c.rel := σ.arity_pos c.rel
                have hadj0 : (factorGraph T).Adj (.inl (c.tuple ⟨0, h0⟩).1) (.inr cT) :=
                  (factorGraph_adj_inl_inr T _ _).2 ⟨⟨0, h0⟩, rfl⟩
                have hbr : branch (.inr cT) hcT_ne = u :=
                  (hbranch_adj Sum.inl_ne_inr hcT_ne hadj0).symm.trans (c.tuple ⟨0, h0⟩).2
                ⟨.inr cT, ⟨hcT_ne, hbr⟩⟩
          let fromS : ↥S_u → VBranch u ⊕ Constraint (Tu u) := fun ⟨w, hw_ex⟩ ↦
            Sum.casesOn (motive := fun w ↦ w ∈ S_u → VBranch u ⊕ Constraint (Tu u)) w
              (fun v hv ↦ .inl ⟨v, hv.choose_spec⟩)
              (fun c hc ↦ .inr ⟨c.rel,
                fun i ↦ ⟨c.tuple i,
                  (hbranch_adj Sum.inl_ne_inr hc.choose
                    ((factorGraph_adj_inl_inr T _ _).2 ⟨i, rfl⟩)).trans hc.choose_spec⟩,
                (hmem_Tu c.rel _).2 ⟨c.mem, fun h ↦ hc.choose (congrArg Sum.inr h)⟩⟩)
              hw_ex
          let iso_u : factorGraph (Tu u) ≃g (factorGraph T).induce S_u :=
            { toFun := toS
              invFun := fromS
              left_inv := fun z ↦ by
                cases z with
                | inl v => rfl
                | inr c => rfl
              right_inv := fun ⟨w, hw, hbr⟩ ↦ by
                cases w with
                | inl v => rfl
                | inr c => rfl
              map_rel_iff' := fun {x y} ↦ by
                cases x <;> cases y
                · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, toS]
                  exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl T _ _ h).elim,
                    fun h ↦ (not_factorGraph_adj_inl_inl (Tu u) _ _ h).elim⟩
                · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, toS, factorGraph_adj_inl_inr]
                  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩,
                    fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩⟩
                · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, toS, factorGraph_adj_inr_inl]
                  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩,
                    fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩⟩
                · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, toS]
                  exact ⟨fun h ↦ (not_factorGraph_adj_inr_inr T _ _ h).elim,
                    fun h ↦ (not_factorGraph_adj_inr_inr (Tu u) _ _ h).elim⟩ }
          rw [iso_u.isTree_iff]
          have hreach_u : ∀ (z : ↥S_u),
              ((factorGraph T).induce S_u).Reachable
                ⟨.inl u.1, ⟨Sum.inl_ne_inr, hbranch_root u⟩⟩ z := by
            rintro ⟨w, hw, hbr⟩
            have hne : ¬(pathFrom w).Nil := walk_not_nil_of_ne (pathFrom w) hw.symm
            cases hp : pathFrom w with
            | nil => rw [hp] at hne; exact (hne .nil).elim
            | @cons _ z₁ _ hadj_c w_tail =>
              have hz₁ : z₁ = .inl u.1 := by
                have hs := hbranch_snd w hw
                rw [hp, SimpleGraph.Walk.snd_cons] at hs
                exact hs.trans (congrArg Sum.inl (congrArg Subtype.val hbr))
              subst hz₁
              have htail_in : ∀ z' ∈ w_tail.support, z' ∈ S_u := by
                intro z' hz'
                have hpath_full : (SimpleGraph.Walk.cons hadj_c w_tail).IsPath :=
                  hp ▸ hpath_isPath w
                have hne_c₀ : z' ≠ .inr c₀ := fun heq ↦
                  (List.nodup_cons.1 hpath_full.support_nodup).1 (heq ▸ hz')
                refine ⟨hne_c₀, ?_⟩
                have hmem_full : z' ∈ (SimpleGraph.Walk.cons hadj_c w_tail).support :=
                  List.mem_cons_of_mem _ hz'
                have hpref := hpath_full.takeUntil hmem_full
                have hpref_eq : pathFrom z' =
                    (SimpleGraph.Walk.cons hadj_c w_tail).takeUntil z' hmem_full :=
                  (hpath_uniq z' _ hpref).symm
                have hs_eq : (pathFrom z').snd = .inl u.1 := by
                  rw [hpref_eq]
                  have hne_start : (Sum.inr c₀ : γ ⊕ Constraint T) ≠ z' := hne_c₀.symm
                  rw [SimpleGraph.Walk.takeUntil_cons hz' hne_start, SimpleGraph.Walk.snd_cons]
                have := hbranch_snd z' hne_c₀
                rw [hs_eq] at this
                exact Subtype.ext (Sum.inl.inj this).symm
              exact ⟨w_tail.induce S_u htail_in⟩
          exact ⟨{ preconnected := fun x y ↦ (hreach_u x).symm.trans (hreach_u y)
                   nonempty := ⟨⟨.inl u.1, ⟨Sum.inl_ne_inr, hbranch_root u⟩⟩⟩ },
            htree.isAcyclic.induce S_u⟩
        have hTu_card : ∀ u : ↥(constraintVars c₀), Fintype.card (Constraint (Tu u)) ≤ M := by
          intro u
          have hinj : Function.Injective (fun c : Constraint (Tu u) ↦
              (⟨⟨c.rel, fun i ↦ (c.tuple i).1,
                ((Finset.mem_filter.1 c.mem).2).1⟩, ((Finset.mem_filter.1 c.mem).2).2⟩ :
                {c' : Constraint T // c' ≠ c₀})) := by
            intro c₁ c₂ h
            have hc := congrArg Subtype.val h
            have hrel : c₁.rel = c₂.rel := congrArg (fun c : Constraint T ↦ c.rel) hc
            ext
            · exact hrel
            · cases c₁ with | mk R₁ t₁ m₁ =>
              cases c₂ with | mk R₂ t₂ m₂ =>
              dsimp only at hrel
              subst hrel
              have ht : (fun i ↦ (t₁ i).1) = (fun i ↦ (t₂ i).1) := by injection hc
              exact heq_of_eq (funext fun i ↦ Subtype.ext (congrFun ht i))
          have hle := Fintype.card_le_of_injective _ hinj
          have hsub_card : Fintype.card {c' : Constraint T // c' ≠ c₀} =
              Fintype.card (Constraint T) - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          omega
        have hIH : ∀ u : ↥(constraintVars c₀),
            ∃ fu : Fin m → ℕ,
              (∀ a : α, homAt (Tu u) ⟨u.1, hbranch_root u⟩ A a = fu (pA a)) ∧
              (∀ b : β, homAt (Tu u) ⟨u.1, hbranch_root u⟩ B b = fu (pB b)) :=
          fun u ↦ ih (VBranch u) (Tu u) (by rw [Nat.card_eq_fintype_card]; exact hTu_card u)
            (hTu_tree u) ⟨u.1, hbranch_root u⟩
        let fu : ↥(constraintVars c₀) → Fin m → ℕ := fun u ↦ (hIH u).choose
        have hfuA : ∀ u a, homAt (Tu u) ⟨u.1, hbranch_root u⟩ A a = fu u (pA a) :=
          fun u ↦ (hIH u).choose_spec.1
        have hfuB : ∀ u b, homAt (Tu u) ⟨u.1, hbranch_root u⟩ B b = fu u (pB b) :=
          fun u ↦ (hIH u).choose_spec.2
        let compatA (j : Fin n) : Prop :=
          ∃ cA : Constraint A, qA cA = j ∧ ∃ hR : cA.rel = c₀.rel,
            ∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ → cA.tuple (hR.symm ▸ i₁) = cA.tuple (hR.symm ▸ i₂)
        have hcompat_eq : ∀ j : Fin n, compatA j ↔
            ∃ cB : Constraint B, qB cB = j ∧ ∃ hR : cB.rel = c₀.rel,
              ∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
                cB.tuple (hR.symm ▸ i₁) = cB.tuple (hR.symm ▸ i₂) := by
          intro j
          constructor
          · rintro ⟨cA, hqA, hR, hker⟩
            have hposB : 0 < Nat.card {c : Constraint B // qB c = j} := by
              rw [← hqCard j, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
              exact ⟨⟨cA, hqA⟩⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hposB
            obtain ⟨⟨cB, hqB⟩⟩ := hposB
            obtain ⟨hRAB, hkerAB, _⟩ := equitable_constraint_props hdA hdB cA cB hqA hqB
            refine ⟨cB, hqB, hRAB.symm.trans hR, fun i₁ i₂ hEq ↦ ?_⟩
            have h1 := hker i₁ i₂ hEq
            have h2 := (hkerAB (hR.symm ▸ i₁) (hR.symm ▸ i₂)).1 h1
            have hc1 : (hRAB ▸ (hR.symm ▸ i₁) : Fin (σ.arity cB.rel)) =
                ((hRAB.symm.trans hR).symm ▸ i₁) := by
              rw [cast_fin_trans hR.symm hRAB]
            have hc2 : (hRAB ▸ (hR.symm ▸ i₂) : Fin (σ.arity cB.rel)) =
                ((hRAB.symm.trans hR).symm ▸ i₂) := by
              rw [cast_fin_trans hR.symm hRAB]
            rwa [hc1, hc2] at h2
          · rintro ⟨cB, hqB, hR, hker⟩
            have hposA : 0 < Nat.card {c : Constraint A // qA c = j} := by
              rw [hqCard j, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
              exact ⟨⟨cB, hqB⟩⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hposA
            obtain ⟨⟨cA, hqA⟩⟩ := hposA
            obtain ⟨hRAB, hkerAB, _⟩ := equitable_constraint_props hdA hdB cA cB hqA hqB
            refine ⟨cA, hqA, hRAB.trans hR, fun i₁ i₂ hEq ↦ ?_⟩
            have h1 := hker i₁ i₂ hEq
            have hc1 : (hRAB ▸ ((hRAB.trans hR).symm ▸ i₁) : Fin (σ.arity cB.rel)) =
                (hR.symm ▸ i₁) := by
              rw [cast_fin_trans (hRAB.trans hR).symm hRAB]
            have hc2 : (hRAB ▸ ((hRAB.trans hR).symm ▸ i₂) : Fin (σ.arity cB.rel)) =
                (hR.symm ▸ i₂) := by
              rw [cast_fin_trans (hRAB.trans hR).symm hRAB]
            exact (hkerAB _ _).2 (by rwa [hc1, hc2])
        let posOf : ↥(constraintVars c₀) → Fin (σ.arity c₀.rel) :=
          fun u ↦ (mem_constraintVars_iff.1 u.2).choose
        have hposOf : ∀ u, c₀.tuple (posOf u) = u.1 :=
          fun u ↦ (mem_constraintVars_iff.1 u.2).choose_spec
        let S_r : Finset (Fin (σ.arity c₀.rel)) :=
          Finset.univ.filter fun t ↦ c₀.tuple t = r
        let branchProd (j : Fin n) : ℕ :=
          if h : compatA j then
            ∏ u : ↥(constraintVars c₀),
              fu u (pA (h.choose.tuple (h.choose_spec.2.choose.symm ▸ posOf u)))
          else 0
        have hcls_A : ∀ (j : Fin n) (h : compatA j) (cA : Constraint A), qA cA = j →
            ∃ hR : cA.rel = c₀.rel,
              (∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
                cA.tuple (hR.symm ▸ i₁) = cA.tuple (hR.symm ▸ i₂)) ∧
              (∀ u : ↥(constraintVars c₀),
                pA (cA.tuple (hR.symm ▸ posOf u)) =
                  pA (h.choose.tuple (h.choose_spec.2.choose.symm ▸ posOf u))) := by
          intro j h cA hqA
          obtain ⟨hR0, hker0⟩ := h.choose_spec.2
          have hq0 : qA h.choose = j := h.choose_spec.1
          obtain ⟨hR_eq, hker_eq, hp_eq⟩ := equitable_constraint_props hdA hdA cA h.choose hqA hq0
          refine ⟨hR_eq.trans hR0, fun i₁ i₂ heq ↦ ?_, fun u ↦ ?_⟩
          · have h1 := hker0 i₁ i₂ heq
            have hc1 : (hR_eq ▸ ((hR_eq.trans hR0).symm ▸ i₁) : Fin (σ.arity h.choose.rel)) =
                (hR0.symm ▸ i₁) := by
              rw [cast_fin_trans (hR_eq.trans hR0).symm hR_eq]
            have hc2 : (hR_eq ▸ ((hR_eq.trans hR0).symm ▸ i₂) : Fin (σ.arity h.choose.rel)) =
                (hR0.symm ▸ i₂) := by
              rw [cast_fin_trans (hR_eq.trans hR0).symm hR_eq]
            exact (hker_eq _ _).2 (by rwa [hc1, hc2])
          · have hc : (hR_eq ▸ ((hR_eq.trans hR0).symm ▸ posOf u) : Fin (σ.arity h.choose.rel)) =
                (hR0.symm ▸ posOf u) := by
              rw [cast_fin_trans (hR_eq.trans hR0).symm hR_eq]
            simpa only [hc] using hp_eq ((hR_eq.trans hR0).symm ▸ posOf u)
        have hcls_B : ∀ (j : Fin n) (h : compatA j) (cB : Constraint B), qB cB = j →
            ∃ hR : cB.rel = c₀.rel,
              (∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
                cB.tuple (hR.symm ▸ i₁) = cB.tuple (hR.symm ▸ i₂)) ∧
              (∀ u : ↥(constraintVars c₀),
                pB (cB.tuple (hR.symm ▸ posOf u)) =
                  pA (h.choose.tuple (h.choose_spec.2.choose.symm ▸ posOf u))) := by
          intro j h cB hqB
          obtain ⟨hR0, hker0⟩ := h.choose_spec.2
          have hq0 : qA h.choose = j := h.choose_spec.1
          obtain ⟨hR_eq, hker_eq, hp_eq⟩ := equitable_constraint_props hdA hdB h.choose cB hq0 hqB
          refine ⟨hR_eq.symm.trans hR0, fun i₁ i₂ heq ↦ ?_, fun u ↦ ?_⟩
          · have h1 := hker0 i₁ i₂ heq
            have h2 := (hker_eq (hR0.symm ▸ i₁) (hR0.symm ▸ i₂)).1 h1
            have hc1 : (hR_eq ▸ (hR0.symm ▸ i₁) : Fin (σ.arity cB.rel)) =
                ((hR_eq.symm.trans hR0).symm ▸ i₁) := by
              rw [cast_fin_trans hR0.symm hR_eq]
            have hc2 : (hR_eq ▸ (hR0.symm ▸ i₂) : Fin (σ.arity cB.rel)) =
                ((hR_eq.symm.trans hR0).symm ▸ i₂) := by
              rw [cast_fin_trans hR0.symm hR_eq]
            rwa [hc1, hc2] at h2
          · have hc : (hR_eq ▸ (hR0.symm ▸ posOf u) : Fin (σ.arity cB.rel)) =
                ((hR_eq.symm.trans hR0).symm ▸ posOf u) := by
              rw [cast_fin_trans hR0.symm hR_eq]
            simpa only [hc] using (hp_eq (hR0.symm ▸ posOf u)).symm
        let f : Fin m → ℕ := fun i ↦
          ∑ j : Fin n,
            (∑ S ∈ (Finset.univ : Finset (Finset (Fin (σ.arity c₀.rel)))).filter (fun S ↦ S_r ⊆ S),
              cParam i j ⟨c₀.rel, S⟩) * branchProd j
        refine ⟨f, fun a ↦ ?_, fun b ↦ ?_⟩
        · rw [homAt_branch_decomp r c₀ hr_mem branch hbranch_root hbranch_adj posOf hposOf A a]
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)))
            (g := qA) (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hcomp : compatA j
          · let PA (cA : Constraint A) : Prop :=
              ∃ hR : cA.rel = c₀.rel,
                (∀ t ∈ Finset.univ.filter (fun t ↦ c₀.tuple t = r), cA.tuple (hR.symm ▸ t) = a) ∧
                (∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
                  cA.tuple (hR.symm ▸ i₁) = cA.tuple (hR.symm ▸ i₂))
            have hterm : ∑ c ∈ (Finset.univ.filter (fun c : Constraint A ↦ qA c = j)).filter PA,
                  branchProd j =
                ∑ c ∈ Finset.univ.filter (fun c : Constraint A ↦ qA c = j),
                  @dite ℕ (PA c) (Classical.dec _)
                    (fun h ↦ ∏ u : ↥(constraintVars c₀),
                      homAt (Tu u) ⟨u.1, hbranch_root u⟩ A (c.tuple (h.choose.symm ▸ posOf u)))
                    (fun _ ↦ 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              have hq : qA c = j := (Finset.mem_filter.1 hc).2
              by_cases hP : PA c
              · dsimp only [PA] at hP ⊢
                simp only [hP, dite_true, ite_true, branchProd, hcomp]
                obtain ⟨hR', _, hp'⟩ := hcls_A j hcomp c hq
                refine Finset.prod_congr rfl fun u _ ↦ ?_
                rw [hfuA u]
                have hEqR : hP.choose = hR' := Subsingleton.elim _ _
                rw [hEqR, hp' u]
              · dsimp only [PA] at hP ⊢
                simp only [hP, dite_false, ite_false]
            rw [← hterm, Finset.sum_const, smul_eq_mul]
            congr 1
            rw [← card_constraints_matching_coords hcA (pA a) a rfl j c₀.rel S_r,
              Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 1
            ext cA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, PA, S_r]
            constructor
            · rintro ⟨hq, hR, hr_c, _⟩
              exact ⟨hq, hR, hr_c⟩
            · rintro ⟨hq, hR, hr_c⟩
              obtain ⟨hR', hker', _⟩ := hcls_A j hcomp cA hq
              have hEqR : hR' = hR := Subsingleton.elim _ _
              exact ⟨hq, hR, hr_c, hEqR ▸ hker'⟩
          · simp only [branchProd, hcomp, dite_false, mul_zero]
            refine Finset.sum_eq_zero fun c hc ↦ ?_
            have hq : qA c = j := (Finset.mem_filter.1 hc).2
            split_ifs with hP
            · exact (hcomp ⟨c, hq, hP.choose, hP.choose_spec.2⟩).elim
            · rfl
        · rw [homAt_branch_decomp r c₀ hr_mem branch hbranch_root hbranch_adj posOf hposOf B b]
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)))
            (g := qB) (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hcomp : compatA j
          · let PB (cB : Constraint B) : Prop :=
              ∃ hR : cB.rel = c₀.rel,
                (∀ t ∈ Finset.univ.filter (fun t ↦ c₀.tuple t = r), cB.tuple (hR.symm ▸ t) = b) ∧
                (∀ i₁ i₂, c₀.tuple i₁ = c₀.tuple i₂ →
                  cB.tuple (hR.symm ▸ i₁) = cB.tuple (hR.symm ▸ i₂))
            have hterm : ∑ c ∈ (Finset.univ.filter (fun c : Constraint B ↦ qB c = j)).filter PB,
                  branchProd j =
                ∑ c ∈ Finset.univ.filter (fun c : Constraint B ↦ qB c = j),
                  @dite ℕ (PB c) (Classical.dec _)
                    (fun h ↦ ∏ u : ↥(constraintVars c₀),
                      homAt (Tu u) ⟨u.1, hbranch_root u⟩ B (c.tuple (h.choose.symm ▸ posOf u)))
                    (fun _ ↦ 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              have hq : qB c = j := (Finset.mem_filter.1 hc).2
              by_cases hP : PB c
              · dsimp only [PB] at hP ⊢
                simp only [hP, dite_true, ite_true, branchProd, hcomp]
                obtain ⟨hR', _, hp'⟩ := hcls_B j hcomp c hq
                refine Finset.prod_congr rfl fun u _ ↦ ?_
                rw [hfuB u]
                have hEqR : hP.choose = hR' := Subsingleton.elim _ _
                rw [hEqR, hp' u]
              · dsimp only [PB] at hP ⊢
                simp only [hP, dite_false, ite_false]
            rw [← hterm, Finset.sum_const, smul_eq_mul]
            congr 1
            rw [← card_constraints_matching_coords hcB (pB b) b rfl j c₀.rel S_r,
              Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 1
            ext cB
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, PB, S_r]
            constructor
            · rintro ⟨hq, hR, hr_c, _⟩
              exact ⟨hq, hR, hr_c⟩
            · rintro ⟨hq, hR, hr_c⟩
              obtain ⟨hR', hker', _⟩ := hcls_B j hcomp cB hq
              have hEqR : hR' = hR := Subsingleton.elim _ _
              exact ⟨hq, hR, hr_c, hEqR ▸ hker'⟩
          · simp only [branchProd, hcomp, dite_false, mul_zero]
            refine Finset.sum_eq_zero fun c hc ↦ ?_
            have hq : qB c = j := (Finset.mem_filter.1 hc).2
            split_ifs with hP
            · exact (hcomp ((hcompat_eq j).2 ⟨c, hq, hP.choose, hP.choose_spec.2⟩)).elim
            · rfl

/-- Theorem 2 `(3) → (4)`: if finite relational structures `A` and `B` admit a common equitable
partition, then `homCount T A = homCount T B` for every finite `σ`-ftree `T`. -/
theorem homCount_eq_of_hasCommonEquitablePartition {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (heq : HasCommonEquitablePartition A B) :
    ∀ (N : ℕ) (T : RelStructure σ (Fin N)), IsFTree T → homCount T A = homCount T B := by
  classical
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype α
  cases nonempty_fintype β
  obtain ⟨m, n, pA, pB, qA, qB, cParam, dParam, hpCard, hqCard, hcA, hcB, hdA, hdB⟩ :=
    hasCommonEquitablePartition_iff.1 heq
  intro N T hT
  have hne : Nonempty (Fin N ⊕ Constraint T) := (isFTree_iff.1 hT).connected.nonempty
  have hne_fin : Nonempty (Fin N) := by
    obtain ⟨v | c⟩ := hne
    · exact ⟨v⟩
    · exact ⟨c.tuple ⟨0, σ.arity_pos c.rel⟩⟩
  obtain ⟨r⟩ := hne_fin
  let eLift : Fin N ≃ ULift.{max u v w} (Fin N) := Equiv.ulift.symm
  let T' := relStructureMap T eLift
  have hT' : IsFTree T' := (isFTree_iff_of_relIso (relIsoMap T eLift)).1 hT
  rw [homCount_eq_of_relIso (relIsoMap T eLift) A, homCount_eq_of_relIso (relIsoMap T eLift) B]
  obtain ⟨f, hfA, hfB⟩ :=
    exists_homAt_eq_of_commonEquitablePartition hqCard hcA hcB hdA hdB
      (Nat.card (Constraint T')) (ULift.{max u v w} (Fin N)) T' le_rfl hT' (eLift r)
  rw [homCount_eq_sum_homAt T' (eLift r) A, homCount_eq_sum_homAt T' (eLift r) B]
  simp_rw [hfA, hfB]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (g := pA) (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (g := pB) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsumA : ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = i), f (pA a) =
      (Finset.univ.filter (fun a : α ↦ pA a = i)).card * f i := by
    rw [Finset.sum_congr rfl (fun a ha ↦ congrArg f (Finset.mem_filter.1 ha).2),
      Finset.sum_const, smul_eq_mul]
  have hsumB : ∑ b ∈ Finset.univ.filter (fun b : β ↦ pB b = i), f (pB b) =
      (Finset.univ.filter (fun b : β ↦ pB b = i)).card * f i := by
    rw [Finset.sum_congr rfl (fun b hb ↦ congrArg f (Finset.mem_filter.1 hb).2),
      Finset.sum_const, smul_eq_mul]
  rw [hsumA, hsumB]
  congr 1
  have := hpCard i
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype] at this
  exact this

end Papers.lipics_mfcs_2021_27
