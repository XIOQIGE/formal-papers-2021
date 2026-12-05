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
public import Papers.arxiv_2107_02956.FTreeBasic
public import Papers.arxiv_2107_02956.FTreeGlue
import Papers.arxiv_2107_02956.HadamardIndep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation

/-!
# Factor-Tree Homomorphism Counting: Lemmas `le:partitiontohom` and `le:homtopartition`

Formalizes Lemma `le:partitiontohom` (`main.tex:875-905`) and Lemma `le:homtopartition` together
with Claims 6, 7 (`cl:existsC`), 8, and 9 (`main.tex:908-1032`).

## Main definitions

* `HomFTreeElemRel`, `HomFTreeConstrRel`: the equivalence relations defining the factor-tree
  homomorphism partition `(P, Q)` in Lemma `le:homtopartition`.
* `RootedConstrFTree`: the small-universe family `𝒵` of triples `(T, t, c)` with `T` an ftree on
  `Fin n`, `c ∈ Constraint T`, and `t ∈ c.varFinset`.

## Main results

* `equitablePartition_same_constrClass`: constraints in the same `Q`-class share symbol,
  equality pattern, and coordinatewise `P`-classes.
* `equitablePartition_homCountPointed_eq`: Lemma `le:partitiontohom`.
* `homPartition_claim6`, `homPartition_claim7`, `homPartition_claim8`, `homPartition_claim9`:
  Claims 6–9 in the proof of Lemma `le:homtopartition`.
* `homPartition_isEquitable`: Lemma `le:homtopartition`.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Local structural properties of equitable partitions and `CanMapTo` -/

/-- Constraints in the same `Q`-class of an equitable partition share the same relation symbol,
tuple-equality pattern, and coordinatewise `P`-classes. -/
theorem equitablePartition_same_constrClass {σ : RelSig.{u}} [Fintype σ.Rel]
    {δ : Type w} [Fintype δ] {ι κ : Type*}
    {D : RelStruct σ δ} (P : EquitablePartition D ι κ)
    {c₁ c₂ : Constraint D} (hc : P.constrClass c₁ = P.constrClass c₂) :
    ∃ hR : c₁.sym = c₂.sym,
      (∀ s s' : Fin (σ.arity c₁.sym),
        c₁.tuple s = c₁.tuple s' ↔
        c₂.tuple (Fin.cast (congrArg σ.arity hR) s) =
          c₂.tuple (Fin.cast (congrArg σ.arity hR) s')) ∧
      (∀ s : Fin (σ.arity c₁.sym),
        P.elemClass (c₁.tuple s) = P.elemClass (c₂.tuple (Fin.cast (congrArg σ.arity hR) s))) := by
  classical
  have hmatch : ∀ s : Fin (σ.arity c₁.sym),
      ∃ d : δ, P.elemClass d = P.elemClass (c₁.tuple s) ∧
        labelMatrix D d c₂ = labelMatrix D (c₁.tuple s) c₁ := by
    intro s
    let a := c₁.tuple s
    let ℓ := labelMatrix D a c₁
    have h1 := P.eq_dParam (P.constrClass c₁) c₁ rfl ℓ (P.elemClass a)
    have h2 := P.eq_dParam (P.constrClass c₁) c₂ hc.symm ℓ (P.elemClass a)
    have hpos : 0 < Nat.card {d : δ // P.elemClass d = P.elemClass a ∧ labelMatrix D d c₁ = ℓ} :=
      Nat.card_pos_iff.2 ⟨⟨⟨a, rfl, rfl⟩⟩, inferInstance⟩
    rw [h1, ← h2] at hpos
    obtain ⟨⟨d, hd1, hd2⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    exact ⟨d, hd1, hd2⟩
  have hR : c₁.sym = c₂.sym := by
    obtain ⟨d, _, hd⟩ := hmatch ⟨0, σ.arity_pos c₁.sym⟩
    exact (Sigma.mk.inj hd).1.symm
  have hcoord_all : ∀ s : Fin (σ.arity c₁.sym),
      P.elemClass (c₁.tuple s) = P.elemClass (c₂.tuple (Fin.cast (congrArg σ.arity hR) s)) ∧
      ∀ s' : Fin (σ.arity c₁.sym),
        c₁.tuple s = c₁.tuple s' ↔
        c₂.tuple (Fin.cast (congrArg σ.arity hR) s) =
          c₂.tuple (Fin.cast (congrArg σ.arity hR) s') := by
    cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
    dsimp only [Constraint.sym_sigma] at hR
    subst hR
    intro s
    let c₁' : Constraint D := ⟨R₁, t₁⟩
    let c₂' : Constraint D := ⟨R₁, t₂⟩
    obtain ⟨d, hdp, hd⟩ := hmatch s
    have hset : labelSet D d c₂' = labelSet D (c₁'.tuple s) c₁' :=
      eq_of_heq (Sigma.mk.inj hd).2
    have hmem_s : s ∈ labelSet D d c₂' :=
      hset.symm ▸ (mem_labelSet_iff D (c₁'.tuple s) c₁' s).2 rfl
    have hds : c₂'.tuple s = d := (mem_labelSet_iff D d c₂' s).1 hmem_s
    refine ⟨?_, fun s' ↦ ?_⟩
    · change P.elemClass (c₁'.tuple s) = P.elemClass (c₂'.tuple s)
      rw [hds, hdp]
    · have hm' : s' ∈ labelSet D d c₂' ↔ s' ∈ labelSet D (c₁'.tuple s) c₁' :=
        Finset.ext_iff.1 hset s'
      have h1 := mem_labelSet_iff D d c₂' s'
      have h2 := mem_labelSet_iff D (c₁'.tuple s) c₁' s'
      have heqv : c₂'.tuple s' = d ↔ c₁'.tuple s' = c₁'.tuple s := h1.symm.trans (hm'.trans h2)
      change c₁'.tuple s = c₁'.tuple s' ↔ c₂'.tuple s = c₂'.tuple s'
      rw [hds]
      exact ⟨fun h ↦ (heqv.2 h.symm).symm, fun h ↦ (heqv.1 h.symm).symm⟩
  exact ⟨hR, fun s s' ↦ (hcoord_all s).2 s', fun s ↦ (hcoord_all s).1⟩

/-- `CanMapTo` depends only on the label `labelMatrix D d c'` and the tuple-equality pattern of
`c'`. -/
theorem canMapTo_iff_of_same_label_eq {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    {T : RelStruct σ τ} {D : RelStruct σ δ}
    (t : τ) (c₀ : Constraint T) {d₁ d₂ : δ} {c₁ c₂ : Constraint D}
    (hlab : labelMatrix D d₁ c₁ = labelMatrix D d₂ c₂)
    (hR : c₁.sym = c₂.sym)
    (heq : ∀ s s' : Fin (σ.arity c₁.sym),
      c₁.tuple s = c₁.tuple s' ↔
      c₂.tuple (Fin.cast (congrArg σ.arity hR) s) =
        c₂.tuple (Fin.cast (congrArg σ.arity hR) s')) :
    CanMapTo t c₀ d₁ c₁ ↔ CanMapTo t c₀ d₂ c₂ := by
  cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
  dsimp only [Constraint.sym_sigma] at hR
  subst hR
  let c₁' : Constraint D := ⟨R₁, t₁⟩
  let c₂' : Constraint D := ⟨R₁, t₂⟩
  have hset : labelSet D d₁ c₁' = labelSet D d₂ c₂' :=
    eq_of_heq (Sigma.mk.inj hlab).2
  have hmem : ∀ s : Fin (σ.arity R₁), c₁'.tuple s = d₁ ↔ c₂'.tuple s = d₂ := fun s ↦ by
    have hm := Finset.ext_iff.1 hset s
    exact (mem_labelSet_iff D d₁ c₁' s).symm.trans (hm.trans (mem_labelSet_iff D d₂ c₂' s))
  constructor
  · intro h
    rcases (canMapTo_iff _ _ _ _).1 h with ⟨hR₀, hcompat, hroot⟩
    refine (canMapTo_iff _ _ _ _).2 ⟨hR₀, fun s s' hss ↦ ?_, fun s hs ↦ ?_⟩
    · exact (heq _ _).1 (hcompat s s' hss)
    · exact (hmem _).1 (hroot s hs)
  · intro h
    rcases (canMapTo_iff _ _ _ _).1 h with ⟨hR₀, hcompat, hroot⟩
    refine (canMapTo_iff _ _ _ _).2 ⟨hR₀, fun s s' hss ↦ ?_, fun s hs ↦ ?_⟩
    · exact (heq _ _).2 (hcompat s s' hss)
    · exact (hmem _).2 (hroot s hs)

/-! ### Lemma `le:partitiontohom` (`main.tex:875-905`) -/

private lemma exists_incident_constraint_of_nonempty {σ : RelSig.{u}} {τ : Type v}
    {T : RelStruct σ τ} (hT : IsFTree T) (t : τ) (c : Constraint T) :
    ∃ c₀ : Constraint T, t ∈ c₀.varFinset := by
  obtain ⟨p⟩ := hT.isTree.connected (.inl t) (.inr c)
  cases p with
  | @cons _ u₁ _ h₁ _ =>
    cases u₁ with
    | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ h₁).elim
    | inr c₀ => exact ⟨c₀, (c₀.mem_varFinset_iff t).2 ((factorGraph_adj_inl_inr_iff T _ _).1 h₁)⟩

private lemma homCountPointed_eq_one_of_isEmpty_constraint {σ : RelSig.{u}} {τ : Type v}
    {δ : Type w} {T : RelStruct σ τ} (hT : IsFTree T) (hempty : IsEmpty (Constraint T))
    (t : τ) (D : RelStruct σ δ) (d : δ) :
    homCountPointed T t D d = 1 := by
  have huniq : ∀ x : τ, x = t := by
    intro x
    obtain ⟨p⟩ := hT.isTree.connected (.inl t) (.inl x)
    cases p with
    | nil => rfl
    | @cons _ u _ hadj _ =>
      cases u with
      | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ hadj).elim
      | inr c => exact isEmptyElim c
  rw [homCountPointed_eq_card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨h₁, ht₁⟩ ⟨h₂, ht₂⟩ ↦ Subtype.ext (by
      ext x
      change h₁ x = h₂ x
      rw [huniq x, ht₁, ht₂])⟩,
    ⟨⟨{ toFun := fun _ ↦ d
        map_rel' := fun R tup htup ↦ isEmptyElim (Constraint.mk R tup htup) }, rfl⟩⟩⟩

private lemma sum_over_constraints_by_class_label {σ : RelSig.{u}} [Fintype σ.Rel]
    {δ : Type w} [Finite δ] {κ : Type*} [Fintype κ]
    (D : RelStruct σ δ) (q : Constraint D → κ) (d : δ) (f : Constraint D → ℕ)
    (v : κ → Label σ → ℕ)
    (hconst : ∀ c : Constraint D, f c = v (q c) (labelMatrix D d c)) :
    ∑ c : Constraint D, f c =
      ∑ j : κ, ∑ ℓ : Label σ,
        v j ℓ * Nat.card {c : Constraint D // q c = j ∧ labelMatrix D d c = ℓ} := by
  classical
  cases nonempty_fintype δ
  have h1 : ∀ j : κ, ∀ ℓ : Label σ,
      ∑ c ∈ Finset.univ.filter (fun c : Constraint D ↦ q c = j ∧ labelMatrix D d c = ℓ), f c =
        v j ℓ * Nat.card {c : Constraint D // q c = j ∧ labelMatrix D d c = ℓ} := by
    intro j ℓ
    rw [Finset.sum_congr rfl (fun c hc ↦ by
      rcases (Finset.mem_filter.1 hc).2 with ⟨hq, hl⟩
      rw [hconst c, hq, hl])]
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc ∑ c : Constraint D, f c
      = ∑ p : κ × Label σ,
          ∑ c ∈ Finset.univ.filter (fun c : Constraint D ↦ (q c, labelMatrix D d c) = p), f c :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm
    _ = ∑ j : κ, ∑ ℓ : Label σ,
          ∑ c ∈ Finset.univ.filter (fun c : Constraint D ↦ q c = j ∧ labelMatrix D d c = ℓ),
            f c := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext c; simp [Prod.ext_iff]
    _ = ∑ j : κ, ∑ ℓ : Label σ,
          v j ℓ * Nat.card {c : Constraint D // q c = j ∧ labelMatrix D d c = ℓ} := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ h1 j ℓ

/-- Lemma `le:partitiontohom` (`main.tex:875-905`): if `(P, Q)` is an equitable partition of `D`
and `d₁, d₂` belong to the same `P`-class, then `Hom(T, t; D, d₁) = Hom(T, t; D, d₂)` for every
rooted ftree `(T, t)`. -/
theorem equitablePartition_homCountPointed_eq {σ : RelSig.{u}} [Fintype σ.Rel]
    {τ : Type v} {δ : Type w} [Finite τ] [Fintype δ] {ι κ : Type*} [Finite κ]
    (D : RelStruct σ δ) (P : EquitablePartition D ι κ)
    {d₁ d₂ : δ} (hd : P.elemClass d₁ = P.elemClass d₂)
    (T : RelStruct σ τ) (hT : IsFTree T) (t : τ) :
    homCountPointed T t D d₁ = homCountPointed T t D d₂ := by
  classical
  cases nonempty_fintype τ
  cases nonempty_fintype κ
  have hmain : ∀ n : ℕ, ∀ (τ' : Type v) [Fintype τ'] (T' : RelStruct σ τ'),
      IsFTree T' → Fintype.card (Constraint T') = n →
      ∀ (t' : τ') {a₁ a₂ : δ}, P.elemClass a₁ = P.elemClass a₂ →
        homCountPointed T' t' D a₁ = homCountPointed T' t' D a₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro τ' _ T' hT' hcard t' a₁ a₂ ha
      by_cases hC : IsEmpty (Constraint T')
      · rw [homCountPointed_eq_one_of_isEmpty_constraint hT' hC t' D a₁,
          homCountPointed_eq_one_of_isEmpty_constraint hT' hC t' D a₂]
      · rw [not_isEmpty_iff] at hC
        obtain ⟨c_any⟩ := hC
        obtain ⟨c₀, ht₀⟩ := exists_incident_constraint_of_nonempty hT' t' c_any
        have hstep : ∀ {b₁ b₂ : δ} {c₁ c₂ : Constraint D},
            P.constrClass c₁ = P.constrClass c₂ →
            labelMatrix D b₁ c₁ = labelMatrix D b₂ c₂ →
            homCountPointedConstraint T' t' c₀ D b₁ c₁ =
              homCountPointedConstraint T' t' c₀ D b₂ c₂ := by
          intro b₁ b₂ c₁ c₂ hqc hlab
          obtain ⟨hR, heq, hcoord⟩ := equitablePartition_same_constrClass P hqc
          have hmap_iff := canMapTo_iff_of_same_label_eq t' c₀ hlab hR heq
          by_cases hmap₁ : CanMapTo t' c₀ b₁ c₁
          · have hmap₂ : CanMapTo t' c₀ b₂ c₂ := hmap_iff.1 hmap₁
            rw [homCountPointedConstraint_eq_prod T' hT' t' c₀ ht₀ D b₁ c₁ hmap₁,
              homCountPointedConstraint_eq_prod T' hT' t' c₀ ht₀ D b₂ c₂ hmap₂]
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            have hlt : Fintype.card (Constraint (branchStruct T' hT' c₀ m)) < n :=
              hcard ▸ card_constraint_branchStruct_lt T' hT' c₀ m
            have hcoord_m := hcoord (Fin.cast (congrArg σ.arity hmap₁.sym_eq) (branchCoord c₀ m))
            have hcast_eq :
                Fin.cast (congrArg σ.arity hR)
                  (Fin.cast (congrArg σ.arity hmap₁.sym_eq) (branchCoord c₀ m)) =
                Fin.cast (congrArg σ.arity hmap₂.sym_eq) (branchCoord c₀ m) := by
              ext; simp
            rw [hcast_eq] at hcoord_m
            exact ih _ hlt (branchElem T' hT' c₀ m) (branchStruct T' hT' c₀ m)
              (isFTree_branchStruct T' hT' c₀ m) rfl (branchRoot T' hT' c₀ m) hcoord_m
          · have hmap₂ : ¬CanMapTo t' c₀ b₂ c₂ := fun h ↦ hmap₁ (hmap_iff.2 h)
            rw [homCountPointedConstraint_eq_zero_of_not_canMapTo t' c₀ b₁ c₁ hmap₁,
              homCountPointedConstraint_eq_zero_of_not_canMapTo t' c₀ b₂ c₂ hmap₂]
        let v : κ → Label σ → ℕ := fun j ℓ ↦
          if h : ∃ b : δ, ∃ c : Constraint D, P.constrClass c = j ∧ labelMatrix D b c = ℓ then
            homCountPointedConstraint T' t' c₀ D h.choose h.choose_spec.choose
          else 0
        have hv : ∀ (b : δ) (c : Constraint D),
            homCountPointedConstraint T' t' c₀ D b c =
              v (P.constrClass c) (labelMatrix D b c) := by
          intro b c
          have hex : ∃ b' : δ, ∃ c' : Constraint D,
              P.constrClass c' = P.constrClass c ∧ labelMatrix D b' c' = labelMatrix D b c :=
            ⟨b, c, rfl, rfl⟩
          simp only [v, hex, ↓reduceDIte]
          exact hstep hex.choose_spec.choose_spec.1.symm hex.choose_spec.choose_spec.2.symm
        rw [homCountPointed_eq_sum_homCountPointedConstraint T' t' c₀ D a₁,
          homCountPointed_eq_sum_homCountPointedConstraint T' t' c₀ D a₂,
          sum_over_constraints_by_class_label D P.constrClass a₁ _ v (hv a₁),
          sum_over_constraints_by_class_label D P.constrClass a₂ _ v (hv a₂)]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [P.eq_cParam (P.elemClass a₁) a₁ rfl ℓ j,
          P.eq_cParam (P.elemClass a₁) a₂ ha.symm ℓ j]
  exact hmain (Fintype.card (Constraint T)) τ T hT rfl t hd

/-! ### Factor-tree homomorphism partition `(P, Q)` and Claims 6, 8, 9 -/

/-- Two elements of `D` are factor-tree homomorphism equivalent if they admit the same number of
pointed homomorphisms from every rooted ftree on `Fin n`. -/
def HomFTreeElemRel {σ : RelSig.{u}} {δ : Type w} (D : RelStruct σ δ) (d₁ d₂ : δ) : Prop :=
  ∀ (n : ℕ) (T : RelStruct σ (Fin n)), IsFTree T → ∀ t : Fin n,
    homCountPointed T t D d₁ = homCountPointed T t D d₂

/-- Characterization of `HomFTreeElemRel`. -/
theorem homFTreeElemRel_iff {σ : RelSig.{u}} {δ : Type w} (D : RelStruct σ δ) (d₁ d₂ : δ) :
    HomFTreeElemRel D d₁ d₂ ↔
      ∀ (n : ℕ) (T : RelStruct σ (Fin n)), IsFTree T → ∀ t : Fin n,
        homCountPointed T t D d₁ = homCountPointed T t D d₂ :=
  Iff.rfl

/-- `HomFTreeElemRel` extends to rooted ftrees on any finite type. -/
theorem HomFTreeElemRel.homCountPointed_eq {σ : RelSig.{u}} {τ : Type v} {δ : Type w}
    [Finite τ] {D : RelStruct σ δ} {d₁ d₂ : δ} (hd : HomFTreeElemRel D d₁ d₂)
    (T : RelStruct σ τ) (hT : IsFTree T) (t : τ) :
    homCountPointed T t D d₁ = homCountPointed T t D d₂ := by
  cases nonempty_fintype τ
  let e : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let eT : RelIso (T.comapEquiv e) T := T.comapEquivIso e
  let eD : RelIso D D := { toEquiv := Equiv.refl δ, map_rel_iff' := fun _ _ ↦ Iff.rfl }
  have h1 := homCountPointed_congr eT eD (e.symm t) d₁
  have h2 := homCountPointed_congr eT eD (e.symm t) d₂
  simp only [eT, eD, RelStruct.comapEquivIso_apply, Equiv.apply_symm_apply] at h1 h2
  change homCountPointed (T.comapEquiv e) (e.symm t) D d₁ = homCountPointed T t D d₁ at h1
  change homCountPointed (T.comapEquiv e) (e.symm t) D d₂ = homCountPointed T t D d₂ at h2
  rw [← h1, ← h2]
  exact hd (Fintype.card τ) (T.comapEquiv e) (isFTree_comapEquiv hT e) (e.symm t)

/-- Equivalence relation `Q` on `Constraint D` from Lemma `le:homtopartition`
(`main.tex:914-919`): same relation symbol, same tuple-equality pattern, and coordinatewise
`HomFTreeElemRel`. -/
def HomFTreeConstrRel {σ : RelSig.{u}} {δ : Type w} (D : RelStruct σ δ)
    (c₁ c₂ : Constraint D) : Prop :=
  ∃ hR : c₁.sym = c₂.sym,
    (∀ s s' : Fin (σ.arity c₁.sym),
      c₁.tuple s = c₁.tuple s' ↔
      c₂.tuple (Fin.cast (congrArg σ.arity hR) s) =
        c₂.tuple (Fin.cast (congrArg σ.arity hR) s')) ∧
    (∀ s : Fin (σ.arity c₁.sym),
      HomFTreeElemRel D (c₁.tuple s) (c₂.tuple (Fin.cast (congrArg σ.arity hR) s)))

private def homElemSetoid {σ : RelSig.{u}} {δ : Type w} (D : RelStruct σ δ) : Setoid δ where
  r := HomFTreeElemRel D
  iseqv :=
    ⟨fun _ _ _ _ _ ↦ rfl,
     fun h n T hT t ↦ (h n T hT t).symm,
     fun h₁ h₂ n T hT t ↦ (h₁ n T hT t).trans (h₂ n T hT t)⟩

private def homConstrSetoid {σ : RelSig.{u}} {δ : Type w} (D : RelStruct σ δ) :
    Setoid (Constraint D) where
  r := HomFTreeConstrRel D
  iseqv :=
    ⟨fun c ↦ ⟨rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ ↦ rfl⟩,
     fun {c₁ c₂} ⟨hR, heq, hrel⟩ ↦ by
       cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
       dsimp only [Constraint.sym_sigma] at hR; subst hR
       exact ⟨rfl, fun s s' ↦ (heq s s').symm, fun s n T hT t ↦ (hrel s n T hT t).symm⟩,
     fun {c₁ c₂ c₃} ⟨hR12, heq12, hrel12⟩ ⟨hR23, heq23, hrel23⟩ ↦ by
       cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ => cases c₃ with | mk R₃ t₃ =>
       dsimp only [Constraint.sym_sigma] at hR12 hR23; subst hR12; subst hR23
       exact ⟨rfl, fun s s' ↦ (heq12 s s').trans (heq23 s s'),
         fun s n T hT t ↦ (hrel12 s n T hT t).trans (hrel23 s n T hT t)⟩⟩

/-- Small-universe representation of the family `𝒵` (`main.tex:935`): triples `(T, t, c)` with
`T` an ftree on `Fin n`, `c ∈ Constraint T`, and `t ∈ c.varFinset`. -/
structure RootedConstrFTree (σ : RelSig.{u}) : Type u where
  /-- Size of the finite universe `Fin n`. -/
  size : ℕ
  /-- The underlying `σ`-structure on `Fin size`. -/
  struct : RelStruct σ (Fin size)
  /-- Proof that `struct` is a factor tree. -/
  isFTree : IsFTree struct
  /-- The designated root vertex `t`. -/
  root : Fin size
  /-- The designated constraint `c`. -/
  constr : Constraint struct
  /-- The root vertex occurs in `constr`. -/
  root_mem : root ∈ constr.varFinset

private noncomputable def toRootedConstrFTree {σ : RelSig.{u}} {τ : Type v} [Fintype τ]
    (T : RelStruct σ τ) (hT : IsFTree T) (t : τ) (c : Constraint T) (ht : t ∈ c.varFinset) :
    RootedConstrFTree σ :=
  let e : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let eIso := (T.comapEquivIso e).symm
  { size := Fintype.card τ
    struct := T.comapEquiv e
    isFTree := isFTree_comapEquiv hT e
    root := e.symm t
    constr := eIso.toRelHom.mapConstraint c
    root_mem := by
      rw [Constraint.mem_varFinset_iff]
      obtain ⟨i, hi⟩ := (c.mem_varFinset_iff t).1 ht
      refine ⟨i, ?_⟩
      change eIso.toRelHom (c.tuple i) = e.symm t
      rw [RelIso.toRelHom_apply, hi, RelStruct.comapEquivIso_symm_apply] }

private lemma homCountPointedConstraint_toRootedConstrFTree {σ : RelSig.{u}} {τ : Type v}
    {δ : Type w} [Fintype τ]
    (T : RelStruct σ τ) (hT : IsFTree T) (t : τ) (c : Constraint T) (ht : t ∈ c.varFinset)
    (D : RelStruct σ δ) (d : δ) (c' : Constraint D) :
    homCountPointedConstraint (toRootedConstrFTree T hT t c ht).struct
      (toRootedConstrFTree T hT t c ht).root
      (toRootedConstrFTree T hT t c ht).constr D d c' =
    homCountPointedConstraint T t c D d c' := by
  let e : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let eIso := (T.comapEquivIso e).symm
  let eD : RelIso D D := { toEquiv := Equiv.refl δ, map_rel_iff' := fun _ _ ↦ Iff.rfl }
  have hc' : eD.toRelHom.mapConstraint c' = c' := by
    cases c' with | mk R tup =>
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext i
    change eD.toRelHom (tup.1 i) = tup.1 i
    rw [RelIso.toRelHom_apply]
    rfl
  have h := homCountPointedConstraint_congr eIso eD t c d c'
  have ht_eq : eIso t = e.symm t := RelStruct.comapEquivIso_symm_apply T e t
  rw [hc', ht_eq] at h
  exact h.symm

/-- Claim 6 (`main.tex:940-954`): for `c₁, c₂` in the same `Q`-class with equal label
`M_D[d₁, c₁] = M_D[d₂, c₂]`, every `z ∈ 𝒵` satisfies `n^z_{d₁, c₁} = n^z_{d₂, c₂}`. -/
theorem homPartition_claim6 {σ : RelSig.{u}} [Finite σ.Rel] {δ : Type w} [Finite δ]
    (D : RelStruct σ δ) (z : RootedConstrFTree σ)
    {d₁ d₂ : δ} {c₁ c₂ : Constraint D}
    (hc : HomFTreeConstrRel D c₁ c₂)
    (hlab : labelMatrix D d₁ c₁ = labelMatrix D d₂ c₂) :
    homCountPointedConstraint z.struct z.root z.constr D d₁ c₁ =
      homCountPointedConstraint z.struct z.root z.constr D d₂ c₂ := by
  cases nonempty_fintype σ.Rel
  rcases hc with ⟨hR, heq, hcoord⟩
  have hmap_iff := canMapTo_iff_of_same_label_eq z.root z.constr hlab hR heq
  by_cases hmap₁ : CanMapTo z.root z.constr d₁ c₁
  · have hmap₂ : CanMapTo z.root z.constr d₂ c₂ := hmap_iff.1 hmap₁
    rw [homCountPointedConstraint_eq_prod z.struct z.isFTree z.root z.constr z.root_mem D d₁ c₁
        hmap₁,
      homCountPointedConstraint_eq_prod z.struct z.isFTree z.root z.constr z.root_mem D d₂ c₂
        hmap₂]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hcoord_m := hcoord (Fin.cast (congrArg σ.arity hmap₁.sym_eq) (branchCoord z.constr m))
    have hcast_eq :
        Fin.cast (congrArg σ.arity hR)
          (Fin.cast (congrArg σ.arity hmap₁.sym_eq) (branchCoord z.constr m)) =
        Fin.cast (congrArg σ.arity hmap₂.sym_eq) (branchCoord z.constr m) := by
      ext; simp
    rw [hcast_eq] at hcoord_m
    exact hcoord_m.homCountPointed_eq (branchStruct z.struct z.isFTree z.constr m)
      (isFTree_branchStruct z.struct z.isFTree z.constr m)
      (branchRoot z.struct z.isFTree z.constr m)
  · have hmap₂ : ¬CanMapTo z.root z.constr d₂ c₂ := fun h ↦ hmap₁ (hmap_iff.2 h)
    rw [homCountPointedConstraint_eq_zero_of_not_canMapTo z.root z.constr d₁ c₁ hmap₁,
      homCountPointedConstraint_eq_zero_of_not_canMapTo z.root z.constr d₂ c₂ hmap₂]

private noncomputable def foldGlueBranches {σ : RelSig.{u}} {R : σ.Rel}
    (branches : List (Fin (σ.arity R) × ((n : ℕ) × RelStruct σ (Fin n) × Fin n)))
    {τ₀ : Type} (T₀ : RelStruct σ τ₀) (t₀ : τ₀) (c₀ : Constraint T₀) (hR₀ : c₀.sym = R) :
    (τ : Type) × (T : RelStruct σ τ) × τ × Constraint T :=
  match branches with
  | [] => ⟨τ₀, T₀, t₀, c₀⟩
  | (s, ⟨_, Tb, tb⟩) :: rest =>
    let s' : Fin (σ.arity c₀.sym) := Fin.cast (congrArg σ.arity hR₀.symm) s
    let T₁ := glueAtStruct T₀ (c₀.tuple s') Tb tb
    let ι₁ := glueLeftHom T₀ (c₀.tuple s') Tb tb
    foldGlueBranches rest T₁ (.inl t₀) (ι₁.mapConstraint c₀) hR₀

private lemma foldGlueBranches_spec {σ : RelSig.{u}} {R : σ.Rel} {δ : Type w}
    (branches : List (Fin (σ.arity R) × ((n : ℕ) × RelStruct σ (Fin n) × Fin n)))
    (hbranches : ∀ b ∈ branches, IsFTree b.2.2.1)
    {τ₀ : Type} [Finite τ₀] (T₀ : RelStruct σ τ₀) (hT₀ : IsFTree T₀)
    (t₀ : τ₀) (c₀ : Constraint T₀) (ht₀ : t₀ ∈ c₀.varFinset) (hR₀ : c₀.sym = R)
    (D : RelStruct σ δ) :
    let res := foldGlueBranches branches T₀ t₀ c₀ hR₀
    Finite res.1 ∧
    IsFTree res.2.1 ∧
    res.2.2.1 ∈ res.2.2.2.varFinset ∧
    res.2.2.2.sym = R ∧
    (∀ (d : δ) (c' : Constraint D) (hRc' : R = c'.sym),
      homCountPointedConstraint res.2.1 res.2.2.1 res.2.2.2 D d c' =
        homCountPointedConstraint T₀ t₀ c₀ D d c' *
          (branches.map fun b ↦
            homCountPointed b.2.2.1 b.2.2.2 D
              (c'.tuple (Fin.cast (congrArg σ.arity hRc') b.1))).prod) := by
  induction branches generalizing τ₀ with
  | nil =>
    refine ⟨‹Finite τ₀›, hT₀, ht₀, hR₀, fun d c' _ ↦ by simp [foldGlueBranches]⟩
  | cons hd tl ih =>
    rcases hd with ⟨s, ⟨nb, Tb, tb⟩⟩
    have hTb : IsFTree Tb := hbranches _ (List.mem_cons_self ..)
    have htl : ∀ b ∈ tl, IsFTree b.2.2.1 := fun b hb ↦ hbranches b (List.mem_cons_of_mem _ hb)
    let s' : Fin (σ.arity c₀.sym) := Fin.cast (congrArg σ.arity hR₀.symm) s
    let T₁ := glueAtStruct T₀ (c₀.tuple s') Tb tb
    let ι₁ := glueLeftHom T₀ (c₀.tuple s') Tb tb
    have hT₁ : IsFTree T₁ := isFTree_glueAtStruct hT₀ (c₀.tuple s') hTb tb
    have ht₁ : (.inl t₀ : τ₀ ⊕ {x : Fin nb // x ≠ tb}) ∈ (ι₁.mapConstraint c₀).varFinset := by
      rw [Constraint.mem_varFinset_iff]
      obtain ⟨i, hi⟩ := (c₀.mem_varFinset_iff t₀).1 ht₀
      refine ⟨i, ?_⟩
      change ι₁ (c₀.tuple i) = Sum.inl t₀
      rw [glueLeftHom_apply, hi]
    obtain ⟨hF, hTr, htm, hRs, hcnt⟩ := ih htl T₁ hT₁ (.inl t₀) (ι₁.mapConstraint c₀) ht₁ hR₀
    refine ⟨hF, hTr, htm, hRs, fun d c' hRc' ↦ ?_⟩
    rw [foldGlueBranches, hcnt d c' hRc']
    have hR0c' : c₀.sym = c'.sym := hR₀.trans hRc'
    rw [homCountPointedConstraint_glueAtStruct T₀ t₀ c₀ s' Tb tb D d c' hR0c']
    have hcast : Fin.cast (congrArg σ.arity hR0c') s' = Fin.cast (congrArg σ.arity hRc') s := by
      ext; simp [s']
    rw [hcast, List.map_cons, List.prod_cons, mul_assoc]

/-- Claim 9 (`main.tex:999-1030`): for any two `z₁, z₂ ∈ 𝒵` with the same designated relation
symbol `z₁.constr.sym = z₂.constr.sym`, there exists `z ∈ 𝒵` such that for every `(d, c')` in `D`,
`Hom(z; D, d, c') = Hom(z₁; D, d, c') * Hom(z₂; D, d, c')`. -/
theorem homPartition_claim9 {σ : RelSig.{u}} [Finite σ.Rel] {δ : Type w} [Finite δ]
    (D : RelStruct σ δ) (z₁ z₂ : RootedConstrFTree σ)
    (hR : z₁.constr.sym = z₂.constr.sym) :
    ∃ z : RootedConstrFTree σ, ∀ (d : δ) (c' : Constraint D),
      homCountPointedConstraint z.struct z.root z.constr D d c' =
        homCountPointedConstraint z₁.struct z₁.root z₁.constr D d c' *
        homCountPointedConstraint z₂.struct z₂.root z₂.constr D d c' := by
  classical
  cases nonempty_fintype σ.Rel
  let R := z₁.constr.sym
  have hR₂ : z₂.constr.sym = R := hR.symm
  obtain ⟨s₁, hs₁⟩ := (z₁.constr.mem_varFinset_iff z₁.root).1 z₁.root_mem
  obtain ⟨s₂', hs₂'⟩ := (z₂.constr.mem_varFinset_iff z₂.root).1 z₂.root_mem
  let s₂ : Fin (σ.arity R) := Fin.cast (congrArg σ.arity hR₂) s₂'
  let gen : Fin (σ.arity R) → Fin (σ.arity R) → Prop := fun a b ↦
    z₁.constr.tuple a = z₁.constr.tuple b ∨
    z₂.constr.tuple (Fin.cast (congrArg σ.arity hR) a) =
      z₂.constr.tuple (Fin.cast (congrArg σ.arity hR) b) ∨
    (a = s₁ ∧ b = s₂)
  let setoidE : Setoid (Fin (σ.arity R)) :=
    { r := Relation.EqvGen gen
      iseqv := Relation.EqvGen.is_equivalence gen }
  let q : Fin (σ.arity R) → Quotient setoidE := Quotient.mk setoidE
  have hq_s1_s2 : q s₁ = q s₂ :=
    Quotient.sound (Relation.EqvGen.rel s₁ s₂ (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  let T₀ := singleConstraintStruct R q
  let t₀ : {a : Quotient setoidE // ∃ i, q i = a} := ⟨q s₁, ⟨s₁, rfl⟩⟩
  let c₀ := singleConstraintConstr R q
  have ht₀ : t₀ ∈ c₀.varFinset := mem_varFinset_singleConstraintConstr R q s₁
  have hT₀ : IsFTree T₀ := isFTree_singleConstraintStruct R q
  have hcan_iff : ∀ (d : δ) (c' : Constraint D),
      CanMapTo t₀ c₀ d c' ↔
        CanMapTo z₁.root z₁.constr d c' ∧ CanMapTo z₂.root z₂.constr d c' := by
    intro d c'
    rw [canMapTo_singleConstraintConstr_iff R q s₁ d c']
    constructor
    · rintro ⟨hRc', hcompat, hroot⟩
      have hR1c' : z₁.constr.sym = c'.sym := hRc'
      have hR2c' : z₂.constr.sym = c'.sym := hR₂.trans hRc'
      refine ⟨(canMapTo_iff _ _ _ _).2 ⟨hR1c', fun a b hab ↦ ?_, fun a ha ↦ ?_⟩,
        (canMapTo_iff _ _ _ _).2 ⟨hR2c', fun a b hab ↦ ?_, fun a ha ↦ ?_⟩⟩
      · exact hcompat a b (Quotient.sound (Relation.EqvGen.rel a b (Or.inl hab)))
      · exact hroot a (Quotient.sound (Relation.EqvGen.rel a s₁ (Or.inl (ha.trans hs₁.symm))))
      · let a' := Fin.cast (congrArg σ.arity hR₂) a
        let b' := Fin.cast (congrArg σ.arity hR₂) b
        have hab' : z₂.constr.tuple (Fin.cast (congrArg σ.arity hR) a') =
            z₂.constr.tuple (Fin.cast (congrArg σ.arity hR) b') := by
          simpa [a', b'] using hab
        have hqab : q a' = q b' :=
          Quotient.sound (Relation.EqvGen.rel a' b' (Or.inr (Or.inl hab')))
        simpa [a', b'] using hcompat a' b' hqab
      · let a' := Fin.cast (congrArg σ.arity hR₂) a
        have ha' : z₂.constr.tuple (Fin.cast (congrArg σ.arity hR) a') =
            z₂.constr.tuple (Fin.cast (congrArg σ.arity hR) s₂) := by
          simpa [a', s₂] using ha.trans hs₂'.symm
        have hqa : q a' = q s₁ :=
          (Quotient.sound (Relation.EqvGen.rel a' s₂ (Or.inr (Or.inl ha')))).trans hq_s1_s2.symm
        simpa [a'] using hroot a' hqa
    · rintro ⟨h1, h2⟩
      rcases (canMapTo_iff _ _ _ _).1 h1 with ⟨hR1c', hcomp1, hroot1⟩
      rcases (canMapTo_iff _ _ _ _).1 h2 with ⟨hR2c', hcomp2, hroot2⟩
      have hgen_eq : ∀ a b : Fin (σ.arity R), Relation.EqvGen gen a b →
          c'.tuple (Fin.cast (congrArg σ.arity hR1c') a) =
          c'.tuple (Fin.cast (congrArg σ.arity hR1c') b) := by
        intro a b hab
        induction hab with
        | rel x y hxy =>
          rcases hxy with hxy1 | hxy2 | ⟨hx, hy⟩
          · exact hcomp1 x y hxy1
          · have h2e := hcomp2 (Fin.cast (congrArg σ.arity hR) x)
              (Fin.cast (congrArg σ.arity hR) y) hxy2
            simpa using h2e
          · rw [hx, hy]
            have h1r := hroot1 s₁ hs₁
            have h2r := hroot2 s₂' hs₂'
            have hcast2 : Fin.cast (congrArg σ.arity hR1c') s₂ =
                Fin.cast (congrArg σ.arity hR2c') s₂' := by ext; simp [s₂]
            rw [h1r, hcast2, h2r]
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      refine ⟨hR1c', fun a b hab ↦ hgen_eq a b (Quotient.exact hab), fun a ha ↦ ?_⟩
      exact (hgen_eq a s₁ (Quotient.exact ha)).trans (hroot1 s₁ hs₁)
  let toItem1 : FTreeBranchIdx z₁.constr →
      Fin (σ.arity R) × ((n : ℕ) × RelStruct σ (Fin n) × Fin n) := fun m ↦
    let Tm := branchStruct z₁.struct z₁.isFTree z₁.constr m
    let e := (Fintype.equivFin (branchElem z₁.struct z₁.isFTree z₁.constr m)).symm
    (branchCoord z₁.constr m,
      ⟨Fintype.card (branchElem z₁.struct z₁.isFTree z₁.constr m),
       Tm.comapEquiv e, e.symm (branchRoot z₁.struct z₁.isFTree z₁.constr m)⟩)
  let toItem2 : FTreeBranchIdx z₂.constr →
      Fin (σ.arity R) × ((n : ℕ) × RelStruct σ (Fin n) × Fin n) := fun m ↦
    let Tm := branchStruct z₂.struct z₂.isFTree z₂.constr m
    let e := (Fintype.equivFin (branchElem z₂.struct z₂.isFTree z₂.constr m)).symm
    (Fin.cast (congrArg σ.arity hR₂) (branchCoord z₂.constr m),
      ⟨Fintype.card (branchElem z₂.struct z₂.isFTree z₂.constr m),
       Tm.comapEquiv e, e.symm (branchRoot z₂.struct z₂.isFTree z₂.constr m)⟩)
  let l₁ := (Finset.univ : Finset (FTreeBranchIdx z₁.constr)).toList
  let l₂ := (Finset.univ : Finset (FTreeBranchIdx z₂.constr)).toList
  let branches := l₁.map toItem1 ++ l₂.map toItem2
  have hbranches : ∀ b ∈ branches, IsFTree b.2.2.1 := by
    intro b hb
    rcases List.mem_append.1 hb with hb1 | hb2
    · rcases List.mem_map.1 hb1 with ⟨m, _, rfl⟩
      exact isFTree_comapEquiv (isFTree_branchStruct z₁.struct z₁.isFTree z₁.constr m) _
    · rcases List.mem_map.1 hb2 with ⟨m, _, rfl⟩
      exact isFTree_comapEquiv (isFTree_branchStruct z₂.struct z₂.isFTree z₂.constr m) _
  obtain ⟨hFres, hTres, htres, hRres, hcnt⟩ :=
    foldGlueBranches_spec branches hbranches T₀ hT₀ t₀ c₀ ht₀ (singleConstraintConstr_sym R q) D
  let res := foldGlueBranches branches T₀ t₀ c₀ (singleConstraintConstr_sym R q)
  have hF_res : Fintype res.1 := Fintype.ofFinite res.1
  let z := @toRootedConstrFTree σ res.1 hF_res res.2.1 hTres res.2.2.1 res.2.2.2 htres
  refine ⟨z, fun d c' ↦ ?_⟩
  rw [homCountPointedConstraint_toRootedConstrFTree]
  by_cases hRc' : R = c'.sym
  · rw [hcnt d c' hRc']
    rw [homCountPointedConstraint_singleConstraintStruct R q s₁ D d c']
    have hcongr1 : ∀ (m : FTreeBranchIdx z₁.constr),
        homCountPointed (toItem1 m).2.2.1 (toItem1 m).2.2.2 D
          (c'.tuple (Fin.cast (congrArg σ.arity hRc') (toItem1 m).1)) =
        homCountPointed (branchStruct z₁.struct z₁.isFTree z₁.constr m)
          (branchRoot z₁.struct z₁.isFTree z₁.constr m) D
          (c'.tuple (Fin.cast (congrArg σ.arity hRc') (branchCoord z₁.constr m))) := by
      intro m
      let Tm := branchStruct z₁.struct z₁.isFTree z₁.constr m
      let e := (Fintype.equivFin (branchElem z₁.struct z₁.isFTree z₁.constr m)).symm
      let eD : RelIso D D := { toEquiv := Equiv.refl δ, map_rel_iff' := fun _ _ ↦ Iff.rfl }
      have h := homCountPointed_congr (Tm.comapEquivIso e) eD
        (e.symm (branchRoot z₁.struct z₁.isFTree z₁.constr m))
        (c'.tuple (Fin.cast (congrArg σ.arity hRc') (branchCoord z₁.constr m)))
      rw [RelStruct.comapEquivIso_apply, e.apply_symm_apply] at h
      exact h
    have hcongr2 : ∀ (m : FTreeBranchIdx z₂.constr),
        homCountPointed (toItem2 m).2.2.1 (toItem2 m).2.2.2 D
          (c'.tuple (Fin.cast (congrArg σ.arity hRc') (toItem2 m).1)) =
        homCountPointed (branchStruct z₂.struct z₂.isFTree z₂.constr m)
          (branchRoot z₂.struct z₂.isFTree z₂.constr m) D
          (c'.tuple (Fin.cast (congrArg σ.arity (hR₂.trans hRc')) (branchCoord z₂.constr m))) := by
      intro m
      let Tm := branchStruct z₂.struct z₂.isFTree z₂.constr m
      let e := (Fintype.equivFin (branchElem z₂.struct z₂.isFTree z₂.constr m)).symm
      let eD : RelIso D D := { toEquiv := Equiv.refl δ, map_rel_iff' := fun _ _ ↦ Iff.rfl }
      have hcast : Fin.cast (congrArg σ.arity hRc')
          (Fin.cast (congrArg σ.arity hR₂) (branchCoord z₂.constr m)) =
          Fin.cast (congrArg σ.arity (hR₂.trans hRc')) (branchCoord z₂.constr m) := by ext; simp
      have h := homCountPointed_congr (Tm.comapEquivIso e) eD
        (e.symm (branchRoot z₂.struct z₂.isFTree z₂.constr m))
        (c'.tuple (Fin.cast (congrArg σ.arity (hR₂.trans hRc')) (branchCoord z₂.constr m)))
      rw [RelStruct.comapEquivIso_apply, e.apply_symm_apply] at h
      change homCountPointed (Tm.comapEquiv e) (e.symm _) D
        (c'.tuple (Fin.cast (congrArg σ.arity hRc')
          (Fin.cast (congrArg σ.arity hR₂) (branchCoord z₂.constr m)))) = _
      rw [hcast]
      exact h
    split_ifs with hcan0
    · obtain ⟨hcan1, hcan2⟩ := (hcan_iff d c').1 hcan0
      rw [one_mul, homCountPointedConstraint_eq_prod z₁.struct z₁.isFTree z₁.root z₁.constr
          z₁.root_mem D d c' hcan1,
        homCountPointedConstraint_eq_prod z₂.struct z₂.isFTree z₂.root z₂.constr z₂.root_mem
          D d c' hcan2]
      rw [List.map_append, List.prod_append, List.map_map, List.map_map]
      congr 1
      · have hprod1 : ∀ f : FTreeBranchIdx z₁.constr → ℕ,
            (l₁.map f).prod = ∏ m : FTreeBranchIdx z₁.constr, f m := fun f ↦ by
          dsimp only [l₁]
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hprod1]
        exact Finset.prod_congr rfl fun m _ ↦ hcongr1 m
      · have hprod2 : ∀ f : FTreeBranchIdx z₂.constr → ℕ,
            (l₂.map f).prod = ∏ m : FTreeBranchIdx z₂.constr, f m := fun f ↦ by
          dsimp only [l₂]
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hprod2]
        exact Finset.prod_congr rfl fun m _ ↦ hcongr2 m
    · rw [zero_mul]
      by_cases h1 : CanMapTo z₁.root z₁.constr d c'
      · have h2 : ¬CanMapTo z₂.root z₂.constr d c' := fun h2 ↦ hcan0 ((hcan_iff d c').2 ⟨h1, h2⟩)
        rw [homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ h2, mul_zero]
      · rw [homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ h1, zero_mul]
  · have hnot0 : ¬CanMapTo res.2.2.1 res.2.2.2 d c' := fun h ↦ hRc' (hRres.symm.trans h.sym_eq)
    have hnot1 : ¬CanMapTo z₁.root z₁.constr d c' := fun h ↦ hRc' h.sym_eq
    rw [homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ hnot0,
      homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ hnot1, zero_mul]

/-- Claim 8 (`main.tex:977-995`): distinct pairs `(j₁, ℓ₁) ≠ (j₂, ℓ₂)` arising from nonempty
incidences `(d₁, c₁)` and `(d₂, c₂)` are separated by some `z ∈ 𝒵`. -/
theorem homPartition_claim8 {σ : RelSig.{u}} {δ : Type w} [Finite δ]
    (D : RelStruct σ δ) {d₁ d₂ : δ} {c₁ c₂ : Constraint D}
    (hd₁ : d₁ ∈ c₁.varFinset) (hd₂ : d₂ ∈ c₂.varFinset)
    (hne : ¬HomFTreeConstrRel D c₁ c₂ ∨ labelMatrix D d₁ c₁ ≠ labelMatrix D d₂ c₂) :
    ∃ z : RootedConstrFTree σ,
      homCountPointedConstraint z.struct z.root z.constr D d₁ c₁ ≠
      homCountPointedConstraint z.struct z.root z.constr D d₂ c₂ := by
  classical
  obtain ⟨s₁, hs₁⟩ := (c₁.mem_varFinset_iff d₁).1 hd₁
  obtain ⟨s₂, hs₂⟩ := (c₂.mem_varFinset_iff d₂).1 hd₂
  let T₁ := singleConstraintStruct c₁.sym c₁.tuple
  let t₁ : {a : δ // ∃ i, c₁.tuple i = a} := ⟨c₁.tuple s₁, ⟨s₁, rfl⟩⟩
  let sc₁ := singleConstraintConstr c₁.sym c₁.tuple
  have ht₁ : t₁ ∈ sc₁.varFinset := mem_varFinset_singleConstraintConstr c₁.sym c₁.tuple s₁
  have hT₁ : IsFTree T₁ := isFTree_singleConstraintStruct c₁.sym c₁.tuple
  have hcan11 : CanMapTo t₁ sc₁ d₁ c₁ :=
    (canMapTo_singleConstraintConstr_iff c₁.sym c₁.tuple s₁ d₁ c₁).2
      ⟨rfl, fun _ _ h ↦ h, fun _ h ↦ h.trans hs₁⟩
  by_cases h12 : CanMapTo t₁ sc₁ d₂ c₂
  · let T₂ := singleConstraintStruct c₂.sym c₂.tuple
    let t₂ : {a : δ // ∃ i, c₂.tuple i = a} := ⟨c₂.tuple s₂, ⟨s₂, rfl⟩⟩
    let sc₂ := singleConstraintConstr c₂.sym c₂.tuple
    have ht₂ : t₂ ∈ sc₂.varFinset := mem_varFinset_singleConstraintConstr c₂.sym c₂.tuple s₂
    have hT₂ : IsFTree T₂ := isFTree_singleConstraintStruct c₂.sym c₂.tuple
    have hcan22 : CanMapTo t₂ sc₂ d₂ c₂ :=
      (canMapTo_singleConstraintConstr_iff c₂.sym c₂.tuple s₂ d₂ c₂).2
        ⟨rfl, fun _ _ h ↦ h, fun _ h ↦ h.trans hs₂⟩
    by_cases h21 : CanMapTo t₂ sc₂ d₁ c₁
    · rcases (canMapTo_singleConstraintConstr_iff c₁.sym c₁.tuple s₁ d₂ c₂).1 h12 with
        ⟨hR, hcomp12, hroot12⟩
      rcases (canMapTo_singleConstraintConstr_iff c₂.sym c₂.tuple s₂ d₁ c₁).1 h21 with
        ⟨hR', hcomp21, hroot21⟩
      have heq_pat : ∀ s s' : Fin (σ.arity c₁.sym),
          c₁.tuple s = c₁.tuple s' ↔
          c₂.tuple (Fin.cast (congrArg σ.arity hR) s) =
            c₂.tuple (Fin.cast (congrArg σ.arity hR) s') := by
        intro s s'
        constructor
        · intro h; exact hcomp12 s s' h
        · intro h
          have h' := hcomp21 (Fin.cast (congrArg σ.arity hR) s)
            (Fin.cast (congrArg σ.arity hR) s') h
          simpa using h'
      have hlab_eq : labelMatrix D d₁ c₁ = labelMatrix D d₂ c₂ := by
        cases c₁ with | mk R₁ u₁ => cases c₂ with | mk R₂ u₂ =>
        dsimp only [Constraint.sym_sigma] at hR hR'; subst hR
        let c₁' : Constraint D := ⟨R₁, u₁⟩
        let c₂' : Constraint D := ⟨R₁, u₂⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        change labelSet D d₁ c₁' = labelSet D d₂ c₂'
        ext s
        refine (mem_labelSet_iff D d₁ c₁' s).trans (Iff.trans ?_ (mem_labelSet_iff D d₂ c₂' s).symm)
        exact ⟨fun h ↦ hroot12 s (h.trans hs₁.symm), fun h ↦ hroot21 s (h.trans hs₂.symm)⟩
      have hnotQ : ¬HomFTreeConstrRel D c₁ c₂ := hne.resolve_right (not_not.2 hlab_eq)
      have hex_s : ∃ s : Fin (σ.arity c₁.sym),
          ¬HomFTreeElemRel D (c₁.tuple s) (c₂.tuple (Fin.cast (congrArg σ.arity hR) s)) := by
        by_contra hall
        push Not at hall
        exact hnotQ ⟨hR, heq_pat, hall⟩
      obtain ⟨s₀, hs₀⟩ := hex_s
      unfold HomFTreeElemRel at hs₀
      push Not at hs₀
      obtain ⟨nT, Tf, hTf, tf, hdiff⟩ := hs₀
      let s₀' : Fin (σ.arity sc₁.sym) :=
        Fin.cast (congrArg σ.arity (singleConstraintConstr_sym c₁.sym c₁.tuple).symm) s₀
      let Tg := glueAtStruct T₁ (sc₁.tuple s₀') Tf tf
      let ι₁ := glueLeftHom T₁ (sc₁.tuple s₀') Tf tf
      have hTg : IsFTree Tg := isFTree_glueAtStruct hT₁ (sc₁.tuple s₀') hTf tf
      have htg : (.inl t₁ : _ ⊕ {x : Fin nT // x ≠ tf}) ∈ (ι₁.mapConstraint sc₁).varFinset := by
        rw [Constraint.mem_varFinset_iff]
        refine ⟨Fin.cast
          (congrArg σ.arity (singleConstraintConstr_sym c₁.sym c₁.tuple).symm) s₁, ?_⟩
        change ι₁ (sc₁.tuple _) = Sum.inl t₁
        rw [glueLeftHom_apply]
        exact congrArg Sum.inl (singleConstraintConstr_tuple c₁.sym c₁.tuple s₁)
      have hFg : Fintype ({a : δ // ∃ i, c₁.tuple i = a} ⊕ {x : Fin nT // x ≠ tf}) :=
        Fintype.ofFinite _
      let z := @toRootedConstrFTree σ _ hFg Tg hTg (.inl t₁) (ι₁.mapConstraint sc₁) htg
      refine ⟨z, ?_⟩
      rw [homCountPointedConstraint_toRootedConstrFTree,
        homCountPointedConstraint_toRootedConstrFTree]
      have hR1 : sc₁.sym = c₁.sym := singleConstraintConstr_sym c₁.sym c₁.tuple
      have hR2 : sc₁.sym = c₂.sym := hR1.trans hR
      rw [homCountPointedConstraint_glueAtStruct T₁ t₁ sc₁ s₀' Tf tf D d₁ c₁ hR1,
        homCountPointedConstraint_glueAtStruct T₁ t₁ sc₁ s₀' Tf tf D d₂ c₂ hR2,
        homCountPointedConstraint_singleConstraintStruct c₁.sym c₁.tuple s₁ D d₁ c₁,
        homCountPointedConstraint_singleConstraintStruct c₁.sym c₁.tuple s₁ D d₂ c₂]
      dsimp only [t₁, sc₁] at hcan11 h12
      simp only [hcan11, h12, ↓reduceIte, one_mul]
      have hc1 : Fin.cast (congrArg σ.arity hR1) s₀' = s₀ := by ext; simp [s₀']
      have hc2 : Fin.cast (congrArg σ.arity hR2) s₀' = Fin.cast (congrArg σ.arity hR) s₀ := by
        ext; simp [s₀']
      rw [hc1, hc2]
      exact hdiff
    · have hF₂ : Fintype {a : δ // ∃ i, c₂.tuple i = a} := Fintype.ofFinite _
      let z := @toRootedConstrFTree σ _ hF₂ T₂ hT₂ t₂ sc₂ ht₂
      refine ⟨z, ?_⟩
      rw [homCountPointedConstraint_toRootedConstrFTree,
        homCountPointedConstraint_toRootedConstrFTree,
        homCountPointedConstraint_singleConstraintStruct c₂.sym c₂.tuple s₂ D d₁ c₁,
        homCountPointedConstraint_singleConstraintStruct c₂.sym c₂.tuple s₂ D d₂ c₂]
      dsimp only [t₂, sc₂] at hcan22 h21
      simp only [hcan22, h21, ↓reduceIte]
      decide
  · have hF₁ : Fintype {a : δ // ∃ i, c₁.tuple i = a} := Fintype.ofFinite _
    let z := @toRootedConstrFTree σ _ hF₁ T₁ hT₁ t₁ sc₁ ht₁
    refine ⟨z, ?_⟩
    rw [homCountPointedConstraint_toRootedConstrFTree,
      homCountPointedConstraint_toRootedConstrFTree,
      homCountPointedConstraint_singleConstraintStruct c₁.sym c₁.tuple s₁ D d₁ c₁,
      homCountPointedConstraint_singleConstraintStruct c₁.sym c₁.tuple s₁ D d₂ c₂]
    dsimp only [t₁, sc₁] at hcan11 h12
    simp only [hcan11, h12, ↓reduceIte]
    decide

/-! ### Lemma `le:homtopartition` (`main.tex:908-1032`) and Claim 7 (`cl:existsC`) -/

private lemma homPartition_dParam_uniform {σ : RelSig.{u}} {δ : Type w} [Finite δ]
    {ι : Type*} (D : RelStruct σ δ) (pClass : δ → ι)
    (hp_iff : ∀ d₁ d₂ : δ, pClass d₁ = pClass d₂ ↔ HomFTreeElemRel D d₁ d₂)
    {c₁ c₂ : Constraint D} (hc : HomFTreeConstrRel D c₁ c₂)
    (ℓ : Label σ) (i : ι) :
    Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c₁ = ℓ} =
    Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c₂ = ℓ} := by
  classical
  cases nonempty_fintype δ
  obtain ⟨hR, heq, hcoord⟩ := hc
  have hnonempty : ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))), S.Nonempty →
      Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c₁ = ⟨R, S⟩} =
      Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c₂ = ⟨R, S⟩} := by
    intro R S hS
    by_cases hR1 : c₁.sym = R
    · cases c₁ with | mk R₁ t₁ => cases c₂ with | mk R₂ t₂ =>
      dsimp only [Constraint.sym_sigma] at hR hR1
      subst hR; subst hR1
      obtain ⟨s₀, hs₀⟩ := hS
      let c₁' : Constraint D := ⟨R₁, t₁⟩
      let c₂' : Constraint D := ⟨R₁, t₂⟩
      have hcond : ∀ (c : Constraint D) (hcR : c.sym = R₁) (d : δ),
          labelMatrix D d c = ⟨R₁, S⟩ ↔
            d = c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s₀) ∧
            ∀ s : Fin (σ.arity R₁),
              c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s) =
                c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s₀) ↔ s ∈ S := by
        intro c hcR d
        cases c with | mk Rc tc =>
        dsimp only [Constraint.sym_sigma] at hcR; subst hcR
        let c' : Constraint D := ⟨Rc, tc⟩
        constructor
        · intro hlab
          have hset : labelSet D d c' = S := eq_of_heq (Sigma.mk.inj hlab).2
          have hds : c'.tuple s₀ = d := (mem_labelSet_iff D d c' s₀).1 (hset ▸ hs₀)
          refine ⟨hds.symm, fun s ↦ ?_⟩
          change c'.tuple s = c'.tuple s₀ ↔ s ∈ S
          rw [hds, ← mem_labelSet_iff D d c' s, hset]
          exact Iff.rfl
        · rintro ⟨rfl, hss⟩
          refine Sigma.ext rfl (heq_of_eq ?_)
          change labelSet D (c'.tuple s₀) c' = S
          ext s
          exact (mem_labelSet_iff D (c'.tuple s₀) c' s).trans (hss s)
      have hcard_fn : ∀ (c : Constraint D) (hcR : c.sym = R₁),
          Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c = ⟨R₁, S⟩} =
            if pClass (c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s₀)) = i ∧
              ∀ s : Fin (σ.arity R₁),
                c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s) =
                  c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s₀) ↔ s ∈ S
            then 1 else 0 := by
        intro c hcR
        split_ifs with h
        · rw [Nat.card_eq_one_iff_unique]
          refine ⟨⟨fun ⟨d₁, _, hl₁⟩ ⟨d₂, _, hl₂⟩ ↦ Subtype.ext
            (((hcond c hcR d₁).1 hl₁).1.trans ((hcond c hcR d₂).1 hl₂).1.symm)⟩,
            ⟨⟨c.tuple (Fin.cast (congrArg σ.arity hcR.symm) s₀), h.1,
              (hcond c hcR _).2 ⟨rfl, h.2⟩⟩⟩⟩
        · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨d, hd, hl⟩ ↦ h (by
            rcases (hcond c hcR d).1 hl with ⟨rfl, hss⟩; exact ⟨hd, hss⟩)⟩
      have hiff :
          (pClass (c₁'.tuple s₀) = i ∧ ∀ s, c₁'.tuple s = c₁'.tuple s₀ ↔ s ∈ S) ↔
          (pClass (c₂'.tuple s₀) = i ∧ ∀ s, c₂'.tuple s = c₂'.tuple s₀ ↔ s ∈ S) := by
        have hp0 : pClass (c₁'.tuple s₀) = pClass (c₂'.tuple s₀) := (hp_iff _ _).2 (hcoord s₀)
        rw [hp0]
        exact and_congr_right fun _ ↦ forall_congr' fun s ↦ iff_congr (heq s s₀) Iff.rfl
      rw [hcard_fn c₁' rfl, hcard_fn c₂' rfl]
      exact if_congr hiff rfl rfl
    · have hR2 : c₂.sym ≠ R := hR ▸ hR1
      have hz : ∀ c : Constraint D, c.sym ≠ R →
          Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c = ⟨R, S⟩} = 0 := fun c hcR ↦ by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, _, hl⟩ ↦ hcR (Sigma.mk.inj hl).1⟩
      rw [hz c₁ hR1, hz c₂ hR2]
  rcases ℓ with ⟨R, S⟩
  by_cases hS : S.Nonempty
  · exact hnonempty R S hS
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    by_cases hR1 : c₁.sym = R
    · have hR2 : c₂.sym = R := hR.symm.trans hR1
      have hsum : ∀ (c : Constraint D), c.sym = R →
          ∑ S' : Finset (Fin (σ.arity R)),
            Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c = ⟨R, S'⟩} =
          Nat.card {d : δ // pClass d = i} := by
        intro c hcR
        cases c with | mk Rc tc =>
        dsimp only [Constraint.sym_sigma] at hcR; subst hcR
        let c' : Constraint D := ⟨Rc, tc⟩
        simp only [Nat.card_eq_fintype_card]
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨_, ⟨d, hd, _⟩⟩ ↦ ⟨d, hd⟩
            invFun := fun ⟨d, hd⟩ ↦ ⟨labelSet D d c', ⟨d, hd, rfl⟩⟩
            left_inv := fun ⟨S', ⟨d, hd, hl⟩⟩ ↦ by
              have hS' : labelSet D d c' = S' := eq_of_heq (Sigma.mk.inj hl).2
              subst hS'; rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      have htot1 := hsum c₁ hR1
      have htot2 := hsum c₂ hR2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (σ.arity R))))]
        at htot1 htot2
      have hrest :
          ∑ S' ∈ Finset.univ.erase ∅,
            Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c₁ = ⟨R, S'⟩} =
          ∑ S' ∈ Finset.univ.erase ∅,
            Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c₂ = ⟨R, S'⟩} := by
        refine Finset.sum_congr rfl fun S' hS' ↦ hnonempty R S' ?_
        exact Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS')
      omega
    · have hR2 : c₂.sym ≠ R := hR ▸ hR1
      have hz : ∀ c : Constraint D, c.sym ≠ R →
          Nat.card {d : δ // pClass d = i ∧ labelMatrix D d c = ⟨R, ∅⟩} = 0 := fun c hcR ↦ by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, _, hl⟩ ↦ hcR (Sigma.mk.inj hl).1⟩
      rw [hz c₁ hR1, hz c₂ hR2]

private lemma homPartition_cParam_uniform {σ : RelSig.{u}} [Finite σ.Rel]
    {δ : Type w} [Finite δ] {ι κ : Type*} [Finite κ]
    (D : RelStruct σ δ) (pClass : δ → ι) (qClass : Constraint D → κ)
    (hp_iff : ∀ d₁ d₂ : δ, pClass d₁ = pClass d₂ ↔ HomFTreeElemRel D d₁ d₂)
    (hq_iff : ∀ c₁ c₂ : Constraint D, qClass c₁ = qClass c₂ ↔ HomFTreeConstrRel D c₁ c₂)
    {d₁ d₂ : δ} (hp : pClass d₁ = pClass d₂) (ℓ : Label σ) (j : κ) :
    Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d₁ c = ℓ} =
    Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d₂ c = ℓ} := by
  classical
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype δ
  cases nonempty_fintype κ
  let i := pClass d₁
  have hp1 : pClass d₁ = i := rfl
  have hp2 : pClass d₂ = i := hp.symm
  let nVal : κ → Label σ → RootedConstrFTree σ → ℕ := fun j' ℓ' z ↦
    if h : ∃ d : δ, ∃ c : Constraint D, pClass d = i ∧ qClass c = j' ∧ labelMatrix D d c = ℓ' then
      homCountPointedConstraint z.struct z.root z.constr D h.choose h.choose_spec.choose
    else 0
  have hnVal_eq : ∀ (d : δ) (c : Constraint D) (z : RootedConstrFTree σ),
      pClass d = i →
      homCountPointedConstraint z.struct z.root z.constr D d c =
        nVal (qClass c) (labelMatrix D d c) z := by
    intro d c z hd
    have hex : ∃ d' : δ, ∃ c' : Constraint D,
        pClass d' = i ∧ qClass c' = qClass c ∧ labelMatrix D d' c' = labelMatrix D d c :=
      ⟨d, c, hd, rfl, rfl⟩
    simp only [nVal, hex, ↓reduceDIte]
    have hq : HomFTreeConstrRel D c hex.choose_spec.choose :=
      (hq_iff _ _).1 hex.choose_spec.choose_spec.2.1.symm
    exact homPartition_claim6 D z hq hex.choose_spec.choose_spec.2.2.symm
  let K : Set (κ × Label σ) := {p | ∃ z : RootedConstrFTree σ, nVal p.1 p.2 z ≠ 0}
  have hK_iff : ∀ (j' : κ) (ℓ' : Label σ),
      (j', ℓ') ∈ K ↔ ∃ d : δ, ∃ c : Constraint D,
        pClass d = i ∧ qClass c = j' ∧ labelMatrix D d c = ℓ' ∧ d ∈ c.varFinset := by
    intro j' ℓ'
    constructor
    · rintro ⟨z, hz⟩
      by_cases hex : ∃ d : δ, ∃ c : Constraint D,
          pClass d = i ∧ qClass c = j' ∧ labelMatrix D d c = ℓ'
      · simp only [nVal, hex, ↓reduceDIte] at hz
        let d' := hex.choose
        let c' := hex.choose_spec.choose
        have hspec := hex.choose_spec.choose_spec
        have hmap : CanMapTo z.root z.constr d' c' := by
          by_contra hnot
          exact hz (homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ hnot)
        rcases (canMapTo_iff _ _ _ _).1 hmap with ⟨hR, _, hroot⟩
        obtain ⟨s, hs⟩ := (z.constr.mem_varFinset_iff z.root).1 z.root_mem
        exact ⟨d', c', hspec.1, hspec.2.1, hspec.2.2,
          (c'.mem_varFinset_iff d').2 ⟨Fin.cast (congrArg σ.arity hR) s, hroot s hs⟩⟩
      · simp only [nVal, hex, ↓reduceDIte] at hz
        exact (hz rfl).elim
    · rintro ⟨d', c', hd', hq', hlab', hmem'⟩
      obtain ⟨s₀, hs₀⟩ := (c'.mem_varFinset_iff d').1 hmem'
      let T₀ := singleConstraintStruct c'.sym c'.tuple
      let t₀ : {a : δ // ∃ s, c'.tuple s = a} := ⟨c'.tuple s₀, ⟨s₀, rfl⟩⟩
      let sc₀ := singleConstraintConstr c'.sym c'.tuple
      have ht₀ : t₀ ∈ sc₀.varFinset := mem_varFinset_singleConstraintConstr c'.sym c'.tuple s₀
      have hF₀ : Fintype {a : δ // ∃ s, c'.tuple s = a} := Fintype.ofFinite _
      let z := @toRootedConstrFTree σ _ hF₀ T₀ (isFTree_singleConstraintStruct _ _) t₀ sc₀ ht₀
      refine ⟨z, ?_⟩
      rw [← hq', ← hlab', ← hnVal_eq d' c' z hd', homCountPointedConstraint_toRootedConstrFTree,
        homCountPointedConstraint_singleConstraintStruct]
      have hcan : CanMapTo t₀ sc₀ d' c' :=
        (canMapTo_singleConstraintConstr_iff c'.sym c'.tuple s₀ d' c').2
          ⟨rfl, fun _ _ h ↦ h, fun _ h ↦ h.trans hs₀⟩
      split_ifs with h1
      · decide
      · exact absurd hcan h1
  let X : Set (K → ℝ) :=
    {v | ∃ z : RootedConstrFTree σ, v = fun k : K ↦ (nVal k.1.1 k.1.2 z : ℝ)}
  have hX_closed : IsHadamardClosed X := by
    rw [isHadamardClosed_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, rfl⟩ k; exact Nat.cast_nonneg _
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
      have hex_k : ∃ k : K, (nVal k.1.1 k.1.2 z₁ : ℝ) * (nVal k.1.1 k.1.2 z₂ : ℝ) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex_k
      have h1nz : nVal k.1.1 k.1.2 z₁ ≠ 0 := fun h ↦ hk (by simp [h])
      have h2nz : nVal k.1.1 k.1.2 z₂ ≠ 0 := fun h ↦ hk (by simp [h])
      obtain ⟨d', c', hd', hq', hlab', _⟩ := (hK_iff k.1.1 k.1.2).1 k.2
      have h1 : homCountPointedConstraint z₁.struct z₁.root z₁.constr D d' c' ≠ 0 := by
        rwa [hnVal_eq d' c' z₁ hd', hq', hlab']
      have h2 : homCountPointedConstraint z₂.struct z₂.root z₂.constr D d' c' ≠ 0 := by
        rwa [hnVal_eq d' c' z₂ hd', hq', hlab']
      have hcan1 : CanMapTo z₁.root z₁.constr d' c' := by
        by_contra h; exact h1 (homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ h)
      have hcan2 : CanMapTo z₂.root z₂.constr d' c' := by
        by_contra h; exact h2 (homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ h)
      obtain ⟨z, hz⟩ := homPartition_claim9 D z₁ z₂ (hcan1.sym_eq.trans hcan2.sym_eq.symm)
      refine ⟨z, ?_⟩
      ext k'
      obtain ⟨d₀, c₀, hd₀, hq₀, hlab₀, _⟩ := (hK_iff k'.1.1 k'.1.2).1 k'.2
      have hprod := hz d₀ c₀
      rw [hnVal_eq d₀ c₀ z hd₀, hnVal_eq d₀ c₀ z₁ hd₀, hnVal_eq d₀ c₀ z₂ hd₀, hq₀, hlab₀] at hprod
      dsimp only
      exact_mod_cast hprod.symm
  have hX_full : ∀ k : K, ∃ a ∈ X, a k ≠ 0 := by
    intro k
    obtain ⟨z, hz⟩ := k.2
    exact ⟨fun k' ↦ (nVal k'.1.1 k'.1.2 z : ℝ), ⟨z, rfl⟩, Nat.cast_ne_zero.2 hz⟩
  have hX_sep : ∀ k₁ k₂ : K, k₁ ≠ k₂ → (k₁, k₂) ∈ distinguishes X := by
    intro k₁ k₂ hne
    obtain ⟨d', c', hd', hq', hlab', hmem'⟩ := (hK_iff k₁.1.1 k₁.1.2).1 k₁.2
    obtain ⟨d'', c'', hd'', hq'', hlab'', hmem''⟩ := (hK_iff k₂.1.1 k₂.1.2).1 k₂.2
    have hne_pair : ¬HomFTreeConstrRel D c' c'' ∨ labelMatrix D d' c' ≠ labelMatrix D d'' c'' := by
      by_contra hboth
      push Not at hboth
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · rw [← hq', ← hq'']; exact (hq_iff c' c'').2 hboth.1
      · rw [← hlab', ← hlab'']; exact hboth.2
    obtain ⟨z, hz⟩ := homPartition_claim8 D hmem' hmem'' hne_pair
    rw [mem_distinguishes_iff]
    refine ⟨fun k ↦ (nVal k.1.1 k.1.2 z : ℝ), ⟨z, rfl⟩, ?_⟩
    rw [hnVal_eq d' c' z hd', hnVal_eq d'' c'' z hd'', hq', hlab', hq'', hlab''] at hz
    dsimp only
    exact_mod_cast hz
  let vec : δ → K → ℝ := fun d k ↦
    (Nat.card {c : Constraint D // qClass c = k.1.1 ∧ labelMatrix D d c = k.1.2} : ℝ)
  have hdot : ∀ a ∈ X, ∑ k : K, a k * vec d₁ k = ∑ k : K, a k * vec d₂ k := by
    rintro _ ⟨z, rfl⟩
    have heval : ∀ d : δ, pClass d = i →
        ∑ k : K, (nVal k.1.1 k.1.2 z : ℝ) * vec d k =
          (homCountPointed z.struct z.root D d : ℝ) := by
      intro d hd
      have hnat : homCountPointed z.struct z.root D d =
          ∑ j' : κ, ∑ ℓ' : Label σ,
            nVal j' ℓ' z *
              Nat.card {c : Constraint D // qClass c = j' ∧ labelMatrix D d c = ℓ'} := by
        rw [homCountPointed_eq_sum_homCountPointedConstraint z.struct z.root z.constr D d]
        exact sum_over_constraints_by_class_label D qClass d _ (fun j' ℓ' ↦ nVal j' ℓ' z)
          (fun c ↦ hnVal_eq d c z hd)
      have hsplit := Fintype.sum_subtype_add_sum_subtype (fun p : κ × Label σ ↦ p ∈ K)
        (fun p ↦ nVal p.1 p.2 z *
          Nat.card {c : Constraint D // qClass c = p.1 ∧ labelMatrix D d c = p.2})
      have hzero :
          ∑ p : {p : κ × Label σ // p ∉ K},
            nVal p.1.1 p.1.2 z *
              Nat.card {c : Constraint D // qClass c = p.1.1 ∧ labelMatrix D d c = p.1.2} = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have h0 : nVal p.1.1 p.1.2 z = 0 := by
          by_contra hnz; exact p.2 ⟨z, hnz⟩
        rw [h0, zero_mul]
      rw [hzero, add_zero] at hsplit
      rw [hnat, ← Fintype.sum_prod_type', ← hsplit]
      push_cast
      rfl
    rw [heval d₁ hp1, heval d₂ hp2]
    exact_mod_cast ((hp_iff d₁ d₂).1 hp) z.size z.struct z.isFTree z.root
  have hvec_eq : vec d₁ = vec d₂ :=
    hadamard_eq_of_dotProduct_eq hX_closed hX_full hX_sep hdot
  have hnonempty_eq : ∀ (R : σ.Rel) (S : Finset (Fin (σ.arity R))), S.Nonempty →
      Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d₁ c = ⟨R, S⟩} =
      Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d₂ c = ⟨R, S⟩} := by
    intro R S hS
    by_cases hK : (j, (⟨R, S⟩ : Label σ)) ∈ K
    · have h0 := congrFun hvec_eq ⟨(j, ⟨R, S⟩), hK⟩
      dsimp only [vec] at h0
      exact_mod_cast h0
    · have hz : ∀ d : δ, pClass d = i →
          Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d c = ⟨R, S⟩} = 0 := by
        intro d hd
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨c, hqc, hlab⟩ ↦ hK ((hK_iff j ⟨R, S⟩).2 ⟨d, c, hd, hqc, hlab, ?_⟩)⟩
        obtain ⟨s₀, hs₀⟩ := hS
        have hRc : c.sym = R := (Sigma.mk.inj hlab).1
        cases c with | mk Rc tc =>
        dsimp only [Constraint.sym_sigma] at hRc; subst hRc
        let c' : Constraint D := ⟨Rc, tc⟩
        have hset : labelSet D d c' = S := eq_of_heq (Sigma.mk.inj hlab).2
        exact (c'.mem_varFinset_iff d).2 ⟨s₀, (mem_labelSet_iff D d c' s₀).1 (hset ▸ hs₀)⟩
      rw [hz d₁ hp1, hz d₂ hp2]
  rcases ℓ with ⟨R, S⟩
  by_cases hS : S.Nonempty
  · exact hnonempty_eq R S hS
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hsum : ∀ d : δ,
        ∑ S' : Finset (Fin (σ.arity R)),
          Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d c = ⟨R, S'⟩} =
        Nat.card {c : Constraint D // qClass c = j ∧ c.sym = R} := by
      intro d
      have hcard_eq : ∀ S' : Finset (Fin (σ.arity R)),
          Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d c = ⟨R, S'⟩} =
          (Finset.univ.filter (fun c : Constraint D ↦ qClass c = j ∧ c.sym = R)
            |>.filter (fun c ↦ labelMatrix D d c = ⟨R, S'⟩)).card := by
        intro S'
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (Sigma.mk.inj h2).1⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      simp_rw [hcard_eq]
      have hsum_L :
          ∑ S' : Finset (Fin (σ.arity R)),
            ((Finset.univ.filter (fun c : Constraint D ↦ qClass c = j ∧ c.sym = R)).filter
              (fun c ↦ labelMatrix D d c = ⟨R, S'⟩)).card =
          ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' : Label σ ↦ ℓ'.1 = R),
            ((Finset.univ.filter (fun c : Constraint D ↦ qClass c = j ∧ c.sym = R)).filter
              (fun c ↦ labelMatrix D d c = ℓ')).card := by
        refine Finset.sum_bij (fun S' _ ↦ (⟨R, S'⟩ : Label σ))
          (fun _ _ ↦ by simp)
          (fun S₁ _ S₂ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
          (fun ⟨R', S'⟩ h ↦ by
            have hR' : R' = R := (Finset.mem_filter.1 h).2
            subst hR'
            exact ⟨S', Finset.mem_univ S', rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_L, ← Finset.card_eq_sum_card_fiberwise
        (f := fun c : Constraint D ↦ labelMatrix D d c)
        (fun c hc ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.2⟩)]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have htot1 := hsum d₁
    have htot2 := hsum d₂
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin (σ.arity R))))] at htot1 htot2
    have hrest :
        ∑ S' ∈ Finset.univ.erase ∅,
          Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d₁ c = ⟨R, S'⟩} =
        ∑ S' ∈ Finset.univ.erase ∅,
          Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D d₂ c = ⟨R, S'⟩} := by
      refine Finset.sum_congr rfl fun S' hS' ↦ hnonempty_eq R S' ?_
      exact Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS')
    omega

/-- Lemma `le:homtopartition` (`main.tex:908-1032`): the factor-tree homomorphism partition
`(P, Q)` of `D` is an equitable partition indexed by finite types `Fin n`, `Fin m`, with classes
precisely given by `HomFTreeElemRel D` and `HomFTreeConstrRel D`. -/
theorem homPartition_isEquitable {σ : RelSig.{u}} [Fintype σ.Rel]
    {δ : Type w} [Fintype δ] (D : RelStruct σ δ) :
    ∃ (n m : ℕ) (P : EquitablePartition D (Fin n) (Fin m)),
      (∀ d₁ d₂ : δ, P.elemClass d₁ = P.elemClass d₂ ↔ HomFTreeElemRel D d₁ d₂) ∧
      (∀ c₁ c₂ : Constraint D,
        P.constrClass c₁ = P.constrClass c₂ ↔ HomFTreeConstrRel D c₁ c₂) := by
  classical
  let sP := homElemSetoid D
  let sQ := homConstrSetoid D
  let eP : Quotient sP ≃ Fin (Fintype.card (Quotient sP)) := Fintype.equivFin (Quotient sP)
  let eQ : Quotient sQ ≃ Fin (Fintype.card (Quotient sQ)) := Fintype.equivFin (Quotient sQ)
  let n := Fintype.card (Quotient sP)
  let m := Fintype.card (Quotient sQ)
  let pClass : δ → Fin n := fun d ↦ eP (Quotient.mk sP d)
  let qClass : Constraint D → Fin m := fun c ↦ eQ (Quotient.mk sQ c)
  have hp_iff : ∀ d₁ d₂ : δ, pClass d₁ = pClass d₂ ↔ HomFTreeElemRel D d₁ d₂ := fun d₁ d₂ ↦ by
    simp only [pClass, Equiv.apply_eq_iff_eq, Quotient.eq]; rfl
  have hq_iff : ∀ c₁ c₂ : Constraint D, qClass c₁ = qClass c₂ ↔ HomFTreeConstrRel D c₁ c₂ :=
    fun c₁ c₂ ↦ by simp only [qClass, Equiv.apply_eq_iff_eq, Quotient.eq]; rfl
  let cP : Label σ → Fin n → Fin m → ℕ := fun ℓ i j ↦
    if h : ∃ d : δ, pClass d = i then
      Nat.card {c : Constraint D // qClass c = j ∧ labelMatrix D h.choose c = ℓ}
    else 0
  let dP : Label σ → Fin m → Fin n → ℕ := fun ℓ j i ↦
    if h : ∃ c : Constraint D, qClass c = j then
      Nat.card {d : δ // pClass d = i ∧ labelMatrix D d h.choose = ℓ}
    else 0
  refine ⟨n, m,
    { elemClass := pClass
      constrClass := qClass
      cParam := cP
      dParam := dP
      eq_cParam := fun i d hd ℓ j ↦ by
        have hex : ∃ d' : δ, pClass d' = i := ⟨d, hd⟩
        simp only [cP, hex, ↓reduceDIte]
        exact homPartition_cParam_uniform D pClass qClass hp_iff hq_iff
          (hd.trans hex.choose_spec.symm) ℓ j
      eq_dParam := fun j c hc ℓ i ↦ by
        have hex : ∃ c' : Constraint D, qClass c' = j := ⟨c, hc⟩
        simp only [dP, hex, ↓reduceDIte]
        exact homPartition_dParam_uniform D pClass hp_iff
          ((hq_iff _ _).1 (hc.trans hex.choose_spec.symm)) ℓ i },
    hp_iff, hq_iff⟩

/-- Claim 7 (`cl:existsC`, `main.tex:962-965`): for any `d ∈ P_i` and `(j, ℓ)` in the factor-tree
homomorphism partition `(P, Q)` of `D`, there exists `z ∈ 𝒵` with nonzero count on `(P_i, Q_j, ℓ)`
iff there exists a constraint `c ∈ Q_j` with `labelMatrix D d c = ℓ` and `d ∈ c.varFinset`. -/
theorem homPartition_claim7 {σ : RelSig.{u}} [Finite σ.Rel] {δ : Type w} [Finite δ]
    (D : RelStruct σ δ) (d : δ) {c₀ : Constraint D} (ℓ : Label σ) :
    (∃ (d' : δ) (c' : Constraint D) (z : RootedConstrFTree σ),
        HomFTreeElemRel D d' d ∧ HomFTreeConstrRel D c' c₀ ∧ labelMatrix D d' c' = ℓ ∧
        homCountPointedConstraint z.struct z.root z.constr D d' c' ≠ 0) ↔
      ∃ c : Constraint D, HomFTreeConstrRel D c c₀ ∧ labelMatrix D d c = ℓ ∧ d ∈ c.varFinset := by
  classical
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype δ
  obtain ⟨n, m, P, hp_iff, hq_iff⟩ := homPartition_isEquitable D
  constructor
  · rintro ⟨d', c', z, hd', hc', hlab', hnz⟩
    have hmap : CanMapTo z.root z.constr d' c' := by
      by_contra hnot
      exact hnz (homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ hnot)
    rcases (canMapTo_iff _ _ _ _).1 hmap with ⟨hR, _, hroot⟩
    obtain ⟨s, hs⟩ := (z.constr.mem_varFinset_iff z.root).1 z.root_mem
    have hmem' : d' ∈ c'.varFinset :=
      (c'.mem_varFinset_iff d').2 ⟨Fin.cast (congrArg σ.arity hR) s, hroot s hs⟩
    have h1 := P.eq_cParam (P.elemClass d) d rfl ℓ (P.constrClass c₀)
    have h2 := P.eq_cParam (P.elemClass d) d' ((hp_iff d' d).2 hd') ℓ (P.constrClass c₀)
    have hpos : 0 < Nat.card {c : Constraint D //
        P.constrClass c = P.constrClass c₀ ∧ labelMatrix D d' c = ℓ} :=
      Nat.card_pos_iff.2 ⟨⟨⟨c', (hq_iff c' c₀).2 hc', hlab'⟩⟩, inferInstance⟩
    rw [h2, ← h1] at hpos
    obtain ⟨⟨c, hqc, hlab⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    refine ⟨c, (hq_iff c c₀).1 hqc, hlab, ?_⟩
    have hR' : c'.sym = c.sym := ((hq_iff c' c).1 (((hq_iff c' c₀).2 hc').trans hqc.symm)).1
    cases c' with | mk R₁ t₁ => cases c with | mk R₂ t₂ =>
    dsimp only [Constraint.sym_sigma] at hR'; subst hR'
    let c₁' : Constraint D := ⟨R₁, t₁⟩
    let c₂' : Constraint D := ⟨R₁, t₂⟩
    have hset : labelSet D d' c₁' = labelSet D d c₂' :=
      eq_of_heq (Sigma.mk.inj (hlab'.trans hlab.symm)).2
    obtain ⟨s', hs'⟩ := (c₁'.mem_varFinset_iff d').1 hmem'
    have hm : s' ∈ labelSet D d c₂' := hset ▸ (mem_labelSet_iff D d' c₁' s').2 hs'
    exact (c₂'.mem_varFinset_iff d).2 ⟨s', (mem_labelSet_iff D d c₂' s').1 hm⟩
  · rintro ⟨c, hc, hlab, hmem⟩
    obtain ⟨s₀, hs₀⟩ := (c.mem_varFinset_iff d).1 hmem
    let T₀ := singleConstraintStruct c.sym c.tuple
    let t₀ : {a : δ // ∃ s, c.tuple s = a} := ⟨c.tuple s₀, ⟨s₀, rfl⟩⟩
    let sc₀ := singleConstraintConstr c.sym c.tuple
    have ht₀ : t₀ ∈ sc₀.varFinset := mem_varFinset_singleConstraintConstr c.sym c.tuple s₀
    have hF₀ : Fintype {a : δ // ∃ s, c.tuple s = a} := Fintype.ofFinite _
    let z := @toRootedConstrFTree σ _ hF₀ T₀ (isFTree_singleConstraintStruct _ _) t₀ sc₀ ht₀
    refine ⟨d, c, z, fun _ _ _ _ ↦ rfl, hc, hlab, ?_⟩
    rw [homCountPointedConstraint_toRootedConstrFTree,
      homCountPointedConstraint_singleConstraintStruct]
    have hcan : CanMapTo t₀ sc₀ d c :=
      (canMapTo_singleConstraintConstr_iff c.sym c.tuple s₀ d c).2
        ⟨rfl, fun _ _ h ↦ h, fun _ h ↦ h.trans hs₀⟩
    split_ifs with h1
    · decide
    · exact absurd hcan h1

end Papers.arxiv_2107_02956
