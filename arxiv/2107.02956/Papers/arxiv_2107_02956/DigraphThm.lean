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
public import Papers.arxiv_2107_02956.Indecomposable
public import Papers.arxiv_2107_02956.IterDegree
public import Papers.arxiv_2107_02956.GraphEquiv
public import Papers.arxiv_2107_02956.FTreeHom
import Papers.arxiv_2107_02956.HadamardIndep
import Papers.arxiv_2107_02956.FTreeBasic
import Papers.arxiv_2107_02956.FTreeGlue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum

/-!
# Theorem `le:digraph`: Full Equivalence of Fractional Isomorphism

Proves the equivalence `(3) ↔ (4)` between common equitable partitions and equal factor-tree
homomorphism counts (`main.tex:1035-1062`), and combines all five characterizations in Theorem
`le:digraph` (`main.tex:294-334`).

## Main results

* `commonEquitablePartition_iff_homCount_ftree`: equivalence `(3) ↔ (4)`.
* `theorem_digraph`: full Theorem `le:digraph` (`(1) ↔ (2) ↔ (3) ↔ (4)`).
* `theorem_digraph_graph`: Theorem `le:digraph` for graphs (including `(5)`).
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

private lemma nonempty_elem_of_isFTree {σ : RelSig.{u}} {τ : Type v}
    {T : RelStruct σ τ} (hT : IsFTree T) : Nonempty τ := by
  obtain ⟨u⟩ := hT.isTree.connected.nonempty
  cases u with
  | inl a => exact ⟨a⟩
  | inr c => exact ⟨c.tuple ⟨0, σ.arity_pos c.sym⟩⟩

/-- Equivalence `(3) ↔ (4)` of Theorem `le:digraph` (`main.tex:1035-1062`): `A` and `B` have a
common equitable partition iff `Hom(T; A) = Hom(T; B)` for every finite ftree `T`. -/
theorem commonEquitablePartition_iff_homCount_ftree {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    HasCommonEquitablePartition A B ↔
      ∀ (n : ℕ) (T : RelStruct σ (Fin n)), IsFTree T → homCount T A = homCount T B := by
  classical
  constructor
  · intro hcommon n T hT
    obtain ⟨p, q, P, hPcard, _⟩ := (commonEquitablePartition_iff_sum A B).1 hcommon
    obtain ⟨t⟩ := nonempty_elem_of_isFTree hT
    rw [homCount_eq_sum_homCountPointed T t A, homCount_eq_sum_homCountPointed T t B]
    have hA : ∑ a : α, homCountPointed T t A a =
        ∑ a : α, homCountPointed T t (A.sum B) (.inl a) :=
      Finset.sum_congr rfl fun a _ ↦ (homCountPointed_sum_inl hT t A B a).symm
    have hB : ∑ b : β, homCountPointed T t B b =
        ∑ b : β, homCountPointed T t (A.sum B) (.inr b) :=
      Finset.sum_congr rfl fun b _ ↦ (homCountPointed_sum_inr hT t A B b).symm
    rw [hA, hB]
    let val : Fin p → ℕ := fun i ↦
      if h : ∃ d : α ⊕ β, P.elemClass d = i then homCountPointed T t (A.sum B) h.choose else 0
    have hval : ∀ d : α ⊕ β, homCountPointed T t (A.sum B) d = val (P.elemClass d) := fun d ↦ by
      have hex : ∃ d' : α ⊕ β, P.elemClass d' = P.elemClass d := ⟨d, rfl⟩
      simp only [val, hex, ↓reduceDIte]
      exact equitablePartition_homCountPointed_eq (A.sum B) P hex.choose_spec.symm T hT t
    have hsumA : ∑ a : α, homCountPointed T t (A.sum B) (.inl a) =
        ∑ i : Fin p, val i * Nat.card {a : α // P.elemClass (.inl a) = i} := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : α ↦ P.elemClass (.inl a))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [hval (.inl a), (Finset.mem_filter.1 ha).2]]
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsumB : ∑ b : β, homCountPointed T t (A.sum B) (.inr b) =
        ∑ i : Fin p, val i * Nat.card {b : β // P.elemClass (.inr b) = i} := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : β ↦ P.elemClass (.inr b))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun b hb ↦ by rw [hval (.inr b), (Finset.mem_filter.1 hb).2]]
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsumA, hsumB]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hPcard i]
  · intro hhom
    let D := A.sum B
    obtain ⟨p, q, P, hp_iff, _⟩ := homPartition_isEquitable D
    let I := {i : Fin p // ∃ d : α ⊕ β, P.elemClass d = i}
    let rep : I → α ⊕ β := fun i ↦ i.2.choose
    have hrep : ∀ i : I, P.elemClass (rep i) = i.1 := fun i ↦ i.2.choose_spec
    let X : Set (I → ℝ) :=
      {v | ∃ (n : ℕ) (T : RelStruct σ (Fin n)) (_ : IsFTree T) (t : Fin n),
        v = fun i : I ↦ (homCountPointed T t D (rep i) : ℝ)}
    have hX_closed : IsHadamardClosed X := by
      rw [isHadamardClosed_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, _, _, _, rfl⟩ _; exact Nat.cast_nonneg _
      · rintro _ ⟨n₁, T₁, hT₁, t₁, rfl⟩ _ ⟨n₂, T₂, hT₂, t₂, rfl⟩ _
        let Tg := glueAtStruct T₁ t₁ T₂ t₂
        have hTg : IsFTree Tg := isFTree_glueAtStruct hT₁ t₁ hT₂ t₂
        let e := (Fintype.equivFin (Fin n₁ ⊕ {x : Fin n₂ // x ≠ t₂})).symm
        let T' := Tg.comapEquiv e
        have hT' : IsFTree T' := isFTree_comapEquiv hTg e
        refine ⟨_, T', hT', e.symm (.inl t₁), ?_⟩
        ext i
        let eD : RelIso D D := { toEquiv := Equiv.refl _, map_rel_iff' := fun _ _ ↦ Iff.rfl }
        have hcg := homCountPointed_congr (Tg.comapEquivIso e) eD (e.symm (.inl t₁)) (rep i)
        simp only [RelStruct.comapEquivIso_apply, Equiv.apply_symm_apply] at hcg
        change homCountPointed T' (e.symm (.inl t₁)) D (rep i) =
          homCountPointed Tg (.inl t₁) D (rep i) at hcg
        rw [hcg, homCountPointed_glueAtStruct T₁ t₁ T₂ t₂ D (rep i)]
        push_cast; rfl
    have hX_full : ∀ i : I, ∃ a ∈ X, a i ≠ 0 := by
      intro i
      refine ⟨fun j ↦ (homCountPointed (singleVertexStruct σ) 0 D (rep j) : ℝ),
        ⟨1, singleVertexStruct σ, isFTree_singleVertexStruct σ, 0, rfl⟩, ?_⟩
      dsimp only
      rw [homCountPointed_singleVertexStruct]
      norm_num
    have hX_sep : ∀ i₁ i₂ : I, i₁ ≠ i₂ → (i₁, i₂) ∈ distinguishes X := by
      intro i₁ i₂ hne
      have hnot : ¬HomFTreeElemRel D (rep i₁) (rep i₂) := fun h ↦
        hne (Subtype.ext ((hrep i₁).symm.trans (((hp_iff _ _).2 h).trans (hrep i₂))))
      rw [homFTreeElemRel_iff] at hnot
      push Not at hnot
      obtain ⟨n, T, hT, t, hdiff⟩ := hnot
      rw [mem_distinguishes_iff]
      refine ⟨fun j ↦ (homCountPointed T t D (rep j) : ℝ), ⟨n, T, hT, t, rfl⟩, ?_⟩
      dsimp only
      exact_mod_cast hdiff
    let pA : I → ℝ := fun i ↦ (Nat.card {a : α // P.elemClass (.inl a) = i.1} : ℝ)
    let pB : I → ℝ := fun i ↦ (Nat.card {b : β // P.elemClass (.inr b) = i.1} : ℝ)
    have hdot : ∀ a ∈ X, ∑ i : I, a i * pA i = ∑ i : I, a i * pB i := by
      rintro _ ⟨n, T, hT, t, rfl⟩
      have hA_nat : homCount T A =
          ∑ i : I, homCountPointed T t D (rep i) *
            Nat.card {a : α // P.elemClass (.inl a) = i.1} := by
        rw [homCount_eq_sum_homCountPointed T t A]
        have hsum_D : ∑ a : α, homCountPointed T t A a =
            ∑ a : α, homCountPointed T t D (.inl a) :=
          Finset.sum_congr rfl fun a _ ↦ (homCountPointed_sum_inl hT t A B a).symm
        rw [hsum_D]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun a : α ↦ (⟨P.elemClass (.inl a), ⟨.inl a, rfl⟩⟩ : I))
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconst : ∀ a ∈ Finset.univ.filter
            (fun a : α ↦ (⟨P.elemClass (.inl a), ⟨.inl a, rfl⟩⟩ : I) = i),
            homCountPointed T t D (.inl a) = homCountPointed T t D (rep i) := by
          intro a ha
          have heq : P.elemClass (.inl a) = i.1 := congrArg Subtype.val (Finset.mem_filter.1 ha).2
          exact equitablePartition_homCountPointed_eq D P (heq.trans (hrep i).symm) T hT t
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 2
        ext a; simp [Subtype.ext_iff]
      have hB_nat : homCount T B =
          ∑ i : I, homCountPointed T t D (rep i) *
            Nat.card {b : β // P.elemClass (.inr b) = i.1} := by
        rw [homCount_eq_sum_homCountPointed T t B]
        have hsum_D : ∑ b : β, homCountPointed T t B b =
            ∑ b : β, homCountPointed T t D (.inr b) :=
          Finset.sum_congr rfl fun b _ ↦ (homCountPointed_sum_inr hT t A B b).symm
        rw [hsum_D]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun b : β ↦ (⟨P.elemClass (.inr b), ⟨.inr b, rfl⟩⟩ : I))
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconst : ∀ b ∈ Finset.univ.filter
            (fun b : β ↦ (⟨P.elemClass (.inr b), ⟨.inr b, rfl⟩⟩ : I) = i),
            homCountPointed T t D (.inr b) = homCountPointed T t D (rep i) := by
          intro b hb
          have heq : P.elemClass (.inr b) = i.1 := congrArg Subtype.val (Finset.mem_filter.1 hb).2
          exact equitablePartition_homCountPointed_eq D P (heq.trans (hrep i).symm) T hT t
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 2
        ext b; simp [Subtype.ext_iff]
      have heq := hhom n T hT
      rw [hA_nat, hB_nat] at heq
      dsimp only [pA, pB]
      exact_mod_cast heq
    have hpAB : pA = pB := hadamard_eq_of_dotProduct_eq hX_closed hX_full hX_sep hdot
    have hPcard : ∀ i : Fin p,
        Nat.card {a : α // P.elemClass (.inl a) = i} =
        Nat.card {b : β // P.elemClass (.inr b) = i} := by
      intro i
      by_cases hi : ∃ d : α ⊕ β, P.elemClass d = i
      · have h0 := congrFun hpAB ⟨i, hi⟩
        dsimp only [pA, pB] at h0
        exact_mod_cast h0
      · have h0A : Nat.card {a : α // P.elemClass (.inl a) = i} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨a, ha⟩ ↦ hi ⟨.inl a, ha⟩⟩
        have h0B : Nat.card {b : β // P.elemClass (.inr b) = i} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨b, hb⟩ ↦ hi ⟨.inr b, hb⟩⟩
        rw [h0A, h0B]
    have hQcard : ∀ j : Fin q,
        Nat.card {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j} =
        Nat.card {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j} := by
      intro j
      by_cases hj : ∃ c : Constraint D, P.constrClass c = j
      · obtain ⟨c₀, hc₀⟩ := hj
        let R := c₀.sym
        let s₀ : Fin (σ.arity R) := ⟨0, σ.arity_pos R⟩
        let i₀ := P.elemClass (c₀.tuple s₀)
        have hsym_and_i₀ : ∀ c : Constraint D, P.constrClass c = j →
            ∃ hR : c.sym = R,
              P.elemClass (c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀)) = i₀ := by
          intro c hc
          obtain ⟨hR, _, hcoord⟩ := equitablePartition_same_constrClass P (hc₀.trans hc.symm)
          exact ⟨hR.symm, (hcoord s₀).symm⟩
        let L₀ : Finset (Label σ) :=
          Finset.univ.filter fun ℓ : Label σ ↦
            ∃ hR : ℓ.1 = R, Fin.cast (congrArg σ.arity hR.symm) s₀ ∈ ℓ.2
        have hdeg : ∀ d : α ⊕ β, P.elemClass d = i₀ →
            Nat.card {c : Constraint D // P.constrClass c = j ∧
              ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = d} =
            ∑ ℓ ∈ L₀, P.cParam ℓ i₀ j := by
          intro d hd
          have hmem_L₀ : ∀ c : Constraint D,
              (∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = d) ↔
              labelMatrix D d c ∈ L₀ := by
            intro c
            simp only [L₀, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hR, ht⟩ ↦ ⟨hR, (mem_labelSet_iff D d c _).2 ht⟩,
              fun ⟨hR, hm⟩ ↦ ⟨hR, (mem_labelSet_iff D d c _).1 hm⟩⟩
          calc Nat.card {c : Constraint D // P.constrClass c = j ∧
                  ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = d}
              = Nat.card {c : Constraint D // P.constrClass c = j ∧ labelMatrix D d c ∈ L₀} :=
                Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ and_congr_right fun _ ↦ hmem_L₀ c)
            _ = ∑ ℓ ∈ L₀, Nat.card {c : Constraint D //
                  P.constrClass c = j ∧ labelMatrix D d c = ℓ} := by
                simp only [Nat.card_eq_fintype_card]
                rw [← Finset.sum_coe_sort L₀, ← Fintype.card_sigma]
                refine Fintype.card_congr
                  (Equiv.ofBijective
                    (fun p : (ℓ : L₀) × {c : Constraint D //
                        P.constrClass c = j ∧ labelMatrix D d c = ℓ.1} ↦
                      (⟨p.2.1, p.2.2.1, by rw [p.2.2.2]; exact p.1.2⟩ :
                        {c : Constraint D // P.constrClass c = j ∧ labelMatrix D d c ∈ L₀}))
                    ⟨?_, ?_⟩).symm
                · rintro ⟨⟨ℓ₁, h1⟩, ⟨c₁, hc₁, hl₁⟩⟩ ⟨⟨ℓ₂, h2⟩, ⟨c₂, hc₂, hl₂⟩⟩ h
                  have hc : c₁ = c₂ := congrArg Subtype.val h
                  subst hc
                  have hℓ : ℓ₁ = ℓ₂ := hl₁.symm.trans hl₂
                  subst hℓ
                  rfl
                · rintro ⟨c, hc, hmem⟩
                  exact ⟨⟨⟨labelMatrix D d c, hmem⟩, ⟨c, hc, rfl⟩⟩, rfl⟩
            _ = ∑ ℓ ∈ L₀, P.cParam ℓ i₀ j :=
                Finset.sum_congr rfl fun ℓ _ ↦ P.eq_cParam i₀ d hd ℓ j
        let K := ∑ ℓ ∈ L₀, P.cParam ℓ i₀ j
        have hcountA :
            Nat.card {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j} =
            Nat.card {a : α // P.elemClass (.inl a) = i₀} * K := by
          have hfiber : ∀ a : α, P.elemClass (.inl a) = i₀ →
              Nat.card {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j ∧
                ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = a} = K := by
            intro a ha
            dsimp only [K]
            rw [← hdeg (.inl a) ha]
            let eC := constraintSumEquiv A B
            refine Nat.card_congr (Equiv.ofBijective
              (fun p : {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j ∧
                  ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = a} ↦
                (⟨(A.inlHom B).mapConstraint p.1, p.2.1, by
                  rcases p.2.2 with ⟨hR, ht⟩
                  refine ⟨hR, ?_⟩
                  change (A.inlHom B) (p.1.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀)) =
                    Sum.inl a
                  rw [RelStruct.inlHom_apply, ht]⟩ :
                  {c : Constraint D // P.constrClass c = j ∧
                    ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = .inl a}))
              ⟨?_, ?_⟩)
            · rintro ⟨c₁, _⟩ ⟨c₂, _⟩ h
              have hmap : eC (.inl c₁) = eC (.inl c₂) := by
                simpa [eC] using congrArg Subtype.val h
              exact Subtype.ext (Sum.inl.inj (eC.injective hmap))
            · rintro ⟨c, hc, hR, ht⟩
              cases hce : eC.symm c with
              | inl ca =>
                have hca_eq : (A.inlHom B).mapConstraint ca = c := by
                  have h1 : eC (.inl ca) = c := by rw [← hce, eC.apply_symm_apply]
                  simpa [eC] using h1
                have hR' : ca.sym = R := by
                  cases ca with | mk R' _ => exact (Sigma.mk.inj hca_eq).1.trans hR
                have ht' : ca.tuple (Fin.cast (congrArg σ.arity hR'.symm) s₀) = a := by
                  cases hca_eq
                  change (A.inlHom B) (ca.tuple _) = Sum.inl a at ht
                  rw [RelStruct.inlHom_apply] at ht
                  exact Sum.inl.inj ht
                exact ⟨⟨ca, hca_eq.symm ▸ hc, hR', ht'⟩, Subtype.ext hca_eq⟩
              | inr cb =>
                have hcb_eq : (A.inrHom B).mapConstraint cb = c := by
                  have h1 : eC (.inr cb) = c := by rw [← hce, eC.apply_symm_apply]
                  simpa [eC] using h1
                subst hcb_eq
                change (A.inrHom B) (cb.tuple _) = Sum.inl a at ht
                rw [RelStruct.inrHom_apply] at ht
                exact (Sum.inr_ne_inl ht).elim
          calc Nat.card {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j}
              = ∑ a : {a : α // P.elemClass (.inl a) = i₀},
                  Nat.card {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j ∧
                    ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = a.1} := by
                simp only [Nat.card_eq_fintype_card]
                rw [← Fintype.card_sigma]
                refine Fintype.card_congr
                  (Equiv.ofBijective
                    (fun p : (a : {a : α // P.elemClass (.inl a) = i₀}) ×
                        {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j ∧
                          ∃ hR : c.sym = R,
                            c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = a.1} ↦
                      (⟨p.2.1, p.2.2.1⟩ :
                        {c : Constraint A // P.constrClass ((A.inlHom B).mapConstraint c) = j}))
                    ⟨?_, ?_⟩).symm
                · rintro ⟨⟨a₁, ha₁⟩, ⟨c₁, hc₁, hR₁, ht₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨c₂, hc₂, hR₂, ht₂⟩⟩ h
                  have hc : c₁ = c₂ := congrArg Subtype.val h
                  subst hc
                  have ha : a₁ = a₂ := ht₁.symm.trans ht₂
                  subst ha
                  rfl
                · rintro ⟨c, hc⟩
                  obtain ⟨hR, hi⟩ := hsym_and_i₀ ((A.inlHom B).mapConstraint c) hc
                  have hi' : P.elemClass (.inl (c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀))) =
                      i₀ := by
                    change P.elemClass ((A.inlHom B) (c.tuple _)) = i₀ at hi
                    rw [RelStruct.inlHom_apply] at hi; exact hi
                  exact ⟨⟨⟨c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀), hi'⟩,
                    ⟨c, hc, hR, rfl⟩⟩, rfl⟩
            _ = ∑ _ : {a : α // P.elemClass (.inl a) = i₀}, K :=
                Finset.sum_congr rfl fun a _ ↦ hfiber a.1 a.2
            _ = Nat.card {a : α // P.elemClass (.inl a) = i₀} * K := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        have hcountB :
            Nat.card {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j} =
            Nat.card {b : β // P.elemClass (.inr b) = i₀} * K := by
          have hfiber : ∀ b : β, P.elemClass (.inr b) = i₀ →
              Nat.card {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j ∧
                ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = b} = K := by
            intro b hb
            dsimp only [K]
            rw [← hdeg (.inr b) hb]
            let eC := constraintSumEquiv A B
            refine Nat.card_congr (Equiv.ofBijective
              (fun p : {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j ∧
                  ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = b} ↦
                (⟨(A.inrHom B).mapConstraint p.1, p.2.1, by
                  rcases p.2.2 with ⟨hR, ht⟩
                  refine ⟨hR, ?_⟩
                  change (A.inrHom B) (p.1.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀)) =
                    Sum.inr b
                  rw [RelStruct.inrHom_apply, ht]⟩ :
                  {c : Constraint D // P.constrClass c = j ∧
                    ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = .inr b}))
              ⟨?_, ?_⟩)
            · rintro ⟨c₁, _⟩ ⟨c₂, _⟩ h
              have hmap : eC (.inr c₁) = eC (.inr c₂) := by
                simpa [eC] using congrArg Subtype.val h
              exact Subtype.ext (Sum.inr.inj (eC.injective hmap))
            · rintro ⟨c, hc, hR, ht⟩
              cases hce : eC.symm c with
              | inl ca =>
                have hca_eq : (A.inlHom B).mapConstraint ca = c := by
                  have h1 : eC (.inl ca) = c := by rw [← hce, eC.apply_symm_apply]
                  simpa [eC] using h1
                subst hca_eq
                change (A.inlHom B) (ca.tuple _) = Sum.inr b at ht
                rw [RelStruct.inlHom_apply] at ht
                exact (Sum.inl_ne_inr ht).elim
              | inr cb =>
                have hcb_eq : (A.inrHom B).mapConstraint cb = c := by
                  have h1 : eC (.inr cb) = c := by rw [← hce, eC.apply_symm_apply]
                  simpa [eC] using h1
                have hR' : cb.sym = R := by
                  cases cb with | mk R' _ => exact (Sigma.mk.inj hcb_eq).1.trans hR
                have ht' : cb.tuple (Fin.cast (congrArg σ.arity hR'.symm) s₀) = b := by
                  cases hcb_eq
                  change (A.inrHom B) (cb.tuple _) = Sum.inr b at ht
                  rw [RelStruct.inrHom_apply] at ht
                  exact Sum.inr.inj ht
                exact ⟨⟨cb, hcb_eq.symm ▸ hc, hR', ht'⟩, Subtype.ext hcb_eq⟩
          calc Nat.card {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j}
              = ∑ b : {b : β // P.elemClass (.inr b) = i₀},
                  Nat.card {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j ∧
                    ∃ hR : c.sym = R, c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = b.1} := by
                simp only [Nat.card_eq_fintype_card]
                rw [← Fintype.card_sigma]
                refine Fintype.card_congr
                  (Equiv.ofBijective
                    (fun p : (b : {b : β // P.elemClass (.inr b) = i₀}) ×
                        {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j ∧
                          ∃ hR : c.sym = R,
                            c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀) = b.1} ↦
                      (⟨p.2.1, p.2.2.1⟩ :
                        {c : Constraint B // P.constrClass ((A.inrHom B).mapConstraint c) = j}))
                    ⟨?_, ?_⟩).symm
                · rintro ⟨⟨b₁, hb₁⟩, ⟨c₁, hc₁, hR₁, ht₁⟩⟩ ⟨⟨b₂, hb₂⟩, ⟨c₂, hc₂, hR₂, ht₂⟩⟩ h
                  have hc : c₁ = c₂ := congrArg Subtype.val h
                  subst hc
                  have hb : b₁ = b₂ := ht₁.symm.trans ht₂
                  subst hb
                  rfl
                · rintro ⟨c, hc⟩
                  obtain ⟨hR, hi⟩ := hsym_and_i₀ ((A.inrHom B).mapConstraint c) hc
                  have hi' : P.elemClass (.inr (c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀))) =
                      i₀ := by
                    change P.elemClass ((A.inrHom B) (c.tuple _)) = i₀ at hi
                    rw [RelStruct.inrHom_apply] at hi; exact hi
                  exact ⟨⟨⟨c.tuple (Fin.cast (congrArg σ.arity hR.symm) s₀), hi'⟩,
                    ⟨c, hc, hR, rfl⟩⟩, rfl⟩
            _ = ∑ _ : {b : β // P.elemClass (.inr b) = i₀}, K :=
                Finset.sum_congr rfl fun b _ ↦ hfiber b.1 b.2
            _ = Nat.card {b : β // P.elemClass (.inr b) = i₀} * K := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        rw [hcountA, hcountB, hPcard i₀]
      · have h0A : Nat.card {c : Constraint A //
            P.constrClass ((A.inlHom B).mapConstraint c) = j} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨c, hc⟩ ↦ hj ⟨(A.inlHom B).mapConstraint c, hc⟩⟩
        have h0B : Nat.card {c : Constraint B //
            P.constrClass ((A.inrHom B).mapConstraint c) = j} = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨c, hc⟩ ↦ hj ⟨(A.inrHom B).mapConstraint c, hc⟩⟩
        rw [h0A, h0B]
    exact (commonEquitablePartition_iff_sum A B).2 ⟨p, q, P, hPcard, hQcard⟩

/-- Theorem `le:digraph` (`main.tex:294-334`): for any finite `σ`-structures `A` and `B`,
conditions `(1)` fractional isomorphism, `(2)` identical iterated degree sequences, `(3)` common
equitable partition, and `(4)` equal homomorphism counts from all finite factor trees are mutually
equivalent. -/
theorem theorem_digraph {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStruct σ α) (B : RelStruct σ β) :
    (FractionalIso A B ↔ HasSameIterDegreeSeq A B) ∧
    (FractionalIso A B ↔ HasCommonEquitablePartition A B) ∧
    (HasCommonEquitablePartition A B ↔
      ∀ (n : ℕ) (T : RelStruct σ (Fin n)), IsFTree T → homCount T A = homCount T B) :=
  ⟨fractionalIso_iff_sameIterDegreeSeq A B,
   fractionalIso_iff_commonEquitablePartition A B,
   commonEquitablePartition_iff_homCount_ftree A B⟩

/-- Theorem `le:digraph`, item `(5)` for graphs (`main.tex:330-334`): when `A` and `B` are graphs
(`IsGraph`), conditions `(1)`–`(4)` are also equivalent to the existence of a doubly stochastic
matrix `X` with `X * A = B * X`. -/
theorem theorem_digraph_graph {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct graphSig α} {B : RelStruct graphSig β}
    (hA : IsGraph A) (hB : IsGraph B) :
    (FractionalIso A B ↔
      ∃ X : Matrix β α ℝ, IsDoublyStochastic X ∧ X * adjMatrix A = adjMatrix B * X) ∧
    (FractionalIso A B ↔ HasSameIterDegreeSeq A B) ∧
    (FractionalIso A B ↔ HasCommonEquitablePartition A B) ∧
    (HasCommonEquitablePartition A B ↔
      ∀ (n : ℕ) (T : RelStruct graphSig (Fin n)), IsFTree T → homCount T A = homCount T B) :=
  ⟨fractionalIso_iff_graphAdjComm hA hB,
   fractionalIso_iff_sameIterDegreeSeq A B,
   fractionalIso_iff_commonEquitablePartition A B,
   commonEquitablePartition_iff_homCount_ftree A B⟩

end Papers.arxiv_2107_02956
