module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.TriangularLieStraightening

/-!
# Siderov's Ordinary Basis Theorem (Spanning and Repaired Lie Bases) for $UT_2(F)$

This module completes the formalization of Siderov's basis theorem
for $UT_2(F)$ over a finite field $F$ under standard Lean axioms, building on
`Papers.arxiv_2105_03359.TriangularBasis` and
`Papers.arxiv_2105_03359.TriangularLieStraightening`:

1. **Associative spanning and ordinary $T$-basis**:
   `span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top`, `ordinaryTIdeal_ut2_eq_tIdealSpanNU`,
   `isOrdinaryTBasis_ut2`, and `ut2OrdinaryQuotBasis`.
2. **Counterexamples and sharp repaired Lie bases**: `frobDiff_of_notMem_freeLieSubalgebra`,
   `of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal`, `derivedFreeLieQuotBasis`, and
   `freeLieQuotBasis`.

## Main declarations

- `Papers.arxiv_2105_03359.span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top`,
  `Papers.arxiv_2105_03359.ordinaryTIdeal_ut2_eq_tIdealSpanNU`,
  `Papers.arxiv_2105_03359.isOrdinaryTBasis_ut2`,
  `Papers.arxiv_2105_03359.ut2OrdinaryQuotBasis`
- `Papers.arxiv_2105_03359.frobDiff_of_notMem_freeLieSubalgebra`,
  `Papers.arxiv_2105_03359.of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal`
- `Papers.arxiv_2105_03359.derivedFreeLieQuotBasis`,
  `Papers.arxiv_2105_03359.freeLieQuotBasis`

## Source correspondence

- `\label{triangular basis}` (lines 256–267 of `artigoversaofinalarkiv.tex`) and graded
  $T_2$-ideal inclusion on lines 564–565.

## Formalization Notes

- In `arXiv:2105.03359v1`, second paragraph of `\label{triangular basis}` (lines 266–267),
  claiming all ordered $q$-commutators form a basis of $L(Y) / \langle [w_1, w_2] \rangle_{L_T}$
  overlooks that $y_i^q - y_i \notin L(Y)$ and that no generator $y_i \in L(Y)$ lies in the span
  of ordered $q$-commutators modulo $\mathrm{Id}(UT_2(F))$. Proper ordered $q$-commutators form a
  basis of $[L(Y), L(Y)] / \langle [w_1, w_2] \rangle_{L_T}$, and adjoining $Y$ yields a basis of
  $L(Y) / \langle [w_1, w_2] \rangle_{L_T}$.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Associative straightening and spanning modulo `tIdealSpanNU` -/

section AssociativeSpanning

private theorem orderedQComm_mem_omegaSpan {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutator F p) : p ∈ omegaSpan F := by
  rw [isOrderedQCommutator_def] at hp
  have hseq : ∀ (xs : List (NonUnitalFreeAlgebra F ℕ × ℕ)) (u : NonUnitalFreeAlgebra F ℕ),
      u ∈ omegaSpan F → iterCommutatorSeq u xs ∈ omegaSpan F := by
    intro xs; induction xs with
    | nil => intro u hu; exact hu
    | cons x xs ih =>
      intro u hu
      rw [iterCommutatorSeq_cons]
      rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
      · refine ih _ ?_
        rw [h0, iterCommutator_zero]; exact hu
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
        refine ih _ ?_
        have hx2 : x.2 = m + 1 := hm
        rw [hx2, iterCommutator_succ, omegaSpan_def]
        exact Submodule.subset_span (Or.inl ⟨_, _, rfl⟩)
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, _, _, _, _, _, _, hs₂, _, _, rfl⟩ | ⟨l₁, lt, _, _, _, rfl⟩
  · rw [qCommTypeI_def, iterCommutatorSeq_cons]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hs₂
    have hs2' : s₂ = m + 1 := hm
    exact hseq _ _ (by
      rw [hs2', iterCommutator_succ, omegaSpan_def]
      exact Submodule.subset_span (Or.inl ⟨_, _, rfl⟩))
  · rw [qCommTypeII_def]
    exact hseq _ _ (by rw [omegaSpan_def]; exact Submodule.subset_span (Or.inr ⟨_, rfl⟩))

private theorem mul_mem_basis_sup_tIdeal {F : Type*} [Field F] [Fintype F]
    {f u : NonUnitalFreeAlgebra F ℕ}
    (hf : f ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F))
    (hu : u ∈ Submodule.span F {p | IsOrderedQCommutator F p} ⊔
      tIdealSpanNU F (ut2OrdinaryGen F)) :
    f * u ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
  have hT := isOrdinaryTIdeal_tIdealSpanNU F (ut2OrdinaryGen F)
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [add_mul, mul_add, mul_add]
  refine add_mem (add_mem ?_ (Submodule.mem_sup_right (hT.1 f₁ u₂ hu₂)))
    (add_mem (Submodule.mem_sup_right (hT.2.1 f₂ hf₂ u₁))
      (Submodule.mem_sup_right (hT.2.1 f₂ hf₂ u₂)))
  have hmul_b_Q : ∀ (b u₁ : NonUnitalFreeAlgebra F ℕ),
      b ∈ ut2OrdinaryBasisSet F → u₁ ∈ Submodule.span F {p | IsOrderedQCommutator F p} →
      b * u₁ ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
    intro b u₁ hb hu₁
    rw [← range_ut2OrdinaryOfParam] at hb; obtain ⟨x, rfl⟩ := hb
    induction hu₁ using Submodule.span_induction with
    | zero => simp
    | add c d _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
    | mem p hp =>
      obtain ⟨qparam, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by rwa [range_qCommOfParam]
      rcases x with e | ⟨e, p₀⟩
      · have hmul : boundedExpMonomial F e * qCommOfParam F qparam =
            ut2OrdinaryOfParam F (.inr (⟨e.1, e.2.2⟩, qparam)) := by
          apply toFreeAlgebra_injective
          have hw0 : FreeAlgebra.wordCoeff
              (sortedExpFreePoly F e.1 * toFreeAlgebra (qCommOfParam F qparam)) 1 = 0 := by
            rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, mul_zero]
          rw [map_mul, toFreeAlgebra_boundedExpMonomial, ut2OrdinaryOfParam_def,
            toFreeAlgebra_fromFreeAlgebra hw0]
        rw [ut2OrdinaryOfParam_def, hmul]
        exact Submodule.mem_sup_left (Submodule.subset_span
          (by rw [← range_ut2OrdinaryOfParam]; exact ⟨_, rfl⟩))
      · have hp₀_om : qCommOfParam F p₀ ∈ omegaSpan F := by
          refine orderedQComm_mem_omegaSpan ?_
          change qCommOfParam F p₀ ∈ {q | IsOrderedQCommutator F q}
          rw [← range_qCommOfParam]; exact ⟨p₀, rfl⟩
        have hqp_om : qCommOfParam F qparam ∈ omegaSpan F := orderedQComm_mem_omegaSpan hp
        rcases eq_or_ne e.1 0 with he0 | he_ne
        · have he_one : sortedExpFreePoly F e.1 = 1 := by simp [he0]
          rw [ut2OrdinaryOfParam_def]; dsimp only
          rw [he_one, one_mul, fromFreeAlgebra_toFreeAlgebra]
          exact Submodule.mem_sup_right (omegaSpan_mul_mem_tIdeal hp₀_om hqp_om)
        · have he_eq : ut2OrdinaryOfParam F (.inr (e, p₀)) =
              boundedExpMonomial F ⟨e.1, he_ne, e.2⟩ * qCommOfParam F p₀ := by
            apply toFreeAlgebra_injective
            have hw0 : FreeAlgebra.wordCoeff
                (sortedExpFreePoly F e.1 * toFreeAlgebra (qCommOfParam F p₀)) 1 = 0 := by
              rw [wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, mul_zero]
            rw [ut2OrdinaryOfParam_def, toFreeAlgebra_fromFreeAlgebra hw0, map_mul,
              toFreeAlgebra_boundedExpMonomial]
          rw [he_eq, mul_assoc]
          exact Submodule.mem_sup_right (hT.1 _ _ (omegaSpan_mul_mem_tIdeal hp₀_om hqp_om))
  have hu_step : ∀ f₁ ∈ Submodule.span F (ut2OrdinaryBasisSet F),
      f₁ * u₁ ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
    intro f₀ hf₀
    induction hf₀ using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
    | mem b hb => exact hmul_b_Q b u₁ hb hu₁
  exact hu_step f₁ hf₁

private noncomputable def optPfxMul {F : Type*} [CommRing F] (pfx : List ℕ)
    (u : NonUnitalFreeAlgebra F ℕ) : NonUnitalFreeAlgebra F ℕ :=
  match pfx with
  | [] => u
  | _ => neProd (pfx.map NonUnitalFreeAlgebra.of) * u

private theorem optPfxMul_of_mul {F : Type*} [CommRing F] (pfx : List ℕ) (z : ℕ)
    (u : NonUnitalFreeAlgebra F ℕ) :
    optPfxMul pfx (NonUnitalFreeAlgebra.of z * u) = optPfxMul (pfx ++ [z]) u := by
  cases pfx with
  | nil => simp [optPfxMul, neProd_singleton]
  | cons a tl =>
    simp only [optPfxMul, List.cons_append, List.map_append, List.map_cons, List.map_nil]
    rw [← List.cons_append, neProd_append_singleton_of_ne_nil (by simp), mul_assoc]

private theorem foldl_mul_left_assoc {F : Type*} [CommRing F] (a b : NonUnitalFreeAlgebra F ℕ)
    (zs : List ℕ) :
    zs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z) (a * b) =
      a * zs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z) b := by
  induction zs generalizing b with
  | nil => rfl
  | cons z zs ih => simp [List.foldl_cons, ← mul_assoc, ← ih]

private theorem push_right_sorted {F : Type*} [Field F] [Fintype F] (zs : List ℕ) :
    ∀ (pfx : List ℕ) {u : NonUnitalFreeAlgebra F ℕ}, u ∈ frobOrDerived F →
      (pfx ++ zs).Pairwise (· ≤ ·) →
      (∀ ws : List ℕ, ws ≠ [] → ws.Pairwise (· ≤ ·) → ws.length ≤ (pfx ++ zs).length →
        neProd (ws.map NonUnitalFreeAlgebra.of) ∈
          Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F)) →
      optPfxMul pfx (zs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z) u) ∈
        Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
  induction zs with
  | nil =>
    intro pfx u hu hp_ord hws
    have hu_Q : u ∈ Submodule.span F {p | IsOrderedQCommutator F p} ⊔
        tIdealSpanNU F (ut2OrdinaryGen F) := by
      have hle : frobOrDerived F ≤ Submodule.span F {p | IsOrderedQCommutator F p} ⊔
          tIdealSpanNU F (ut2OrdinaryGen F) := by
        rw [frobOrDerived_def]
        refine sup_le ?_ ?_
        · exact (derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega F).trans
            (sup_le_sup (Submodule.span_mono fun _ h ↦ h.isOrderedQCommutator)
              (lieTIdealOmega_le_tIdealSpanNU F))
        · exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸
            Submodule.mem_sup_left (Submodule.subset_span (isOrderedQCommutator_frobDiff_of F i))
      exact hle hu
    cases pfx with
    | nil =>
      have hsub_le : Submodule.span F {p | IsOrderedQCommutator F p} ⊔
            tIdealSpanNU F (ut2OrdinaryGen F) ≤
          Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
        refine sup_le_sup (Submodule.span_mono fun p hp ↦ ?_) le_rfl
        rw [← range_ut2OrdinaryOfParam]
        obtain ⟨qp, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by rwa [range_qCommOfParam]
        refine ⟨.inr (⟨0, fun _ ↦ Fintype.card_pos⟩, qp), ?_⟩
        simp [ut2OrdinaryOfParam_def]
      exact hsub_le hu_Q
    | cons a tl =>
      simp only [List.append_nil] at hp_ord hws
      exact mul_mem_basis_sup_tIdeal (hws (a :: tl) (List.cons_ne_nil _ _) hp_ord le_rfl) hu_Q
  | cons z zs ih =>
    intro pfx u hu hp_ord hws
    have hcomm : u * NonUnitalFreeAlgebra.of z =
        NonUnitalFreeAlgebra.of z * u + lieBracket u (NonUnitalFreeAlgebra.of z) := by
      rw [lieBracket_def]; abel
    have hfold_add : ∀ (x y : NonUnitalFreeAlgebra F ℕ) (ks : List ℕ),
        ks.foldl (fun acc k ↦ acc * NonUnitalFreeAlgebra.of k) (x + y) =
          ks.foldl (fun acc k ↦ acc * NonUnitalFreeAlgebra.of k) x +
            ks.foldl (fun acc k ↦ acc * NonUnitalFreeAlgebra.of k) y := by
      intro x y ks; induction ks generalizing x y with
      | nil => rfl
      | cons k ks ihk => simp [List.foldl_cons, add_mul, ihk]
    have hopt_add : ∀ (x y : NonUnitalFreeAlgebra F ℕ),
        optPfxMul pfx (x + y) = optPfxMul pfx x + optPfxMul pfx y := fun x y ↦ by
      cases pfx <;> simp [optPfxMul, mul_add]
    simp only [List.foldl_cons, hcomm, hfold_add, foldl_mul_left_assoc, hopt_add, optPfxMul_of_mul]
    have happ_eq : (pfx ++ [z]) ++ zs = pfx ++ z :: zs := by simp
    have hsub : (pfx ++ zs).Sublist (pfx ++ z :: zs) :=
      List.Sublist.refl pfx |>.append (List.sublist_cons_self z zs)
    exact add_mem
      (ih (pfx ++ [z]) hu (happ_eq ▸ hp_ord) (fun ws h1 h2 h3 ↦ hws ws h1 h2 (happ_eq ▸ h3)))
      (ih pfx (Submodule.mem_sup_left (lieBracket_frobOrDerived_of_mem hu z))
        (hp_ord.sublist hsub) (fun ws h1 h2 h3 ↦ hws ws h1 h2 (h3.trans hsub.length_le)))

private theorem sorted_list_eq_trichotomy (xs : List ℕ) (hord : xs.Pairwise (· ≤ ·)) (i : ℕ) :
    xs = xs.filter (· < i) ++ List.replicate (xs.count i) i ++ xs.filter (i < ·) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    obtain ⟨ha_le, htl_ord⟩ := List.pairwise_cons.mp hord
    rcases lt_trichotomy a i with hai | rfl | hia
    · have hni : ¬ i < a := not_lt.mpr hai.le
      simp [hai, hai.ne, hni, List.cons_append, ← ih htl_ord]
    · have hfilt0 : tl.filter (· < a) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [not_lt.mpr (ha_le b hb)]
      have hsplit : tl = tl.filter (· < a) ++ List.replicate (tl.count a) a ++
          tl.filter (a < ·) := ih htl_ord
      have hleft : (a :: tl).filter (· < a) = [] := by
        rw [List.filter_cons]; simp [hfilt0]
      have hright : (a :: tl).filter (a < ·) = tl.filter (a < ·) := by
        rw [List.filter_cons]; simp
      rw [hleft, List.nil_append, hright, List.count_cons_self, List.replicate_succ,
        List.cons_append]
      conv_lhs => rw [hsplit, hfilt0, List.nil_append]
    · have hfilt0 : tl.filter (· < i) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [not_lt.mpr (hia.le.trans (ha_le b hb))]
      have hcnt0 : tl.count i = 0 := List.count_eq_zero_of_not_mem fun hb ↦
        not_le_of_gt hia (ha_le i hb)
      have hfilt_gt : tl.filter (i < ·) = tl :=
        List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (hia.trans_le (ha_le b hb))
      simp [not_lt.mpr hia.le, hia, hia.ne', hfilt0, hcnt0, hfilt_gt]

private theorem sorted_vars_mem_basis_sup_tIdeal {F : Type*} [Field F] [Fintype F] :
    ∀ N : ℕ, ∀ xs : List ℕ, xs ≠ [] → xs.Pairwise (· ≤ ·) → xs.length = N →
      neProd (xs.map NonUnitalFreeAlgebra.of) ∈
        Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro xs hxs hord hlen
    by_cases hlt : ∀ i : ℕ, xs.count i < Fintype.card F
    · let e₀ : ℕ →₀ ℕ := finsuppOfPairs' (xs.toFinset.toList.map fun i ↦ (i, xs.count i))
      have hnd_tf : ((xs.toFinset.toList.map fun i ↦ (i, xs.count i)).map Prod.fst).Nodup := by
        rw [List.map_map]; change (xs.toFinset.toList.map id).Nodup
        rw [List.map_id]; exact xs.toFinset.nodup_toList
      have he₀_apply : ∀ i : ℕ, e₀ i = xs.count i := fun i ↦ by
        by_cases hi : i ∈ xs
        · exact finsuppOfPairs'_apply_of_mem hnd_tf (i, xs.count i)
            (List.mem_map_of_mem (Finset.mem_toList.mpr (List.mem_toFinset.mpr hi)))
        · rw [finsuppOfPairs'_apply_of_notMem (by
              simp only [List.map_map, Function.comp_def, List.map_id', Finset.mem_toList,
                List.mem_toFinset]; exact hi), List.count_eq_zero_of_not_mem hi]
      have he₀_ne : e₀ ≠ 0 := by
        rcases xs with _ | ⟨x, tl⟩
        · contradiction
        · intro hz; have := congrArg (· x) hz; simp [he₀_apply] at this
      let eb : BoundedNonemptyExp (Fintype.card F) := ⟨e₀, he₀_ne, fun i ↦ he₀_apply i ▸ hlt i⟩
      have heq : neProd (xs.map NonUnitalFreeAlgebra.of) = boundedExpMonomial F eb := by
        apply toFreeAlgebra_injective
        have hto_ne : ∀ ks : List ℕ, ks ≠ [] →
            toFreeAlgebra (neProd (ks.map (NonUnitalFreeAlgebra.of (R := F)))) =
              (ks.map (FreeAlgebra.ι F)).prod := by
          intro ks; induction ks with
          | nil => intro h; contradiction
          | cons k tl ihk =>
            intro _; rcases tl with _ | ⟨k₂, tl'⟩
            · simp [neProd_singleton]
            · change toFreeAlgebra (neProd (NonUnitalFreeAlgebra.of k ::
                NonUnitalFreeAlgebra.of k₂ :: tl'.map NonUnitalFreeAlgebra.of)) = _
              rw [neProd_cons_cons, map_mul, toFreeAlgebra_of]
              have hrec := ihk (List.cons_ne_nil k₂ tl')
              simpa [List.map_cons, List.prod_cons] using congrArg (FreeAlgebra.ι F k * ·) hrec
        rw [hto_ne xs hxs, toFreeAlgebra_boundedExpMonomial, sortedExpFreePoly_def]
        have hsupp : eb.1.support = xs.toFinset := by
          ext i; simp only [eb, Finsupp.mem_support_iff, ne_eq, he₀_apply, List.mem_toFinset]
          exact Nat.pos_iff_ne_zero.symm.trans List.count_pos_iff
        rw [hsupp]
        have hflat : ∀ (is : List ℕ) (ks : List ℕ), is.Pairwise (· < ·) → ks.Pairwise (· ≤ ·) →
            (∀ a ∈ ks, a ∈ is) →
            ks = is.flatMap fun i ↦ List.replicate (ks.count i) i := by
          intro is; induction is with
          | nil => intro ks _ _ hmem; cases ks with
            | nil => rfl
            | cons a _ => exact False.elim (List.not_mem_nil (hmem a List.mem_cons_self))
          | cons i is ihi =>
            intro ks hlt_is hle_ks hmem
            obtain ⟨hi_lt, hlt_tl⟩ := List.pairwise_cons.mp hlt_is
            conv_lhs => rw [sorted_list_eq_trichotomy ks hle_ks i]
            have hf0 : ks.filter (· < i) = [] := List.filter_eq_nil_iff.mpr fun a ha ↦ by
              rcases List.mem_cons.mp (hmem a ha) with rfl | hais
              · simp
              · simp [not_lt.mpr (hi_lt a hais).le]
            have hcnt_gt : ∀ j ∈ is, (ks.filter (i < ·)).count j = ks.count j := fun j hj ↦ by
              rw [List.count_filter]; simp [hi_lt j hj]
            have hsub_mem : ∀ a ∈ ks.filter (i < ·), a ∈ is := fun a ha ↦ by
              obtain ⟨ha_ks, ha_gt⟩ := List.mem_filter.mp ha
              rcases List.mem_cons.mp (hmem a ha_ks) with rfl | hais
              · simp at ha_gt
              · exact hais
            have htl_eq := ihi (ks.filter (i < ·)) hlt_tl (hle_ks.filter _) hsub_mem
            have hcongr_tl : is.flatMap (fun j ↦ List.replicate ((ks.filter (i < ·)).count j) j) =
                is.flatMap (fun j ↦ List.replicate (ks.count j) j) :=
              List.flatMap_congr fun j hj ↦ by rw [hcnt_gt j hj]
            rw [hf0, List.nil_append, List.flatMap_cons, htl_eq, hcongr_tl]
        conv_lhs => rw [hflat (xs.toFinset.sort (· ≤ ·)) xs
          (Finset.sortedLT_sort _).pairwise hord fun a ha ↦ by simp [ha]]
        have hmap_flat : ∀ (is : List ℕ),
            (List.map (FreeAlgebra.ι F)
              (is.flatMap fun x ↦ List.replicate (xs.count x) x)).prod =
            (is.map fun i ↦ FreeAlgebra.ι F i ^ eb.1 i).prod := by
          intro is; induction is with
          | nil => simp
          | cons j js ihj =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
              List.prod_cons, ihj, List.map_replicate, List.prod_replicate]
            rw [he₀_apply]
        exact hmap_flat (xs.toFinset.sort (· ≤ ·))
      rw [heq]
      exact Submodule.mem_sup_left (Submodule.subset_span
        (by rw [← range_ut2OrdinaryOfParam]; exact ⟨.inl eb, rfl⟩))
    · push Not at hlt; obtain ⟨i, hi_ge⟩ := hlt
      let pfx := xs.filter (· < i)
      let zs := List.replicate (xs.count i - Fintype.card F) i ++ xs.filter (i < ·)
      have hxs_split : xs = pfx ++ List.replicate (Fintype.card F) i ++ zs := by
        have hrep : xs.count i = Fintype.card F + (xs.count i - Fintype.card F) :=
          (Nat.add_sub_of_le hi_ge).symm
        conv_lhs => rw [sorted_list_eq_trichotomy xs hord i, hrep, List.replicate_add]
        simp only [pfx, zs, List.append_assoc]
      have hne_rep : (List.replicate (Fintype.card F) i).map
          (NonUnitalFreeAlgebra.of (R := F)) =
          List.replicate (Fintype.card F) (NonUnitalFreeAlgebra.of i) := List.map_replicate
      have hrep_pow : neProd ((List.replicate (Fintype.card F) i).map
          (NonUnitalFreeAlgebra.of (R := F))) =
          NonUnitalFreeAlgebra.of i + frobDiff F (NonUnitalFreeAlgebra.of i) := by
        have hpow_rep : ∀ m : ℕ, 1 ≤ m →
            neProd (List.replicate m (NonUnitalFreeAlgebra.of (R := F) i)) =
              nuPow (NonUnitalFreeAlgebra.of i) m := by
          intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
          induction k with
          | zero => rfl
          | succ k ihk =>
            have hsucc : List.replicate (k + 1 + 1) (NonUnitalFreeAlgebra.of (R := F) i) =
                List.replicate (k + 1) (NonUnitalFreeAlgebra.of i) ++
                  [NonUnitalFreeAlgebra.of i] := by rw [List.replicate_add]; rfl
            rw [hsucc, neProd_append_singleton_of_ne_nil (by simp), ihk (by omega)]
            rfl
        rw [hne_rep, hpow_rep _ hq.le, frobDiff_def]; abel
      have hprod_eq : ∀ u : NonUnitalFreeAlgebra F ℕ,
          zs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z) (optPfxMul pfx u) =
            optPfxMul pfx (zs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z) u) := by
        intro u; cases pfx with
        | nil => rfl
        | cons a tl => exact foldl_mul_left_assoc _ u zs
      have hxs_neProd : neProd (xs.map (NonUnitalFreeAlgebra.of (R := F))) =
          neProd ((pfx ++ [i] ++ zs).map NonUnitalFreeAlgebra.of) +
            optPfxMul pfx (zs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z)
              (frobDiff F (NonUnitalFreeAlgebra.of i))) := by
        have hfold_neProd : ∀ (ls rs : List ℕ), ls ≠ [] →
            neProd ((ls ++ rs).map (NonUnitalFreeAlgebra.of (R := F))) =
              rs.foldl (fun acc z ↦ acc * NonUnitalFreeAlgebra.of z)
                (neProd (ls.map NonUnitalFreeAlgebra.of)) := by
          intro ls rs; induction rs generalizing ls with
          | nil => intro _; simp
          | cons r rs ihr =>
            intro hls
            rw [show ls ++ r :: rs = (ls ++ [r]) ++ rs by simp, ihr (ls ++ [r]) (by simp),
              List.foldl_cons, List.map_append]
            have hne_l : ls.map (NonUnitalFreeAlgebra.of (R := F)) ≠ [] :=
              mt List.map_eq_nil_iff.mp hls
            change List.foldl _ (neProd (ls.map NonUnitalFreeAlgebra.of ++
              [NonUnitalFreeAlgebra.of r])) rs = _
            rw [neProd_append_singleton_of_ne_nil hne_l]
        have hmid_opt : ∀ (ls : List ℕ), ls ≠ [] →
            neProd ((pfx ++ ls).map (NonUnitalFreeAlgebra.of (R := F))) =
              optPfxMul pfx (neProd (ls.map NonUnitalFreeAlgebra.of)) := by
          intro ls hls; cases pfx with
          | nil => rfl
          | cons a tl =>
            dsimp [optPfxMul]
            rw [← List.cons_append, List.map_append]
            exact neProd_append_of_ne_nil (by simp) (mt List.map_eq_nil_iff.mp hls)
        have hrep_ne : List.replicate (Fintype.card F) i ≠ [] := by
          intro e; have := congrArg List.length e; simp at this
        rw [hxs_split, hfold_neProd _ zs (by simp [hrep_ne]), hmid_opt _ hrep_ne,
          hfold_neProd (pfx ++ [i]) zs (by simp), hmid_opt [i] (by simp), hrep_pow]
        have hopt_add : ∀ x y : NonUnitalFreeAlgebra F ℕ,
            optPfxMul pfx (x + y) = optPfxMul pfx x + optPfxMul pfx y := fun x y ↦ by
          cases pfx <;> simp [optPfxMul, mul_add]
        have hfold_add : ∀ (x y : NonUnitalFreeAlgebra F ℕ) (ks : List ℕ),
            ks.foldl (fun acc k ↦ acc * NonUnitalFreeAlgebra.of k) (x + y) =
              ks.foldl (fun acc k ↦ acc * NonUnitalFreeAlgebra.of k) x +
                ks.foldl (fun acc k ↦ acc * NonUnitalFreeAlgebra.of k) y := by
          intro x y ks; induction ks generalizing x y with
          | nil => rfl
          | cons k ks ihk => simp [List.foldl_cons, add_mul, ihk]
        rw [hopt_add, hfold_add, ← hprod_eq]; simp [neProd_singleton]
      rw [hxs_neProd]
      have hsub1 : (pfx ++ [i] ++ zs).Sublist xs := by
        rw [hxs_split]
        refine (List.Sublist.refl pfx |>.append ?_).append (List.Sublist.refl zs)
        have hq1 : Fintype.card F = 1 + (Fintype.card F - 1) := (Nat.add_sub_of_le hq.le).symm
        rw [hq1, List.replicate_add]
        exact List.sublist_append_of_sublist_left (List.Sublist.refl [i])
      have hsub2 : (pfx ++ zs).Sublist xs := by
        rw [hxs_split]
        have hrep_sub := List.nil_sublist (List.replicate (Fintype.card F) i)
        have := (List.Sublist.refl pfx |>.append hrep_sub).append (List.Sublist.refl zs)
        simp only [List.append_nil] at this; exact this
      have hlen_lt1 : (pfx ++ [i] ++ zs).length < N := by
        have := congrArg List.length hxs_split
        simp only [List.length_append, List.length_replicate, List.length_singleton] at this ⊢
        omega
      have hlen_lt2 : (pfx ++ zs).length < N := by
        have := congrArg List.length hxs_split
        simp only [List.length_append, List.length_replicate] at this ⊢; omega
      exact add_mem (ih _ hlen_lt1 _ (by simp) (hord.sublist hsub1) rfl)
        (push_right_sorted zs pfx
          (by
            rw [frobOrDerived_def]
            exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
          (hord.sublist hsub2) fun ws hw1 hw2 hw3 ↦
            ih ws.length (lt_of_le_of_lt hw3 hlen_lt2) ws hw1 hw2 rfl)

/-- **Associative spanning modulo `tIdealSpanNU F (ut2OrdinaryGen F)`**: the `F`-span of
`ut2OrdinaryBasisSet F` together with `tIdealSpanNU F (ut2OrdinaryGen F)` equals `⊤`. -/
theorem span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top (F : Type*) [Field F] [Fintype F] :
    Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) = ⊤ := by
  rw [eq_top_iff]; rintro f -
  have hT := isOrdinaryTIdeal_tIdealSpanNU F (ut2OrdinaryGen F)
  have hcomm_prod : ∀ ps : List (NonUnitalFreeAlgebra F ℕ), ps ≠ [] →
      (∀ p ∈ ps, IsVarCommutator F p) →
      neProd ps ∈ Submodule.span F {p | IsOrderedQCommutator F p} ⊔
        tIdealSpanNU F (ut2OrdinaryGen F) := by
    intro ps hps hc; rcases ps with _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩
    · contradiction
    · simp only [neProd_singleton]
      have hle : Submodule.span F {q | IsProperOrderedQCommutator F q} ⊔ lieTIdealOmega F ≤
          Submodule.span F {p | IsOrderedQCommutator F p} ⊔ tIdealSpanNU F (ut2OrdinaryGen F) :=
        sup_le_sup (Submodule.span_mono fun _ h ↦ h.isOrderedQCommutator)
          (lieTIdealOmega_le_tIdealSpanNU F)
      exact hle (isVarCommutator_mem_properQComm_sup_lieTIdealOmega
        (hc p₁ List.mem_cons_self))
    · have hp12 : p₁ * p₂ ∈ tIdealSpanNU F (ut2OrdinaryGen F) := by
        have hom : ∀ p, IsVarCommutator F p → p ∈ omegaSpan F := by
          rintro _ ⟨l, hl, rfl⟩
          induction l using List.reverseRecOn with
          | nil => simp at hl
          | append_singleton ys z _ =>
            rw [varCommutator_append_singleton F (by intro e; simp [e] at hl) z,
              ← lieBracket_def, omegaSpan_def]
            exact Submodule.subset_span (Or.inl ⟨_, _, rfl⟩)
        exact omegaSpan_mul_mem_tIdeal (hom p₁ (hc p₁ List.mem_cons_self))
          (hom p₂ (hc p₂ (List.mem_cons_of_mem _ List.mem_cons_self)))
      rcases rest with _ | ⟨p₃, rest'⟩
      · simpa [neProd_cons_cons] using Submodule.mem_sup_right hp12
      · have hsplit : p₁ :: p₂ :: p₃ :: rest' = [p₁, p₂] ++ (p₃ :: rest') := rfl
        rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), neProd_cons_cons, neProd_singleton]
        exact Submodule.mem_sup_right (hT.2.1 _ hp12 _)
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, rfl⟩ := eq_sum_sorted_mul_commutators f
  refine add_mem (add_mem ?_ ?_) ?_
  · have hle : Submodule.span F {f | ∃ xs : List ℕ, xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧
          f = neProd (xs.map NonUnitalFreeAlgebra.of)} ≤
        Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨xs, hxs, hord, rfl⟩
      exact sorted_vars_mem_basis_sup_tIdeal xs.length xs hxs hord rfl
    exact hle hf₁
  · have hle : Submodule.span F {f | ∃ ps : List (NonUnitalFreeAlgebra F ℕ),
          ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator F p) ∧ f = neProd ps} ≤
        Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ps, hps, hc, rfl⟩
      have hle2 : Submodule.span F {p | IsOrderedQCommutator F p} ⊔
            tIdealSpanNU F (ut2OrdinaryGen F) ≤
          Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
        refine sup_le_sup (Submodule.span_mono fun p hp ↦ ?_) le_rfl
        rw [← range_ut2OrdinaryOfParam]
        obtain ⟨qp, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by rwa [range_qCommOfParam]
        exact ⟨.inr (⟨0, fun _ ↦ Fintype.card_pos⟩, qp),
          by simp [ut2OrdinaryOfParam_def]⟩
      exact hle2 (hcomm_prod ps hps hc)
    exact hle hf₂
  · have hle : Submodule.span F {f | ∃ (xs : List ℕ) (ps : List (NonUnitalFreeAlgebra F ℕ)),
          xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧ ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator F p) ∧
          f = neProd (xs.map NonUnitalFreeAlgebra.of) * neProd ps} ≤
        Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨xs, ps, hxs, hord, hps, hc, rfl⟩
      exact mul_mem_basis_sup_tIdeal (sorted_vars_mem_basis_sup_tIdeal xs.length xs hxs hord rfl)
        (hcomm_prod ps hps hc)
    exact hle hf₃

end AssociativeSpanning

/-! ### 2. Siderov's Ordinary Basis Theorem, counterexamples, and repaired Lie bases -/

section MainTheoremsAndCounterexamples

/-- **Siderov's Ordinary Basis Theorem for $UT_2(F)$ (Part 1)**: the ordinary $T$-ideal of
$UT_2(F)$ over a finite field `F` equals `tIdealSpanNU F (ut2OrdinaryGen F)`. -/
theorem ordinaryTIdeal_ut2_eq_tIdealSpanNU (F : Type*) [Field F] [Fintype F] :
    NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ = tIdealSpanNU F (ut2OrdinaryGen F) := by
  have hle : tIdealSpanNU F (ut2OrdinaryGen F) ≤ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ :=
    (tIdealSpanNU_le_iff (isOrdinaryTIdeal_ordinaryTIdeal F (UT 2 F))).mpr
      (ut2OrdinaryGen_subset_ordinaryTIdeal F)
  refine le_antisymm (fun f hf ↦ ?_) hle
  have htop : f ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
    rw [span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top]; trivial
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  have hb_id : b ∈ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ := by
    have := sub_mem hf (hle ht); rwa [add_sub_cancel_right] at this
  have hmk : (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ b = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hb_id
  have hb0 : b = 0 := by
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination F
      (ut2OrdinaryBasisSet F) b).mp hb
    have hlc : Finsupp.linearCombination F
        ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ Subtype.val :
          ut2OrdinaryBasisSet F → _) c = 0 := by
      have hmap : (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ
          (Finsupp.linearCombination F Subtype.val c) =
          Finsupp.linearCombination F
            ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ Subtype.val :
              ut2OrdinaryBasisSet F → _) c := by
        simp [Finsupp.linearCombination_apply, map_finsuppSum]
      rw [← hmap, hc, hmk]
    rw [← hc]
    have hc0 := (linearIndependent_iff.mp
      (linearIndependent_ut2OrdinaryBasisSet_mod_ordinaryTIdeal F)) c hlc
    simp [hc0]
  simpa [hb0] using ht

/-- **Siderov's Ordinary Basis Theorem for $UT_2(F)$ (Part 1, `IsOrdinaryTBasis` form)**:
`ut2OrdinaryGen F` is a basis of `NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ`. -/
theorem isOrdinaryTBasis_ut2 (F : Type*) [Field F] [Fintype F] :
    IsOrdinaryTBasis F (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ) (ut2OrdinaryGen F) :=
  ordinaryTIdeal_ut2_eq_tIdealSpanNU F

/-- **Siderov's Ordinary Basis Theorem for $UT_2(F)$ (Part 2)**: `ut2OrdinaryBasisSet F` forms an
`F`-vector space basis of `NonUnitalFreeAlgebra F ℕ ⧸ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ`.
-/
noncomputable def ut2OrdinaryQuotBasis (F : Type*) [Field F] [Fintype F] :
    Module.Basis (ut2OrdinaryBasisSet F) F
      (NonUnitalFreeAlgebra F ℕ ⧸ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ) :=
  Module.Basis.mk (linearIndependent_ut2OrdinaryBasisSet_mod_ordinaryTIdeal F) <| by
    rintro q -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have htop : f ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔
        NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ := by
      rw [ordinaryTIdeal_ut2_eq_tIdealSpanNU, span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top]
      trivial
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
    have hrange : Set.range ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ Subtype.val :
        ut2OrdinaryBasisSet F → _) =
        (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ '' ut2OrdinaryBasisSet F := by
      ext x; simp
    rw [hrange, ← Submodule.map_span]
    have ht0 : Submodule.Quotient.mk (p := NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ) t = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ht
    change (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ b +
      Submodule.Quotient.mk t ∈ _
    rw [ht0, add_zero]; exact Submodule.mem_map_of_mem hb

@[simp]
theorem ut2OrdinaryQuotBasis_apply (F : Type*) [Field F] [Fintype F]
    (b : ut2OrdinaryBasisSet F) :
    ut2OrdinaryQuotBasis F b = Submodule.Quotient.mk b.1 :=
  Module.Basis.mk_apply _ _ b

/-- Counterexample 1: no Frobenius difference $y_i^q - y_i$ (`frobDiff F (of i)`) belongs to the
free Lie algebra $L(Y)$ (`freeLieSubalgebra F`) over any finite field `F`. -/
theorem frobDiff_of_notMem_freeLieSubalgebra (F : Type*) [Field F] [Fintype F] (i : ℕ) :
    frobDiff F (NonUnitalFreeAlgebra.of i) ∉ freeLieSubalgebra F := by
  let φ : NonUnitalFreeAlgebra F ℕ →ₙₐ[F] Polynomial F :=
    NonUnitalFreeAlgebra.eval fun _ ↦ Polynomial.X
  let L' : Submodule F (NonUnitalFreeAlgebra F ℕ) :=
    (Submodule.span F {(Polynomial.X : Polynomial F)}).comap (nonUnitalAlgHomToLinearMap φ)
  have hle : freeLieSubalgebra F ≤ L' := sInf_le
    ⟨by rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span (by
          change φ (NonUnitalFreeAlgebra.of j) = Polynomial.X
          simp [φ]),
     fun u _ v _ ↦ by
       change φ (lieBracket u v) ∈ Submodule.span F {(Polynomial.X : Polynomial F)}
       rw [map_lieBracket, lieBracket_def, mul_comm, sub_self]; exact Submodule.zero_mem _⟩
  intro hmem
  have hx : φ (frobDiff F (NonUnitalFreeAlgebra.of i)) ∈
      Submodule.span F {(Polynomial.X : Polynomial F)} := hle hmem
  rw [Submodule.mem_span_singleton] at hx; obtain ⟨c, hc⟩ := hx
  have hφ : φ (frobDiff F (NonUnitalFreeAlgebra.of i)) =
      Polynomial.X ^ Fintype.card F - Polynomial.X := by simp [φ]
  rw [hφ] at hc
  have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff (Fintype.card F)) hc
  have hq_ne1 : Fintype.card F ≠ 1 := Fintype.one_lt_card.ne'
  simp [Polynomial.coeff_X, Ne.symm hq_ne1] at hcoeff

/-- Concrete `GF(2)` specialization of `frobDiff_of_notMem_freeLieSubalgebra`. -/
theorem frobDiff_of_notMem_freeLieSubalgebra_zmod2 :
    frobDiff (ZMod 2) (NonUnitalFreeAlgebra.of 0) ∉ freeLieSubalgebra (ZMod 2) :=
  frobDiff_of_notMem_freeLieSubalgebra (ZMod 2) 0

/-- Counterexample 2: no generator $y_i \in L(Y)$ (`NonUnitalFreeAlgebra.of i`) lies in the `F`-span
of all ordered $q$-commutators modulo `NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ`. -/
theorem of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal (F : Type*) [Field F] [Fintype F]
    (i : ℕ) :
    NonUnitalFreeAlgebra.of i ∉
      Submodule.span F {p | IsOrderedQCommutator F p} ⊔
        NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ := by
  let v : ℕ → UT 2 F := fun _ ↦ 1
  have hvan : Submodule.span F {p | IsOrderedQCommutator F p} ⊔
      NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ ≤
      LinearMap.ker (nonUnitalAlgHomToLinearMap (NonUnitalFreeAlgebra.eval v)) := by
    refine sup_le (Submodule.span_le.mpr fun p hp ↦ ?_) fun g hg ↦ ?_
    · obtain ⟨qp, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by rwa [range_qCommOfParam]
      have hv_eq : v = fun _ ↦ ut2TestMat F (1 : F) 0 0 := by
        ext k r s
        have h1 : ut2TestMat F (1 : F) 0 0 = (1 : UT 2 F) := by
          rw [ut2TestMat_def, one_smul, zero_smul, zero_smul, add_zero, add_zero]
          ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single]
        rw [h1]
      change NonUnitalFreeAlgebra.eval v (qCommOfParam F qp) = 0
      rw [hv_eq, eval_qCommOfParam_ut2]
      rcases qp with pI | pII <;> simp [qCommCoeff_def]
    · exact NonUnitalAlgebra.satisfiesPoly_iff.mp
        (NonUnitalAlgebra.mem_ordinaryTIdeal_iff.mp hg) v
  intro hmem
  have hv0 : nonUnitalAlgHomToLinearMap (NonUnitalFreeAlgebra.eval v)
      (NonUnitalFreeAlgebra.of (R := F) i) = 0 := LinearMap.mem_ker.mp (hvan hmem)
  change NonUnitalFreeAlgebra.eval v (NonUnitalFreeAlgebra.of i) = 0 at hv0
  rw [NonUnitalFreeAlgebra.eval_of] at hv0
  have h00 := congrArg (fun M : UT 2 F ↦ M.1 0 0) hv0
  simp [v] at h00

/-- Corollary of Counterexample 2 modulo `lieTIdealOmega F`. -/
theorem of_notMem_span_orderedQCommutator_sup_lieTIdealOmega (F : Type*) [Field F] [Fintype F]
    (i : ℕ) :
    NonUnitalFreeAlgebra.of i ∉
      Submodule.span F {p | IsOrderedQCommutator F p} ⊔ lieTIdealOmega F := fun h ↦
  of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal F i <|
    sup_le_sup le_rfl
      ((lieTIdealOmega_le_tIdealSpanNU F).trans
        (ordinaryTIdeal_ut2_eq_tIdealSpanNU F).symm.le) h

/-- Concrete `GF(2)` specialization of `of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal`. -/
theorem of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal_zmod2 :
    NonUnitalFreeAlgebra.of 0 ∉
      Submodule.span (ZMod 2) {p | IsOrderedQCommutator (ZMod 2) p} ⊔
        NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (UT 2 (ZMod 2)) ℕ :=
  of_notMem_span_orderedQCommutator_sup_ordinaryTIdeal (ZMod 2) 0

/-- Every proper ordered $q$-commutator belongs to `derivedFreeLieSubmodule F`. -/
theorem properOrderedQComm_mem_derived {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsProperOrderedQCommutator F p) :
    p ∈ derivedFreeLieSubmodule F := by
  obtain ⟨qp, rfl⟩ : p ∈ Set.range (properQCommOfParam F) := by rwa [range_properQCommOfParam]
  have hseq : ∀ {u : NonUnitalFreeAlgebra F ℕ} (xs : List (ℕ × ℕ)),
      u ∈ derivedFreeLieSubmodule F →
      iterCommutatorSeq u (xs.map fun x ↦ (NonUnitalFreeAlgebra.of x.1, x.2)) ∈
        derivedFreeLieSubmodule F := by
    intro u xs hu; induction xs generalizing u with
    | nil => exact hu
    | cons x xs ih =>
      simp only [List.map_cons, iterCommutatorSeq_cons]
      refine ih ?_
      generalize x.2 = r; induction r with
      | zero => exact hu
      | succ r ihr =>
        rw [iterCommutator_succ]
        exact lieBracket_derived_of_mem ihr x.1
  rcases qp with pI | ⟨pII, hne⟩
  · rw [properQCommOfParam_def, ProperQCommParam.toQCommParam_inl, qCommOfParam_inl,
      qCommTypeI_def, iterCommutatorSeq_cons]
    have hs₂ : pI.s₂ = 1 + (pI.s₂ - 1) := (Nat.add_sub_of_le pI.s₂_pos).symm
    rw [hs₂, iterCommutator_add, iterCommutator_one]
    have h0 : lieBracket (NonUnitalFreeAlgebra.of (R := F) pI.j₁)
        (NonUnitalFreeAlgebra.of pI.j₂) ∈ derivedFreeLieSubmodule F :=
      Submodule.subset_span ⟨[pI.j₁, pI.j₂], by simp, (varCommutator_pair F pI.j₁ pI.j₂).symm⟩
    have hst1 := hseq [(pI.j₂, pI.s₂ - 1)] h0
    simp only [List.map_cons, List.map_nil, iterCommutatorSeq_cons, iterCommutatorSeq_nil] at hst1
    have hst2 := hseq ((pI.j₁, pI.s₁ - 1) :: pI.js.zip pI.ss) hst1
    simpa [List.map_cons, iterCommutatorSeq_cons] using hst2
  · rcases hlt : pII.lt with _ | ⟨x, xs⟩
    · exact absurd hlt hne
    · rw [properQCommOfParam_def, ProperQCommParam.toQCommParam_inr, qCommOfParam_inr,
        qCommTypeII_def, hlt, List.map_cons, iterCommutatorSeq_cons]
      have hx1 : 1 ≤ x.2 := (pII.bounds x (hlt ▸ List.mem_cons_self)).1
      have hx_eq : x.2 = 1 + (x.2 - 1) := (Nat.add_sub_of_le hx1).symm
      rw [hx_eq, iterCommutator_add, iterCommutator_one]
      have h0 : lieBracket (frobDiff F (NonUnitalFreeAlgebra.of pII.l₁))
          (NonUnitalFreeAlgebra.of x.1) ∈ derivedFreeLieSubmodule F :=
        lieBracket_frobOrDerived_of_mem
          (by
            rw [frobOrDerived_def]
            exact Submodule.mem_sup_right (Submodule.subset_span ⟨pII.l₁, rfl⟩))
          x.1
      have hst1 := hseq [(x.1, x.2 - 1)] h0
      simp only [List.map_cons, List.map_nil, iterCommutatorSeq_cons, iterCommutatorSeq_nil] at hst1
      exact hseq xs hst1

/-- Quotient linear independence of any subset of `ut2OrdinaryBasisSet F` modulo
`lieTIdealOmega F`. -/
theorem lieSubquot_linearIndependent {F : Type*} [Field F] [Fintype F]
    (L : Submodule F (NonUnitalFreeAlgebra F ℕ))
    {S : Set (NonUnitalFreeAlgebra F ℕ)} (hSL : S ⊆ L) (hSB : S ⊆ ut2OrdinaryBasisSet F) :
    LinearIndependent F
      (fun s : S ↦ Submodule.Quotient.mk (p := (lieTIdealOmega F).comap L.subtype)
        ⟨s.1, hSL s.2⟩) := by
  have hker : (lieTIdealOmega F).comap L.subtype ≤
      LinearMap.ker ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ.comp L.subtype) := by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (ordinaryTIdeal_ut2_eq_tIdealSpanNU F).symm ▸ lieTIdealOmega_le_tIdealSpanNU F hx
  let ψ := ((lieTIdealOmega F).comap L.subtype).liftQ
    ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ.comp L.subtype) hker
  let incl : S → ut2OrdinaryBasisSet F := fun s ↦ ⟨s.1, hSB s.2⟩
  have hincl : Function.Injective incl := fun a b h ↦ by
    cases a; cases b; cases h; rfl
  have hcomp_li : LinearIndependent F
      (ψ ∘ fun s : S ↦ Submodule.Quotient.mk (p := (lieTIdealOmega F).comap L.subtype)
        ⟨s.1, hSL s.2⟩) := by
    have heq : (ψ ∘ fun s : S ↦ Submodule.Quotient.mk (p := (lieTIdealOmega F).comap L.subtype)
        ⟨s.1, hSL s.2⟩) =
        ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ Subtype.val) ∘ incl := by
      ext s; rfl
    rw [heq]
    exact (linearIndependent_ut2OrdinaryBasisSet_mod_ordinaryTIdeal F).comp incl hincl
  exact LinearIndependent.of_comp ψ hcomp_li

/-- Linear independence of proper ordered $q$-commutators in the derived Lie subalgebra quotient
modulo `lieTIdealOmega F`. -/
theorem derivedFreeLieQuot_linearIndependent (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      (fun p : {p : NonUnitalFreeAlgebra F ℕ | IsProperOrderedQCommutator F p} ↦
        Submodule.Quotient.mk (p := (lieTIdealOmega F).comap (derivedFreeLieSubmodule F).subtype)
          ⟨p.1, properOrderedQComm_mem_derived p.2⟩) := by
  have hSB : {p : NonUnitalFreeAlgebra F ℕ | IsProperOrderedQCommutator F p} ⊆
      ut2OrdinaryBasisSet F := fun p hp ↦ by
    rw [← range_ut2OrdinaryOfParam]
    obtain ⟨qp, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by
      rw [range_qCommOfParam]; exact hp.isOrderedQCommutator
    exact ⟨.inr (⟨0, fun _ ↦ Fintype.card_pos⟩, qp), by simp [ut2OrdinaryOfParam_def]⟩
  exact lieSubquot_linearIndependent (derivedFreeLieSubmodule F)
    (fun _ hp ↦ properOrderedQComm_mem_derived hp) hSB

/-- **Sharp Repaired Lie Basis Theorem (Derived Free Lie Subalgebra)**: proper ordered
$q$-commutators form an `F`-vector space basis of
`derivedFreeLieSubmodule F ⧸ (lieTIdealOmega F).comap (derivedFreeLieSubmodule F).subtype`. -/
noncomputable def derivedFreeLieQuotBasis (F : Type*) [Field F] [Fintype F] :
    Module.Basis {p : NonUnitalFreeAlgebra F ℕ | IsProperOrderedQCommutator F p} F
      (derivedFreeLieSubmodule F ⧸
        (lieTIdealOmega F).comap (derivedFreeLieSubmodule F).subtype) :=
  Module.Basis.mk (derivedFreeLieQuot_linearIndependent F) <| by
    rintro q -
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u, hu, v, hv, hxv⟩ := Submodule.mem_sup.mp
      (derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega F hx)
    have hv_d : v ∈ derivedFreeLieSubmodule F := lieTIdealOmega_le_derivedFreeLieSubmodule F hv
    have hu_d : u ∈ derivedFreeLieSubmodule F := by
      have : u = x - v := eq_sub_of_add_eq hxv
      exact this ▸ sub_mem hx hv_d
    have hsplit : (⟨x, hx⟩ : derivedFreeLieSubmodule F) = ⟨u, hu_d⟩ + ⟨v, hv_d⟩ :=
      Subtype.ext hxv.symm
    have hv0 : Submodule.Quotient.mk
        (p := (lieTIdealOmega F).comap (derivedFreeLieSubmodule F).subtype) ⟨v, hv_d⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using hv)
    rw [hsplit, Submodule.Quotient.mk_add, hv0, add_zero]
    have hsp : ∀ a ∈ Submodule.span F {q | IsProperOrderedQCommutator F q},
        ∀ ha_d : a ∈ derivedFreeLieSubmodule F,
        Submodule.Quotient.mk
            (p := (lieTIdealOmega F).comap (derivedFreeLieSubmodule F).subtype) ⟨a, ha_d⟩ ∈
          Submodule.span F (Set.range fun s :
              {p : NonUnitalFreeAlgebra F ℕ | IsProperOrderedQCommutator F p} ↦
            Submodule.Quotient.mk
              (p := (lieTIdealOmega F).comap (derivedFreeLieSubmodule F).subtype)
              ⟨s.1, properOrderedQComm_mem_derived s.2⟩) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | zero => intro _; exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro _
        have ha_d : a ∈ derivedFreeLieSubmodule F := Submodule.span_le.mpr
          (fun _ h ↦ properOrderedQComm_mem_derived h) ha
        have hb_d : b ∈ derivedFreeLieSubmodule F := Submodule.span_le.mpr
          (fun _ h ↦ properOrderedQComm_mem_derived h) hb
        exact add_mem (iha ha_d) (ihb hb_d)
      | smul r a ha iha =>
        intro _
        have ha_d : a ∈ derivedFreeLieSubmodule F := Submodule.span_le.mpr
          (fun _ h ↦ properOrderedQComm_mem_derived h) ha
        exact Submodule.smul_mem _ r (iha ha_d)
      | mem p hp => intro _; exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    exact hsp u hu hu_d

@[simp]
theorem derivedFreeLieQuotBasis_apply (F : Type*) [Field F] [Fintype F]
    (p : {p : NonUnitalFreeAlgebra F ℕ | IsProperOrderedQCommutator F p}) :
    derivedFreeLieQuotBasis F p =
      Submodule.Quotient.mk ⟨p.1, properOrderedQComm_mem_derived p.2⟩ :=
  Module.Basis.mk_apply _ _ p

/-- Every element of `Set.range of ∪ {p | IsProperOrderedQCommutator F p}` lies in
`freeLieSubalgebra F`. -/
theorem freeLieQuot_mem_sub {F : Type*} [Field F] [Fintype F]
    (s : ↑(Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪
      {p | IsProperOrderedQCommutator F p})) :
    s.1 ∈ freeLieSubalgebra F := by
  rcases s.2 with ⟨i, h⟩ | hp
  · exact h ▸ of_mem_freeLieSubalgebra F i
  · exact derivedFreeLieSubmodule_le_freeLieSubalgebra F (properOrderedQComm_mem_derived hp)

/-- Linear independence of `Set.range of ∪ {p | IsProperOrderedQCommutator F p}` in the free Lie
algebra quotient modulo `lieTIdealOmega F`. -/
theorem freeLieQuot_linearIndependent (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      (fun s : ↑(Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪
          {p | IsProperOrderedQCommutator F p}) ↦
        Submodule.Quotient.mk (p := (lieTIdealOmega F).comap (freeLieSubalgebra F).subtype)
          ⟨s.1, freeLieQuot_mem_sub s⟩) := by
  let S := Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪ {p | IsProperOrderedQCommutator F p}
  have hSB : S ⊆ ut2OrdinaryBasisSet F := by
    rintro p (⟨i, rfl⟩ | hp)
    · rw [← range_ut2OrdinaryOfParam]
      have hq : 1 < Fintype.card F := Fintype.one_lt_card
      let e : BoundedNonemptyExp (Fintype.card F) :=
        ⟨Finsupp.single i 1, Finsupp.single_ne_zero.mpr one_ne_zero, fun k ↦ by
          by_cases hk : k = i
          · subst hk; simpa using hq
          · simp [Finsupp.single_eq_of_ne hk, Fintype.card_pos]⟩
      refine ⟨.inl e, ?_⟩
      apply toFreeAlgebra_injective
      rw [ut2OrdinaryOfParam_def, toFreeAlgebra_boundedExpMonomial, sortedExpFreePoly_def,
        Finsupp.support_single, Finset.sort_singleton]
      · simp [e]
      · exact one_ne_zero
    · rw [← range_ut2OrdinaryOfParam]
      obtain ⟨qp, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by
        rw [range_qCommOfParam]; exact hp.isOrderedQCommutator
      exact ⟨.inr (⟨0, fun _ ↦ Fintype.card_pos⟩, qp), by simp [ut2OrdinaryOfParam_def]⟩
  exact lieSubquot_linearIndependent (freeLieSubalgebra F)
    (fun s hs ↦ freeLieQuot_mem_sub ⟨s, hs⟩) hSB

/-- **Sharp Repaired Lie Basis Theorem (Full Free Lie Algebra $L(Y)$)**: the union of the
generators `Set.range NonUnitalFreeAlgebra.of` and `{p | IsProperOrderedQCommutator F p}` forms an
`F`-vector space basis of
`freeLieSubalgebra F ⧸ (lieTIdealOmega F).comap (freeLieSubalgebra F).subtype`. -/
noncomputable def freeLieQuotBasis (F : Type*) [Field F] [Fintype F] :
    Module.Basis
      ↑(Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪ {p | IsProperOrderedQCommutator F p}) F
      (freeLieSubalgebra F ⧸ (lieTIdealOmega F).comap (freeLieSubalgebra F).subtype) :=
  Module.Basis.mk (freeLieQuot_linearIndependent F) <| by
    rintro q -
    let S := Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪ {p | IsProperOrderedQCommutator F p}
    have hSL : S ⊆ freeLieSubalgebra F := fun s hs ↦ freeLieQuot_mem_sub ⟨s, hs⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx_sup : x ∈ Submodule.span F S ⊔ lieTIdealOmega F := by
      rw [freeLieSubalgebra_eq_span_of_sup_derived] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine add_mem (Submodule.mem_sup_left (Submodule.span_mono Set.subset_union_left ha)) ?_
      exact (sup_le_sup (Submodule.span_mono Set.subset_union_right)
          (le_rfl : lieTIdealOmega F ≤ lieTIdealOmega F))
        (derivedFreeLieSubmodule_le_properQComm_sup_lieTIdealOmega F hb)
    obtain ⟨u, hu, v, hv, hxv⟩ := Submodule.mem_sup.mp hx_sup
    have hv_L : v ∈ freeLieSubalgebra F :=
      derivedFreeLieSubmodule_le_freeLieSubalgebra F
        (lieTIdealOmega_le_derivedFreeLieSubmodule F hv)
    have hu_L : u ∈ freeLieSubalgebra F := (eq_sub_of_add_eq hxv) ▸ sub_mem hx hv_L
    have hsplit : (⟨x, hx⟩ : freeLieSubalgebra F) = ⟨u, hu_L⟩ + ⟨v, hv_L⟩ := Subtype.ext hxv.symm
    have hv0 : Submodule.Quotient.mk
        (p := (lieTIdealOmega F).comap (freeLieSubalgebra F).subtype) ⟨v, hv_L⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using hv)
    rw [hsplit, Submodule.Quotient.mk_add, hv0, add_zero]
    have hsp : ∀ a ∈ Submodule.span F S, ∀ ha_L : a ∈ freeLieSubalgebra F,
        Submodule.Quotient.mk (p := (lieTIdealOmega F).comap (freeLieSubalgebra F).subtype)
            ⟨a, ha_L⟩ ∈
          Submodule.span F (Set.range fun s : S ↦
            Submodule.Quotient.mk (p := (lieTIdealOmega F).comap (freeLieSubalgebra F).subtype)
              ⟨s.1, freeLieQuot_mem_sub s⟩) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | zero => intro _; exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro _
        have ha_L := Submodule.span_le.mpr hSL ha
        have hb_L := Submodule.span_le.mpr hSL hb
        exact add_mem (iha ha_L) (ihb hb_L)
      | smul r a ha iha =>
        intro _
        exact Submodule.smul_mem _ r (iha (Submodule.span_le.mpr hSL ha))
      | mem p hp => intro _; exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    exact hsp u hu hu_L

@[simp]
theorem freeLieQuotBasis_apply (F : Type*) [Field F] [Fintype F]
    (s : ↑(Set.range (NonUnitalFreeAlgebra.of (R := F)) ∪ {p | IsProperOrderedQCommutator F p})) :
    freeLieQuotBasis F s = Submodule.Quotient.mk ⟨s.1, freeLieQuot_mem_sub s⟩ :=
  Module.Basis.mk_apply _ _ s

end MainTheoremsAndCounterexamples

end Papers.arxiv_2105_03359
