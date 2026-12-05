module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.AlgebraicBraidsCount
public import Papers.arxiv_2104_12715.DynamicAndSlim
public import Papers.arxiv_2104_12715.MilnorTriviality

/-!
# General Unlinked Sorting-Loop Milnor Formula (`arXiv:2104.12715`, Sections 4.2–4.3 & 5.2)

This module establishes the general-`n` closed-form formula for third-order Milnor invariants
`μ_3(i, j, k)` and their L1 norm `milnorThreeWeight` on arbitrary pairwise-unlinked sorting loop
braids `sortingLoopBraid S hS T hT σ` and pairwise-unlinked dynamic sorting braids
`dsbPureBraid S hS σ`:

1. `diffTriples hS hU`: the finite set of strictly increasing triples `(i, j, k)` whose crossing
   orders in `S` and `U` are opposite (Type-I triples when `U = conjugateNetwork T`).
2. `coe_sortingLoopBraid_eq_mul_inv`, `unlinkedLoopSigEquiv`: factorization of sorting loop braids
   via `conjugateNetwork T` and the bijection between unlinked loop signatures on `S ++ T` and
   unrestricted signatures on `S`.
3. `milnorThree_sortingLoopBraid_of_isUnlinked`,
   `natAbs_milnorThree_sortingLoopBraid_of_isUnlinked`,
   `milnorThreeWeight_sortingLoopBraid_of_isUnlinked`: exact closed-form formulas for `μ_3`,
   `|μ_3|`, and `|vec μ_3|` on every unlinked sorting loop braid, together with specializations
   `natAbs_milnorThree_dsbPureBraid_of_isUnlinked` and
   `milnorThreeWeight_dsbPureBraid_of_isUnlinked`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section UnlinkedLoopMilnor

noncomputable instance instDecidableIsUnlinked {n : ℕ} (β : pureSubgroup n) :
    Decidable (IsUnlinked β) :=
  Classical.dec _

noncomputable instance instDecidableEqPureSubgroup {n : ℕ} :
    DecidableEq (pureSubgroup n) :=
  Classical.decEq _

/-- Subtype of strictly increasing strand triples `i < j < k` in `Fin n`. -/
abbrev OrderedTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Finite set of strictly increasing triples `(i, j, k)` whose crossing order in `S` is opposite
to their crossing order in `U` (Type-I triples when `U = conjugateNetwork T`). -/
noncomputable def diffTriples {n : ℕ} {S U : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hU : IsSortingNetwork n U) :
    Finset (OrderedTriple n) :=
  Finset.univ.filter fun t ↦
    decide (firstCrossing hS t.1.1 t.1.2.1 t.2.1 <
      firstCrossing hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) ≠
    decide (firstCrossing hU t.1.1 t.1.2.1 t.2.1 <
      firstCrossing hU t.1.1 t.1.2.2 (t.2.1.trans t.2.2))

theorem mem_diffTriples_iff {n : ℕ} {S U : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hU : IsSortingNetwork n U) (t : OrderedTriple n) :
    t ∈ diffTriples hS hU ↔
      ((firstCrossing hS t.1.1 t.1.2.1 t.2.1 <
          firstCrossing hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) ↔
        ¬ (firstCrossing hU t.1.1 t.1.2.1 t.2.1 <
          firstCrossing hU t.1.1 t.1.2.2 (t.2.1.trans t.2.2))) := by
  simp only [diffTriples, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide]
  tauto

@[simp]
theorem diffTriples_self {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S) :
    diffTriples hS hS = ∅ := by
  ext t
  simp [diffTriples]

theorem diffTriples_comm {n : ℕ} {S U : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hU : IsSortingNetwork n U) :
    diffTriples hS hU = diffTriples hU hS := by
  ext t
  simp only [diffTriples, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- Restriction of a loop signature `σ` on `S ++ T` to the first half `S`. -/
def loopFirstSig {n : ℕ} {S T : List (Fin (n - 1))}
    (σ : Fin (S ++ T).length → Sign) : Fin S.length → Sign :=
  fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩

/-- Induced signature on `conjugateNetwork T` obtained by reversing and negating the second half
of a loop signature `σ` on `S ++ T`. -/
def loopConjSecondSig {n : ℕ} {S T : List (Fin (n - 1))}
    (σ : Fin (S ++ T).length → Sign) : Fin (conjugateNetwork T).length → Sign :=
  fun k ↦ -(σ ⟨S.length + (T.length - 1 - k.1), by
    have hk : k.1 < T.length := by simpa [conjugateNetwork_def] using k.2
    simp only [List.length_append]
    omega⟩)

private lemma neg_neg_sign (s : Sign) : -(-s) = s := by
  cases s <;> rfl

private lemma signedBraidWord_congr_eq {n : ℕ} {l₁ l₂ : List (Fin (n - 1))} (hl : l₁ = l₂)
    (τ : Fin l₁.length → Sign) :
    signedBraidWord l₁ τ = signedBraidWord l₂ (fun k ↦ τ ⟨k.1, hl ▸ k.2⟩) := by
  subst hl; rfl

/-- Factorization of any sorting loop braid as `S(σ_S) * (T^*(σ_{T^*}))⁻¹`. -/
theorem coe_sortingLoopBraid_eq_mul_inv {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign) :
    (sortingLoopBraid S hS T hT σ : BraidGroup n) =
      signedBraidWord S (loopFirstSig σ) *
        (signedBraidWord (conjugateNetwork T) (loopConjSecondSig σ))⁻¹ := by
  rw [sortingLoopBraid_def, signedBraidWord_append]
  congr 1
  have hmul := signedBraidWord_mul_conjugate_eq_one (conjugateNetwork T) (loopConjSecondSig σ)
  have hinv : (signedBraidWord (conjugateNetwork T) (loopConjSecondSig σ))⁻¹ =
      conjugateSignedWord (conjugateNetwork T) (loopConjSecondSig σ) :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv, conjugateSignedWord_def]
  have hrev : (conjugateNetwork T).reverse = T := by
    simp [conjugateNetwork_def]
  rw [signedBraidWord_congr_eq hrev]
  congr 1
  ext k
  simp only [loopConjSecondSig, neg_neg_sign]
  congr 1
  ext
  have hk : k.1 < T.length := k.2
  have hlen : (conjugateNetwork T).length = T.length := by simp [conjugateNetwork_def]
  dsimp only
  omega

theorem loopConjSecondSig_firstCrossing_eq_of_isUnlinked {n : ℕ}
    {S T : List (Fin (n - 1))} {hS : IsSortingNetwork n S} {hT : IsSortingNetwork n T}
    {σ : Fin (S ++ T).length → Sign}
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ))
    (p q : Fin n) (hpq : p < q) :
    loopConjSecondSig σ (firstCrossing (isSortingNetwork_conjugateNetwork hT) p q hpq) =
      loopFirstSig σ (firstCrossing hS p q hpq) := by
  have h0 := (linkingNumber_sortingLoopBraid_eq_zero_iff S hS T hT σ p q hpq).mp (hunl p q hpq)
  set kU := firstCrossing (isSortingNetwork_conjugateNetwork hT) p q hpq
  have hkU_lt : kU.1 < T.length := by simpa [conjugateNetwork_def] using kU.2
  have hcpU := crossingPair_firstCrossing (isSortingNetwork_conjugateNetwork hT) p q hpq
  rw [crossingPair_conjugateNetwork_eq hT kU] at hcpU
  dsimp only at hcpU
  have hrp : Fin.rev (crossingPair T ⟨T.length - 1 - kU.1, by omega⟩).2 = p :=
    (Prod.mk.inj hcpU).1
  have hrq : Fin.rev (crossingPair T ⟨T.length - 1 - kU.1, by omega⟩).1 = q :=
    (Prod.mk.inj hcpU).2
  have hcpT : crossingPair T ⟨T.length - 1 - kU.1, by omega⟩ = (Fin.rev q, Fin.rev p) := by
    refine Prod.ext ?_ ?_
    · have h := congrArg Fin.rev hrq; simpa using h
    · have h := congrArg Fin.rev hrp; simpa using h
  have hfcT : firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq) =
      ⟨T.length - 1 - kU.1, by omega⟩ :=
    (firstCrossing_eq_iff hT _ _ (Fin.rev_lt_rev.mpr hpq) _).mpr hcpT
  simp only [loopConjSecondSig, loopFirstSig]
  have hidx : (⟨S.length + (T.length - 1 - kU.1), by
      simp only [List.length_append]; omega⟩ : Fin (S ++ T).length) =
      ⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)).1,
        by simp⟩ := by
    ext; simp [hfcT]
  rw [hidx, h0, neg_neg_sign]

/-- Inverse map extending a signature `τ` on `S` to the unique unlinked loop signature on
`S ++ T`. -/
noncomputable def unlinkedLoopSigInvFun {n : ℕ}
    {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (τ : Fin S.length → Sign)
    (idx : Fin (S ++ T).length) : Sign :=
  if h : idx.1 < S.length then
    τ ⟨idx.1, h⟩
  else
    let kT : Fin T.length := ⟨idx.1 - S.length, by
      have hk := idx.2; simp only [List.length_append] at hk; omega⟩;
    -(τ (firstCrossing hS (Fin.rev (crossingPair T kT).2) (Fin.rev (crossingPair T kT).1)
      (Fin.rev_lt_rev.mpr (crossingPair_lt T kT))))

/-- Bijection between pairwise-unlinked signatures on `S ++ T` and unrestricted signatures
on `S`. -/
noncomputable def unlinkedLoopSigEquiv {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T) :
    {σ : Fin (S ++ T).length → Sign // IsUnlinked (sortingLoopBraid S hS T hT σ)} ≃
      (Fin S.length → Sign) where
  toFun σ := loopFirstSig σ.1
  invFun τ :=
    ⟨unlinkedLoopSigInvFun hS T τ, by
      intro p q hpq
      rw [linkingNumber_sortingLoopBraid_eq_zero_iff]
      set kT := firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)
      have hnot : ¬ (S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p)
          (Fin.rev_lt_rev.mpr hpq)).1 < S.length) := by omega
      have hltS : (firstCrossing hS p q hpq).1 < S.length := (firstCrossing hS p q hpq).2
      dsimp only [unlinkedLoopSigInvFun]
      simp only [hnot, hltS, ↓reduceDIte]
      have hkT_eq : (⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p)
          (Fin.rev_lt_rev.mpr hpq)).1 - S.length, by omega⟩ : Fin T.length) = kT := by
        ext; dsimp only [kT]; omega
      have hcp : crossingPair T kT = (Fin.rev q, Fin.rev p) :=
        crossingPair_firstCrossing hT _ _ (Fin.rev_lt_rev.mpr hpq)
      congr 2
      refine (firstCrossing_eq_iff hS _ _ _ _).mpr ?_
      rw [hkT_eq, hcp, Fin.rev_rev, Fin.rev_rev]
      exact crossingPair_firstCrossing hS p q hpq⟩
  left_inv σ := by
    rcases σ with ⟨σ, hunl⟩
    ext idx
    dsimp only [loopFirstSig, unlinkedLoopSigInvFun]
    split_ifs with h
    · rfl
    · set kT : Fin T.length := ⟨idx.1 - S.length, by
        have hk := idx.2; simp only [List.length_append] at hk; omega⟩
      have hlt_pq : Fin.rev (crossingPair T kT).2 < Fin.rev (crossingPair T kT).1 :=
        Fin.rev_lt_rev.mpr (crossingPair_lt T kT)
      have h0 := (linkingNumber_sortingLoopBraid_eq_zero_iff S hS T hT σ
        (Fin.rev (crossingPair T kT).2) (Fin.rev (crossingPair T kT).1) hlt_pq).mp
        (hunl _ _ hlt_pq)
      have hfcT : firstCrossing hT (Fin.rev (Fin.rev (crossingPair T kT).1))
          (Fin.rev (Fin.rev (crossingPair T kT).2)) (Fin.rev_lt_rev.mpr hlt_pq) = kT := by
        refine (firstCrossing_eq_iff hT _ _ _ kT).mpr ?_
        simp only [Fin.rev_rev, Prod.mk.eta]
      have hidx : (⟨S.length + (firstCrossing hT (Fin.rev (Fin.rev (crossingPair T kT).1))
          (Fin.rev (Fin.rev (crossingPair T kT).2)) (Fin.rev_lt_rev.mpr hlt_pq)).1,
          by simp⟩ : Fin (S ++ T).length) = idx := by
        ext
        simp only [hfcT, kT]
        omega
      rw [hidx] at h0
      exact h0.symm
  right_inv τ := by
    funext k
    simp [loopFirstSig, unlinkedLoopSigInvFun, k.2]

private lemma prod_finRange_three {M : Type*} [Monoid M] {m : ℕ}
    (f : Fin m → M) (k₁ k₂ k₃ : Fin m) (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (h_other : ∀ k : Fin m, k ≠ k₁ → k ≠ k₂ → k ≠ k₃ → f k = 1) :
    ((List.finRange m).map f).prod = f k₁ * f k₂ * f k₃ := by
  have haux : ∀ (l : List (Fin m)), l.Nodup → l.Pairwise (· < ·) →
      (∀ k ∈ l, k ≠ k₁ → k ≠ k₂ → k ≠ k₃ → f k = 1) →
      (k₁ ∈ l) → (k₂ ∈ l) → (k₃ ∈ l) →
      (l.map f).prod = f k₁ * f k₂ * f k₃ := by
    intro l hnd hp hoth hk1 hk2 hk3
    induction l with
    | nil => simp at hk1
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hp
      simp only [List.mem_cons] at hk1 hk2 hk3
      by_cases ha1 : a = k₁
      · subst ha1
        have hk2_t : k₂ ∈ t := hk2.resolve_left (ne_of_gt h12)
        have hk3_t : k₃ ∈ t := hk3.resolve_left (ne_of_gt (h12.trans h23))
        have haux2 : ∀ (l' : List (Fin m)), l'.Nodup → l'.Pairwise (· < ·) →
            (∀ k ∈ l', k ≠ k₂ → k ≠ k₃ → f k = 1) →
            k₂ ∈ l' → k₃ ∈ l' → (l'.map f).prod = f k₂ * f k₃ := by
          intro l' hnd' hp' hoth' hk2' hk3'
          induction l' with
          | nil => simp at hk2'
          | cons b s ih' =>
            simp only [List.map_cons, List.prod_cons]
            rw [List.nodup_cons] at hnd'
            rw [List.pairwise_cons] at hp'
            simp only [List.mem_cons] at hk2' hk3'
            by_cases hb2 : b = k₂
            · subst hb2
              have hk3_s : k₃ ∈ s := hk3'.resolve_left (ne_of_gt h23)
              have haux3 : ∀ (l'' : List (Fin m)), l''.Pairwise (· < ·) →
                  (∀ k ∈ l'', k ≠ k₃ → f k = 1) → k₃ ∈ l'' → (l''.map f).prod = f k₃ := by
                intro l'' hp'' hoth'' hk3''
                induction l'' with
                | nil => simp at hk3''
                | cons c r ih'' =>
                  simp only [List.map_cons, List.prod_cons]
                  rw [List.pairwise_cons] at hp''
                  simp only [List.mem_cons] at hk3''
                  by_cases hc3 : c = k₃
                  · subst hc3
                    have hr1 : (r.map f).prod = 1 := by
                      apply List.prod_eq_one
                      intro y hy
                      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                      exact hoth'' z (List.mem_cons_of_mem _ hz) (ne_of_gt (hp''.1 z hz))
                    rw [hr1, mul_one]
                  · rw [hoth'' c List.mem_cons_self hc3, one_mul]
                    exact ih'' hp''.2 (fun z hz hne ↦ hoth'' z (List.mem_cons_of_mem _ hz) hne)
                      (hk3''.resolve_left (Ne.symm hc3))
              rw [haux3 s hp'.2 (fun z hz hne ↦ hoth' z (List.mem_cons_of_mem _ hz)
                (ne_of_gt (hp'.1 z hz)) hne) hk3_s]
            · rw [hoth' b List.mem_cons_self hb2
                (fun h ↦ absurd (h ▸ hp'.1 k₂ (hk2'.resolve_left (Ne.symm hb2))) (lt_asymm h23)),
                one_mul]
              exact ih' hnd'.2 hp'.2
                (fun z hz h2 h3 ↦ hoth' z (List.mem_cons_of_mem _ hz) h2 h3)
                (hk2'.resolve_left (Ne.symm hb2))
                (hk3'.resolve_left (fun h ↦
                  absurd (h ▸ hp'.1 k₂ (hk2'.resolve_left (Ne.symm hb2))) (lt_asymm h23)))
        rw [haux2 t hnd.2 hp.2
          (fun z hz h2 h3 ↦ hoth z (List.mem_cons_of_mem _ hz) (ne_of_gt (hp.1 z hz)) h2 h3)
          hk2_t hk3_t, mul_assoc]
      · have hk1_t : k₁ ∈ t := hk1.resolve_left (Ne.symm ha1)
        have ha2 : a ≠ k₂ := fun h ↦ absurd (h ▸ hp.1 k₁ hk1_t) (lt_asymm h12)
        have ha3 : a ≠ k₃ := fun h ↦ absurd (h ▸ hp.1 k₁ hk1_t) (lt_asymm (h12.trans h23))
        rw [hoth a List.mem_cons_self ha1 ha2 ha3, one_mul]
        exact ih hnd.2 hp.2 (fun z hz h1 h2 h3 ↦ hoth z (List.mem_cons_of_mem _ hz) h1 h2 h3)
          hk1_t (hk2.resolve_left (Ne.symm ha2)) (hk3.resolve_left (Ne.symm ha3))
  exact haux (List.finRange m) (List.nodup_finRange m) (List.pairwise_lt_finRange m)
    (fun k _ ↦ h_other k) (List.mem_finRange k₁) (List.mem_finRange k₂) (List.mem_finRange k₃)

private lemma inv_lt_iff_firstCrossing_lt' {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (p q : Fin n) (hpq : p < q) (m : ℕ) (hm : m ≤ S.length) :
    ((config S m)⁻¹ q < (config S m)⁻¹ p) ↔ (firstCrossing hS p q hpq).1 < m := by
  induction m with
  | zero => simp [hpq.asymm]
  | succ m ih =>
    have hm' : m < S.length := hm
    have hstep : (config S (m + 1))⁻¹ = transposition S[m] * (config S m)⁻¹ := by
      rw [config_succ S ⟨m, hm'⟩, mul_inv_rev, transposition_inv]; rfl
    rw [hstep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    set a := (config S m)⁻¹ p
    set b := (config S m)⁻¹ q
    have hab_ne : a ≠ b := fun h ↦ absurd ((config S m).symm.injective h) (ne_of_lt hpq)
    by_cases hfc : m = (firstCrossing hS p q hpq).1
    · have hcp := crossingPair_firstCrossing hS p q hpq
      rw [crossingPair_eq_of_isSortingNetwork hS] at hcp
      rcases Prod.mk.inj hcp with ⟨hp_eq, hq_eq⟩
      have hfc' : (firstCrossing hS p q hpq).1 = m := hfc.symm
      simp only [Fin.getElem_fin, hfc'] at hp_eq hq_eq
      have ha_eq : a = strand S[m] := (Equiv.symm_apply_eq _).mpr hp_eq.symm
      have hb_eq : b = strandSucc S[m] := (Equiv.symm_apply_eq _).mpr hq_eq.symm
      rw [ha_eq, hb_eq, transposition_apply_strand, transposition_apply_strandSucc, hfc']
      refine ⟨fun _ ↦ Nat.lt_succ_self m, fun _ ↦ ?_⟩
      rw [Fin.lt_def, val_strand, val_strandSucc]; omega
    · have hnot_pair : ¬ ({a, b} : Set (Fin n)) = {strand S[m], strandSucc S[m]} := by
        intro hset
        have hcp_eq : crossingPair S ⟨m, hm'⟩ = (p, q) := by
          rw [crossingPair_eq_iff S ⟨m, hm'⟩ hpq]
          have h1 : config S m '' ({a, b} : Set (Fin n)) =
              config S m '' {strand S[m], strandSucc S[m]} := congrArg (config S m '' ·) hset
          simp only [Set.image_insert_eq, Set.image_singleton, a, b] at h1
          have ha_inv : config S m ((config S m)⁻¹ p) = p := (config S m).apply_symm_apply p
          have hb_inv : config S m ((config S m)⁻¹ q) = q := (config S m).apply_symm_apply q
          rw [ha_inv, hb_inv] at h1
          exact h1.symm
        exact hfc (congrArg Fin.val ((firstCrossing_eq_iff hS p q hpq ⟨m, hm'⟩).mpr hcp_eq)).symm
      have horder : transposition S[m] b < transposition S[m] a ↔ b < a := by
        simp only [transposition_eq_swap]
        by_cases ha1 : a = strand S[m]
        · have hb1 : b ≠ strandSucc S[m] := fun h ↦ hnot_pair (by rw [ha1, h])
          have hb2 : b ≠ strand S[m] := by rw [← ha1]; exact hab_ne.symm
          rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb2 hb1]
          have v1 : b.1 ≠ (strandSucc S[m]).1 := fun h ↦ hb1 (Fin.ext h)
          have v2 : b.1 ≠ (strand S[m]).1 := fun h ↦ hb2 (Fin.ext h)
          simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
        · by_cases ha2 : a = strandSucc S[m]
          · have hb1 : b ≠ strand S[m] := fun h ↦ hnot_pair (by rw [ha2, h, Set.pair_comm])
            have hb2 : b ≠ strandSucc S[m] := by rw [← ha2]; exact hab_ne.symm
            rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
            have v1 : b.1 ≠ (strand S[m]).1 := fun h ↦ hb1 (Fin.ext h)
            have v2 : b.1 ≠ (strandSucc S[m]).1 := fun h ↦ hb2 (Fin.ext h)
            simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
          · by_cases hb1 : b = strand S[m]
            · rw [hb1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              have v1 : a.1 ≠ (strand S[m]).1 := fun h ↦ ha1 (Fin.ext h)
              have v2 : a.1 ≠ (strandSucc S[m]).1 := fun h ↦ ha2 (Fin.ext h)
              simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
            · by_cases hb2 : b = strandSucc S[m]
              · rw [hb2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
                have v1 : a.1 ≠ (strand S[m]).1 := fun h ↦ ha1 (Fin.ext h)
                have v2 : a.1 ≠ (strandSucc S[m]).1 := fun h ↦ ha2 (Fin.ext h)
                simp only [Fin.lt_def, val_strand, val_strandSucc] at v1 v2 ⊢; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      rw [horder, ih (Nat.le_of_lt hm')]
      omega

private lemma milnorThree_eq_milnorTopInvariant_three' (g : pureSubgroup 3) :
    milnorThree g 0 1 2 (by decide) (by decide) = milnorTopInvariant g := by
  have hemb : tripleOrderEmb (n := 3) 0 1 2 (by decide) (by decide) =
      RelEmbedding.refl (· ≤ ·) := by
    ext x; fin_cases x <;> rfl
  rw [milnorThree_def, milnorInvariant_def, hemb, forgetStrandsHom_refl, MonoidHom.id_apply]

private lemma trackThreeHom_signedBraidWord_sortingNetwork {n : ℕ}
    {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (τ : Fin S.length → Sign) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    let hik := hij.trans hjk
    let s_ij := τ (firstCrossing hS i j hij)
    let s_ik := τ (firstCrossing hS i k hik)
    let s_jk := τ (firstCrossing hS j k hjk)
    (trackThreeHom (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk) (signedBraidWord S τ)).val 1 =
      if firstCrossing hS i j hij < firstCrossing hS i k hik then
        sigma (n := 3) (0 : Fin 2) ^ s_ij.toInt *
          sigma (n := 3) (1 : Fin 2) ^ s_ik.toInt *
          sigma (n := 3) (0 : Fin 2) ^ s_jk.toInt
      else
        sigma (n := 3) (1 : Fin 2) ^ s_jk.toInt *
          sigma (n := 3) (0 : Fin 2) ^ s_ik.toInt *
          sigma (n := 3) (1 : Fin 2) ^ s_ij.toInt := by
  intro hik s_ij s_ik s_jk
  rw [trackThreeHom_signedBraidWord hij hjk]
  let k_ij := firstCrossing hS i j hij
  let k_ik := firstCrossing hS i k hik
  let k_jk := firstCrossing hS j k hjk
  have hstep_S : ∀ m : Fin S.length,
      stepVal3 i j k (config S m.1) S[m] =
        if m = k_ij then
          if (config S m.1)⁻¹ k < strand S[m] then sigma (1 : Fin 2) else sigma (0 : Fin 2)
        else if m = k_ik then
          if (config S m.1)⁻¹ j < strand S[m] then sigma (1 : Fin 2) else sigma (0 : Fin 2)
        else if m = k_jk then
          if (config S m.1)⁻¹ i < strand S[m] then sigma (1 : Fin 2) else sigma (0 : Fin 2)
        else 1 := by
    intro m
    have hcp := crossingPair_eq_of_isSortingNetwork hS m
    have hlt := config_strand_lt_config_strandSucc hS m
    rw [stepVal3_def]
    dsimp only
    simp only [Fin.getElem_fin] at hcp hlt ⊢
    by_cases hm1 : m = k_ij
    · subst hm1
      have hcp1 := crossingPair_firstCrossing hS i j hij
      rw [hcp] at hcp1
      rcases Prod.mk.inj hcp1 with ⟨hu, hv⟩
      simp [hu, hv]
    · have hne1 : ¬ (config S m.1 (strand S[m.1]) = i ∧ config S m.1 (strandSucc S[m.1]) = j ∨
          config S m.1 (strand S[m.1]) = j ∧ config S m.1 (strandSucc S[m.1]) = i) := by
        rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact hm1 ((firstCrossing_eq_iff hS i j hij m).mpr (by rw [hcp, hu, hv])).symm
        · omega
      by_cases hm2 : m = k_ik
      · subst hm2
        have hcp2 := crossingPair_firstCrossing hS i k hik
        rw [hcp] at hcp2
        rcases Prod.mk.inj hcp2 with ⟨hu, hv⟩
        simp [hm1, hu, hv, hij.ne, hik.ne, hjk.ne.symm]
      · have hne2 : ¬ (config S m.1 (strand S[m.1]) = i ∧ config S m.1 (strandSucc S[m.1]) = k ∨
            config S m.1 (strand S[m.1]) = k ∧ config S m.1 (strandSucc S[m.1]) = i) := by
          rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact hm2 ((firstCrossing_eq_iff hS i k hik m).mpr (by rw [hcp, hu, hv])).symm
          · omega
        by_cases hm3 : m = k_jk
        · subst hm3
          have hcp3 := crossingPair_firstCrossing hS j k hjk
          rw [hcp] at hcp3
          rcases Prod.mk.inj hcp3 with ⟨hu, hv⟩
          simp [hm1, hm2, hu, hv, hij.ne.symm, hik.ne.symm, hjk.ne]
        · have hne3 : ¬ (config S m.1 (strand S[m.1]) = j ∧ config S m.1 (strandSucc S[m.1]) = k ∨
              config S m.1 (strand S[m.1]) = k ∧ config S m.1 (strandSucc S[m.1]) = j) := by
            rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
            · exact hm3 ((firstCrossing_eq_iff hS j k hjk m).mpr (by rw [hcp, hu, hv])).symm
            · omega
          simp only [hm1, hm2, hm3, hne1, hne2, hne3, ↓reduceIte]
  have hdistinct : k_ij ≠ k_ik ∧ k_ij ≠ k_jk ∧ k_ik ≠ k_jk := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrArg (crossingPair S) h; simp [k_ij, k_ik, hjk.ne] at this
    · intro h; have := congrArg (crossingPair S) h; simp [k_ij, k_jk, hij.ne] at this
    · intro h; have := congrArg (crossingPair S) h; simp [k_ik, k_jk, hij.ne] at this
  have hcp_ij : (config S k_ij.1)⁻¹ i = strand S[k_ij.1] := by
    have h1 := crossingPair_firstCrossing hS i j hij
    rw [crossingPair_eq_of_isSortingNetwork hS] at h1
    exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).1.symm
  have hcp_ik : (config S k_ik.1)⁻¹ i = strand S[k_ik.1] := by
    have h1 := crossingPair_firstCrossing hS i k hik
    rw [crossingPair_eq_of_isSortingNetwork hS] at h1
    exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).1.symm
  have hcp_jk : (config S k_jk.1)⁻¹ j = strand S[k_jk.1] := by
    have h1 := crossingPair_firstCrossing hS j k hjk
    rw [crossingPair_eq_of_isSortingNetwork hS] at h1
    exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).1.symm
  have h_ij_k : ((config S k_ij.1)⁻¹ k < strand S[k_ij.1]) ↔ k_ik < k_ij := by
    rw [← hcp_ij]; exact inv_lt_iff_firstCrossing_lt' hS i k hik k_ij.1 (Nat.le_of_lt k_ij.2)
  have h_ik_j : ((config S k_ik.1)⁻¹ j < strand S[k_ik.1]) ↔ k_ij < k_ik := by
    rw [← hcp_ik]; exact inv_lt_iff_firstCrossing_lt' hS i j hij k_ik.1 (Nat.le_of_lt k_ik.2)
  have h_jk_i : ((config S k_jk.1)⁻¹ i < strand S[k_jk.1]) ↔ ¬ (k_ij < k_jk) := by
    have h1 := inv_lt_iff_firstCrossing_lt' hS i j hij k_jk.1 (Nat.le_of_lt k_jk.2)
    rw [hcp_jk] at h1
    have hne_i : (config S k_jk.1)⁻¹ i ≠ strand S[k_jk.1] := by
      rw [← hcp_jk]; exact (config S k_jk.1)⁻¹.injective.ne (ne_of_lt hij)
    exact ⟨fun hlt hk_lt ↦ lt_asymm hlt (h1.mpr hk_lt),
      fun hnot ↦ lt_of_le_of_ne (not_lt.mp (fun hgt ↦ hnot (h1.mp hgt))) hne_i⟩
  by_cases horder12 : k_ij < k_ik
  · have horder23 : k_ik < k_jk := by
      have hj_lt : (config S k_ik.1)⁻¹ j < strand S[k_ik.1] := h_ik_j.mpr horder12
      have hnot_jk : ¬ (k_jk < k_ik) := by
        intro hlt
        have hk_lt_j :=
          (inv_lt_iff_firstCrossing_lt' hS j k hjk k_ik.1 (Nat.le_of_lt k_ik.2)).mpr hlt
        have hk_eq : (config S k_ik.1)⁻¹ k = strandSucc S[k_ik.1] := by
          have h1 := crossingPair_firstCrossing hS i k hik
          rw [crossingPair_eq_of_isSortingNetwork hS] at h1
          exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).2.symm
        rw [hk_eq, Fin.lt_def, val_strandSucc] at hk_lt_j
        rw [Fin.lt_def, val_strand] at hj_lt
        omega
      exact lt_of_le_of_ne (not_lt.mp hnot_jk) hdistinct.2.2
    have hv_ij : stepVal3 i j k (config S k_ij.1) S[k_ij] = sigma (0 : Fin 2) := by
      have hcond : ¬ ((config S k_ij.1)⁻¹ k < strand S[k_ij.1]) := by
        rw [h_ij_k]; exact not_lt_of_gt horder12
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]; simp only [↓reduceIte, hcond]
    have hv_ik : stepVal3 i j k (config S k_ik.1) S[k_ik] = sigma (1 : Fin 2) := by
      have hcond : (config S k_ik.1)⁻¹ j < strand S[k_ik.1] := h_ik_j.mpr horder12
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]; simp only [hdistinct.1.symm, ↓reduceIte, hcond]
    have hv_jk : stepVal3 i j k (config S k_jk.1) S[k_jk] = sigma (0 : Fin 2) := by
      have hcond : ¬ ((config S k_jk.1)⁻¹ i < strand S[k_jk.1]) := by
        rw [h_jk_i, not_not]; exact horder12.trans horder23
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]; simp only [hdistinct.2.1.symm, hdistinct.2.2.symm, ↓reduceIte, hcond]
    have hprod := prod_finRange_three
      (fun m : Fin S.length ↦ (stepVal3 i j k (config S m.1) S[m]) ^ (τ m).toInt)
      k_ij k_ik k_jk horder12 horder23
      (fun m hm1 hm2 hm3 ↦ by
        simp only [Fin.getElem_fin] at hstep_S ⊢
        simp only [hstep_S, hm1, hm2, hm3, ↓reduceIte, one_zpow])
    rw [hprod, hv_ij, hv_ik, hv_jk]
    simp [s_ij, s_ik, s_jk, k_ij, k_ik, k_jk, horder12]
  · have horder21 : k_ik < k_ij := lt_of_le_of_ne (not_lt.mp horder12) hdistinct.1.symm
    have horder32 : k_jk < k_ik := by
      have hnot_j : ¬ ((config S k_ik.1)⁻¹ j < strand S[k_ik.1]) := by
        rw [h_ik_j]; exact horder12
      have hk_eq : (config S k_ik.1)⁻¹ k = strandSucc S[k_ik.1] := by
        have h1 := crossingPair_firstCrossing hS i k hik
        rw [crossingPair_eq_of_isSortingNetwork hS] at h1
        exact (Equiv.symm_apply_eq _).mpr (Prod.mk.inj h1).2.symm
      have hj_ne_s : (config S k_ik.1)⁻¹ j ≠ strand S[k_ik.1] :=
        fun h ↦ ne_of_gt hij ((config S k_ik.1)⁻¹.injective (h.trans hcp_ik.symm))
      have hj_ne_ss : (config S k_ik.1)⁻¹ j ≠ strandSucc S[k_ik.1] :=
        fun h ↦ ne_of_lt hjk ((config S k_ik.1)⁻¹.injective (h.trans hk_eq.symm))
      have hk_lt_j : (config S k_ik.1)⁻¹ k < (config S k_ik.1)⁻¹ j := by
        rw [hk_eq]
        have h1 : ((config S k_ik.1)⁻¹ j).1 ≠ (strand S[k_ik.1]).1 :=
          fun h ↦ hj_ne_s (Fin.ext h)
        have h2 : ((config S k_ik.1)⁻¹ j).1 ≠ (strandSucc S[k_ik.1]).1 :=
          fun h ↦ hj_ne_ss (Fin.ext h)
        simp only [Fin.lt_def, val_strand, val_strandSucc] at hnot_j h1 h2 ⊢
        omega
      exact (inv_lt_iff_firstCrossing_lt' hS j k hjk k_ik.1 (Nat.le_of_lt k_ik.2)).mp hk_lt_j
    have hv_jk : stepVal3 i j k (config S k_jk.1) S[k_jk] = sigma (1 : Fin 2) := by
      have hcond : (config S k_jk.1)⁻¹ i < strand S[k_jk.1] :=
        h_jk_i.mpr (not_lt_of_gt (horder32.trans horder21))
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]; simp only [hdistinct.2.1.symm, hdistinct.2.2.symm, ↓reduceIte, hcond]
    have hv_ik : stepVal3 i j k (config S k_ik.1) S[k_ik] = sigma (0 : Fin 2) := by
      have hcond : ¬ ((config S k_ik.1)⁻¹ j < strand S[k_ik.1]) := by
        rw [h_ik_j]; exact horder12
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]; simp only [hdistinct.1.symm, ↓reduceIte, hcond]
    have hv_ij : stepVal3 i j k (config S k_ij.1) S[k_ij] = sigma (1 : Fin 2) := by
      have hcond : (config S k_ij.1)⁻¹ k < strand S[k_ij.1] := h_ij_k.mpr horder21
      simp only [Fin.getElem_fin] at hstep_S ⊢
      rw [hstep_S]; simp only [↓reduceIte, hcond]
    have hprod := prod_finRange_three
      (fun m : Fin S.length ↦ (stepVal3 i j k (config S m.1) S[m]) ^ (τ m).toInt)
      k_jk k_ik k_ij horder32 horder21
      (fun m hm1 hm2 hm3 ↦ by
        simp only [Fin.getElem_fin] at hstep_S ⊢
        simp only [hstep_S, hm1, hm2, hm3, ↓reduceIte, one_zpow])
    rw [hprod, hv_jk, hv_ik, hv_ij]
    simp [s_ij, s_ik, s_jk, k_ij, k_ik, k_jk, horder12]

/-- **Exact `μ_3` formula for any pairwise-unlinked sorting loop braid (Sections 4.2–4.3)**:
for `g = sortingLoopBraid S hS T hT σ` with `IsUnlinked g` and any `i < j < k`:
- if `(i, j, k) ∉ diffTriples hS (isSortingNetwork_conjugateNetwork hT)` (Type II), then
  `milnorThree g i j k hij hjk = 0`;
- if `(i, j, k) ∈ diffTriples hS (isSortingNetwork_conjugateNetwork hT)` (Type I), then
  `milnorThree g i j k hij hjk` equals `-1` (when `(i, j)` precedes `(i, k)` in `S`) or `+1`
  (otherwise) when `(s_{ij}, s_{ik}, s_{jk})` alternates, and `0` when non-alternating. -/
theorem milnorThree_sortingLoopBraid_of_isUnlinked {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ))
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    let hik := hij.trans hjk
    let s_ij := loopFirstSig σ (firstCrossing hS i j hij)
    let s_ik := loopFirstSig σ (firstCrossing hS i k hik)
    let s_jk := loopFirstSig σ (firstCrossing hS j k hjk)
    milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk =
      if ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∈ diffTriples hS (isSortingNetwork_conjugateNetwork hT) then
        if (s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
          (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg) then
          if firstCrossing hS i j hij < firstCrossing hS i k hik then -1 else 1
        else 0
      else 0 := by
  intro hik s_ij s_ik s_jk
  set U := conjugateNetwork T
  have hU : IsSortingNetwork n U := isSortingNetwork_conjugateNetwork hT
  set σS := loopFirstSig σ
  set σU := loopConjSecondSig σ
  have hfg : (forgetStrandsHom (tripleOrderEmb i j k hij hjk)
      (sortingLoopBraid S hS T hT σ) : BraidGroup 3) =
      (trackThreeHom (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
        (signedBraidWord S σS)).val 1 *
      ((trackThreeHom (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
        (signedBraidWord U σU)).val 1)⁻¹ := by
    rw [forgetStrandsHom_tripleOrderEmb_eq_trackThreeHom,
      coe_sortingLoopBraid_eq_mul_inv S hS T hT σ, map_mul]
    set f := trackThreeHom (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
    have hpS : (f (signedBraidWord S σS)).perm = Fin.revPerm := by
      rw [trackThreeHom_perm, permHom_signedBraidWord, hS.2]
    have hpU : (f (signedBraidWord U σU)).perm = Fin.revPerm := by
      rw [trackThreeHom_perm, permHom_signedBraidWord, hU.2]
    have hmul_inv : (f (signedBraidWord U σU) * f (signedBraidWord U σU)⁻¹).val 1 = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    change (f (signedBraidWord S σS)).val 1 *
      (f (signedBraidWord U σU)⁻¹).val (1 * (f (signedBraidWord S σS)).perm) = _
    change (f (signedBraidWord U σU)).val 1 *
      (f (signedBraidWord U σU)⁻¹).val (1 * (f (signedBraidWord U σU)).perm) = 1 at hmul_inv
    rw [one_mul, hpS]
    rw [one_mul, hpU] at hmul_inv
    rw [inv_eq_of_mul_eq_one_right hmul_inv]
  have hwS := trackThreeHom_signedBraidWord_sortingNetwork hS σS i j k hij hjk
  have hwU := trackThreeHom_signedBraidWord_sortingNetwork hU σU i j k hij hjk
  dsimp only at hwS hwU
  rw [hwS, hwU] at hfg
  dsimp only [σU, σS, hU] at hfg
  rw [loopConjSecondSig_firstCrossing_eq_of_isUnlinked hunl i j hij,
    loopConjSecondSig_firstCrossing_eq_of_isUnlinked hunl i k hik,
    loopConjSecondSig_firstCrossing_eq_of_isUnlinked hunl j k hjk] at hfg
  have hasb_eq : ∀ (a b c : Sign),
      (sigma (n := 3) (0 : Fin 2) ^ a.toInt *
        sigma (n := 3) (1 : Fin 2) ^ b.toInt *
        sigma (n := 3) (0 : Fin 2) ^ c.toInt) *
      (sigma (n := 3) (1 : Fin 2) ^ c.toInt *
        sigma (n := 3) (0 : Fin 2) ^ b.toInt *
        sigma (n := 3) (1 : Fin 2) ^ a.toInt)⁻¹ =
      asbWord (n := 3) net121 ![a, b, c] := by
    intro a b c
    have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
    have hfin3 : List.finRange (List.map Fin.rev ([0, 1, 0] : List (Fin 2))).length =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
    simp only [asbWord_def, net121_def, signedBraidWord_def, List.length_cons, List.length_nil,
      List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Sign.toInt_neg_sign, zpow_neg, hrev0, hrev1,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
      Fin.val_two, List.getElem_cons_succ, List.getElem_cons_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hfin3]
    simp [mul_inv_rev, mul_assoc]
  have halt_iff : (![s_ij, s_ik, s_jk] = ![Sign.pos, Sign.neg, Sign.pos] ∨
      ![s_ij, s_ik, s_jk] = ![Sign.neg, Sign.pos, Sign.neg]) ↔
      ((s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
        (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)) := by
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      · exact Or.inr ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; ext x; fin_cases x <;> simp [h1, h2, h3]
      · right; ext x; fin_cases x <;> simp [h1, h2, h3]
  by_cases hS_lt : firstCrossing hS i j hij < firstCrossing hS i k hik <;>
    by_cases hU_lt : firstCrossing hU i j hij < firstCrossing hU i k hik
  · have hmem : ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∉ diffTriples hS hU := by
      rw [mem_diffTriples_iff]; simp [hS_lt, hU_lt]
    simp only [hS_lt, hU_lt, ↓reduceIte, mul_inv_cancel] at hfg
    have h1 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
        (sortingLoopBraid S hS T hT σ) = 1 := Subtype.ext hfg
    simp only [hmem, ↓reduceIte]
    rw [milnorThree_def, milnorInvariant_def, h1,
      ← milnorThree_eq_milnorTopInvariant_three', milnorThree_one]
  · have hmem : ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∈ diffTriples hS hU := by
      rw [mem_diffTriples_iff]; simp [hS_lt, hU_lt]
    simp only [hS_lt, hU_lt, ↓reduceIte] at hfg
    rw [hasb_eq s_ij s_ik s_jk] at hfg
    have hsub : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
        (sortingLoopBraid S hS T hT σ) =
        ⟨asbWord (n := 3) net121 ![s_ij, s_ik, s_jk], by
          rw [← hfg]; exact (forgetStrandsHom _ _).2⟩ := Subtype.ext hfg
    have hnet3 := milnorThree_asbWord_net121 ![s_ij, s_ik, s_jk]
    simp only [hmem, hS_lt, ↓reduceIte]
    rw [milnorThree_def, milnorInvariant_def, hsub,
      ← milnorThree_eq_milnorTopInvariant_three', hnet3]
    simp only [halt_iff]
  · have hmem : ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∈ diffTriples hS hU := by
      rw [mem_diffTriples_iff]; simp [hS_lt, hU_lt]
    simp only [hS_lt, hU_lt, ↓reduceIte] at hfg
    have hmem_pure : asbWord (n := 3) net121 ![s_ij, s_ik, s_jk] ∈ pureSubgroup 3 :=
      (asbPureBraid (n := 3) net121 isSortingNetwork_net121 ![s_ij, s_ik, s_jk]).2
    let p3 : pureSubgroup 3 := ⟨asbWord (n := 3) net121 ![s_ij, s_ik, s_jk], hmem_pure⟩
    have hfg' : (forgetStrandsHom (tripleOrderEmb i j k hij hjk)
        (sortingLoopBraid S hS T hT σ) : BraidGroup 3) = (p3⁻¹ : pureSubgroup 3) := by
      rw [hfg, Subgroup.coe_inv]
      change _ = (asbWord (n := 3) net121 ![s_ij, s_ik, s_jk])⁻¹
      rw [← hasb_eq s_ij s_ik s_jk]
      dsimp only [s_ij, s_ik, s_jk, hik]
      group
    have hsub : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
        (sortingLoopBraid S hS T hT σ) = p3⁻¹ := Subtype.ext hfg'
    have hunl3 : IsUnlinked p3 :=
      isUnlinked_asbPureBraid (n := 3) net121 isSortingNetwork_net121 ![s_ij, s_ik, s_jk]
    have hmul3 := milnorThree_mul_of_isUnlinked hunl3 hunl3.inv
    rw [mul_inv_cancel, milnorThree_one] at hmul3
    have hnet3 := milnorThree_asbWord_net121 ![s_ij, s_ik, s_jk]
    change milnorThree p3 0 1 2 _ _ = _ at hnet3
    simp only [hmem, hS_lt, ↓reduceIte]
    rw [milnorThree_def, milnorInvariant_def, hsub,
      ← milnorThree_eq_milnorTopInvariant_three']
    rw [hnet3] at hmul3
    simp only [halt_iff] at hmul3
    split_ifs at hmul3 ⊢ <;> omega
  · have hmem : ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∉ diffTriples hS hU := by
      rw [mem_diffTriples_iff]; simp [hS_lt, hU_lt]
    simp only [hS_lt, hU_lt, ↓reduceIte, mul_inv_cancel] at hfg
    have h1 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
        (sortingLoopBraid S hS T hT σ) = 1 := Subtype.ext hfg
    simp only [hmem, ↓reduceIte]
    rw [milnorThree_def, milnorInvariant_def, h1,
      ← milnorThree_eq_milnorTopInvariant_three', milnorThree_one]

/-- Magnitude `|μ_3(g)(i, j, k)|` on any pairwise-unlinked sorting loop braid equals `1` iff
`(i, j, k) ∈ diffTriples hS hT*` and `(s_{ij}, s_{ik}, s_{jk})` alternates, and `0` otherwise. -/
theorem natAbs_milnorThree_sortingLoopBraid_of_isUnlinked {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ))
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    let hik := hij.trans hjk
    let s_ij := loopFirstSig σ (firstCrossing hS i j hij)
    let s_ik := loopFirstSig σ (firstCrossing hS i k hik)
    let s_jk := loopFirstSig σ (firstCrossing hS j k hjk)
    (milnorThree (sortingLoopBraid S hS T hT σ) i j k hij hjk).natAbs =
      if ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∈ diffTriples hS (isSortingNetwork_conjugateNetwork hT) ∧
        ((s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
          (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)) then 1 else 0 := by
  intro hik s_ij s_ik s_jk
  have hm := milnorThree_sortingLoopBraid_of_isUnlinked S hS T hT σ hunl i j k hij hjk
  dsimp only [s_ij, s_ik, s_jk, hik] at hm ⊢
  rw [hm]
  split_ifs with h1 h2 h3 h4 <;> simp_all

/-- Exact L1 Milnor weight `milnorThreeWeight` of any pairwise-unlinked sorting loop braid:
the number of Type-I triples in `diffTriples hS hT*` whose signs in `S` alternate. -/
theorem milnorThreeWeight_sortingLoopBraid_of_isUnlinked {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign)
    (hunl : IsUnlinked (sortingLoopBraid S hS T hT σ)) :
    by
      classical
      exact milnorThreeWeight (sortingLoopBraid S hS T hT σ) =
        ((diffTriples hS (isSortingNetwork_conjugateNetwork hT)).filter fun t ↦
          let s_ij := loopFirstSig σ (firstCrossing hS t.1.1 t.1.2.1 t.2.1)
          let s_ik := loopFirstSig σ (firstCrossing hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2))
          let s_jk := loopFirstSig σ (firstCrossing hS t.1.2.1 t.1.2.2 t.2.2)
          (s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
            (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)).card := by
  classical
  rw [milnorThreeWeight_def]
  set F : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have hbij : ∑ t ∈ F,
      (if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
        (milnorThree (sortingLoopBraid S hS T hT σ) t.1 t.2.1 t.2.2 h.1 h.2).natAbs else 0) =
      ∑ t : OrderedTriple n,
        (milnorThree (sortingLoopBraid S hS T hT σ) t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2).natAbs := by
    refine Finset.sum_bij (fun t ht ↦ ⟨t, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      exact congrArg Subtype.val heq
    · intro ⟨t, ht⟩ _
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩
    · intro t ht
      have h := (Finset.mem_filter.mp ht).2
      simp [h]
  rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, diffTriples, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hn := natAbs_milnorThree_sortingLoopBraid_of_isUnlinked S hS T hT σ hunl
    t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
  dsimp only at hn
  rw [hn]
  by_cases hm : t ∈ diffTriples hS (isSortingNetwork_conjugateNetwork hT)
  · have hm' : decide (firstCrossing hS t.1.1 t.1.2.1 t.2.1 <
        firstCrossing hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) ≠
      decide (firstCrossing (isSortingNetwork_conjugateNetwork hT) t.1.1 t.1.2.1 t.2.1 <
        firstCrossing (isSortingNetwork_conjugateNetwork hT) t.1.1 t.1.2.2
          (t.2.1.trans t.2.2)) := by
      simpa [diffTriples] using hm
    simp [hm, hm']
  · have hm' : ¬ (decide (firstCrossing hS t.1.1 t.1.2.1 t.2.1 <
        firstCrossing hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2)) ≠
      decide (firstCrossing (isSortingNetwork_conjugateNetwork hT) t.1.1 t.1.2.1 t.2.1 <
        firstCrossing (isSortingNetwork_conjugateNetwork hT) t.1.1 t.1.2.2
          (t.2.1.trans t.2.2))) := by
      simpa [diffTriples] using hm
    simp [hm, hm']

/-- Every dynamic sorting braid `dsbPureBraid S hS σ` is the sorting loop braid on `S ++ S` with
first-half signature `σ` and second-half signature `-σ`. -/
theorem dsbPureBraid_eq_sortingLoopBraid {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) :
    dsbPureBraid S hS σ =
      sortingLoopBraid S hS S hS (fun k ↦
        if h : k.1 < S.length then σ ⟨k.1, h⟩
        else -(σ ⟨k.1 - S.length, by
          have hk := k.2; simp only [List.length_append] at hk; omega⟩)) :=
  rfl

/-- Magnitude `|μ_3(D(S, σ))(i, j, k)|` for any pairwise-unlinked dynamic sorting braid. -/
theorem natAbs_milnorThree_dsbPureBraid_of_isUnlinked {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign)
    (hunl : IsUnlinked (dsbPureBraid S hS σ))
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    let hik := hij.trans hjk
    let s_ij := σ (firstCrossing hS i j hij)
    let s_ik := σ (firstCrossing hS i k hik)
    let s_jk := σ (firstCrossing hS j k hjk)
    (milnorThree (dsbPureBraid S hS σ) i j k hij hjk).natAbs =
      if ⟨(i, j, k), ⟨hij, hjk⟩⟩ ∈ diffTriples hS (isSortingNetwork_conjugateNetwork hS) ∧
        ((s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
          (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)) then 1 else 0 := by
  intro hik s_ij s_ik s_jk
  rw [dsbPureBraid_eq_sortingLoopBraid S hS σ] at hunl ⊢
  have hn := natAbs_milnorThree_sortingLoopBraid_of_isUnlinked S hS S hS _ hunl i j k hij hjk
  dsimp only at hn
  rw [hn]
  have hfirst : ∀ m : Fin S.length,
      loopFirstSig (S := S) (T := S) (fun k ↦
        if h : k.1 < S.length then σ ⟨k.1, h⟩
        else -(σ ⟨k.1 - S.length, by
          have hk := k.2; simp only [List.length_append] at hk; omega⟩)) m = σ m := by
    intro m; simp [loopFirstSig, m.2]
  simp only [hfirst, s_ij, s_ik, s_jk]

/-- Exact `milnorThreeWeight` formula for any pairwise-unlinked dynamic sorting braid. -/
theorem milnorThreeWeight_dsbPureBraid_of_isUnlinked {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign)
    (hunl : IsUnlinked (dsbPureBraid S hS σ)) :
    by
      classical
      exact milnorThreeWeight (dsbPureBraid S hS σ) =
        ((diffTriples hS (isSortingNetwork_conjugateNetwork hS)).filter fun t ↦
          let s_ij := σ (firstCrossing hS t.1.1 t.1.2.1 t.2.1)
          let s_ik := σ (firstCrossing hS t.1.1 t.1.2.2 (t.2.1.trans t.2.2))
          let s_jk := σ (firstCrossing hS t.1.2.1 t.1.2.2 t.2.2)
          (s_ij = .pos ∧ s_ik = .neg ∧ s_jk = .pos) ∨
            (s_ij = .neg ∧ s_ik = .pos ∧ s_jk = .neg)).card := by
  classical
  rw [dsbPureBraid_eq_sortingLoopBraid S hS σ] at hunl ⊢
  rw [milnorThreeWeight_sortingLoopBraid_of_isUnlinked S hS S hS _ hunl]
  congr 1
  ext t
  have hfirst : ∀ m : Fin S.length,
      loopFirstSig (S := S) (T := S) (fun k ↦
        if h : k.1 < S.length then σ ⟨k.1, h⟩
        else -(σ ⟨k.1 - S.length, by
          have hk := k.2; simp only [List.length_append] at hk; omega⟩)) m = σ m := by
    intro m; simp [loopFirstSig, m.2]
  simp only [hfirst]

/-- **Exact Nontrivial Unlinked Sorting-Loop Count at `T = S.map Fin.rev` (Sections 4.3 & 5.1)**:
for `T = S.map Fin.rev`, unlinked sorting loop braids on `S ++ S.map Fin.rev` coincide with
algebraic sorting braids `asbPureBraid S hS τ`, so out of the `2 ^ (n.choose 2)` unlinked
signatures, **exactly `2 ^ (n.choose 2) - n.factorial`** are nontrivial (both for `g ≠ 1` and
for `milnorThreeWeight g ≠ 0`). -/
theorem card_unlinked_nontrivial_map_rev {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S) :
    (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) (isSortingNetwork_map_rev hS) σ) ∧
        sortingLoopBraid S hS (S.map Fin.rev) (isSortingNetwork_map_rev hS) σ ≠ 1).card =
      2 ^ (n.choose 2) - n.factorial ∧
    (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) (isSortingNetwork_map_rev hS) σ) ∧
        milnorThreeWeight
          (sortingLoopBraid S hS (S.map Fin.rev) (isSortingNetwork_map_rev hS) σ) ≠ 0).card =
      2 ^ (n.choose 2) - n.factorial := by
  let hT := isSortingNetwork_map_rev hS
  have hloop_eq_asb : ∀ σ : Fin (S ++ S.map Fin.rev).length → Sign,
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) hT σ) →
        sortingLoopBraid S hS (S.map Fin.rev) hT σ = asbPureBraid S hS (loopFirstSig σ) := by
    intro σ hunl
    ext
    change signedBraidWord (S ++ S.map Fin.rev) σ = asbWord S (loopFirstSig σ)
    rw [signedBraidWord_append, asbWord_def]
    congr 1; congr 1; ext k
    have hk : k.1 < S.length := by simpa using k.2
    have hlt := crossingPair_lt S ⟨k.1, hk⟩
    set p := (crossingPair S ⟨k.1, hk⟩).1
    set q := (crossingPair S ⟨k.1, hk⟩).2
    have h0 := (linkingNumber_sortingLoopBraid_eq_zero_iff S hS (S.map Fin.rev) hT σ p q hlt).mp
      (hunl p q hlt)
    have hfcS : firstCrossing hS p q hlt = ⟨k.1, hk⟩ :=
      (firstCrossing_eq_iff hS p q hlt ⟨k.1, hk⟩).mpr rfl
    have hfcT : firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hlt) = k := by
      rw [firstCrossing_map_rev hS p q hlt]; ext; simp [hfcS]
    have hidx1 : (⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hlt)).1,
        by have h := (firstCrossing hT (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hlt)).2
           simp only [List.length_append]; omega⟩ : Fin (S ++ S.map Fin.rev).length) =
        ⟨S.length + k.1, by simp only [List.length_append]; omega⟩ := by
      ext; simp [hfcT]
    have hidx2 : (⟨(firstCrossing hS p q hlt).1,
        by have h := (firstCrossing hS p q hlt).2
           simp only [List.length_append]; omega⟩ : Fin (S ++ S.map Fin.rev).length) =
        ⟨k.1, by simp only [List.length_append]; omega⟩ := by
      ext; simp [hfcS]
    rw [hidx1, hidx2] at h0
    simpa [loopFirstSig] using h0
  have hasb_w_iff : ∀ τ : Fin S.length → Sign,
      milnorThreeWeight (asbPureBraid S hS τ) ≠ 0 ↔ asbPureBraid S hS τ ≠ 1 := by
    intro τ
    refine ⟨fun hw h1 ↦ hw (by rw [h1, milnorThreeWeight_def]; simp [milnorThree_one]),
      fun hne1 ↦ ?_⟩
    by_contra hw0
    apply hne1
    ext
    change asbWord S τ = 1
    rw [asbWord_eq_one_iff_mem_range_transitiveSignature hS]
    have hzero_all : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
        (milnorThree (asbPureBraid S hS τ) i j k hij hjk).natAbs = 0 := by
      intro i j k hij hjk
      rw [milnorThreeWeight_def] at hw0
      have hsum0 := Finset.sum_eq_zero_iff.mp hw0
      have hmem : (i, j, k) ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
          (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by simp [hij, hjk]
      simpa [hij, hjk] using hsum0 (i, j, k) hmem
    let rel : Fin n → Fin n → Prop := fun a b ↦
      if hab : a < b then τ (firstCrossing hS a b hab) = .pos
      else if hba : b < a then τ (firstCrossing hS b a hba) = .neg
      else False
    have hirrefl : ∀ a, ¬ rel a a := fun a ↦ by simp [rel]
    have hasym : ∀ a b, rel a b → ¬ rel b a := by
      intro a b hab hba
      by_cases h1 : a < b
      · have h2 : ¬ (b < a) := lt_asymm h1
        simp only [rel, h1, h2, ↓reduceDIte] at hab hba; rw [hab] at hba; cases hba
      · by_cases h2 : b < a
        · simp only [rel, h1, h2, ↓reduceDIte] at hab hba; rw [hab] at hba; cases hba
        · simp [rel, h1, h2] at hab
    have htot : ∀ a b, a ≠ b → rel a b ∨ rel b a := by
      intro a b hne
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hnot : ¬ (b < a) := lt_asymm hlt
        simp only [rel, hlt, hnot, ↓reduceDIte]
        cases τ (firstCrossing hS a b hlt) <;> simp
      · exact absurd rfl hne
      · have hnot : ¬ (a < b) := lt_asymm hgt
        simp only [rel, hgt, hnot, ↓reduceDIte]
        cases τ (firstCrossing hS b a hgt) <;> simp
    have hno_cyc : ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
        ¬ (rel i j ∧ rel j k ∧ rel k i) ∧ ¬ (rel j i ∧ rel k j ∧ rel i k) := by
      intro i j k hij hjk
      have hm := natAbs_milnorThree_asbPureBraid S hS τ i j k hij hjk
      rw [hzero_all i j k hij hjk] at hm
      dsimp only at hm
      have h1 : ¬ (j < i) := lt_asymm hij
      have h2 : ¬ (k < j) := lt_asymm hjk
      have h3 : ¬ (k < i) := lt_asymm (hij.trans hjk)
      split_ifs at hm with halt
      rw [not_or] at halt
      refine ⟨?_, ?_⟩
      · rintro ⟨s1, s2, s3⟩
        simp only [rel, hij, hjk, hij.trans hjk, h3, ↓reduceDIte] at s1 s2 s3
        exact halt.1 ⟨s1,
          (by cases h_ik : τ (firstCrossing hS i k (hij.trans hjk)) <;> simp_all), s2⟩
      · rintro ⟨s1, s2, s3⟩
        have hs1 : τ (firstCrossing hS i j hij) = .neg := by simpa [rel, h1, hij] using s1
        have hs2 : τ (firstCrossing hS j k hjk) = .neg := by simpa [rel, h2, hjk] using s2
        have hs3 : τ (firstCrossing hS i k (hij.trans hjk)) = .pos := by
          simpa [rel, hij.trans hjk] using s3
        exact halt.2 ⟨hs1, hs3, hs2⟩
    have htrans : ∀ a b c, rel a b → rel b c → rel a c := by
      intro a b c hab hbc
      have hac_ne : a ≠ c := fun h ↦ by subst h; exact hasym a b hab hbc
      by_contra hnot_ac
      have hca := (htot a c hac_ne).resolve_left hnot_ac
      rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
        · exact (hno_cyc a b c hab_lt hbc_lt).1 ⟨hab, hbc, hca⟩
        · exact hirrefl b hbc
        · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
          · exact (hno_cyc a c b hac_lt hcb_lt).2 ⟨hca, hbc, hab⟩
          · exact absurd rfl hac_ne
          · exact (hno_cyc c a b hca_lt hab_lt).1 ⟨hca, hab, hbc⟩
      · exact hirrefl a hab
      · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
        · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
          · exact (hno_cyc b a c hba_lt hac_lt).2 ⟨hab, hca, hbc⟩
          · exact absurd rfl hac_ne
          · exact (hno_cyc b c a hbc_lt hca_lt).1 ⟨hbc, hca, hab⟩
        · exact hirrefl b hbc
        · exact (hno_cyc c b a hcb_lt hba_lt).2 ⟨hbc, hab, hca⟩
    let rankFn : Fin n → Fin n := fun a ↦
      ⟨(Finset.univ.filter fun b : Fin n ↦ rel a b).card, by
        have hlt : (Finset.univ.filter fun b : Fin n ↦ rel a b).card <
            (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
          have hm := hsub (Finset.mem_univ a)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hirrefl a hm
        simpa using hlt⟩
    have hcard_lt : ∀ x y : Fin n, rel y x → (rankFn x).1 < (rankFn y).1 := by
      intro x y hyx
      dsimp only [rankFn]
      refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact htrans y x z hyx hz
      · have hm := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hyx⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hirrefl x hm
    have hrank_inj : Function.Injective rankFn := by
      intro a b heq; by_contra hne
      rcases htot a b hne with hab | hba
      · exact ne_of_gt (hcard_lt b a hab) (congrArg Fin.val heq)
      · exact ne_of_lt (hcard_lt a b hba) (congrArg Fin.val heq)
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective rankFn
      ((Fintype.bijective_iff_injective_and_card rankFn).mpr ⟨hrank_inj, rfl⟩)
    refine ⟨p, ?_⟩
    ext k
    have hcp := crossingPair_lt S k
    set a := (crossingPair S k).1; set b := (crossingPair S k).2
    have hfc : firstCrossing hS a b hcp = k := (firstCrossing_eq_iff hS a b hcp k).mpr rfl
    simp only [transitiveSignature_apply, inversionSignVec_def, p, Equiv.ofBijective_apply]
    have hlt_iff : rankFn b < rankFn a ↔ rel a b := by
      refine ⟨fun hlt ↦ ?_, fun hab ↦ hcard_lt b a hab⟩
      by_contra hnot
      exact lt_asymm hlt (hcard_lt a b ((htot a b (ne_of_lt hcp)).resolve_left hnot))
    by_cases hlt : rankFn b < rankFn a
    · have hab := hlt_iff.mp hlt
      dsimp only [a, b] at hlt
      simp only [hlt, ↓reduceIte, rel, hcp, ↓reduceDIte, hfc] at hab ⊢
      exact hab.symm
    · have hnot_ab : ¬ rel a b := fun h ↦ hlt (hlt_iff.mpr h)
      dsimp only [a, b] at hlt
      simp only [hlt, ↓reduceIte, rel, hcp, ↓reduceDIte, hfc] at hnot_ab ⊢
      cases hτ : τ k <;> simp_all
  have hcard_asb_ne1 : (Finset.univ.filter fun τ : Fin S.length → Sign ↦
      asbPureBraid S hS τ ≠ 1).card = 2 ^ (n.choose 2) - n.factorial := by
    classical
    have heq_filter : ∀ [DecidablePred fun τ : Fin S.length → Sign ↦ asbPureBraid S hS τ ≠ 1],
        (Finset.univ.filter fun τ : Fin S.length → Sign ↦ asbPureBraid S hS τ ≠ 1) =
          (Finset.univ.filter fun τ : Fin S.length → Sign ↦ asbWord S τ = 1)ᶜ := by
      intro _
      ext τ; simp [Subtype.ext_iff]
    rw [heq_filter, Finset.card_compl, Fintype.card_fun, Sign.card_eq_two, Fintype.card_fin,
      card_trivial_asbWord_signatures S hS, hS.1]
  have hbij1 : (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ∧
        sortingLoopBraid S hS (S.map Fin.rev) hT σ ≠ 1).card =
      (Finset.univ.filter fun τ : Fin S.length → Sign ↦ asbPureBraid S hS τ ≠ 1).card := by
    refine Finset.card_bij (fun σ hσ ↦
      unlinkedLoopSigEquiv S hS (S.map Fin.rev) hT ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩) ?_ ?_ ?_
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hunl, hne1⟩
      rw [hloop_eq_asb σ hunl] at hne1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
    · intro σ₁ _ σ₂ _ heq
      exact congrArg Subtype.val ((unlinkedLoopSigEquiv S hS (S.map Fin.rev) hT).injective heq)
    · intro τ hτ
      set σsub := (unlinkedLoopSigEquiv S hS (S.map Fin.rev) hT).symm τ
      have happ : unlinkedLoopSigEquiv S hS (S.map Fin.rev) hT σsub = τ :=
        (unlinkedLoopSigEquiv S hS (S.map Fin.rev) hT).apply_symm_apply τ
      refine ⟨σsub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σsub.2, ?_⟩, happ⟩
      rw [hloop_eq_asb σsub.1 σsub.2]
      change asbPureBraid S hS (unlinkedLoopSigEquiv S hS (S.map Fin.rev) hT σsub) ≠ 1
      rw [happ]; exact (Finset.mem_filter.mp hτ).2
  have hfilter_eq : (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ∧
        milnorThreeWeight (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ≠ 0) =
      (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
        IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ∧
          sortingLoopBraid S hS (S.map Fin.rev) hT σ ≠ 1) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hunl, hw⟩ ↦
        ⟨hunl, by rw [hloop_eq_asb σ hunl] at hw ⊢; exact (hasb_w_iff _).mp hw⟩,
      fun ⟨hunl, hne1⟩ ↦
        ⟨hunl, by rw [hloop_eq_asb σ hunl] at hne1 ⊢; exact (hasb_w_iff _).mpr hne1⟩⟩
  change (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ∧
        sortingLoopBraid S hS (S.map Fin.rev) hT σ ≠ 1).card =
      2 ^ (n.choose 2) - n.factorial ∧
    (Finset.univ.filter fun σ : Fin (S ++ S.map Fin.rev).length → Sign ↦
      IsUnlinked (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ∧
        milnorThreeWeight (sortingLoopBraid S hS (S.map Fin.rev) hT σ) ≠ 0).card =
      2 ^ (n.choose 2) - n.factorial
  rw [hfilter_eq, hbij1, hcard_asb_ne1]
  exact ⟨rfl, rfl⟩

end UnlinkedLoopMilnor

end Papers.arxiv_2104_12715
