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

public import Papers.arxiv_2104_12715.Defs
public import Papers.arxiv_2104_12715.LinkingNumbers
public import Papers.arxiv_2104_12715.TripleTracking
public import Papers.arxiv_2104_12715.TripleTrackingWord
public import Papers.arxiv_2104_12715.CommutationWords
public import Papers.arxiv_2104_12715.AlgebraicBraids
public import Papers.arxiv_2104_12715.AlgebraicBraidsCount

/-!
# Dynamic Sorting Braids, Slim Networks, and Low-Rank Computations (`arXiv:2104.12715`,
Sections 5.2–5.4)

This module formalizes Sections 5.2, 5.3, and 5.4 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

1. **Dynamic sorting braids (`dsbPureBraid`, Section 5.2)**:
   - **Lemma 4 (`abs_linkingNumber_dsbPureBraid_eq_one_of_ne`)**: if the signatures at
     `f(p₁, p₂)` and `f(n + 1 - p₁, n + 1 - p₂)` differ, then `|lk(p₁, p₂)| = 1`.
   - **Theorem 5 (`thm:dynamic`, `card_unlinked_dsb_signatures`)**: out of all `2^N` signatures on
     `S ∈ sort(n)`, there are `2^(⌊n/2⌋ ⌈n/2⌉)` signatures giving an unlinked DSB.
2. **Slim networks (`IsUnlinkedSlim`, Section 5.3)**:
   - `not_isSlim_standardSortingNetwork_three`: counterexample showing `S_0 = 121` is not slim under
     Definition 7 (`D(S_0, (+, +, -)) ≠ 1`).
   - `isUnlinkedSlim_standardSortingNetwork`: for every `n : ℕ` and every unlinked DSB signature
     `σ` on `S_0 = standardSortingNetwork n`, `D(S_0, σ) = 1`, proved via the commutation path
     `S_0 ~ S_0^*` (`isCommutationEquiv_standardSortingNetwork_reverse`).
3. **Concrete networks for `n = 4` (`S_0, S_1, S_2, S_3`, Section 5.4)**:
   - Verification that `S_0, S_1, S_2, S_3 ∈ sort(4)`, each has `16` unlinked DSB signatures, and
     explicit unlinked DSB witnesses `D(S_1, (+-++-+))` (`|μ_3(0,1,2)| = |μ_3(1,2,3)| = 1`) and
     `D(S_3, (+++---))`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section DynamicSortingBraids

/-- Pure braid lift `D(S, σ) : pureSubgroup n` of the dynamic sorting braid `S(σ) S(-σ)`. -/
def dsbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) : pureSubgroup n :=
  sortingLoopBraid S hS S hS
    (fun k ↦ if h : k.1 < S.length then σ ⟨k.1, h⟩
      else -(σ ⟨k.1 - S.length, by have hk := k.2; simp at hk; omega⟩))

@[simp]
theorem coe_dsbPureBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (σ : Fin S.length → Sign) :
    (dsbPureBraid S hS σ : BraidGroup n) = dsbWord S σ := by
  change signedBraidWord (S ++ S) _ =
    signedBraidWord S σ * signedBraidWord S (fun k ↦ -(σ k))
  rw [signedBraidWord_append]
  congr 1
  · congr 1
    ext k
    simp [k.2]
  · congr 1
    ext k
    have hnot : ¬ (S.length + k.1 < S.length) := by omega
    simp [hnot]

/-- Twice the linking number of `D(S, σ)` on `(p, q)` equals `σ_{f(p, q)} - σ_{f(n+1-q, n+1-p)}`. -/
theorem two_mul_linkingNumber_dsbPureBraid {n : ℕ} (S : List (Fin (n - 1)))
    (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) (p q : Fin n) (hpq : p < q) :
    2 * linkingNumber (dsbPureBraid S hS σ) p q hpq =
      (σ (firstCrossing hS p q hpq)).toInt -
        (σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq))).toInt := by
  have h2 := two_mul_linkingNumber_sortingLoopBraid S hS S hS
    (fun k ↦ if h : k.1 < S.length then σ ⟨k.1, h⟩
      else -(σ ⟨k.1 - S.length, by have hk := k.2; simp at hk; omega⟩)) p q hpq
  have hnot : ¬ (S.length + (firstCrossing hS (Fin.rev q) (Fin.rev p)
      (Fin.rev_lt_rev.mpr hpq)).1 < S.length) := by omega
  simp only [(firstCrossing hS p q hpq).2, ↓reduceDIte, hnot, Nat.add_sub_cancel_left,
    Sign.toInt_neg_sign] at h2
  dsimp only [dsbPureBraid]
  linarith

/-- Linking number `lk(p, q)` of `D(S, σ)` vanishes iff `σ_{f(p, q)} = σ_{f(n+1-q, n+1-p)}`. -/
theorem linkingNumber_dsbPureBraid_eq_zero_iff {n : ℕ} (S : List (Fin (n - 1)))
    (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) (p q : Fin n) (hpq : p < q) :
    linkingNumber (dsbPureBraid S hS σ) p q hpq = 0 ↔
      σ (firstCrossing hS p q hpq) =
        σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)) := by
  have h2 := two_mul_linkingNumber_dsbPureBraid S hS σ p q hpq
  have h_iff : (σ (firstCrossing hS p q hpq)).toInt =
      (σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq))).toInt ↔
      σ (firstCrossing hS p q hpq) =
        σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)) := by
    cases σ (firstCrossing hS p q hpq) <;>
      cases σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)) <;>
      decide
  rw [← h_iff]
  omega

/-- **Lemma 4** (Section 5.2): if the signatures of `f(p₁, p₂)` and `f(n + 1 - p₁, n + 1 - p₂)`
do not coincide, then `|lk(p₁, p₂)| = 1` in `D(S, σ)`. -/
theorem abs_linkingNumber_dsbPureBraid_eq_one_of_ne {n : ℕ} (S : List (Fin (n - 1)))
    (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) (p q : Fin n) (hpq : p < q)
    (hne : σ (firstCrossing hS p q hpq) ≠
      σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq))) :
    (linkingNumber (dsbPureBraid S hS σ) p q hpq).natAbs = 1 := by
  have h2 := two_mul_linkingNumber_dsbPureBraid S hS σ p q hpq
  cases h1 : σ (firstCrossing hS p q hpq) <;>
    cases h3 : σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq))
  · exact absurd (h1.trans h3.symm) hne
  · simp only [h1, h3, Sign.toInt_def] at h2; omega
  · simp only [h1, h3, Sign.toInt_def] at h2; omega
  · exact absurd (h1.trans h3.symm) hne

/-- Characterization of unlinked dynamic sorting braids `D(S, σ)` by symmetric crossing signs. -/
theorem isUnlinked_dsbPureBraid_iff {n : ℕ} (S : List (Fin (n - 1)))
    (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) :
    IsUnlinked (dsbPureBraid S hS σ) ↔
      ∀ (p q : Fin n) (hpq : p < q),
        σ (firstCrossing hS p q hpq) =
          σ (firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)) := by
  simp only [IsUnlinked_iff, linkingNumber_dsbPureBraid_eq_zero_iff]

private lemma choose_two_add_div_two (n : ℕ) :
    n.choose 2 + n / 2 = 2 * ((n / 2) * ((n + 1) / 2)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih _ =>
    have hc : (m + 2).choose 2 = m.choose 2 + m + (m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_succ_succ m 1,
        Nat.choose_one_right, Nat.choose_one_right]
      ring
    have hd1 : (m + 2) / 2 = m / 2 + 1 := by omega
    have hd2 : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
    rw [hc, hd1, hd2]
    have hm_sum : m / 2 + (m + 1) / 2 = m := by omega
    linarith

/-- **Theorem 5 (`thm:dynamic`, Section 5.2)**: given `S ∈ sort(n)`, there are
`2^(⌊n/2⌋ ⌈n/2⌉)` signatures `σ` corresponding to an unlinked dynamic sorting braid `D(S, σ)`. -/
theorem card_unlinked_dsb_signatures {n : ℕ} (S : List (Fin (n - 1)))
    (hS : IsSortingNetwork n S) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin S.length → Sign ↦
        IsUnlinked (dsbPureBraid S hS σ)).card =
        2 ^ ((n / 2) * ((n + 1) / 2)) := by
  classical
  let Pair := {pq : Fin n × Fin n // pq.1 < pq.2}
  have hcardPair : Fintype.card Pair = n.choose 2 := by
    rw [Fintype.card_subtype]
    have hrev : (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2) =
        invPairs (Fin.revPerm : Equiv.Perm (Fin n)) := by
      ext ⟨p, q⟩
      simp only [invPairs_def, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
        Fin.rev_lt_rev]
      tauto
    rw [hrev, card_invPairs_revPerm]
  let eS : Pair ≃ Fin S.length := (Equiv.ofBijective _ (crossingPair_bijective hS)).symm
  let revPair : Pair → Pair := fun x ↦
    ⟨(Fin.rev x.1.2, Fin.rev x.1.1), Fin.rev_lt_rev.mpr x.2⟩
  have hrev_invol : ∀ x : Pair, revPair (revPair x) = x := by
    intro ⟨⟨p, q⟩, hpq⟩
    ext <;> simp [revPair]
  let idxNat : Pair → ℕ := fun x ↦ x.1.1.1 * n + x.1.2.1
  have hidx_inj : Function.Injective idxNat := by
    intro ⟨⟨p1, q1⟩, hpq1⟩ ⟨⟨p2, q2⟩, hpq2⟩ heq
    have hp1 : p1.1 < n := p1.2; have hq1 : q1.1 < n := q1.2
    have hp2 : p2.1 < n := p2.2; have hq2 : q2.1 < n := q2.2
    dsimp only [idxNat] at heq
    have hp : p1.1 = p2.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : (p1.1 + 1) * n ≤ p2.1 * n := Nat.mul_le_mul_right n (by omega)
        have hadd : (p1.1 + 1) * n = p1.1 * n + n := Nat.succ_mul p1.1 n
        omega
      · have hm : (p2.1 + 1) * n ≤ p1.1 * n := Nat.mul_le_mul_right n (by omega)
        have hadd : (p2.1 + 1) * n = p2.1 * n + n := Nat.succ_mul p2.1 n
        omega
    have hq : q1.1 = q2.1 := by
      rw [hp] at heq
      omega
    ext
    · exact hp
    · exact hq
  let Fix := {x : Pair // revPair x = x}
  let Half := {x : Pair // idxNat x < idxNat (revPair x)}
  let Upper := {x : Pair // idxNat (revPair x) < idxNat x}
  let OrbitRep := {x : Pair // idxNat x ≤ idxNat (revPair x)}
  have hcardFix : Fintype.card Fix = n / 2 := by
    let eFix : Fix ≃ Fin (n / 2) :=
      { toFun x := ⟨x.1.1.1.1, by
          have hfx := congrArg (fun y : Pair ↦ y.1.2.1) x.2
          have hpq : x.1.1.1.1 < x.1.1.2.1 := x.1.2
          have hrev_val := Fin.val_rev x.1.1.1
          dsimp only [revPair] at hfx
          omega⟩
        invFun i := ⟨⟨(⟨i.1, by omega⟩, Fin.rev ⟨i.1, by omega⟩), by
          simp only [Fin.lt_def, Fin.val_rev]; omega⟩, by
          ext <;> simp [revPair]⟩
        left_inv x := by
          have hfx : (revPair x.1).1.2.1 = x.1.1.2.1 :=
            congrArg (fun y : Pair ↦ y.1.2.1) x.2
          exact Subtype.ext (Subtype.ext (Prod.ext rfl (Fin.ext hfx)))
        right_inv i := by ext; rfl }
    rw [Fintype.card_congr eFix, Fintype.card_fin]
  have hcardUpper : Fintype.card Upper = Fintype.card Half := by
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨revPair x.1, by rw [hrev_invol]; exact x.2⟩
        invFun := fun y ↦ ⟨revPair y.1, by rw [hrev_invol]; exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (hrev_invol x.1)
        right_inv := fun y ↦ Subtype.ext (hrev_invol y.1) }
  have hpartPair :
      Fintype.card Pair = Fintype.card Fix + Fintype.card Half + Fintype.card Upper := by
    have hdisj1 : Disjoint (Finset.univ.filter fun x : Pair ↦ revPair x = x)
        (Finset.univ.filter fun x : Pair ↦ idxNat x < idxNat (revPair x)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rw [h1] at h2
      omega
    have hdisj2 : Disjoint ((Finset.univ.filter fun x : Pair ↦ revPair x = x) ∪
        (Finset.univ.filter fun x : Pair ↦ idxNat x < idxNat (revPair x)))
        (Finset.univ.filter fun x : Pair ↦ idxNat (revPair x) < idxNat x) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with h1 | h1
      · rw [h1] at hx2; omega
      · omega
    have hunion : (Finset.univ.filter fun x : Pair ↦ revPair x = x) ∪
        (Finset.univ.filter fun x : Pair ↦ idxNat x < idxNat (revPair x)) ∪
        (Finset.univ.filter fun x : Pair ↦ idxNat (revPair x) < idxNat x) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (idxNat x) (idxNat (revPair x)) with hlt | heq | hgt
      · exact Or.inl (Or.inr hlt)
      · exact Or.inl (Or.inl (hidx_inj heq.symm))
      · exact Or.inr hgt
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, Fintype.card_subtype, Fintype.card_subtype,
      Fintype.card_subtype]
  have hpartOrb : Fintype.card OrbitRep = Fintype.card Fix + Fintype.card Half := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter fun x : Pair ↦ revPair x = x)
        (Finset.univ.filter fun x : Pair ↦ idxNat x < idxNat (revPair x)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rw [h1] at h2
      omega
    have hunion : (Finset.univ.filter fun x : Pair ↦ revPair x = x) ∪
        (Finset.univ.filter fun x : Pair ↦ idxNat x < idxNat (revPair x)) =
        (Finset.univ.filter fun x : Pair ↦ idxNat x ≤ idxNat (revPair x)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h1 | h1)
        · rw [h1]
        · exact Nat.le_of_lt h1
      · intro hle
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (hidx_inj heq.symm)
        · exact Or.inr hlt
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcardOrb : Fintype.card OrbitRep = (n / 2) * ((n + 1) / 2) := by
    have hsum := choose_two_add_div_two n
    omega
  let Φ : {σ : Fin S.length → Sign // IsUnlinked (dsbPureBraid S hS σ)} ≃ (OrbitRep → Sign) :=
    { toFun := fun ⟨σ, _⟩ r ↦ σ (eS r.1)
      invFun := fun ρ ↦
        ⟨fun k ↦
          let x := eS.symm k
          if h : idxNat x ≤ idxNat (revPair x) then ρ ⟨x, h⟩
          else ρ ⟨revPair x, by rw [hrev_invol]; omega⟩,
         by
          rw [isUnlinked_dsbPureBraid_iff]
          intro p q hpq
          let x : Pair := ⟨(p, q), hpq⟩
          have hx1 : eS x = firstCrossing hS p q hpq := rfl
          have hx2 : eS (revPair x) =
              firstCrossing hS (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hpq) := rfl
          rw [← hx1, ← hx2]
          dsimp only
          simp only [Equiv.symm_apply_apply, hrev_invol]
          split_ifs with h1 h2 h3
          · have heq : revPair x = x := (hidx_inj (Nat.le_antisymm h1 h2)).symm
            simp only [heq]
          · rfl
          · rfl
          · omega⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        rw [isUnlinked_dsbPureBraid_iff] at hσ
        ext k
        dsimp only
        split_ifs with h1
        · simp [Equiv.apply_symm_apply]
        · have hsym := hσ (eS.symm k).1.1 (eS.symm k).1.2 (eS.symm k).2
          have he1 : eS (eS.symm k) = firstCrossing hS (eS.symm k).1.1 (eS.symm k).1.2
              (eS.symm k).2 := rfl
          have he2 : eS (revPair (eS.symm k)) =
              firstCrossing hS (Fin.rev (eS.symm k).1.2) (Fin.rev (eS.symm k).1.1)
                (Fin.rev_lt_rev.mpr (eS.symm k).2) := rfl
          rw [← he1, ← he2, Equiv.apply_symm_apply] at hsym
          exact hsym.symm
      right_inv := fun ρ ↦ by
        ext ⟨x, hx⟩
        dsimp only
        simp only [Equiv.symm_apply_apply, hx, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr Φ, Fintype.card_fun, Sign.card_eq_two, hcardOrb]

end DynamicSortingBraids

section SlimNetworks

/-- **Erratum / Counterexample to Section 5.3**: the standard bubble-sort network
`S_0 = standardSortingNetwork 3 = 121` is *not* slim in the sense of Definition 7, because for
the non-symmetric signature `σ = (+, +, -)`, `D(S_0, σ)` has non-zero linking number
`lk(0, 1) = 1 ≠ 0` and is therefore non-trivial in `BraidGroup 3`. -/
theorem not_isSlim_standardSortingNetwork_three :
    ¬ IsSlim (standardSortingNetwork 3) := by
  rintro ⟨hS, hall⟩
  let σ : Fin (standardSortingNetwork 3).length → Sign :=
    fun k ↦ if k.1 = 2 then .neg else .pos
  have h1 : dsbWord (standardSortingNetwork 3) σ = 1 := hall σ
  have hpure : dsbPureBraid (standardSortingNetwork 3) hS σ = 1 := by
    ext
    rw [coe_dsbPureBraid, h1, Subgroup.coe_one]
  have hlk : linkingNumber (dsbPureBraid (standardSortingNetwork 3) hS σ) 0 1 (by decide) = 0 := by
    rw [hpure]
    exact linkingNumber_one 0 1 (by decide)
  rw [linkingNumber_dsbPureBraid_eq_zero_iff] at hlk
  have hS3 : standardSortingNetwork 3 = [0, 1, 0] := rfl
  have hs0 : strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (val_strand _)
  have hs1 : strand (1 : Fin 2) = (1 : Fin 3) := Fin.ext (val_strand _)
  have hss0 : strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (val_strandSucc _)
  have hss1 : strandSucc (1 : Fin 2) = (2 : Fin 3) := Fin.ext (val_strandSucc _)
  have hcp0 : crossingPair (standardSortingNetwork 3) ⟨0, by decide⟩ = (0, 1) := by
    simp only [crossingPair_def, config_def, wordPerm_def, hS3, List.take,
      Fin.getElem_fin, List.getElem_cons_zero, List.map_nil, List.prod_nil,
      Equiv.Perm.coe_one, id_eq, hs0, hss0]
    decide
  have hcp2 : crossingPair (standardSortingNetwork 3) ⟨2, by decide⟩ =
      (Fin.rev 1, Fin.rev 0) := by
    simp only [crossingPair_def, config_def, wordPerm_def, hS3, List.take,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      transposition_eq_swap, hs0, hs1, hss0, hss1]
    decide
  have hf01 : firstCrossing hS 0 1 (by decide) = ⟨0, by decide⟩ :=
    (firstCrossing_eq_iff hS 0 1 (by decide) ⟨0, by decide⟩).mpr hcp0
  have hf21 : firstCrossing hS (Fin.rev 1) (Fin.rev 0) (by decide) = ⟨2, by decide⟩ :=
    (firstCrossing_eq_iff hS (Fin.rev 1) (Fin.rev 0) (by decide) ⟨2, by decide⟩).mpr hcp2
  rw [hf01, hf21] at hlk
  simp [σ] at hlk

/-- Repaired slimness predicate (Section 5.3): a sorting network `S` is *unlinked-slim* if every
signature `σ` giving an unlinked dynamic sorting braid `D(S, σ)` actually gives the trivial
braid `D(S, σ) = 1`. -/
def IsUnlinkedSlim {n : ℕ} (S : List (Fin (n - 1))) : Prop :=
  ∃ hS : IsSortingNetwork n S,
    ∀ σ : Fin S.length → Sign, IsUnlinked (dsbPureBraid S hS σ) → dsbWord S σ = 1

/-- **Repaired Section 5.3 Theorem**: for every `n : ℕ`, the standard bubble-sort network
`S_0 = standardSortingNetwork n` is unlinked-slim: every unlinked dynamic sorting braid
`D(S_0, σ)` is trivial in `BraidGroup n`, proved via the commutation path `S_0 ~ S_0^*`. -/
theorem isUnlinkedSlim_standardSortingNetwork (n : ℕ) :
    IsUnlinkedSlim (standardSortingNetwork n) := by
  set S₀ := standardSortingNetwork n
  have hS₀ : IsSortingNetwork n S₀ := isSortingNetwork_standardSortingNetwork n
  refine ⟨hS₀, fun σ hunl ↦ ?_⟩
  rw [isUnlinked_dsbPureBraid_iff] at hunl
  obtain ⟨e, _, hbraid, hcp⟩ :=
    exists_commutation_perm (isCommutationEquiv_standardSortingNetwork_reverse n)
  let revIdx : Fin S₀.reverse.length → Fin S₀.length :=
    fun k ↦ ⟨S₀.length - 1 - k.1, by
      have hk : k.1 < S₀.reverse.length := k.2
      simp only [List.length_reverse] at hk
      omega⟩
  have hsign_eq : ∀ k : Fin S₀.reverse.length, σ (e k) = σ (revIdx k) := by
    intro k
    have hcp_rev : crossingPair S₀.reverse k =
        (Fin.rev (crossingPair S₀ (revIdx k)).2, Fin.rev (crossingPair S₀ (revIdx k)).1) := by
      have hconj := crossingPair_conjugateNetwork_eq hS₀ k
      simpa [conjugateNetwork_def, revIdx] using hconj
    have hlt := crossingPair_lt S₀ (revIdx k)
    set p := (crossingPair S₀ (revIdx k)).1
    set q := (crossingPair S₀ (revIdx k)).2
    have hfc1 : firstCrossing hS₀ p q hlt = revIdx k :=
      (firstCrossing_eq_iff hS₀ p q hlt (revIdx k)).mpr rfl
    have hcp_ek : crossingPair S₀ (e k) = (Fin.rev q, Fin.rev p) :=
      (hcp k).symm.trans hcp_rev
    have hfc2 : firstCrossing hS₀ (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hlt) = e k :=
      (firstCrossing_eq_iff hS₀ (Fin.rev q) (Fin.rev p) (Fin.rev_lt_rev.mpr hlt) (e k)).mpr hcp_ek
    rw [← hfc1, ← hfc2]
    exact (hunl p q hlt).symm
  have hsecond : signedBraidWord S₀ (fun m ↦ -(σ m)) = conjugateSignedWord S₀ σ := by
    rw [hbraid (fun m ↦ -(σ m)), conjugateSignedWord_def]
    congr 1
    ext k
    simp only [Function.comp_apply, hsign_eq k, revIdx]
  rw [dsbWord_def S₀ σ, hsecond]
  exact signedBraidWord_mul_conjugate_eq_one S₀ σ

end SlimNetworks

section ExperimentalSmallN

/-- Network `S_0 = 1 2 3 1 2 1` in `sort(4)` (Section 5.4.1, 0-indexed). -/
abbrev net4_S0 : List (Fin 3) := [0, 1, 2, 0, 1, 0]

/-- Network `S_1 = 1 2 3 2 1 2` in `sort(4)` (Section 5.4.1, 0-indexed). -/
abbrev net4_S1 : List (Fin 3) := [0, 1, 2, 1, 0, 1]

/-- Network `S_2 = 1 3 2 3 1 2` in `sort(4)` (Section 5.4.1, 0-indexed). -/
abbrev net4_S2 : List (Fin 3) := [0, 2, 1, 2, 0, 1]

/-- Network `S_3 = 1 3 2 1 3 2` in `sort(4)` (Section 5.4.1, 0-indexed). -/
abbrev net4_S3 : List (Fin 3) := [0, 2, 1, 0, 2, 1]

private lemma strand_fin3_0 : strand (0 : Fin 3) = (0 : Fin 4) := Fin.ext (val_strand _)
private lemma strand_fin3_1 : strand (1 : Fin 3) = (1 : Fin 4) := Fin.ext (val_strand _)
private lemma strand_fin3_2 : strand (2 : Fin 3) = (2 : Fin 4) := Fin.ext (val_strand _)
private lemma strandSucc_fin3_0 : strandSucc (0 : Fin 3) = (1 : Fin 4) := Fin.ext (val_strandSucc _)
private lemma strandSucc_fin3_1 : strandSucc (1 : Fin 3) = (2 : Fin 4) := Fin.ext (val_strandSucc _)
private lemma strandSucc_fin3_2 : strandSucc (2 : Fin 3) = (3 : Fin 4) := Fin.ext (val_strandSucc _)

theorem net4_S0_eq_standard : net4_S0 = standardSortingNetwork 4 := rfl

theorem isSortingNetwork_net4_S0 : IsSortingNetwork 4 net4_S0 :=
  isSortingNetwork_standardSortingNetwork 4

theorem isSortingNetwork_net4_S1 : IsSortingNetwork 4 net4_S1 := by
  refine ⟨by decide, ?_⟩
  ext x; fin_cases x <;>
    simp only [net4_S1, wordPerm_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, transposition_eq_swap, strand_fin3_0, strand_fin3_1, strand_fin3_2,
      strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2] <;>
    decide

theorem isSortingNetwork_net4_S2 : IsSortingNetwork 4 net4_S2 := by
  refine ⟨by decide, ?_⟩
  ext x; fin_cases x <;>
    simp only [net4_S2, wordPerm_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, transposition_eq_swap, strand_fin3_0, strand_fin3_1, strand_fin3_2,
      strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2] <;>
    decide

theorem isSortingNetwork_net4_S3 : IsSortingNetwork 4 net4_S3 := by
  refine ⟨by decide, ?_⟩
  ext x; fin_cases x <;>
    simp only [net4_S3, wordPerm_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, transposition_eq_swap, strand_fin3_0, strand_fin3_1, strand_fin3_2,
      strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2] <;>
    decide

/-- Each sorting network in `sort(4)` has `16` unlinked DSB signatures (Section 5.4.1). -/
theorem card_unlinked_dsb_net4 (S : List (Fin 3)) (hS : IsSortingNetwork 4 S) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin S.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 4) S hS σ)).card = 16 := by
  classical
  simpa using card_unlinked_dsb_signatures (n := 4) S hS

/-- Each sorting network in `sort(5)` has `64` unlinked DSB signatures (Section 5.4.2). -/
theorem card_unlinked_dsb_net5 (S : List (Fin 4)) (hS : IsSortingNetwork 5 S) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin S.length → Sign ↦
        IsUnlinked (dsbPureBraid (n := 5) S hS σ)).card = 64 := by
  classical
  simpa using card_unlinked_dsb_signatures (n := 5) S hS

/-- Signature `(+, -, +, +, -, +)` used in Section 5.4.1 (`1 2̄ 3 2 1̄ 2`). -/
def sig4_witness : Fin 6 → Sign := ![.pos, .neg, .pos, .pos, .neg, .pos]

/-- Unlinked signature `(+, +, +, -, -, -)` on `S_3 = 1 3 2 1 3 2` (Section 5.4.1). -/
def sig4_S3 : Fin 6 → Sign := ![.pos, .pos, .pos, .neg, .neg, .neg]

private lemma milnorThree_inv_borromeanBraid :
    milnorThree (borromeanBraid⁻¹ : pureSubgroup 3) 0 1 2 (by decide) (by decide) = 1 := by
  have hmul := milnorThree_mul_of_isUnlinked
    isUnlinked_borromeanBraid isUnlinked_borromeanBraid.inv
  rw [mul_inv_cancel, milnorThree_one, milnorThree_borromeanBraid] at hmul
  omega

private lemma crossingPair_net4_S1 (k : Fin 6) :
    crossingPair (n := 4) net4_S1 k =
      ![(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)] k := by
  fin_cases k <;>
    simp only [crossingPair_def, config_def, wordPerm_def, List.take, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Equiv.Perm.coe_one, id_eq,
      transposition_eq_swap, strand_fin3_0, strand_fin3_1, strand_fin3_2,
      strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2] <;>
    decide

private lemma crossingPair_net4_S3 (k : Fin 6) :
    crossingPair (n := 4) net4_S3 k =
      ![(0, 1), (2, 3), (0, 3), (1, 3), (0, 2), (1, 2)] k := by
  fin_cases k <;>
    simp only [crossingPair_def, config_def, wordPerm_def, List.take, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Equiv.Perm.coe_one, id_eq,
      transposition_eq_swap, strand_fin3_0, strand_fin3_1, strand_fin3_2,
      strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2] <;>
    decide

private lemma finRange12_eq :
    List.finRange 12 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by
  decide

private def config4 (w : List (Fin 3)) (m : ℕ) : Equiv.Perm (Fin 4) :=
  ((w.take m).map fun a : Fin 3 ↦
    Equiv.swap (⟨a.1, by omega⟩ : Fin 4) (⟨a.1 + 1, by omega⟩ : Fin 4)).prod

private lemma config4_eq (w : List (Fin 3)) (m : ℕ) :
    config (n := 4) w m = config4 w m := by
  simp only [config_def, wordPerm_def, config4]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  fin_cases a <;>
    simp [transposition_eq_swap, strand_fin3_0, strand_fin3_1, strand_fin3_2,
      strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2]

private def evalStep3 (i j k : Fin 4) (w : List (Fin 3)) (m : ℕ) (a : Fin 3) (e : Sign) :
    Option (Fin 2 × ℤ) :=
  let p := config4 w m
  let sa : Fin 4 := ⟨a.1, by omega⟩
  let sb : Fin 4 := ⟨a.1 + 1, by omega⟩
  if (p sa = i ∧ p sb = j) ∨ (p sa = j ∧ p sb = i) then
    some (if p⁻¹ k < sa then 1 else 0, e.toInt)
  else if (p sa = i ∧ p sb = k) ∨ (p sa = k ∧ p sb = i) then
    some (if p⁻¹ j < sa then 1 else 0, e.toInt)
  else if (p sa = j ∧ p sb = k) ∨ (p sa = k ∧ p sb = j) then
    some (if p⁻¹ i < sa then 1 else 0, e.toInt)
  else
    none

private lemma stepVal3_pow_of_some {i j k : Fin 4} {w : List (Fin 3)} {m : ℕ} {a : Fin 3}
    {e : Sign} {idx : Fin 2} {z : ℤ} (h : evalStep3 i j k w m a e = some (idx, z)) :
    (stepVal3 i j k (config (n := 4) w m) a) ^ e.toInt = (sigma (n := 3) idx) ^ z := by
  have hsa : (strand (n := 4) a : Fin 4) = ⟨a.1, by omega⟩ := by
    fin_cases a <;> simp [strand_fin3_0, strand_fin3_1, strand_fin3_2]
  have hsb : (strandSucc (n := 4) a : Fin 4) = ⟨a.1 + 1, by omega⟩ := by
    fin_cases a <;> simp [strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2]
  simp only [evalStep3] at h
  simp only [stepVal3_def, config4_eq, hsa, hsb]
  split_ifs at h ⊢ <;> simp_all

private lemma stepVal3_pow_of_none {i j k : Fin 4} {w : List (Fin 3)} {m : ℕ} {a : Fin 3}
    {e : Sign} (h : evalStep3 i j k w m a e = none) :
    (stepVal3 i j k (config (n := 4) w m) a) ^ e.toInt = 1 := by
  have hsa : (strand (n := 4) a : Fin 4) = ⟨a.1, by omega⟩ := by
    fin_cases a <;> simp [strand_fin3_0, strand_fin3_1, strand_fin3_2]
  have hsb : (strandSucc (n := 4) a : Fin 4) = ⟨a.1 + 1, by omega⟩ := by
    fin_cases a <;> simp [strandSucc_fin3_0, strandSucc_fin3_1, strandSucc_fin3_2]
  simp only [evalStep3] at h
  simp only [stepVal3_def, config4_eq, hsa, hsb]
  split_ifs at h ⊢; simp_all

private lemma forget_dsb_net4_S1_012 :
    forgetStrandsHom (tripleOrderEmb (0 : Fin 4) 1 2 (by decide) (by decide))
      (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness) =
      borromeanBraid := by
  ext
  rw [forgetStrandsHom_tripleOrderEmb_eq_trackThreeHom]
  change ((trackThreeHom (i := (0 : Fin 4)) (j := 1) (k := 2)
    (by decide) (by decide) (by decide))
    (signedBraidWord (n := 4) (net4_S1 ++ net4_S1) _)).val 1 = _
  rw [trackThreeHom_signedBraidWord (by decide) (by decide)]
  have hsteps :
      ((List.finRange (net4_S1 ++ net4_S1).length).map fun m : Fin (net4_S1 ++ net4_S1).length ↦
        (stepVal3 (0 : Fin 4) 1 2 (config (net4_S1 ++ net4_S1) m.1) (net4_S1 ++ net4_S1)[m]) ^
          ((fun k : Fin (net4_S1 ++ net4_S1).length ↦
            if h : k.1 < net4_S1.length then sig4_witness ⟨k.1, h⟩
            else -(sig4_witness ⟨k.1 - net4_S1.length, by
              have hk := k.2
              simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢
              omega⟩))
            m).toInt) =
      [sigma (0 : Fin 2), (sigma 1)⁻¹, 1, 1, 1, sigma 0,
       1, 1, 1, (sigma 1)⁻¹, sigma 0, (sigma 1)⁻¹] := by
    change ((List.finRange 12).map _) = _
    rw [finRange12_eq]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← zpow_one (sigma (n := 3) (0 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_neg_one (sigma (n := 3) (1 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · rw [← zpow_one (sigma (n := 3) (0 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · rw [← zpow_neg_one (sigma (n := 3) (1 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_one (sigma (n := 3) (0 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_neg_one (sigma (n := 3) (1 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
  rw [hsteps]
  simp only [List.prod_cons, List.prod_nil, mul_one, one_mul, coe_borromeanBraid_def, pow_three,
    mul_assoc]

private lemma forget_dsb_net4_S1_123 :
    forgetStrandsHom (tripleOrderEmb (1 : Fin 4) 2 3 (by decide) (by decide))
      (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness) =
      borromeanBraid⁻¹ := by
  ext
  rw [forgetStrandsHom_tripleOrderEmb_eq_trackThreeHom]
  change ((trackThreeHom (i := (1 : Fin 4)) (j := 2) (k := 3)
    (by decide) (by decide) (by decide))
    (signedBraidWord (n := 4) (net4_S1 ++ net4_S1) _)).val 1 = _
  rw [trackThreeHom_signedBraidWord (by decide) (by decide)]
  have hsteps :
      ((List.finRange (net4_S1 ++ net4_S1).length).map fun m : Fin (net4_S1 ++ net4_S1).length ↦
        (stepVal3 (1 : Fin 4) 2 3 (config (net4_S1 ++ net4_S1) m.1) (net4_S1 ++ net4_S1)[m]) ^
          ((fun k : Fin (net4_S1 ++ net4_S1).length ↦
            if h : k.1 < net4_S1.length then sig4_witness ⟨k.1, h⟩
            else -(sig4_witness ⟨k.1 - net4_S1.length, by
              have hk := k.2
              simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢
              omega⟩))
            m).toInt) =
      [1, 1, 1, sigma (1 : Fin 2), (sigma 0)⁻¹, sigma 1,
       (sigma 0)⁻¹, sigma 1, 1, 1, 1, (sigma 0)⁻¹] := by
    change ((List.finRange 12).map _) = _
    rw [finRange12_eq]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · rw [← zpow_one (sigma (n := 3) (1 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_neg_one (sigma (n := 3) (0 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_one (sigma (n := 3) (1 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_neg_one (sigma (n := 3) (0 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · rw [← zpow_one (sigma (n := 3) (1 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · refine stepVal3_pow_of_none ?_; decide
    · rw [← zpow_neg_one (sigma (n := 3) (0 : Fin 2))]
      refine stepVal3_pow_of_some ?_; decide
  rw [hsteps]
  simp only [List.prod_cons, List.prod_nil, mul_one, one_mul, Subgroup.coe_inv,
    coe_borromeanBraid_def, pow_three, mul_inv_rev, inv_inv, mul_assoc]

/-- **Section 5.4.1 (`S_1` example)**: the dynamic sorting braid `D(S_1, (+-++-+))` is unlinked
and has `|μ_3(0, 1, 2)| = 1` and `|μ_3(1, 2, 3)| = 1`. -/
theorem isUnlinked_and_milnorThree_dsb_net4_S1 :
    IsUnlinked (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness) ∧
    (milnorThree (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness)
      (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (by decide) (by decide)).natAbs = 1 ∧
    (milnorThree (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness)
      (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)).natAbs = 1 := by
  have hunl :
      IsUnlinked (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness) := by
    rw [isUnlinked_dsbPureBraid_iff (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness]
    have hf01 : firstCrossing isSortingNetwork_net4_S1 0 1 (by decide) = ⟨0, by decide⟩ :=
      (firstCrossing_eq_iff _ 0 1 (by decide) ⟨0, by decide⟩).mpr
        (by simpa using crossingPair_net4_S1 ⟨0, by decide⟩)
    have hf02 : firstCrossing isSortingNetwork_net4_S1 0 2 (by decide) = ⟨1, by decide⟩ :=
      (firstCrossing_eq_iff _ 0 2 (by decide) ⟨1, by decide⟩).mpr
        (by simpa using crossingPair_net4_S1 ⟨1, by decide⟩)
    have hf03 : firstCrossing isSortingNetwork_net4_S1 0 3 (by decide) = ⟨2, by decide⟩ :=
      (firstCrossing_eq_iff _ 0 3 (by decide) ⟨2, by decide⟩).mpr
        (by simpa using crossingPair_net4_S1 ⟨2, by decide⟩)
    have hf23 : firstCrossing isSortingNetwork_net4_S1 2 3 (by decide) = ⟨3, by decide⟩ :=
      (firstCrossing_eq_iff _ 2 3 (by decide) ⟨3, by decide⟩).mpr
        (by simpa using crossingPair_net4_S1 ⟨3, by decide⟩)
    have hf13 : firstCrossing isSortingNetwork_net4_S1 1 3 (by decide) = ⟨4, by decide⟩ :=
      (firstCrossing_eq_iff _ 1 3 (by decide) ⟨4, by decide⟩).mpr
        (by simpa using crossingPair_net4_S1 ⟨4, by decide⟩)
    have hf12 : firstCrossing isSortingNetwork_net4_S1 1 2 (by decide) = ⟨5, by decide⟩ :=
      (firstCrossing_eq_iff _ 1 2 (by decide) ⟨5, by decide⟩).mpr
        (by simpa using crossingPair_net4_S1 ⟨5, by decide⟩)
    have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
    have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
    have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
    have hr3 : Fin.rev (3 : Fin 4) = 0 := rfl
    intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first
      | exact absurd hpq (by decide)
      | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, hr3,
          hf01, hf02, hf03, hf12, hf13, hf23, sig4_witness]
    all_goals rfl
  refine ⟨hunl, ?_, ?_⟩
  · have hm : milnorThree (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness)
        (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (by decide) (by decide) = -1 := by
      have hemb : tripleOrderEmb (n := 3) 0 1 2 (by decide) (by decide) =
          RelEmbedding.refl (· ≤ ·) := by ext x; fin_cases x <;> rfl
      have h0 := milnorThree_borromeanBraid
      rw [milnorThree_def, milnorInvariant_def, hemb, forgetStrandsHom_refl,
        MonoidHom.id_apply] at h0
      rw [milnorThree_def, milnorInvariant_def, forget_dsb_net4_S1_012]
      exact h0
    rw [hm]
    decide
  · have hm : milnorThree (dsbPureBraid (n := 4) net4_S1 isSortingNetwork_net4_S1 sig4_witness)
        (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide) = 1 := by
      have hemb : tripleOrderEmb (n := 3) 0 1 2 (by decide) (by decide) =
          RelEmbedding.refl (· ≤ ·) := by ext x; fin_cases x <;> rfl
      have h0 := milnorThree_inv_borromeanBraid
      rw [milnorThree_def, milnorInvariant_def, hemb, forgetStrandsHom_refl,
        MonoidHom.id_apply] at h0
      rw [milnorThree_def, milnorInvariant_def, forget_dsb_net4_S1_123]
      exact h0
    rw [hm]
    decide

/-- **Section 5.4.1 (`S_3` example)**: the dynamic sorting braid `D(S_3, (+++---))` is unlinked. -/
theorem isUnlinked_dsb_net4_S3 :
    IsUnlinked (dsbPureBraid (n := 4) net4_S3 isSortingNetwork_net4_S3 sig4_S3) := by
  rw [isUnlinked_dsbPureBraid_iff (n := 4) net4_S3 isSortingNetwork_net4_S3 sig4_S3]
  have hf01 : firstCrossing isSortingNetwork_net4_S3 0 1 (by decide) = ⟨0, by decide⟩ :=
    (firstCrossing_eq_iff _ 0 1 (by decide) ⟨0, by decide⟩).mpr
      (by simpa using crossingPair_net4_S3 ⟨0, by decide⟩)
  have hf23 : firstCrossing isSortingNetwork_net4_S3 2 3 (by decide) = ⟨1, by decide⟩ :=
    (firstCrossing_eq_iff _ 2 3 (by decide) ⟨1, by decide⟩).mpr
      (by simpa using crossingPair_net4_S3 ⟨1, by decide⟩)
  have hf03 : firstCrossing isSortingNetwork_net4_S3 0 3 (by decide) = ⟨2, by decide⟩ :=
    (firstCrossing_eq_iff _ 0 3 (by decide) ⟨2, by decide⟩).mpr
      (by simpa using crossingPair_net4_S3 ⟨2, by decide⟩)
  have hf13 : firstCrossing isSortingNetwork_net4_S3 1 3 (by decide) = ⟨3, by decide⟩ :=
    (firstCrossing_eq_iff _ 1 3 (by decide) ⟨3, by decide⟩).mpr
      (by simpa using crossingPair_net4_S3 ⟨3, by decide⟩)
  have hf02 : firstCrossing isSortingNetwork_net4_S3 0 2 (by decide) = ⟨4, by decide⟩ :=
    (firstCrossing_eq_iff _ 0 2 (by decide) ⟨4, by decide⟩).mpr
      (by simpa using crossingPair_net4_S3 ⟨4, by decide⟩)
  have hf12 : firstCrossing isSortingNetwork_net4_S3 1 2 (by decide) = ⟨5, by decide⟩ :=
    (firstCrossing_eq_iff _ 1 2 (by decide) ⟨5, by decide⟩).mpr
      (by simpa using crossingPair_net4_S3 ⟨5, by decide⟩)
  have hr0 : Fin.rev (0 : Fin 4) = 3 := rfl
  have hr1 : Fin.rev (1 : Fin 4) = 2 := rfl
  have hr2 : Fin.rev (2 : Fin 4) = 1 := rfl
  have hr3 : Fin.rev (3 : Fin 4) = 0 := rfl
  intro p q hpq
  fin_cases p <;> fin_cases q <;>
    first
    | exact absurd hpq (by decide)
    | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, hr3,
        hf01, hf02, hf03, hf12, hf13, hf23, sig4_S3]
  all_goals rfl

end ExperimentalSmallN

end Papers.arxiv_2104_12715
