module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.TwoRowPfaffian
public import Papers.arxiv_2112_00792.TwoRowStraightening

import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pfaffian Straightening Law (Spanning)

This module proves the spanning half of the De Concini–Procesi (1976) straightening law for
Pfaffians (§2.6 of Andrews–Forbes, `arXiv:2112.00792`) over every commutative ring `R`:

* `IsStandardPfaffTab T`: `T` is a conjugate semistandard Young tableau (`IsConjSemistandard T`)
  whose rows all have even length.
* `pfaffMonomial R T`: the product of principal sub-Pfaffians `[T](X)` over the rows of `T`.
* `pfaffian_straightening_span`: every Pfaffian monomial `[T](X)` of even-row partition shape `σ`
  is an integer linear combination of standard Pfaffian monomials `[S](X)` of shape `τ ≥_lex σ`.
* `pfaffian_span_all`: the standard Pfaffian monomials span `MvPolynomial (StrictUpper m) R` as
  an `R`-module over every commutative ring `R`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Matrix

section PfaffianStraighteningDefs

/-- A tableau `T` is a *standard Pfaffian tableau* if it is conjugate semistandard and every row
has even length. -/
@[expose] def IsStandardPfaffTab {m : ℕ} (T : List (List (Fin m))) : Prop :=
  IsConjSemistandard T ∧ ∀ r ∈ T, r.length % 2 = 0

/-- The Pfaffian monomial `[T](X) ∈ R[X]` associated to a list of rows `T`: the product of the
principal sub-Pfaffians indexed by the rows of `T`. -/
@[expose] noncomputable def pfaffMonomial (R : Type*) [CommRing R] {m : ℕ}
    (T : List (List (Fin m))) : MvPolynomial (StrictUpper m) R :=
  (T.map (pfaffList (genericSkewMatrix R m))).prod

theorem pfaffMonomial_def (R : Type*) [CommRing R] {m : ℕ}
    (T : List (List (Fin m))) :
    pfaffMonomial R T = (T.map (pfaffList (genericSkewMatrix R m))).prod := rfl

theorem pfaffMonomial_nil (R : Type*) [CommRing R] {m : ℕ} :
    pfaffMonomial R (m := m) [] = 1 := rfl

theorem pfaffMonomial_cons (R : Type*) [CommRing R] {m : ℕ}
    (r : List (Fin m)) (T : List (List (Fin m))) :
    pfaffMonomial R (r :: T) = pfaffList (genericSkewMatrix R m) r * pfaffMonomial R T := rfl

theorem pfaffMonomial_append (R : Type*) [CommRing R] {m : ℕ}
    (T₁ T₂ : List (List (Fin m))) :
    pfaffMonomial R (T₁ ++ T₂) = pfaffMonomial R T₁ * pfaffMonomial R T₂ := by
  simp [pfaffMonomial]

theorem genericSkewMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (genericSkewMatrix R m).map (MvPolynomial.map f) = genericSkewMatrix S m := by
  ext i j
  simp only [Matrix.map_apply, genericSkewMatrix_def, Matrix.of_apply]
  split_ifs <;> simp

theorem map_pfaffList_genericSkew {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (r : List (Fin m)) :
    MvPolynomial.map f (pfaffList (genericSkewMatrix R m) r) =
      pfaffList (genericSkewMatrix S m) r := by
  rw [← pfaffList_map (MvPolynomial.map f), genericSkewMatrix_map]

theorem map_pfaffMonomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (T : List (List (Fin m))) :
    MvPolynomial.map f (pfaffMonomial R T) = pfaffMonomial S T := by
  induction T with
  | nil => simp [pfaffMonomial]
  | cons r tl ih =>
    simp only [pfaffMonomial_cons, map_mul, map_pfaffList_genericSkew, ih]

theorem pfaffList_pair_genericSkew (R : Type*) [CommRing R] {m : ℕ} {i j : Fin m} (hij : i < j) :
    pfaffList (genericSkewMatrix R m) [i, j] = MvPolynomial.X ⟨(i, j), hij⟩ := by
  rw [pfaffList_pair]
  simp [genericSkewMatrix_def, hij]

/-- Sorting a row `r` changes `pfaffList A r` by a sign `ε : ℤˣ`. -/
theorem pfaffList_mergeSort {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : IsAlternating A) (r : List (Fin m)) :
    ∃ ε : ℤˣ, pfaffList A r = ((ε : ℤ) : R) * pfaffList A (r.mergeSort (· ≤ ·)) :=
  pfaffList_perm hA (List.mergeSort_perm r (· ≤ ·)).symm

end PfaffianStraighteningDefs

section PfaffianStraighteningSpan

/-- Insert a single row `r` into a list of rows in non-increasing order of length, dropping
empty rows (whose Pfaffian is `1`). -/
private def insertRowPfaff {α : Type*} (r : List α) : List (List α) → List (List α)
  | [] => if r.length = 0 then [] else [r]
  | r' :: rest =>
    if r.length = 0 then r' :: rest
    else if r'.length ≤ r.length then r :: r' :: rest
    else r' :: insertRowPfaff r rest

/-- Insert a list of rows `rs` into a base list of rows in descending length order. -/
private def insertRowsPfaff {α : Type*} : List (List α) → List (List α) → List (List α)
  | [], base => base
  | r :: rs, base => insertRowPfaff r (insertRowsPfaff rs base)

private theorem pfaffMonomial_insertRowPfaff {R : Type*} [CommRing R] {m : ℕ}
    (r : List (Fin m)) (T : List (List (Fin m))) :
    pfaffMonomial R (insertRowPfaff r T) =
      pfaffList (genericSkewMatrix R m) r * pfaffMonomial R T := by
  induction T with
  | nil =>
    unfold insertRowPfaff
    split_ifs with h0
    · have hr : r = [] := List.eq_nil_of_length_eq_zero h0
      subst hr
      simp [pfaffMonomial, pfaffList_nil]
    · simp [pfaffMonomial]
  | cons hd tl ih =>
    unfold insertRowPfaff
    split_ifs with h0 hle
    · have hr : r = [] := List.eq_nil_of_length_eq_zero h0
      subst hr
      simp [pfaffList_nil]
    · simp [pfaffMonomial_cons]
    · simp only [pfaffMonomial_cons, ih]; ring

private theorem pfaffMonomial_insertRowsPfaff {R : Type*} [CommRing R] {m : ℕ}
    (rs T : List (List (Fin m))) :
    pfaffMonomial R (insertRowsPfaff rs T) = pfaffMonomial R rs * pfaffMonomial R T := by
  induction rs with
  | nil => simp [insertRowsPfaff, pfaffMonomial]
  | cons r rs ih =>
    simp only [insertRowsPfaff, pfaffMonomial_insertRowPfaff, ih, pfaffMonomial_cons]
    ring

private theorem mem_insertRowPfaff {α : Type*} (r : List α) (T : List (List α)) :
    ∀ x ∈ insertRowPfaff r T, x = r ∨ x ∈ T := by
  induction T with
  | nil =>
    intro x hx
    unfold insertRowPfaff at hx
    split_ifs at hx
    · cases hx
    · exact Or.inl (List.mem_singleton.1 hx)
  | cons hd tl ih =>
    intro x hx
    unfold insertRowPfaff at hx
    split_ifs at hx
    · exact Or.inr hx
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr hx'
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih x hx' with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ htl)

private theorem isPartition_insertRowPfaff {α : Type*} (r : List α) (T : List (List α))
    (hT : IsPartition (tabShape T)) :
    IsPartition (tabShape (insertRowPfaff r T)) := by
  induction T with
  | nil =>
    unfold insertRowPfaff
    split_ifs with h0
    · exact ⟨List.Pairwise.nil, by simp [tabShape_def]⟩
    · refine ⟨List.pairwise_singleton _ _, ?_⟩
      intro x hx
      simp only [tabShape_def, List.map_cons, List.map_nil, List.mem_singleton] at hx
      omega
  | cons hd tl ih =>
    unfold insertRowPfaff
    split_ifs with h0 hle
    · exact hT
    · refine ⟨List.pairwise_cons.2 ⟨?_, hT.1⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hxtl
        · exact hle
        · exact ((List.pairwise_cons.1 hT.1).1 x hxtl).trans hle
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · omega
        · exact hT.2 x hx'
    · have htlP : IsPartition (tabShape tl) :=
        ⟨(List.pairwise_cons.1 hT.1).2, fun x hx => hT.2 x (List.mem_cons_of_mem _ hx)⟩
      have ihtl := ih htlP
      refine ⟨List.pairwise_cons.2 ⟨?_, ihtl.1⟩, ?_⟩
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        rcases mem_insertRowPfaff r tl u hu with rfl | hutl
        · omega
        · exact (List.pairwise_cons.1 hT.1).1 u.length (List.mem_map_of_mem hutl)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hT.2 _ (List.mem_cons_self ..)
        · exact ihtl.2 x hx'

private theorem isPartition_insertRowsPfaff {α : Type*} (rs T : List (List α))
    (hT : IsPartition (tabShape T)) :
    IsPartition (tabShape (insertRowsPfaff rs T)) := by
  induction rs with
  | nil => exact hT
  | cons r rs ih => exact isPartition_insertRowPfaff r _ ih

private theorem even_insertRowsPfaff {α : Type*} (rs T : List (List α))
    (hrs : ∀ r ∈ rs, r.length % 2 = 0) (hT : ∀ r ∈ T, r.length % 2 = 0) :
    ∀ r ∈ insertRowsPfaff rs T, r.length % 2 = 0 := by
  induction rs with
  | nil => exact hT
  | cons r rs ih =>
    intro x hx
    rcases mem_insertRowPfaff r _ x hx with rfl | hrest
    · exact hrs x (List.mem_cons_self ..)
    · exact ih (fun y hy => hrs y (List.mem_cons_of_mem _ hy)) x hrest

private theorem sum_insertRowPfaff {α : Type*} (r : List α) (T : List (List α)) :
    (tabShape (insertRowPfaff r T)).sum = r.length + (tabShape T).sum := by
  induction T with
  | nil =>
    unfold insertRowPfaff
    split_ifs with h0
    · simp [tabShape_def, h0]
    · simp [tabShape_def]
  | cons hd tl ih =>
    unfold insertRowPfaff
    split_ifs with h0 hle
    · simp [tabShape_def, h0]
    · simp [tabShape_def]
    · simp only [tabShape_def, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem sum_insertRowsPfaff {α : Type*} (rs T : List (List α)) :
    (tabShape (insertRowsPfaff rs T)).sum = (tabShape rs).sum + (tabShape T).sum := by
  induction rs with
  | nil => simp [insertRowsPfaff, tabShape_def]
  | cons r rs ih =>
    rw [insertRowsPfaff, sum_insertRowPfaff, ih]
    simp only [tabShape_def, List.map_cons, List.sum_cons]
    omega

private theorem count_insertRowPfaff {α : Type*} (r : List α) (T : List (List α))
    (x : ℕ) (hx : 0 < x) :
    (tabShape (insertRowPfaff r T)).count x =
      (if r.length = x then 1 else 0) + (tabShape T).count x := by
  induction T with
  | nil =>
    unfold insertRowPfaff
    by_cases h0 : r.length = 0
    · have hne : (0 : ℕ) ≠ x := by omega
      simp [h0, hne, tabShape_def]
    · simp only [h0, ↓reduceIte, tabShape_def, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  | cons hd tl ih =>
    unfold insertRowPfaff
    by_cases h0 : r.length = 0
    · have hne : (0 : ℕ) ≠ x := by omega
      simp [h0, hne]
    · simp only [h0, ↓reduceIte]
      by_cases hle : hd.length ≤ r.length
      · simp only [hle, ↓reduceIte, tabShape_def, List.map_cons, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      · simp only [hle, ↓reduceIte, tabShape_def, List.map_cons, List.count_cons, beq_iff_eq]
        rw [show (List.map List.length (insertRowPfaff r tl)).count x =
          (if r.length = x then 1 else 0) + (List.map List.length tl).count x from ih]
        split_ifs <;> omega

private theorem count_insertRowsPfaff {α : Type*} (rs T : List (List α)) (x : ℕ) (hx : 0 < x) :
    (tabShape (insertRowsPfaff rs T)).count x = (tabShape rs).count x + (tabShape T).count x := by
  induction rs with
  | nil => simp [insertRowsPfaff, tabShape_def]
  | cons r rs ih =>
    rw [insertRowsPfaff, count_insertRowPfaff r _ x hx, ih]
    simp only [tabShape_def, List.map_cons, List.count_cons, beq_iff_eq]
    split_ifs <;> omega

/-- Replacing two adjacent rows `a, c` (`c.length ≤ a.length`) in a partition by any list `newRows`
containing a row strictly longer than `a` strictly increases the shape in lexicographic order. -/
private theorem shapeLt_replace_two_rows_pfaff {α : Type*}
    (pref suf newRows : List (List α)) (a c : List α)
    (hpart : IsPartition (tabShape (pref ++ a :: c :: suf)))
    (hlong : ∃ u ∈ newRows, a.length < u.length) :
    ShapeLt (tabShape (pref ++ a :: c :: suf))
      (tabShape (insertRowsPfaff newRows (pref ++ suf))) := by
  let oldL := tabShape (pref ++ a :: c :: suf)
  let baseL := tabShape (pref ++ suf)
  let newL := tabShape (insertRowsPfaff newRows (pref ++ suf))
  have hps_part : IsPartition baseL := by
    have hsub : baseL.Sublist oldL := by
      simp only [baseL, oldL, tabShape_def, List.map_append, List.map_cons]
      exact List.Sublist.append_left
        (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _
    exact ⟨hpart.1.sublist hsub, fun x hx => hpart.2 x (hsub.subset hx)⟩
  have hnew_part : IsPartition newL := isPartition_insertRowsPfaff newRows (pref ++ suf) hps_part
  have hc_le : c.length ≤ a.length := by
    have hpw := hpart.1
    simp only [tabShape_def, List.map_append, List.map_cons] at hpw
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 c.length (List.mem_cons_self ..)
  -- Pick `M` = maximum length in `newRows`.
  obtain ⟨u₀, hu₀_mem, hu₀_gt⟩ := hlong
  have hne : tabShape newRows ≠ [] := by
    intro hnil
    have : u₀.length ∈ tabShape newRows := List.mem_map_of_mem hu₀_mem
    simp [hnil] at this
  have hex_max : ∃ M ∈ tabShape newRows, ∀ y ∈ tabShape newRows, y ≤ M := by
    suffices h : ∀ l : List ℕ, l ≠ [] → ∃ M ∈ l, ∀ y ∈ l, y ≤ M from h (tabShape newRows) hne
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _
      cases xs with
      | nil => exact ⟨x, List.mem_cons_self .., fun y hy => by simp at hy; omega⟩
      | cons y ys =>
        obtain ⟨M', hM'_mem, hM'_max⟩ := ih (by simp)
        by_cases hle : x ≤ M'
        · refine ⟨M', List.mem_cons_of_mem _ hM'_mem, fun z hz => ?_⟩
          rcases List.mem_cons.1 hz with rfl | hz'
          · exact hle
          · exact hM'_max z hz'
        · refine ⟨x, List.mem_cons_self .., fun z hz => ?_⟩
          rcases List.mem_cons.1 hz with rfl | hz'
          · exact le_rfl
          · exact (hM'_max z hz').trans (by omega)
  obtain ⟨M, hM_mem, hM_max⟩ := hex_max
  have hM_gt : a.length < M :=
    lt_of_lt_of_le hu₀_gt (hM_max u₀.length (List.mem_map_of_mem hu₀_mem))
  have hcount_gt : ∀ x > M, oldL.count x ≤ newL.count x := by
    intro x hx
    have hold : oldL.count x = baseL.count x := by
      simp only [oldL, baseL, tabShape_def, List.map_append, List.map_cons, List.count_append,
        List.count_cons, beq_iff_eq]
      have h1 : a.length ≠ x := by omega
      have h2 : c.length ≠ x := by omega
      simp [h1, h2]
    rw [hold, show newL.count x = (tabShape newRows).count x + baseL.count x from
      count_insertRowsPfaff newRows (pref ++ suf) x (by omega)]
    omega
  have hcount_eq : oldL.count M < newL.count M := by
    have hold : oldL.count M = baseL.count M := by
      simp only [oldL, baseL, tabShape_def, List.map_append, List.map_cons, List.count_append,
        List.count_cons, beq_iff_eq]
      have h1 : a.length ≠ M := by omega
      have h2 : c.length ≠ M := by omega
      simp [h1, h2]
    have hpos : 0 < (tabShape newRows).count M := List.count_pos_iff.2 hM_mem
    rw [hold, show newL.count M = (tabShape newRows).count M + baseL.count M from
      count_insertRowsPfaff newRows (pref ++ suf) M (by omega)]
    omega
  have hdesc_lex : ∀ (L₁ L₂ : List ℕ) (K : ℕ),
      L₁.Pairwise (· ≥ ·) → L₂.Pairwise (· ≥ ·) →
      (∀ x > K, L₁.count x ≤ L₂.count x) →
      L₁.count K < L₂.count K →
      List.Lex (· < ·) L₁ L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ K _ _ _ hlt
      cases L₂ with
      | nil => simp at hlt
      | cons y ys => exact List.Lex.nil
    | cons x xs ih =>
      intro L₂ K h1 h2 hgt hlt
      cases L₂ with
      | nil => simp at hlt
      | cons y ys =>
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact List.Lex.rel hxy
        · refine List.Lex.cons
            (ih ys K (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2 ?_ ?_)
          · intro z hz
            have := hgt z hz
            simp only [List.count_cons, beq_iff_eq] at this
            split_ifs at this <;> omega
          · simp only [List.count_cons, beq_iff_eq] at hlt
            split_ifs at hlt <;> omega
        · have hx_not_in : x ∉ y :: ys := by
            intro hm
            rcases List.mem_cons.1 hm with rfl | hys
            · exact lt_irrefl _ hyx
            · have := (List.pairwise_cons.1 h2).1 x hys; omega
          have hcnt0 : (y :: ys).count x = 0 := List.count_eq_zero.2 hx_not_in
          have hcnt1 : 0 < (x :: xs).count x := by simp
          have hx_le : x ≤ K := by
            by_contra hxK
            have := hgt x (not_le.1 hxK); omega
          have hK_not_in : K ∉ y :: ys := by
            intro hm
            rcases List.mem_cons.1 hm with rfl | hys
            · omega
            · have := (List.pairwise_cons.1 h2).1 K hys; omega
          have hK0 : (y :: ys).count K = 0 := List.count_eq_zero.2 hK_not_in
          omega
  exact hdesc_lex oldL newL M hpart.1 hnew_part.1 hcount_gt hcount_eq

private def boundedEvenPartitions (D B : ℕ) : Set (List ℕ) :=
  {σ | IsPartition σ ∧ σ.sum = D ∧ (∀ x ∈ σ, x ≤ B) ∧ ∀ x ∈ σ, x % 2 = 0}

private theorem finite_boundedEvenPartitions (D B : ℕ) : (boundedEvenPartitions D B).Finite := by
  have hsub : boundedEvenPartitions D B ⊆
      {σ : List ℕ | σ.length ≤ D ∧ ∀ x ∈ σ, x < B + 1} := by
    intro σ ⟨hpart, hsum, hle, heven⟩
    refine ⟨?_, fun x hx => Nat.lt_succ_of_le (hle x hx)⟩
    have h1 : σ.length ≤ σ.sum := by
      clear hsum hle heven
      induction σ with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.sum_cons]
        have ha : 0 < a := hpart.2 a (List.mem_cons_self ..)
        have hih := ih
          ⟨(List.pairwise_cons.1 hpart.1).2, fun x hx => hpart.2 x (List.mem_cons_of_mem _ hx)⟩
        omega
    omega
  let enc (σ : {σ : List ℕ // σ.length ≤ D ∧ ∀ x ∈ σ, x < B + 1}) :
      Σ k : Fin (D + 1), Fin (k : ℕ) → Fin (B + 1) :=
    ⟨⟨σ.1.length, Nat.lt_succ_of_le σ.2.1⟩,
      fun i => ⟨σ.1[i], σ.2.2 _ (List.getElem_mem _)⟩⟩
  have henc_inj : Function.Injective enc := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    apply Subtype.ext
    have hlen : a.length = b.length := by
      have := congrArg (fun p => (p.1 : ℕ)) hEq; simpa [enc] using this
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have h1 : ∀ (k₁ k₂ : Fin (D + 1)) (hk : k₁ = k₂)
        (f₁ : Fin (k₁ : ℕ) → Fin (B + 1)) (f₂ : Fin (k₂ : ℕ) → Fin (B + 1)),
        HEq f₁ f₂ → ∀ (i : ℕ) (h1 : i < k₁) (h2 : i < k₂),
          (f₁ ⟨i, h1⟩ : ℕ) = (f₂ ⟨i, h2⟩ : ℕ) := by
      rintro k _ rfl f _ hheq i h1 h2; cases eq_of_heq hheq; rfl
    exact h1 _ _ (Fin.ext hlen) _ _ (Sigma.mk.inj_iff.1 hEq).2 i hi₁ hi₂
  exact (Set.finite_coe_iff.1 (Finite.of_injective enc henc_inj)).subset hsub

private theorem finite_pfaffTableaux_of_shape {m : ℕ} (σ : List ℕ) :
    {T : List (List (Fin m)) | tabShape T = σ}.Finite := by
  induction σ with
  | nil =>
    have hEq : {T : List (List (Fin m)) | tabShape T = []} = {[]} := by
      ext T; simp [tabShape_def]
    rw [hEq]; exact Set.finite_singleton _
  | cons k σ' ih =>
    have hrow : {r : List (Fin m) | r.length = k}.Finite := by
      let f : (Fin k → Fin m) → List (Fin m) := List.ofFn
      have hsub : {r : List (Fin m) | r.length = k} ⊆ Set.range f := by
        intro r hr
        have hr' : r.length = k := hr
        refine ⟨fun i => r[i.1]'(hr'.symm ▸ i.2), ?_⟩
        apply List.ext_getElem (by simp [f, hr'])
        intro i hi₁ hi₂; simp [f]
      exact (Set.finite_range f).subset hsub
    have hsub : {T : List (List (Fin m)) | tabShape T = k :: σ'} ⊆
        (fun p : List (Fin m) × List (List (Fin m)) => p.1 :: p.2) ''
          ({r : List (Fin m) | r.length = k} ×ˢ
            {T' : List (List (Fin m)) | tabShape T' = σ'}) := by
      intro T hT
      cases T with
      | nil => simp [tabShape_def] at hT
      | cons r T' =>
        have hT' : r.length :: tabShape T' = k :: σ' := by simpa [tabShape_def] using hT
        exact ⟨(r, T'), ⟨(List.cons.inj hT').1, (List.cons.inj hT').2⟩, rfl⟩
    exact ((hrow.prod ih).image _).subset hsub

private theorem wf_on_finite_pfaff {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {S : Set α} (hS : S.Finite) :
    WellFounded (fun a b : S => r a.1 b.1) := by
  have : Finite S := hS.to_subtype
  have : Std.Irrefl (fun a b : S => r a.1 b.1) := ⟨fun a => hirr a.1⟩
  have : IsTrans S (fun a b : S => r a.1 b.1) := ⟨fun a b c => htrans a.1 b.1 c.1⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

private theorem list_lex_irrefl_pfaff {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) : ∀ l : List α, ¬ List.Lex r l l
  | [], h => by cases h
  | a :: l, h => by
    cases h with
    | rel hlt => exact hirr a hlt
    | cons hrest => exact list_lex_irrefl_pfaff hirr l hrest

private theorem list_lex_trans_pfaff {α : Type*} {r : α → α → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Lex r l₁ l₂ → List.Lex r l₂ l₃ → List.Lex r l₁ l₃
  | [], _, _ :: _, _, _ => List.Lex.nil
  | [], [], [], _, h => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | a :: l₁, b :: l₂, c :: l₃, h1, h2 => by
    cases h1 with
    | rel hab =>
      cases h2 with
      | rel hbc => exact List.Lex.rel (htrans a b c hab hbc)
      | cons _ => exact List.Lex.rel hab
    | cons h1' =>
      cases h2 with
      | rel hbc => exact List.Lex.rel hbc
      | cons h2' => exact List.Lex.cons (list_lex_trans_pfaff htrans h1' h2')

private theorem pfaffMonomial_sort_rows {m : ℕ} (T : List (List (Fin m))) :
    pfaffMonomial ℤ T = 0 ∨
    ∃ (ε : ℤˣ) (T' : List (List (Fin m))),
      tabShape T' = tabShape T ∧
      (∀ r ∈ T', r.Pairwise (· < ·)) ∧
      pfaffMonomial ℤ T = ((ε : ℤ) : MvPolynomial (StrictUpper m) ℤ) * pfaffMonomial ℤ T' := by
  induction T with
  | nil =>
    exact Or.inr ⟨1, [], rfl, by simp, by simp [pfaffMonomial]⟩
  | cons r tl ih =>
    by_cases hnd : r.Nodup
    · rcases pfaffList_mergeSort (genericSkewMatrix_isAlternating ℤ m) r with ⟨εr, hεr⟩
      rcases ih with h0 | ⟨εtl, T', hsh, hinc, hEq⟩
      · left; rw [pfaffMonomial_cons, h0, mul_zero]
      · right
        refine ⟨εr * εtl, r.mergeSort (· ≤ ·) :: T', ?_, ?_, ?_⟩
        · rw [tabShape_def, List.map_cons, (List.mergeSort_perm r (· ≤ ·)).length_eq]
          exact congrArg (r.length :: ·) hsh
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact pairwise_lt_mergeSort hnd
          · exact hinc x hx'
        · rw [pfaffMonomial_cons, pfaffMonomial_cons, hεr, hEq]
          push_cast; ring
    · left
      rw [pfaffMonomial_cons,
        pfaffList_eq_zero_of_not_nodup (genericSkewMatrix_isAlternating ℤ m) hnd, zero_mul]

/-- Predicate: `f ∈ ℤ[X]` is an integer linear combination of standard Pfaffian monomials of shape
`τ ≥_lex σ`. -/
private def IsStdPfaffSpan {m : ℕ} (σ : List ℕ) (f : MvPolynomial (StrictUpper m) ℤ) : Prop :=
  ∃ L : List (ℤ × List (List (Fin m))),
    (∀ t ∈ L, IsStandardPfaffTab t.2 ∧ ShapeLe σ (tabShape t.2)) ∧
    f = (L.map fun t => (t.1 : MvPolynomial (StrictUpper m) ℤ) * pfaffMonomial ℤ t.2).sum

private theorem isStdPfaffSpan_zero {m : ℕ} (σ : List ℕ) :
    IsStdPfaffSpan (m := m) σ 0 := ⟨[], by simp, by simp⟩

private theorem isStdPfaffSpan_add {m : ℕ} {σ : List ℕ}
    {f g : MvPolynomial (StrictUpper m) ℤ}
    (hf : IsStdPfaffSpan σ f) (hg : IsStdPfaffSpan σ g) :
    IsStdPfaffSpan σ (f + g) := by
  rcases hf with ⟨L₁, hL₁, rfl⟩
  rcases hg with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁ ++ L₂, ?_, by simp⟩
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hL₁ t h
  · exact hL₂ t h

private theorem isStdPfaffSpan_smul {m : ℕ} {σ : List ℕ} (c : ℤ)
    {f : MvPolynomial (StrictUpper m) ℤ} (hf : IsStdPfaffSpan σ f) :
    IsStdPfaffSpan σ ((c : MvPolynomial (StrictUpper m) ℤ) * f) := by
  rcases hf with ⟨L, hL, rfl⟩
  refine ⟨L.map fun t => (c * t.1, t.2), ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
    exact hL t' ht'
  · clear hL
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih, Int.cast_mul, mul_assoc]

private theorem isStdPfaffSpan_mono {m : ℕ} {σ τ : List ℕ} (h : ShapeLe σ τ)
    {f : MvPolynomial (StrictUpper m) ℤ} (hf : IsStdPfaffSpan τ f) :
    IsStdPfaffSpan σ f := by
  rcases hf with ⟨L, hL, rfl⟩
  exact ⟨L, fun t ht => ⟨(hL t ht).1, shapeLe_trans h (hL t ht).2⟩, rfl⟩

/-- **Pfaffian straightening theorem (spanning, over `ℤ`)**:
Every Pfaffian monomial `[T](X)` of even-row partition shape `σ` is an integer linear combination
of standard Pfaffian monomials `[S](X)` of shape `τ ≥_lex σ`. -/
theorem pfaffian_straightening_span_int {m : ℕ} (T : List (List (Fin m)))
    (hpart : IsPartition (tabShape T)) (heven : ∀ r ∈ T, r.length % 2 = 0) :
    ∃ L : List (ℤ × List (List (Fin m))),
      (∀ t ∈ L, IsStandardPfaffTab t.2 ∧ ShapeLe (tabShape T) (tabShape t.2)) ∧
      pfaffMonomial ℤ T =
        (L.map fun t => (t.1 : MvPolynomial (StrictUpper m) ℤ) * pfaffMonomial ℤ t.2).sum := by
  let D := (tabShape T).sum
  let B := m
  have hzero_of_gt : ∀ (T₀ : List (List (Fin m))),
      (∃ x ∈ tabShape T₀, B < x) → pfaffMonomial ℤ T₀ = 0 := by
    intro T₀ ⟨x, hx, hgt⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hnd : ¬ r.Nodup := by
      intro hnd
      have hcard := List.toFinset_card_of_nodup hnd
      have hle : r.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      simp only [Fintype.card_fin] at hle
      omega
    have hpf0 : pfaffList (genericSkewMatrix ℤ m) r = 0 :=
      pfaffList_eq_zero_of_not_nodup (genericSkewMatrix_isAlternating ℤ m) hnd
    exact List.prod_eq_zero (hpf0 ▸ List.mem_map_of_mem hr)
  have hnot_css_adj : ∀ (T₀ : List (List (Fin m))) (hT₀_part : IsPartition (tabShape T₀)),
      (∀ r ∈ T₀, r.Pairwise (· < ·)) → ¬ IsConjSemistandard T₀ →
      ∃ (i : ℕ) (hi : i + 1 < T₀.length) (k : ℕ) (hk : k < (T₀[i + 1]'hi).length),
        (T₀[i + 1]'hi)[k]'hk < (T₀[i]'(by omega))[k]'(by
          have hpw := List.pairwise_iff_getElem.1 hT₀_part.1
          have := hpw i (i + 1) (by simp [tabShape_def]; omega) (by simp [tabShape_def]; omega)
            (Nat.lt_succ_self i)
          simp only [tabShape_def, List.getElem_map] at this; omega) := by
    intro T₀ hT₀_part hinc hnot
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨hT₀_part, hinc, ?_⟩
    intro i j hi hj hij k hk₁ hk₂
    have hind : ∀ (d : ℕ) (i : ℕ) (hi : i < T₀.length) (hid : i + d < T₀.length)
        (k : ℕ) (hk : k < (T₀[i + d]'hid).length),
        (T₀[i]'hi)[k]'(by
          have hpw := List.pairwise_iff_getElem.1 hT₀_part.1
          by_cases hd0 : d = 0
          · subst hd0; exact hk
          · have := hpw i (i + d) (by simp [tabShape_def]; omega) (by simp [tabShape_def]; omega)
              (by omega)
            simp only [tabShape_def, List.getElem_map] at this; omega) ≤ (T₀[i + d]'hid)[k]'hk := by
      intro d
      induction d with
      | zero => intro i hi hid k hk; exact le_rfl
      | succ d ih =>
        intro i hi hid k hk
        have hstep := hall (i + d) (by omega) k (by simpa [Nat.add_assoc] using hk)
        have hprev := ih i hi (by omega) k (by
          have hpw := List.pairwise_iff_getElem.1 hT₀_part.1
          have := hpw (i + d) (i + d + 1) (by simp [tabShape_def]; omega)
            (by simp [tabShape_def]; omega)
            (Nat.lt_succ_self _)
          simp only [tabShape_def, List.getElem_map] at this
          have hk' : k < (T₀[i + d + 1]'(by omega)).length := by simpa [Nat.add_assoc] using hk
          omega)
        exact le_trans hprev (by simpa [Nat.add_assoc] using hstep)
    have hd_eq : i + (j - i) = j := Nat.add_sub_of_le hij
    have hres := hind (j - i) i hi (by omega) k (by simpa [hd_eq] using hk₂)
    simpa [hd_eq] using hres
  -- Outer WF induction on reverse-lex over `boundedEvenPartitions D B`.
  have hwf_shape : WellFounded (fun τ σ : boundedEvenPartitions D B => ShapeLt σ.1 τ.1) :=
    wf_on_finite_pfaff (r := fun τ σ => ShapeLt σ τ)
      (fun a => list_lex_irrefl_pfaff (fun _ => lt_irrefl _) a)
      (fun _ _ _ h1 h2 => list_lex_trans_pfaff (r := (· < ·)) (fun _ _ _ => lt_trans) h2 h1)
      (finite_boundedEvenPartitions D B)
  have hmain : ∀ σ : boundedEvenPartitions D B,
      ∀ (T₀ : List (List (Fin m))),
        tabShape T₀ = σ.1 → IsStdPfaffSpan σ.1 (pfaffMonomial ℤ T₀) := by
    intro σ
    induction σ using hwf_shape.induction with
    | h σ ih_shape =>
      have hlarger : ∀ (T' : List (List (Fin m))),
          IsPartition (tabShape T') → (tabShape T').sum = D →
          (∀ r ∈ T', r.length % 2 = 0) → ShapeLt σ.1 (tabShape T') →
          IsStdPfaffSpan σ.1 (pfaffMonomial ℤ T') := by
        intro T' hT'_part hT'_sum hT'_even hlt
        by_cases hbd : ∀ x ∈ tabShape T', x ≤ B
        · have hmem : tabShape T' ∈ boundedEvenPartitions D B :=
            ⟨hT'_part, hT'_sum, hbd, fun x hx => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact hT'_even r hr⟩
          exact isStdPfaffSpan_mono (Or.inr hlt)
            (ih_shape ⟨tabShape T', hmem⟩ hlt T' rfl)
        · push Not at hbd
          rw [hzero_of_gt T' hbd]
          exact isStdPfaffSpan_zero _
      -- Inner WF induction on lex order of tableaux of shape `σ.1`.
      have hwf_T : WellFounded (fun T₁ T₂ : {T' : List (List (Fin m)) | tabShape T' = σ.1} =>
          List.Lex (List.Lex (· < ·)) T₁.1 T₂.1) :=
        wf_on_finite_pfaff
          (list_lex_irrefl_pfaff (list_lex_irrefl_pfaff (fun _ => lt_irrefl _)))
          (fun _ _ _ h1 h2 =>
            list_lex_trans_pfaff (r := List.Lex (· < ·))
              (fun _ _ _ a b =>
                list_lex_trans_pfaff (r := (· < ·)) (fun _ _ _ => lt_trans) a b) h1 h2)
          (finite_pfaffTableaux_of_shape σ.1)
      have hall_inc : ∀ (T₀ : {T' : List (List (Fin m)) | tabShape T' = σ.1}),
          (∀ r ∈ T₀.1, r.Pairwise (· < ·)) →
          IsStdPfaffSpan σ.1 (pfaffMonomial ℤ T₀.1) := by
        intro T₀
        induction T₀ using hwf_T.induction with
        | h T₀ ih_T =>
          intro hincT
          have hT₀_part : IsPartition (tabShape T₀.1) := T₀.2.symm ▸ σ.2.1
          have hT₀_even : ∀ r ∈ T₀.1, r.length % 2 = 0 := fun r hr =>
            σ.2.2.2.2 r.length (T₀.2 ▸ List.mem_map_of_mem hr)
          by_cases hcss : IsConjSemistandard T₀.1
          · exact ⟨[(1, T₀.1)], fun t ht => by
              rcases List.mem_singleton.1 ht with rfl
              exact ⟨⟨hcss, hT₀_even⟩, T₀.2.symm ▸ shapeLe_refl σ.1⟩, by simp⟩
          · rcases hnot_css_adj T₀.1 hT₀_part hincT hcss with ⟨i, hi, k, hk, hviol⟩
            let a := T₀.1[i]'(by omega)
            let c := T₀.1[i + 1]'hi
            have ha_even : a.length % 2 = 0 := hT₀_even a (List.getElem_mem _)
            have hc_even : c.length % 2 = 0 := hT₀_even c (List.getElem_mem _)
            let p := a.length / 2
            let q := c.length / 2
            have ha_len : a.length = 2 * p := by omega
            have hc_len : c.length = 2 * q := by omega
            have hc_le_a : c.length ≤ a.length := by
              have hpw := List.pairwise_iff_getElem.1 hT₀_part.1
              have h1 := hpw i (i + 1) (by simp [tabShape_def]; omega)
                (by simp [tabShape_def]; omega)
                (Nat.lt_succ_self i)
              simpa [tabShape_def, a, c] using h1
            have hq_le_p : q ≤ p := by omega
            have hk' : k < 2 * q := hc_len ▸ hk
            obtain ⟨L₁, L₂, hL₁, hL₂, hEq2⟩ := twoRow_pfaffian_straightening a c ha_len hc_len
              hq_le_p hk' (hincT a (List.getElem_mem _)) (hincT c (List.getElem_mem _)) hviol
            have hEq_mat := hEq2 (genericSkewMatrix ℤ m) (genericSkewMatrix_isAlternating ℤ m)
            let T_pref := T₀.1.take i
            let T_suf := T₀.1.drop (i + 2)
            have hT₀_split : T₀.1 = T_pref ++ a :: c :: T_suf := by
              have h1 : T₀.1.drop i = a :: T₀.1.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
              have h2 : T₀.1.drop (i + 1) = c :: T_suf := List.drop_eq_getElem_cons hi
              rw [← List.take_append_drop i T₀.1, h1, h2]
            have hpm_split : pfaffMonomial ℤ T₀.1 =
                pfaffMonomial ℤ T_pref *
                  (pfaffList (genericSkewMatrix ℤ m) a * pfaffList (genericSkewMatrix ℤ m) c) *
                  pfaffMonomial ℤ T_suf := by
              conv_lhs => rw [hT₀_split]
              rw [pfaffMonomial_append, pfaffMonomial_cons, pfaffMonomial_cons]; ring
            rw [hpm_split, hEq_mat, mul_add, add_mul]
            refine isStdPfaffSpan_add ?_ ?_
            · -- Part 1: every term in `L₁` has strictly lex-smaller `T' <_{lex} T₀` of same shape!
              clear hEq2 hEq_mat hpm_split
              induction L₁ with
              | nil => simp [isStdPfaffSpan_zero]
              | cons t tl ih =>
                have ht := hL₁ t (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
                refine isStdPfaffSpan_add ?_ (ih fun x hx => hL₁ x (List.mem_cons_of_mem _ hx))
                by_cases hndc : t.2.2.Nodup
                · rcases pfaffList_mergeSort (genericSkewMatrix_isAlternating ℤ m) t.2.2
                    with ⟨εc, hεc⟩
                  let c' := t.2.2.mergeSort (· ≤ ·)
                  let T' := T_pref ++ t.2.1 :: c' :: T_suf
                  have hT'_sh : tabShape T' = σ.1 := by
                    rw [← T₀.2, hT₀_split]
                    simp [T', tabShape_def, ht.1, ha_len, c',
                      (List.mergeSort_perm t.2.2 (· ≤ ·)).length_eq, ht.2.1, hc_len]
                  have hT'_inc : ∀ r ∈ T', r.Pairwise (· < ·) := by
                    intro r hr
                    simp only [T', List.mem_append, List.mem_cons] at hr
                    rcases hr with hr | rfl | rfl | hr
                    · exact hincT r (List.mem_of_mem_take hr)
                    · exact ht.2.2.1
                    · exact pairwise_lt_mergeSort hndc
                    · exact hincT r (List.mem_of_mem_drop hr)
                  have hT'_lex : List.Lex (List.Lex (· < ·)) T' T₀.1 := by
                    rw [hT₀_split]
                    have happ : ∀ (P : List (List (Fin m))) (l₁ l₂ : List (List (Fin m))),
                        List.Lex (List.Lex (· < ·)) l₁ l₂ →
                        List.Lex (List.Lex (· < ·)) (P ++ l₁) (P ++ l₂) := by
                      intro P l₁ l₂ h
                      induction P with
                      | nil => exact h
                      | cons x xs ihP => exact List.Lex.cons ihP
                    exact happ T_pref _ _ (List.Lex.rel ht.2.2.2)
                  have hpm_T' : pfaffMonomial ℤ T_pref *
                      ((t.1 : MvPolynomial (StrictUpper m) ℤ) *
                        pfaffList (genericSkewMatrix ℤ m) t.2.1 *
                        pfaffList (genericSkewMatrix ℤ m) t.2.2) *
                      pfaffMonomial ℤ T_suf =
                      ((t.1 * (εc : ℤ) : ℤ) : MvPolynomial (StrictUpper m) ℤ) *
                        pfaffMonomial ℤ T' := by
                    have hp1 : pfaffMonomial ℤ T' =
                        pfaffMonomial ℤ T_pref *
                          (pfaffList (genericSkewMatrix ℤ m) t.2.1 *
                            pfaffList (genericSkewMatrix ℤ m) c') *
                          pfaffMonomial ℤ T_suf := by
                      rw [pfaffMonomial_append, pfaffMonomial_cons, pfaffMonomial_cons]; ring
                    rw [hp1, hεc, Int.cast_mul]; ring
                  rw [hpm_T']
                  exact isStdPfaffSpan_smul _ (ih_T ⟨T', hT'_sh⟩ hT'_lex hT'_inc)
                · rw [pfaffList_eq_zero_of_not_nodup (genericSkewMatrix_isAlternating ℤ m) hndc,
                    mul_zero, mul_zero, zero_mul]
                  exact isStdPfaffSpan_zero _
            · -- Part 2: every term in `L₂` has strictly larger shape `τ >_lex σ`!
              clear hEq2 hEq_mat hpm_split
              induction L₂ with
              | nil => simp [isStdPfaffSpan_zero]
              | cons t tl ih =>
                have ht := hL₂ t (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
                refine isStdPfaffSpan_add ?_ (ih fun x hx => hL₂ x (List.mem_cons_of_mem _ hx))
                let T_base := T_pref ++ T_suf
                let T_new := insertRowsPfaff t.2 T_base
                have hpm_new : pfaffMonomial ℤ T_pref *
                    ((t.1 : MvPolynomial (StrictUpper m) ℤ) *
                      (t.2.map (pfaffList (genericSkewMatrix ℤ m))).prod) *
                    pfaffMonomial ℤ T_suf =
                    (t.1 : MvPolynomial (StrictUpper m) ℤ) * pfaffMonomial ℤ T_new := by
                  have h1 : pfaffMonomial ℤ T_new =
                      pfaffMonomial ℤ t.2 * pfaffMonomial ℤ T_base :=
                    pfaffMonomial_insertRowsPfaff t.2 T_base
                  rw [h1, pfaffMonomial_append]
                  change pfaffMonomial ℤ T_pref * ((t.1 : MvPolynomial (StrictUpper m) ℤ) *
                    pfaffMonomial ℤ t.2) * pfaffMonomial ℤ T_suf = _
                  ring
                rw [hpm_new]
                have hbase_part : IsPartition (tabShape T_base) := by
                  have hsub : (tabShape T_base).Sublist σ.1 := by
                    rw [← T₀.2, hT₀_split]
                    simp only [T_base, tabShape_def, List.map_append, List.map_cons]
                    exact List.Sublist.append_left
                      (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))) _
                  exact ⟨σ.2.1.1.sublist hsub, fun x hx => σ.2.1.2 x (hsub.subset hx)⟩
                have hbase_even : ∀ r ∈ T_base, r.length % 2 = 0 := by
                  intro r hr
                  rcases List.mem_append.1 hr with h1 | h2
                  · exact hT₀_even r (List.mem_of_mem_take h1)
                  · exact hT₀_even r (List.mem_of_mem_drop h2)
                refine isStdPfaffSpan_smul t.1 (hlarger T_new
                  (isPartition_insertRowsPfaff t.2 T_base hbase_part) ?_
                  (even_insertRowsPfaff t.2 T_base ht.1 hbase_even) ?_)
                · rw [show (tabShape T_new).sum = (tabShape t.2).sum + (tabShape T_base).sum from
                    sum_insertRowsPfaff t.2 T_base]
                  have hsum_old : D = a.length + c.length + (tabShape T_base).sum := by
                    rw [← σ.2.2.1, ← T₀.2, hT₀_split]
                    simp only [T_base, tabShape_def, List.map_append, List.map_cons,
                      List.sum_append,
                      List.sum_cons]
                    omega
                  have htsum : (tabShape t.2).sum = 2 * p + 2 * q := ht.2.2
                  omega
                · rw [← T₀.2, hT₀_split]
                  have hlong : ∃ u ∈ t.2, a.length < u.length := by
                    cases hrows : t.2 with
                    | nil =>
                      have := ht.2.1
                      simp [hrows] at this
                    | cons u us =>
                      have hu := ht.2.1
                      simp only [hrows, List.headD_cons] at hu
                      exact ⟨u, List.mem_cons_self .., by omega⟩
                  exact shapeLt_replace_two_rows_pfaff T_pref T_suf t.2 a c
                    (hT₀_split ▸ hT₀_part) hlong
      -- Reduce arbitrary `T₀` of shape `σ` to row-increasing via `pfaffMonomial_sort_rows`.
      intro T₀ hT₀
      rcases pfaffMonomial_sort_rows T₀ with h0 | ⟨ε, T', hsh, hinc, hEq⟩
      · rw [h0]; exact isStdPfaffSpan_zero _
      · rw [hEq]
        exact isStdPfaffSpan_smul ε (hall_inc ⟨T', hsh.trans hT₀⟩ hinc)
  by_cases hbd : ∀ x ∈ tabShape T, x ≤ B
  · exact hmain ⟨tabShape T, hpart, rfl, hbd, fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact heven r hr⟩ T rfl
  · push Not at hbd
    rw [hzero_of_gt T hbd]
    exact isStdPfaffSpan_zero _

/-- **Pfaffian straightening theorem (spanning, over any commutative ring `R`)**:
Every Pfaffian monomial `[T](X)` of even-row partition shape `σ` is an integer linear combination
of standard Pfaffian monomials `[S](X)` of shape `τ ≥_lex σ`. -/
theorem pfaffian_straightening_span {R : Type*} [CommRing R] {m : ℕ}
    (T : List (List (Fin m)))
    (hpart : IsPartition (tabShape T)) (heven : ∀ r ∈ T, r.length % 2 = 0) :
    ∃ L : List (ℤ × List (List (Fin m))),
      (∀ t ∈ L, IsStandardPfaffTab t.2 ∧ ShapeLe (tabShape T) (tabShape t.2)) ∧
      pfaffMonomial R T =
        (L.map fun t => (t.1 : MvPolynomial (StrictUpper m) R) * pfaffMonomial R t.2).sum := by
  rcases pfaffian_straightening_span_int T hpart heven with ⟨L, hL, hEq⟩
  refine ⟨L, hL, ?_⟩
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hEq
  rw [map_pfaffMonomial] at hmap
  rw [hmap]
  clear hL hEq hmap
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast, map_pfaffMonomial, ih]

/-- Every polynomial `f ∈ R[X]` on the generic skew-symmetric matrix `X` is an `R`-linear
combination of standard Pfaffian monomials. -/
theorem pfaffian_span_all {R : Type*} [CommRing R] {m : ℕ}
    (f : MvPolynomial (StrictUpper m) R) :
    ∃ L : List (R × List (List (Fin m))),
      (∀ t ∈ L, IsStandardPfaffTab t.2) ∧
      f = (L.map fun t => MvPolynomial.C t.1 * pfaffMonomial R t.2).sum := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨L₁, hL₁, rfl⟩
    rcases hq with ⟨L₂, hL₂, rfl⟩
    refine ⟨L₁ ++ L₂, fun t ht => ?_, by simp⟩
    rcases List.mem_append.1 ht with h | h
    · exact hL₁ t h
    · exact hL₂ t h
  | monomial e c =>
    -- Express `monomial e 1` as a Pfaffian monomial of 2-element rows.
    have hex_mon : ∃ T : List (List (Fin m)),
        IsPartition (tabShape T) ∧ (∀ r ∈ T, r.length % 2 = 0) ∧
        MvPolynomial.monomial e (1 : R) = pfaffMonomial R T := by
      induction e using Finsupp.induction with
      | zero =>
        exact ⟨[], ⟨List.Pairwise.nil, by simp [tabShape_def]⟩, by simp, by simp [pfaffMonomial]⟩
      | single_add p k e' hp hk ih =>
        rcases ih with ⟨T', hpart', heven', hEq'⟩
        have hmon : MvPolynomial.monomial (Finsupp.single p k + e') (1 : R) =
            (MvPolynomial.X p) ^ k * MvPolynomial.monomial e' 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hmon, hEq']
        let rows := List.replicate k [p.1.1, p.1.2]
        have hrows_pm : pfaffMonomial R rows = (MvPolynomial.X p) ^ k := by
          simp only [rows, pfaffMonomial, List.map_replicate, List.prod_replicate,
            pfaffList_pair_genericSkew R p.2]
        let T := insertRowsPfaff rows T'
        refine ⟨T, isPartition_insertRowsPfaff rows T' hpart',
          even_insertRowsPfaff rows T' (fun r hr => by
            have := List.eq_of_mem_replicate hr; subst this; simp) heven', ?_⟩
        rw [pfaffMonomial_insertRowsPfaff, hrows_pm]
    rcases hex_mon with ⟨T, hpart, heven, hmon⟩
    rcases pfaffian_straightening_span (R := R) T hpart heven with ⟨L, hL, hEq⟩
    refine ⟨L.map fun t => (c * (t.1 : R), t.2), ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
      exact (hL t' ht').1
    · have hc1 : MvPolynomial.monomial e c = MvPolynomial.C c * MvPolynomial.monomial e 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hc1, hmon, hEq]
      clear hL hEq hmon hpart heven hc1
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih, map_mul, map_intCast, mul_assoc]

/-- Any product of a `2k`-Pfaffian with a polynomial `g ∈ R[X]` lies in the `R`-span of standard
Pfaffian monomials of width at least `2k`. -/
theorem pfaffian_mul_span_width {R : Type*} [CommRing R] {m : ℕ}
    (r : List (Fin m)) (hr_even : r.length % 2 = 0) (hr_pos : 0 < r.length)
    (g : MvPolynomial (StrictUpper m) R) :
    ∃ L : List (R × List (List (Fin m))),
      (∀ t ∈ L, IsStandardPfaffTab t.2 ∧ r.length ≤ tabWidth t.2) ∧
      pfaffList (genericSkewMatrix R m) r * g =
        (L.map fun t => MvPolynomial.C t.1 * pfaffMonomial R t.2).sum := by
  rcases pfaffian_span_all g with ⟨Lg, hLg, rfl⟩
  induction Lg with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons hd tl ih =>
    rcases ih (fun t ht => hLg t (List.mem_cons_of_mem _ ht)) with ⟨Ltl, hLtl, hEq_tl⟩
    have hhd : IsStandardPfaffTab hd.2 := hLg hd (List.mem_cons_self ..)
    let T := insertRowPfaff r hd.2
    have hT_part : IsPartition (tabShape T) := isPartition_insertRowPfaff r hd.2 hhd.1.1
    have hT_even : ∀ row ∈ T, row.length % 2 = 0 := fun row hrow => by
      rcases mem_insertRowPfaff r hd.2 row hrow with rfl | hmem
      · exact hr_even
      · exact hhd.2 row hmem
    have hr_le_head : r.length ≤ (tabShape T).headD 0 := by
      have hr_mem : r.length ∈ tabShape T := by
        have hcnt : (tabShape T).count r.length = 1 + (tabShape hd.2).count r.length := by
          dsimp only [T]
          rw [count_insertRowPfaff r hd.2 r.length hr_pos]
          simp
        exact List.count_pos_iff.1 (by omega)
      cases hsh : tabShape T with
      | nil => simp [hsh] at hr_mem
      | cons a as =>
        simp only [List.headD_cons]
        rw [hsh] at hr_mem
        rcases List.mem_cons.1 hr_mem with rfl | hmem'
        · exact le_rfl
        · exact (List.pairwise_cons.1 (hsh ▸ hT_part.1)).1 r.length hmem'
    rcases pfaffian_straightening_span (R := R) T hT_part hT_even with ⟨Lhd, hLhd, hEq_hd⟩
    refine ⟨(Lhd.map fun t => (hd.1 * (t.1 : R), t.2)) ++ Ltl, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with h1 | h2
      · rcases List.mem_map.1 h1 with ⟨t', ht', rfl⟩
        refine ⟨(hLhd t' ht').1, ?_⟩
        have htw : (tabShape t'.2).headD 0 = tabWidth t'.2 := by
          cases t'.2 <;> simp [tabShape_def, tabWidth_def]
        exact htw ▸ hr_le_head.trans (headD_le_of_shapeLe (hLhd t' ht').2)
      · exact hLtl t h2
    · simp only [List.map_cons, List.sum_cons, mul_add, List.map_append, List.sum_append,
        ← hEq_tl]
      congr 1
      have h1 : pfaffList (genericSkewMatrix R m) r * (MvPolynomial.C hd.1 * pfaffMonomial R hd.2) =
          MvPolynomial.C hd.1 * pfaffMonomial R T := by
        rw [pfaffMonomial_insertRowPfaff]; ring
      rw [h1, hEq_hd]
      clear hLhd hEq_hd h1 hEq_tl hLtl hhd hT_part hT_even hr_le_head hLg
      induction Lhd with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons, mul_add, ihu, map_mul, map_intCast, mul_assoc]

end PfaffianStraighteningSpan

end Papers.arxiv_2112_00792
