module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hothem, "Extending higher Bruhat
   orders to non-longest words in $S_n$", arXiv:2105.15181, https://arxiv.org/abs/2105.15181.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15181.Section2Realizable

/-!
# Reduced-Expression Graph Isomorphism (`DGH:cor:RexGraph`, `arXiv:2105.15181v1`)

Formalization of Corollary `DGH:cor:RexGraph` (`MSthm.tex`, lines
488--493) from Daniel Hothem, *Extending Higher Bruhat Orders to non-longest words in $S_n$*
(`arXiv:2105.15181v1`), proving that the flip graph on `HigherBruhatOrder Finset.univ 2`
(`B(n, 2)`) is isomorphic to `(TauCeti.permCoxeterSystem n).commGraph Fin.revPerm`:

* `coxeterMatrixA_eq_two_iff`, `coxeterMatrixA_eq_three_iff`, `isBraidMoveOfLen_A_two_or_three`.
* `elemEquivOne_of_isBraidMoveOfLen_two`, `isBraidMoveOfLen_two_of_elemEquivOne`,
  `elemEquiv_iff_minorSetoid_comm`, `higherBruhatTwoEquivCommQuot`.
* `isBraidMoveOfLen_three_of_packetFlip`, `flipGraph_adj_of_isBraidMoveOfLen_three`,
  `higherBruhatTwoFlipGraphIsoCommGraph`, `higherBruhat_two_rexGraph_theorem`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat TauCeti TauCeti.BraidGroup

section RexGraph

/-- Two generators `i, j : Fin m` of type `A` have Coxeter entry `2` iff `|i - j| ≥ 2`. -/
theorem coxeterMatrixA_eq_two_iff {m : ℕ} (i j : Fin m) :
    CoxeterMatrix.A m i j = 2 ↔ i.val + 1 < j.val ∨ j.val + 1 < i.val := by
  rw [TauCeti.coxeterMatrixA_apply]; split_ifs with h1 h2
  · subst h1; simp
  · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩
  · have : i.val ≠ j.val := fun e ↦ h1 (Fin.ext e); simp only [true_iff]; omega

/-- Two generators `i, j : Fin m` of type `A` have Coxeter entry `3` iff `|i - j| = 1`. -/
theorem coxeterMatrixA_eq_three_iff {m : ℕ} (i j : Fin m) :
    CoxeterMatrix.A m i j = 3 ↔ j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  rw [TauCeti.coxeterMatrixA_apply]; split_ifs with h1 h2
  · subst h1; simp
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (by omega) h2⟩

/-- Every genuine braid move in a type-`A` Coxeter matrix has length `2` or `3`. -/
theorem isBraidMoveOfLen_A_two_or_three {m len : ℕ} {u v : List (Fin m)}
    (h : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) len u v) : len = 2 ∨ len = 3 := by
  obtain ⟨_, _, i, j, hij, rfl, _⟩ := CoxeterSystem.isBraidMoveOfLen_iff.mp h
  have := (CoxeterMatrix.isSimplyLaced_iff (CoxeterMatrix.A m)).mp
    (CoxeterMatrix.isSimplyLaced_A m) i j
  have := (CoxeterMatrix.A m).off_diagonal i j hij; omega

private lemma isBraidMoveOfLen_A_two_iff {m : ℕ} {u v : List (Fin m)} :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 2 u v ↔
      ∃ pre suf : List (Fin m), ∃ i j : Fin m, (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
        u = pre ++ [i, j] ++ suf ∧ v = pre ++ [j, i] ++ suf := by
  rw [CoxeterSystem.isBraidMoveOfLen_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨pre, suf, i, j, _, hM, _, rfl, rfl⟩
    exact ⟨pre, suf, i, j, (coxeterMatrixA_eq_two_iff i j).mp hM,
      by simp [CoxeterSystem.leftBraidWord_def, hM],
      by simp [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A m).symmetric j i ▸ hM]⟩
  · rintro ⟨pre, suf, i, j, hd, rfl, rfl⟩; have hM := (coxeterMatrixA_eq_two_iff i j).mpr hd
    exact ⟨pre, suf, i, j, fun e ↦ by subst e; omega, hM, by decide,
      by simp [CoxeterSystem.leftBraidWord_def, hM],
      by simp [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A m).symmetric j i ▸ hM]⟩

private lemma isBraidMoveOfLen_A_three_iff {m : ℕ} {u v : List (Fin m)} :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 u v ↔
      ∃ pre suf : List (Fin m), ∃ i j : Fin m, (j.val = i.val + 1 ∨ i.val = j.val + 1) ∧
        u = pre ++ [i, j, i] ++ suf ∧ v = pre ++ [j, i, j] ++ suf := by
  rw [CoxeterSystem.isBraidMoveOfLen_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨pre, suf, i, j, _, hM, _, rfl, rfl⟩
    exact ⟨pre, suf, i, j, (coxeterMatrixA_eq_three_iff i j).mp hM,
      by simp [CoxeterSystem.leftBraidWord_def, hM],
      by simp [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A m).symmetric j i ▸ hM]⟩
  · rintro ⟨pre, suf, i, j, ha, rfl, rfl⟩; have hM := (coxeterMatrixA_eq_three_iff i j).mpr ha
    exact ⟨pre, suf, i, j, fun e ↦ by subst e; omega, hM, by decide,
      by simp [CoxeterSystem.leftBraidWord_def, hM],
      by simp [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A m).symmetric j i ▸ hM]⟩

private lemma isBraidMoveOfLen_eq_pair {B : Type*} {M : CoxeterMatrix B} {len : ℕ}
    {u v : List B} (hu : u.length = 2) (h : CoxeterSystem.IsBraidMoveOfLen M len u v) :
    len = 2 ∧ ∃ i j : B, M i j = 2 ∧ u = [i, j] ∧ v = [j, i] := by
  have hge := h.two_le
  obtain ⟨pre, suf, i, j, _, hM, _, rfl, rfl⟩ := CoxeterSystem.isBraidMoveOfLen_iff.mp h
  have hlen : pre.length + (len + suf.length) = 2 := by simpa [hM, Nat.add_assoc] using hu
  obtain ⟨rfl, rfl, rfl⟩ : len = 2 ∧ pre = [] ∧ suf = [] :=
    ⟨by omega, List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
  exact ⟨rfl, i, j, hM, by simp [CoxeterSystem.leftBraidWord_def, hM],
    by simp [CoxeterSystem.leftBraidWord_def, M.symmetric j i ▸ hM]⟩

private lemma braidEquivalent_length_two {B : Type*} {M : CoxeterMatrix B} {u v : List B}
    (hu : u.length = 2) (h : CoxeterSystem.BraidEquivalent M u v) :
    u = v ∨ CoxeterSystem.IsBraidMoveOfLen M 2 u v := by
  refine (CoxeterSystem.BraidEquivalent.induction_on
    (P := fun x y ↦ x.length = y.length ∧
      (x.length = 2 → x = y ∨ CoxeterSystem.IsBraidMoveOfLen M 2 x y)) h
    (fun hab ↦ ⟨hab.length_eq, fun hx ↦ ?_⟩)
    (fun _ ↦ ⟨rfl, fun _ ↦ Or.inl rfl⟩)
    (fun ih ↦ ⟨ih.1.symm, fun hy ↦ (ih.2 (ih.1.trans hy)).imp Eq.symm fun hm ↦ hm.symm⟩)
    (fun ih1 ih2 ↦ ⟨ih1.1.trans ih2.1, fun hx ↦ ?_⟩)).2 hu
  · rcases hab.eq_or_exists_isBraidMoveOfLen with rfl | ⟨len, hlen⟩
    · exact Or.inl rfl
    · obtain ⟨rfl, _⟩ := isBraidMoveOfLen_eq_pair hx hlen; exact Or.inr hlen
  · rcases ih1.2 hx with rfl | hm1
    · exact ih2.2 hx
    · rcases ih2.2 (ih1.1.symm.trans hx) with rfl | hm2
      · exact Or.inr hm1
      · obtain ⟨_, i, j, _, rfl, hmid⟩ := isBraidMoveOfLen_eq_pair hx hm1
        obtain ⟨_, i', j', _, hmid', rfl⟩ := isBraidMoveOfLen_eq_pair (ih1.1.symm.trans hx) hm2
        have heq := hmid.symm.trans hmid'
        obtain ⟨rfl, rfl⟩ : j = i' ∧ i = j' :=
          ⟨(List.cons.inj heq).1, (List.cons.inj (List.cons.inj heq).2).1⟩
        exact Or.inl rfl

private lemma not_braidMove2_of_braid3_A {m : ℕ} {i j : Fin m} {z : List (Fin m)}
    (hM : CoxeterMatrix.A m i j = 3)
    (h2 : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 2 [i, j, i] z) : False := by
  obtain ⟨pre, suf, a, b, _, hM2, _, heq, _⟩ := CoxeterSystem.isBraidMoveOfLen_iff.mp h2
  have hlen : pre.length + (2 + suf.length) = 3 := by
    have := congrArg List.length heq; simpa [hM2, Nat.add_assoc] using this.symm
  rw [show CoxeterSystem.leftBraidWord (CoxeterMatrix.A m) a b = [a, b] by
    simp [CoxeterSystem.leftBraidWord_def, hM2]] at heq
  rcases pre with _ | ⟨_, _ | _⟩
  · obtain ⟨rfl, htl⟩ := List.cons.inj heq; obtain ⟨rfl, _⟩ := List.cons.inj htl; omega
  · obtain ⟨_, htl⟩ := List.cons.inj heq; obtain ⟨rfl, htl2⟩ := List.cons.inj htl
    obtain ⟨rfl, _⟩ := List.cons.inj htl2
    have := (CoxeterMatrix.A m).symmetric i j ▸ hM; omega
  · simp only [List.length_cons] at hlen; omega

private lemma isBraidMoveOfLen_three_length_three_A {m : ℕ} {x y : List (Fin m)}
    (hx : x.length = 3) (h3 : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 x y) :
    ∃ i j : Fin m, CoxeterMatrix.A m i j = 3 ∧ x = [i, j, i] ∧ y = [j, i, j] := by
  obtain ⟨pre, suf, i, j, _, hM, _, rfl, rfl⟩ := CoxeterSystem.isBraidMoveOfLen_iff.mp h3
  have hlen : pre.length + (3 + suf.length) = 3 := by simpa [hM, Nat.add_assoc] using hx
  obtain ⟨rfl, rfl⟩ : pre = [] ∧ suf = [] :=
    ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
  exact ⟨i, j, hM, by simp [CoxeterSystem.leftBraidWord_def, hM],
    by simp [CoxeterSystem.leftBraidWord_def, (CoxeterMatrix.A m).symmetric j i ▸ hM]⟩

private lemma braidEquivalent_length_three_A {m : ℕ} {u v : List (Fin m)} (hu : u.length = 3)
    (h : CoxeterSystem.BraidEquivalent (CoxeterMatrix.A m) u v) :
    Relation.EqvGen (CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 2) u v ∨
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 u v := by
  let R2 := Relation.EqvGen (CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 2)
  have hno2 : ∀ {a b : List (Fin m)}, R2 a b → ∀ {i j : Fin m}, CoxeterMatrix.A m i j = 3 →
      (a = [i, j, i] → b = [i, j, i]) ∧ (b = [i, j, i] → a = [i, j, i]) := by
    intro a b hr; induction hr with
    | rel x y hxy =>
      intro i j hM; exact ⟨fun hx ↦ False.elim (not_braidMove2_of_braid3_A hM (hx ▸ hxy)),
        fun hy ↦ False.elim (not_braidMove2_of_braid3_A hM (hy ▸ hxy.symm))⟩
    | refl _ => intro _ _ _; exact ⟨id, id⟩
    | symm _ _ _ ih => intro i j hM; exact (ih hM).symm
    | trans _ _ _ _ _ ih1 ih2 =>
      intro i j hM; exact ⟨fun hx ↦ (ih2 hM).1 ((ih1 hM).1 hx),
        fun hz ↦ (ih1 hM).2 ((ih2 hM).2 hz)⟩
  refine (CoxeterSystem.BraidEquivalent.induction_on
    (P := fun x y ↦ x.length = y.length ∧
      (x.length = 3 → R2 x y ∨ CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 x y)) h
    (fun hab ↦ ⟨hab.length_eq, fun hx ↦ ?_⟩)
    (fun _ ↦ ⟨rfl, fun _ ↦ Or.inl (.refl _)⟩)
    (fun ih ↦ ⟨ih.1.symm, fun hy ↦ (ih.2 (ih.1.trans hy)).imp (.symm _ _) fun hm ↦ hm.symm⟩)
    (fun ih1 ih2 ↦ ⟨ih1.1.trans ih2.1, fun hx ↦ ?_⟩)).2 hu
  · rcases hab.eq_or_exists_isBraidMoveOfLen with rfl | ⟨len, hlen⟩
    · exact Or.inl (.refl _)
    · rcases isBraidMoveOfLen_A_two_or_three hlen with rfl | rfl
      · exact Or.inl (.rel _ _ hlen)
      · exact Or.inr hlen
  · rcases ih1.2 hx with hr1 | hm1 <;> rcases ih2.2 (ih1.1.symm.trans hx) with hr2 | hm2
    · exact Or.inl (.trans _ _ _ hr1 hr2)
    · obtain ⟨i, j, hM, hy, _⟩ := isBraidMoveOfLen_three_length_three_A (ih1.1.symm.trans hx) hm2
      rw [(hno2 hr1 hM).2 hy, ← hy]; exact Or.inr hm2
    · obtain ⟨i, j, hM, _, hy⟩ := isBraidMoveOfLen_three_length_three_A hx hm1
      have hM' : CoxeterMatrix.A m j i = 3 := (CoxeterMatrix.A m).symmetric j i ▸ hM
      rw [(hno2 hr2 hM').1 hy, ← hy]; exact Or.inr hm1
    · obtain ⟨i, j, _, rfl, hmid⟩ := isBraidMoveOfLen_three_length_three_A hx hm1
      obtain ⟨i', j', _, hmid', rfl⟩ :=
        isBraidMoveOfLen_three_length_three_A (ih1.1.symm.trans hx) hm2
      have heq := hmid.symm.trans hmid'
      obtain ⟨rfl, rfl⟩ : j = i' ∧ i = j' :=
        ⟨(List.cons.inj heq).1, (List.cons.inj (List.cons.inj heq).2).1⟩
      exact Or.inl (.refl _)

private lemma transposition_inv {n : ℕ} (g : Fin (n - 1)) :
    (transposition g)⁻¹ = transposition g := inv_eq_of_mul_eq_one_right (transposition_mul_self g)

private lemma transposition_apply_of_ne {n : ℕ} {g : Fin (n - 1)} {x : Fin n}
    (h1 : x.val ≠ g.val) (h2 : x.val ≠ g.val + 1) : transposition g x = x := by
  rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff, h1, h2]

private lemma drop_append_of_length_le {β : Type*} {l₁ l₂ : List β} {n : ℕ}
    (h : l₁.length ≤ n) : (l₁ ++ l₂).drop n = l₂.drop (n - l₁.length) := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

private lemma split_getElem_eq {β : Type*} {L : List β} {s : ℕ} (mid : List β)
    (hs : s + mid.length ≤ L.length)
    (h : ∀ t (ht : t < mid.length), L[s + t]'(by omega) = mid[t]'ht) :
    L = L.take s ++ mid ++ L.drop (s + mid.length) := by
  have hmid : (L.drop s).take mid.length = mid :=
    List.ext_getElem (by simp; omega) fun t ht ht2 ↦ by
      simpa only [List.getElem_take, List.getElem_drop] using h t ht2
  conv_lhs =>
    rw [← List.take_append_drop s L, ← List.take_append_drop mid.length (L.drop s),
      List.drop_drop, ← List.append_assoc, hmid]

private lemma admTwo_getElem_split {n : ℕ}
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm)
    {pre u suf : List (Fin (n - 1))} (hω : ω.1 = pre ++ u ++ suf) {t : ℕ} (ht : t < u.length) :
    let cs := TauCeti.permCoxeterSystem n
    let v := cs.wordProd (u.drop (u.length - t))
    let g := u[u.length - 1 - t]'(by omega)
    let w := cs.wordProd suf
    ((admTwoEquivReducedWordLongest n).symm ω).toFinsetOrder.toList[suf.length + t]'(by
        rw [FinsetOrder.length_toList, ← length_reducedWord_revPerm ω, hω]
        simp [List.length_append]; omega) = {w⁻¹ (v⁻¹ (strand g)), w⁻¹ (v⁻¹ (strandSucc g))} := by
  intro cs v g w
  have hN : ((Finset.univ : Finset (Fin n)).powersetCard 2).card =
      pre.length + u.length + suf.length := by
    rw [← length_reducedWord_revPerm ω, hω]; simp [List.length_append]; omega
  set N := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  have hlen := length_reducedWord_revPerm ω
  have hg := admTwoEquivReducedWordLongest_symm_getElem n ω ⟨suf.length + t, by omega⟩
  have hi : ω.1[N - 1 - (suf.length + t)]'(by omega) = g := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hω, List.append_assoc,
      List.getElem?_append_right (by omega : pre.length ≤ N - 1 - (suf.length + t)),
      show N - 1 - (suf.length + t) - pre.length = u.length - 1 - t by omega,
      List.getElem?_append_left (by omega)]
  have hd : ω.1.drop (N - (suf.length + t)) = u.drop (u.length - t) ++ suf := by
    rw [show N - (suf.length + t) = pre.length + (u.length - t) by omega, hω, List.append_assoc,
      drop_append_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.drop_append_of_le_length (Nat.sub_le _ _)]
  have hdw : (cs.wordProd (ω.1.drop (N - (suf.length + t))))⁻¹ = w⁻¹ * v⁻¹ := by
    rw [hd, cs.wordProd_append, mul_inv_rev]
  dsimp only at hg; rw [hg, hi, hdw]; rfl

private lemma admTwo_split_of_wordProd_eq {n d : ℕ}
    (ω₁ ω₂ : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm)
    {pre u v suf : List (Fin (n - 1))} (hu : u.length = d) (hv : v.length = d)
    (h1 : ω₁.1 = pre ++ u ++ suf) (h2 : ω₂.1 = pre ++ v ++ suf)
    (hprod : (TauCeti.permCoxeterSystem n).wordProd u =
      (TauCeti.permCoxeterSystem n).wordProd v) :
    let ρ₁ := (admTwoEquivReducedWordLongest n).symm ω₁
    let ρ₂ := (admTwoEquivReducedWordLongest n).symm ω₂
    let s := suf.length
    s + d ≤ ρ₁.toFinsetOrder.toList.length ∧ s + d ≤ ρ₂.toFinsetOrder.toList.length ∧
    ρ₁.toFinsetOrder.toList.take s = ρ₂.toFinsetOrder.toList.take s ∧
    ρ₁.toFinsetOrder.toList.drop (s + d) = ρ₂.toFinsetOrder.toList.drop (s + d) := by
  intro ρ₁ ρ₂ s; let cs := TauCeti.permCoxeterSystem n
  have hN : ((Finset.univ : Finset (Fin n)).powersetCard 2).card =
      pre.length + d + suf.length := by
    rw [← length_reducedWord_revPerm ω₁, h1]; simp [List.length_append, hu]; omega
  set N := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  have hagree : ∀ j : Fin N, j.val < s ∨ s + d ≤ j.val →
      ρ₁.toFinsetOrder.toList[j.val]'(by rw [FinsetOrder.length_toList]; exact j.isLt) =
        ρ₂.toFinsetOrder.toList[j.val]'(by rw [FinsetOrder.length_toList]; exact j.isLt) := by
    intro j hj
    have hlen1 := length_reducedWord_revPerm ω₁; have hlen2 := length_reducedWord_revPerm ω₂
    rw [admTwoEquivReducedWordLongest_symm_getElem n ω₁ j,
      admTwoEquivReducedWordLongest_symm_getElem n ω₂ j]
    have hg : ω₁.1[N - 1 - j.val]'(by omega) = ω₂.1[N - 1 - j.val]'(by omega) := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, h1, h2]
      rcases hj with hj | hj
      · rw [List.getElem?_append_right (by simp [hu]; omega),
          List.getElem?_append_right (by simp [hv]; omega),
          List.length_append, List.length_append, hu, hv]
      · rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    have hdrop : cs.wordProd (ω₁.1.drop (N - j.val)) = cs.wordProd (ω₂.1.drop (N - j.val)) := by
      rcases hj with hj | hj
      · rw [h1, h2, drop_append_of_length_le (by simp [hu]; omega),
          drop_append_of_length_le (by simp [hv]; omega),
          List.length_append, List.length_append, hu, hv]
      · rw [h1, h2, List.append_assoc, List.append_assoc,
          List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
          cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, hprod]
    rw [hg, hdrop]
  have hl1 : ρ₁.toFinsetOrder.toList.length = N := ρ₁.toFinsetOrder.length_toList
  have hl2 : ρ₂.toFinsetOrder.toList.length = N := ρ₂.toFinsetOrder.length_toList
  refine ⟨by omega, by omega, List.ext_getElem (by simp [hl1, hl2]) fun i hi _ ↦ ?_,
    List.ext_getElem (by simp [hl1, hl2]) fun i hi _ ↦ ?_⟩
  · rw [List.length_take, min_eq_left (by omega)] at hi
    simpa only [List.getElem_take] using hagree ⟨i, by omega⟩ (Or.inl hi)
  · rw [List.length_drop, hl1] at hi; have hlt : s + d + i < N := by omega
    simpa only [List.getElem_drop] using hagree ⟨s + d + i, hlt⟩ (Or.inr (Nat.le_add_right _ _))

private lemma reducedWord_braidEquivalent_of_adm_agree_outside {n d : ℕ}
    (ρ₁ ρ₂ : AdmOrder (Finset.univ : Finset (Fin n)) 2)
    {pre' mid₁ mid₂ suf' : List (Finset (Fin n))} (hm1 : mid₁.length = d) (hm2 : mid₂.length = d)
    (h1 : ρ₁.toFinsetOrder.toList = pre' ++ mid₁ ++ suf')
    (h2 : ρ₂.toFinsetOrder.toList = pre' ++ mid₂ ++ suf') :
    let ω₁ := admTwoEquivReducedWordLongest n ρ₁; let ω₂ := admTwoEquivReducedWordLongest n ρ₂
    ∃ pre u v suf : List (Fin (n - 1)),
      u.length = d ∧ ω₁.1 = pre ++ u ++ suf ∧ ω₂.1 = pre ++ v ++ suf ∧
      CoxeterSystem.BraidEquivalent (CoxeterMatrix.A (n - 1)) u v := by
  intro ω₁ ω₂; let cs := TauCeti.permCoxeterSystem n
  have hs : pre'.length + d ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    rw [← ρ₁.toFinsetOrder.length_toList, h1]; simp [List.length_append, hm1]
  set N := ((Finset.univ : Finset (Fin n)).powersetCard 2).card
  let s := pre'.length; let k := N - s - d
  have hlen_ω1 : ω₁.1.length = N := length_reducedWord_revPerm ω₁
  have hlen_ω2 : ω₂.1.length = N := length_reducedWord_revPerm ω₂
  have hagree : ∀ r ≤ N, r ≤ k ∨ k + d ≤ r →
      cs.wordProd (ω₁.1.drop r) = cs.wordProd (ω₂.1.drop r) := fun r hr hrange ↦ by
    have hm : N - r ≤ N := Nat.sub_le N r
    have htf : (ρ₁.toFinsetOrder.toList.take (N - r)).toFinset =
        (ρ₂.toFinsetOrder.toList.take (N - r)).toFinset := by
      rcases hrange with hle | hge
      · have hdrop : ρ₁.toFinsetOrder.toList.drop (N - r) =
            ρ₂.toFinsetOrder.toList.drop (N - r) := by
          rw [h1, h2, drop_append_of_length_le (by simp [hm1]; omega),
            drop_append_of_length_le (by simp [hm2]; omega),
            List.length_append, List.length_append, hm1, hm2]
        have hset : ∀ f : FinsetOrder ((Finset.univ : Finset (Fin n)).powersetCard 2),
            (f.toList.take (N - r)).toFinset = (Finset.univ : Finset (Fin n)).powersetCard 2 \
              (f.toList.drop (N - r)).toFinset := fun f ↦ by
          ext x; have hnd : (f.toList.take (N - r) ++ f.toList.drop (N - r)).Nodup := by
            simpa [List.take_append_drop] using f.nodup
          simp only [List.mem_toFinset, Finset.mem_sdiff, ← f.mem_toList_iff]
          refine ⟨fun h ↦ ⟨List.mem_of_mem_take h,
            fun h2 ↦ (List.nodup_append.mp hnd).2.2 _ h _ h2 rfl⟩, fun ⟨hx, h2⟩ ↦ ?_⟩
          rw [← List.take_append_drop (N - r) f.toList, List.mem_append] at hx
          exact hx.resolve_right h2
        rw [hset, hset, hdrop]
      · rw [h1, h2, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    rw [admTwoEquivReducedWordLongest_take_invSet n ρ₁ (N - r) hm,
      admTwoEquivReducedWordLongest_take_invSet n ρ₂ (N - r) hm,
      show N - (N - r) = r by omega] at htf
    exact (permEquivAdmOne n).injective <| elemEquiv_one_iff_eq.mp <|
      (elemEquiv_iff_invSet_eq (le_refl 1)).mpr
        (by rw [permEquivAdmOne_apply, permEquivAdmOne_apply]; exact htf)
  have helem : ∀ (t : ℕ) (_ht : t < N), t < k ∨ k + d ≤ t →
      ω₁.1[t]'(by omega) = ω₂.1[t]'(by omega) := fun t _ hrange ↦ by
    have hw0 := hagree t (by omega) (hrange.imp Nat.le_of_lt id)
    rw [List.drop_eq_getElem_cons (by omega : t < ω₁.1.length),
      List.drop_eq_getElem_cons (by omega : t < ω₂.1.length),
      cs.wordProd_cons, cs.wordProd_cons, hagree (t + 1) (by omega) (by omega)] at hw0
    exact cs.simple_injective (mul_right_cancel hw0)
  have hpre : ω₁.1.take k = ω₂.1.take k := List.ext_getElem (by simp [hlen_ω1, hlen_ω2])
    fun t ht _ ↦ by
      rw [List.length_take, min_eq_left (by omega)] at ht
      simpa only [List.getElem_take] using helem t (by omega) (Or.inl ht)
  have hsuf : ω₁.1.drop (k + d) = ω₂.1.drop (k + d) := List.ext_getElem
    (by simp [hlen_ω1, hlen_ω2]) fun t ht _ ↦ by
      rw [List.length_drop, hlen_ω1] at ht
      simpa only [List.getElem_drop] using helem (k + d + t) (by omega) (Or.inr (by omega))
  have hprod : cs.wordProd ((ω₁.1.drop k).take d) = cs.wordProd ((ω₂.1.drop k).take d) := by
    have hw1 := hagree k (by omega) (Or.inl le_rfl)
    conv_lhs at hw1 => rw [← List.take_append_drop d (ω₁.1.drop k), List.drop_drop]
    conv_rhs at hw1 => rw [← List.take_append_drop d (ω₂.1.drop k), List.drop_drop]
    rw [cs.wordProd_append, cs.wordProd_append, hagree (k + d) (by omega) (Or.inr le_rfl)] at hw1
    exact mul_right_cancel hw1
  have hsp : ∀ L : List (Fin (n - 1)), L = L.take k ++ (L.drop k).take d ++ L.drop (k + d) :=
    fun L ↦ by rw [List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  refine ⟨ω₁.1.take k, (ω₁.1.drop k).take d, (ω₂.1.drop k).take d, ω₁.1.drop (k + d),
    by simp [hlen_ω1]; omega, hsp ω₁.1, ?_,
    TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs
      ((ω₁.2.1.drop k).take d) ((ω₂.2.1.drop k).take d) hprod⟩
  conv_lhs => rw [hsp ω₂.1, ← hpre, ← hsuf]

/-- Length-`2` braid moves on reduced words of `Fin.revPerm` map to `ElemEquivOne` steps. -/
theorem elemEquivOne_of_isBraidMoveOfLen_two {n : ℕ}
    {ω₁ ω₂ : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm}
    (h : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 2 ω₁.1 ω₂.1) :
    ElemEquivOne ((admTwoEquivReducedWordLongest n).symm ω₁)
      ((admTwoEquivReducedWordLongest n).symm ω₂) := by
  obtain ⟨pre, suf, i, j, hdisj, h1, h2⟩ := isBraidMoveOfLen_A_two_iff.mp h
  let cs := TauCeti.permCoxeterSystem n
  let ρ₁ := (admTwoEquivReducedWordLongest n).symm ω₁
  let ρ₂ := (admTwoEquivReducedWordLongest n).symm ω₂
  have hprod : cs.wordProd [i, j] = cs.wordProd [j, i] := by
    simpa [cs, TauCeti.permCoxeterSystem_wordProd] using
      transposition_mul_transposition_comm (by omega)
  obtain ⟨hs, hs2, htake, hdrop⟩ := admTwo_split_of_wordProd_eq ω₁ ω₂ (d := 2) rfl rfl h1 h2 hprod
  let w := cs.wordProd suf
  let a : Finset (Fin n) := {w⁻¹ (strand j), w⁻¹ (strandSucc j)}
  let b : Finset (Fin n) := {w⁻¹ (strand i), w⁻¹ (strandSucc i)}
  have hdisj_ab : Disjoint a b := Finset.disjoint_left.mpr fun x hxa hxb ↦ by
    have hx1 : w x = strand j ∨ w x = strandSucc j := by
      simpa [a, Finset.mem_insert, Finset.mem_singleton, Equiv.eq_symm_apply] using hxa
    have hx2 : w x = strand i ∨ w x = strandSucc i := by
      simpa [b, Finset.mem_insert, Finset.mem_singleton, Equiv.eq_symm_apply] using hxb
    rcases hx1 with h' | h' <;> rcases hx2 with h'' | h'' <;>
      have := congrArg Fin.val (h'.symm.trans h'') <;>
      simp only [val_strand, val_strandSucc] at this <;> omega
  have hns : ¬ SharePacket a b 2 := fun ⟨X, hX, haX, hbX⟩ ↦ by
    have hle := Finset.card_le_card (Finset.union_subset (mem_packet.mp haX).1
      (mem_packet.mp hbX).1)
    rw [Finset.card_union_of_disjoint hdisj_ab,
      (mem_packet.mp haX).2, (mem_packet.mp hbX).2, hX] at hle; omega
  have hfix : ∀ {g h : Fin (n - 1)}, (g.val + 1 < h.val ∨ h.val + 1 < g.val) →
      transposition g (strand h) = strand h ∧ transposition g (strandSucc h) = strandSucc h :=
    fun _ ↦ ⟨transposition_apply_of_ne (by simp; omega) (by simp; omega),
      transposition_apply_of_ne (by simp; omega) (by simp; omega)⟩
  refine ⟨ρ₁.toFinsetOrder.toList.take suf.length,
    ρ₁.toFinsetOrder.toList.drop (suf.length + 2), a, b,
    split_getElem_eq [a, b] hs fun t ht ↦ ?_,
    htake ▸ hdrop ▸ split_getElem_eq [b, a] hs2 fun t ht ↦ ?_, hns⟩
  · rcases t with _ | _ | t
    · simpa [ρ₁, a, w, cs] using admTwo_getElem_split ω₁ h1 (t := 0) (by simp)
    · simpa [ρ₁, b, w, cs, transposition_inv, (hfix hdisj.symm).1, (hfix hdisj.symm).2] using
        admTwo_getElem_split ω₁ h1 (t := 1) (by simp)
    · simp only [List.length_cons, List.length_nil] at ht; omega
  · rcases t with _ | _ | t
    · simpa [ρ₂, b, w, cs] using admTwo_getElem_split ω₂ h2 (t := 0) (by simp)
    · simpa [ρ₂, a, w, cs, transposition_inv, (hfix hdisj).1, (hfix hdisj).2] using
        admTwo_getElem_split ω₂ h2 (t := 1) (by simp)
    · simp only [List.length_cons, List.length_nil] at ht; omega

/-- Every `ElemEquivOne` step maps under `admTwoEquivReducedWordLongest` to a length-`2` braid
move on reduced words of `Fin.revPerm`. -/
theorem isBraidMoveOfLen_two_of_elemEquivOne {n : ℕ}
    {ρ₁ ρ₂ : AdmOrder (Finset.univ : Finset (Fin n)) 2} (h : ElemEquivOne ρ₁ ρ₂) :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 2
      (admTwoEquivReducedWordLongest n ρ₁).1 (admTwoEquivReducedWordLongest n ρ₂).1 := by
  obtain ⟨pre', suf', a, b, h1, h2, _⟩ := h
  obtain ⟨pre, u, v, suf, hu, hω1, hω2, hbraid⟩ :=
    reducedWord_braidEquivalent_of_adm_agree_outside ρ₁ ρ₂ (d := 2) rfl rfl h1 h2
  rcases braidEquivalent_length_two hu hbraid with rfl | huv
  · exfalso
    have hnd := List.nodup_append.mp (List.nodup_append.mp (h1 ▸ ρ₁.toFinsetOrder.nodup)).1
    have hρ : ρ₁ = ρ₂ := (admTwoEquivReducedWordLongest n).injective
      (Subtype.ext (hω1.trans hω2.symm))
    have hL : pre' ++ [a, b] ++ suf' = pre' ++ [b, a] ++ suf' := by rw [← h1, hρ, h2]
    exact (by simpa using (List.nodup_cons.mp hnd.2.1).1 : a ≠ b)
      (List.cons.inj (List.append_cancel_left (List.append_cancel_right hL))).1
  · rw [hω1, hω2]; exact (huv.append_left pre).append_right suf

/-- Elementary equivalence on `AdmOrder Finset.univ 2` matches the commutation-class setoid
`minorSetoid {m | m ≠ 2}` on reduced words for `Fin.revPerm`. -/
theorem elemEquiv_iff_minorSetoid_comm {n : ℕ}
    (ρ₁ ρ₂ : AdmOrder (Finset.univ : Finset (Fin n)) 2) :
    ElemEquiv ρ₁ ρ₂ ↔
      ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm).r
        (admTwoEquivReducedWordLongest n ρ₁) (admTwoEquivReducedWordLongest n ρ₂) := by
  let cs := TauCeti.permCoxeterSystem n; rw [cs.minorSetoid_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact Relation.EqvGen.refl _
    | @tail b c _ hstep ih =>
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ ⟨2, by simp, isBraidMoveOfLen_two_of_elemEquivOne hstep⟩)
  · have H : ∀ ω₁ ω₂ : cs.ReducedWord Fin.revPerm,
        Relation.EqvGen (fun x y : cs.ReducedWord Fin.revPerm ↦
          ∃ m, m ∉ ({m | m ≠ 2} : Set ℕ) ∧
            CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) m x.1 y.1) ω₁ ω₂ →
        ElemEquiv ((admTwoEquivReducedWordLongest n).symm ω₁)
          ((admTwoEquivReducedWordLongest n).symm ω₂) := fun ω₁ ω₂ hr ↦ by
      induction hr with
      | rel x y hxy =>
        obtain ⟨m, hm, hmove⟩ := hxy; obtain rfl : m = 2 := by simpa using hm
        exact Relation.ReflTransGen.single (elemEquivOne_of_isBraidMoveOfLen_two hmove)
      | refl => exact elemEquiv_refl _
      | symm _ _ _ ih => exact elemEquiv_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact elemEquiv_trans ih1 ih2
    simpa [(admTwoEquivReducedWordLongest n).left_inv ρ₁,
      (admTwoEquivReducedWordLongest n).left_inv ρ₂] using H _ _ h

/-- Bijection between `HigherBruhatOrder Finset.univ 2` and commutation classes of reduced
words for `Fin.revPerm`. -/
noncomputable def higherBruhatTwoEquivCommQuot (n : ℕ) :
    HigherBruhatOrder (Finset.univ : Finset (Fin n)) 2 ≃
      Quotient ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm) where
  toFun := Quotient.lift
    (fun ρ ↦ Quotient.mk ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm)
      (admTwoEquivReducedWordLongest n ρ))
    (fun _ _ h ↦ Quotient.sound ((elemEquiv_iff_minorSetoid_comm _ _).mp h))
  invFun := Quotient.lift
    (fun ω ↦ Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin n)) 2)
      ((admTwoEquivReducedWordLongest n).symm ω))
    (fun _ _ h ↦ Quotient.sound <| by
      change ElemEquiv _ _
      rw [elemEquiv_iff_minorSetoid_comm, (admTwoEquivReducedWordLongest n).apply_symm_apply,
        (admTwoEquivReducedWordLongest n).apply_symm_apply]; exact h)
  left_inv r := by
    induction r using Quotient.inductionOn with | h ρ =>
    exact congrArg (Quotient.mk _) ((admTwoEquivReducedWordLongest n).left_inv ρ)
  right_inv q := by
    induction q using Quotient.inductionOn with | _ ω =>
    exact congrArg (Quotient.mk _) ((admTwoEquivReducedWordLongest n).apply_symm_apply ω)

theorem higherBruhatTwoEquivCommQuot_def (n : ℕ) :
    ⇑(higherBruhatTwoEquivCommQuot n) = Quotient.lift
      (fun ρ ↦ Quotient.mk ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm)
        (admTwoEquivReducedWordLongest n ρ))
      (fun _ _ h ↦ Quotient.sound ((elemEquiv_iff_minorSetoid_comm _ _).mp h)) := by rfl

@[simp] theorem higherBruhatTwoEquivCommQuot_apply_mk (n : ℕ)
    (ρ : AdmOrder (Finset.univ : Finset (Fin n)) 2) :
    higherBruhatTwoEquivCommQuot n
        (Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin n)) 2) ρ) =
      Quotient.mk ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm)
        (admTwoEquivReducedWordLongest n ρ) := by
  rw [higherBruhatTwoEquivCommQuot_def, Quotient.lift_mk]

@[simp] theorem higherBruhatTwoEquivCommQuot_symm_apply_mk (n : ℕ)
    (ω : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm) :
    (higherBruhatTwoEquivCommQuot n).symm
        (Quotient.mk ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm) ω) =
      Quotient.mk (higherBruhatOrderSetoid (Finset.univ : Finset (Fin n)) 2)
        ((admTwoEquivReducedWordLongest n).symm ω) := by rfl

private lemma interval_three_split {β : Type*} [DecidableEq β] {S : Finset β}
    (fo : FinsetOrder S) {P : Finset β} (hPsub : P ⊆ S) (hPc : P.card = 3)
    (hint : fo.IsInterval P) :
    ∃ (s : ℕ) (u₀ u₁ u₂ : β), P = {u₀, u₁, u₂} ∧
      fo.toList = fo.toList.take s ++ [u₀, u₁, u₂] ++ fo.toList.drop (s + 3) := by
  let L := fo.toList.filter (fun x ↦ decide (x ∈ P))
  have hL_set : L.toFinset = P := by
    ext x; simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, fo.mem_toList_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPsub h, h⟩⟩
  have hLlen : L.length = 3 := by
    rw [← List.toFinset_card_of_nodup (fo.nodup.filter _), hL_set, hPc]
  obtain ⟨u₀, u₁, u₂, hLeq⟩ : ∃ u₀ u₁ u₂, L = [u₀, u₁, u₂] := by
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | _⟩⟩⟩ <;> simp at hLlen
    exact ⟨u₀, u₁, u₂, rfl⟩
  have hpw : ([u₀, u₁, u₂] : List β).Pairwise fo.lt := hLeq ▸ List.pairwise_iff_getElem.mpr
    fun i j hi hj hij ↦ List.pairwise_iff_getElem.mp
      (fo.pairwise_lt.filter (fun x ↦ decide (x ∈ P))) i j hi hj hij
  have ⟨i₀, i₁, hi0, _, hlt01, hu0, hu1⟩ : fo.lt u₀ u₁ :=
    List.rel_of_pairwise_cons hpw (by simp)
  have ⟨j₁, i₂, _, hi2, hlt12, hu1', hu2⟩ : fo.lt u₁ u₂ :=
    List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 (by simp)
  obtain rfl : i₁ = j₁ := fo.nodup.getElem_inj_iff.mp (hu1.trans hu1'.symm)
  have hPeq : P = {u₀, u₁, u₂} := by rw [← hL_set, hLeq]; simp
  have hmid : ∀ t, i₀ < t → t < i₂ → t = i₁ := fun t ht1 ht2 ↦ by
    have htP : fo.toList[t]'(by omega) ∈ P := hint (hPeq ▸ by simp) (hPeq ▸ by simp)
      ⟨i₀, t, hi0, by omega, ht1, hu0, rfl⟩ ⟨t, i₂, by omega, hi2, ht2, rfl, hu2⟩
    rw [hPeq] at htP; simp only [Finset.mem_insert, Finset.mem_singleton] at htP
    rcases htP with h | h | h
    · exact absurd (fo.nodup.getElem_inj_iff.mp (h.trans hu0.symm)) (by omega)
    · exact fo.nodup.getElem_inj_iff.mp (h.trans hu1.symm)
    · exact absurd (fo.nodup.getElem_inj_iff.mp (h.trans hu2.symm)) (by omega)
  have eq1 : i₁ = i₀ + 1 := by by_contra; have := hmid (i₀ + 1) (by omega) (by omega); omega
  have eq2 : i₂ = i₀ + 2 := by by_contra; have := hmid (i₁ + 1) (by omega) (by omega); omega
  subst eq1; subst eq2
  refine ⟨i₀, u₀, u₁, u₂, hPeq, split_getElem_eq [u₀, u₁, u₂] (by simp; omega) fun t ht ↦ ?_⟩
  rcases t with _ | _ | _ | t
  · exact hu0
  · exact hu1
  · exact hu2
  · simp only [List.length_cons, List.length_nil] at ht; omega

private lemma packetFlip_toList_of_split {α : Type*} [LinearOrder α]
    {V : Finset α} {ρ : AdmOrder V 2} {X : Finset α} (hX : X ∈ flippablePackets ρ)
    {pre suf : List (Finset α)} {u₀ u₁ u₂ : Finset α} (hP : packet X 2 = {u₀, u₁, u₂})
    (hsplit : ρ.toFinsetOrder.toList = pre ++ [u₀, u₁, u₂] ++ suf) :
    (packetFlip ρ hX).toFinsetOrder.toList = pre ++ [u₂, u₁, u₀] ++ suf := by
  let s := pre.length
  have hs : s + 2 < ρ.toFinsetOrder.toList.length := by rw [hsplit]; simp [s, List.length_append]
  have h01 : ρ.lt u₀ u₁ := ⟨s, s + 1, by omega, by omega, by omega,
    by simp [hsplit, List.append_assoc, s], by simp [hsplit, List.append_assoc, s]⟩
  have h12 : ρ.lt u₁ u₂ := ⟨s + 1, s + 2, by omega, by omega, by omega,
    by simp [hsplit, List.append_assoc, s], by simp [hsplit, List.append_assoc, s]⟩
  have h02 : ρ.lt u₀ u₂ := ρ.lt_trans h01 h12
  let fo₁ := ρ.toFinsetOrder.swapAdj (pre := pre) (suf := u₂ :: suf) (a := u₀) (b := u₁)
    (by simpa [List.append_assoc] using hsplit)
  have hfo₁ : fo₁.toList = pre ++ [u₁, u₀] ++ (u₂ :: suf) := rfl
  let fo₂ := fo₁.swapAdj (pre := pre ++ [u₁]) (suf := suf) (a := u₀) (b := u₂)
    (by simp [hfo₁, List.append_assoc])
  have hfo₂ : fo₂.toList = (pre ++ [u₁]) ++ [u₂, u₀] ++ suf := rfl
  let fo₃ := fo₂.swapAdj (pre := pre) (suf := u₀ :: suf) (a := u₁) (b := u₂)
    (by simp [hfo₂, List.append_assoc])
  have hfo₃ : fo₃.toList = pre ++ [u₂, u₁] ++ (u₀ :: suf) := rfl
  rw [← (by simp [hfo₃, List.append_assoc] : fo₃.toList = pre ++ [u₂, u₁, u₀] ++ suf)]
  suffices h : (packetFlip ρ hX).toFinsetOrder = fo₃ from congrArg FinsetOrder.toList h
  by_contra hne; obtain ⟨p, q, a, b, hsp, hba⟩ := fo₃.exists_adj_discord_of_ne (Ne.symm hne)
  have hab3 : fo₃.lt a b := ⟨p.length, p.length + 1, by simp [hsp], by simp [hsp],
    by omega, by simp [hsp], by simp [hsp]⟩
  rw [FinsetOrder.lt_swapAdj_iff, FinsetOrder.lt_swapAdj_iff, FinsetOrder.lt_swapAdj_iff] at hab3
  refine (packetFlip ρ hX).lt_asymm ((lt_packetFlip_iff ρ hX).mpr ?_) hba
  rcases hab3 with ⟨⟨⟨hab, hn01⟩ | ⟨rfl, rfl⟩, hn02⟩ | ⟨rfl, rfl⟩, hn12⟩ | ⟨rfl, rfl⟩
  · refine Or.inr ⟨fun ⟨haP, hbP⟩ ↦ ?_, hab⟩
    rw [hP] at haP hbP; simp only [Finset.mem_insert, Finset.mem_singleton] at haP hbP
    rcases haP with rfl | rfl | rfl <;> rcases hbP with rfl | rfl | rfl <;> first
      | exact ρ.lt_irrefl _ hab | exact hn01 ⟨rfl, rfl⟩ | exact hn02 ⟨rfl, rfl⟩
      | exact hn12 ⟨rfl, rfl⟩ | exact ρ.lt_asymm h01 hab | exact ρ.lt_asymm h02 hab
      | exact ρ.lt_asymm h12 hab
  · exact Or.inl ⟨hP ▸ by simp, hP ▸ by simp, h01⟩
  · exact Or.inl ⟨hP ▸ by simp, hP ▸ by simp, h02⟩
  · exact Or.inl ⟨hP ▸ by simp, hP ▸ by simp, h12⟩

/-- Flipping a `2`-packet corresponds under `admTwoEquivReducedWordLongest` to a length-`3`
Reidemeister III braid move. -/
theorem isBraidMoveOfLen_three_of_packetFlip {n : ℕ}
    {ρ₁ : AdmOrder (Finset.univ : Finset (Fin n)) 2} {X : Finset (Fin n)}
    (hX : X ∈ flippablePackets ρ₁) :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3
      (admTwoEquivReducedWordLongest n ρ₁).1
      (admTwoEquivReducedWordLongest n (packetFlip ρ₁ hX)).1 := by
  let ρ₂ := packetFlip ρ₁ hX; have hXv := (mem_flippablePackets.mp hX).1
  obtain ⟨s, u₀, u₁, u₂, hPeq, hsplit1⟩ := interval_three_split ρ₁.toFinsetOrder
    (packet_subset_powersetCard hXv) (card_packet (Finset.mem_powersetCard.mp hXv).2)
    (mem_flippablePackets.mp hX).2
  have hsplit2 := packetFlip_toList_of_split hX hPeq hsplit1
  obtain ⟨pre, u, v, suf, hu, hω1, hω2, hbraid⟩ :=
    reducedWord_braidEquivalent_of_adm_agree_outside ρ₁ ρ₂ (d := 3) rfl rfl hsplit1 hsplit2
  rcases braidEquivalent_length_three_A hu hbraid with hr2 | h3
  · exfalso
    let cs := TauCeti.permCoxeterSystem n
    let R2 := Relation.EqvGen (CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 2)
    have hctx : ∀ a b, R2 a b →
        ∀ (ha : cs.IsReduced (pre ++ a ++ suf) ∧ cs.wordProd (pre ++ a ++ suf) = Fin.revPerm)
          (hb : cs.IsReduced (pre ++ b ++ suf) ∧ cs.wordProd (pre ++ b ++ suf) = Fin.revPerm),
          (cs.minorSetoid {m | m ≠ 2} Fin.revPerm).r
            ⟨pre ++ a ++ suf, ha⟩ ⟨pre ++ b ++ suf, hb⟩ := by
      intro a b hr; induction hr with
      | rel x y hxy =>
        intro ha hb; rw [cs.minorSetoid_iff]
        exact .rel _ _ ⟨2, by simp, (hxy.append_left pre).append_right suf⟩
      | refl x => intro ha _; exact (cs.minorSetoid _ _).iseqv.refl ⟨pre ++ x ++ suf, ha⟩
      | symm _ _ _ ih => intro ha hb; exact (cs.minorSetoid _ _).iseqv.symm (ih hb ha)
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hxy_b : CoxeterSystem.BraidEquivalent (CoxeterMatrix.A (n - 1))
            (pre ++ x ++ suf) (pre ++ y ++ suf) := by
          have H : ∀ p q, R2 p q → CoxeterSystem.BraidEquivalent _ p q := fun p q hp ↦ by
            induction hp with
            | rel _ _ hm => exact .of_isBraidMove hm.isBraidMove
            | refl _ => exact .refl _
            | symm _ _ _ i => exact i.symm
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          exact ((H x y hxy).append_left pre).append_right suf
        have hy : cs.IsReduced (pre ++ y ++ suf) ∧ cs.wordProd (pre ++ y ++ suf) = Fin.revPerm :=
          ⟨(hxy_b.isReduced_iff cs).mp hx.1, (hxy_b.wordProd_eq cs).symm.trans hx.2⟩
        exact (cs.minorSetoid _ _).iseqv.trans (ih1 hx hy) (ih2 hy hz)
    let ω₁ := admTwoEquivReducedWordLongest n ρ₁; let ω₂ := admTwoEquivReducedWordLongest n ρ₂
    have hmin : (cs.minorSetoid {m | m ≠ 2} Fin.revPerm).r ω₁ ω₂ := by
      have ha : cs.IsReduced (pre ++ u ++ suf) ∧ cs.wordProd (pre ++ u ++ suf) = Fin.revPerm :=
        hω1 ▸ ω₁.2
      have hb : cs.IsReduced (pre ++ v ++ suf) ∧ cs.wordProd (pre ++ v ++ suf) = Fin.revPerm :=
        hω2 ▸ ω₂.2
      have e1 : ω₁ = ⟨pre ++ u ++ suf, ha⟩ := Subtype.ext hω1
      have e2 : ω₂ = ⟨pre ++ v ++ suf, hb⟩ := Subtype.ext hω2
      rw [e1, e2]; exact hctx u v hr2 ha hb
    have heqv := (elemEquiv_iff_invSet_eq (by decide : 1 ≤ 2)).mp
      ((elemEquiv_iff_minorSetoid_comm ρ₁ ρ₂).mpr hmin)
    have hmX := Finset.ext_iff.mp (invSet_packetFlip (by decide : 1 ≤ 2) ρ₁ hX) X
    rw [← heqv, Finset.mem_symmDiff, Finset.mem_singleton] at hmX; tauto
  · rw [hω1, hω2]; exact (h3.append_left pre).append_right suf

/-- Length-`3` Reidemeister III braid moves between reduced words of `Fin.revPerm` induce
covering edges in `higherBruhatFlipGraph`. -/
theorem flipGraph_adj_of_isBraidMoveOfLen_three {n : ℕ}
    {ω₁ ω₂ : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm}
    (h : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 ω₁.1 ω₂.1) :
    (higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2).Adj
      (Quotient.mk (higherBruhatOrderSetoid _ 2)
        ((admTwoEquivReducedWordLongest n).symm ω₁) : HigherBruhatOrder _ 2)
      (Quotient.mk (higherBruhatOrderSetoid _ 2)
        ((admTwoEquivReducedWordLongest n).symm ω₂) : HigherBruhatOrder _ 2) := by
  have hlt : ∀ {a b : (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm}
      {pre suf : List (Fin (n - 1))} {i j : Fin (n - 1)}, j.val = i.val + 1 →
      a.1 = pre ++ [i, j, i] ++ suf → b.1 = pre ++ [j, i, j] ++ suf →
      (higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2).Adj
        (Quotient.mk (higherBruhatOrderSetoid _ 2)
          ((admTwoEquivReducedWordLongest n).symm a) : HigherBruhatOrder _ 2)
        (Quotient.mk (higherBruhatOrderSetoid _ 2)
          ((admTwoEquivReducedWordLongest n).symm b) : HigherBruhatOrder _ 2) := by
    intro a b pre suf i j hji h1 h2
    let cs := TauCeti.permCoxeterSystem n
    let ρ₁ := (admTwoEquivReducedWordLongest n).symm a
    let ρ₂ := (admTwoEquivReducedWordLongest n).symm b
    have hprod : cs.wordProd [i, j, i] = cs.wordProd [j, i, j] := by
      simpa [cs, TauCeti.permCoxeterSystem_wordProd, ← mul_assoc] using
        transposition_braid (Or.inl hji.symm)
    obtain ⟨hs, hs2, htake, hdrop⟩ := admTwo_split_of_wordProd_eq a b (d := 3) rfl rfl h1 h2 hprod
    let w := cs.wordProd suf
    have ha1_eq : strand j = strandSucc i := Fin.ext (by simp [hji])
    let x₀ := w⁻¹ (strand i); let x₁ := w⁻¹ (strandSucc i); let x₂ := w⁻¹ (strandSucc j)
    have hx01 : x₀ ≠ x₁ := w.symm.injective.ne (Fin.lt_def.mpr (by simp)).ne
    have hx12 : x₁ ≠ x₂ := w.symm.injective.ne (Fin.lt_def.mpr (by simp [hji])).ne
    have hx02 : x₀ ≠ x₂ := w.symm.injective.ne (by simp [Fin.ext_iff, hji]; omega)
    let X : Finset (Fin n) := {x₀, x₁, x₂}
    have hXv : X ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (by simp [hx01, hx02]), Finset.card_pair hx12]⟩
    have ti1 := transposition_apply_strandSucc i
    have ti2 : transposition i (strandSucc j) = strandSucc j :=
      transposition_apply_of_ne (by simp; omega) (by simp; omega)
    have tj0 : transposition j (strand i) = strand i :=
      transposition_apply_of_ne (by simp; omega) (by simp; omega)
    have tj1 : transposition j (strandSucc i) = strandSucc j :=
      ha1_eq ▸ transposition_apply_strand j
    have tj2 : transposition j (strandSucc j) = strandSucc i :=
      ha1_eq ▸ transposition_apply_strandSucc j
    have hL1 : ρ₁.toFinsetOrder.toList = ρ₁.toFinsetOrder.toList.take suf.length ++
        [{x₀, x₁}, {x₀, x₂}, {x₁, x₂}] ++ ρ₁.toFinsetOrder.toList.drop (suf.length + 3) :=
      split_getElem_eq [{x₀, x₁}, {x₀, x₂}, {x₁, x₂}] hs fun t ht ↦ by
        rcases t with _ | _ | _ | t
        · simpa [ρ₁, x₀, x₁, w, cs] using admTwo_getElem_split a h1 (t := 0) (by simp)
        · simpa [ρ₁, x₀, x₂, w, cs, ha1_eq, transposition_inv, ti1, ti2] using
            admTwo_getElem_split a h1 (t := 1) (by simp)
        · simpa [ρ₁, x₁, x₂, w, cs, transposition_inv, tj0, tj1, ti1, ti2, Finset.pair_comm] using
            admTwo_getElem_split a h1 (t := 2) (by simp)
        · simp only [List.length_cons, List.length_nil] at ht; omega
    have hL2 : ρ₂.toFinsetOrder.toList = ρ₁.toFinsetOrder.toList.take suf.length ++
        [{x₁, x₂}, {x₀, x₂}, {x₀, x₁}] ++ ρ₁.toFinsetOrder.toList.drop (suf.length + 3) :=
      htake ▸ hdrop ▸ split_getElem_eq [{x₁, x₂}, {x₀, x₂}, {x₀, x₁}] hs2 fun t ht ↦ by
        rcases t with _ | _ | _ | t
        · simpa [ρ₂, x₁, x₂, w, cs, ha1_eq] using admTwo_getElem_split b h2 (t := 0) (by simp)
        · simpa [ρ₂, x₀, x₂, w, cs, transposition_inv, tj0, tj1, Finset.pair_comm] using
            admTwo_getElem_split b h2 (t := 1) (by simp)
        · simpa [ρ₂, x₀, x₁, w, cs, ha1_eq, transposition_inv, ti1, ti2, tj0, tj2] using
            admTwo_getElem_split b h2 (t := 2) (by simp)
        · simp only [List.length_cons, List.length_nil] at ht; omega
    have hP : packet X 2 = {{x₀, x₁}, {x₀, x₂}, {x₁, x₂}} := (Finset.eq_of_subset_of_card_le
      (fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> exact mem_packet.mpr
          ⟨fun _ hz ↦ by simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
            Finset.card_pair (by assumption)⟩)
      (by
        have hnd : ([{x₀, x₁}, {x₀, x₂}, {x₁, x₂}] : List (Finset (Fin n))).Nodup := by
          have := List.nodup_append.mp (List.nodup_append.mp (hL1 ▸ ρ₁.toFinsetOrder.nodup)).1
          exact this.2.1
        have htf := List.toFinset_card_of_nodup hnd
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, List.length_cons,
          List.length_nil] at htf
        rw [card_packet (Finset.mem_powersetCard.mp hXv).2, htf])).symm
    have hfl : ∀ (τ : AdmOrder (Finset.univ : Finset (Fin n)) 2) (a₀ a₁ a₂ : Finset (Fin n)),
        packet X 2 = {a₀, a₁, a₂} →
        τ.toFinsetOrder.toList = ρ₁.toFinsetOrder.toList.take suf.length ++ [a₀, a₁, a₂] ++
          ρ₁.toFinsetOrder.toList.drop (suf.length + 3) →
        X ∈ flippablePackets τ := fun τ a₀ a₁ a₂ hPx hLt ↦ by
      let s := (ρ₁.toFinsetOrder.toList.take suf.length).length
      refine mem_flippablePackets.mpr ⟨hXv, fun u v z huP hzP ⟨iu, iv, _, _, _, hu_e, hv_e⟩
          ⟨iv', iz, _, _, _, hv_e', hz_e⟩ ↦ ?_⟩
      have hiv_eq : iv' = iv := τ.toFinsetOrder.nodup.getElem_inj_iff.mp (hv_e'.trans hv_e.symm)
      have hLt' : τ.toFinsetOrder.toList = ρ₁.toFinsetOrder.toList.take suf.length ++
          ([a₀, a₁, a₂] ++ ρ₁.toFinsetOrder.toList.drop (suf.length + 3)) := by
        simpa [List.append_assoc] using hLt
      have hx0 : τ.toFinsetOrder.toList[s]'(by rw [hLt']; simp [s]) = a₀ := by simp [hLt', s]
      have hx1 : τ.toFinsetOrder.toList[s + 1]'(by rw [hLt']; simp [s]) = a₁ := by simp [hLt', s]
      have hx2 : τ.toFinsetOrder.toList[s + 2]'(by rw [hLt']; simp [s]) = a₂ := by simp [hLt', s]
      have hidx : ∀ {p} {ip : ℕ} (hip : ip < τ.toFinsetOrder.toList.length),
          p ∈ packet X 2 → τ.toFinsetOrder.toList[ip]'hip = p → s ≤ ip ∧ ip ≤ s + 2 :=
        fun hip hp hpeq ↦ by
          rw [hPx] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · have := τ.toFinsetOrder.nodup.getElem_inj_iff.mp (hpeq.trans hx0.symm); omega
          · have := τ.toFinsetOrder.nodup.getElem_inj_iff.mp (hpeq.trans hx1.symm); omega
          · have := τ.toFinsetOrder.nodup.getElem_inj_iff.mp (hpeq.trans hx2.symm); omega
      obtain ⟨_, _⟩ := hidx ‹_› huP hu_e; obtain ⟨_, _⟩ := hidx ‹_› hzP hz_e
      have hiv : iv = s + 1 := by omega
      rw [hv_e.symm.trans (by subst hiv; exact hx1), hPx]; simp
    have hP' : packet X 2 = {{x₁, x₂}, {x₀, x₂}, {x₀, x₁}} := by rw [hP]; ext y; simp; tauto
    have hfl1 := hfl ρ₁ _ _ _ hP hL1; have hfl2 := hfl ρ₂ _ _ _ hP' hL2
    have hflip1 : packetFlip ρ₁ hfl1 = ρ₂ :=
      AdmOrder.ext (FinsetOrder.ext ((packetFlip_toList_of_split hfl1 hP hL1).trans hL2.symm))
    have hflip2 : packetFlip ρ₂ hfl2 = ρ₁ :=
      AdmOrder.ext (FinsetOrder.ext ((packetFlip_toList_of_split hfl2 hP' hL2).trans hL1.symm))
    let r₁ : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 2 :=
      Quotient.mk (higherBruhatOrderSetoid _ 2) ρ₁
    let r₂ : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 2 :=
      Quotient.mk (higherBruhatOrderSetoid _ 2) ρ₂
    change (higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2).Adj r₁ r₂
    rw [higherBruhatFlipGraph_adj_iff]
    by_cases hmem : X ∈ invSet ρ₁
    · have hnot2 : X ∉ invSet ρ₂ := by
        rw [← hflip1, invSet_packetFlip (by decide : 1 ≤ 2) ρ₁ hfl1, Finset.mem_symmDiff]
        simp [hmem]
      exact Or.inr (covBy_iff_upwardFlip.mpr ⟨X, ρ₂, hfl2, rfl, hnot2, congrArg _ hflip2.symm⟩)
    · exact Or.inl (covBy_iff_upwardFlip.mpr ⟨X, ρ₁, hfl1, rfl, hmem, congrArg _ hflip1.symm⟩)
  obtain ⟨pre, suf, i, j, hadj, h1, h2⟩ := isBraidMoveOfLen_A_three_iff.mp h
  rcases hadj with hji | hij
  · exact hlt hji h1 h2
  · exact (hlt hij h2 h1).symm

/-- Graph isomorphism between `higherBruhatFlipGraph Finset.univ 2` (flip graph on `B(n, 2)`)
and `(TauCeti.permCoxeterSystem n).commGraph Fin.revPerm` (`DGH:cor:RexGraph`). -/
noncomputable def higherBruhatTwoFlipGraphIsoCommGraph (n : ℕ) :
    higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2 ≃g
      (TauCeti.permCoxeterSystem n).commGraph Fin.revPerm where
  toEquiv := higherBruhatTwoEquivCommQuot n
  map_rel_iff' := by
    intro r₁ r₂; let cs := TauCeti.permCoxeterSystem n; let e := higherBruhatTwoEquivCommQuot n
    change (cs.commGraph Fin.revPerm).Adj (e r₁) (e r₂) ↔
      (higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2).Adj r₁ r₂
    constructor
    · intro hadj; rw [cs.reducedWordMinorGraph_adj_iff] at hadj
      obtain ⟨_, ω₁, ω₂, hq1, hq2, m, hm_ne2, hmove⟩ := hadj
      obtain rfl : m = 3 := (isBraidMoveOfLen_A_two_or_three hmove).resolve_left hm_ne2
      have hr1 : r₁ = Quotient.mk (higherBruhatOrderSetoid _ 2)
          ((admTwoEquivReducedWordLongest n).symm ω₁) := by
        have h := congrArg e.symm hq1.symm
        simpa [e, cs, Equiv.symm_apply_apply, higherBruhatTwoEquivCommQuot_symm_apply_mk] using h
      have hr2 : r₂ = Quotient.mk (higherBruhatOrderSetoid _ 2)
          ((admTwoEquivReducedWordLongest n).symm ω₂) := by
        have h := congrArg e.symm hq2.symm
        simpa [e, cs, Equiv.symm_apply_apply, higherBruhatTwoEquivCommQuot_symm_apply_mk] using h
      rw [hr1, hr2]; exact flipGraph_adj_of_isBraidMoveOfLen_three hmove
    · suffices hcov : ∀ a b : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 2,
          a ⋖ b → (cs.commGraph Fin.revPerm).Adj (e a) (e b) by
        intro hadj; rw [higherBruhatFlipGraph_adj_iff] at hadj
        exact hadj.elim (hcov r₁ r₂) fun h ↦ (hcov r₂ r₁ h).symm
      intro a b hab
      obtain ⟨X, ρ₁, hX, rfl, _, rfl⟩ := covBy_iff_upwardFlip.mp hab
      exact (cs.reducedWordMinorGraph_adj_iff {m | m ≠ 2} _ _).mpr
        ⟨e.injective.ne hab.ne, admTwoEquivReducedWordLongest n ρ₁,
          admTwoEquivReducedWordLongest n (packetFlip ρ₁ hX),
          higherBruhatTwoEquivCommQuot_apply_mk n ρ₁,
          higherBruhatTwoEquivCommQuot_apply_mk n (packetFlip ρ₁ hX),
          3, by simp, isBraidMoveOfLen_three_of_packetFlip hX⟩

theorem higherBruhatTwoFlipGraphIsoCommGraph_def (n : ℕ) :
    ⇑(higherBruhatTwoFlipGraphIsoCommGraph n) = ⇑(higherBruhatTwoEquivCommQuot n) := by rfl

@[simp] theorem higherBruhatTwoFlipGraphIsoCommGraph_apply (n : ℕ)
    (r : HigherBruhatOrder (Finset.univ : Finset (Fin n)) 2) :
    higherBruhatTwoFlipGraphIsoCommGraph n r = higherBruhatTwoEquivCommQuot n r := by rfl

@[simp] theorem higherBruhatTwoFlipGraphIsoCommGraph_symm_apply (n : ℕ)
    (q : Quotient ((TauCeti.permCoxeterSystem n).minorSetoid {m | m ≠ 2} Fin.revPerm)) :
    (higherBruhatTwoFlipGraphIsoCommGraph n).symm q =
      (higherBruhatTwoEquivCommQuot n).symm q := by rfl

/-- Summary theorem for Corollary `DGH:cor:RexGraph` (`MSthm.tex:488-493`): admissible
`2`-orders `AdmOrder Finset.univ 2` are in bijection with reduced words for `Fin.revPerm` in
`Equiv.Perm (Fin n)`, and the flip graph of `HigherBruhatOrder Finset.univ 2` is isomorphic to
the commutation-class reduced-expression graph `(TauCeti.permCoxeterSystem n).commGraph
Fin.revPerm` (and connected by Matsumoto's theorem). -/
theorem higherBruhat_two_rexGraph_theorem (n : ℕ) :
    Nonempty (AdmOrder (Finset.univ : Finset (Fin n)) 2 ≃
      (TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm) ∧
    Nonempty (higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2 ≃g
      (TauCeti.permCoxeterSystem n).commGraph Fin.revPerm) ∧
    (higherBruhatFlipGraph (Finset.univ : Finset (Fin n)) 2).Connected := by
  have hconn := (TauCeti.permCoxeterSystem n).connected_reducedWordMinorGraph
    {m | m ≠ 2} Fin.revPerm
  let iso := higherBruhatTwoFlipGraphIsoCommGraph n
  have : Nonempty (HigherBruhatOrder (Finset.univ : Finset (Fin n)) 2) :=
    ⟨rMin (Finset.univ : Finset (Fin n)) 2⟩
  refine ⟨⟨admTwoEquivReducedWordLongest n⟩, ⟨iso⟩, ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨w⟩ := hconn.preconnected (iso u) (iso v)
  exact ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v)⟩

end RexGraph

end Papers.arxiv_2105_15181
