module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12061.AvoidLambdaDefs

/-!
# Section 2.1 (cont.): Skew-Decomposables, $2413$-Inflations, and Recurrence for $Av(\lambda)$

Formalization of Lemmas 2.2 (`\label{Av1(lambda):21}`) and 2.3 (`\label{Av1(lambda):2413}`),
Theorem 2.4 (`\label{theorem:Av1(lambda)}`), and their errata disproofs and sharp repairs from
Yap, Wehlau, and Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns*
(`arXiv:2101.12061v1`), plus the shared direct-sum decomposition recurrence
`card_avoids_directSum_rec`.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

private lemma fin4_eq_cases {n : ℕ} (hn : n = 4) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ ∨ s = ⟨3, by omega⟩ := by
  have hs := Nat.lt_of_lt_of_eq s.isLt hn
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private lemma increasingPerm_congr {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (hab : a = b) :
    increasingPerm a ha = increasingPerm b hb := by
  subst hab; rfl

private lemma size_perm2413_inflate (a b c d : PatternPerm) :
    (perm2413.inflate (![a, b, c, d] : Fin perm2413.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size := by
  let f : Fin perm2413.size → PatternPerm := ![a, b, c, d]
  change (perm2413.inflate f).size = _
  rw [size_inflate, Fintype.sum_equiv (finCongr size_perm2413)
    (fun r : Fin perm2413.size ↦ (f r).size)
    (fun r : Fin 4 ↦ (f (r.cast size_perm2413.symm)).size)
    (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_four]
  have h0 : f ((0 : Fin 4).cast size_perm2413.symm) = a := rfl
  have h1 : f ((1 : Fin 4).cast size_perm2413.symm) = b := rfl
  have h2 : f ((2 : Fin 4).cast size_perm2413.symm) = c := rfl
  have h3 : f ((3 : Fin 4).cast size_perm2413.symm) = d := rfl
  rw [h0, h1, h2, h3]

private lemma size_perm2431_inflate (a b c d : PatternPerm) :
    (perm2431.inflate (![a, b, c, d] : Fin perm2431.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size := by
  let f : Fin perm2431.size → PatternPerm := ![a, b, c, d]
  change (perm2431.inflate f).size = _
  rw [size_inflate, Fintype.sum_equiv (finCongr size_perm2431)
    (fun r : Fin perm2431.size ↦ (f r).size)
    (fun r : Fin 4 ↦ (f (r.cast size_perm2431.symm)).size)
    (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_four]
  have h0 : f ((0 : Fin 4).cast size_perm2431.symm) = a := rfl
  have h1 : f ((1 : Fin 4).cast size_perm2431.symm) = b := rfl
  have h2 : f ((2 : Fin 4).cast size_perm2431.symm) = c := rfl
  have h3 : f ((3 : Fin 4).cast size_perm2431.symm) = d := rfl
  rw [h0, h1, h2, h3]

private lemma perm_val_congr {p q : PatternPerm} (h : p = q) (a : Fin p.size) :
    (p.perm a).val = (q.perm (a.cast (congrArg PatternPerm.size h))).val := by
  subst h; rfl

/-! ### Lemma 2.2: Skew-Sum Decomposable Permutations Avoiding $\lambda$ -/

/-- Exact size and entry values of `132[I_ℓ, I_k, 1]`. -/
theorem perm_perm132_inflate_values {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (f : Fin perm132.size → PatternPerm)
    (hf : f = ![increasingPerm ℓ hℓ, increasingPerm k hk, perm1]) :
    (perm132.inflate f).size = ℓ + k + 1 ∧
      (∀ x : Fin (perm132.inflate f).size, x.val < ℓ →
        ((perm132.inflate f).perm x).val = x.val) ∧
      (∀ x : Fin (perm132.inflate f).size, ℓ ≤ x.val → x.val < ℓ + k →
        ((perm132.inflate f).perm x).val = x.val + 1) ∧
      (∀ x : Fin (perm132.inflate f).size, x.val = ℓ + k →
        ((perm132.inflate f).perm x).val = ℓ) := by
  have hf0 : f ⟨0, by decide⟩ = increasingPerm ℓ hℓ := by rw [hf]; rfl
  have hf1 : f ⟨1, by decide⟩ = increasingPerm k hk := by rw [hf]; rfl
  have hf2 : f ⟨2, by decide⟩ = perm1 := by rw [hf]; rfl
  have hsz : (perm132.inflate f).size = ℓ + k + 1 := by
    rw [size_inflate, Fintype.sum_equiv (finCongr size_perm132)
      (fun r : Fin perm132.size ↦ (f r).size)
      (fun r : Fin 3 ↦ (f (r.cast size_perm132.symm)).size)
      (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_three]
    rw [show (0 : Fin 3).cast size_perm132.symm = ⟨0, by decide⟩ from Fin.ext rfl,
      show (1 : Fin 3).cast size_perm132.symm = ⟨1, by decide⟩ from Fin.ext rfl,
      show (2 : Fin 3).cast size_perm132.symm = ⟨2, by decide⟩ from Fin.ext rfl,
      hf0, hf1, hf2, size_increasingPerm, size_increasingPerm, size_perm1]
  have hp0 : inflatePosOffset perm132 f ⟨0, by decide⟩ = 0 := inflatePosOffset_zero _ _
  have hp1 : inflatePosOffset perm132 f ⟨1, by decide⟩ = ℓ := by
    rw [show (⟨1, by decide⟩ : Fin perm132.size) = ⟨(0 : Fin perm132.size).val + 1, by decide⟩
      from Fin.ext rfl, inflatePosOffset_succ,
      show (0 : Fin perm132.size) = ⟨0, by decide⟩ from Fin.ext rfl,
      hp0, zero_add, hf0, size_increasingPerm]
  have hp2 : inflatePosOffset perm132 f ⟨2, by decide⟩ = ℓ + k := by
    rw [show (⟨2, by decide⟩ : Fin perm132.size) =
      ⟨(⟨1, by decide⟩ : Fin perm132.size).val + 1, by decide⟩ from Fin.ext rfl,
      inflatePosOffset_succ, hp1, hf1, size_increasingPerm]
  have hv0 : inflateValOffset perm132 f ⟨0, by decide⟩ = 0 := by
    rw [inflateValOffset_def]
    have hfilt : (Finset.univ.filter fun u : Fin perm132.size ↦
        perm132.perm u < perm132.perm ⟨0, by decide⟩) = ∅ := by decide
    rw [hfilt, Finset.sum_empty]
  have hv1 : inflateValOffset perm132 f ⟨1, by decide⟩ = ℓ + 1 := by
    rw [inflateValOffset_def]
    have hfilt : (Finset.univ.filter fun u : Fin perm132.size ↦
        perm132.perm u < perm132.perm ⟨1, by decide⟩) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton, hf0, hf2,
      size_increasingPerm, size_perm1]
  have hv2 : inflateValOffset perm132 f ⟨2, by decide⟩ = ℓ := by
    rw [inflateValOffset_def]
    have hfilt : (Finset.univ.filter fun u : Fin perm132.size ↦
        perm132.perm u < perm132.perm ⟨2, by decide⟩) = {⟨0, by decide⟩} := by decide
    rw [hfilt, Finset.sum_singleton, hf0, size_increasingPerm]
  refine ⟨hsz, ?_, ?_, ?_⟩
  · intro x hx
    have hx_eq : x = inflateBlockEmb perm132 f ⟨0, by decide⟩
        ⟨x.val, by rw [hf0, size_increasingPerm]; exact hx⟩ :=
      Fin.ext (by rw [val_inflateBlockEmb, hp0, zero_add])
    conv_lhs => rw [hx_eq, val_perm_inflate_block]
    rw [hv0, zero_add, perm_val_congr hf0, val_perm_increasingPerm]; rfl
  · intro x hx1 hx2
    have hx_eq : x = inflateBlockEmb perm132 f ⟨1, by decide⟩
        ⟨x.val - ℓ, by rw [hf1, size_increasingPerm]; omega⟩ :=
      Fin.ext (by rw [val_inflateBlockEmb, hp1]; dsimp only; omega)
    conv_lhs => rw [hx_eq, val_perm_inflate_block]
    rw [hv1, perm_val_congr hf1, val_perm_increasingPerm, Fin.val_cast]
    change ℓ + 1 + (x.val - ℓ) = x.val + 1; omega
  · intro x hx
    have hx_eq : x = inflateBlockEmb perm132 f ⟨2, by decide⟩
        ⟨0, by rw [hf2, size_perm1]; decide⟩ :=
      Fin.ext (by rw [val_inflateBlockEmb, hp2]; dsimp only; omega)
    conv_lhs => rw [hx_eq, val_perm_inflate_block]
    rw [hv2, perm_val_congr hf2]
    have h0 : (perm1.perm ((⟨0, by rw [hf2, size_perm1]; decide⟩ : Fin (f ⟨2, by decide⟩).size).cast
        (congrArg PatternPerm.size hf2))).val = 0 := by
      have hcast : ((⟨0, by rw [hf2, size_perm1]; decide⟩ : Fin (f ⟨2, by decide⟩).size).cast
          (congrArg PatternPerm.size hf2)) = ⟨0, by decide⟩ := Fin.ext rfl
      rw [hcast]; decide
    omega

private lemma avoidsPOP_popLambda_skewSum_of_mono_of_size_le_two {α : PatternPerm}
    (hmono : ∀ i j : Fin α.size, i < j → α.perm i < α.perm j)
    {β : PatternPerm} (hβ : β.size ≤ 2) :
    (α.skewSum β).AvoidsPOP popLambda := by
  rw [avoidsPOP_popLambda_iff]
  rintro i j k l hij hjk hkl ⟨hji, _⟩
  have hlt_l : l.val < α.size + β.size := size_skewSum α β ▸ l.isLt
  have hj_lt : j.val < α.size := by
    have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjk
    have := Fin.lt_def.mp hkl; omega
  have hi_lt : i.val < α.size := lt_trans (Fin.lt_def.mp hij) hj_lt
  rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum] at hji
  simp only [hi_lt, hj_lt, ↓reduceDIte] at hji
  have hmono_ij : α.perm ⟨i.val, hi_lt⟩ < α.perm ⟨j.val, hj_lt⟩ :=
    hmono ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (Fin.lt_def.mpr hij)
  have : (α.perm ⟨i.val, hi_lt⟩).val < (α.perm ⟨j.val, hj_lt⟩).val := hmono_ij
  omega

private lemma avoidsPOP_popLambda_skewSum_perm1_of_init_mono {α : PatternPerm}
    (hmono : ∀ i j : Fin α.size, i < j → j.val + 1 < α.size → α.perm i < α.perm j) :
    (α.skewSum perm1).AvoidsPOP popLambda := by
  rw [avoidsPOP_popLambda_iff]
  rintro i j k l hij hjk hkl ⟨hji, _⟩
  have hlt_l : l.val < α.size + 1 := by simpa [size_skewSum, size_perm1] using l.isLt
  have hj_lt1 : j.val + 1 < α.size := by
    have := Fin.lt_def.mp hjk; have := Fin.lt_def.mp hkl; omega
  have hj_lt : j.val < α.size := by omega
  have hi_lt : i.val < α.size := lt_trans (Fin.lt_def.mp hij) hj_lt
  rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum] at hji
  simp only [hi_lt, hj_lt, ↓reduceDIte] at hji
  have hmono_ij : α.perm ⟨i.val, hi_lt⟩ < α.perm ⟨j.val, hj_lt⟩ :=
    hmono ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (Fin.lt_def.mpr hij) hj_lt1
  have : (α.perm ⟨i.val, hi_lt⟩).val < (α.perm ⟨j.val, hj_lt⟩).val := hmono_ij
  omega

/-- Erratum for Lemma 2.2 (`\label{Av1(lambda):21}`): the literal list `21[I_{n-1}, 12]`,
`21[I_{n-2}, 21]`, and `2431[I_ℓ, I_{n-ℓ-2}, 1, 1]` (`ℓ ∈ [2, n - 1]`) has a size mismatch
(`|21[I_3, 12]| = 5` at `n = 4`), omits `21[I_{n-1}, 1]` (witnessed by `2341`), and omits `ℓ = 1`
(witnessed by `2431`), while `ℓ = n - 1` makes `n - ℓ - 2` non-positive. -/
theorem erratum_lem2_2_skew :
    (perm21.inflate (![increasingPerm 3 (by decide), perm12] :
      Fin perm21.size → PatternPerm)).size = 5 ∧
      perm2341.size = 4 ∧ perm2341.IsSkewReducible ∧ perm2341.AvoidsPOP popLambda ∧
      perm2341 = perm21.inflate (![increasingPerm 3 (by decide), perm1] :
        Fin perm21.size → PatternPerm) ∧
      perm2341 ≠ perm21.inflate (![increasingPerm 2 (by decide), perm12] :
        Fin perm21.size → PatternPerm) ∧
      perm2341 ≠ perm21.inflate (![increasingPerm 2 (by decide), perm21] :
        Fin perm21.size → PatternPerm) ∧
      perm2341 ≠ perm2431.inflate (![increasingPerm 1 (by decide), increasingPerm 1 (by decide),
        perm1, perm1] : Fin perm2431.size → PatternPerm) ∧
      perm2431.size = 4 ∧ perm2431.IsSkewReducible ∧ perm2431.AvoidsPOP popLambda ∧
      perm2431 = perm2431.inflate (![increasingPerm 1 (by decide), increasingPerm 1 (by decide),
        perm1, perm1] : Fin perm2431.size → PatternPerm) := by
  have h5 : (perm21.inflate (![increasingPerm 3 (by decide), perm12] :
      Fin perm21.size → PatternPerm)).size = 5 := by
    rw [← skewSumPerm_eq_perm21_inflate, size_skewSum]; simp [size_increasingPerm, size_perm12]
  have h2341_eq : perm2341 = perm21.inflate (![increasingPerm 3 (by decide), perm1] :
      Fin perm21.size → PatternPerm) := by
    rw [← skewSumPerm_eq_perm21_inflate]
    refine @eq_of_size_eq perm2341 _ (by decide) fun x ↦ ?_
    fin_cases x <;>
      (simp only [val_perm_skewSum, size_increasingPerm, size_perm1]; decide)
  have h2431_eq : perm2431 = perm2431.inflate (![increasingPerm 1 (by decide),
      increasingPerm 1 (by decide), perm1, perm1] : Fin perm2431.size → PatternPerm) := by
    have hi : increasingPerm 1 (by decide) = perm1 := eq_perm1_of_size_eq_one (by simp)
    have hfun : (![increasingPerm 1 (by decide), increasingPerm 1 (by decide), perm1, perm1] :
        Fin perm2431.size → PatternPerm) = fun _ ↦ perm1 := by
      funext r; rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl
      · exact hi
      · exact hi
      · rfl
      · rfl
    change perm2431 = perm2431.inflate (![increasingPerm 1 (by decide),
      increasingPerm 1 (by decide), perm1, perm1] : Fin perm2431.size → PatternPerm)
    rw [show perm2431.inflate (![increasingPerm 1 (by decide),
      increasingPerm 1 (by decide), perm1, perm1] : Fin perm2431.size → PatternPerm) =
      perm2431.inflate (fun _ ↦ perm1) from congrArg perm2431.inflate hfun, inflate_perm1]
  have h2341_av : perm2341.AvoidsPOP popLambda := by
    rw [h2341_eq, ← skewSumPerm_eq_perm21_inflate]
    exact avoidsPOP_popLambda_skewSum_of_mono_of_size_le_two
      (fun i j hij ↦ by
        rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]
        exact Fin.lt_def.mp hij) (by decide)
  have h2431_av : perm2431.AvoidsPOP popLambda := by
    rw [avoidsPOP_popLambda_iff]; decide
  refine ⟨h5, by decide, by decide, h2341_av, h2341_eq, ?_, ?_, ?_,
    by decide, by decide, h2431_av, h2431_eq⟩
  · intro h
    have h2 : (perm2341.perm ⟨2, by decide⟩).val = 3 := by decide
    have hs := congrArg (fun p : PatternPerm ↦
      (p.perm ⟨2 % p.size, Nat.mod_lt _ p.size_pos⟩).val) h
    have h0 : (perm2341.perm ⟨2 % perm2341.size, Nat.mod_lt _ perm2341.size_pos⟩).val = 3 := by
      decide
    rw [h0] at hs
    have hr : perm21.inflate (![increasingPerm 2 (by decide), perm12] :
        Fin perm21.size → PatternPerm) = (increasingPerm 2 (by decide)).skewSum perm12 :=
      (skewSumPerm_eq_perm21_inflate _ _).symm
    have hszr : (perm21.inflate (![increasingPerm 2 (by decide), perm12] :
        Fin perm21.size → PatternPerm)).size = 4 := by
      rw [hr, size_skewSum, size_increasingPerm, size_perm12]
    have hvalr : ((increasingPerm 2 (by decide)).skewSum perm12).perm ⟨2, by decide⟩ =
        ⟨0, by decide⟩ := by
      ext; rw [val_perm_skewSum]
      simp only [size_increasingPerm, lt_self_iff_false, ↓reduceDIte, size_perm12, tsub_self]
      decide
    rw [hr] at hs
    have hfin : (⟨2 % ((increasingPerm 2 (by decide)).skewSum perm12).size,
        Nat.mod_lt _ (PatternPerm.size_pos _)⟩ :
          Fin ((increasingPerm 2 (by decide)).skewSum perm12).size) =
        ⟨2, by decide⟩ := Fin.ext (by dsimp only; rw [size_skewSum, size_increasingPerm,
          size_perm12])
    rw [hfin, hvalr] at hs; simp at hs
  · intro h
    have hs := congrArg (fun p : PatternPerm ↦
      (p.perm ⟨2 % p.size, Nat.mod_lt _ p.size_pos⟩).val) h
    have h0 : (perm2341.perm ⟨2 % perm2341.size, Nat.mod_lt _ perm2341.size_pos⟩).val = 3 := by
      decide
    rw [h0] at hs
    have hr : perm21.inflate (![increasingPerm 2 (by decide), perm21] :
        Fin perm21.size → PatternPerm) = (increasingPerm 2 (by decide)).skewSum perm21 :=
      (skewSumPerm_eq_perm21_inflate _ _).symm
    have hvalr : ((increasingPerm 2 (by decide)).skewSum perm21).perm ⟨2, by decide⟩ =
        ⟨1, by decide⟩ := by
      ext; rw [val_perm_skewSum]
      simp only [size_increasingPerm, lt_self_iff_false, ↓reduceDIte, size_perm21, tsub_self]
      decide
    rw [hr] at hs
    have hfin : (⟨2 % ((increasingPerm 2 (by decide)).skewSum perm21).size,
        Nat.mod_lt _ (PatternPerm.size_pos _)⟩ :
          Fin ((increasingPerm 2 (by decide)).skewSum perm21).size) =
        ⟨2, by decide⟩ := Fin.ext (by dsimp only; rw [size_skewSum, size_increasingPerm,
          size_perm21])
    rw [hfin, hvalr] at hs; simp at hs
  · rw [← h2431_eq]; decide

/-- The finset of skew-sum decomposable permutations of size `n` avoiding $\lambda$ (`4 ≤ n`),
containing `21[I_{n-2}, 12]`, `21[I_{n-2}, 21]`, `21[I_{n-1}, 1]`, and `2431[I_ℓ, I_{n-ℓ-2}, 1, 1]`
for `1 ≤ ℓ ≤ n - 3`. -/
def skewDecompLambdaFinset (n : ℕ) : Finset PatternPerm :=
  if 4 ≤ n then
    { perm21.inflate (![increasingPerm (max 1 (n - 2)) (by omega), perm12] :
        Fin perm21.size → PatternPerm),
      perm21.inflate (![increasingPerm (max 1 (n - 2)) (by omega), perm21] :
        Fin perm21.size → PatternPerm),
      perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
        Fin perm21.size → PatternPerm) } ∪
    ((Finset.Icc 1 (n - 3)).image fun ℓ ↦
      perm2431.inflate (![increasingPerm (max 1 ℓ) (by omega),
        increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
        Fin perm2431.size → PatternPerm))
  else ∅

theorem skewDecompLambdaFinset_def (n : ℕ) :
    skewDecompLambdaFinset n =
      if 4 ≤ n then
        { perm21.inflate (![increasingPerm (max 1 (n - 2)) (by omega), perm12] :
            Fin perm21.size → PatternPerm),
          perm21.inflate (![increasingPerm (max 1 (n - 2)) (by omega), perm21] :
            Fin perm21.size → PatternPerm),
          perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
            Fin perm21.size → PatternPerm) } ∪
        ((Finset.Icc 1 (n - 3)).image fun ℓ ↦
          perm2431.inflate (![increasingPerm (max 1 ℓ) (by omega),
            increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
            Fin perm2431.size → PatternPerm))
      else ∅ := by rfl

theorem mem_skewDecompLambdaFinset_iff {n : ℕ} (hn : 4 ≤ n) (π : PatternPerm) :
    π ∈ skewDecompLambdaFinset n ↔
      π = perm21.inflate (![increasingPerm (n - 2) (by omega), perm12] :
          Fin perm21.size → PatternPerm) ∨
      π = perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
          Fin perm21.size → PatternPerm) ∨
      π = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
          Fin perm21.size → PatternPerm) ∨
      ∃ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3),
        π = perm2431.inflate (![increasingPerm ℓ h1,
          increasingPerm (n - ℓ - 2) (by omega), perm1, perm1] :
          Fin perm2431.size → PatternPerm) := by
  rw [skewDecompLambdaFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_Icc]
  have hn2 : increasingPerm (max 1 (n - 2)) (by omega) = increasingPerm (n - 2) (by omega) :=
    increasingPerm_congr (by omega)
  have hn1 : increasingPerm (max 1 (n - 1)) (by omega) = increasingPerm (n - 1) (by omega) :=
    increasingPerm_congr (by omega)
  have hq : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3),
      (perm2431.inflate (![increasingPerm (max 1 ℓ) (by omega),
        increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
        Fin perm2431.size → PatternPerm)) =
      perm2431.inflate (![increasingPerm ℓ h1,
        increasingPerm (n - ℓ - 2) (by omega), perm1, perm1] :
        Fin perm2431.size → PatternPerm) := by
    intro ℓ h1 h2
    refine congrArg perm2431.inflate ?_
    funext r
    rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl
    · exact increasingPerm_congr (by omega)
    · exact increasingPerm_congr (by omega)
    · rfl
    · rfl
  constructor
  · rintro ((rfl | rfl | rfl) | ⟨ℓ, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (by simp_rw [hn2])
    · exact Or.inr (Or.inl (by simp_rw [hn2]))
    · exact Or.inr (Or.inr (Or.inl (by simp_rw [hn1])))
    · exact Or.inr (Or.inr (Or.inr ⟨ℓ, h1, h2, hq ℓ h1 h2⟩))
  · rintro (rfl | rfl | rfl | ⟨ℓ, h1, h2, rfl⟩)
    · exact Or.inl (Or.inl (by simp_rw [hn2]))
    · exact Or.inl (Or.inr (Or.inl (by simp_rw [hn2])))
    · exact Or.inl (Or.inr (Or.inr (by simp_rw [hn1])))
    · exact Or.inr ⟨ℓ, ⟨h1, h2⟩, hq ℓ h1 h2⟩

private lemma perm_val_last_two_p1 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 2) (by omega), perm12] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = n - 2 → (p.perm x).val = 0) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 1) := by
  have hp' : p = (increasingPerm (n - 2) (by omega)).skewSum perm12 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm12]; omega, ?_, ?_⟩
  · intro x hx
    rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm12.size) = ⟨0, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide
  · intro x hx
    rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm12.size) = ⟨1, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide

private lemma perm_val_last_two_p2 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = n - 2 → (p.perm x).val = 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  have hp' : p = (increasingPerm (n - 2) (by omega)).skewSum perm21 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm21]; omega, ?_, ?_⟩
  · intro x hx
    rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm21.size) = ⟨0, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide
  · intro x hx
    rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm21.size) = ⟨1, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide

private lemma perm_val_last_two_p3 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = n - 2 → (p.perm x).val = n - 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  have hp' : p = (increasingPerm (n - 1) (by omega)).skewSum perm1 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm1]; omega, ?_, ?_⟩
  · intro x hx
    have hlt : x.val < (increasingPerm (n - 1) (by omega)).size := by
      rw [size_increasingPerm]; omega
    rw [val_perm_skewSum]
    simp only [hlt, ↓reduceDIte, val_perm_increasingPerm, size_perm1]
    omega
  · intro x hx
    rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 1 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 1), _⟩ : Fin perm1.size) = ⟨0, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide

private lemma perm_val_last_two_q {n ℓ : ℕ} (hn : 4 ≤ n) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3)
    (q : PatternPerm)
    (hq : q = perm2431.inflate (![increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega),
      perm1, perm1] : Fin perm2431.size → PatternPerm)) :
    q.size = n ∧
      (∀ x : Fin q.size, x.val = n - 2 → (q.perm x).val = ℓ + 1) ∧
      (∀ x : Fin q.size, x.val = n - 1 → (q.perm x).val = 0) := by
  let k := n - ℓ - 2
  have hk : 0 < k := by omega
  let f132 : Fin perm132.size → PatternPerm := ![increasingPerm ℓ h1, increasingPerm k hk, perm1]
  let α := perm132.inflate f132
  have hvals := perm_perm132_inflate_values h1 hk f132 rfl
  have hα_sz : α.size = n - 1 := by dsimp [α]; rw [hvals.1]; omega
  have hq' : q = α.skewSum perm1 := hq.trans (inflate_perm2431_eq_skewSum _ _)
  subst hq'
  refine ⟨by rw [size_skewSum, hα_sz, size_perm1]; omega, ?_, ?_⟩
  · intro x hx
    rw [val_perm_skewSum]
    simp only [hα_sz, show x.val < n - 1 by omega, ↓reduceDIte, size_perm1]
    have hxval := hvals.2.2.2 ⟨x.val, by rw [hvals.1]; omega⟩ (by dsimp only; omega)
    dsimp [α] at hxval ⊢; omega
  · intro x hx
    rw [val_perm_skewSum]
    simp only [hα_sz, show ¬ x.val < n - 1 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 1), _⟩ : Fin perm1.size) = ⟨0, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide

private lemma patternPerm_perm_val_at_eq {π₁ π₂ : PatternPerm} (h : π₁ = π₂)
    {n i v₁ v₂ : ℕ} (hi : i < n) (hs₁ : π₁.size = n) (hs₂ : π₂.size = n)
    (h1 : ∀ x : Fin π₁.size, x.val = i → (π₁.perm x).val = v₁)
    (h2 : ∀ x : Fin π₂.size, x.val = i → (π₂.perm x).val = v₂) : v₁ = v₂ := by
  subst h
  have := h1 ⟨i, hs₁ ▸ hi⟩ rfl
  have := h2 ⟨i, hs₂ ▸ hi⟩ rfl
  omega

/-- Cardinality of `skewDecompLambdaFinset n` is `n` for all `n ≥ 4`. -/
theorem card_skewDecompLambdaFinset {n : ℕ} (hn : 4 ≤ n) :
    (skewDecompLambdaFinset n).card = n := by
  rw [skewDecompLambdaFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  have hn2 : increasingPerm (max 1 (n - 2)) (by omega) = increasingPerm (n - 2) (by omega) :=
    increasingPerm_congr (by omega)
  have hn1 : increasingPerm (max 1 (n - 1)) (by omega) = increasingPerm (n - 1) (by omega) :=
    increasingPerm_congr (by omega)
  let p1 := perm21.inflate (![increasingPerm (n - 2) (by omega), perm12] :
    Fin perm21.size → PatternPerm)
  let p2 := perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
    Fin perm21.size → PatternPerm)
  let p3 := perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
    Fin perm21.size → PatternPerm)
  let g : ℕ → PatternPerm := fun ℓ ↦
    perm2431.inflate (![increasingPerm (max 1 ℓ) (by omega),
      increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
      Fin perm2431.size → PatternPerm)
  let S := (Finset.Icc 1 (n - 3)).image g
  have hset_eq : ({perm21.inflate (![increasingPerm (max 1 (n - 2)) (by omega), perm12] :
        Fin perm21.size → PatternPerm),
      perm21.inflate (![increasingPerm (max 1 (n - 2)) (by omega), perm21] :
        Fin perm21.size → PatternPerm),
      perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
        Fin perm21.size → PatternPerm)} : Finset PatternPerm) = {p1, p2, p3} := by
    simp_rw [hn2, hn1]; rfl
  change ({_, _, _} ∪ S).card = n
  rw [hset_eq]
  obtain ⟨hs1, _, h1b⟩ := perm_val_last_two_p1 hn p1 rfl
  obtain ⟨hs2, h2a, h2b⟩ := perm_val_last_two_p2 hn p2 rfl
  obtain ⟨hs3, h3a, h3b⟩ := perm_val_last_two_p3 hn p3 rfl
  have hg_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n - 3 →
      (g ℓ).size = n ∧
      (∀ x : Fin (g ℓ).size, x.val = n - 2 → ((g ℓ).perm x).val = ℓ + 1) ∧
      (∀ x : Fin (g ℓ).size, x.val = n - 1 → ((g ℓ).perm x).val = 0) := by
    intro ℓ h1 h2
    have hge : g ℓ = perm2431.inflate (![increasingPerm ℓ h1,
        increasingPerm (n - ℓ - 2) (by omega), perm1, perm1] :
        Fin perm2431.size → PatternPerm) := by
      refine congrArg perm2431.inflate ?_
      funext r
      rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl
      · exact increasingPerm_congr (by omega)
      · exact increasingPerm_congr (by omega)
      · rfl
      · rfl
    exact perm_val_last_two_q hn h1 h2 (g ℓ) hge
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : n - 1 < n) hs1 hs2 h1b h2b; omega
  have h13 : p1 ≠ p3 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : n - 1 < n) hs1 hs3 h1b h3b; omega
  have h23 : p2 ≠ p3 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : n - 2 < n) hs2 hs3 h2a h3a; omega
  have hdisj : Disjoint ({p1, p2, p3} : Finset PatternPerm) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    rcases Finset.mem_image.mp hxS with ⟨ℓ, hℓ, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
    obtain ⟨hsg, hga, hgb⟩ := hg_eq ℓ h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with heq | heq | heq
    · have := patternPerm_perm_val_at_eq heq (by omega : n - 1 < n) hsg hs1 hgb h1b; omega
    · have := patternPerm_perm_val_at_eq heq (by omega : n - 2 < n) hsg hs2 hga h2a; omega
    · have := patternPerm_perm_val_at_eq heq (by omega : n - 2 < n) hsg hs3 hga h3a; omega
  have hS_card : S.card = n - 3 := by
    rw [Finset.card_image_of_injOn]
    · simp only [Nat.card_Icc]; omega
    · intro a ha b hb hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      obtain ⟨hsa, haa, _⟩ := hg_eq a ha1 ha2
      obtain ⟨hsb, hbb, _⟩ := hg_eq b hb1 hb2
      have := patternPerm_perm_val_at_eq hab (by omega : n - 2 < n) hsa hsb haa hbb
      omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton, hS_card]
  omega

/-- **Lemma 2.2 (`\label{Av1(lambda):21}`)**: A skew-sum decomposable permutation of size `n ≥ 4`
avoids $\lambda$ if and only if it belongs to `skewDecompLambdaFinset n` (of cardinality `n`). -/
theorem skewDecomposable_avoids_popLambda_iff {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hsz : π.size = n) :
    (π.IsSkewReducible ∧ π.AvoidsPOP popLambda) ↔ π ∈ skewDecompLambdaFinset n := by
  constructor
  · rintro ⟨hskew, hπ⟩
    obtain ⟨⟨α, β⟩, ⟨hα_ind, hπ_eq⟩, _⟩ :=
      existsUnique_skewSum_left_irreducible hskew
    dsimp only at hα_ind hπ_eq
    have hsz_sum : α.size + β.size = n := by rw [← hsz, hπ_eq, size_skewSum]
    have hβ_le2 : β.size ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ β.size := by omega
      have hpop := (avoidsPOP_popLambda_iff _).mp (hπ_eq ▸ hπ)
      let i0 : Fin (α.skewSum β).size :=
        ⟨0, by rw [size_skewSum]; have := α.size_pos; omega⟩
      let j0 : Fin (α.skewSum β).size := ⟨α.size, by rw [size_skewSum]; omega⟩
      let k0 : Fin (α.skewSum β).size := ⟨α.size + 1, by rw [size_skewSum]; omega⟩
      let l0 : Fin (α.skewSum β).size := ⟨α.size + 2, by rw [size_skewSum]; omega⟩
      refine hpop i0 j0 k0 l0 (Fin.lt_def.mpr α.size_pos)
        (Fin.lt_def.mpr (by dsimp [j0, k0]; omega))
        (Fin.lt_def.mpr (by dsimp [k0, l0]; omega)) ⟨?_, ?_⟩
      · rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
        simp only [i0, j0, α.size_pos, ↓reduceDIte, lt_self_iff_false]
        have := (β.perm ⟨0, by omega⟩).isLt; omega
      · rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
        simp only [i0, l0, α.size_pos, ↓reduceDIte, show ¬ α.size + 2 < α.size by omega]
        have := (β.perm ⟨2, by omega⟩).isLt; omega
    have hβ_pos := β.size_pos
    rw [mem_skewDecompLambdaFinset_iff hn]
    rcases (by omega : β.size = 2 ∨ β.size = 1) with hβ2 | hβ1
    · have hα_sz : α.size = n - 2 := by omega
      have hα_inc : α = increasingPerm (n - 2) (by omega) := by
        rw [eq_increasingPerm_iff]
        refine ⟨hα_sz, fun u v huv ↦ ?_⟩
        have hpop := (avoidsPOP_popLambda_iff _).mp (hπ_eq ▸ hπ)
        let iu : Fin (α.skewSum β).size := ⟨u.val, by rw [size_skewSum]; omega⟩
        let iv : Fin (α.skewSum β).size := ⟨v.val, by rw [size_skewSum]; omega⟩
        let ik : Fin (α.skewSum β).size := ⟨α.size, by rw [size_skewSum]; omega⟩
        let il : Fin (α.skewSum β).size := ⟨α.size + 1, by rw [size_skewSum]; omega⟩
        have hnot := hpop iu iv ik il (Fin.lt_def.mpr huv) (Fin.lt_def.mpr v.isLt)
          (Fin.lt_def.mpr (by dsimp [ik, il]; omega))
        have hli : (α.skewSum β).perm il < (α.skewSum β).perm iu := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [iu, il, u.isLt, ↓reduceDIte, show ¬ α.size + 1 < α.size by omega]
          have := (β.perm ⟨1, by omega⟩).isLt; omega
        have hnotji : ¬ (α.skewSum β).perm iv < (α.skewSum β).perm iu :=
          fun hji ↦ hnot ⟨hji, hli⟩
        rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum] at hnotji
        simp only [iu, iv, u.isLt, v.isLt, ↓reduceDIte, Fin.eta] at hnotji
        have hne : α.perm u ≠ α.perm v := fun heq ↦ huv.ne (α.perm.injective heq)
        have hne' : (α.perm u).val ≠ (α.perm v).val := fun heq ↦ hne (Fin.ext heq)
        rw [Fin.lt_def]; omega
      rcases eq_of_size_eq_two hβ2 with rfl | rfl
      · exact Or.inl (by rw [hπ_eq, hα_inc, skewSumPerm_eq_perm21_inflate])
      · exact Or.inr (Or.inl (by rw [hπ_eq, hα_inc, skewSumPerm_eq_perm21_inflate]))
    · obtain rfl := eq_perm1_of_size_eq_one hβ1
      have hα_sz : α.size = n - 1 := by omega
      have hinit : ∀ u v : Fin α.size, u < v → v.val + 1 < α.size → α.perm u < α.perm v := by
        intro u v huv hv_lt
        have hpop := (avoidsPOP_popLambda_iff _).mp (hπ_eq ▸ hπ)
        let iu : Fin (α.skewSum perm1).size := ⟨u.val, by rw [size_skewSum]; omega⟩
        let iv : Fin (α.skewSum perm1).size := ⟨v.val, by rw [size_skewSum]; omega⟩
        let ik : Fin (α.skewSum perm1).size := ⟨α.size - 1, by rw [size_skewSum]; omega⟩
        let il : Fin (α.skewSum perm1).size :=
          ⟨α.size, by rw [size_skewSum, size_perm1]; omega⟩
        have hnot := hpop iu iv ik il (Fin.lt_def.mpr huv)
          (Fin.lt_def.mpr (by dsimp [iv, ik]; omega)) (Fin.lt_def.mpr (by dsimp [ik, il]; omega))
        have hli : (α.skewSum perm1).perm il < (α.skewSum perm1).perm iu := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [iu, il, u.isLt, ↓reduceDIte, lt_self_iff_false, size_perm1]
          have := (perm1.perm ⟨0, by decide⟩).isLt; omega
        have hnotji : ¬ (α.skewSum perm1).perm iv < (α.skewSum perm1).perm iu :=
          fun hji ↦ hnot ⟨hji, hli⟩
        rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum] at hnotji
        simp only [iu, iv, u.isLt, v.isLt, ↓reduceDIte, Fin.eta] at hnotji
        have hne : α.perm u ≠ α.perm v := fun heq ↦ huv.ne (α.perm.injective heq)
        have hne' : (α.perm u).val ≠ (α.perm v).val := fun heq ↦ hne (Fin.ext heq)
        rw [Fin.lt_def]; omega
      let last : Fin α.size := ⟨α.size - 1, by omega⟩
      let m := (α.perm last).val
      have hm_lt : m < n - 1 := by rw [← hα_sz]; exact (α.perm last).isLt
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have h0 : m = 0 := by omega
        refine (isSkewIrreducible_iff _).mp hα_ind ((isSkewReducible_iff α).mpr
          ⟨α.size - 1, by omega, by omega, fun i j hi hj ↦ ?_⟩)
        have hj_last : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
        have hi_ne : i ≠ last := fun heq ↦ by have := Fin.ext_iff.mp heq; dsimp [last] at *; omega
        have hne : α.perm i ≠ α.perm last := fun heq ↦ hi_ne (α.perm.injective heq)
        have hne' : (α.perm i).val ≠ m := fun heq ↦ hne (Fin.ext heq)
        rw [hj_last, Fin.lt_def]; change m < (α.perm i).val; omega
      by_cases hm_top : m = n - 2
      · have hα_inc : α = increasingPerm (n - 1) (by omega) := by
          rw [eq_increasingPerm_iff]
          refine ⟨hα_sz, fun u v huv ↦ ?_⟩
          by_cases hv_lt : v.val + 1 < α.size
          · exact hinit u v huv hv_lt
          · have hv_last : v = last := Fin.ext (by have := v.isLt; dsimp [last]; omega)
            have hu_ne : u ≠ last := fun heq ↦ huv.ne (heq.trans hv_last.symm)
            have hne : (α.perm u).val ≠ (α.perm last).val :=
              fun heq ↦ hu_ne (α.perm.injective (Fin.ext heq))
            rw [hv_last, Fin.lt_def]; change (α.perm u).val < m
            have := (α.perm u).isLt; omega
        exact Or.inr (Or.inr (Or.inl (by rw [hπ_eq, hα_inc, skewSumPerm_eq_perm21_inflate])))
      · have hm_le : m ≤ n - 3 := by omega
        have hα_eq : α = perm132.inflate (![increasingPerm m hm_pos,
            increasingPerm (n - m - 2) (by omega), perm1] :
            Fin perm132.size → PatternPerm) := by
          let T : Finset (Fin α.size) := Finset.univ.erase (α.perm last)
          have hT_card : T.card = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              hα_sz]
            omega
          let g₁ : Fin (n - 2) ↪o Fin α.size := OrderEmbedding.ofStrictMono
            (fun x ↦ α.perm ⟨x.val, by omega⟩)
            (fun x y hxy ↦ hinit _ _ (Fin.lt_def.mpr hxy) (by dsimp only; omega))
          let g₂ : Fin (n - 2) ↪o Fin α.size := OrderEmbedding.ofStrictMono
            (fun x ↦ ⟨if x.val < m then x.val else x.val + 1, by
              have := x.isLt; rw [hα_sz]; split_ifs <;> omega⟩)
            (fun x y hxy ↦ by
              rw [Fin.lt_def] at hxy ⊢; dsimp only; split_ifs <;> omega)
          have hg₁ : (g₁ : Fin (n - 2) → Fin α.size) = T.orderEmbOfFin hT_card :=
            Finset.orderEmbOfFin_unique hT_card (fun x ↦ Finset.mem_erase.mpr
              ⟨fun heq ↦ by
                have := Fin.ext_iff.mp (α.perm.injective heq); dsimp [last] at *; omega,
              Finset.mem_univ _⟩) g₁.strictMono
          have hg₂ : (g₂ : Fin (n - 2) → Fin α.size) = T.orderEmbOfFin hT_card :=
            Finset.orderEmbOfFin_unique hT_card (fun x ↦ Finset.mem_erase.mpr
              ⟨fun heq ↦ by
                have := Fin.ext_iff.mp heq
                change (if x.val < m then x.val else x.val + 1) = m at this
                split_ifs at this <;> omega,
              Finset.mem_univ _⟩) g₂.strictMono
          have hg_eq : ∀ x : Fin (n - 2),
              (α.perm ⟨x.val, by omega⟩).val = if x.val < m then x.val else x.val + 1 :=
            fun x ↦ congrArg Fin.val (congrFun (hg₁.trans hg₂.symm) x)
          let rhsVec : Fin perm132.size → PatternPerm :=
            ![increasingPerm m hm_pos, increasingPerm (n - m - 2) (by omega), perm1]
          have hvals := perm_perm132_inflate_values hm_pos (by omega : 0 < n - m - 2) rhsVec rfl
          let rhs := perm132.inflate rhsVec
          have hsz_eq : α.size = rhs.size := by rw [hα_sz, hvals.1]; omega
          refine @eq_of_size_eq α rhs hsz_eq fun x ↦ ?_
          by_cases hx_lt : x.val < n - 2
          · have h1 := hg_eq ⟨x.val, hx_lt⟩
            dsimp only at h1
            rw [show x = ⟨x.val, by omega⟩ from Fin.ext rfl, h1]
            split_ifs with hxm
            · exact (hvals.2.1 (x.cast hsz_eq) hxm).symm
            · exact (hvals.2.2.1 (x.cast hsz_eq) (by simp only [Fin.val_cast]; omega)
                (by simp only [Fin.val_cast]; omega)).symm
          · have hx_last : x = last := Fin.ext (by have := x.isLt; dsimp [last]; omega)
            rw [hx_last]
            change m = _
            exact (hvals.2.2.2 (last.cast hsz_eq)
              (by simp only [Fin.val_cast]; dsimp [last]; omega)).symm
        exact Or.inr (Or.inr (Or.inr ⟨m, hm_pos, hm_le, by
          rw [hπ_eq, hα_eq, ← inflate_perm2431_eq_skewSum]⟩))
  · intro hmem
    rw [mem_skewDecompLambdaFinset_iff hn] at hmem
    rcases hmem with rfl | rfl | rfl | ⟨ℓ, h1, h2, rfl⟩
    · refine ⟨isSkewDecomposable_perm21_inflate _ _, ?_⟩
      rw [← skewSumPerm_eq_perm21_inflate]
      exact avoidsPOP_popLambda_skewSum_of_mono_of_size_le_two
        (fun i j hij ↦ by
          rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]
          exact Fin.lt_def.mp hij) (by decide)
    · refine ⟨isSkewDecomposable_perm21_inflate _ _, ?_⟩
      rw [← skewSumPerm_eq_perm21_inflate]
      exact avoidsPOP_popLambda_skewSum_of_mono_of_size_le_two
        (fun i j hij ↦ by
          rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]
          exact Fin.lt_def.mp hij) (by decide)
    · refine ⟨isSkewDecomposable_perm21_inflate _ _, ?_⟩
      rw [← skewSumPerm_eq_perm21_inflate]
      exact avoidsPOP_popLambda_skewSum_of_mono_of_size_le_two
        (fun i j hij ↦ by
          rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]
          exact Fin.lt_def.mp hij) (by decide)
    · rw [inflate_perm2431_eq_skewSum]
      refine ⟨(isSkewReducible_iff_exists_skewSum _).mpr ⟨_, _, rfl⟩,
        avoidsPOP_popLambda_skewSum_perm1_of_init_mono fun i j hij hj_lt ↦ ?_⟩
      let f132 : Fin perm132.size → PatternPerm :=
        ![increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega), perm1]
      have hvals := perm_perm132_inflate_values h1 (by omega : 0 < n - ℓ - 2) f132 rfl
      let jv : ℕ := j.val
      have hjv : jv + 1 < (perm132.inflate f132).size := hj_lt
      have hsz_f : (perm132.inflate f132).size = ℓ + (n - ℓ - 2) + 1 := hvals.1
      rw [hsz_f] at hjv
      have hj1 : j.val < ℓ + (n - ℓ - 2) := by change jv < _; omega
      have hi1 : i.val < ℓ + (n - ℓ - 2) := lt_trans hij hj1
      rw [Fin.lt_def] at hij ⊢
      by_cases hiℓ : i.val < ℓ <;> by_cases hjℓ : j.val < ℓ
      · rw [hvals.2.1 i hiℓ, hvals.2.1 j hjℓ]; exact hij
      · rw [hvals.2.1 i hiℓ, hvals.2.2.1 j (by omega) hj1]; omega
      · omega
      · rw [hvals.2.2.1 i (by omega) hi1, hvals.2.2.1 j (by omega) hj1]; omega

/-! ### Lemma 2.3: Inflations of $2413$ Avoiding $\lambda$ -/

/-- The finset of size-`n` inflations of `2413` avoiding $\lambda$ (`4 ≤ n`), namely
`2413[I_ℓ, I_{n-ℓ-2}, 1, 1]` for `1 ≤ ℓ ≤ n - 3`. -/
def inflate2413LambdaFinset (n : ℕ) : Finset PatternPerm :=
  if 4 ≤ n then
    (Finset.Icc 1 (n - 3)).image fun ℓ ↦
      perm2413.inflate (![increasingPerm (max 1 ℓ) (by omega),
        increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
        Fin perm2413.size → PatternPerm)
  else ∅

theorem inflate2413LambdaFinset_def (n : ℕ) :
    inflate2413LambdaFinset n =
      if 4 ≤ n then
        (Finset.Icc 1 (n - 3)).image fun ℓ ↦
          perm2413.inflate (![increasingPerm (max 1 ℓ) (by omega),
            increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
            Fin perm2413.size → PatternPerm)
      else ∅ := by rfl

theorem mem_inflate2413LambdaFinset_iff {n : ℕ} (hn : 4 ≤ n) (π : PatternPerm) :
    π ∈ inflate2413LambdaFinset n ↔
      ∃ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3),
        π = perm2413.inflate (![increasingPerm ℓ h1,
          increasingPerm (n - ℓ - 2) (by omega), perm1, perm1] :
          Fin perm2413.size → PatternPerm) := by
  rw [inflate2413LambdaFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  simp only [Finset.mem_image, Finset.mem_Icc]
  have hcongr : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3),
      (perm2413.inflate (![increasingPerm (max 1 ℓ) (by omega),
        increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1, perm1] :
        Fin perm2413.size → PatternPerm)) =
      perm2413.inflate (![increasingPerm ℓ h1,
        increasingPerm (n - ℓ - 2) (by omega), perm1, perm1] :
        Fin perm2413.size → PatternPerm) := by
    intro ℓ h1 h2
    refine congrArg perm2413.inflate ?_
    funext r
    rcases fin4_eq_cases size_perm2413 r with rfl | rfl | rfl | rfl
    · exact increasingPerm_congr (by omega)
    · exact increasingPerm_congr (by omega)
    · rfl
    · rfl
  constructor
  · rintro ⟨ℓ, ⟨h1, h2⟩, rfl⟩
    exact ⟨ℓ, h1, h2, hcongr ℓ h1 h2⟩
  · rintro ⟨ℓ, h1, h2, rfl⟩
    exact ⟨ℓ, ⟨h1, h2⟩, hcongr ℓ h1 h2⟩

/-- Cardinality of `inflate2413LambdaFinset n` is `n - 3` for `4 ≤ n`. -/
theorem card_inflate2413LambdaFinset {n : ℕ} (hn : 4 ≤ n) :
    (inflate2413LambdaFinset n).card = n - 3 := by
  rw [inflate2413LambdaFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
    Finset.card_image_of_injOn]
  · simp only [Nat.card_Icc]; omega
  · intro a ha b hb hab
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
    let fa : Fin perm2413.size → PatternPerm :=
      ![increasingPerm (max 1 a) (by omega), increasingPerm (max 1 (n - a - 2)) (by omega),
        perm1, perm1]
    let fb : Fin perm2413.size → PatternPerm :=
      ![increasingPerm (max 1 b) (by omega), increasingPerm (max 1 (n - b - 2)) (by omega),
        perm1, perm1]
    change perm2413.inflate fa = perm2413.inflate fb at hab
    have hfun := inflate_blocks_unique_of_four_le isSimplePerm_perm2413 (by decide) hab
    have h0 := congrArg PatternPerm.size (congrFun hfun ⟨0, by decide⟩)
    have hfa0 : fa ⟨0, by decide⟩ = increasingPerm (max 1 a) (by omega) := rfl
    have hfb0 : fb ⟨0, by decide⟩ = increasingPerm (max 1 b) (by omega) := rfl
    rw [hfa0, hfb0, size_increasingPerm, size_increasingPerm] at h0
    omega

/-- **Lemma 2.3 (`\label{Av1(lambda):2413}`)**: A size-`n` inflation of `2413` (`n ≥ 4`) avoids
$\lambda$ if and only if it belongs to `inflate2413LambdaFinset n` (of cardinality `n - 3`). -/
theorem inflate2413_avoids_popLambda_iff {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hsz : π.size = n) :
    ((∃ α : Fin perm2413.size → PatternPerm, π = perm2413.inflate α) ∧ π.AvoidsPOP popLambda) ↔
      π ∈ inflate2413LambdaFinset n := by
  constructor
  · rintro ⟨⟨α, rfl⟩, hπ⟩
    have hsz_sum : (α ⟨0, by decide⟩).size + (α ⟨1, by decide⟩).size +
        (α ⟨2, by decide⟩).size + (α ⟨3, by decide⟩).size = n := by
      rw [← hsz, size_inflate, Fintype.sum_equiv (finCongr size_perm2413)
        (fun r : Fin perm2413.size ↦ (α r).size)
        (fun r : Fin 4 ↦ (α (r.cast size_perm2413.symm)).size)
        (fun _ ↦ congrArg (fun u ↦ (α u).size) (Fin.ext rfl)), Fin.sum_univ_four]
      rfl
    have hpop := (avoidsPOP_popLambda_iff _).mp hπ
    have h2 : (α ⟨2, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨2, by decide⟩).size := by have := (α ⟨2, by decide⟩).size_pos; omega
      refine hpop (inflateBlockEmb perm2413 α ⟨1, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm2413 α ⟨2, by decide⟩ ⟨0, by omega⟩)
        (inflateBlockEmb perm2413 α ⟨2, by decide⟩ ⟨1, by omega⟩)
        (inflateBlockEmb perm2413 α ⟨3, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm2413 α ⟨2, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact (perm_inflate_block_lt_iff (by decide) _ _).mpr (by decide)
      · exact (perm_inflate_block_lt_iff (by decide) _ _).mpr (by decide)
    have h3 : (α ⟨3, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨3, by decide⟩).size := by have := (α ⟨3, by decide⟩).size_pos; omega
      refine hpop (inflateBlockEmb perm2413 α ⟨1, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm2413 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm2413 α ⟨3, by decide⟩ ⟨0, by omega⟩)
        (inflateBlockEmb perm2413 α ⟨3, by decide⟩ ⟨1, by omega⟩)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm2413 α ⟨3, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        ⟨?_, ?_⟩
      · exact (perm_inflate_block_lt_iff (by decide) _ _).mpr (by decide)
      · exact (perm_inflate_block_lt_iff (by decide) _ _).mpr (by decide)
    have h0_inc : α ⟨0, by decide⟩ = increasingPerm (α ⟨0, by decide⟩).size (α _).size_pos := by
      rw [eq_increasingPerm_iff]; refine ⟨rfl, fun u v huv ↦ ?_⟩
      have hnot := hpop (inflateBlockEmb perm2413 α ⟨0, by decide⟩ u)
        (inflateBlockEmb perm2413 α ⟨0, by decide⟩ v)
        (inflateBlockEmb perm2413 α ⟨1, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm2413 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb_strictMono perm2413 α ⟨0, by decide⟩ huv)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
      have hli : (perm2413.inflate α).perm
            (inflateBlockEmb perm2413 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩) <
          (perm2413.inflate α).perm (inflateBlockEmb perm2413 α ⟨0, by decide⟩ u) :=
        (perm_inflate_block_lt_iff (by decide) ⟨0, (α _).size_pos⟩ u).mpr (by decide)
      have hnotji : ¬ (perm2413.inflate α).perm (inflateBlockEmb perm2413 α ⟨0, by decide⟩ v) <
          (perm2413.inflate α).perm (inflateBlockEmb perm2413 α ⟨0, by decide⟩ u) :=
        fun hji ↦ hnot ⟨hji, hli⟩
      rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block] at hnotji
      have hne : (α ⟨0, by decide⟩).perm u ≠ (α ⟨0, by decide⟩).perm v :=
        fun heq ↦ huv.ne ((α _).perm.injective heq)
      have hne' : ((α ⟨0, by decide⟩).perm u).val ≠ ((α ⟨0, by decide⟩).perm v).val :=
        fun heq ↦ hne (Fin.ext heq)
      rw [Fin.lt_def]; omega
    have h1_inc : α ⟨1, by decide⟩ = increasingPerm (α ⟨1, by decide⟩).size (α _).size_pos := by
      rw [eq_increasingPerm_iff]; refine ⟨rfl, fun u v huv ↦ ?_⟩
      have hnot := hpop (inflateBlockEmb perm2413 α ⟨1, by decide⟩ u)
        (inflateBlockEmb perm2413 α ⟨1, by decide⟩ v)
        (inflateBlockEmb perm2413 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm2413 α ⟨3, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb_strictMono perm2413 α ⟨1, by decide⟩ huv)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
      have hli : (perm2413.inflate α).perm
            (inflateBlockEmb perm2413 α ⟨3, by decide⟩ ⟨0, (α _).size_pos⟩) <
          (perm2413.inflate α).perm (inflateBlockEmb perm2413 α ⟨1, by decide⟩ u) :=
        (perm_inflate_block_lt_iff (by decide) ⟨0, (α _).size_pos⟩ u).mpr (by decide)
      have hnotji : ¬ (perm2413.inflate α).perm (inflateBlockEmb perm2413 α ⟨1, by decide⟩ v) <
          (perm2413.inflate α).perm (inflateBlockEmb perm2413 α ⟨1, by decide⟩ u) :=
        fun hji ↦ hnot ⟨hji, hli⟩
      rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block] at hnotji
      have hne : (α ⟨1, by decide⟩).perm u ≠ (α ⟨1, by decide⟩).perm v :=
        fun heq ↦ huv.ne ((α _).perm.injective heq)
      have hne' : ((α ⟨1, by decide⟩).perm u).val ≠ ((α ⟨1, by decide⟩).perm v).val :=
        fun heq ↦ hne (Fin.ext heq)
      rw [Fin.lt_def]; omega
    let ℓ := (α ⟨0, by decide⟩).size
    have hℓ1 : 1 ≤ ℓ := (α _).size_pos
    have hℓ2 : ℓ ≤ n - 3 := by have := (α ⟨1, by decide⟩).size_pos; omega
    rw [mem_inflate2413LambdaFinset_iff hn]
    refine ⟨ℓ, hℓ1, hℓ2, congrArg perm2413.inflate ?_⟩
    funext r
    rcases fin4_eq_cases size_perm2413 r with rfl | rfl | rfl | rfl
    · exact h0_inc
    · exact h1_inc.trans (increasingPerm_congr (by omega))
    · exact eq_perm1_of_size_eq_one h2
    · exact eq_perm1_of_size_eq_one h3
  · intro hmem
    rw [mem_inflate2413LambdaFinset_iff hn] at hmem
    rcases hmem with ⟨ℓ, h1, h2, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [avoidsPOP_popLambda_iff]
    let f : Fin perm2413.size → PatternPerm :=
      ![increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega), perm1, perm1]
    change ∀ i j k l : Fin (perm2413.inflate f).size, i < j → j < k → k < l →
      ¬ ((perm2413.inflate f).perm j < (perm2413.inflate f).perm i ∧
         (perm2413.inflate f).perm l < (perm2413.inflate f).perm i)
    rintro i j k l hij hjk hkl ⟨hji, _⟩
    obtain ⟨ri, ai, rfl⟩ := exists_inflateBlockEmb perm2413 f i
    obtain ⟨rj, aj, rfl⟩ := exists_inflateBlockEmb perm2413 f j
    obtain ⟨rk, ak, rfl⟩ := exists_inflateBlockEmb perm2413 f k
    obtain ⟨rl, al, rfl⟩ := exists_inflateBlockEmb perm2413 f l
    have hrij : ri ≤ rj := by
      rcases inflateBlockEmb_lt_iff.mp hij with h | ⟨rfl, _⟩
      · exact le_of_lt h
      · exact le_rfl
    have hj_lt2 : rj.val < 2 := by
      have hjk' := inflateBlockEmb_lt_iff.mp hjk
      have hkl' := inflateBlockEmb_lt_iff.mp hkl
      have hrj : rj.val < 4 := by simpa [size_perm2413] using rj.isLt
      have hrk : rk.val < 4 := by simpa [size_perm2413] using rk.isLt
      have hrl : rl.val < 4 := by simpa [size_perm2413] using rl.isLt
      by_contra hge2
      have h23 : rj.val = 2 ∨ rj.val = 3 := by omega
      rcases h23 with hj2 | hj3
      · have hrk' : rj < rk := by
          rcases hjk' with h | ⟨heq, hlt⟩
          · exact h
          · exfalso; subst heq
            have ha1 : (f rj).size = 1 := by
              rw [show rj = ⟨2, by decide⟩ from Fin.ext hj2]; exact size_perm1
            have := aj.isLt; have := ak.isLt; rw [Fin.lt_def] at hlt; simp at hlt; omega
        have hrk3 : rk.val = 3 := by have := Fin.lt_def.mp hrk'; omega
        rcases hkl' with h | ⟨heq, hlt⟩
        · have := Fin.lt_def.mp h; omega
        · subst heq
          have ha1 : (f rk).size = 1 := by
            rw [show rk = ⟨3, by decide⟩ from Fin.ext hrk3]; exact size_perm1
          have := ak.isLt; have := al.isLt; rw [Fin.lt_def] at hlt; simp at hlt; omega
      · rcases hjk' with h | ⟨heq, hlt⟩
        · have := Fin.lt_def.mp h; omega
        · subst heq
          have ha1 : (f rj).size = 1 := by
            rw [show rj = ⟨3, by decide⟩ from Fin.ext hj3]; exact size_perm1
          have := aj.isLt; have := ak.isLt; rw [Fin.lt_def] at hlt; simp at hlt; omega
    rcases lt_or_eq_of_le hrij with hlt | rfl
    · have hi0 : ri = ⟨0, by decide⟩ := Fin.ext (by have := Fin.lt_def.mp hlt; dsimp only; omega)
      have hj1 : rj = ⟨1, by decide⟩ := Fin.ext (by have := Fin.lt_def.mp hlt; dsimp only; omega)
      have hij_perm : (perm2413.inflate f).perm (inflateBlockEmb perm2413 f ri ai) <
          (perm2413.inflate f).perm (inflateBlockEmb perm2413 f rj aj) :=
        (perm_inflate_block_lt_iff (by rw [hi0, hj1]; decide) ai aj).mpr
          (by rw [hi0, hj1]; decide)
      exact absurd hji (not_lt_of_gt hij_perm)
    · have ha_lt : ai < aj := by
        rcases inflateBlockEmb_lt_iff.mp hij with h | ⟨_, h⟩
        · exact absurd h (lt_irrefl _)
        · simpa using h
      have hinc : ∀ r : Fin perm2413.size, r.val < 2 →
          ∀ a b : Fin (f r).size, a < b → (f r).perm a < (f r).perm b := by
        intro r hr a b hab
        rcases (by omega : r.val = 0 ∨ r.val = 1) with h0 | h1
        · have : r = ⟨0, by decide⟩ := Fin.ext h0; subst this
          rw [Fin.lt_def, perm_val_congr (show f ⟨0, by decide⟩ = increasingPerm ℓ h1 from rfl),
            perm_val_congr (show f ⟨0, by decide⟩ = increasingPerm ℓ h1 from rfl),
            val_perm_increasingPerm, val_perm_increasingPerm]
          exact Fin.lt_def.mp hab
        · have : r = ⟨1, by decide⟩ := Fin.ext h1; subst this
          rw [Fin.lt_def, perm_val_congr
              (show f ⟨1, by decide⟩ = increasingPerm (n - ℓ - 2) (by omega) from rfl),
            perm_val_congr
              (show f ⟨1, by decide⟩ = increasingPerm (n - ℓ - 2) (by omega) from rfl),
            val_perm_increasingPerm, val_perm_increasingPerm]
          exact Fin.lt_def.mp hab
      have hval_lt : (f ri).perm ai < (f ri).perm aj := hinc ri hj_lt2 ai aj ha_lt
      have hij_perm : (perm2413.inflate f).perm (inflateBlockEmb perm2413 f ri ai) <
          (perm2413.inflate f).perm (inflateBlockEmb perm2413 f ri aj) := by
        rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
        have : ((f ri).perm ai).val < ((f ri).perm aj).val := hval_lt
        omega
      exact absurd hji (not_lt_of_gt hij_perm)

/-! ### Theorem 2.4: Enumeration Recurrence for $Av_n(\lambda)$ and Shared Decomposition -/

/-- The finset of sum-indecomposable permutations of size `n` avoiding $\lambda$. -/
def sumIndecompLambdaFinset (n : ℕ) : Finset PatternPerm :=
  (avoidsPOPOfSize n popLambda).filter PatternPerm.IsSumIrreducible

theorem sumIndecompLambdaFinset_def (n : ℕ) :
    sumIndecompLambdaFinset n =
      (avoidsPOPOfSize n popLambda).filter PatternPerm.IsSumIrreducible := by rfl

@[simp, grind =] theorem mem_sumIndecompLambdaFinset_iff {n : ℕ} {π : PatternPerm} :
    π ∈ sumIndecompLambdaFinset n ↔
      π.size = n ∧ π.AvoidsPOP popLambda ∧ π.IsSumIrreducible := by
  simp [sumIndecompLambdaFinset_def, and_assoc]

/-- For `n ≥ 4`, `skewDecompLambdaFinset n` and `inflate2413LambdaFinset n` are disjoint. -/
theorem disjoint_skewDecompLambdaFinset_inflate2413 {n : ℕ} (hn : 4 ≤ n) :
    Disjoint (skewDecompLambdaFinset n) (inflate2413LambdaFinset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  have hsz : π.size = n := by
    rw [mem_inflate2413LambdaFinset_iff hn] at h2
    rcases h2 with ⟨ℓ, h1', h2', rfl⟩
    rw [size_perm2413_inflate, size_increasingPerm, size_increasingPerm, size_perm1]; omega
  have hskew : π.IsSkewReducible := ((skewDecomposable_avoids_popLambda_iff hn hsz).mpr h1).1
  rw [mem_inflate2413LambdaFinset_iff hn] at h2
  rcases h2 with ⟨ℓ, h1', h2', rfl⟩
  let f : Fin perm2413.size → PatternPerm :=
    ![increasingPerm ℓ h1', increasingPerm (n - ℓ - 2) (by omega), perm1, perm1]
  exact (isSkewIrreducible_iff _).mp
    (isSkewIrreducible_inflate_of_isSimplePerm_of_four_le
      isSimplePerm_perm2413 (by decide) f) hskew

/-- For `n ≥ 4`, the sum-indecomposable permutations in `Av_n(\lambda)` are precisely the disjoint
union of `skewDecompLambdaFinset n` and `inflate2413LambdaFinset n`. -/
theorem sumIndecompLambdaFinset_eq_union {n : ℕ} (hn : 4 ≤ n) :
    sumIndecompLambdaFinset n = skewDecompLambdaFinset n ∪ inflate2413LambdaFinset n := by
  ext π
  simp only [mem_sumIndecompLambdaFinset_iff, Finset.mem_union]
  constructor
  · rintro ⟨hsz, hπ, hind⟩
    obtain ⟨σ, hσ, hσ2, α, hπ_eq⟩ := exists_inflate_isSimplePerm_of_two_le (by omega : 2 ≤ π.size)
    have hσ_av : σ.AvoidsPOP popLambda := hπ.anti_left (hπ_eq ▸ le_inflate_base σ α)
    rcases (isSimplePerm_avoids_popLambda_iff hσ).mp hσ_av with rfl | rfl | rfl | rfl
    · simp [size_perm1] at hσ2
    · exfalso
      refine (isSumIrreducible_iff _).mp hind
        ((isSumReducible_iff_exists_directSum _).mpr ⟨α 0, α 1, ?_⟩)
      rw [hπ_eq, perm12_inflate]
    · exact Or.inl ((skewDecomposable_avoids_popLambda_iff hn hsz).mp
        ⟨by rw [hπ_eq, perm21_inflate]; exact isSkewReducible_skewSum (α 0) (α 1), hπ⟩)
    · exact Or.inr ((inflate2413_avoids_popLambda_iff hn hsz).mp ⟨⟨α, hπ_eq⟩, hπ⟩)
  · rintro (h1 | h2)
    · have hsz : π.size = n := by
        rw [mem_skewDecompLambdaFinset_iff hn] at h1
        rcases h1 with rfl | rfl | rfl | ⟨ℓ, h1', h2', rfl⟩
        · rw [← skewSumPerm_eq_perm21_inflate, size_skewSum]
          simp [size_increasingPerm, size_perm12]; omega
        · rw [← skewSumPerm_eq_perm21_inflate, size_skewSum]
          simp [size_increasingPerm, size_perm21]; omega
        · rw [← skewSumPerm_eq_perm21_inflate, size_skewSum]
          simp [size_increasingPerm, size_perm1]; omega
        · rw [size_perm2431_inflate, size_increasingPerm, size_increasingPerm, size_perm1]; omega
      obtain ⟨hskew, hπ⟩ := (skewDecomposable_avoids_popLambda_iff hn hsz).mpr h1
      exact ⟨hsz, hπ, (isSumIrreducible_iff _).mpr
        (fun hsum ↦ not_isSumReducible_and_isSkewReducible π ⟨hsum, hskew⟩)⟩
    · have hsz : π.size = n := by
        rw [mem_inflate2413LambdaFinset_iff hn] at h2
        rcases h2 with ⟨ℓ, h1', h2', rfl⟩
        rw [size_perm2413_inflate, size_increasingPerm, size_increasingPerm, size_perm1]; omega
      obtain ⟨⟨α, hα⟩, hπ⟩ := (inflate2413_avoids_popLambda_iff hn hsz).mpr h2
      refine ⟨hsz, hπ, ?_⟩
      rw [hα]
      exact isSumIrreducible_inflate_of_isSimplePerm_of_four_le
        isSimplePerm_perm2413 (by decide) α

/-- Number of sum-indecomposable permutations in `Av_n(\lambda)`: `1` at `n = 1` and `2n - 3` for
`n ≥ 2`. -/
theorem card_sumIndecompLambdaFinset_one : (sumIndecompLambdaFinset 1).card = 1 := by
  have heq : sumIndecompLambdaFinset 1 = {perm1} := by
    ext π; simp only [mem_sumIndecompLambdaFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨h1, _⟩ ↦ eq_perm1_of_size_eq_one h1, ?_⟩
    rintro rfl
    exact ⟨size_perm1, avoidsPOP_of_size_lt (by rw [size_perm1, size_popLambda]; decide),
      isSumIrreducible_perm1⟩
  rw [heq, Finset.card_singleton]

/-- For every `n ≥ 2`, there are `2n - 3` sum-indecomposable permutations in `Av_n(\lambda)`. -/
theorem card_sumIndecompLambdaFinset {n : ℕ} (hn : 2 ≤ n) :
    (sumIndecompLambdaFinset n).card = 2 * n - 3 := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | h4
  · have heq : sumIndecompLambdaFinset 2 = {perm21} := by
      ext π; simp only [mem_sumIndecompLambdaFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨h2, _, hind⟩
        rcases eq_of_size_eq_two h2 with rfl | rfl
        · exact absurd isSumReducible_perm12 ((isSumIrreducible_iff _).mp hind)
        · rfl
      · rintro rfl
        exact ⟨size_perm21, avoidsPOP_of_size_lt (by rw [size_perm21, size_popLambda]; decide),
          isSumIrreducible_perm21⟩
    rw [heq, Finset.card_singleton]
  · have heq : sumIndecompLambdaFinset 3 = {perm231, perm312, perm321} := by
      ext π; simp only [mem_sumIndecompLambdaFinset_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h3, _, hind⟩
        rcases eq_of_size_eq_three h3 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide : perm123.IsSumReducible) ((isSumIrreducible_iff _).mp hind)
        · exact absurd (by decide : perm132.IsSumReducible) ((isSumIrreducible_iff _).mp hind)
        · exact absurd (by decide : perm213.IsSumReducible) ((isSumIrreducible_iff _).mp hind)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨size_perm231, avoidsPOP_of_size_lt (by rw [size_perm231, size_popLambda]; decide),
            by decide⟩
        · exact ⟨size_perm312, avoidsPOP_of_size_lt (by rw [size_perm312, size_popLambda]; decide),
            by decide⟩
        · exact ⟨size_perm321, avoidsPOP_of_size_lt (by rw [size_perm321, size_popLambda]; decide),
            by decide⟩
    rw [heq, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_singleton]
  · rw [sumIndecompLambdaFinset_eq_union h4,
      Finset.card_union_of_disjoint (disjoint_skewDecompLambdaFinset_inflate2413 h4),
      card_skewDecompLambdaFinset h4, card_inflate2413LambdaFinset h4]
    omega

/-- Shared direct-sum decomposition recurrence: for any permutation-class predicate `P` closed
under `directSum` (`P (α.directSum β) ↔ P α ∧ P β`), every `n ≥ 1` satisfies
`|P_n| = |P_n^{ind}| + ∑_{i=1}^{n-1} |P_i^{ind}| · |P_{n-i}|`. -/
theorem card_avoids_directSum_rec (P : PatternPerm → Prop) [DecidablePred P]
    (hds : ∀ α β : PatternPerm, P (α.directSum β) ↔ P α ∧ P β) {n : ℕ} (_hn : 1 ≤ n) :
    ((permsOfSize n).filter P).card =
      ((permsOfSize n).filter fun π ↦ P π ∧ π.IsSumIrreducible).card +
        ∑ i ∈ Finset.Ico 1 n,
          ((permsOfSize i).filter fun α ↦ P α ∧ α.IsSumIrreducible).card *
            ((permsOfSize (n - i)).filter P).card := by
  let A := (permsOfSize n).filter P
  let I := (permsOfSize n).filter fun π ↦ P π ∧ π.IsSumIrreducible
  let D := (permsOfSize n).filter fun π ↦ P π ∧ π.IsSumReducible
  have hA_eq : A = I ∪ D := by
    ext π; simp only [A, I, D, Finset.mem_union, Finset.mem_filter, mem_permsOfSize,
      isSumIrreducible_iff]
    tauto
  have hdisj : Disjoint I D := by
    rw [Finset.disjoint_left]; intro π hI hD
    exact ((isSumIrreducible_iff _).mp (Finset.mem_filter.mp hI).2.2)
      ((Finset.mem_filter.mp hD).2.2)
  let S := (Finset.Ico 1 n).sigma fun i ↦
    ((permsOfSize i).filter fun α ↦ P α ∧ α.IsSumIrreducible) ×ˢ
      ((permsOfSize (n - i)).filter P)
  have hbij : S.card = D.card := by
    refine Finset.card_bij (fun p _ ↦ p.2.1.directSum p.2.2) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hi, hp2⟩
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
      rcases Finset.mem_product.mp hp2 with ⟨hα, hβ⟩
      rcases Finset.mem_filter.mp hα with ⟨hαsz, hPα, _⟩
      rcases Finset.mem_filter.mp hβ with ⟨hβsz, hPβ⟩
      rw [mem_permsOfSize] at hαsz hβsz
      refine Finset.mem_filter.mpr ⟨mem_permsOfSize.mpr ?_, (hds _ _).mpr ⟨hPα, hPβ⟩,
        (isSumReducible_iff_exists_directSum _).mpr ⟨_, _, rfl⟩⟩
      rw [size_directSum, hαsz, hβsz]; omega
    · rcases p₁ with ⟨i₁, α₁, β₁⟩; rcases p₂ with ⟨i₂, α₂, β₂⟩
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hp1⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨hα₁, _⟩
      rcases Finset.mem_product.mp hp2 with ⟨hα₂, _⟩
      have hα₁_mem := Finset.mem_filter.mp hα₁
      have hα₂_mem := Finset.mem_filter.mp hα₂
      have hsz₁ : α₁.size = i₁ := mem_permsOfSize.mp hα₁_mem.1
      have hsz₂ : α₂.size = i₂ := mem_permsOfSize.mp hα₂_mem.1
      obtain ⟨rfl, rfl⟩ := directSum_inj_of_isSumIrreducible_left hα₁_mem.2.2 hα₂_mem.2.2 heq
      have hi_eq : i₁ = i₂ := hsz₁.symm.trans hsz₂
      subst hi_eq; rfl
    · rcases Finset.mem_filter.mp hπ with ⟨hπsz, hPπ, hdecomp⟩
      rw [mem_permsOfSize] at hπsz
      obtain ⟨⟨α, β⟩, ⟨hα_ind, hπ_eq⟩, _⟩ :=
        existsUnique_directSum_left_irreducible hdecomp
      dsimp only at hα_ind hπ_eq
      have hsz_sum : α.size + β.size = n := by rw [← hπsz, hπ_eq, size_directSum]
      have hPαβ := (hds α β).mp (hπ_eq ▸ hPπ)
      refine ⟨⟨α.size, α, β⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr
        ⟨α.size_pos, by dsimp only; have := β.size_pos; omega⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩,
        hπ_eq.symm⟩
      · exact Finset.mem_filter.mpr ⟨mem_permsOfSize.mpr rfl, hPαβ.1, hα_ind⟩
      · exact Finset.mem_filter.mpr ⟨mem_permsOfSize.mpr (by dsimp only; omega), hPαβ.2⟩
  have hS_card : S.card = ∑ i ∈ Finset.Ico 1 n,
      ((permsOfSize i).filter fun α ↦ P α ∧ α.IsSumIrreducible).card *
        ((permsOfSize (n - i)).filter P).card := by
    simp [S, Finset.card_sigma, Finset.card_product]
  change A.card = I.card + _
  rw [hA_eq, Finset.card_union_of_disjoint hdisj, ← hbij, hS_card]

/-- **Theorem 2.4 (`\label{theorem:Av1(lambda)}`, sharp recurrence)**: For all `n ≥ 4`,
`|Av_n(\lambda)| = 2n - 3 + |Av_{n-1}(\lambda)| + ∑_{i=2}^{n-1} (2i - 3) |Av_{n-i}(\lambda)|`. -/
theorem card_avoidsPOPOfSize_popLambda_rec {n : ℕ} (hn : 4 ≤ n) :
    (avoidsPOPOfSize n popLambda).card =
      2 * n - 3 + (avoidsPOPOfSize (n - 1) popLambda).card +
        ∑ i ∈ Finset.Ico 2 n, (2 * i - 3) * (avoidsPOPOfSize (n - i) popLambda).card := by
  have hrec := card_avoids_directSum_rec (fun π ↦ π.AvoidsPOP popLambda)
    avoidsPOP_popLambda_directSum_iff (by omega : 1 ≤ n)
  have hAv : ∀ k, (permsOfSize k).filter (fun π ↦ π.AvoidsPOP popLambda) =
      avoidsPOPOfSize k popLambda := fun k ↦ (avoidsPOPOfSize_def k popLambda).symm
  have hInd : ∀ k, ((permsOfSize k).filter fun π ↦ π.AvoidsPOP popLambda ∧
      π.IsSumIrreducible) = sumIndecompLambdaFinset k := fun k ↦ by
    ext π; simp [mem_sumIndecompLambdaFinset_iff]
  rw [hAv n, hInd n] at hrec
  simp_rw [hInd, hAv] at hrec
  have hIco : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), card_sumIndecompLambdaFinset_one, one_mul,
    card_sumIndecompLambdaFinset (by omega)] at hrec
  rw [hrec]
  have hsum : ∑ i ∈ Finset.Ico 2 n,
      (sumIndecompLambdaFinset i).card * (avoidsPOPOfSize (n - i) popLambda).card =
      ∑ i ∈ Finset.Ico 2 n, (2 * i - 3) * (avoidsPOPOfSize (n - i) popLambda).card := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [card_sumIndecompLambdaFinset (Finset.mem_Ico.mp hi).1]
  rw [hsum]; omega

/-- Erratum for Theorem 2.4 (`\label{theorem:Av1(lambda)}`): the literal sum starting at `i = 1`
with `(2i - 3)` assigns weight `2·1 - 3 = -1` (instead of `1`) to `|Av_{n-1}(\lambda)|`, yielding
`4` rather than `16` at `n = 4`. -/
theorem erratum_thm2_4_i1 :
    (2 * (4 : ℤ) - 3 + ∑ i ∈ Finset.Ico 1 4,
      ((2 : ℤ) * i - 3) * (avoidsPOPOfSize (4 - i) popLambda).card) = 4 ∧
      ((avoidsPOPOfSize 4 popLambda).card : ℤ) = 16 ∧
      (2 * (4 : ℤ) - 3 + ∑ i ∈ Finset.Ico 1 4,
        ((2 : ℤ) * i - 3) * (avoidsPOPOfSize (4 - i) popLambda).card) ≠
        (avoidsPOPOfSize 4 popLambda).card := by
  have hc1 : (avoidsPOPOfSize 1 popLambda).card = 1 :=
    card_avoidsPOPOfSize_of_lt (by omega) (by rw [size_popLambda]; decide)
  have hc2 : (avoidsPOPOfSize 2 popLambda).card = 2 :=
    card_avoidsPOPOfSize_of_lt (by omega) (by rw [size_popLambda]; decide)
  have hc3 : (avoidsPOPOfSize 3 popLambda).card = 6 :=
    card_avoidsPOPOfSize_of_lt (by omega) (by rw [size_popLambda]; decide)
  have hc4 : (avoidsPOPOfSize 4 popLambda).card = 16 := by
    rw [card_avoidsPOPOfSize_popLambda_rec (by omega),
      show Finset.Ico 2 4 = {2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hc1, hc2, hc3]
  have hsum14 : Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
  have hwrong : (2 * (4 : ℤ) - 3 + ∑ i ∈ Finset.Ico 1 4,
      ((2 : ℤ) * i - 3) * (avoidsPOPOfSize (4 - i) popLambda).card) = 4 := by
    rw [hsum14, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hc1, hc2, hc3]
  refine ⟨hwrong, by exact_mod_cast hc4, ?_⟩
  rw [hwrong, hc4]; norm_num

end Papers.arxiv_2101_12061
