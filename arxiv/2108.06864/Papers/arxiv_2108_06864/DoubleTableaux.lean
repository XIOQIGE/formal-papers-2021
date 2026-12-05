module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2108_06864.DoubleTableauxDefs

/-!
# Leading Monomials of Standard Monomials and Linear Independence

Row-decomposition and prefix-comparison properties of double tableaux, the triangular
leading-monomial theorem for $Q_h^R(J_1 \cdots J_m)$ with $\pm 1$ leading coefficient, and linear
independence of standard monomials over arbitrary commutative rings:

1. **Row decomposition and prefix comparison**: `DoubleTableau.snoc_toMonomial_and_word`,
   `tableauOfElemWord_append_singleton`, `DoubleTableau.lt_of_row_prefix_le_and_ne`, and
   `DoubleTableau.lt_of_row_prefix_le`.
2. **Leading-monomial theorem and linear independence**: minor-word evaluation (`evalMinorWord`,
   `quotEvalMinorWord`), monomial expansion `tildeQHom_eval_eq_sum`, leading tableau
   `leadingTableau`, leading-monomial bound and $\pm 1$ coefficient
   (`coeff_tableau_qHom_unit_and_support_le`, `leadingTableau_qHom_standardMonomial`),
   identification $\mathrm{Ld} \circ Q_h^R = T \circ \pi_h^{-1}$ and injectivity
   (`leadingTableau_qHom_eq_stdTableauOf`, `leadingTableau_qHom_injective`), and $R$-linear
   independence (`linearIndependent_qHom_standardMonomials`,
   `linearIndependent_quotEvalMinorWord_standardMonomials`).

## Main declarations

- `Papers.arxiv_2108_06864.evalMinorWord`, `Papers.arxiv_2108_06864.quotEvalMinorWord`,
  `Papers.arxiv_2108_06864.tildeQHom_eval_eq_sum`, `Papers.arxiv_2108_06864.leadingTableau`
- `Papers.arxiv_2108_06864.coeff_tableau_qHom_unit_and_support_le`,
  `Papers.arxiv_2108_06864.leadingTableau_qHom_standardMonomial`,
  `Papers.arxiv_2108_06864.leadingTableau_qHom_eq_stdTableauOf`,
  `Papers.arxiv_2108_06864.leadingTableau_qHom_injective`
- `Papers.arxiv_2108_06864.linearIndependent_qHom_standardMonomials`,
  `Papers.arxiv_2108_06864.linearIndependent_quotEvalMinorWord_standardMonomials`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013), Section 3 ("Double tableaux", Lemma 3.1): `tildeQHom_eval_eq_sum`,
  `leadingTableau`, `coeff_tableau_qHom_unit_and_support_le`,
  `leadingTableau_qHom_standardMonomial`, `leadingTableau_qHom_eq_stdTableauOf`,
  `leadingTableau_qHom_injective`, `linearIndependent_qHom_standardMonomials`,
  `linearIndependent_quotEvalMinorWord_standardMonomials`.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix

/-! ### 1. Row-decomposition and prefix-comparison lemmas on `DoubleTableau` -/

private lemma list_lex_lt_of_diff_b {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α} (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
      (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) →
      l₁[i]'hi₁ < l₂[i]'hi₂ → l₁ < l₂
  | _ :: _, _ :: _, 0, _, _, _, hlt => List.Lex.rel hlt
  | x :: xs, y :: ys, i + 1, hi₁, hi₂, hpref, hlt => by
    have hxy : x = y := hpref 0 (Nat.succ_pos _); subst hxy
    exact List.Lex.cons (list_lex_lt_of_diff_b i (Nat.lt_of_succ_lt_succ hi₁)
      (Nat.lt_of_succ_lt_succ hi₂) (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)

private lemma list_append_lex_lt_iff_of_len_eq {α : Type*} [LinearOrder α] :
    ∀ {a₁ a₂ : List α} (b₁ b₂ : List α), a₁.length = a₂.length →
      (a₁ ++ b₁ < a₂ ++ b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂))
  | [], [], b₁, b₂, _ => by simp
  | x :: xs, y :: ys, b₁, b₂, hlen => by
    change List.Lex (· < ·) (x :: (xs ++ b₁)) (y :: (ys ++ b₂)) ↔
      List.Lex (· < ·) (x :: xs) (y :: ys) ∨ (x :: xs = y :: ys ∧ b₁ < b₂)
    constructor
    · intro h; cases h with
      | rel hxy => exact Or.inl (List.Lex.rel hxy)
      | cons htail =>
        rcases (list_append_lex_lt_iff_of_len_eq b₁ b₂ (by simpa using hlen)).mp htail with
          hxs | ⟨rfl, hb⟩
        · exact Or.inl (List.Lex.cons hxs)
        · exact Or.inr ⟨rfl, hb⟩
    · rintro (h | ⟨heq, hb⟩)
      · cases h with
        | rel hxy => exact List.Lex.rel hxy
        | cons hxs =>
          exact List.Lex.cons ((list_append_lex_lt_iff_of_len_eq b₁ b₂
            (by simpa using hlen)).mpr (Or.inl hxs))
      · injection heq with hxy hxs; subst hxy; subst hxs
        exact List.Lex.cons ((list_append_lex_lt_iff_of_len_eq b₁ b₂ rfl).mpr (Or.inr ⟨rfl, hb⟩))

private lemma list_lt_append_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    ∀ L : List α, L < L ++ (x :: xs)
  | [] => List.Lex.nil
  | _ :: as => List.Lex.cons (list_lt_append_cons x xs as)

/-- Standardness is preserved under dropping a trailing factor from an element-sequence word. -/
theorem IsStandardElemWord.of_append_right {p q : ℕ} {es : List (ArcElemSeq p q)}
    {E : ArcElemSeq p q} (hstd : IsStandardElemWord (es ++ [E])) : IsStandardElemWord es := by
  refine ⟨fun a ha ↦ ?_, fun h0 ↦ ?_, fun a ha E' hnorm hdom ↦ ?_⟩
  · have h := hstd.1 a (by simp; omega)
    rwa [List.getElem_append_left (by omega), List.getElem_append_left ha] at h
  · have h := hstd.2.1 (by simp)
    rwa [List.getElem_append_left h0] at h
  · have h1 : (es ++ [E])[a + 1]'(by simp; omega) = es[a + 1] := List.getElem_append_left ha
    have h0 : (es ++ [E])[a]'(by simp; omega) = es[a] := List.getElem_append_left (by omega)
    have h := hstd.2.2 a (by simp; omega) E' (h1.symm ▸ hnorm) (h0.symm ▸ hdom)
    rwa [h1] at h

private lemma word_eq_rowWord_of_m_eq_one {p q h : ℕ} (R : DoubleTableau p q h)
    (hm : R.m = 1) : R.word = R.rowWord ⟨0, hm ▸ Nat.one_pos⟩ := by
  rcases R with ⟨m, y, z, yv, zv, rn, ym, zm⟩; dsimp only at hm; subst hm
  rw [DoubleTableau.word_def, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil]; rfl

/-- Decomposition of `toMonomial` and `word` when a tableau splits into `T₀.m` rows followed by
one row `R`. -/
theorem DoubleTableau.snoc_toMonomial_and_word {p q h : ℕ}
    (T T₀ R : DoubleTableau p q h) (hm : T.m = T₀.m + 1) (hR : R.m = 1)
    (hpref_y : ∀ s : Fin T₀.m, ∀ l : Fin h, T.y ⟨s.1, by omega⟩ l = T₀.y s l)
    (hpref_z : ∀ s : Fin T₀.m, ∀ l : Fin h, T.z ⟨s.1, by omega⟩ l = T₀.z s l)
    (hlast_y : ∀ l : Fin h, T.y ⟨T₀.m, by omega⟩ l = R.y ⟨0, by omega⟩ l)
    (hlast_z : ∀ l : Fin h, T.z ⟨T₀.m, by omega⟩ l = R.z ⟨0, by omega⟩ l) :
    T.toMonomial = T₀.toMonomial + R.toMonomial ∧ T.word = T₀.word ++ R.word := by
  rcases T with ⟨m, y, z, yv, zv, rn, ym, zm⟩
  rcases R with ⟨mR, yR, zR, yvR, zvR, rnR, ymR, zmR⟩
  dsimp only at hm hR hpref_y hpref_z hlast_y hlast_z; subst hm; subst hR
  let T' : DoubleTableau p q h := ⟨T₀.m + 1, y, z, yv, zv, rn, ym, zm⟩
  let R' : DoubleTableau p q h := ⟨1, yR, zR, yvR, zvR, rnR, ymR, zmR⟩
  change T'.toMonomial = T₀.toMonomial + R'.toMonomial ∧ T'.word = T₀.word ++ R'.word
  have hsplit : ∀ (f : Fin (T₀.m + 1) → Fin h → ArcBEntry p q h)
      (f₀ : Fin T₀.m → Fin h → ArcBEntry p q h) (fR : Fin 1 → Fin h → ArcBEntry p q h),
      (∀ s l, f ⟨s.1, by omega⟩ l = f₀ s l) → (∀ l, f ⟨T₀.m, by omega⟩ l = fR ⟨0, Nat.one_pos⟩ l) →
      (∑ s : Fin (T₀.m + 1), ∑ l : Fin h, entryToMonomial (f s l)) =
        (∑ s : Fin T₀.m, ∑ l : Fin h, entryToMonomial (f₀ s l)) +
          ∑ l : Fin h, entryToMonomial (fR ⟨0, Nat.one_pos⟩ l) := fun f f₀ fR hp hl ↦ by
    rw [Fin.sum_univ_castSucc]
    exact congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ congr_arg _ (hp s l))
      (Finset.sum_congr rfl fun l _ ↦ congr_arg _ (hl l))
  constructor
  · have hR_sum : R'.toMonomial =
        (∑ l : Fin h, entryToMonomial (yR ⟨0, Nat.one_pos⟩ l)) +
          ∑ l : Fin h, entryToMonomial (zR ⟨0, Nat.one_pos⟩ l) := by
      rw [DoubleTableau.toMonomial_def, Fin.sum_univ_one, Fin.sum_univ_one]; rfl
    rw [DoubleTableau.toMonomial_def, DoubleTableau.toMonomial_def, hR_sum]
    change (∑ s : Fin (T₀.m + 1), ∑ l : Fin h, entryToMonomial (y s l)) +
        (∑ s : Fin (T₀.m + 1), ∑ l : Fin h, entryToMonomial (z s l)) = _
    rw [hsplit y T₀.y yR hpref_y hlast_y, hsplit z T₀.z zR hpref_z hlast_z]; abel
  · have hrow_eq : ∀ {a₁ b₁ a₂ b₂ : Fin h → ArcBEntry p q h},
        (∀ l, a₁ l = a₂ l) → (∀ l, b₁ l = b₂ l) →
        (List.ofFn a₁).reverse ++ (List.ofFn b₁).reverse =
          (List.ofFn a₂).reverse ++ (List.ofFn b₂).reverse := fun ha hb ↦ by
      rw [funext ha, funext hb]
    have hfn : (List.ofFn fun s : Fin (T₀.m + 1) ↦ T'.rowWord s) =
        (List.ofFn fun s : Fin T₀.m ↦ T₀.rowWord s) ++ [R'.rowWord ⟨0, Nat.one_pos⟩] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      refine congr_arg₂ (· ++ ·) (congr_arg List.ofFn (funext fun s ↦ ?_))
        (congr_arg (· :: []) ?_)
      · rw [DoubleTableau.rowWord_def, DoubleTableau.rowWord_def]
        exact hrow_eq (hpref_y s) (hpref_z s)
      · rw [DoubleTableau.rowWord_def, DoubleTableau.rowWord_def]
        exact hrow_eq hlast_y hlast_z
    rw [DoubleTableau.word_def, hfn, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, ← DoubleTableau.word_def, word_eq_rowWord_of_m_eq_one R' rfl]

/-- Appending one element sequence `E` to a standard word `es` adds `singleRowTableau E` to
`toMonomial` and appends its row word to `word`. -/
theorem tableauOfElemWord_append_singleton {p q h : ℕ}
    (es : List (ArcElemSeq p q)) (E : ArcElemSeq p q)
    (hstd : IsStandardElemWord (es ++ [E])) (hsz : ∀ X ∈ es ++ [E], X.sz ≤ h) :
    let hstd' := hstd.of_append_right
    let hsz' : ∀ X ∈ es, X.sz ≤ h := fun X hX ↦ hsz X (List.mem_append_left _ hX)
    let hszE : E.sz ≤ h := hsz E (by simp)
    (tableauOfElemWord (es ++ [E]) hstd hsz).toMonomial =
      (tableauOfElemWord es hstd' hsz').toMonomial + (singleRowTableau E hszE).toMonomial ∧
    (tableauOfElemWord (es ++ [E]) hstd hsz).word =
      (tableauOfElemWord es hstd' hsz').word ++ (singleRowTableau E hszE).word := by
  have hdite {f : (X : ArcElemSeq p q) → Fin X.sz → Fin h → ArcBEntry p q h}
      {X Y : ArcElemSeq p q} (hXY : X = Y) (l : Fin h) :
      (if hl : l.1 < X.sz then f X ⟨l.1, hl⟩ l else ⊤) =
        (if hl : l.1 < Y.sz then f Y ⟨l.1, hl⟩ l else ⊤) := by cases hXY; rfl
  refine DoubleTableau.snoc_toMonomial_and_word _ _ _ (by simp) rfl
    (fun s l ↦ by
      rw [tableauOfElemWord_y, tableauOfElemWord_y]
      exact hdite (f := fun X i c ↦ ArcBVar.a (q := q) (X.u i) c (X.k i))
        (List.getElem_append_left s.2) l)
    (fun s l ↦ by
      rw [tableauOfElemWord_z, tableauOfElemWord_z]
      exact hdite (f := fun X i c ↦ ArcBVar.b (p := p) (X.v i) c (X.l i))
        (List.getElem_append_left s.2) l)
    (fun l ↦ by
      rw [tableauOfElemWord_y, singleRowTableau_y]
      exact hdite (f := fun X i c ↦ ArcBVar.a (q := q) (X.u i) c (X.k i)) (by simp) l)
    (fun l ↦ by
      rw [tableauOfElemWord_z, singleRowTableau_z]
      exact hdite (f := fun X i c ↦ ArcBVar.b (p := p) (X.v i) c (X.l i)) (by simp) l)

private lemma lt_tableauOfElemWord_append_singleton {p q h : ℕ}
    (es : List (ArcElemSeq p q)) (E : ArcElemSeq p q)
    (hstd : IsStandardElemWord (es ++ [E])) (hsz : ∀ X ∈ es ++ [E], X.sz ≤ h) :
    tableauOfElemWord es hstd.of_append_right (fun X hX ↦ hsz X (List.mem_append_left _ hX)) <
      tableauOfElemWord (es ++ [E]) hstd hsz := by
  let hszE : E.sz ≤ h := hsz E (by simp)
  rw [DoubleTableau.lt_iff_word_lt, (tableauOfElemWord_append_singleton es E hstd hsz).2]
  have hlenR : 0 < (singleRowTableau (q := q) E hszE).word.length := by
    have hh_pos : 0 < h := lt_of_lt_of_le E.sz_pos hszE
    rw [DoubleTableau.word_length, singleRowTableau_m]; omega
  rcases hrw : (singleRowTableau (q := q) E hszE).word with _ | ⟨x, xs⟩
  · simp [hrw] at hlenR
  · exact list_lt_append_cons x xs _

private lemma flatten_ofFn_inj_of_len_eq {α : Type*} {L : ℕ} :
    ∀ (n : ℕ) (f g : Fin n → List α),
      (∀ s, (f s).length = L) → (∀ s, (g s).length = L) →
      (List.ofFn f).flatten = (List.ofFn g).flatten → f = g
  | 0, _, _, _, _, _ => funext fun s ↦ Fin.elim0 s
  | n + 1, f, g, hf, hg, hflat => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at hflat
    have hsp := List.append_inj hflat ((hf 0).trans (hg 0).symm)
    have htl := flatten_ofFn_inj_of_len_eq n (fun i ↦ f i.succ) (fun i ↦ g i.succ)
      (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) hsp.2
    exact funext fun s ↦ Fin.cases hsp.1 (fun i ↦ congr_fun htl i) s

private lemma flatten_ofFn_getElem_le {α : Type*} [LinearOrder α] {L : ℕ} :
    ∀ (n : ℕ) (f g : Fin n → List α)
      (hf : ∀ s, (f s).length = L) (hg : ∀ s, (g s).length = L),
      (∀ s (k : ℕ) (hk : k < L), (f s)[k]'(by rw [hf s]; exact hk) ≤
        (g s)[k]'(by rw [hg s]; exact hk)) →
      ∀ j (hj : j < (List.ofFn g).flatten.length),
        (List.ofFn f).flatten[j]'(by
          have hl : ∀ (m : ℕ) (u : Fin m → List α),
              (∀ s, (u s).length = L) → (List.ofFn u).flatten.length = m * L :=
            fun m u hu ↦ by simp [Function.comp_def, hu]
          rw [hl n f hf, ← hl n g hg]; exact hj) ≤ (List.ofFn g).flatten[j]
  | 0, _, _, _, _, _, _, hj => by simp at hj
  | n + 1, f, g, hf, hg, hfg, j, hj => by
    simp only [List.ofFn_succ, List.flatten_cons] at hj ⊢
    by_cases hj0 : j < L
    · rw [List.getElem_append_left (by rw [hf 0]; exact hj0),
        List.getElem_append_left (by rw [hg 0]; exact hj0)]
      exact hfg 0 j hj0
    · rw [List.getElem_append_right (by rw [hf 0]; omega),
        List.getElem_append_right (by rw [hg 0]; omega)]
      simp only [hf 0, hg 0]
      exact flatten_ofFn_getElem_le n (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) (fun i k hk ↦ hfg i.succ k hk) (j - L)
        (by rw [List.length_append, hg 0] at hj; omega)

private lemma word_split_at_le {p q h : ℕ} (T₁ T₂ : DoubleTableau p q h) (hm : T₁.m ≤ T₂.m) :
    ∃ suf : List (ArcBEntry p q h),
      T₂.word = (List.ofFn fun s : Fin T₁.m ↦ T₂.rowWord (Fin.castLE hm s)).flatten ++ suf ∧
      ((∃ s : Fin T₁.m, (∃ l, T₂.y (Fin.castLE hm s) l ≠ T₁.y s l) ∨
        (∃ l, T₂.z (Fin.castLE hm s) l ≠ T₁.z s l)) →
        (List.ofFn fun s : Fin T₁.m ↦ T₂.rowWord (Fin.castLE hm s)).flatten ≠ T₁.word) := by
  let prefRows := List.ofFn fun s : Fin T₁.m ↦ T₂.rowWord (Fin.castLE hm s)
  let sufRows := List.ofFn fun i : Fin (T₂.m - T₁.m) ↦ T₂.rowWord ⟨T₁.m + i.1, by omega⟩
  have hsplit : (List.ofFn fun s : Fin T₂.m ↦ T₂.rowWord s) = prefRows ++ sufRows := by
    refine List.ext_getElem (by simp [prefRows, sufRows]; omega) fun s hs₁ _ ↦ ?_
    simp only [List.getElem_ofFn]
    by_cases hs : s < T₁.m
    · rw [List.getElem_append_left (by simp [prefRows, hs])]; simp [prefRows]
    · rw [List.getElem_append_right (by simp [prefRows]; omega)]
      simp only [prefRows, sufRows, List.length_ofFn, List.getElem_ofFn]
      exact congr_arg T₂.rowWord (Fin.ext (by dsimp; omega))
  refine ⟨sufRows.flatten, by rw [DoubleTableau.word_def, hsplit, List.flatten_append], ?_⟩
  rintro ⟨s, hdiff⟩ heq
  have hr := congr_fun (flatten_ofFn_inj_of_len_eq T₁.m (fun i ↦ T₂.rowWord (Fin.castLE hm i))
    T₁.rowWord (fun _ ↦ T₂.rowWord_length _) T₁.rowWord_length heq) s
  simp only [DoubleTableau.rowWord_def] at hr
  have hsp := List.append_inj hr (by simp)
  rcases hdiff with ⟨l, hne⟩ | ⟨l, hne⟩
  · have h := congr_arg (fun L : List (ArcBEntry p q h) ↦ L[l.1]?) (List.reverse_injective hsp.1)
    exact hne (by simpa using h)
  · have h := congr_arg (fun L : List (ArcBEntry p q h) ↦ L[l.1]?) (List.reverse_injective hsp.2)
    exact hne (by simpa using h)

/-- Rowwise dominance on the first `T₁.m` rows decomposes `T₂.word` into a prefix entrywise
dominated by `T₁.word` followed by a suffix. -/
theorem DoubleTableau.word_prefix_of_row_le {p q h : ℕ} {T₁ T₂ : DoubleTableau p q h}
    (hm : T₁.m ≤ T₂.m)
    (hy : ∀ s : Fin T₁.m, ∀ l : Fin h, T₂.y (Fin.castLE hm s) l ≤ T₁.y s l)
    (hz : ∀ s : Fin T₁.m, ∀ l : Fin h, T₂.z (Fin.castLE hm s) l ≤ T₁.z s l) :
    ∃ pref suf : List (ArcBEntry p q h), T₂.word = pref ++ suf ∧
      ∃ hlen : pref.length = T₁.word.length,
        (∀ j (hj : j < T₁.word.length), pref[j]'(hlen ▸ hj) ≤ T₁.word[j]) ∧
        ((∃ s : Fin T₁.m, (∃ l, T₂.y (Fin.castLE hm s) l ≠ T₁.y s l) ∨
          (∃ l, T₂.z (Fin.castLE hm s) l ≠ T₁.z s l)) → pref ≠ T₁.word) := by
  rcases word_split_at_le T₁ T₂ hm with ⟨suf, hw, hne_fn⟩
  refine ⟨_, suf, hw, by simp [Function.comp_def], ?_, hne_fn⟩
  refine flatten_ofFn_getElem_le T₁.m (fun s ↦ T₂.rowWord (Fin.castLE hm s)) T₁.rowWord
    (fun _ ↦ T₂.rowWord_length _) T₁.rowWord_length fun s k hk ↦ ?_
  simp only [DoubleTableau.rowWord_def]
  by_cases hk₁ : k < h
  · rw [List.getElem_append_left (by simpa using hk₁),
      List.getElem_append_left (by simpa using hk₁), List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn]; exact hy s ⟨h - 1 - k, by omega⟩
  · rw [List.getElem_append_right (by simpa using not_lt.mp hk₁),
      List.getElem_append_right (by simpa using not_lt.mp hk₁),
      List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_reverse, List.length_ofFn, List.getElem_ofFn]
    exact hz s ⟨h - 1 - (k - h), by omega⟩

private lemma list_lex_lt_of_prefix_le_and_ne {α : Type*} [LinearOrder α] :
    ∀ {p v : List α} (suf : List α) (hlen : p.length = v.length),
      (∀ j (hj : j < v.length), p[j]'(hlen ▸ hj) ≤ v[j]) → p ≠ v → p ++ suf < v
  | [], [], _, _, _, hne => absurd rfl hne
  | a :: as, b :: bs, suf, hlen, hle, hne => by
    have h0 : a ≤ b := hle 0 (Nat.succ_pos _)
    rcases lt_or_eq_of_le h0 with hlt | hab
    · exact List.Lex.rel hlt
    · cases hab
      exact List.Lex.cons (list_lex_lt_of_prefix_le_and_ne suf (by simpa using hlen)
        (fun j hj ↦ hle (j + 1) (Nat.succ_lt_succ hj)) (fun h ↦ hne (congr_arg (a :: ·) h)))

private lemma list_lex_lt_of_prefix_le_and_diff {α : Type*} [LinearOrder α]
    (suf : List α) :
    ∀ (idx : ℕ) {p v w : List α} (hv : idx < v.length) (hw : idx < w.length)
      (hlen : p.length = v.length),
      (∀ j (hj : j < v.length), p[j]'(hlen ▸ hj) ≤ v[j]) →
      (∀ j (hj : j < idx), v[j]'(lt_trans hj hv) = w[j]'(lt_trans hj hw)) →
      v[idx]'hv < w[idx]'hw → p ++ suf < w
  | 0, p, v, w, hv, hw, hlen, hle, _, hlt => by
    rcases v with _ | ⟨b, bs⟩; · simp at hv
    rcases p with _ | ⟨a, as⟩; · simp at hlen
    rcases w with _ | ⟨c, cs⟩; · simp at hw
    exact List.Lex.rel (lt_of_le_of_lt (hle 0 (Nat.succ_pos _)) hlt)
  | idx + 1, p, v, w, hv, hw, hlen, hle, hpref, hlt => by
    rcases v with _ | ⟨b, bs⟩; · simp at hv
    rcases p with _ | ⟨a, as⟩; · simp at hlen
    rcases w with _ | ⟨c, cs⟩; · simp at hw
    have hbc : b = c := hpref 0 (Nat.succ_pos _); subst hbc
    have h0 : a ≤ b := hle 0 (Nat.succ_pos _)
    rcases lt_or_eq_of_le h0 with hab | hab_eq
    · exact List.Lex.rel hab
    · cases hab_eq
      exact List.Lex.cons (list_lex_lt_of_prefix_le_and_diff suf idx
        (Nat.lt_of_succ_lt_succ hv) (Nat.lt_of_succ_lt_succ hw) (by simpa using hlen)
        (fun j hj ↦ hle (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)

/-- Strict inequality `T₂ < T₁` when the first `T₁.m` rows of `T₂` are entrywise `≤` those of `T₁`
with at least one strict entry difference. -/
theorem DoubleTableau.lt_of_row_prefix_le_and_ne {p q h : ℕ} {T₁ T₂ : DoubleTableau p q h}
    (hm : T₁.m ≤ T₂.m)
    (hy : ∀ s : Fin T₁.m, ∀ l : Fin h, T₂.y (Fin.castLE hm s) l ≤ T₁.y s l)
    (hz : ∀ s : Fin T₁.m, ∀ l : Fin h, T₂.z (Fin.castLE hm s) l ≤ T₁.z s l)
    (hne : ∃ s : Fin T₁.m, (∃ l, T₂.y (Fin.castLE hm s) l ≠ T₁.y s l) ∨
      (∃ l, T₂.z (Fin.castLE hm s) l ≠ T₁.z s l)) :
    T₂ < T₁ := by
  rcases DoubleTableau.word_prefix_of_row_le hm hy hz with ⟨pref, suf, hw, hlen, hle, hne_fn⟩
  rw [DoubleTableau.lt_iff_word_lt, hw]
  exact list_lex_lt_of_prefix_le_and_ne suf hlen hle (hne_fn hne)

private lemma list_prefix_or_diff_of_lex_lt {α : Type*} [LinearOrder α] :
    ∀ {v w : List α}, v < w →
      (∃ rest : List α, rest ≠ [] ∧ w = v ++ rest) ∨
      (∃ idx : ℕ, ∃ hv : idx < v.length, ∃ hw : idx < w.length,
        (∀ j (hj : j < idx), v[j]'(lt_trans hj hv) = w[j]'(lt_trans hj hw)) ∧
        v[idx]'hv < w[idx]'hw)
  | [], [] => fun h ↦ absurd h (lt_irrefl _)
  | [], c :: cs => fun _ ↦ Or.inl ⟨c :: cs, List.cons_ne_nil c cs, rfl⟩
  | _ :: _, [] => fun h ↦ absurd h (by simp)
  | b :: bs, c :: cs => fun h ↦ by
    cases h with
    | rel hbc =>
      exact Or.inr ⟨0, Nat.succ_pos _, Nat.succ_pos _,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hbc⟩
    | cons htail =>
      rcases list_prefix_or_diff_of_lex_lt htail with ⟨rest, hne, rfl⟩ | ⟨idx, hv, hw, hpref, hlt⟩
      · exact Or.inl ⟨rest, hne, rfl⟩
      · exact Or.inr ⟨idx + 1, Nat.succ_lt_succ hv, Nat.succ_lt_succ hw,
          fun j hj ↦ by
            cases j with | zero => rfl | succ j => exact hpref j (Nat.lt_of_succ_lt_succ hj),
          hlt⟩

/-- If `T₁ < T₂` have equal total degree and the first `T₁.m` rows of `T'` are entrywise `≤`
those of `T₁`, then `T' < T₂`. -/
theorem DoubleTableau.lt_of_row_prefix_le {p q h : ℕ} {T' T₁ T₂ : DoubleTableau p q h}
    (hlt₁₂ : T₁ < T₂) (hcard : T₁.toMonomial.toMultiset.card = T₂.toMonomial.toMultiset.card)
    (hm : T₁.m ≤ T'.m)
    (hy : ∀ s : Fin T₁.m, ∀ l : Fin h, T'.y (Fin.castLE hm s) l ≤ T₁.y s l)
    (hz : ∀ s : Fin T₁.m, ∀ l : Fin h, T'.z (Fin.castLE hm s) l ≤ T₁.z s l) :
    T' < T₂ := by
  rcases DoubleTableau.word_prefix_of_row_le hm hy hz with ⟨pref, suf, hw', hlen, hle, _⟩
  rcases list_prefix_or_diff_of_lex_lt (DoubleTableau.lt_iff_word_lt _ _ |>.mp hlt₁₂) with
    ⟨rest, hrest_ne, hw₂⟩ | ⟨idx, hv, hw, hpref, hlt_idx⟩
  · exfalso
    have hm_lt : T₁.m < T₂.m := by
      have hlen₂ := congr_arg List.length hw₂
      rw [T₂.word_length, List.length_append, T₁.word_length] at hlen₂
      have hpos : 0 < rest.length := List.length_pos_iff.mpr hrest_ne
      by_contra hge
      have : T₂.m * (h + h) ≤ T₁.m * (h + h) := Nat.mul_le_mul_right _ (not_lt.mp hge)
      omega
    rcases word_split_at_le T₁ T₂ hm_lt.le with ⟨suf₂, hw₂', hne_fn₂⟩
    rw [hw₂'] at hw₂
    have hpref_eq := (List.append_inj hw₂ (by simp [Function.comp_def])).1
    have hy_eq : ∀ s : Fin T₁.m, ∀ l : Fin h, T₂.y (Fin.castLE hm_lt.le s) l = T₁.y s l :=
      fun s l ↦ by_contra fun hne ↦ hne_fn₂ ⟨s, Or.inl ⟨l, hne⟩⟩ hpref_eq
    have hz_eq : ∀ s : Fin T₁.m, ∀ l : Fin h, T₂.z (Fin.castLE hm_lt.le s) l = T₁.z s l :=
      fun s l ↦ by_contra fun hne ↦ hne_fn₂ ⟨s, Or.inr ⟨l, hne⟩⟩ hpref_eq
    let rowCard (T : DoubleTableau p q h) (s : Fin T.m) : ℕ :=
      ((∑ l : Fin h, entryToMonomial (T.y s l)) +
        (∑ l : Fin h, entryToMonomial (T.z s l))).toMultiset.card
    have hcard_eq : ∀ T : DoubleTableau p q h,
        T.toMonomial.toMultiset.card = ∑ s : Fin T.m, rowCard T s := fun T ↦ by
      rw [DoubleTableau.toMonomial_def, ← Finset.sum_add_distrib, Finsupp.toMultiset_sum,
        Multiset.card_sum]
    have hpos_of_ne_top : ∀ (f : Fin h → ArcBEntry p q h), (∃ l, f l ≠ ⊤) →
        0 < (∑ l : Fin h, entryToMonomial (f l)).toMultiset.card := by
      rintro f ⟨l, hl⟩; rw [Finsupp.toMultiset_sum, Multiset.card_sum]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))
      rcases hfl : f l with _ | v; · exact absurd hfl hl
      · rw [show (some v : ArcBEntry p q h) = (v : ArcBEntry p q h) from rfl, entryToMonomial_coe]
        simp
    have hrow_pos : 0 < rowCard T₂ ⟨T₁.m, hm_lt⟩ := by
      simp only [rowCard, Finsupp.toMultiset_add, Multiset.card_add]
      rcases T₂.row_nonempty ⟨T₁.m, hm_lt⟩ with hy | hz
      · exact lt_of_lt_of_le (hpos_of_ne_top _ hy) (Nat.le_add_right _ _)
      · exact lt_of_lt_of_le (hpos_of_ne_top _ hz) (Nat.le_add_left _ _)
    have himg : ∑ s ∈ Finset.univ.image (Fin.castLE hm_lt.le), rowCard T₂ s =
        ∑ s : Fin T₁.m, rowCard T₁ s := by
      rw [Finset.sum_image fun a _ b _ hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [rowCard, hy_eq s, hz_eq s]
    have hnotmem : (⟨T₁.m, hm_lt⟩ : Fin T₂.m) ∉ Finset.univ.image (Fin.castLE hm_lt.le) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro s hs; have hv := congr_arg Fin.val hs; dsimp at hv; omega
    have hle_sum : ∑ s ∈ insert ⟨T₁.m, hm_lt⟩ (Finset.univ.image (Fin.castLE hm_lt.le)),
        rowCard T₂ s ≤ ∑ s : Fin T₂.m, rowCard T₂ s :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset (Finset.mem_univ _) (Finset.subset_univ _))
        (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_insert hnotmem, himg, ← hcard_eq T₁, ← hcard_eq T₂, hcard] at hle_sum; omega
  · rw [DoubleTableau.lt_iff_word_lt, hw']
    exact list_lex_lt_of_prefix_le_and_diff suf idx hv hw hlen hle hpref hlt_idx

/-! ### 2. Leading-monomial theorem and linear independence over any commutative ring -/

/-- Product in $R[x^{(k)}_{ij}]$ of a word of minor sequences $J_1 \cdots J_m$. -/
noncomputable def evalMinorWord (R : Type*) [CommRing R] {p q : ℕ}
    (js : List (ArcMinorSeq p q)) : ArcMatPoly R p q :=
  (js.map (ArcMinorSeq.eval R)).prod

/-- Definitional unfolding of `evalMinorWord`. -/
theorem evalMinorWord_def (R : Type*) [CommRing R] {p q : ℕ} (js : List (ArcMinorSeq p q)) :
    evalMinorWord R js = (js.map (ArcMinorSeq.eval R)).prod := rfl

@[simp, grind =]
theorem evalMinorWord_nil (R : Type*) [CommRing R] {p q : ℕ} :
    evalMinorWord R ([] : List (ArcMinorSeq p q)) = 1 := rfl

@[simp, grind =]
theorem evalMinorWord_cons (R : Type*) [CommRing R] {p q : ℕ}
    (J : ArcMinorSeq p q) (js : List (ArcMinorSeq p q)) :
    evalMinorWord R (J :: js) = J.eval R * evalMinorWord R js := rfl

@[simp, grind =]
theorem evalMinorWord_append (R : Type*) [CommRing R] {p q : ℕ}
    (js₁ js₂ : List (ArcMinorSeq p q)) :
    evalMinorWord R (js₁ ++ js₂) = evalMinorWord R js₁ * evalMinorWord R js₂ := by
  simp [evalMinorWord]

@[simp, grind =]
theorem map_evalMinorWord {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ} (f : R →+* S)
    (js : List (ArcMinorSeq p q)) :
    MvPolynomial.map f (evalMinorWord R js) = evalMinorWord S js := by
  induction js with | nil => simp | cons J js ih => simp [ih]

/-- Quotient image in $\mathfrak{R}_h^R$ of a word of minor sequences $J_1 \cdots J_m$. -/
noncomputable def quotEvalMinorWord (R : Type*) [CommRing R] (p q h : ℕ)
    (js : List (ArcMinorSeq p q)) : ArcDetQuotient R p q h :=
  Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (evalMinorWord R js)

/-- Definitional unfolding of `quotEvalMinorWord`. -/
theorem quotEvalMinorWord_def (R : Type*) [CommRing R] (p q h : ℕ) (js : List (ArcMinorSeq p q)) :
    quotEvalMinorWord R p q h js =
      Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (evalMinorWord R js) := rfl

@[simp, grind =]
theorem quotEvalMinorWord_nil (R : Type*) [CommRing R] (p q h : ℕ) :
    quotEvalMinorWord R p q h [] = 1 := rfl

/-- Multiplicative splitting of `quotEvalMinorWord` on `J :: js`. -/
theorem quotEvalMinorWord_cons (R : Type*) [CommRing R] (p q h : ℕ)
    (J : ArcMinorSeq p q) (js : List (ArcMinorSeq p q)) :
    quotEvalMinorWord R p q h (J :: js) =
      quotEvalMinorWord R p q h [J] * quotEvalMinorWord R p q h js := by
  simp [quotEvalMinorWord, evalMinorWord]

@[simp, grind =]
theorem quotEvalMinorWord_append (R : Type*) [CommRing R] (p q h : ℕ)
    (js₁ js₂ : List (ArcMinorSeq p q)) :
    quotEvalMinorWord R p q h (js₁ ++ js₂) =
      quotEvalMinorWord R p q h js₁ * quotEvalMinorWord R p q h js₂ := by
  simp [quotEvalMinorWord]

@[simp, grind =]
theorem qHom_quotEvalMinorWord (R : Type*) [CommRing R] (p q h : ℕ) (js : List (ArcMinorSeq p q)) :
    qHom R p q h (quotEvalMinorWord R p q h js) = tildeQHom R p q h (evalMinorWord R js) := rfl

/-- Monomial $a^{(k_1)}_{u_1, s_1} \cdots a^{(k_r)}_{u_r, s_r}
b^{(l_1)}_{v_1, s_{\sigma 1}} \cdots b^{(l_r)}_{v_r, s_{\sigma r}}$ occurring in
$\tilde Q_h(J)$. -/
noncomputable def minorTermMonomial {p q h : ℕ} (J : ArcMinorSeq p q)
    (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz))
    (ks ls : Fin J.sz → ℕ) : ArcBVar p q h →₀ ℕ :=
  (∑ a : Fin J.sz, Finsupp.single (ArcBVar.a (J.u a) (s a) (ks a)) 1) +
    (∑ b : Fin J.sz, Finsupp.single (ArcBVar.b (J.v b) (s (σ b)) (ls b)) 1)

/-- Definitional unfolding of `minorTermMonomial`. -/
theorem minorTermMonomial_def {p q h : ℕ} (J : ArcMinorSeq p q)
    (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz)) (ks ls : Fin J.sz → ℕ) :
    minorTermMonomial J s σ ks ls =
      (∑ a : Fin J.sz, Finsupp.single (ArcBVar.a (J.u a) (s a) (ks a)) 1) +
        (∑ b : Fin J.sz, Finsupp.single (ArcBVar.b (J.v b) (s (σ b)) (ls b)) 1) := rfl

private lemma prod_X_eq_monomial {R σ : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → σ) :
    (∏ i ∈ s, MvPolynomial.X (R := R) (f i)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons ha, Finset.sum_cons ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm]

/-- Explicit signed monomial expansion of $\tilde Q_h^R(J)$. -/
theorem tildeQHom_eval_eq_sum (R : Type*) [CommRing R] {p q h : ℕ} (J : ArcMinorSeq p q) :
    tildeQHom R p q h (J.eval R) =
      ∑ s : Fin J.sz ↪ Fin h, ∑ σ : Equiv.Perm (Fin J.sz),
        ∑ w ∈ Finset.antidiagonal J.wt,
          ∑ ks ∈ Finset.piAntidiag Finset.univ w.1,
            ∑ ls ∈ Finset.piAntidiag Finset.univ w.2,
              MvPolynomial.monomial (minorTermMonomial J s σ ks ls)
                ((Equiv.Perm.sign σ : ℤ) : R) := by
  rw [ArcMinorSeq.eval_def, tildeQHom_arcBPartial, tildeQHom_minorPoly_eq_sum_emb, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdet : Matrix.det (Matrix.of fun a b : Fin J.sz ↦ arcB (R := R) (p := p) (J.v b) (s a) 0) =
      ∑ σ : Equiv.Perm (Fin J.sz),
        Equiv.Perm.sign σ • ∏ b : Fin J.sz, arcB (R := R) (p := p) (J.v b) (s (σ b)) 0 := by
    rw [Matrix.det_apply]; simp
  rw [hdet, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [(arcBPolyBPartial R p q h).apply_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hA : arcBPolyBPartial R p q h w.1 (∏ a : Fin J.sz, arcA (q := q) (J.u a) (s a) 0) =
      ∑ ks ∈ Finset.piAntidiag Finset.univ w.1,
        ∏ a : Fin J.sz, arcA (R := R) (q := q) (J.u a) (s a) (ks a) := by
    rw [(arcBPolyBPartial R p q h).apply_prod]
    exact Finset.sum_congr rfl fun ks _ ↦ Finset.prod_congr rfl fun a _ ↦ by simp
  have hB : arcBPolyBPartial R p q h w.2
      (Equiv.Perm.sign σ • ∏ b : Fin J.sz, arcB (p := p) (J.v b) (s (σ b)) 0) =
      Equiv.Perm.sign σ • ∑ ls ∈ Finset.piAntidiag Finset.univ w.2,
        ∏ b : Fin J.sz, arcB (R := R) (p := p) (J.v b) (s (σ b)) (ls b) := by
    rw [Units.smul_def, LinearMap.map_smul_of_tower, Units.smul_def,
      (arcBPolyBPartial R p q h).apply_prod]
    congr 1
    exact Finset.sum_congr rfl fun ls _ ↦ Finset.prod_congr rfl fun b _ ↦ by simp
  rw [hA, hB, mul_smul_comm, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ks _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ls _ ↦ ?_
  simp only [arcA_def, arcB_def, prod_X_eq_monomial, MvPolynomial.monomial_mul_monomial,
    Units.smul_def, MvPolynomial.smul_monomial, zsmul_eq_mul, mul_one, minorTermMonomial]

private lemma single_sum_pos_imp {α : Type*} {n : ℕ} (f : Fin n → α) (x : α)
    (hp : 0 < (∑ i : Fin n, (Finsupp.single (f i) 1 : α →₀ ℕ) x)) :
    ∃ i : Fin n, f i = x := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hp)
  rw [Finsupp.single_apply] at hi; split_ifs at hi with hv
  · exact ⟨i, hv⟩
  · exact absurd rfl hi

private lemma minorTermMonomial_injective {p q h : ℕ} (J : ArcMinorSeq p q)
    {s₁ s₂ : Fin J.sz ↪ Fin h} {σ₁ σ₂ : Equiv.Perm (Fin J.sz)}
    {ks₁ ks₂ ls₁ ls₂ : Fin J.sz → ℕ}
    (heq : minorTermMonomial J s₁ σ₁ ks₁ ls₁ = minorTermMonomial J s₂ σ₂ ks₂ ls₂) :
    s₁ = s₂ ∧ σ₁ = σ₂ ∧ ks₁ = ks₂ ∧ ls₁ = ls₂ := by
  have ha_match : ∀ a : Fin J.sz, s₁ a = s₂ a ∧ ks₁ a = ks₂ a := fun a ↦ by
    have hp : 0 < minorTermMonomial J s₂ σ₂ ks₂ ls₂ (ArcBVar.a (J.u a) (s₁ a) (ks₁ a)) := by
      rw [← heq, minorTermMonomial, Finsupp.add_apply, finsupp_sum_apply]
      exact lt_of_lt_of_le (lt_of_lt_of_le (by simp)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))) (Nat.le_add_right _ _)
    have hb0 : ∑ b : Fin J.sz,
        (Finsupp.single (ArcBVar.b (p := p) (J.v b) (s₂ (σ₂ b)) (ls₂ b)) 1 : ArcBVar p q h →₀ ℕ)
          (ArcBVar.a (J.u a) (s₁ a) (ks₁ a)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne (by simp)
    rw [minorTermMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply,
      hb0, add_zero] at hp
    obtain ⟨a₂, hv⟩ := single_sum_pos_imp _ _ hp
    injection hv with hu hs hk
    have ha_eq : a₂ = a := J.u.injective hu; subst ha_eq
    exact ⟨hs.symm, hk.symm⟩
  have hs : s₁ = s₂ := Function.Embedding.ext fun a ↦ (ha_match a).1
  have hks : ks₁ = ks₂ := funext fun a ↦ (ha_match a).2
  subst hs; subst hks
  have hb_match : ∀ b : Fin J.sz, σ₁ b = σ₂ b ∧ ls₁ b = ls₂ b := fun b ↦ by
    have hp : 0 < minorTermMonomial J s₁ σ₂ ks₁ ls₂ (ArcBVar.b (J.v b) (s₁ (σ₁ b)) (ls₁ b)) := by
      rw [← heq, minorTermMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply]
      exact lt_of_lt_of_le (lt_of_lt_of_le (by simp)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))) (Nat.le_add_left _ _)
    have ha0 : ∑ a : Fin J.sz,
        (Finsupp.single (ArcBVar.a (q := q) (J.u a) (s₁ a) (ks₁ a)) 1 : ArcBVar p q h →₀ ℕ)
          (ArcBVar.b (J.v b) (s₁ (σ₁ b)) (ls₁ b)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finsupp.single_eq_of_ne (by simp)
    rw [minorTermMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply,
      ha0, zero_add] at hp
    obtain ⟨b₂, hv⟩ := single_sum_pos_imp _ _ hp
    injection hv with hv' hst hl
    have hb_eq : b₂ = b := J.v.injective hv'; subst hb_eq
    exact ⟨(s₁.injective hst).symm, hl.symm⟩
  exact ⟨rfl, Equiv.ext fun b ↦ (hb_match b).1, rfl, funext fun b ↦ (hb_match b).2⟩

private lemma coeff_tildeQHom_eval_minorTerm {p q h : ℕ} (J : ArcMinorSeq p q)
    (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz)) (ks ls : Fin J.sz → ℕ)
    (hwt : (∑ a, ks a) + (∑ b, ls b) = J.wt) :
    (tildeQHom ℤ p q h (J.eval ℤ)).coeff (minorTermMonomial J s σ ks ls) =
      (Equiv.Perm.sign σ : ℤ) := by
  rw [tildeQHom_eval_eq_sum]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Int.cast_id]
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ ?_) (by simp)]
  · rw [Finset.sum_eq_single σ (fun σ' _ hσ' ↦ ?_) (by simp)]
    · rw [Finset.sum_eq_single (∑ a, ks a, ∑ b, ls b) (fun w _ hw ↦ ?_)
          (fun h ↦ absurd (Finset.mem_antidiagonal.mpr hwt) h)]
      · rw [Finset.sum_eq_single ks (fun ks' _ hks' ↦ ?_)
            (fun h ↦ absurd (Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩) h)]
        · rw [Finset.sum_eq_single ls (fun ls' _ hls' ↦ ?_)
              (fun h ↦ absurd (Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩) h)]
          · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          · exact ite_eq_right_iff.mpr fun heq ↦
              absurd (minorTermMonomial_injective J heq).2.2.2 hls'
        · refine Finset.sum_eq_zero fun ls' _ ↦ ite_eq_right_iff.mpr fun heq ↦
            absurd (minorTermMonomial_injective J heq).2.2.1 hks'
      · refine Finset.sum_eq_zero fun ks' hks' ↦ Finset.sum_eq_zero fun ls' hls' ↦
          ite_eq_right_iff.mpr fun heq ↦ absurd (by
            rcases minorTermMonomial_injective J heq with ⟨_, _, rfl, rfl⟩
            exact Prod.ext (Finset.mem_piAntidiag.mp hks').1.symm
              (Finset.mem_piAntidiag.mp hls').1.symm) hw
    · refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun ks' _ ↦
        Finset.sum_eq_zero fun ls' _ ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd (minorTermMonomial_injective J heq).2.1 hσ'
  · refine Finset.sum_eq_zero fun σ' _ ↦ Finset.sum_eq_zero fun w _ ↦
      Finset.sum_eq_zero fun ks' _ ↦ Finset.sum_eq_zero fun ls' _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (minorTermMonomial_injective J heq).1 hs'

/-- Every monomial in the support of $\tilde Q_h^{\mathbb{Z}}(J)$ has the form
`minorTermMonomial J s σ ks ls` with $\sum_a k_a + \sum_b l_b = \mathrm{wt}(J)$. -/
theorem mem_support_tildeQHom_eval {p q h : ℕ} {J : ArcMinorSeq p q}
    {ν : ArcBVar p q h →₀ ℕ} (hν : ν ∈ (tildeQHom ℤ p q h (J.eval ℤ)).support) :
    ∃ (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz)) (ks ls : Fin J.sz → ℕ),
      (∑ a, ks a) + (∑ b, ls b) = J.wt ∧ ν = minorTermMonomial J s σ ks ls := by
  rw [MvPolynomial.mem_support_iff, tildeQHom_eval_eq_sum] at hν
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Int.cast_id] at hν
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  obtain ⟨ks, hks, hks'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
  obtain ⟨ls, hls, hls'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hks'
  split_ifs at hls' with heq
  · refine ⟨s, σ, ks, ls, ?_, heq.symm⟩
    rw [(Finset.mem_piAntidiag.mp hks).1, (Finset.mem_piAntidiag.mp hls).1,
      Finset.mem_antidiagonal.mp hw]
  · exact absurd rfl hls'

private lemma singleRowTableau_toMonomial_eq_minorTerm {p q h : ℕ} (E : ArcElemSeq p q)
    (hsz : E.sz ≤ h) :
    ∃ (s : Fin E.norm.sz ↪ Fin h) (σ : Equiv.Perm (Fin E.norm.sz)) (ks ls : Fin E.norm.sz → ℕ),
      (∑ a, ks a) + (∑ b, ls b) = E.norm.wt ∧
      (singleRowTableau (q := q) E hsz).toMonomial = minorTermMonomial E.norm s σ ks ls := by
  let s : Fin E.norm.sz ↪ Fin h :=
    (sortPerm E.u).toEmbedding.trans (Fin.castLEOrderEmb hsz).toEmbedding
  let σ : Equiv.Perm (Fin E.norm.sz) := (sortPerm E.v).trans (sortPerm E.u).symm
  let ks : Fin E.norm.sz → ℕ := fun a ↦ E.k (sortPerm E.u a)
  let ls : Fin E.norm.sz → ℕ := fun b ↦ E.l (sortPerm E.v b)
  have hsum_dite : ∀ (f : Fin E.sz → Fin h → ArcBVar p q h),
      (∑ l : Fin h, entryToMonomial (if hl : l.1 < E.sz then
        ((f ⟨l.1, hl⟩ l : ArcBVar p q h) : ArcBEntry p q h) else ⊤)) =
      ∑ i : Fin E.sz, Finsupp.single (f i (Fin.castLE hsz i)) 1 := fun f ↦ by
    symm; refine Fintype.sum_of_injective (Fin.castLE hsz)
      (fun a b hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab)) _ _
      (fun l hl ↦ by
        have hge : ¬ l.1 < E.sz := fun hlt ↦ hl ⟨⟨l.1, hlt⟩, Fin.ext rfl⟩
        simp [hge])
      (fun i ↦ by simp [i.2])
  refine ⟨s, σ, ks, ls, ?_, ?_⟩
  · change (∑ a : Fin E.sz, E.k (sortPerm E.u a)) + (∑ b : Fin E.sz, E.l (sortPerm E.v b)) = E.wt
    rw [Equiv.sum_comp (sortPerm E.u), Equiv.sum_comp (sortPerm E.v), ArcElemSeq.wt_def]
  · have hcard1 : (Finset.univ : Finset (Fin (singleRowTableau (q := q) E hsz).m)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin, singleRowTableau_m]
    rw [DoubleTableau.toMonomial_def, minorTermMonomial_def]
    congr 1
    · simp only [singleRowTableau_y]; rw [Finset.sum_const, hcard1, one_smul]
      rw [hsum_dite (fun i l ↦ ArcBVar.a (q := q) (E.u i) l (E.k i))]; symm
      refine Equiv.sum_comp (sortPerm E.u) (fun i ↦
        Finsupp.single (ArcBVar.a (q := q) (E.u i) (Fin.castLE hsz i) (E.k i)) 1) |> Eq.trans ?_
      exact Finset.sum_congr rfl fun a _ ↦ congr_arg (Finsupp.single · 1)
        (congr_arg (ArcBVar.a · (s a) (ks a)) (E.norm_u ▸ (apply_sortPerm E.u a).symm))
    · simp only [singleRowTableau_z]; rw [Finset.sum_const, hcard1, one_smul]
      rw [hsum_dite (fun i l ↦ ArcBVar.b (p := p) (E.v i) l (E.l i))]; symm
      refine Equiv.sum_comp (sortPerm E.v) (fun i ↦
        Finsupp.single (ArcBVar.b (p := p) (E.v i) (Fin.castLE hsz i) (E.l i)) 1) |> Eq.trans ?_
      exact Finset.sum_congr rfl fun b _ ↦ congr_arg (Finsupp.single · 1)
        (congr_arg₂ (ArcBVar.b · · (ls b)) (E.norm_v ▸ (apply_sortPerm E.v b).symm)
          (congr_arg (Fin.castLE hsz) ((sortPerm E.u).apply_symm_apply (sortPerm E.v b))))

private lemma card_minorTermMonomial {p q h : ℕ} (J : ArcMinorSeq p q)
    (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz)) (ks ls : Fin J.sz → ℕ) :
    (minorTermMonomial J s σ ks ls).toMultiset.card = J.sz + J.sz := by
  simp [minorTermMonomial, Finsupp.toMultiset_add, Multiset.card_sum]

private lemma length_filter_eq_card_filter {α : Type*} (P : α → Prop) [DecidablePred P]
    (L : List α) : (L.filter P).length = ((L : Multiset α).filter P).card := by
  rw [Multiset.filter_coe, Multiset.coe_card]

private lemma multiset_filter_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons ha, Multiset.filter_add, ih, Finset.sum_cons ha]

private lemma listGetEntry_sort_add_le {p q h : ℕ} (M₁ M₂ : Multiset (ArcBVar p q h)) (s : ℕ) :
    listGetEntry ((M₁ + M₂).sort (· ≤ ·)) s ≤ listGetEntry (M₁.sort (· ≤ ·)) s := by
  let L₁ := M₁.sort (· ≤ ·)
  let L₁₂ := (M₁ + M₂).sort (· ≤ ·)
  have hL₁ : L₁.length = M₁.card := Multiset.length_sort _
  have hL₁₂ : L₁₂.length = M₁.card + M₂.card := by simp [L₁₂]
  change listGetEntry L₁₂ s ≤ listGetEntry L₁ s
  by_cases hs₁ : s < L₁.length
  · have hs₁₂ : s < L₁₂.length := by omega
    rw [listGetEntry_of_lt L₁₂ hs₁₂, listGetEntry_of_lt L₁ hs₁, WithTop.coe_le_coe]
    by_contra hnot
    have hlt : L₁[s] < L₁₂[s] := lt_of_not_ge hnot
    let x := L₁[s]
    have hpw₁ := Multiset.pairwise_sort M₁ (· ≤ ·)
    have hpw₁₂ := Multiset.pairwise_sort (M₁ + M₂) (· ≤ ·)
    have htake_eq : (L₁.take (s + 1)).filter (· ≤ x) = L₁.take (s + 1) := by
      rw [List.filter_eq_self]; intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi_len : i < (L₁.take (s + 1)).length := hi
      rw [List.length_take_of_le (by omega)] at hi_len
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi_len) with rfl | hi_lt
      · exact decide_eq_true le_rfl
      · exact decide_eq_true (List.pairwise_iff_getElem.mp hpw₁ i s (lt_trans hi_lt hs₁) hs₁ hi_lt)
    have hcnt₁ : s + 1 ≤ (L₁.filter (· ≤ x)).length := by
      have happ := congr_arg (fun L ↦ (L.filter (· ≤ x)).length)
        (List.take_append_drop (s + 1) L₁).symm
      rw [List.filter_append, List.length_append, htake_eq, List.length_take_of_le (by omega)]
        at happ; omega
    have hdrop_nil : (L₁₂.drop s).filter (· ≤ x) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      have hj_len : j < (L₁₂.drop s).length := hj
      rw [List.length_drop] at hj_len
      have hsj : s + j < L₁₂.length := by omega
      have hle_j : L₁₂[s] ≤ L₁₂[s + j] := by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp
        · exact List.pairwise_iff_getElem.mp hpw₁₂ s (s + j) hs₁₂ hsj
            (Nat.lt_add_of_pos_right hj_pos)
      simp only [decide_eq_true_eq]
      exact not_le_of_gt (lt_of_lt_of_le hlt hle_j)
    have hcnt₁₂ : (L₁₂.filter (· ≤ x)).length ≤ s := by
      have happ := congr_arg (fun L ↦ (L.filter (· ≤ x)).length) (List.take_append_drop s L₁₂).symm
      rw [List.filter_append, hdrop_nil, List.append_nil] at happ
      exact happ.trans_le ((List.length_filter_le _ _).trans (List.length_take_of_le hs₁₂.le).le)
    have hm₁ : (L₁.filter (· ≤ x)).length = (M₁.filter (· ≤ x)).card := by
      rw [length_filter_eq_card_filter, Multiset.sort_eq]
    have hm₁₂ : (L₁₂.filter (· ≤ x)).length =
        (M₁.filter (· ≤ x)).card + (M₂.filter (· ≤ x)).card := by
      rw [length_filter_eq_card_filter, Multiset.sort_eq, Multiset.filter_add, Multiset.card_add]
    omega
  · rw [listGetEntry_of_le L₁ (not_lt.mp hs₁)]; exact le_top

private lemma listGetEntry_sort_add_singleton_last {p q h : ℕ}
    (M : Multiset (ArcBVar p q h)) (v : ArcBVar p q h)
    (hpref : ∀ i < (M.sort (· ≤ ·)).length,
      listGetEntry ((M + {v}).sort (· ≤ ·)) i = listGetEntry (M.sort (· ≤ ·)) i) :
    ((M + {v}).sort (· ≤ ·)).length = (M.sort (· ≤ ·)).length + 1 ∧
      listGetEntry ((M + {v}).sort (· ≤ ·)) (M.sort (· ≤ ·)).length = (v : ArcBEntry p q h) := by
  let L := M.sort (· ≤ ·)
  let L' := (M + {v}).sort (· ≤ ·)
  have hlen : L'.length = L.length + 1 := by simp [L', L]
  have hlt_len : L.length < L'.length := by omega
  refine ⟨hlen, ?_⟩
  have htake : L'.take L.length = L := by
    refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
    rw [List.getElem_take]; have h := hpref i hi₂
    rwa [listGetEntry_of_lt L' (by omega), listGetEntry_of_lt L hi₂, WithTop.coe_eq_coe] at h
  let w := L'[L.length]'hlt_len
  have hdrop : L'.drop L.length = [w] :=
    List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ by
      have hi0 : i = 0 := by simp [hlen] at hi₁; omega
      subst hi0; simp [w]
  have happ : L' = L ++ [w] := by
    calc L' = L'.take L.length ++ L'.drop L.length := (List.take_append_drop L.length L').symm
      _ = L ++ [w] := by rw [htake, hdrop]
  have hLM : (L : Multiset (ArcBVar p q h)) = M := Multiset.sort_eq _ _
  have hm_eq : M + {w} = M + {v} := by
    calc M + {w} = (L : Multiset (ArcBVar p q h)) + ↑[w] := congr_arg (· + _) hLM.symm
      _ = ((L ++ [w] : List (ArcBVar p q h)) : Multiset (ArcBVar p q h)) := Multiset.coe_add L [w]
      _ = (L' : Multiset (ArcBVar p q h)) := congr_arg _ happ.symm
      _ = M + {v} := Multiset.sort_eq _ _
  rw [listGetEntry_of_lt L' hlt_len, show L'[L.length]'hlt_len = w from rfl,
    Multiset.singleton_inj.mp (add_left_cancel hm_eq)]

private lemma filter_sum_single_eq {α : Type*} {h n : ℕ} (P : α → Prop) [DecidablePred P]
    (g : Fin n → α) (col : Fin n → Fin h) (l : Fin h)
    (hinj : Function.Injective col) (hP : ∀ i, P (g i) ↔ col i = l) :
    ((∑ i : Fin n, Finsupp.single (g i) 1 : α →₀ ℕ).toMultiset.filter P = 0 ∧
        ∀ i, col i ≠ l) ∨
      ∃ i : Fin n, col i = l ∧
        (∑ i : Fin n, Finsupp.single (g i) 1 : α →₀ ℕ).toMultiset.filter P = {g i} := by
  have hexp : (∑ i : Fin n, Finsupp.single (g i) 1 : α →₀ ℕ).toMultiset.filter P =
      ∑ i : Fin n, if col i = l then ({g i} : Multiset α) else 0 := by
    rw [Finsupp.toMultiset_sum, multiset_filter_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.toMultiset_single, one_smul, Multiset.filter_singleton]
    by_cases hci : col i = l
    · simp [hci, (hP i).mpr hci]
    · simp [hci, mt (hP i).mp hci]
  by_cases hex : ∃ i : Fin n, col i = l
  · rcases hex with ⟨i, hi⟩
    refine Or.inr ⟨i, hi, ?_⟩
    rw [hexp, Finset.sum_eq_single i
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hinj (h.trans hi.symm)) hj) (by simp)]
    simp [hi]
  · push Not at hex
    exact Or.inl ⟨by rw [hexp]; exact Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (hex i), hex⟩

private lemma filter_minorTermMonomial_colA {p q h : ℕ} (J : ArcMinorSeq p q)
    (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz)) (ks ls : Fin J.sz → ℕ) (l : Fin h) :
    ((minorTermMonomial J s σ ks ls).toMultiset.filter (isColAVar l) = 0 ∧ ∀ a, s a ≠ l) ∨
      ∃ a : Fin J.sz, s a = l ∧
        (minorTermMonomial J s σ ks ls).toMultiset.filter (isColAVar l) =
          {ArcBVar.a (J.u a) l (ks a)} := by
  have hb0 : ((∑ b : Fin J.sz,
      Finsupp.single (ArcBVar.b (p := p) (J.v b) (s (σ b)) (ls b)) 1 :
        ArcBVar p q h →₀ ℕ).toMultiset.filter (isColAVar l)) = 0 := by
    rw [Finsupp.toMultiset_sum, multiset_filter_sum]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Finsupp.toMultiset_single]
  rw [minorTermMonomial, Finsupp.toMultiset_add, Multiset.filter_add, hb0, add_zero]
  rcases filter_sum_single_eq (isColAVar l) (fun a ↦ ArcBVar.a (J.u a) (s a) (ks a)) s l
    s.injective (fun a ↦ isColAVar_a l (J.u a) (s a) (ks a)) with h0 | ⟨a, ha, hsing⟩
  · exact Or.inl h0
  · exact Or.inr ⟨a, ha, ha ▸ hsing⟩

private lemma filter_minorTermMonomial_colB {p q h : ℕ} (J : ArcMinorSeq p q)
    (s : Fin J.sz ↪ Fin h) (σ : Equiv.Perm (Fin J.sz)) (ks ls : Fin J.sz → ℕ) (l : Fin h) :
    ((minorTermMonomial J s σ ks ls).toMultiset.filter (isColBVar l) = 0 ∧ ∀ b, s (σ b) ≠ l) ∨
      ∃ b : Fin J.sz, s (σ b) = l ∧
        (minorTermMonomial J s σ ks ls).toMultiset.filter (isColBVar l) =
          {ArcBVar.b (J.v b) l (ls b)} := by
  have ha0 : ((∑ a : Fin J.sz,
      Finsupp.single (ArcBVar.a (q := q) (J.u a) (s a) (ks a)) 1 :
        ArcBVar p q h →₀ ℕ).toMultiset.filter (isColBVar l)) = 0 := by
    rw [Finsupp.toMultiset_sum, multiset_filter_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [Finsupp.toMultiset_single]
  rw [minorTermMonomial, Finsupp.toMultiset_add, Multiset.filter_add, ha0, zero_add]
  rcases filter_sum_single_eq (isColBVar l) (fun b ↦ ArcBVar.b (J.v b) (s (σ b)) (ls b))
    (fun b ↦ s (σ b)) l (s.injective.comp σ.injective)
    (fun b ↦ isColBVar_b l (J.v b) (s (σ b)) (ls b)) with h0 | ⟨b, hb, hsing⟩
  · exact Or.inl h0
  · exact Or.inr ⟨b, hb, hb ▸ hsing⟩

private lemma monomialRowCount_le_add {p q h : ℕ} (μ₁ μ₂ : ArcBVar p q h →₀ ℕ) :
    monomialRowCount μ₁ ≤ monomialRowCount (μ₁ + μ₂) := by
  rw [monomialRowCount_def, monomialRowCount_def]
  refine Finset.sup_le fun l _ ↦ ?_
  have hA : (monomialColAList μ₁ l).length ≤ (monomialColAList (μ₁ + μ₂) l).length := by
    simp [monomialColAList_def, Finsupp.toMultiset_add, Multiset.filter_add]
  have hB : (monomialColBList μ₁ l).length ≤ (monomialColBList (μ₁ + μ₂) l).length := by
    simp [monomialColBList_def, Finsupp.toMultiset_add, Multiset.filter_add]
  exact le_trans (max_le_max hA hB) (Finset.le_sup (f := fun l : Fin h ↦
    max (monomialColAList (μ₁ + μ₂) l).length (monomialColBList (μ₁ + μ₂) l).length)
    (Finset.mem_univ l))

private lemma col_add_singleton_spec {p q h : ℕ} (W₀ ν₂ : ArcBVar p q h →₀ ℕ) (m : ℕ)
    (P : ArcBVar p q h → Prop) [DecidablePred P] (v : ArcBVar p q h)
    (hlen_le : ((W₀.toMultiset.filter P).sort (· ≤ ·)).length ≤ m)
    (heq_pref : ∀ i : Fin m,
      listGetEntry (((W₀ + ν₂).toMultiset.filter P).sort (· ≤ ·)) i.1 =
        listGetEntry ((W₀.toMultiset.filter P).sort (· ≤ ·)) i.1)
    (hf : (W₀ + ν₂).toMultiset.filter P = W₀.toMultiset.filter P + {v}) :
    (((W₀ + ν₂).toMultiset.filter P).sort (· ≤ ·)).length = m + 1 ∧
      listGetEntry (((W₀ + ν₂).toMultiset.filter P).sort (· ≤ ·)) m = (v : ArcBEntry p q h) := by
  have hlen_eq : ((W₀.toMultiset.filter P).sort (· ≤ ·)).length = m := by
    by_contra hne
    have hlt_c : ((W₀.toMultiset.filter P).sort (· ≤ ·)).length < m := lt_of_le_of_ne hlen_le hne
    let c := ((W₀.toMultiset.filter P).sort (· ≤ ·)).length
    have heqc := heq_pref ⟨c, hlt_c⟩
    have hT'_lt : c < (((W₀ + ν₂).toMultiset.filter P).sort (· ≤ ·)).length := by
      rw [hf]; simp [c]
    rw [listGetEntry_of_le _ le_rfl] at heqc
    exact (listGetEntry_ne_top_iff _ c).mpr hT'_lt heqc
  have hlast := listGetEntry_sort_add_singleton_last (W₀.toMultiset.filter P) v fun i hi ↦ by
    have h := heq_pref ⟨i, hlen_eq ▸ hi⟩; rwa [hf] at h
  rw [hf]; exact ⟨hlen_eq ▸ hlast.1, hlen_eq ▸ hlast.2⟩

private lemma col_other_spec {p q h : ℕ} (W₀ ν₂ : ArcBVar p q h →₀ ℕ) (m : ℕ)
    (P : ArcBVar p q h → Prop) [DecidablePred P]
    (hlen : ((W₀.toMultiset.filter P).sort (· ≤ ·)).length ≤ m)
    (hz : ν₂.toMultiset.filter P = 0) :
    (((W₀ + ν₂).toMultiset.filter P).sort (· ≤ ·)).length ≤ m ∧
      listGetEntry (((W₀ + ν₂).toMultiset.filter P).sort (· ≤ ·)) m = ⊤ := by
  have heq : (W₀ + ν₂).toMultiset.filter P = W₀.toMultiset.filter P := by
    rw [Finsupp.toMultiset_add, Multiset.filter_add, hz, add_zero]
  rw [heq]; exact ⟨hlen, listGetEntry_of_le _ hlen⟩

private lemma ofMonomial_add_minorTerm_le_snoc {p q h : ℕ}
    (es : List (ArcElemSeq p q)) (E_m : ArcElemSeq p q)
    (hstd : IsStandardElemWord (es ++ [E_m])) (hsz : ∀ X ∈ es ++ [E_m], X.sz ≤ h)
    (s : Fin E_m.norm.sz ↪ Fin h) (σ : Equiv.Perm (Fin E_m.norm.sz))
    (ks ls : Fin E_m.norm.sz → ℕ) (hwt : (∑ a, ks a) + (∑ b, ls b) = E_m.norm.wt) :
    let hstd' := hstd.of_append_right
    let hsz' : ∀ X ∈ es, X.sz ≤ h := fun X hX ↦ hsz X (List.mem_append_left _ hX)
    let W₀ := (tableauOfElemWord es hstd' hsz').toMonomial
    let ν₂ := minorTermMonomial E_m.norm s σ ks ls
    DoubleTableau.ofMonomial (W₀ + ν₂) ≤ tableauOfElemWord (es ++ [E_m]) hstd hsz := by
  intro hstd' hsz' W₀ ν₂
  let T₀ := tableauOfElemWord es hstd' hsz'
  let T_m := tableauOfElemWord (es ++ [E_m]) hstd hsz
  let hszE : E_m.sz ≤ h := hsz E_m (by simp)
  let R_m := singleRowTableau (q := q) E_m hszE
  let T' := DoubleTableau.ofMonomial (W₀ + ν₂)
  have hT₀_eq : DoubleTableau.ofMonomial W₀ = T₀ := DoubleTableau.ofMonomial_toMonomial T₀
  have hm₀ : T₀.m ≤ T'.m := by
    have h1 : (DoubleTableau.ofMonomial W₀).m = T₀.m := congr_arg DoubleTableau.m hT₀_eq
    rw [← h1]; exact monomialRowCount_le_add W₀ ν₂
  have hy_T₀ : ∀ (i : Fin T₀.m) (l : Fin h), T₀.y i l = listGetEntry (monomialColAList W₀ l) i.1 :=
    fun i l ↦ DoubleTableau.y_congr hT₀_eq.symm (s₁ := i) (s₂ := ⟨i.1, hT₀_eq.symm ▸ i.2⟩) rfl l
  have hz_T₀ : ∀ (i : Fin T₀.m) (l : Fin h), T₀.z i l = listGetEntry (monomialColBList W₀ l) i.1 :=
    fun i l ↦ DoubleTableau.z_congr hT₀_eq.symm (s₁ := i) (s₂ := ⟨i.1, hT₀_eq.symm ▸ i.2⟩) rfl l
  have hy_le : ∀ i : Fin T₀.m, ∀ l : Fin h, T'.y (Fin.castLE hm₀ i) l ≤ T₀.y i l := fun i l ↦ by
    rw [hy_T₀, DoubleTableau.ofMonomial_y]
    simp only [Fin.val_castLE, monomialColAList_def, Finsupp.toMultiset_add, Multiset.filter_add]
    exact listGetEntry_sort_add_le _ _ _
  have hz_le : ∀ i : Fin T₀.m, ∀ l : Fin h, T'.z (Fin.castLE hm₀ i) l ≤ T₀.z i l := fun i l ↦ by
    rw [hz_T₀, DoubleTableau.ofMonomial_z]
    simp only [Fin.val_castLE, monomialColBList_def, Finsupp.toMultiset_add, Multiset.filter_add]
    exact listGetEntry_sort_add_le _ _ _
  have hT₀_lt_Tm : T₀ < T_m := lt_tableauOfElemWord_append_singleton es E_m hstd hsz
  by_cases hdiff : ∃ i : Fin T₀.m, (∃ l, T'.y (Fin.castLE hm₀ i) l ≠ T₀.y i l) ∨
      (∃ l, T'.z (Fin.castLE hm₀ i) l ≠ T₀.z i l)
  · exact (DoubleTableau.lt_of_row_prefix_le_and_ne hm₀ hy_le hz_le hdiff).le.trans hT₀_lt_Tm.le
  · push Not at hdiff
    have hy_eq : ∀ i : Fin T₀.m, ∀ l : Fin h, T'.y (Fin.castLE hm₀ i) l = T₀.y i l :=
      fun i l ↦ (hdiff i).1 l
    have hz_eq : ∀ i : Fin T₀.m, ∀ l : Fin h, T'.z (Fin.castLE hm₀ i) l = T₀.z i l :=
      fun i l ↦ (hdiff i).2 l
    have hcol_len_le : ∀ l : Fin h,
        (monomialColAList W₀ l).length ≤ T₀.m ∧ (monomialColBList W₀ l).length ≤ T₀.m := fun l ↦ by
      have h1 : (DoubleTableau.ofMonomial W₀).m = T₀.m := congr_arg DoubleTableau.m hT₀_eq
      rw [← h1, DoubleTableau.ofMonomial_m, monomialRowCount_def]
      have hsup := Finset.le_sup (f := fun l : Fin h ↦
        max (monomialColAList W₀ l).length (monomialColBList W₀ l).length) (Finset.mem_univ l)
      exact ⟨le_trans (le_max_left _ _) hsup, le_trans (le_max_right _ _) hsup⟩
    have hcolA_spec : ∀ a : Fin E_m.norm.sz,
        (monomialColAList (W₀ + ν₂) (s a)).length = T₀.m + 1 ∧
        listGetEntry (monomialColAList (W₀ + ν₂) (s a)) T₀.m =
          ((ArcBVar.a (E_m.norm.u a) (s a) (ks a) : ArcBVar p q h) : ArcBEntry p q h) := fun a ↦ by
      rw [monomialColAList_def]
      exact col_add_singleton_spec W₀ ν₂ T₀.m (isColAVar (s a))
        (ArcBVar.a (E_m.norm.u a) (s a) (ks a)) (hcol_len_le (s a)).1
        (fun i ↦ by have h := hy_eq i (s a); rwa [DoubleTableau.ofMonomial_y, hy_T₀] at h)
        (by
          rw [Finsupp.toMultiset_add, Multiset.filter_add]
          rcases filter_minorTermMonomial_colA E_m.norm s σ ks ls (s a) with
            ⟨_, hne⟩ | ⟨a', ha', hsing⟩
          · exact absurd rfl (hne a)
          · have ha_eq : a' = a := s.injective ha'; subst ha_eq; rw [hsing])
    have hcolB_spec : ∀ b : Fin E_m.norm.sz,
        (monomialColBList (W₀ + ν₂) (s (σ b))).length = T₀.m + 1 ∧
        listGetEntry (monomialColBList (W₀ + ν₂) (s (σ b))) T₀.m =
          ((ArcBVar.b (E_m.norm.v b) (s (σ b)) (ls b) : ArcBVar p q h) :
            ArcBEntry p q h) := fun b ↦ by
      rw [monomialColBList_def]
      exact col_add_singleton_spec W₀ ν₂ T₀.m (isColBVar (s (σ b)))
        (ArcBVar.b (E_m.norm.v b) (s (σ b)) (ls b)) (hcol_len_le (s (σ b))).2
        (fun i ↦ by have h := hz_eq i (s (σ b)); rwa [DoubleTableau.ofMonomial_z, hz_T₀] at h)
        (by
          rw [Finsupp.toMultiset_add, Multiset.filter_add]
          rcases filter_minorTermMonomial_colB E_m.norm s σ ks ls (s (σ b)) with
            ⟨_, hne⟩ | ⟨b', hb', hsing⟩
          · exact absurd rfl (hne b)
          · have hb_eq : b' = b := σ.injective (s.injective hb'); subst hb_eq; rw [hsing])
    have hcolA_other : ∀ l : Fin h, (∀ a, s a ≠ l) →
        (monomialColAList (W₀ + ν₂) l).length ≤ T₀.m ∧
        listGetEntry (monomialColAList (W₀ + ν₂) l) T₀.m = ⊤ := fun l hne ↦
      col_other_spec W₀ ν₂ T₀.m (isColAVar l) (hcol_len_le l).1
        ((filter_minorTermMonomial_colA E_m.norm s σ ks ls l).resolve_right
          fun ⟨a, ha, _⟩ ↦ hne a ha).1
    have hcolB_other : ∀ l : Fin h, (∀ b, s (σ b) ≠ l) →
        (monomialColBList (W₀ + ν₂) l).length ≤ T₀.m ∧
        listGetEntry (monomialColBList (W₀ + ν₂) l) T₀.m = ⊤ := fun l hne ↦
      col_other_spec W₀ ν₂ T₀.m (isColBVar l) (hcol_len_le l).2
        ((filter_minorTermMonomial_colB E_m.norm s σ ks ls l).resolve_right
          fun ⟨b, hb, _⟩ ↦ hne b hb).1
    have hm_T' : T'.m = T₀.m + 1 := by
      rw [DoubleTableau.ofMonomial_m, monomialRowCount_def]
      refine le_antisymm (Finset.sup_le fun l _ ↦ max_le ?_ ?_) ?_
      · by_cases hex : ∃ a, s a = l
        · rcases hex with ⟨a, rfl⟩; exact (hcolA_spec a).1.le
        · push Not at hex; exact (hcolA_other l hex).1.trans (Nat.le_succ _)
      · by_cases hex : ∃ b, s (σ b) = l
        · rcases hex with ⟨b, rfl⟩; exact (hcolB_spec b).1.le
        · push Not at hex; exact (hcolB_other l hex).1.trans (Nat.le_succ _)
      · let a0 : Fin E_m.norm.sz := ⟨0, E_m.norm.sz_pos⟩
        exact le_trans ((hcolA_spec a0).1 ▸ le_max_left _ _)
          (Finset.le_sup (f := fun l : Fin h ↦
            max (monomialColAList (W₀ + ν₂) l).length (monomialColBList (W₀ + ν₂) l).length)
            (Finset.mem_univ (s a0)))
    by_cases hout : ∃ a : Fin E_m.norm.sz, E_m.norm.sz ≤ (s a).1
    · refine le_of_lt ?_
      rcases hout with ⟨a₀, ha₀⟩
      let img := Finset.univ.image s
      have himg_ne : img.Nonempty := ⟨s a₀, Finset.mem_image_of_mem s (Finset.mem_univ a₀)⟩
      let l_max : Fin h := img.max' himg_ne
      have hl_ge : E_m.sz ≤ l_max.1 := le_trans ha₀
        (Fin.le_def.mp (Finset.le_max' img (s a₀) (Finset.mem_image_of_mem s (Finset.mem_univ a₀))))
      obtain ⟨a_max, _, ha_max_raw⟩ := Finset.mem_image.mp (Finset.max'_mem img himg_ne)
      have ha_max : s a_max = l_max := ha_max_raw
      have hw_Tm := (tableauOfElemWord_append_singleton es E_m hstd hsz).2
      have hw_T' : T'.word = T₀.word ++ T'.rowWord ⟨T₀.m, by omega⟩ := by
        let R_last : DoubleTableau p q h :=
          ⟨1, fun _ l ↦ T'.y ⟨T₀.m, by omega⟩ l, fun _ l ↦ T'.z ⟨T₀.m, by omega⟩ l,
            fun _ ↦ T'.y_valid ⟨T₀.m, by omega⟩, fun _ ↦ T'.z_valid ⟨T₀.m, by omega⟩,
            fun _ ↦ T'.row_nonempty ⟨T₀.m, by omega⟩,
            fun _ s₁ s₂ _ ↦ by rw [Subsingleton.elim s₁ s₂],
            fun _ s₁ s₂ _ ↦ by rw [Subsingleton.elim s₁ s₂]⟩
        exact (DoubleTableau.snoc_toMonomial_and_word T' T₀ R_last hm_T' rfl hy_eq hz_eq
          (fun _ ↦ rfl) (fun _ ↦ rfl)).2.trans
          (congr_arg (T₀.word ++ ·) (word_eq_rowWord_of_m_eq_one R_last rfl))
      rw [DoubleTableau.lt_iff_word_lt, hw_T', hw_Tm, list_append_lex_lt_iff_of_len_eq _ _ rfl]
      right; refine ⟨rfl, ?_⟩
      rw [word_eq_rowWord_of_m_eq_one R_m (singleRowTableau_m E_m hszE),
        DoubleTableau.rowWord_def, DoubleTableau.rowWord_def,
        list_append_lex_lt_iff_of_len_eq _ _ (by simp)]
      left; refine list_lex_lt_of_diff_b (h - 1 - l_max.1)
        (by have := l_max.2; simp; omega) (by have := l_max.2; simp; omega) (fun j hj ↦ ?_) ?_
      · rw [List.getElem_reverse, List.getElem_reverse]
        simp only [List.length_ofFn, List.getElem_ofFn]
        let l : Fin h := ⟨h - 1 - j, by omega⟩
        have hl_gt : l_max < l := Fin.lt_def.mpr (by dsimp [l]; omega)
        have hnot : ∀ a, s a ≠ l := fun a hal ↦ absurd (hal ▸ hl_gt : l_max < s a)
          (not_lt_of_ge (Finset.le_max' img (s a) (Finset.mem_image_of_mem s (Finset.mem_univ a))))
        have hnl : ¬ l.1 < E_m.sz := by dsimp [l]; omega
        dsimp only [R_m]
        rw [DoubleTableau.ofMonomial_y, (hcolA_other l hnot).2, singleRowTableau_y,
          dite_eq_right_of_eq_false (eq_false hnl)]
      · rw [List.getElem_reverse, List.getElem_reverse]
        simp only [List.length_ofFn, List.getElem_ofFn]
        have hl_idx : (⟨h - 1 - (h - 1 - l_max.1), by omega⟩ : Fin h) = l_max :=
          Fin.ext (by dsimp; omega)
        have hnl : ¬ (s a_max).1 < E_m.sz := by rw [ha_max]; omega
        dsimp only [R_m]
        rw [hl_idx, ← ha_max, DoubleTableau.ofMonomial_y, (hcolA_spec a_max).2, singleRowTableau_y,
          dite_eq_right_of_eq_false (eq_false hnl)]
        exact WithTop.coe_lt_top _
    · push Not at hout
      let π_s : Equiv.Perm (Fin E_m.norm.sz) := Equiv.ofBijective
        (fun a : Fin E_m.norm.sz ↦ (⟨(s a).1, hout a⟩ : Fin E_m.norm.sz))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a₁ a₂ h ↦ s.injective (Fin.ext (congr_arg (Fin.val : Fin E_m.norm.sz → ℕ) h)), rfl⟩)
      let π_t : Equiv.Perm (Fin E_m.norm.sz) := σ.trans π_s
      let E' : ArcElemSeq p q :=
        ⟨E_m.norm.sz, E_m.norm.sz_pos, π_s.symm.toEmbedding.trans E_m.norm.u.toEmbedding,
          fun i ↦ ks (π_s.symm i), π_t.symm.toEmbedding.trans E_m.norm.v.toEmbedding,
          fun i ↦ ls (π_t.symm i)⟩
      have hE'_norm : E'.norm = E_m.norm := by
        ext
        · rfl
        · change (∑ i, ks (π_s.symm i)) + (∑ i, ls (π_t.symm i)) = E_m.norm.wt
          rw [Equiv.sum_comp π_s.symm ks, Equiv.sum_comp π_t.symm ls, hwt]
        · refine heq_of_eq ?_
          change sortFinEmbedding (π_s.symm.toEmbedding.trans E_m.norm.u.toEmbedding) = E_m.norm.u
          rw [sortFinEmbedding_comp_perm, sortFinEmbedding_toEmbedding]
        · refine heq_of_eq ?_
          change sortFinEmbedding (π_t.symm.toEmbedding.trans E_m.norm.v.toEmbedding) = E_m.norm.v
          rw [sortFinEmbedding_comp_perm, sortFinEmbedding_toEmbedding]
      have hszE' : E'.sz ≤ h := hszE
      let R' := singleRowTableau (q := q) E' hszE'
      have hs_apply : ∀ i : Fin E_m.norm.sz, s (π_s.symm i) = ⟨i.1, lt_of_lt_of_le i.2 hszE⟩ :=
        fun i ↦ Fin.ext (show (s (π_s.symm i)).1 = i.1 from
          congr_arg (Fin.val : Fin E_m.norm.sz → ℕ) (π_s.apply_symm_apply i))
      have ht_apply : ∀ i : Fin E_m.norm.sz, s (σ (π_t.symm i)) = ⟨i.1, lt_of_lt_of_le i.2 hszE⟩ :=
        fun i ↦ Fin.ext (show (s (σ (π_t.symm i))).1 = i.1 from
          congr_arg (Fin.val : Fin E_m.norm.sz → ℕ) (π_t.apply_symm_apply i))
      have hmR' : R'.m = 1 := singleRowTableau_m E' hszE'
      have hlast_y : ∀ l : Fin h, T'.y ⟨T₀.m, by omega⟩ l = R'.y ⟨0, by omega⟩ l := fun l ↦ by
        dsimp only [R']; rw [DoubleTableau.ofMonomial_y, singleRowTableau_y]
        by_cases hl : l.1 < E'.sz
        · simp only [hl, ↓reduceDIte]
          have hc := (hcolA_spec (π_s.symm ⟨l.1, hl⟩)).2
          rwa [(hs_apply ⟨l.1, hl⟩).trans (Fin.ext rfl)] at hc
        · simp only [hl, ↓reduceDIte]; exact (hcolA_other l fun a ha ↦ hl (ha ▸ hout a)).2
      have hlast_z : ∀ l : Fin h, T'.z ⟨T₀.m, by omega⟩ l = R'.z ⟨0, by omega⟩ l := fun l ↦ by
        dsimp only [R']; rw [DoubleTableau.ofMonomial_z, singleRowTableau_z]
        by_cases hl : l.1 < E'.sz
        · simp only [hl, ↓reduceDIte]
          have hc := (hcolB_spec (π_t.symm ⟨l.1, hl⟩)).2
          rwa [(ht_apply ⟨l.1, hl⟩).trans (Fin.ext rfl)] at hc
        · simp only [hl, ↓reduceDIte]; exact (hcolB_other l fun b hb ↦ hl (hb ▸ hout (σ b))).2
      have hw_T' := (DoubleTableau.snoc_toMonomial_and_word T' T₀ R' hm_T' hmR'
        hy_eq hz_eq hlast_y hlast_z).2
      have hw_Tm := (tableauOfElemWord_append_singleton es E_m hstd hsz).2
      have hE'_le : E' ≤ E_m := by
        cases hm0 : es.length with
        | zero =>
          have hes_nil : es = [] := List.eq_nil_of_length_eq_zero hm0
          have hmax := hstd.2.1 (by simp)
          simp only [hes_nil, List.nil_append, List.getElem_cons_zero] at hmax
          rw [hmax]; exact le_maxElemOfMinor hE'_norm
        | succ m_prev =>
          have hprev_lt : m_prev < T₀.m := by simp [T₀, hm0]
          have hdom_m := hstd.1 m_prev (by simp [hm0])
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hdom_m
          simp only [hm0, Nat.sub_self, List.getElem_cons_zero] at hdom_m
          have hsz_le_prev : E'.sz ≤ (es[m_prev]'(by omega)).sz := hdom_m.1
          have hdom_E' : (es[m_prev]'(by omega)).DomLE E' := by
            refine ⟨hsz_le_prev, fun i ↦ ?_⟩
            let col_i : Fin h := ⟨i.1, lt_of_lt_of_le i.2 hszE⟩
            have hi_prev : col_i.1 < (es[m_prev]'(by omega)).sz := lt_of_lt_of_le i.2 hsz_le_prev
            have hi_E' : col_i.1 < E'.sz := i.2
            have hrow_le : Fin.castLE hm₀ ⟨m_prev, hprev_lt⟩ ≤ (⟨T₀.m, by omega⟩ : Fin T'.m) :=
              Fin.le_def.mpr (by simp; omega)
            refine ⟨?_, ?_⟩
            · have hm_y : T'.y (Fin.castLE hm₀ ⟨m_prev, hprev_lt⟩) col_i ≤
                  T'.y ⟨T₀.m, by omega⟩ col_i := T'.y_mono col_i hrow_le
              rw [hy_eq ⟨m_prev, hprev_lt⟩ col_i, hlast_y col_i] at hm_y; dsimp only [R'] at hm_y
              rw [tableauOfElemWord_y, singleRowTableau_y] at hm_y
              simp only [hi_prev, hi_E', ↓reduceDIte, WithTop.coe_le_coe,
                ArcBVar.a_le_a_same_col_iff] at hm_y; exact hm_y
            · have hm_z : T'.z (Fin.castLE hm₀ ⟨m_prev, hprev_lt⟩) col_i ≤
                  T'.z ⟨T₀.m, by omega⟩ col_i := T'.z_mono col_i hrow_le
              rw [hz_eq ⟨m_prev, hprev_lt⟩ col_i, hlast_z col_i] at hm_z; dsimp only [R'] at hm_z
              rw [tableauOfElemWord_z, singleRowTableau_z] at hm_z
              simp only [hi_prev, hi_E', ↓reduceDIte, WithTop.coe_le_coe,
                ArcBVar.b_le_b_same_col_iff] at hm_z; exact hm_z
          have hmax_step := hstd.2.2 m_prev (by simp [hm0]) E'
          have hidx_r : (es ++ [E_m])[m_prev + 1]'(by simp [hm0]) = E_m := by
            rw [List.getElem_append_right (by omega)]; simp [hm0]
          rw [hidx_r, List.getElem_append_left (by omega)] at hmax_step
          exact hmax_step hE'_norm hdom_E'
      have hwt_eq : E'.wt = E_m.wt := by simpa using congr_arg ArcMinorSeq.wt hE'_norm
      have hR_le : R' ≤ R_m := (singleRowTableau_le_iff_of_wt_eq hszE' hszE hwt_eq).mpr hE'_le
      rw [DoubleTableau.le_iff_word_le, hw_T', hw_Tm]
      rcases eq_or_lt_of_le hR_le with heqR | hltR
      · rw [heqR]
      · exact le_of_lt ((list_append_lex_lt_iff_of_len_eq _ _ rfl).mpr (Or.inr ⟨rfl, hltR⟩))

private lemma coeff_tableau_intQHom_aux {p q h : ℕ} (es : List (ArcElemSeq p q))
    (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h) :
    let js := es.map ArcElemSeq.norm
    let T := tableauOfElemWord es hstd hsz
    let μ := T.toMonomial
    let P := qHom ℤ p q h (quotEvalMinorWord ℤ p q h js)
    (∃ ε : ℤˣ, P.coeff μ = (ε : ℤ)) ∧
    (∀ ν ∈ P.support, ν.toMultiset.card = μ.toMultiset.card ∧
      DoubleTableau.ofMonomial ν ≤ T) := by
  induction es using List.reverseRecOn with
  | nil =>
    have hμ0 : (tableauOfElemWord ([] : List (ArcElemSeq p q)) hstd hsz).toMonomial = 0 := by
      rw [DoubleTableau.toMonomial_def]; simp
    refine ⟨⟨1, by rw [hμ0]; simp⟩, fun ν hν ↦ ?_⟩
    have hP1 : qHom ℤ p q h (quotEvalMinorWord ℤ p q h
          (([] : List (ArcElemSeq p q)).map ArcElemSeq.norm)) = 1 := by simp
    rw [hP1, MvPolynomial.support_one, Finset.mem_singleton] at hν
    subst hν; rw [← hμ0, DoubleTableau.ofMonomial_toMonomial]; exact ⟨rfl, le_rfl⟩
  | append_singleton es E_m ih =>
    let hstd' := hstd.of_append_right
    let hsz' : ∀ X ∈ es, X.sz ≤ h := fun X hX ↦ hsz X (List.mem_append_left _ hX)
    let hszE : E_m.sz ≤ h := hsz E_m (by simp)
    rcases ih hstd' hsz' with ⟨⟨ε₀, hcoeff₀⟩, hsupp₀⟩
    let T₀ := tableauOfElemWord es hstd' hsz'
    let T_m := tableauOfElemWord (es ++ [E_m]) hstd hsz
    let R_m := singleRowTableau (q := q) E_m hszE
    let W₀ := T₀.toMonomial
    let M_m := R_m.toMonomial
    let W_m := T_m.toMonomial
    have hWm : W_m = W₀ + M_m := (tableauOfElemWord_append_singleton es E_m hstd hsz).1
    let P₀ := qHom ℤ p q h (quotEvalMinorWord ℤ p q h (es.map ArcElemSeq.norm))
    let Q_m := tildeQHom ℤ p q h (E_m.norm.eval ℤ)
    have hP_mul : qHom ℤ p q h (quotEvalMinorWord ℤ p q h ((es ++ [E_m]).map ArcElemSeq.norm)) =
        P₀ * Q_m := by
      simp only [P₀, Q_m, qHom_quotEvalMinorWord, List.map_append, List.map_singleton,
        evalMinorWord_append, evalMinorWord_cons, evalMinorWord_nil, mul_one, map_mul]
    obtain ⟨s_m, σ_m, ks_m, ls_m, hwt_m, hMm_eq⟩ :=
      singleRowTableau_toMonomial_eq_minorTerm E_m hszE
    have hcoeff_m : Q_m.coeff M_m = (Equiv.Perm.sign σ_m : ℤ) := by
      rw [show M_m = R_m.toMonomial from rfl, hMm_eq]
      exact coeff_tildeQHom_eval_minorTerm E_m.norm s_m σ_m ks_m ls_m hwt_m
    have hcard_Mm : M_m.toMultiset.card = E_m.sz + E_m.sz := by
      rw [show M_m = R_m.toMonomial from rfl, hMm_eq, card_minorTermMonomial]; rfl
    have hpair_le : ∀ {ν₁ ν₂ : ArcBVar p q h →₀ ℕ},
        ν₁ ∈ P₀.support → ν₂ ∈ Q_m.support →
        (ν₁ + ν₂).toMultiset.card = W_m.toMultiset.card ∧
        DoubleTableau.ofMonomial (ν₁ + ν₂) ≤ T_m ∧
        (ν₁ ≠ W₀ → DoubleTableau.ofMonomial (ν₁ + ν₂) < T_m) := by
      intro ν₁ ν₂ hν₁ hν₂
      rcases hsupp₀ ν₁ hν₁ with ⟨hcard₁, hle₁⟩
      obtain ⟨s, σ, ks, ls, hwt, rfl⟩ := mem_support_tildeQHom_eval hν₂
      have hcard₁₂ : (ν₁ + minorTermMonomial E_m.norm s σ ks ls).toMultiset.card =
          W_m.toMultiset.card := by
        rw [hWm, Finsupp.toMultiset_add, Finsupp.toMultiset_add, Multiset.card_add,
          Multiset.card_add, hcard₁, card_minorTermMonomial, hcard_Mm]; rfl
      have hstrict : ν₁ ≠ W₀ →
          DoubleTableau.ofMonomial (ν₁ + minorTermMonomial E_m.norm s σ ks ls) < T_m := fun hne ↦ by
        have hlt₁ : DoubleTableau.ofMonomial ν₁ < T₀ := lt_of_le_of_ne hle₁ fun heq ↦
          hne (by rw [← DoubleTableau.toMonomial_ofMonomial ν₁, heq])
        exact (DoubleTableau.lt_of_row_prefix_le
          (T' := DoubleTableau.ofMonomial (ν₁ + minorTermMonomial E_m.norm s σ ks ls)) hlt₁
          (by rw [DoubleTableau.toMonomial_ofMonomial]; exact hcard₁)
          (monomialRowCount_le_add ν₁ _)
          (fun i l ↦ by
            simp only [DoubleTableau.ofMonomial_y, monomialColAList_def,
              Finsupp.toMultiset_add, Multiset.filter_add]
            exact listGetEntry_sort_add_le _ _ _)
          (fun i l ↦ by
            simp only [DoubleTableau.ofMonomial_z, monomialColBList_def,
              Finsupp.toMultiset_add, Multiset.filter_add]
            exact listGetEntry_sort_add_le _ _ _)).trans
          (lt_tableauOfElemWord_append_singleton es E_m hstd hsz)
      refine ⟨hcard₁₂, ?_, hstrict⟩
      by_cases hne : ν₁ = W₀
      · subst hne; exact ofMonomial_add_minorTerm_le_snoc es E_m hstd hsz s σ ks ls hwt
      · exact (hstrict hne).le
    dsimp only; rw [hP_mul]
    refine ⟨⟨ε₀ * Equiv.Perm.sign σ_m, ?_⟩, fun ν hν ↦ ?_⟩
    · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (W₀, M_m) (fun p hp hp_ne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_antidiagonal.mpr hWm.symm) h)]
      · dsimp only; rw [hcoeff₀, hcoeff_m, Units.val_mul]
      · by_cases h1 : P₀.coeff p.1 = 0
        · rw [h1, zero_mul]
        · by_cases h2 : Q_m.coeff p.2 = 0
          · rw [h2, mul_zero]
          · exfalso
            have hp_sum : p.1 + p.2 = W_m := Finset.mem_antidiagonal.mp hp
            have hne₁ : p.1 ≠ W₀ := fun heq₁ ↦ hp_ne (Prod.ext heq₁ <| add_left_cancel
              ((congr_arg (· + p.2) heq₁.symm).trans (hp_sum.trans hWm)))
            have hlt := (hpair_le (MvPolynomial.mem_support_iff.mpr h1)
              (MvPolynomial.mem_support_iff.mpr h2)).2.2 hne₁
            rw [hp_sum, show W_m = T_m.toMonomial from rfl,
              DoubleTableau.ofMonomial_toMonomial] at hlt
            exact lt_irrefl _ hlt
    · obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P₀ Q_m hν)
      exact ⟨(hpair_le hν₁ hν₂).1, (hpair_le hν₁ hν₂).2.1⟩

/-- For any standard word $E_1 \cdots E_m \in \mathcal{SM}(\mathcal{E}_h)$ with norm word
$J_1 \cdots J_m \in \mathcal{SM}(\mathcal{J}_h)$, the coefficient of the monomial represented by
$T(E_1 \cdots E_m)$ in $Q_h^R(J_1 \cdots J_m)$ is $\pm 1$, and every monomial in the support of
$Q_h^R(J_1 \cdots J_m)$ has double tableau $\preceq T(E_1 \cdots E_m)$ (strictly $\prec$ when
distinct). -/
theorem coeff_tableau_qHom_unit_and_support_le (R : Type*) [CommRing R] {p q h : ℕ}
    (es : List (ArcElemSeq p q)) (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h) :
    let js := es.map ArcElemSeq.norm
    let T := tableauOfElemWord es hstd hsz
    let μ := doubleTableauEquivMonomial p q h T
    let P := qHom R p q h (quotEvalMinorWord R p q h js)
    (∃ ε : ℤˣ, P.coeff μ = ((ε : ℤ) : R)) ∧
    (∀ ν ∈ P.support, (doubleTableauEquivMonomial p q h).symm ν ≤ T ∧
      (ν ≠ μ → (doubleTableauEquivMonomial p q h).symm ν < T)) := by
  intro js T μ P
  have hmap : P = MvPolynomial.map (Int.castRingHom R)
      (qHom ℤ p q h (quotEvalMinorWord ℤ p q h js)) := by simp [P, map_tildeQHom]
  rcases coeff_tableau_intQHom_aux es hstd hsz with ⟨⟨ε, hcoeff⟩, hsupp⟩
  refine ⟨⟨ε, ?_⟩, fun ν hν ↦ ?_⟩
  · dsimp only [μ]; rw [hmap, MvPolynomial.coeff_map, doubleTableauEquivMonomial_apply, hcoeff]; rfl
  · rw [hmap] at hν
    have hν_int : ν ∈ (qHom ℤ p q h (quotEvalMinorWord ℤ p q h js)).support := by
      rw [MvPolynomial.mem_support_iff] at hν ⊢; rw [MvPolynomial.coeff_map] at hν
      exact fun hz ↦ hν (by rw [hz, map_zero])
    have hle := (hsupp ν hν_int).2
    rw [doubleTableauEquivMonomial_symm_apply]
    refine ⟨hle, fun hne ↦ lt_of_le_of_ne hle fun heq ↦ hne ?_⟩
    dsimp only [μ]
    rw [doubleTableauEquivMonomial_apply, ← heq, DoubleTableau.toMonomial_ofMonomial]

/-- Subtype $\mathcal{SM}(\mathcal{J}_h)$ of standard minor words of factor size $\le h$. -/
abbrev StdMinorWord (p q h : ℕ) :=
  {js : List (ArcMinorSeq p q) // IsStandardMinorWord js ∧ ∀ J ∈ js, J.sz ≤ h}

/-- Evaluation $Q_h^R(J_1 \cdots J_m) \in \mathfrak{B}^R$ of $x \in \mathcal{SM}(\mathcal{J}_h)$. -/
noncomputable def evalStdMinorWord (R : Type*) [CommRing R] (p q h : ℕ)
    (x : StdMinorWord p q h) : ArcBPoly R p q h :=
  qHom R p q h (quotEvalMinorWord R p q h x.1)

/-- Definitional unfolding of `evalStdMinorWord`. -/
theorem evalStdMinorWord_def (R : Type*) [CommRing R] (p q h : ℕ) (x : StdMinorWord p q h) :
    evalStdMinorWord R p q h x = qHom R p q h (quotEvalMinorWord R p q h x.1) := rfl

/-- Tableau $(T \circ \pi_h^{-1})(x) \in \mathcal{T}$ of $x \in \mathcal{SM}(\mathcal{J}_h)$. -/
noncomputable def stdTableauOf (p q h : ℕ) (x : StdMinorWord p q h) : DoubleTableau p q h :=
  let e := (standardMonomialEquiv p q h).symm x
  tableauOfElemWord e.1 e.2.1 e.2.2

/-- Definitional unfolding of `stdTableauOf`. -/
theorem stdTableauOf_def (p q h : ℕ) (x : StdMinorWord p q h) :
    stdTableauOf p q h x =
      let e := (standardMonomialEquiv p q h).symm x; tableauOfElemWord e.1 e.2.1 e.2.2 := rfl

/-- The map $T \circ \pi_h^{-1} \colon \mathcal{SM}(\mathcal{J}_h) \to \mathcal{T}$ is injective. -/
theorem stdTableauOf_injective (p q h : ℕ) : Function.Injective (stdTableauOf p q h) := by
  intro x₁ x₂ heq; rw [stdTableauOf_def, stdTableauOf_def] at heq
  exact (standardMonomialEquiv p q h).symm.injective (Subtype.ext (tableauOfElemWord_injective heq))

private lemma unit_mul_inv_cast_eq_one (R : Type*) [CommRing R] (ε : ℤˣ) :
    ((ε : ℤ) : R) * (((ε⁻¹ : ℤˣ) : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Int.cast_one]

/-- Leading double tableau $\mathrm{Ld}(f) \in \mathcal{T}$ of a nonzero $f \in \mathfrak{B}^R$,
defined as the maximum of `DoubleTableau.ofMonomial` over `f.support`. -/
noncomputable def leadingTableau {R : Type*} [CommRing R] {p q h : ℕ}
    (f : ArcBPoly R p q h) (hf : f ≠ 0) : DoubleTableau p q h :=
  (f.support.image (doubleTableauEquivMonomial p q h).symm).max'
    ((MvPolynomial.support_nonempty.mpr hf).image _)

/-- Definitional unfolding of `leadingTableau`. -/
theorem leadingTableau_def {R : Type*} [CommRing R] {p q h : ℕ}
    (f : ArcBPoly R p q h) (hf : f ≠ 0) :
    leadingTableau f hf = (f.support.image (doubleTableauEquivMonomial p q h).symm).max'
      ((MvPolynomial.support_nonempty.mpr hf).image _) := rfl

/-- Over any nontrivial commutative ring $R$, $Q_h^R(J_1 \cdots J_m) \ne 0$ for every standard word
$E_1 \cdots E_m \in \mathcal{SM}(\mathcal{E}_h)$ with $J_i = \|E_i\|$. -/
theorem qHom_quotEvalMinorWord_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {p q h : ℕ}
    (es : List (ArcElemSeq p q)) (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h) :
    qHom R p q h (quotEvalMinorWord R p q h (es.map ArcElemSeq.norm)) ≠ 0 := by
  obtain ⟨ε, hε⟩ := (coeff_tableau_qHom_unit_and_support_le R es hstd hsz).1
  intro hz
  have hc0 : (qHom R p q h (quotEvalMinorWord R p q h (es.map ArcElemSeq.norm))).coeff
      (doubleTableauEquivMonomial p q h (tableauOfElemWord es hstd hsz)) = 0 := by simp [hz]
  have h1 := unit_mul_inv_cast_eq_one R ε
  rw [← hε, hc0, zero_mul] at h1; exact zero_ne_one h1

/-- Over a nontrivial ring $R$, $Q_h^R(x) \ne 0$ for $x \in \mathcal{SM}(\mathcal{J}_h)$. -/
theorem evalStdMinorWord_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (p q h : ℕ)
    (x : StdMinorWord p q h) : qHom R p q h (quotEvalMinorWord R p q h x.1) ≠ 0 := by
  let e := (standardMonomialEquiv p q h).symm x
  have hmap : e.1.map ArcElemSeq.norm = x.1 :=
    congr_arg Subtype.val ((standardMonomialEquiv p q h).apply_symm_apply x)
  rw [← hmap]; exact qHom_quotEvalMinorWord_ne_zero R e.1 e.2.1 e.2.2

/-- Over any nontrivial commutative ring $R$, for $E_1 \cdots E_m \in \mathcal{SM}(\mathcal{E}_h)$
with norm word $J_1 \cdots J_m$, the monomial of $T(E_1 \cdots E_m)$ lies in the support of
$P = Q_h^R(J_1 \cdots J_m)$ with coefficient $\pm 1$, $T(E_1 \cdots E_m)$ is the greatest element of
`DoubleTableau.ofMonomial '' P.support`, and $\mathrm{Ld}(P) = T(E_1 \cdots E_m)$. -/
theorem leadingTableau_qHom_standardMonomial (R : Type*) [CommRing R] [Nontrivial R] {p q h : ℕ}
    (es : List (ArcElemSeq p q)) (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h) :
    let js := es.map ArcElemSeq.norm
    let T := tableauOfElemWord es hstd hsz
    let μ := doubleTableauEquivMonomial p q h T
    let P := qHom R p q h (quotEvalMinorWord R p q h js)
    μ ∈ P.support ∧
    IsGreatest ((doubleTableauEquivMonomial p q h).symm '' (P.support : Set (ArcBVar p q h →₀ ℕ)))
      T ∧
    leadingTableau P (qHom_quotEvalMinorWord_ne_zero R es hstd hsz) = T ∧
    (∃ ε : ℤˣ, P.coeff μ = ((ε : ℤ) : R)) := by
  intro js T μ P
  rcases coeff_tableau_qHom_unit_and_support_le R es hstd hsz with ⟨⟨ε, hε⟩, hsupp⟩
  have hmem : μ ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz ↦ by
    have h1 := unit_mul_inv_cast_eq_one R ε
    rw [← hε, hz, zero_mul] at h1; exact zero_ne_one h1
  have hT_img : T ∈ P.support.image (doubleTableauEquivMonomial p q h).symm :=
    Finset.mem_image.mpr ⟨μ, hmem, (doubleTableauEquivMonomial p q h).symm_apply_apply T⟩
  refine ⟨hmem, ⟨⟨μ, hmem, (doubleTableauEquivMonomial p q h).symm_apply_apply T⟩, ?_⟩, ?_, ⟨ε, hε⟩⟩
  · rintro _ ⟨ν, hν, rfl⟩; exact (hsupp ν hν).1
  · rw [leadingTableau_def]
    refine le_antisymm (Finset.max'_le _ _ _ fun T' hT' ↦ ?_) (Finset.le_max' _ T hT_img)
    rcases Finset.mem_image.mp hT' with ⟨ν, hν, rfl⟩; exact (hsupp ν hν).1

/-- Over any nontrivial commutative ring $R$, $\mathrm{Ld}(Q_h^R(x)) = (T \circ \pi_h^{-1})(x)$ for
every $x \in \mathcal{SM}(\mathcal{J}_h)$. -/
theorem leadingTableau_qHom_eq_stdTableauOf (R : Type*) [CommRing R] [Nontrivial R]
    (p q h : ℕ) (x : StdMinorWord p q h) :
    leadingTableau (qHom R p q h (quotEvalMinorWord R p q h x.1))
      (evalStdMinorWord_ne_zero R p q h x) = stdTableauOf p q h x := by
  let e := (standardMonomialEquiv p q h).symm x
  have hmap : e.1.map ArcElemSeq.norm = x.1 :=
    congr_arg Subtype.val ((standardMonomialEquiv p q h).apply_symm_apply x)
  have hcongr : ∀ (f₁ f₂ : ArcBPoly R p q h) (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0),
      f₁ = f₂ → leadingTableau f₁ h₁ = leadingTableau f₂ h₂ := by rintro _ _ _ _ rfl; rfl
  exact (hcongr _ _ _ _ (by rw [hmap])).trans
    (leadingTableau_qHom_standardMonomial R e.1 e.2.1 e.2.2).2.2.1

/-- Over any nontrivial commutative ring $R$, the composite
$\mathrm{Ld} \circ Q_h^R \colon \mathcal{SM}(\mathcal{J}_h) \to \mathcal{T}$ agrees with
$T \circ \pi_h^{-1}$ and is injective. -/
theorem leadingTableau_qHom_injective (R : Type*) [CommRing R] [Nontrivial R] (p q h : ℕ) :
    Function.Injective fun x : StdMinorWord p q h ↦
      leadingTableau (qHom R p q h (quotEvalMinorWord R p q h x.1))
        (evalStdMinorWord_ne_zero R p q h x) := by
  rw [funext (leadingTableau_qHom_eq_stdTableauOf R p q h)]
  exact stdTableauOf_injective p q h

/-- In any $R$-linear combination $\sum_{x \in s} g(x) Q_h^R(x)$ of standard minor words in
$\mathcal{SM}(\mathcal{J}_h)$ with maximum nonzero tableau at `x_max`, the coefficient of the
monomial of `stdTableauOf p q h x_max` equals $g(x_{\max}) \cdot \varepsilon$ for a unit
$\varepsilon \in \mathbb{Z}^\times$. -/
theorem coeff_max_tableau_sum_eq_unit_mul {R : Type*} [CommRing R] {p q h : ℕ}
    (s : Finset (StdMinorWord p q h)) (g : StdMinorWord p q h → R)
    (x_max : StdMinorWord p q h) (hx_max : x_max ∈ s)
    (hmax : ∀ x ∈ s, g x ≠ 0 → stdTableauOf p q h x ≤ stdTableauOf p q h x_max) :
    let μ_max := doubleTableauEquivMonomial p q h (stdTableauOf p q h x_max)
    ∃ ε : ℤˣ, (∑ x ∈ s, g x • evalStdMinorWord R p q h x).coeff μ_max =
      g x_max * ((ε : ℤ) : R) := by
  intro μ_max
  let e_max := (standardMonomialEquiv p q h).symm x_max
  obtain ⟨ε, hε⟩ := (coeff_tableau_qHom_unit_and_support_le R e_max.1 e_max.2.1 e_max.2.2).1
  have hmap_max : e_max.1.map ArcElemSeq.norm = x_max.1 :=
    congr_arg Subtype.val ((standardMonomialEquiv p q h).apply_symm_apply x_max)
  rw [hmap_max] at hε; refine ⟨ε, ?_⟩
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single x_max (fun x hx hne ↦ ?_) (fun h ↦ absurd hx_max h)]
  · exact congr_arg (g x_max * ·) hε
  · by_cases hgx : g x = 0
    · rw [hgx, zero_mul]
    · have hlt_max : stdTableauOf p q h x < stdTableauOf p q h x_max :=
        lt_of_le_of_ne (hmax x hx hgx) fun heq ↦ hne (stdTableauOf_injective p q h heq)
      have hcoeff0 : (evalStdMinorWord R p q h x).coeff μ_max = 0 := by
        by_contra hne0
        let ex := (standardMonomialEquiv p q h).symm x
        have hmap_x : ex.1.map ArcElemSeq.norm = x.1 :=
          congr_arg Subtype.val ((standardMonomialEquiv p q h).apply_symm_apply x)
        have hne0' : (qHom R p q h (quotEvalMinorWord R p q h (ex.1.map ArcElemSeq.norm))).coeff
            μ_max ≠ 0 := by rwa [hmap_x]
        have hle := ((coeff_tableau_qHom_unit_and_support_le R ex.1 ex.2.1 ex.2.2).2 μ_max
          (MvPolynomial.mem_support_iff.mpr hne0')).1
        rw [Equiv.symm_apply_apply] at hle; exact not_lt_of_ge hle hlt_max
      rw [hcoeff0, mul_zero]

/-- Over any commutative ring $R$, the images $Q_h^R(J_1 \cdots J_m)$ of standard minor words in
$\mathcal{SM}(\mathcal{J}_h)$ are $R$-linearly independent in $\mathfrak{B}^R$. -/
theorem linearIndependent_qHom_standardMonomials (R : Type*) [CommRing R] (p q h : ℕ) :
    LinearIndependent R (fun x : {js : List (ArcMinorSeq p q) //
      IsStandardMinorWord js ∧ ∀ J ∈ js, J.sz ≤ h} ↦
      qHom R p q h (quotEvalMinorWord R p q h x.1)) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum x₀ hx₀; by_contra hg₀
  let s' := s.filter fun x ↦ g x ≠ 0
  have hs'_ne : s'.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hg₀⟩⟩
  obtain ⟨x_max, hx_max_s', hx_max_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (s'.image (stdTableauOf p q h))
      (hs'_ne.image (stdTableauOf p q h)))
  obtain ⟨ε, hcoeff⟩ := coeff_max_tableau_sum_eq_unit_mul s g x_max
    (Finset.mem_filter.mp hx_max_s').1 fun x hx hgx ↦ hx_max_eq ▸
      Finset.le_max' (s'.image (stdTableauOf p q h)) (stdTableauOf p q h x)
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hgx⟩))
  change (∑ x ∈ s, g x • evalStdMinorWord R p q h x) = 0 at hsum
  have hcoeff0 : (0 : ArcBPoly R p q h).coeff
      (doubleTableauEquivMonomial p q h (stdTableauOf p q h x_max)) = 0 := by simp
  rw [hsum, hcoeff0] at hcoeff
  have h0 : g x_max = 0 := by
    calc g x_max = (g x_max * ((ε : ℤ) : R)) * (((ε⁻¹ : ℤˣ) : ℤ) : R) := by
          rw [mul_assoc, unit_mul_inv_cast_eq_one, mul_one]
      _ = 0 := by rw [← hcoeff, zero_mul]
  exact (Finset.mem_filter.mp hx_max_s').2 h0

/-- Over any commutative ring $R$, the standard monomials in $\mathcal{SM}(\mathcal{J}_h)$ are
$R$-linearly independent in $\mathfrak{R}_h^R$. -/
theorem linearIndependent_quotEvalMinorWord_standardMonomials (R : Type*) [CommRing R]
    (p q h : ℕ) :
    LinearIndependent R (fun x : {js : List (ArcMinorSeq p q) //
      IsStandardMinorWord js ∧ ∀ J ∈ js, J.sz ≤ h} ↦
      quotEvalMinorWord R p q h x.1) :=
  LinearIndependent.of_comp (qHom R p q h).toLinearMap
    (linearIndependent_qHom_standardMonomials R p q h)

end Papers.arxiv_2108_06864
