module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, "Shortened Polarization
   Kernels", arXiv:2110.07351 (v1), https://arxiv.org/abs/2110.07351. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07351.MultiShortening

/-!
# Shortened Kernel Definition, Partial-Distance Bounds, and Optimal Shortening Search

Formalization of `shortening.tex` §II-A (`Definition 2` / `\label{defShort}`) and §III
(`Corollary 1` / `\label{CorD}`, `Algorithm 2` / `\label{find_optimal_shortening}`, and global
optimality `\label{short_max}`):

- **Shortened kernel on a coordinate pattern (`Definition 2` / `\label{defShort}`)**:
  `retainedRowEmb`, `removedRowSet`, `retainedRowNat`,
  `univ_sdiff_removedRowSet_eq_image_retainedRowEmb`, `IsShortenedKernelOn`, and
  `isShortenedKernelOn_shortenPattern`.
- **Partial-distance bounds (`Corollary 1` / `\label{CorD}`)**:
  `partialDist_shortenPattern_ge`, `partialDist_shortenPattern_le_hammingNorm`, and
  `partialDist_shortenPattern_eq_of_notMem_modified`.
- **Error-exponent bounds and optimal shortening search (`Algorithm 2` /
  `\label{find_optimal_shortening}`)**:
  `errorExponentLowerBound`, `errorExponentLowerBound_le_kernelErrorExponent`,
  `partialDistUpperBound`, `errorExponentUpperBound`,
  `kernelErrorExponent_le_errorExponentUpperBound`, `findOptimalShortening`,
  `findOptimalShortening_mem`, and `findOptimalShortening_optimal`.

## Main declarations

- `Papers.arxiv_2110_07351.retainedRowEmb`,
  `Papers.arxiv_2110_07351.removedRowSet`,
  `Papers.arxiv_2110_07351.retainedRowNat`,
  `Papers.arxiv_2110_07351.univ_sdiff_removedRowSet_eq_image_retainedRowEmb`,
  `Papers.arxiv_2110_07351.IsShortenedKernelOn`,
  `Papers.arxiv_2110_07351.isShortenedKernelOn_shortenPattern`.
- `Papers.arxiv_2110_07351.partialDist_shortenPattern_ge`,
  `Papers.arxiv_2110_07351.partialDist_shortenPattern_le_hammingNorm`,
  `Papers.arxiv_2110_07351.partialDist_shortenPattern_eq_of_notMem_modified`.
- `Papers.arxiv_2110_07351.errorExponentLowerBound`,
  `Papers.arxiv_2110_07351.errorExponentLowerBound_le_kernelErrorExponent`,
  `Papers.arxiv_2110_07351.partialDistUpperBound`,
  `Papers.arxiv_2110_07351.errorExponentUpperBound`,
  `Papers.arxiv_2110_07351.kernelErrorExponent_le_errorExponentUpperBound`,
  `Papers.arxiv_2110_07351.findOptimalShortening`,
  `Papers.arxiv_2110_07351.findOptimalShortening_mem`,
  `Papers.arxiv_2110_07351.findOptimalShortening_optimal`.

## Source correspondence

From `shortening.tex` (`arXiv:2110.07351v1`):

- §II-A (`\label{defShort}`, lines 102–109): `retainedRowEmb`, `removedRowSet`,
  `retainedRowNat`, `IsShortenedKernelOn`, `isShortenedKernelOn_shortenPattern`.
- §III-A (`\label{CorD}`, lines 230–238): `partialDist_shortenPattern_ge`,
  `partialDist_shortenPattern_le_hammingNorm`,
  `partialDist_shortenPattern_eq_of_notMem_modified`.
- §III-B (`\label{find_optimal_shortening}`, lines 246–295):
  `errorExponentLowerBound`, `errorExponentLowerBound_le_kernelErrorExponent`,
  `partialDistUpperBound`, `errorExponentUpperBound`,
  `kernelErrorExponent_le_errorExponentUpperBound`, `findOptimalShortening`,
  `findOptimalShortening_mem`, `findOptimalShortening_optimal`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the channel-output index
discrepancy in `shortening.tex` §II-B (Eq. (12)).
-/

public section

open scoped Matrix BigOperators
open Finset Function Matrix

namespace Papers.arxiv_2110_07351

/-! ### Shortened kernel on a coordinate pattern (`Definition 2` / `\label{defShort}`) -/

section Definition2

/-- Canonical order embedding $A^{(t)} : \mathrm{Fin}(l - |\mathcal{P}|) \hookrightarrow_o
\mathrm{Fin}\,l$ mapping row indices of $s_{\mathcal{P}}(K)$ to retained original row indices
of $K$ (`shortening.tex` Definition 2). -/
@[expose] noncomputable def retainedRowEmb {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) :
    Fin (l - P.card) ↪o Fin l :=
  (finOrderIso (by
    rw [Finset.length_sort] : l - P.card = l - (P.sort (· ≤ ·)).length)).toOrderEmbedding.trans
    (retainedRowEmbOfList K (P.sort (· ≤ ·))
      (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P))

/-- Set $\mathcal{R}_{\mathcal{P}}(K) \subseteq [l]$ of original row indices removed when
shortening $K$ on pattern $\mathcal{P}$ (`shortening.tex:109`). -/
@[expose] noncomputable def removedRowSet {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) : Finset (Fin l) :=
  removedRowSetOfList K (P.sort (· ≤ ·))
    (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P)

/-- Phase index $A^{(t)}_i$ for $i < l - |\mathcal{P}|$, defaulting to $l$ for
$l - |\mathcal{P}| \le i$. -/
@[expose] noncomputable def retainedRowNat {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) (i : ℕ) : ℕ :=
  if hi : i < l - P.card then (retainedRowEmb K P ⟨i, hi⟩).1 else l

private lemma finOrderIso_val {m n : ℕ} (h : m = n) (x : Fin m) :
    ((finOrderIso h) x).1 = x.1 := by
  subst h
  rw [orderIso_fin_refl_eq (finOrderIso (rfl : m = m))]
  rfl

private lemma retainedRowNat_eq_rowNatOfList_sort {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l)) (i : ℕ) :
    retainedRowNat K P i =
      rowNatOfList K (P.sort (· ≤ ·))
        (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P) i := by
  have hcard : l - P.card = l - (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  by_cases hi : i < l - P.card
  · have hi' : i < l - (P.sort (· ≤ ·)).length := hcard ▸ hi
    rw [retainedRowNat, dite_eq_left hi, rowNatOfList_def, dite_eq_left hi']
    have hidx : (finOrderIso hcard) ⟨i, hi⟩ = ⟨i, hi'⟩ := Fin.ext (finOrderIso_val hcard ⟨i, hi⟩)
    simp only [retainedRowEmb, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
      Function.comp_apply, hidx]
  · have hi' : ¬ i < l - (P.sort (· ≤ ·)).length := fun h ↦ hi (hcard.symm ▸ h)
    rw [retainedRowNat, dite_eq_right hi, rowNatOfList_def, dite_eq_right hi']

private lemma removedRowList_compl_range {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) :
    (removedRowSetOfList K cols hlen : Set (Fin l)) =
      ((Set.range (retainedRowEmbOfList K cols hlen))ᶜ) := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    ext r
    simp [removedRowSetOfList_nil, retainedRowEmbOfList_nil]
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      let n := l - 1
      have hn_eq : n + 1 = l := by omega
      let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
      let K₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := K.submatrix e₀ e₀
      let j₀ : Fin (n + 1) := e₀.symm c
      let a₀ : Fin (n + 1) := lastNonzeroRowInCol K₀ j₀
      let K₁ : Matrix (Fin n) (Fin n) (ZMod 2) := shortenSingleCoordinate K₀ j₀
      let stepA : Fin n ↪o Fin l := a₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
      let r₀ : Fin l := e₀ a₀
      let rest' : List (Fin n) := pullBackRest c rest
      have hrest_len : rest'.length = rest.length := pullBackRest_length c rest hlen
      have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
      have hrest_t : rest'.length = t := by
        have hlen_t : rest.length = t := Nat.succ.inj ht
        omega
      have ih' := ih K₁ rest' hrest_le hrest_t
      ext r
      have hrem_eq :
          removedRowSetOfList K (c :: rest) hlen =
            insert r₀ ((removedRowSetOfList K₁ rest' hrest_le).image stepA) :=
        removedRowSetOfList_cons K c rest hlen
      have hret_eq :
          (retainedRowEmbOfList K (c :: rest) hlen : Fin (l - (c :: rest).length) → Fin l) =
            stepA ∘ (retainedRowEmbOfList K₁ rest' hrest_le) ∘
              (finOrderIso (by
                change l - (rest.length + 1) = n - rest'.length
                omega)) := by
        ext i
        rw [retainedRowEmbOfList_cons]
        rfl
      rw [hrem_eq, hret_eq, Set.range_comp, Set.range_comp,
        (finOrderIso _).surjective.range_eq, Set.image_univ]
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Set.mem_compl_iff, stepA, RelEmbedding.coe_trans,
        OrderIso.coe_toOrderEmbedding, Function.comp_apply, Fin.succAboveOrderEmb_apply]
      constructor
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · rintro ⟨_, _, heq⟩
          exact Fin.succAbove_ne a₀ _ (e₀.injective heq)
        · have hs_coe : s ∈ (removedRowSetOfList K₁ rest' hrest_le : Set (Fin n)) := hs
          rw [ih', Set.mem_compl_iff] at hs_coe
          rintro ⟨_, ⟨i, rfl⟩, heq⟩
          have h1 := Fin.succAbove_right_injective (e₀.injective heq)
          exact hs_coe ⟨i, h1⟩
      · intro hnot
        by_cases hre : e₀.symm r = a₀
        · exact Or.inl (by dsimp only [r₀]; rw [← hre, e₀.apply_symm_apply])
        · right
          obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hre
          refine ⟨s, ?_, by rw [hs, e₀.apply_symm_apply]⟩
          suffices hs_coe : s ∈ (removedRowSetOfList K₁ rest' hrest_le : Set (Fin n)) from hs_coe
          rw [ih', Set.mem_compl_iff]
          rintro ⟨i, hi⟩
          apply hnot
          refine ⟨s, ⟨i, hi⟩, ?_⟩
          rw [hs, e₀.apply_symm_apply]

/-- The retained rows `Finset.univ.image (retainedRowEmb K P)` and removed rows
`removedRowSet K P` partition `Finset.univ : Finset (Fin l)`. -/
theorem univ_sdiff_removedRowSet_eq_image_retainedRowEmb {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l)) :
    Finset.univ \ removedRowSet K P = Finset.univ.image (retainedRowEmb K P) := by
  ext r
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
  have hset := congrArg (r ∈ ·) (removedRowList_compl_range K (P.sort (· ≤ ·))
    (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P))
  simp only [Finset.mem_coe, Set.mem_compl_iff, Set.mem_range] at hset
  rw [removedRowSet, hset, not_not]
  constructor
  · rintro ⟨i, rfl⟩
    let e := finOrderIso (by rw [Finset.length_sort] : l - P.card = l - (P.sort (· ≤ ·)).length)
    exact ⟨e.symm i, by simp [retainedRowEmb, e]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩

/-- **Definition 2 (`\label{defShort}`, `shortening.tex:102-105`)**: an
$(l - |\mathcal{P}|) \times (l - |\mathcal{P}|)$ kernel $K'$ is a **shortened kernel** of $K$ on
coordinates $\mathcal{P}$ if for every $i \in \mathbb{N}$,
$\mathcal{C}_{K'}^{(i)} = s_{\mathcal{P}}(\mathcal{C}_K^{(A^{(t)}_i)})$. -/
@[expose] def IsShortenedKernelOn {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) (K' : Matrix (Fin (l - P.card)) (Fin (l - P.card)) (ZMod 2)) : Prop :=
  ∀ i : ℕ, kernelCode K' i =
    TauCeti.reindex (TauCeti.shorten (kernelCode K (retainedRowNat K P i))
      ((P : Set (Fin l))ᶜ)) (colSetComplEquiv P)

/-- `shortenPattern K P` satisfies `IsShortenedKernelOn K P` whenever `IsUnit K`. -/
theorem isShortenedKernelOn_shortenPattern {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (P : Finset (Fin l)) :
    IsShortenedKernelOn K P (shortenPattern K P) := by
  rw [IsShortenedKernelOn]
  intro i
  have hlen : (P.sort (· ≤ ·)).length ≤ l := by
    rw [Finset.length_sort]; simpa using Finset.card_le_univ P
  have hnodup : (P.sort (· ≤ ·)).Nodup := Finset.sort_nodup P (· ≤ ·)
  have hsort_set : (P.sort (· ≤ ·)).toFinset = P := Finset.sort_toFinset P (· ≤ ·)
  have hcard : l - P.card = l - (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  rw [shortenPattern_def, reindex_submatrix_finOrderIso hcard,
    kernelCode_shortenByList hK (P.sort (· ≤ ·)) hlen hnodup i,
    retainedRowNat_eq_rowNatOfList_sort K P i, TauCeti.reindex_reindex]
  have hcongr := (reindex_shorten_compl_congr
    (kernelCode K (rowNatOfList K (P.sort (· ≤ ·)) hlen i))
    P (P.sort (· ≤ ·)).toFinset hsort_set.symm
    rfl (by rw [List.toFinset_card_of_nodup hnodup]) hcard).symm
  rw [orderIso_fin_refl_eq (finOrderIso (rfl : l - P.card = l - P.card))] at hcongr
  simpa using hcongr

end Definition2

/-! ### Partial-distance bounds for multi-coordinate shortening (`Corollary 1` / `\label{CorD}`) -/

section Corollary1

private lemma submatrix_finOrderIso_refl {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    M.submatrix (finOrderIso (rfl : m = m)) (finOrderIso (rfl : m = m)) = M := by
  rw [orderIso_fin_refl_eq (finOrderIso (rfl : m = m))]
  rfl

private lemma partialDist_submatrix_finOrderIso {m n : ℕ} (h : m = n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (k : Fin m) :
    partialDist (M.submatrix (finOrderIso h) (finOrderIso h)) k =
      partialDist M ((finOrderIso h) k) := by
  subst h
  rw [submatrix_finOrderIso_refl, orderIso_fin_refl_eq (finOrderIso (rfl : m = m))]
  rfl

private lemma hammingNorm_row_submatrix_finOrderIso {m n : ℕ} (h : m = n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (k : Fin m) :
    hammingNorm ((M.submatrix (finOrderIso h) (finOrderIso h)).row k) =
      hammingNorm (M.row ((finOrderIso h) k)) := by
  subst h
  rw [submatrix_finOrderIso_refl, orderIso_fin_refl_eq (finOrderIso (rfl : m = m))]
  rfl

private lemma hammingNorm_deleteCoord_eq_of_eq_zero {n : ℕ} (j : Fin (n + 1))
    {x : Fin (n + 1) → ZMod 2} (hxj : x j = 0) :
    hammingNorm (fun c : Fin n ↦ x (j.succAbove c)) = hammingNorm x := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun c _ ↦ j.succAbove c)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun y hy ↦ ?_)
  have hy0 : x y ≠ 0 := (Finset.mem_filter.mp hy).2
  have hyj : y ≠ j := fun h ↦ hy0 (h ▸ hxj)
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hyj
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩, rfl⟩

private lemma singleStep_unmodified_row_props {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K)
    (j : Fin (n + 1)) (k : Fin n)
    (hnot : (lastNonzeroRowInCol K j).succAbove k ∉ singleModifiedRows K j) :
    hammingNorm ((shortenSingleCoordinate K j).row k) =
      hammingNorm (K.row ((lastNonzeroRowInCol K j).succAbove k)) ∧
    (hammingNorm (K.row ((lastNonzeroRowInCol K j).succAbove k)) =
      partialDist K ((lastNonzeroRowInCol K j).succAbove k) →
      partialDist (shortenSingleCoordinate K j) k =
        partialDist K ((lastNonzeroRowInCol K j).succAbove k)) := by
  let a := lastNonzeroRowInCol K j
  let b := a.succAbove k
  have hKbj : K b j = 0 := by
    rcases lt_or_ge k.1 a.1 with hlt | hge
    · have hb_eq : b = ⟨k.1, by omega⟩ := by
        ext
        dsimp only [b]
        rw [Fin.succAbove_of_castSucc_lt a k (Fin.lt_def.mpr hlt), Fin.val_castSucc]
      have hba : b < a := Fin.lt_def.mpr (by rw [hb_eq]; exact hlt)
      rw [mem_singleModifiedRows, not_and] at hnot
      have hne1 : K b j ≠ 1 := hnot hba
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (K b j) with h0 | h1
      · exact h0
      · exact absurd h1 hne1
    · have hb_gt : a < b := by
        dsimp only [b]
        rw [Fin.lt_def, Fin.succAbove_of_le_castSucc a k (Fin.le_def.mpr hge), Fin.val_succ]
        omega
      exact lastNonzeroRowInCol_eq_zero_of_gt K j hb_gt
  have hrow_unmod : (shortenSingleRowOp K j).row b = K.row b := by
    have h := row_shortenSingleRowOp K j b
    have hnot_cond : ¬ (b < a ∧ K b j = 1) := fun hc ↦ by rw [hKbj] at hc; exact zero_ne_one hc.2
    rwa [ite_eq_right hnot_cond] at h
  have hnorm_eq : hammingNorm ((shortenSingleCoordinate K j).row k) = hammingNorm (K.row b) := by
    have hrow_del :
        (shortenSingleCoordinate K j).row k = fun c : Fin n ↦ K.row b (j.succAbove c) := by
      ext c
      have h2 := congrFun hrow_unmod (j.succAbove c)
      simp only [Matrix.row_apply, shortenSingleCoordinate_apply] at h2 ⊢
      exact h2
    rw [hrow_del]
    exact hammingNorm_deleteCoord_eq_of_eq_zero j hKbj
  refine ⟨hnorm_eq, fun hwt ↦ ?_⟩
  rcases lt_or_ge k.1 a.1 with hlt | hge
  · have hb_eq : b = ⟨k.1, by omega⟩ := by
      ext
      dsimp only [b]
      rw [Fin.succAbove_of_castSucc_lt a k (Fin.lt_def.mpr hlt), Fin.val_castSucc]
    apply le_antisymm
    · calc partialDist (shortenSingleCoordinate K j) k
        _ ≤ hammingNorm ((shortenSingleCoordinate K j).row k) := partialDist_le_hammingNorm _ k
        _ = hammingNorm (K.row b) := hnorm_eq
        _ = partialDist K b := hwt
    · change partialDist K b ≤ partialDist (shortenSingleCoordinate K j) k
      rw [hb_eq]
      exact partialDist_shortenSingle_ge_of_lt hK j hlt
  · have hb_eq : b = k.succ := by
      ext
      dsimp only [b]
      rw [Fin.succAbove_of_le_castSucc a k (Fin.le_def.mpr hge), Fin.val_succ]
    change partialDist (shortenSingleCoordinate K j) k = partialDist K b
    rw [hb_eq]
    exact partialDist_shortenSingle_eq_of_ge hK j hge

private lemma shortenByList_pd_bounds {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (cols : List (Fin l)) (hlen : cols.length ≤ l) (k : Fin (l - cols.length)) :
    partialDist K (retainedRowEmbOfList K cols hlen k) ≤
      partialDist (shortenByList K cols hlen) k ∧
    (hammingNorm (K.row (retainedRowEmbOfList K cols hlen k)) =
      partialDist K (retainedRowEmbOfList K cols hlen k) →
    retainedRowEmbOfList K cols hlen k ∉ modifiedRowsOfList K cols hlen →
    hammingNorm ((shortenByList K cols hlen).row k) =
      partialDist K (retainedRowEmbOfList K cols hlen k) ∧
    partialDist (shortenByList K cols hlen) k =
      partialDist K (retainedRowEmbOfList K cols hlen k)) := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    refine ⟨?_, fun hwt _ ↦ ⟨?_, ?_⟩⟩
    · simp [shortenByList_nil, retainedRowEmbOfList_nil]
    · simpa [shortenByList_nil, retainedRowEmbOfList_nil] using hwt
    · simp [shortenByList_nil, retainedRowEmbOfList_nil]
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      let n := l - 1
      have hn_eq : n + 1 = l := by omega
      let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
      let K₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := K.submatrix e₀ e₀
      let j₀ : Fin (n + 1) := e₀.symm c
      let a₀ : Fin (n + 1) := lastNonzeroRowInCol K₀ j₀
      let K₁ : Matrix (Fin n) (Fin n) (ZMod 2) := shortenSingleCoordinate K₀ j₀
      let stepA : Fin n ↪o Fin l := a₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
      have hK₀ : IsUnit K₀ := by
        have hdet : IsUnit (K.submatrix e₀.toEquiv e₀.toEquiv).det := by
          rw [Matrix.det_submatrix_equiv_self]
          exact (Matrix.isUnit_iff_isUnit_det _).mp hK
        exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
      have hK₁ : IsUnit K₁ := isUnit_shortenSingleCoordinate hK₀ j₀
      let rest' : List (Fin n) := pullBackRest c rest
      have hrest_len : rest'.length = rest.length := pullBackRest_length c rest hlen
      have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
      have hrest_t : rest'.length = t := by have hlen_t : rest.length = t := Nat.succ.inj ht; omega
      have hdim : l - (c :: rest).length = n - rest'.length := by
        change l - (rest.length + 1) = n - rest'.length; omega
      let e_dim : Fin (l - (c :: rest).length) ≃o Fin (n - rest'.length) := finOrderIso hdim
      let k₁ : Fin (n - rest'.length) := e_dim k
      let r₁ : Fin n := retainedRowEmbOfList K₁ rest' hrest_le k₁
      let r : Fin l := retainedRowEmbOfList K (c :: rest) hlen k
      have hr_eq : r = e₀ (a₀.succAbove r₁) := by
        dsimp only [r]
        rw [retainedRowEmbOfList_cons]
        rfl
      have hstep_norm :
          hammingNorm ((shortenByList K (c :: rest) hlen).row k) =
            hammingNorm ((shortenByList K₁ rest' hrest_le).row k₁) := by
        rw [shortenByList_cons]
        exact hammingNorm_row_submatrix_finOrderIso hdim _ k
      have hstep_pd :
          partialDist (shortenByList K (c :: rest) hlen) k =
            partialDist (shortenByList K₁ rest' hrest_le) k₁ := by
        rw [shortenByList_cons]
        exact partialDist_submatrix_finOrderIso hdim _ k
      obtain ⟨ih_ge, ih_eq⟩ := ih hK₁ rest' hrest_le k₁ hrest_t
      refine ⟨?_, fun hwt hnotmod ↦ ?_⟩
      · have hsingle_le : partialDist K₀ (a₀.succAbove r₁) ≤ partialDist K₁ r₁ := by
          rcases lt_or_ge r₁.1 a₀.1 with hlt | hge
          · have hb_eq : a₀.succAbove r₁ = ⟨r₁.1, by omega⟩ := by
              ext; rw [Fin.succAbove_of_castSucc_lt a₀ r₁ (Fin.lt_def.mpr hlt), Fin.val_castSucc]
            rw [hb_eq]
            exact partialDist_shortenSingle_ge_of_lt hK₀ j₀ hlt
          · have hb_eq : a₀.succAbove r₁ = r₁.succ := by
              ext; rw [Fin.succAbove_of_le_castSucc a₀ r₁ (Fin.le_def.mpr hge), Fin.val_succ]
            rw [hb_eq]
            exact ge_of_eq (partialDist_shortenSingle_eq_of_ge hK₀ j₀ hge)
        calc partialDist K r
          _ = partialDist K (e₀ (a₀.succAbove r₁)) := by rw [hr_eq]
          _ = partialDist K₀ (a₀.succAbove r₁) :=
              (partialDist_submatrix_finOrderIso hn_eq K (a₀.succAbove r₁)).symm
          _ ≤ partialDist K₁ r₁ := hsingle_le
          _ ≤ partialDist (shortenByList K₁ rest' hrest_le) k₁ := ih_ge
          _ = partialDist (shortenByList K (c :: rest) hlen) k := hstep_pd.symm
      · have hmod_decomp :
            modifiedRowsOfList K (c :: rest) hlen =
              (singleModifiedRows K₀ j₀).image e₀ ∪
                (modifiedRowsOfList K₁ rest' hrest_le).image stepA :=
          modifiedRowsOfList_cons K c rest hlen
        have hnot_step0 : a₀.succAbove r₁ ∉ singleModifiedRows K₀ j₀ := by
          intro hmem
          apply hnotmod
          simp only [hmod_decomp, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨a₀.succAbove r₁, hmem, hr_eq.symm⟩
        have hnot_rest : r₁ ∉ modifiedRowsOfList K₁ rest' hrest_le := by
          intro hmem
          apply hnotmod
          simp only [hmod_decomp, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨r₁, hmem, hr_eq.symm⟩
        have hwt_K₀ : hammingNorm (K₀.row (a₀.succAbove r₁)) =
            partialDist K₀ (a₀.succAbove r₁) := by
          rw [hammingNorm_row_submatrix_finOrderIso hn_eq K (a₀.succAbove r₁),
            partialDist_submatrix_finOrderIso hn_eq K (a₀.succAbove r₁), ← hr_eq]
          exact hwt
        obtain ⟨hnorm₁, hpd₁⟩ := singleStep_unmodified_row_props hK₀ j₀ r₁ hnot_step0
        have hpd₁_eq : partialDist K₁ r₁ = partialDist K r := by
          rw [hpd₁ hwt_K₀, partialDist_submatrix_finOrderIso hn_eq K (a₀.succAbove r₁), ← hr_eq]
        have hwt₁ : hammingNorm (K₁.row r₁) = partialDist K₁ r₁ := by
          rw [hnorm₁, hwt_K₀, partialDist_submatrix_finOrderIso hn_eq K (a₀.succAbove r₁), ← hr_eq,
            ← hpd₁_eq]
        obtain ⟨ih_norm, ih_pd⟩ := ih_eq hwt₁ hnot_rest
        exact ⟨hstep_norm.trans (ih_norm.trans hpd₁_eq), hstep_pd.trans (ih_pd.trans hpd₁_eq)⟩

/-- **Corollary 1 (`\label{CorD}`, lower bound)**: for any invertible kernel $K$ and pattern
$\mathcal{P}$, every partial distance of $s_{\mathcal{P}}(K)$ is bounded below by the
corresponding retained-row partial distance of $K$:
$\mathcal{D}_{A^{(t)}_i}(K) \le \mathcal{D}_i(s_{\mathcal{P}}(K))$. -/
theorem partialDist_shortenPattern_ge {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (P : Finset (Fin l)) (k : Fin (l - P.card)) :
    partialDist K (retainedRowEmb K P k) ≤ partialDist (shortenPattern K P) k := by
  have hcard : l - P.card = l - (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  have hlen : (P.sort (· ≤ ·)).length ≤ l := by
    rw [Finset.length_sort]; simpa using Finset.card_le_univ P
  rw [shortenPattern_def, partialDist_submatrix_finOrderIso hcard]
  exact (shortenByList_pd_bounds hK (P.sort (· ≤ ·)) hlen ((finOrderIso hcard) k)).1

/-- **Corollary 1 (`\label{CorD}`, upper bound)**: every partial distance of $s_{\mathcal{P}}(K)$
is bounded above by the Hamming weight of the corresponding row of $s_{\mathcal{P}}(K)$:
$\mathcal{D}_i(s_{\mathcal{P}}(K)) \le \mathrm{wt}(s_{\mathcal{P}}(K)[i])$. -/
theorem partialDist_shortenPattern_le_hammingNorm {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l)) (k : Fin (l - P.card)) :
    partialDist (shortenPattern K P) k ≤ hammingNorm ((shortenPattern K P).row k) :=
  partialDist_le_hammingNorm (shortenPattern K P) k

/-- **Corollary 1 (`\label{CorD}`, exact equality for unmodified rows)**: if $K$ is a reduced
kernel satisfying $\mathrm{wt}(K[i]) = \mathcal{D}_i(K)$ for all $i \in [l]$ and
$A^{(t)}_k \notin \mathcal{X}_{\mathcal{P}}(K)$, then
$\mathcal{D}_k(s_{\mathcal{P}}(K)) = \mathcal{D}_{A^{(t)}_k}(K)$. -/
theorem partialDist_shortenPattern_eq_of_notMem_modified {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (hwt : ∀ r : Fin l, hammingNorm (K.row r) = partialDist K r)
    (P : Finset (Fin l)) (k : Fin (l - P.card))
    (hnotmod : retainedRowEmb K P k ∉ patternModifiedRows K P) :
    partialDist (shortenPattern K P) k = partialDist K (retainedRowEmb K P k) := by
  have hcard : l - P.card = l - (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  have hlen : (P.sort (· ≤ ·)).length ≤ l := by
    rw [Finset.length_sort]; simpa using Finset.card_le_univ P
  let k' := (finOrderIso hcard) k
  have hret_eq : retainedRowEmb K P k = retainedRowEmbOfList K (P.sort (· ≤ ·)) hlen k' := rfl
  have hnot' : retainedRowEmbOfList K (P.sort (· ≤ ·)) hlen k' ∉
      modifiedRowsOfList K (P.sort (· ≤ ·)) hlen := by
    rw [patternModifiedRows_def, hret_eq] at hnotmod
    exact hnotmod
  rw [shortenPattern_def, partialDist_submatrix_finOrderIso hcard, hret_eq]
  exact ((shortenByList_pd_bounds hK (P.sort (· ≤ ·)) hlen k').2 (hwt _) hnot').2

end Corollary1

/-! ### Error-exponent bounds and optimal shortening search (`Algorithm 2` / `\label{short_max}`) -/

section Algorithm2

/-- Lower bound $\widehat{E}(\mathcal{P}) =
\frac{1}{l - |\mathcal{P}|} \sum_{i \in [l] \setminus \mathcal{R}_{\mathcal{P}}(K)}
\log_{l - |\mathcal{P}|} \mathcal{D}_i(K)$ on the error exponent of $s_{\mathcal{P}}(K)$
(`shortening.tex` Algorithm 2, line 5). -/
@[expose] noncomputable def errorExponentLowerBound {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l)) : ℝ :=
  let l' := l - P.card
  (∑ i ∈ Finset.univ \ removedRowSet K P, Real.logb (l' : ℝ) (partialDist K i : ℝ)) /
    (l' : ℝ)

/-- Rewriting `errorExponentLowerBound` as a sum over retained row indices `retainedRowEmb K P`. -/
theorem errorExponentLowerBound_eq_sum_retainedRowEmb {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l)) :
    errorExponentLowerBound K P =
      (∑ k : Fin (l - P.card),
        Real.logb ((l - P.card : ℕ) : ℝ) (partialDist K (retainedRowEmb K P k) : ℝ)) /
        ((l - P.card : ℕ) : ℝ) := by
  simp only [errorExponentLowerBound, univ_sdiff_removedRowSet_eq_image_retainedRowEmb]
  congr 1
  exact Finset.sum_image (fun a _ b _ h ↦ (retainedRowEmb K P).injective h)

/-- Soundness of the lower bound $\widehat{E}(\mathcal{P}) \le E(s_{\mathcal{P}}(K))$ whenever
`IsUnit K` and $2 \le l - |\mathcal{P}|$. -/
theorem errorExponentLowerBound_le_kernelErrorExponent {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (P : Finset (Fin l)) (hl' : 2 ≤ l - P.card) :
    errorExponentLowerBound K P ≤ kernelErrorExponent (shortenPattern K P) := by
  rw [errorExponentLowerBound_eq_sum_retainedRowEmb, kernelErrorExponent_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg _)
  have hb1 : (1 : ℝ) < ((l - P.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < l - P.card)
  have hx0 : (0 : ℝ) < (partialDist K (retainedRowEmb K P k) : ℝ) := by
    exact_mod_cast (by have := one_le_partialDist_of_isUnit hK (retainedRowEmb K P k); omega :
      0 < partialDist K (retainedRowEmb K P k))
  have hxy : (partialDist K (retainedRowEmb K P k) : ℝ) ≤
      (partialDist (shortenPattern K P) k : ℝ) := by
    exact_mod_cast partialDist_shortenPattern_ge hK P k
  exact (Real.logb_le_logb hb1 hx0 (lt_of_lt_of_le hx0 hxy)).mpr hxy

/-- Piecewise partial-distance upper bound $\bar{\mathcal{D}}_i$ from Corollary 1
(`shortening.tex` Algorithm 2, line 10): $\mathrm{wt}(s_{\mathcal{P}}(K')[i])$ when
$A^{(t)}_i \in \mathcal{X}_{\mathcal{P}}(K')$, and $\mathcal{D}_{A^{(t)}_i}(K)$ otherwise. -/
@[expose] noncomputable def partialDistUpperBound {l : ℕ}
    (K K' : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l))
    (k : Fin (l - P.card)) : ℕ :=
  if retainedRowEmb K' P k ∈ patternModifiedRows K' P then
    hammingNorm ((shortenPattern K' P).row k)
  else
    partialDist K (retainedRowEmb K' P k)

/-- Upper bound $\bar{E}(\mathcal{P}) =
\frac{1}{l - |\mathcal{P}|} \sum_{i=0}^{l - |\mathcal{P}| - 1}
\log_{l - |\mathcal{P}|} \bar{\mathcal{D}}_i$
on the error exponent of $s_{\mathcal{P}}(K)$ (`shortening.tex` Algorithm 2, line 11). -/
@[expose] noncomputable def errorExponentUpperBound {l : ℕ}
    (K K' : Matrix (Fin l) (Fin l) (ZMod 2)) (P : Finset (Fin l)) : ℝ :=
  let l' := l - P.card
  (∑ k : Fin (l - P.card),
    Real.logb (l' : ℝ) (partialDistUpperBound K K' P k : ℝ)) / (l' : ℝ)

private lemma isUnit_upperUnitriangular_mul {l : ℕ}
    {U K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hU : IsUpperUnitriangular U) (hK : IsUnit K) :
    IsUnit (U * K) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit]
  have hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (U * K).row) := by
    intro v _
    have hv0 : v ∈ kernelCode (U * K) 0 := by
      rw [kernelCode_upperUnitriangular_mul hU K 0, kernelCode_zero_of_isUnit hK]
      trivial
    rw [kernelCode_def] at hv0
    refine Submodule.span_mono ?_ hv0
    rintro _ ⟨r, _, rfl⟩
    exact ⟨r, rfl⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan
    (by simp [Module.finrank_fintype_fun_eq_card])

private lemma kernelErrorExponent_shortenPattern_upperUnitriangular_mul {l : ℕ}
    {U K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hU : IsUpperUnitriangular U) (hK : IsUnit K) (P : Finset (Fin l)) :
    kernelErrorExponent (shortenPattern (U * K) P) =
      kernelErrorExponent (shortenPattern K P) := by
  have hUK : IsUnit (U * K) := isUnit_upperUnitriangular_mul hU hK
  have hlen : (P.sort (· ≤ ·)).length ≤ l := by
    rw [Finset.length_sort]; simpa using Finset.card_le_univ P
  have hnodup : (P.sort (· ≤ ·)).Nodup := Finset.sort_nodup P (· ≤ ·)
  have hcard : l - P.card = l - (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]
  have hret_eq : retainedRowEmb (U * K) P = retainedRowEmb K P := by
    ext k
    have h1 : retainedRowEmbOfList (U * K) (P.sort (· ≤ ·)) hlen ((finOrderIso hcard) k) =
        retainedRowEmbOfList K (P.sort (· ≤ ·)) hlen ((finOrderIso hcard) k) := by
      have hfun := strictMono_fin_eq_of_range_eq
        (retainedRowEmbOfList (U * K) (P.sort (· ≤ ·)) hlen).strictMono
        (retainedRowEmbOfList K (P.sort (· ≤ ·)) hlen).strictMono
        (by
          ext r
          rw [mem_range_retainedRowEmbOfList_iff hUK _ hlen hnodup r,
            mem_range_retainedRowEmbOfList_iff hK _ hlen hnodup r,
            kernelCode_upperUnitriangular_mul hU K (r.1 + 1),
            kernelCode_upperUnitriangular_mul hU K r.1])
      exact congrFun hfun _
    simp only [retainedRowEmb, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
      Function.comp_apply]
    exact congrArg Fin.val h1
  have hcode_eq : ∀ i : ℕ,
      kernelCode (shortenPattern (U * K) P) i = kernelCode (shortenPattern K P) i := by
    intro i
    rw [isShortenedKernelOn_shortenPattern hUK P i, isShortenedKernelOn_shortenPattern hK P i]
    have hnat : retainedRowNat (U * K) P i = retainedRowNat K P i := by
      simp only [retainedRowNat, hret_eq]
    rw [hnat, kernelCode_upperUnitriangular_mul hU K]
  simp only [kernelErrorExponent_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  have hs1 := isUnit_shortenPattern hUK P
  have hs2 := isUnit_shortenPattern hK P
  have hpd_sInf : ∀ (M : Matrix (Fin (l - P.card)) (Fin (l - P.card)) (ZMod 2)),
      IsUnit M →
      partialDist M k =
        sInf {d : ℕ | ∃ x ∈ kernelCode M k.1, x ∉ kernelCode M (k.1 + 1) ∧ hammingNorm x = d} := by
    intro M hM
    apply le_antisymm
    · refine le_csInf ?_ ?_
      · refine ⟨hammingNorm (M.row k), M.row k, row_mem_kernelCode M le_rfl, ?_, rfl⟩
        intro hmem
        have hle := partialDist_le M k hmem
        rw [hammingDist_self] at hle
        have h1 := one_le_partialDist_of_isUnit hM k
        omega
      · rintro d ⟨x, hxk, hxnot, rfl⟩
        rw [kernelCode_eq_sup_succ M k.2, Submodule.mem_sup] at hxk
        rcases hxk with ⟨u, hu, c, hc, rfl⟩
        rw [Submodule.mem_span_singleton] at hu
        rcases hu with ⟨a, rfl⟩
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
        · rw [zero_smul, zero_add] at hxnot
          exact absurd hc hxnot
        · rw [one_smul]
          have hsub : M.row k + c = M.row k - c := by
            ext j
            simp only [Pi.add_apply, Pi.sub_apply]
            have h2 : c j + c j = 0 := CharTwo.add_self_eq_zero (c j)
            calc M.row k j + c j = M.row k j + c j - (c j + c j) := by rw [h2, sub_zero]
              _ = M.row k j - c j := by ring
          rw [hsub]
          have hd : hammingNorm (M.row k - c) = hammingDist (M.row k) c := by
            simp [hammingDist, hammingNorm, sub_eq_zero]; rfl
          rw [hd]
          exact partialDist_le M k hc
    · obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq M k
      rw [← hceq]
      refine Nat.sInf_le ⟨M.row k - c, ?_, ?_, ?_⟩
      · exact Submodule.sub_mem _ (row_mem_kernelCode M le_rfl)
          (kernelCode_antitone M (Nat.le_succ _) hc)
      · intro hmem
        have hrow : M.row k = M.row k - c + c := (sub_add_cancel (M.row k) c).symm
        have hrow_mem : M.row k ∈ kernelCode M (k.1 + 1) := hrow ▸ Submodule.add_mem _ hmem hc
        have hle := partialDist_le M k hrow_mem
        rw [hammingDist_self] at hle
        have h1 := one_le_partialDist_of_isUnit hM k
        omega
      · simp [hammingDist, hammingNorm, sub_eq_zero]; rfl
  rw [hpd_sInf _ hs1, hpd_sInf _ hs2, hcode_eq k.1, hcode_eq (k.1 + 1)]

/-- Soundness of the upper bound $E(s_{\mathcal{P}}(K)) \le \bar{E}(\mathcal{P})$ for any
reduced kernel $K' = U K$ with $\mathrm{wt}(K'[i]) = \mathcal{D}_i(K)$ (`shortening.tex`
Algorithm 2, lines 10–13). -/
theorem kernelErrorExponent_le_errorExponentUpperBound {l : ℕ}
    {K K' : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (P : Finset (Fin l)) (hl' : 2 ≤ l - P.card)
    (hred : ∃ U : Matrix (Fin l) (Fin l) (ZMod 2),
      IsUpperUnitriangular U ∧ K' = U * K ∧
        ∀ r : Fin l, hammingNorm (K'.row r) = partialDist K r) :
    kernelErrorExponent (shortenPattern K P) ≤ errorExponentUpperBound K K' P := by
  obtain ⟨U, hU, rfl, hwt⟩ := hred
  have hUK : IsUnit (U * K) := isUnit_upperUnitriangular_mul hU hK
  have hwt' : ∀ r : Fin l, hammingNorm ((U * K).row r) = partialDist (U * K) r := by
    intro r
    rw [hwt r, partialDist_upperUnitriangular_mul hU K r]
  rw [← kernelErrorExponent_shortenPattern_upperUnitriangular_mul hU hK P,
    kernelErrorExponent_def, errorExponentUpperBound]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg _)
  have hb1 : (1 : ℝ) < ((l - P.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < l - P.card)
  have hx0 : (0 : ℝ) < (partialDist (shortenPattern (U * K) P) k : ℝ) := by
    exact_mod_cast (by
      have := one_le_partialDist_of_isUnit (isUnit_shortenPattern hUK P) k; omega :
      0 < partialDist (shortenPattern (U * K) P) k)
  have hxy : (partialDist (shortenPattern (U * K) P) k : ℝ) ≤
      (partialDistUpperBound K (U * K) P k : ℝ) := by
    exact_mod_cast show partialDist (shortenPattern (U * K) P) k ≤
        partialDistUpperBound K (U * K) P k by
      simp only [partialDistUpperBound]
      split_ifs with hmod
      · exact partialDist_shortenPattern_le_hammingNorm (U * K) P k
      · rw [partialDist_shortenPattern_eq_of_notMem_modified hUK hwt' P k hmod,
          partialDist_upperUnitriangular_mul hU K]
  exact (Real.logb_le_logb hb1 hx0 (lt_of_lt_of_le hx0 hxy)).mpr hxy

/-- **Algorithm 2 (`\label{find_optimal_shortening}`, `shortening.tex:255-295`)**: search for a
size-$t$ shortening pattern $\mathcal{P}^{\star} \in \mathcal{B}(l, t)$ maximizing the shortened
kernel error exponent $E(s_{\mathcal{P}}(K))$ using an upper-unitriangular reduced kernel $K'$, a
first pass computing lower bounds $\widehat{E}(\mathcal{P})$, and a second pass pruning
candidates with $\bar{E}(\mathcal{P}) < E^{\star}$. -/
@[expose] noncomputable def findOptimalShortening {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (t : ℕ) : Finset (Fin l) :=
  let U := Classical.choose (exists_reducedKernel K)
  let K' := U * K
  let candidates := (Finset.powersetCard t (Finset.univ : Finset (Fin l))).toList
  match candidates with
  | [] => ∅
  | P₀ :: rest =>
    let stepLB (acc : ℝ × Finset (Fin l)) (P : Finset (Fin l)) : ℝ × Finset (Fin l) :=
      let eHat := errorExponentLowerBound K' P
      if acc.1 < eHat then (eHat, P) else acc
    let lbRes := rest.foldl stepLB (errorExponentLowerBound K' P₀, P₀)
    let P_lb := lbRes.2
    let stepUB (acc : ℝ × Finset (Fin l)) (P : Finset (Fin l)) : ℝ × Finset (Fin l) :=
      if errorExponentUpperBound K K' P < acc.1 then
        acc
      else
        let e := kernelErrorExponent (shortenPattern K' P)
        if acc.1 < e then (e, P) else acc
    let ubRes := candidates.foldl stepUB (kernelErrorExponent (shortenPattern K' P_lb), P_lb)
    ubRes.2

/-- `findOptimalShortening K t` always returns a valid size-$t$ pattern in $\mathcal{B}(l, t)$
whenever $t \le l$. -/
theorem findOptimalShortening_mem {l : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) {t : ℕ} (ht : t ≤ l) :
    findOptimalShortening K t ∈ Finset.powersetCard t (Finset.univ : Finset (Fin l)) := by
  let U := Classical.choose (exists_reducedKernel K)
  let K' := U * K
  let S := Finset.powersetCard t (Finset.univ : Finset (Fin l))
  have hne : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using ht)
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hcons : ∃ P₀ rest, S.toList = P₀ :: rest := by
    cases hlist : S.toList with
    | nil =>
      have : Q₀ ∈ S.toList := Finset.mem_toList.mpr hQ₀
      rw [hlist] at this
      simp at this
    | cons P₀ rest => exact ⟨P₀, rest, rfl⟩
  obtain ⟨P₀, rest, hlist⟩ := hcons
  have hP₀_mem : P₀ ∈ S := Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)
  have hrest_sub : ∀ P ∈ rest, P ∈ S := fun P hP ↦
    Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_of_mem _ hP)
  let stepLB (acc : ℝ × Finset (Fin l)) (P : Finset (Fin l)) : ℝ × Finset (Fin l) :=
    let eHat := errorExponentLowerBound K' P
    if acc.1 < eHat then (eHat, P) else acc
  have hlb_mem : ∀ (xs : List (Finset (Fin l))) (init : ℝ × Finset (Fin l)),
      init.2 ∈ S → (∀ P ∈ xs, P ∈ S) → (xs.foldl stepLB init).2 ∈ S := by
    intro xs
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
      intro init hinit hxs
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun P hP ↦ hxs P (List.mem_cons_of_mem _ hP))
      dsimp only [stepLB]
      split_ifs
      · exact hxs x List.mem_cons_self
      · exact hinit
  let stepUB (acc : ℝ × Finset (Fin l)) (P : Finset (Fin l)) : ℝ × Finset (Fin l) :=
    if errorExponentUpperBound K K' P < acc.1 then
      acc
    else
      let e := kernelErrorExponent (shortenPattern K' P)
      if acc.1 < e then (e, P) else acc
  have hub_mem : ∀ (xs : List (Finset (Fin l))) (init : ℝ × Finset (Fin l)),
      init.2 ∈ S → (∀ P ∈ xs, P ∈ S) → (xs.foldl stepUB init).2 ∈ S := by
    intro xs
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
      intro init hinit hxs
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun P hP ↦ hxs P (List.mem_cons_of_mem _ hP))
      dsimp only [stepUB]
      split_ifs
      · exact hinit
      · exact hxs x List.mem_cons_self
      · exact hinit
  let P_lb := (rest.foldl stepLB (errorExponentLowerBound K' P₀, P₀)).2
  have hP_lb_mem : P_lb ∈ S := hlb_mem rest _ hP₀_mem hrest_sub
  have hopt_eq : findOptimalShortening K t =
      ((P₀ :: rest).foldl stepUB (kernelErrorExponent (shortenPattern K' P_lb), P_lb)).2 := by
    rw [findOptimalShortening]
    change (match S.toList with
      | [] => ∅
      | Q :: qs =>
        let q_lb := (qs.foldl stepLB (errorExponentLowerBound K' Q, Q)).2
        (S.toList.foldl stepUB (kernelErrorExponent (shortenPattern K' q_lb), q_lb)).2) = _
    rw [hlist]
  rw [hopt_eq]
  refine hub_mem (P₀ :: rest) _ hP_lb_mem ?_
  intro P hP
  rw [← hlist] at hP
  exact Finset.mem_toList.mp hP

/-- **Global Optimality of Algorithm 2 (`\label{short_max}`, Eq. (17), `shortening.tex:248-295`)**:
for any invertible kernel $K$ and shortening size $t$ with $t + 2 \le l$, the pattern
$\mathcal{P}^{\star} = \texttt{findOptimalShortening}(K, t)$ achieves the global maximum
shortened error exponent over all size-$t$ coordinate subsets $\mathcal{P} \in \mathcal{B}(l, t)$:
$$E(s_{\mathcal{P}}(K)) \le E(s_{\mathcal{P}^{\star}}(K)).$$ -/
theorem findOptimalShortening_optimal {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    {t : ℕ} (htl : t + 2 ≤ l)
    {P : Finset (Fin l)} (hP : P ∈ Finset.powersetCard t (Finset.univ : Finset (Fin l))) :
    kernelErrorExponent (shortenPattern K P) ≤
      kernelErrorExponent (shortenPattern K (findOptimalShortening K t)) := by
  let U := Classical.choose (exists_reducedKernel K)
  have hU : IsUpperUnitriangular U := (Classical.choose_spec (exists_reducedKernel K)).1
  have hwt : ∀ r : Fin l, hammingNorm ((U * K).row r) = partialDist K r :=
    (Classical.choose_spec (exists_reducedKernel K)).2
  let K' := U * K
  let S := Finset.powersetCard t (Finset.univ : Finset (Fin l))
  have hne : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using (by omega : t ≤ l))
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hcons : ∃ P₀ rest, S.toList = P₀ :: rest := by
    cases hlist : S.toList with
    | nil =>
      have : Q₀ ∈ S.toList := Finset.mem_toList.mpr hQ₀
      rw [hlist] at this
      simp at this
    | cons P₀ rest => exact ⟨P₀, rest, rfl⟩
  obtain ⟨P₀, rest, hlist⟩ := hcons
  have hP₀_mem : P₀ ∈ S := Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)
  have hrest_sub : ∀ Q ∈ rest, Q ∈ S := fun Q hQ ↦
    Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_of_mem _ hQ)
  let stepLB (acc : ℝ × Finset (Fin l)) (Q : Finset (Fin l)) : ℝ × Finset (Fin l) :=
    let eHat := errorExponentLowerBound K' Q
    if acc.1 < eHat then (eHat, Q) else acc
  have hlb_mem : ∀ (xs : List (Finset (Fin l))) (init : ℝ × Finset (Fin l)),
      init.2 ∈ S → (∀ Q ∈ xs, Q ∈ S) → (xs.foldl stepLB init).2 ∈ S := by
    intro xs
    induction xs with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
      intro init hinit hxs
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun Q hQ ↦ hxs Q (List.mem_cons_of_mem _ hQ))
      dsimp only [stepLB]
      split_ifs
      · exact hxs x List.mem_cons_self
      · exact hinit
  let P_lb := (rest.foldl stepLB (errorExponentLowerBound K' P₀, P₀)).2
  have hP_lb_mem : P_lb ∈ S := hlb_mem rest _ hP₀_mem hrest_sub
  let stepUB (acc : ℝ × Finset (Fin l)) (Q : Finset (Fin l)) : ℝ × Finset (Fin l) :=
    if errorExponentUpperBound K K' Q < acc.1 then
      acc
    else
      let e := kernelErrorExponent (shortenPattern K' Q)
      if acc.1 < e then (e, Q) else acc
  have hub_inv : ∀ (xs : List (Finset (Fin l))) (init : ℝ × Finset (Fin l)),
      init.2 ∈ S →
      init.1 = kernelErrorExponent (shortenPattern K' init.2) →
      (∀ Q ∈ xs, Q ∈ S) →
      let res := xs.foldl stepUB init
      res.2 ∈ S ∧
      res.1 = kernelErrorExponent (shortenPattern K' res.2) ∧
      kernelErrorExponent (shortenPattern K' init.2) ≤
        kernelErrorExponent (shortenPattern K' res.2) ∧
      ∀ Q ∈ xs, kernelErrorExponent (shortenPattern K' Q) ≤
        kernelErrorExponent (shortenPattern K' res.2) := by
    intro xs
    induction xs with
    | nil =>
      intro init hinit heq _
      exact ⟨hinit, heq, le_rfl, fun _ hQ ↦ absurd hQ (List.not_mem_nil)⟩
    | cons x xs ih =>
      intro init hinit heq hxs
      simp only [List.foldl_cons]
      have hx_mem : x ∈ S := hxs x List.mem_cons_self
      have hx_card : x.card = t := (Finset.mem_powersetCard.mp hx_mem).2
      have hstep_props :
          (stepUB init x).2 ∈ S ∧
          (stepUB init x).1 = kernelErrorExponent (shortenPattern K' (stepUB init x).2) ∧
          kernelErrorExponent (shortenPattern K' init.2) ≤
            kernelErrorExponent (shortenPattern K' (stepUB init x).2) ∧
          kernelErrorExponent (shortenPattern K' x) ≤
            kernelErrorExponent (shortenPattern K' (stepUB init x).2) := by
        by_cases hprune : errorExponentUpperBound K K' x < init.1
        · have hstep : stepUB init x = init := by
            dsimp only [stepUB]
            exact ite_eq_left hprune
          rw [hstep]
          refine ⟨hinit, heq, le_rfl, ?_⟩
          have hub_x : kernelErrorExponent (shortenPattern K' x) ≤
              errorExponentUpperBound K K' x := by
            rw [kernelErrorExponent_shortenPattern_upperUnitriangular_mul hU hK x]
            exact kernelErrorExponent_le_errorExponentUpperBound hK x (by omega)
              ⟨U, hU, rfl, hwt⟩
          linarith
        · by_cases hgt : init.1 < kernelErrorExponent (shortenPattern K' x)
          · have hstep : stepUB init x = (kernelErrorExponent (shortenPattern K' x), x) := by
              dsimp only [stepUB]
              rw [ite_eq_right hprune]
              exact ite_eq_left hgt
            rw [hstep]
            exact ⟨hx_mem, rfl, le_of_lt (heq ▸ hgt), le_rfl⟩
          · have hstep : stepUB init x = init := by
              dsimp only [stepUB]
              rw [ite_eq_right hprune]
              exact ite_eq_right hgt
            rw [hstep]
            refine ⟨hinit, heq, le_rfl, ?_⟩
            push Not at hgt
            exact heq ▸ hgt
      obtain ⟨h1_mem, h1_eq, h1_init, h1_x⟩ := hstep_props
      obtain ⟨h2_mem, h2_eq, h2_step, h2_xs⟩ :=
        ih (stepUB init x) h1_mem h1_eq (fun Q hQ ↦ hxs Q (List.mem_cons_of_mem _ hQ))
      refine ⟨h2_mem, h2_eq, h1_init.trans h2_step, fun Q hQ ↦ ?_⟩
      rcases List.mem_cons.mp hQ with rfl | hQ_xs
      · exact h1_x.trans h2_step
      · exact h2_xs Q hQ_xs
  have hopt_eq : findOptimalShortening K t =
      ((P₀ :: rest).foldl stepUB (kernelErrorExponent (shortenPattern K' P_lb), P_lb)).2 := by
    rw [findOptimalShortening]
    change (match S.toList with
      | [] => ∅
      | Q :: qs =>
        let q_lb := (qs.foldl stepLB (errorExponentLowerBound K' Q, Q)).2
        (S.toList.foldl stepUB (kernelErrorExponent (shortenPattern K' q_lb), q_lb)).2) = _
    rw [hlist]
  have hP_in_list : P ∈ P₀ :: rest := by
    rw [← hlist]
    exact Finset.mem_toList.mpr hP
  have hS_in_list : ∀ Q ∈ P₀ :: rest, Q ∈ S := fun Q hQ ↦ by
    rw [← hlist] at hQ
    exact Finset.mem_toList.mp hQ
  obtain ⟨_, _, _, hmax⟩ := hub_inv (P₀ :: rest)
    (kernelErrorExponent (shortenPattern K' P_lb), P_lb) hP_lb_mem rfl hS_in_list
  rw [← kernelErrorExponent_shortenPattern_upperUnitriangular_mul hU hK P,
    ← kernelErrorExponent_shortenPattern_upperUnitriangular_mul hU hK (findOptimalShortening K t),
    hopt_eq]
  exact hmax P hP_in_list

end Algorithm2

end Papers.arxiv_2110_07351
