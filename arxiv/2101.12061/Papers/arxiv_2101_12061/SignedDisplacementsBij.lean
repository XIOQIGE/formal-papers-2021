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

public import Papers.arxiv_2101_12061.SignedDisplacementsDefs

/-!
# Partial Sums of Signed Displacements and Avoidance of $R_4$: Decomposition and Bijection

Formalization of the second half of Section 5 (`\label{chap:av10}`) of Yap, Wehlau, and Zaguia,
*Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under
standard Lean axioms:

- **Computable sum-cut decomposition**: `sumCuts`, `splitAtSumCut`, `splitLeftSumIndec`, and
  `splitRightSumIndec`, extracting the unique left/right sum-indecomposable factorizations.
- **Subsection 5.2 (Theorem 5.4 `\label{thm:av10-bn}` and Corollary 5.5 `\label{cor:av10-bn}`)**:
  right sum-indecomposable factor decomposition (`right_factor_of_conforming`,
  `conformingSet_decomp_iff`), and exact enumeration matching `Av_n(R_4)`
  (`card_conformingSet_le_three`, `card_conformingSet_rec`,
  `card_conformingSet_eq_card_avoids_popR4`).
- **Subsection 5.3 (Theorem 5.6 erratum and sharp repaired bijection)**: explicit counterexamples
  to the literal piecewise definition (`erratum_thm5_6_literal`, `not_literal_thm5_6`,
  `not_wellDefined_literal_thm5_6_clause`), and the sharp repaired recursive bijections
  `r4ToConformingEquiv` and `r4ToConformingEquivAll`.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### 1. Computable sum-cut splitting -/

/-- The finset of all nontrivial direct-sum cuts `0 < k < π.size` of `π`. -/
def sumCuts (π : PatternPerm) : Finset ℕ :=
  (Finset.Ioo 0 π.size).filter fun k ↦ ∀ i : Fin π.size, i.val < k → (π.perm i).val < k

theorem sumCuts_def (π : PatternPerm) :
    sumCuts π =
      (Finset.Ioo 0 π.size).filter fun k ↦ ∀ i : Fin π.size, i.val < k → (π.perm i).val < k := by
  rfl

@[simp, grind =]
theorem mem_sumCuts {π : PatternPerm} {k : ℕ} :
    k ∈ sumCuts π ↔ 0 < k ∧ k < π.size ∧ ∀ i : Fin π.size, i.val < k → (π.perm i).val < k := by
  simp [sumCuts, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

theorem isSumDecomposable_iff_sumCuts_nonempty (π : PatternPerm) :
    π.IsSumReducible ↔ (sumCuts π).Nonempty := by
  rw [isSumReducible_iff_exists_cut]
  simp only [Finset.Nonempty, mem_sumCuts]

private lemma image_prefix_eq_of_sumCut {π : PatternPerm} {k : ℕ} (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) :
    (Finset.Icc (⟨0, π.size_pos⟩ : Fin π.size) ⟨k - 1, by omega⟩).image π.perm =
      Finset.Icc ⟨0, π.size_pos⟩ ⟨k - 1, by omega⟩ := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
    (by rw [Finset.card_image_of_injective _ π.perm.injective])
  rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
  simp only [Finset.mem_Icc, Fin.le_def] at hi ⊢
  have := hcut i (by omega); omega

private lemma ge_of_sumCut {π : PatternPerm} {k : ℕ} (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k)
    (j : Fin π.size) (hj : k ≤ j.val) : k ≤ (π.perm j).val := by
  by_contra hlt
  have hmem : π.perm j ∈ Finset.Icc (⟨0, π.size_pos⟩ : Fin π.size) ⟨k - 1, by omega⟩ := by
    simp only [Finset.mem_Icc, Fin.le_def]; omega
  rw [← image_prefix_eq_of_sumCut hk0 hkn hcut] at hmem
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hij⟩
  have hij' : i = j := π.perm.injective hij
  subst hij'
  simp only [Finset.mem_Icc, Fin.le_def] at hi
  omega

/-- Computable decomposition of `π` at a prefix sum-cut `0 < k < π.size` into `(α, β)` with
`α.size = k`, `β.size = π.size - k`, and `π = α ⊕ β`. -/
def splitAtSumCut (π : PatternPerm) (k : ℕ) (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) : PatternPerm × PatternPerm :=
  have hge := ge_of_sumCut hk0 hkn hcut
  have hsymm_lt : ∀ v : Fin k, (π.perm.symm ⟨v.val, lt_trans v.isLt hkn⟩).val < k := by
    intro v; by_contra hge_v
    let u : Fin π.size := π.perm.symm ⟨v.val, lt_trans v.isLt hkn⟩
    have h1 : k ≤ (π.perm u).val := hge u (Nat.le_of_not_lt hge_v)
    have h2 : (π.perm u).val = v.val := congrArg Fin.val (π.perm.apply_symm_apply _)
    have hv : v.val < k := v.isLt; omega
  have hsymm_ge : ∀ w : Fin (π.size - k), k ≤ (π.perm.symm ⟨k + w.val, by omega⟩).val := by
    intro w; by_contra hlt_w
    let u : Fin π.size := π.perm.symm ⟨k + w.val, by omega⟩
    have h1 : (π.perm u).val < k := hcut u (Nat.lt_of_not_ge hlt_w)
    have h2 : (π.perm u).val = k + w.val := congrArg Fin.val (π.perm.apply_symm_apply _)
    omega
  let pL : Equiv.Perm (Fin k) :=
    { toFun i := ⟨(π.perm ⟨i.val, lt_trans i.isLt hkn⟩).val, hcut _ i.isLt⟩
      invFun v := ⟨(π.perm.symm ⟨v.val, lt_trans v.isLt hkn⟩).val, hsymm_lt v⟩
      left_inv i := Fin.ext (by simp)
      right_inv v := Fin.ext (by simp) }
  let pR : Equiv.Perm (Fin (π.size - k)) :=
    { toFun j := ⟨(π.perm ⟨k + j.val, by omega⟩).val - k, by
        have := (π.perm ⟨k + j.val, by omega⟩).isLt; omega⟩
      invFun w := ⟨(π.perm.symm ⟨k + w.val, by omega⟩).val - k, by
        have := (π.perm.symm ⟨k + w.val, by omega⟩).isLt; omega⟩
      left_inv j := Fin.ext <| by
        have h1 : k + ((π.perm ⟨k + j.val, by omega⟩).val - k) =
            (π.perm ⟨k + j.val, by omega⟩).val := by
          have := hge ⟨k + j.val, by omega⟩ (by simp only; omega); omega
        simp only [Fin.val_mk, h1, Fin.eta, Equiv.symm_apply_apply]; omega
      right_inv w := Fin.ext <| by
        have h1 : k + ((π.perm.symm ⟨k + w.val, by omega⟩).val - k) =
            (π.perm.symm ⟨k + w.val, by omega⟩).val := by
          have := hsymm_ge w; omega
        simp only [Fin.val_mk, h1, Fin.eta, Equiv.apply_symm_apply]; omega }
  (ofPerm hk0 pL, ofPerm (by omega) pR)

theorem fst_size_splitAtSumCut (π : PatternPerm) (k : ℕ) (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) :
    (splitAtSumCut π k hk0 hkn hcut).1.size = k := by
  dsimp [splitAtSumCut]

theorem snd_size_splitAtSumCut (π : PatternPerm) (k : ℕ) (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) :
    (splitAtSumCut π k hk0 hkn hcut).2.size = π.size - k := by
  dsimp [splitAtSumCut]

private lemma fst_perm_splitAtSumCut (π : PatternPerm) (k : ℕ) (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k)
    (i : ℕ) (hi : i < (splitAtSumCut π k hk0 hkn hcut).1.size) :
    ((splitAtSumCut π k hk0 hkn hcut).1.perm ⟨i, hi⟩).val =
      (π.perm ⟨i, by rw [fst_size_splitAtSumCut] at hi; omega⟩).val := by
  simp [splitAtSumCut]; rfl

private lemma snd_perm_splitAtSumCut (π : PatternPerm) (k : ℕ) (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k)
    (j : ℕ) (hj : j < (splitAtSumCut π k hk0 hkn hcut).2.size) :
    ((splitAtSumCut π k hk0 hkn hcut).2.perm ⟨j, hj⟩).val =
      (π.perm ⟨k + j, by rw [snd_size_splitAtSumCut] at hj; omega⟩).val - k := by
  simp [splitAtSumCut]; rfl

theorem directSum_splitAtSumCut (π : PatternPerm) (k : ℕ) (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) :
    (splitAtSumCut π k hk0 hkn hcut).1.directSum (splitAtSumCut π k hk0 hkn hcut).2 = π := by
  have hge := ge_of_sumCut hk0 hkn hcut
  have hfst := fst_size_splitAtSumCut π k hk0 hkn hcut
  have hsnd := snd_size_splitAtSumCut π k hk0 hkn hcut
  have hsz : ((splitAtSumCut π k hk0 hkn hcut).1.directSum
      (splitAtSumCut π k hk0 hkn hcut).2).size = π.size := by
    rw [size_directSum, hfst, hsnd]; omega
  refine eq_of_size_eq hsz fun x ↦ ?_
  rw [val_perm_directSum]
  by_cases hx : x.val < (splitAtSumCut π k hk0 hkn hcut).1.size
  · rw [dite_eq_left_of_eq_true (eq_true hx), fst_perm_splitAtSumCut]
    exact congrArg (fun z : Fin π.size ↦ (π.perm z).val) (Fin.ext rfl)
  · have hx_ge_k : k ≤ x.val := by
      have h1 : (splitAtSumCut π k hk0 hkn hcut).1.size ≤ x.val := Nat.le_of_not_lt hx
      omega
    have hx_ge : k ≤ (π.perm (x.cast hsz)).val :=
      hge (x.cast hsz) (by rw [Fin.val_cast]; exact hx_ge_k)
    have hidx : x.val - (splitAtSumCut π k hk0 hkn hcut).1.size <
        (splitAtSumCut π k hk0 hkn hcut).2.size := by
      have hlt : x.val < π.size := Nat.lt_of_lt_of_eq x.isLt hsz
      omega
    have hsp := snd_perm_splitAtSumCut π k hk0 hkn hcut
      (x.val - (splitAtSumCut π k hk0 hkn hcut).1.size) hidx
    have hy_eq : (⟨k + (x.val - (splitAtSumCut π k hk0 hkn hcut).1.size), by
        rw [snd_size_splitAtSumCut] at hidx; omega⟩ : Fin π.size) = x.cast hsz :=
      Fin.ext (by
        change k + (x.val - (splitAtSumCut π k hk0 hkn hcut).1.size) = x.val
        omega)
    rw [hy_eq] at hsp
    rw [dite_eq_right_of_eq_false (eq_false hx), hsp]
    omega

private lemma decomp_of_sumCut {π : PatternPerm} {k : ℕ} (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) :
    ∃ α β : PatternPerm, α.size = k ∧ β.size = π.size - k ∧ π = α.directSum β :=
  ⟨(splitAtSumCut π k hk0 hkn hcut).1, (splitAtSumCut π k hk0 hkn hcut).2,
    fst_size_splitAtSumCut π k hk0 hkn hcut, snd_size_splitAtSumCut π k hk0 hkn hcut,
    (directSum_splitAtSumCut π k hk0 hkn hcut).symm⟩

private lemma decomp_of_partialSignedDisp_eq_zero {π : PatternPerm} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < π.size) (hzero : partialSignedDisp π k = 0) :
    ∃ α β : PatternPerm, α.size = k ∧ β.size = π.size - k ∧ π = α.directSum β :=
  decomp_of_sumCut hk0 hkn ((partialSignedDisp_eq_zero_iff π (le_of_lt hkn)).mp hzero)

/-! ### 2. Subsection 5.2: Theorem 5.4 and Corollary 5.5 -/

private lemma directSum_perm_val_eq_add {α β : PatternPerm} {i : ℕ}
    (hi1 : α.size ≤ i) (hi2 : i < α.size + β.size) :
    ((α.directSum β).perm ⟨i, by rw [size_directSum]; exact hi2⟩).val =
      α.size + (β.perm ⟨i - α.size, by omega⟩).val := by
  rw [val_perm_directSum, dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]

private lemma directSum_perm_val_at {α β : PatternPerm} {m i : ℕ} (hm : α.size = m)
    (hi1 : m ≤ i) (hi2 : i < m + β.size) :
    ((α.directSum β).perm ⟨i, by rw [size_directSum, hm]; exact hi2⟩).val =
      m + (β.perm ⟨i - m, by omega⟩).val := by
  subst hm
  exact directSum_perm_val_eq_add hi1 hi2

private lemma eq_of_vals_three {β γ : PatternPerm} (hβ : β.size = 3) (hγ : γ.size = 3)
    (h0 : (β.perm ⟨0, by omega⟩).val = (γ.perm ⟨0, by omega⟩).val)
    (h1 : (β.perm ⟨1, by omega⟩).val = (γ.perm ⟨1, by omega⟩).val)
    (h2 : (β.perm ⟨2, by omega⟩).val = (γ.perm ⟨2, by omega⟩).val) : β = γ := by
  refine eq_of_size_eq (hβ.trans hγ.symm) fun i ↦ ?_
  have hi : i.val < 3 := by rw [← hβ]; exact i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi0 | hi1 | hi2
  · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hc : (⟨0, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h0]
  · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
    have hc : (⟨1, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h1]
  · have hi' : i = ⟨2, by omega⟩ := Fin.ext hi2
    have hc : (⟨2, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨2, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h2]

private lemma eq_of_vals_four {β γ : PatternPerm} (hβ : β.size = 4) (hγ : γ.size = 4)
    (h0 : (β.perm ⟨0, by omega⟩).val = (γ.perm ⟨0, by omega⟩).val)
    (h1 : (β.perm ⟨1, by omega⟩).val = (γ.perm ⟨1, by omega⟩).val)
    (h2 : (β.perm ⟨2, by omega⟩).val = (γ.perm ⟨2, by omega⟩).val)
    (h3 : (β.perm ⟨3, by omega⟩).val = (γ.perm ⟨3, by omega⟩).val) : β = γ := by
  refine eq_of_size_eq (hβ.trans hγ.symm) fun i ↦ ?_
  have hi : i.val < 4 := by rw [← hβ]; exact i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with
    hi0 | hi1 | hi2 | hi3
  · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hc : (⟨0, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h0]
  · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
    have hc : (⟨1, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h1]
  · have hi' : i = ⟨2, by omega⟩ := Fin.ext hi2
    have hc : (⟨2, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨2, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h2]
  · have hi' : i = ⟨3, by omega⟩ := Fin.ext hi3
    have hc : (⟨3, by omega⟩ : Fin β.size).cast (hβ.trans hγ.symm) = ⟨3, by omega⟩ := Fin.ext rfl
    rw [hi', hc, h3]

private lemma eq_perm231_of_vals {β : PatternPerm} (hsz : β.size = 3)
    (h1 : (β.perm ⟨1, by omega⟩).val = 2) (h2 : (β.perm ⟨2, by omega⟩).val = 0) :
    β = perm231 := by
  have h0_lt : (β.perm ⟨0, by omega⟩).val < 3 := by rw [← hsz]; exact (β.perm _).isLt
  have h01 : (β.perm ⟨0, by omega⟩).val ≠ 2 := fun h ↦ by
    have : (⟨0, by omega⟩ : Fin β.size) = ⟨1, by omega⟩ :=
      β.perm.injective (Fin.ext (h.trans h1.symm))
    simp at this
  have h02 : (β.perm ⟨0, by omega⟩).val ≠ 0 := fun h ↦ by
    have : (⟨0, by omega⟩ : Fin β.size) = ⟨2, by omega⟩ :=
      β.perm.injective (Fin.ext (h.trans h2.symm))
    simp at this
  have h0 : (β.perm ⟨0, by omega⟩).val = 1 := by omega
  exact eq_of_vals_three hsz size_perm231
    (h0.trans (by simpa [Fin.ext_iff] using (val_perm_perm231 0).symm))
    (h1.trans (by simpa [Fin.ext_iff] using (val_perm_perm231 1).symm))
    (h2.trans (by simpa [Fin.ext_iff] using (val_perm_perm231 2).symm))

private lemma eq_perm312_or_perm321_of_val0 {β : PatternPerm} (hsz : β.size = 3)
    (h0 : (β.perm ⟨0, by omega⟩).val = 2) : β = perm312 ∨ β = perm321 := by
  have h1_lt : (β.perm ⟨1, by omega⟩).val < 3 := by rw [← hsz]; exact (β.perm _).isLt
  have h2_lt : (β.perm ⟨2, by omega⟩).val < 3 := by rw [← hsz]; exact (β.perm _).isLt
  have h10 : (β.perm ⟨1, by omega⟩).val ≠ 2 := fun h ↦ by
    have : (⟨1, by omega⟩ : Fin β.size) = ⟨0, by omega⟩ :=
      β.perm.injective (Fin.ext (h.trans h0.symm))
    simp at this
  have h20 : (β.perm ⟨2, by omega⟩).val ≠ 2 := fun h ↦ by
    have : (⟨2, by omega⟩ : Fin β.size) = ⟨0, by omega⟩ :=
      β.perm.injective (Fin.ext (h.trans h0.symm))
    simp at this
  have h12 : (β.perm ⟨1, by omega⟩).val ≠ (β.perm ⟨2, by omega⟩).val := fun h ↦ by
    have : (⟨1, by omega⟩ : Fin β.size) = ⟨2, by omega⟩ := β.perm.injective (Fin.ext h)
    simp at this
  rcases (by omega :
      ((β.perm ⟨1, by omega⟩).val = 0 ∧ (β.perm ⟨2, by omega⟩).val = 1) ∨
      ((β.perm ⟨1, by omega⟩).val = 1 ∧ (β.perm ⟨2, by omega⟩).val = 0)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact eq_of_vals_three hsz size_perm312
      (h0.trans (by simpa [Fin.ext_iff] using (val_perm_perm312 0).symm))
      (h1.trans (by simpa [Fin.ext_iff] using (val_perm_perm312 1).symm))
      (h2.trans (by simpa [Fin.ext_iff] using (val_perm_perm312 2).symm))
  · right
    have hv0 : (perm321.perm ⟨0, by decide⟩).val = 2 := by decide
    have hv1 : (perm321.perm ⟨1, by decide⟩).val = 1 := by decide
    have hv2 : (perm321.perm ⟨2, by decide⟩).val = 0 := by decide
    exact eq_of_vals_three hsz size_perm321
      (h0.trans hv0.symm) (h1.trans hv1.symm) (h2.trans hv2.symm)

private lemma eq_perm3142_of_vals {β : PatternPerm} (hsz : β.size = 4)
    (h0 : (β.perm ⟨0, by omega⟩).val = 2) (h1 : (β.perm ⟨1, by omega⟩).val = 0)
    (h2 : (β.perm ⟨2, by omega⟩).val = 3) (h3 : (β.perm ⟨3, by omega⟩).val = 1) :
    β = perm3142 :=
  eq_of_vals_four hsz size_perm3142
    (h0.trans (by simpa [Fin.ext_iff] using (val_perm_perm3142 0).symm))
    (h1.trans (by simpa [Fin.ext_iff] using (val_perm_perm3142 1).symm))
    (h2.trans (by simpa [Fin.ext_iff] using (val_perm_perm3142 2).symm))
    (h3.trans (by simpa [Fin.ext_iff] using (val_perm_perm3142 3).symm))

private lemma perm_val_at_eq {π₁ π₂ : PatternPerm} (heq : π₁ = π₂) {i : ℕ}
    (h1 : i < π₁.size) (h2 : i < π₂.size) :
    (π₁.perm ⟨i, h1⟩).val = (π₂.perm ⟨i, h2⟩).val := by
  subst heq; rfl

/-- Right sum-indecomposable factor decomposition of conforming permutations of length `n ≥ 5`. -/
theorem right_factor_of_conforming {n : ℕ} (hn : 5 ≤ n) {π : PatternPerm}
    (hmem : π ∈ conformingSet n) :
    ∃ β ∈ rightConformingFactors, ∃ α ∈ conformingSet (n - β.size), π = α.directSum β := by
  rcases mem_conformingSet.mp hmem with ⟨hsz, hconf⟩
  let posMax : Fin π.size := π.perm.symm ⟨π.size - 1, Nat.sub_lt π.size_pos one_pos⟩
  have hmax_val : (π.perm posMax).val = π.size - 1 :=
    congrArg Fin.val (π.perm.apply_symm_apply _)
  have hpos_ge : n - 3 ≤ posMax.val := by
    have hle2 := hconf.le posMax.isLt
    rw [partialSignedDisp_succ_of_lt posMax.isLt] at hle2
    have hperm_eq : (π.perm ⟨posMax.val, posMax.isLt⟩).val = π.size - 1 := by
      have : (⟨posMax.val, posMax.isLt⟩ : Fin π.size) = posMax := Fin.ext rfl
      rw [this, hmax_val]
    have hnn := partialSignedDisp_nonneg π (le_of_lt posMax.isLt)
    omega
  have hpos_lt : posMax.val < n := by rw [← hsz]; exact posMax.isLt
  rcases (by omega : posMax.val = n - 1 ∨ posMax.val = n - 2 ∨ posMax.val = n - 3) with
    h1 | h2 | h3
  · have hcut : ∀ j : Fin π.size, j.val < n - 1 → (π.perm j).val < n - 1 := by
      intro j hj
      have hne : j ≠ posMax := Fin.ne_of_val_ne (by omega)
      have hpne : (π.perm j).val ≠ (π.perm posMax).val :=
        fun h ↦ hne (π.perm.injective (Fin.ext h))
      have hjlt : (π.perm j).val < n := by rw [← hsz]; exact (π.perm j).isLt
      omega
    obtain ⟨α, β, hαsz, hβsz, hpi⟩ := decomp_of_sumCut (by omega) (by omega) hcut
    have hβ1 : β = perm1 := eq_perm1_of_size_eq_one (by omega)
    subst hβ1
    have hαconf : IsConformingPerm α :=
      ((isConformingPerm_directSum_iff α perm1).mp (hpi ▸ hconf)).1
    exact ⟨perm1, by rw [rightConformingFactors_def]; simp,
      α, mem_conformingSet.mpr ⟨by simp [hαsz], hαconf⟩, hpi⟩
  · have hpn2_lt : n - 2 < π.size := by omega
    have hpn1_lt : n - 1 < π.size := by omega
    have hmax_n2 : (π.perm ⟨n - 2, hpn2_lt⟩).val = n - 1 := by
      have : (⟨n - 2, hpn2_lt⟩ : Fin π.size) = posMax := Fin.ext h2.symm
      rw [this, hmax_val, hsz]
    have hpsd_n1 : partialSignedDisp π (n - 1) = partialSignedDisp π (n - 2) + 1 := by
      have heq : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [heq]
      rw [partialSignedDisp_succ_of_lt hpn2_lt, hmax_n2]; omega
    have hle_n1 : partialSignedDisp π (n - 1) ≤ 2 := hconf.le (by omega)
    have hnn_n2 : 0 ≤ partialSignedDisp π (n - 2) := partialSignedDisp_nonneg π (by omega)
    rcases (by omega : partialSignedDisp π (n - 2) = 0 ∨ partialSignedDisp π (n - 2) = 1) with
      h2a | h2b
    · obtain ⟨α, β, hαsz, hβsz, hpi⟩ :=
        decomp_of_partialSignedDisp_eq_zero (by omega) (by omega) h2a
      have hαconf : IsConformingPerm α := ((isConformingPerm_directSum_iff α β).mp (hpi ▸ hconf)).1
      rcases eq_of_size_eq_two (by omega : β.size = 2) with rfl | rfl
      · exfalso
        have hval := perm_val_at_eq hpi hpn2_lt
          (by rw [size_directSum, hαsz, size_perm12]; omega)
        rw [hmax_n2, directSum_perm_val_at hαsz (by omega) (by rw [size_perm12]; omega)] at hval
        have hz : (⟨n - 2 - (n - 2), by rw [size_perm12]; omega⟩ : Fin perm12.size) =
            ⟨0, by decide⟩ := Fin.ext (by simp)
        have hp0 : (perm12.perm ⟨0, by decide⟩).val = 0 := by decide
        rw [hz, hp0] at hval
        omega
      · exact ⟨perm21, by rw [rightConformingFactors_def]; simp,
          α, mem_conformingSet.mpr ⟨by simp [hαsz], hαconf⟩, hpi⟩
    · have hpsd_n : partialSignedDisp π n = 0 := by
        rw [← hsz, partialSignedDisp_size]
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [hn_eq, partialSignedDisp_succ_of_lt hpn1_lt] at hpsd_n
      have hval_n1 : (π.perm ⟨n - 1, hpn1_lt⟩).val = n - 3 := by omega
      have hnn_n3 : 0 ≤ partialSignedDisp π (n - 3) := partialSignedDisp_nonneg π (by omega)
      have hle_n3 : partialSignedDisp π (n - 3) ≤ 2 := hconf.le (by omega)
      rcases (by omega : partialSignedDisp π (n - 3) = 0 ∨
          partialSignedDisp π (n - 3) = 1 ∨ partialSignedDisp π (n - 3) = 2) with
        h2b0 | h2b1 | h2b2
      · obtain ⟨α, β, hαsz, hβsz, hpi⟩ :=
          decomp_of_partialSignedDisp_eq_zero (by omega) (by omega) h2b0
        have hαconf : IsConformingPerm α :=
          ((isConformingPerm_directSum_iff α β).mp (hpi ▸ hconf)).1
        have hβsz3 : β.size = 3 := by omega
        have hval1 := perm_val_at_eq hpi hpn2_lt (by rw [size_directSum, hαsz]; omega)
        rw [hmax_n2, directSum_perm_val_at hαsz (by omega) (by omega)] at hval1
        have hβ1 : (β.perm ⟨1, by omega⟩).val = 2 := by
          have heq : (⟨n - 2 - (n - 3), by omega⟩ : Fin β.size) = ⟨1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [← heq]; omega
        have hval2 := perm_val_at_eq hpi hpn1_lt (by rw [size_directSum, hαsz]; omega)
        rw [hval_n1, directSum_perm_val_at hαsz (by omega) (by omega)] at hval2
        have hβ2 : (β.perm ⟨2, by omega⟩).val = 0 := by
          have heq : (⟨n - 1 - (n - 3), by omega⟩ : Fin β.size) = ⟨2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [← heq]; omega
        have hβ_eq : β = perm231 := eq_perm231_of_vals hβsz3 hβ1 hβ2
        subst hβ_eq
        exact ⟨perm231, by rw [rightConformingFactors_def]; simp,
          α, mem_conformingSet.mpr ⟨by simp [hαsz], hαconf⟩, hpi⟩
      · exfalso
        have hpn3_lt : n - 3 < π.size := by omega
        have hn2_eq : n - 2 = (n - 3) + 1 := by omega
        have hsucc := partialSignedDisp_succ_of_lt hpn3_lt
        rw [← hn2_eq, h2b, h2b1] at hsucc
        have hval_n3 : (π.perm ⟨n - 3, hpn3_lt⟩).val = n - 3 := by omega
        have hinj := π.perm.injective (Fin.ext (hval_n3.trans hval_n1.symm))
        have : n - 3 = n - 1 := congrArg Fin.val hinj
        omega
      · have hpn3_lt : n - 3 < π.size := by omega
        have hn2_eq : n - 2 = (n - 3) + 1 := by omega
        have hsucc := partialSignedDisp_succ_of_lt hpn3_lt
        rw [← hn2_eq, h2b, h2b2] at hsucc
        have hval_n3 : (π.perm ⟨n - 3, hpn3_lt⟩).val = n - 4 := by omega
        let posPenult : Fin π.size := π.perm.symm ⟨n - 2, by omega⟩
        have hpen_val : (π.perm posPenult).val = n - 2 :=
          congrArg Fin.val (π.perm.apply_symm_apply _)
        have hpen_ne1 : posPenult ≠ ⟨n - 1, hpn1_lt⟩ := fun h ↦ by
          have := congrArg (fun x ↦ (π.perm x).val) h
          rw [hpen_val, hval_n1] at this; omega
        have hpen_ne2 : posPenult ≠ ⟨n - 2, hpn2_lt⟩ := fun h ↦ by
          have := congrArg (fun x ↦ (π.perm x).val) h
          rw [hpen_val, hmax_n2] at this; omega
        have hpen_ne3 : posPenult ≠ ⟨n - 3, hpn3_lt⟩ := fun h ↦ by
          have := congrArg (fun x ↦ (π.perm x).val) h
          rw [hpen_val, hval_n3] at this; omega
        have hpen_le : posPenult.val ≤ n - 4 := by
          have hlt : posPenult.val < n := by rw [← hsz]; exact posPenult.isLt
          have hne1 : posPenult.val ≠ n - 1 := fun h ↦ hpen_ne1 (Fin.ext h)
          have hne2 : posPenult.val ≠ n - 2 := fun h ↦ hpen_ne2 (Fin.ext h)
          have hne3 : posPenult.val ≠ n - 3 := fun h ↦ hpen_ne3 (Fin.ext h)
          omega
        have hpen_ge : n - 4 ≤ posPenult.val := by
          have hle2 := hconf.le posPenult.isLt
          rw [partialSignedDisp_succ_of_lt posPenult.isLt] at hle2
          have hperm_eq : (π.perm ⟨posPenult.val, posPenult.isLt⟩).val = n - 2 := by
            have : (⟨posPenult.val, posPenult.isLt⟩ : Fin π.size) = posPenult := Fin.ext rfl
            rw [this, hpen_val]
          have hnn := partialSignedDisp_nonneg π (le_of_lt posPenult.isLt)
          omega
        have hpen_eq : posPenult.val = n - 4 := le_antisymm hpen_le hpen_ge
        have hpn4_lt : n - 4 < π.size := by omega
        have hval_n4 : (π.perm ⟨n - 4, hpn4_lt⟩).val = n - 2 := by
          have : (⟨n - 4, hpn4_lt⟩ : Fin π.size) = posPenult := Fin.ext hpen_eq.symm
          rw [this, hpen_val]
        have hn3_eq : n - 3 = (n - 4) + 1 := by omega
        have hpsd_n4 : partialSignedDisp π (n - 4) = 0 := by
          have hsucc4 := partialSignedDisp_succ_of_lt hpn4_lt
          rw [← hn3_eq, h2b2, hval_n4] at hsucc4
          omega
        obtain ⟨α, β, hαsz, hβsz, hpi⟩ :=
          decomp_of_partialSignedDisp_eq_zero (by omega) (by omega) hpsd_n4
        have hαconf : IsConformingPerm α :=
          ((isConformingPerm_directSum_iff α β).mp (hpi ▸ hconf)).1
        have hβsz4 : β.size = 4 := by omega
        have hval0 := perm_val_at_eq hpi hpn4_lt (by rw [size_directSum, hαsz]; omega)
        rw [hval_n4, directSum_perm_val_at hαsz (by omega) (by omega)] at hval0
        have hβ0 : (β.perm ⟨0, by omega⟩).val = 2 := by
          have heq : (⟨n - 4 - (n - 4), by omega⟩ : Fin β.size) = ⟨0, by omega⟩ :=
            Fin.ext (by simp)
          rw [← heq]; omega
        have hval1 := perm_val_at_eq hpi hpn3_lt (by rw [size_directSum, hαsz]; omega)
        rw [hval_n3, directSum_perm_val_at hαsz (by omega) (by omega)] at hval1
        have hβ1 : (β.perm ⟨1, by omega⟩).val = 0 := by
          have heq : (⟨n - 3 - (n - 4), by omega⟩ : Fin β.size) = ⟨1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [← heq]; omega
        have hval2 := perm_val_at_eq hpi hpn2_lt (by rw [size_directSum, hαsz]; omega)
        rw [hmax_n2, directSum_perm_val_at hαsz (by omega) (by omega)] at hval2
        have hβ2 : (β.perm ⟨2, by omega⟩).val = 3 := by
          have heq : (⟨n - 2 - (n - 4), by omega⟩ : Fin β.size) = ⟨2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [← heq]; omega
        have hval3 := perm_val_at_eq hpi hpn1_lt (by rw [size_directSum, hαsz]; omega)
        rw [hval_n1, directSum_perm_val_at hαsz (by omega) (by omega)] at hval3
        have hβ3 : (β.perm ⟨3, by omega⟩).val = 1 := by
          have heq : (⟨n - 1 - (n - 4), by omega⟩ : Fin β.size) = ⟨3, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [← heq]; omega
        have hβ_eq : β = perm3142 := eq_perm3142_of_vals hβsz4 hβ0 hβ1 hβ2 hβ3
        subst hβ_eq
        exact ⟨perm3142, by rw [rightConformingFactors_def]; simp,
          α, mem_conformingSet.mpr ⟨by simp [hαsz], hαconf⟩, hpi⟩
  · have hpn3_lt : n - 3 < π.size := by omega
    have hmax_n3 : (π.perm ⟨n - 3, hpn3_lt⟩).val = n - 1 := by
      have : (⟨n - 3, hpn3_lt⟩ : Fin π.size) = posMax := Fin.ext h3.symm
      rw [this, hmax_val, hsz]
    have hpsd_n2 : partialSignedDisp π (n - 2) = partialSignedDisp π (n - 3) + 2 := by
      have heq : n - 2 = (n - 3) + 1 := by omega
      conv_lhs => rw [heq]
      rw [partialSignedDisp_succ_of_lt hpn3_lt, hmax_n3]; omega
    have hle_n2 : partialSignedDisp π (n - 2) ≤ 2 := hconf.le (by omega)
    have hnn_n3 : 0 ≤ partialSignedDisp π (n - 3) := partialSignedDisp_nonneg π (by omega)
    have hpsd_n3 : partialSignedDisp π (n - 3) = 0 := by omega
    obtain ⟨α, β, hαsz, hβsz, hpi⟩ :=
      decomp_of_partialSignedDisp_eq_zero (by omega) (by omega) hpsd_n3
    have hαconf : IsConformingPerm α := ((isConformingPerm_directSum_iff α β).mp (hpi ▸ hconf)).1
    have hβsz3 : β.size = 3 := by omega
    have hval0 := perm_val_at_eq hpi hpn3_lt (by rw [size_directSum, hαsz]; omega)
    rw [hmax_n3, directSum_perm_val_at hαsz (by omega) (by omega)] at hval0
    have hβ0 : (β.perm ⟨0, by omega⟩).val = 2 := by
      have heq : (⟨n - 3 - (n - 3), by omega⟩ : Fin β.size) = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [← heq]; omega
    rcases eq_perm312_or_perm321_of_val0 hβsz3 hβ0 with rfl | rfl
    · exact ⟨perm312, by rw [rightConformingFactors_def]; simp,
        α, mem_conformingSet.mpr ⟨by simp [hαsz], hαconf⟩, hpi⟩
    · exact ⟨perm321, by rw [rightConformingFactors_def]; simp,
        α, mem_conformingSet.mpr ⟨by simp [hαsz], hαconf⟩, hpi⟩

/-- Exact characterization of `𝔖_n` for `n ≥ 5` by unique right sum-indecomposable
decomposition. -/
theorem conformingSet_decomp_iff {n : ℕ} (hn : 5 ≤ n) (π : PatternPerm) :
    π ∈ conformingSet n ↔
      ∃ β ∈ rightConformingFactors, ∃ α ∈ conformingSet (n - β.size), π = α.directSum β := by
  refine ⟨right_factor_of_conforming hn, ?_⟩
  rintro ⟨β, hβ, α, hα, rfl⟩
  rcases mem_conformingSet.mp hα with ⟨hαsz, hαconf⟩
  have hp := mem_rightConformingFactors_props hβ
  refine mem_conformingSet.mpr ⟨?_, (isConformingPerm_directSum_iff α β).mpr ⟨hαconf, hp.2.1⟩⟩
  rw [size_directSum, hαsz]; have := hp.2.2; omega

/-- Every permutation of length `1 ≤ n ≤ 3` is conforming: `b_n = n!`. -/
theorem card_conformingSet_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    (conformingSet n).card = n.factorial := by
  have hall : conformingSet n = permsOfSize n := by
    ext π
    simp only [mem_conformingSet, mem_permsOfSize, and_iff_left_iff_imp]
    intro h
    exact isConformingPerm_of_size_le_three (by omega)
  rw [hall, card_permsOfSize]
  split_ifs <;> omega

/-- Recurrence enumeration of `𝔖_n` for `n ≥ 5`:
`b_n = b_{n-1} + b_{n-2} + 3 b_{n-3} + b_{n-4}`. -/
theorem card_conformingSet_rec {n : ℕ} (hn : 5 ≤ n) :
    (conformingSet n).card =
      (conformingSet (n - 1)).card +
      (conformingSet (n - 2)).card +
      3 * (conformingSet (n - 3)).card +
      (conformingSet (n - 4)).card := by
  have hset : conformingSet n =
      rightConformingFactors.biUnion
        (fun β ↦ (conformingSet (n - β.size)).image (fun α ↦ α.directSum β)) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_image]
    rw [conformingSet_decomp_iff hn π]
    exact ⟨fun ⟨β, hβ, α, hα, hpi⟩ ↦ ⟨β, hβ, α, hα, hpi.symm⟩,
      fun ⟨β, hβ, α, hα, hpi⟩ ↦ ⟨β, hβ, α, hα, hpi.symm⟩⟩
  rw [hset, Finset.card_biUnion]
  · have hsum_each : ∀ β ∈ rightConformingFactors,
        ((conformingSet (n - β.size)).image (fun α ↦ α.directSum β)).card =
          (conformingSet (n - β.size)).card := fun β hβ ↦
      Finset.card_image_of_injective _ fun α₁ α₂ h ↦
        (directSum_inj_of_isSumIrreducible_right
          (mem_rightConformingFactors_props hβ).1
          (mem_rightConformingFactors_props hβ).1 h).1
    rw [Finset.sum_congr rfl hsum_each, rightConformingFactors_def]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [size_perm1, size_perm21, size_perm231, size_perm312, size_perm321, size_perm3142]
    ring
  · intro β₁ hβ₁ β₂ hβ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    rcases Finset.mem_image.mp h1 with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨α₂, _, heq⟩
    have hi1 := (mem_rightConformingFactors_props hβ₁).1
    have hi2 := (mem_rightConformingFactors_props hβ₂).1
    exact hne (directSum_inj_of_isSumIrreducible_right hi2 hi1 heq).2.symm

/-- Equality of cardinalities `|𝔖_n| = |Av_n(R_4)|` for all `n : ℕ`. -/
theorem card_conformingSet_eq_card_avoids_popR4 (n : ℕ) :
    (conformingSet n).card = (avoidsPOPOfSize n popR4).card := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ (1 ≤ n ∧ n ≤ 3) ∨ n = 4 ∨ 5 ≤ n) with
      rfl | ⟨h1, h3⟩ | rfl | h5
    · simp [avoidsPOPOfSize_zero]
    · rw [card_conformingSet_le_three h1 h3, card_avoids_popR4_le_three h1 h3]
    · rw [card_conformingSet_four, card_avoids_popR4_four]
    · rw [card_conformingSet_rec h5, card_avoids_popR4_rec h5,
        ih (n - 1) (by omega), ih (n - 2) (by omega),
        ih (n - 3) (by omega), ih (n - 4) (by omega)]

/-! ### 3. Subsection 5.3: Erratum for the literal piecewise bijection and sharp repair -/

/-- Explicit counterexamples demonstrating that the literal piecewise bijection formula
fails on `Av_n(R_4)` without (1) mapping `2413 ↦ 3142` in the base case `|π| ≤ 4`, (2) applying
the map recursively to the right factor `β`, and (3) specifying the unique left
sum-indecomposable factorization (`21345` ambiguity). -/
theorem erratum_thm5_6_literal :
    (perm2413 ∈ avoidsPOPOfSize 4 popR4 ∧ perm2413 ∉ conformingSet 4) ∧
      (perm1.directSum perm2413 ∈ avoidsPOPOfSize 5 popR4 ∧
        perm2413.directSum perm1 ∉ conformingSet 5) ∧
      (perm21.directSum perm123 = perm2134.directSum perm1 ∧
        perm21.directSum perm123 ∈ avoidsPOPOfSize 5 popR4 ∧
        perm21 ≠ perm2413 ∧ perm2134 ≠ perm2413 ∧
        perm123.directSum perm21 ≠ perm1.directSum perm2134) := by
  refine ⟨⟨mem_avoidsPOPOfSize.mpr ⟨size_perm2413, avoidsPOP_popR4_perm2413⟩,
      fun h ↦ not_isConformingPerm_perm2413 (mem_conformingSet.mp h).2⟩,
    ⟨mem_avoidsPOPOfSize.mpr ⟨by simp, (avoidsPOP_popR4_directSum_iff _ _).mpr
        ⟨avoidsPOP_of_size_lt (by simp), avoidsPOP_popR4_perm2413⟩⟩,
      fun h ↦ not_isConformingPerm_perm2413
        ((isConformingPerm_directSum_iff _ _).mp (mem_conformingSet.mp h).2).1⟩,
    ⟨by decide, mem_avoidsPOPOfSize.mpr ⟨by simp, (avoidsPOP_popR4_directSum_iff _ _).mpr
        ⟨avoidsPOP_of_size_lt (by simp), avoidsPOP_of_size_lt (by simp)⟩⟩,
      by decide, by decide, by decide⟩⟩

/-- No map `θ` satisfying the literal first clause `|π| ≤ 4 → θ π = π` can send `Av_4(R_4)` into
`𝔖_4`. -/
theorem not_literal_thm5_6 (θ : PatternPerm → PatternPerm)
    (h4 : ∀ π, π.size ≤ 4 → θ π = π) :
    ¬ (∀ π ∈ avoidsPOPOfSize 4 popR4, θ π ∈ conformingSet 4) := by
  intro hmap
  have hmem := hmap perm2413 erratum_thm5_6_literal.1.1
  rw [h4 perm2413 (by decide)] at hmem
  exact erratum_thm5_6_literal.1.2 hmem

/-- No function can satisfy the literal third clause `θ (α ⊕ β) = β ⊕ α` for all `α ≠ 2413`
without restricting `α` to be sum indecomposable. -/
theorem not_wellDefined_literal_thm5_6_clause :
    ¬ ∃ θ : PatternPerm → PatternPerm,
      ∀ α β, α ≠ perm2413 → θ (α.directSum β) = β.directSum α := by
  rintro ⟨θ, h⟩
  have h1 := h perm21 perm123 erratum_thm5_6_literal.2.2.2.2.1
  have h2 := h perm2134 perm1 erratum_thm5_6_literal.2.2.2.2.2.1
  rw [erratum_thm5_6_literal.2.2.1] at h1
  exact erratum_thm5_6_literal.2.2.2.2.2.2 (h1.symm.trans h2)

private lemma isSumIndecomposable_fst_splitAtSumCut {π : PatternPerm} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k)
    (hmin : ∀ m ∈ sumCuts π, k ≤ m) :
    (splitAtSumCut π k hk0 hkn hcut).1.IsSumIrreducible := by
  rw [isSumIrreducible_iff]
  intro hdec
  rcases (isSumReducible_iff_exists_cut _).mp hdec with ⟨m, hm0, hmk, hmcut⟩
  have hfst := fst_size_splitAtSumCut π k hk0 hkn hcut
  have hm_mem : m ∈ sumCuts π := by
    refine mem_sumCuts.mpr ⟨hm0, by omega, fun i hi ↦ ?_⟩
    have him : i.val < (splitAtSumCut π k hk0 hkn hcut).1.size := by omega
    have hfp := fst_perm_splitAtSumCut π k hk0 hkn hcut i.val him
    have hidx : (⟨i.val, by rw [fst_size_splitAtSumCut] at him; exact i.isLt⟩ : Fin π.size) = i :=
      Fin.ext rfl
    rw [hidx] at hfp
    have := hmcut ⟨i.val, him⟩ hi
    omega
  have := hmin m hm_mem
  omega

private lemma isSumIndecomposable_snd_splitAtSumCut {π : PatternPerm} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k)
    (hmax : ∀ m ∈ sumCuts π, m ≤ k) :
    (splitAtSumCut π k hk0 hkn hcut).2.IsSumIrreducible := by
  rw [isSumIrreducible_iff]
  intro hdec
  rcases (isSumReducible_iff_exists_cut _).mp hdec with ⟨m, hm0, hmsnd, hmcut⟩
  have hsnd := snd_size_splitAtSumCut π k hk0 hkn hcut
  have hkm_mem : k + m ∈ sumCuts π := by
    refine mem_sumCuts.mpr ⟨by omega, by omega, fun i hi ↦ ?_⟩
    by_cases hik : i.val < k
    · exact lt_trans (hcut i hik) (by omega)
    · have hik' : k ≤ i.val := Nat.le_of_not_lt hik
      have hidx : i.val - k < (splitAtSumCut π k hk0 hkn hcut).2.size := by omega
      have hsp := snd_perm_splitAtSumCut π k hk0 hkn hcut (i.val - k) hidx
      have hieq : (⟨k + (i.val - k), by
          rw [snd_size_splitAtSumCut] at hidx; omega⟩ : Fin π.size) = i :=
        Fin.ext (by change k + (i.val - k) = i.val; omega)
      rw [hieq] at hsp
      have hcut_i := hmcut ⟨i.val - k, hidx⟩ (by simp only; omega)
      omega
  have := hmax (k + m) hkm_mem
  omega

/-- Computable extraction of the unique left sum-indecomposable factor decomposition `(α, β)` of a
sum-decomposable permutation `π = α ⊕ β` (`α.IsSumIrreducible`), using the least prefix cut. -/
def splitLeftSumIndec (π : PatternPerm) (h : π.IsSumReducible) : PatternPerm × PatternPerm :=
  let hne : (sumCuts π).Nonempty := (isSumDecomposable_iff_sumCuts_nonempty π).mp h
  let k := (sumCuts π).min' hne
  have hk_mem := (mem_sumCuts).mp (Finset.min'_mem (sumCuts π) hne)
  splitAtSumCut π k hk_mem.1 hk_mem.2.1 hk_mem.2.2

/-- Computable extraction of the unique right sum-indecomposable factor decomposition `(α, β)` of a
sum-decomposable permutation `π = α ⊕ β` (`β.IsSumIrreducible`), using the greatest cut. -/
def splitRightSumIndec (π : PatternPerm) (h : π.IsSumReducible) : PatternPerm × PatternPerm :=
  let hne : (sumCuts π).Nonempty := (isSumDecomposable_iff_sumCuts_nonempty π).mp h
  let k := (sumCuts π).max' hne
  have hk_mem := (mem_sumCuts).mp (Finset.max'_mem (sumCuts π) hne)
  splitAtSumCut π k hk_mem.1 hk_mem.2.1 hk_mem.2.2

theorem splitLeftSumIndec_spec {π : PatternPerm} (h : π.IsSumReducible) :
    (splitLeftSumIndec π h).1.IsSumIrreducible ∧
      (splitLeftSumIndec π h).1.directSum (splitLeftSumIndec π h).2 = π := by
  dsimp only [splitLeftSumIndec]
  exact ⟨isSumIndecomposable_fst_splitAtSumCut _ _ _ fun m hm ↦ Finset.min'_le _ m hm,
    directSum_splitAtSumCut _ _ _ _ _⟩

theorem splitRightSumIndec_spec {π : PatternPerm} (h : π.IsSumReducible) :
    (splitRightSumIndec π h).2.IsSumIrreducible ∧
      (splitRightSumIndec π h).1.directSum (splitRightSumIndec π h).2 = π := by
  dsimp only [splitRightSumIndec]
  exact ⟨isSumIndecomposable_snd_splitAtSumCut _ _ _ fun m hm ↦ Finset.le_max' _ m hm,
    directSum_splitAtSumCut _ _ _ _ _⟩

theorem splitLeftSumIndec_directSum_eq {α β : PatternPerm} (hind : α.IsSumIrreducible)
    (h : (α.directSum β).IsSumReducible) :
    splitLeftSumIndec (α.directSum β) h = (α, β) := by
  obtain ⟨hind', heq⟩ := splitLeftSumIndec_spec h
  obtain ⟨h1, h2⟩ := directSum_inj_of_isSumIrreducible_left hind' hind heq
  exact Prod.ext h1 h2

theorem splitRightSumIndec_directSum_eq {α β : PatternPerm} (hind : β.IsSumIrreducible)
    (h : (α.directSum β).IsSumReducible) :
    splitRightSumIndec (α.directSum β) h = (α, β) := by
  obtain ⟨hind', heq⟩ := splitRightSumIndec_spec h
  obtain ⟨h1, h2⟩ := directSum_inj_of_isSumIrreducible_right hind' hind heq
  exact Prod.ext h1 h2

/-- Sharp repaired recursive map `θ : Av_n(R_4) → 𝔖_n`:
- for `|π| ≤ 4` (or `¬ π.IsSumReducible`), swaps `2413 ↔ 3142` and fixes all other patterns;
- for `|π| ≥ 5` and `π.IsSumReducible` with unique left sum-indecomposable split `π = α ⊕ β`,
  returns `θ(β) ⊕ (if α = 2413 then 3142 else α)`. -/
def r4ToConforming (π : PatternPerm) : PatternPerm :=
  if h5 : 5 ≤ π.size then
    if hdec : π.IsSumReducible then
      let p := splitLeftSumIndec π hdec
      have _hβ : p.2.size < π.size := by
        have heq : p.1.directSum p.2 = π := (splitLeftSumIndec_spec hdec).2
        have hsz := congrArg PatternPerm.size heq
        rw [size_directSum] at hsz
        have := p.1.size_pos
        omega
      (r4ToConforming p.2).directSum (if p.1 = perm2413 then perm3142 else p.1)
    else
      if π = perm2413 then perm3142 else π
  else
    if π = perm2413 then perm3142 else π
termination_by π.size

/-- Sharp repaired inverse recursive map `θ⁻¹ : 𝔖_n → Av_n(R_4)`:
- for `|π| ≤ 4` (or `¬ π.IsSumReducible`), swaps `3142 ↔ 2413` and fixes all other patterns;
- for `|π| ≥ 5` and `π.IsSumReducible` with unique right sum-indecomposable split `π = α ⊕ β`,
  returns `(if β = 3142 then 2413 else β) ⊕ θ⁻¹(α)`. -/
def conformingToR4 (π : PatternPerm) : PatternPerm :=
  if h5 : 5 ≤ π.size then
    if hdec : π.IsSumReducible then
      let p := splitRightSumIndec π hdec
      have _hα : p.1.size < π.size := by
        have heq : p.1.directSum p.2 = π := (splitRightSumIndec_spec hdec).2
        have hsz := congrArg PatternPerm.size heq
        rw [size_directSum] at hsz
        have := p.2.size_pos
        omega
      (if p.2 = perm3142 then perm2413 else p.2).directSum (conformingToR4 p.1)
    else
      if π = perm3142 then perm2413 else π
  else
    if π = perm3142 then perm2413 else π
termination_by π.size

theorem r4ToConforming_of_le_four {π : PatternPerm} (h4 : π.size ≤ 4) :
    r4ToConforming π = if π = perm2413 then perm3142 else π := by
  rw [r4ToConforming, dite_eq_right_of_eq_false (eq_false (by omega))]

theorem r4ToConforming_of_not_isSumDecomposable {π : PatternPerm}
    (hnd : ¬ π.IsSumReducible) :
    r4ToConforming π = if π = perm2413 then perm3142 else π := by
  by_cases h5 : 5 ≤ π.size
  · rw [r4ToConforming, dite_eq_left_of_eq_true (eq_true h5),
      dite_eq_right_of_eq_false (eq_false hnd)]
  · exact r4ToConforming_of_le_four (by omega)

theorem r4ToConforming_directSum {α β : PatternPerm} (h5 : 5 ≤ (α.directSum β).size)
    (hind : α.IsSumIrreducible) :
    r4ToConforming (α.directSum β) =
      (r4ToConforming β).directSum (if α = perm2413 then perm3142 else α) := by
  have hdec : (α.directSum β).IsSumReducible :=
    (isSumReducible_iff_exists_directSum _).mpr ⟨α, β, rfl⟩
  rw [r4ToConforming, dite_eq_left_of_eq_true (eq_true h5),
    dite_eq_left_of_eq_true (eq_true hdec)]
  dsimp only
  rw [splitLeftSumIndec_directSum_eq hind hdec]

theorem conformingToR4_of_le_four {π : PatternPerm} (h4 : π.size ≤ 4) :
    conformingToR4 π = if π = perm3142 then perm2413 else π := by
  rw [conformingToR4, dite_eq_right_of_eq_false (eq_false (by omega))]

theorem conformingToR4_of_not_isSumDecomposable {π : PatternPerm}
    (hnd : ¬ π.IsSumReducible) :
    conformingToR4 π = if π = perm3142 then perm2413 else π := by
  by_cases h5 : 5 ≤ π.size
  · rw [conformingToR4, dite_eq_left_of_eq_true (eq_true h5),
      dite_eq_right_of_eq_false (eq_false hnd)]
  · exact conformingToR4_of_le_four (by omega)

theorem conformingToR4_directSum {α β : PatternPerm} (h5 : 5 ≤ (α.directSum β).size)
    (hind : β.IsSumIrreducible) :
    conformingToR4 (α.directSum β) =
      (if β = perm3142 then perm2413 else β).directSum (conformingToR4 α) := by
  have hdec : (α.directSum β).IsSumReducible :=
    (isSumReducible_iff_exists_directSum _).mpr ⟨α, β, rfl⟩
  rw [conformingToR4, dite_eq_left_of_eq_true (eq_true h5),
    dite_eq_left_of_eq_true (eq_true hdec)]
  dsimp only
  rw [splitRightSumIndec_directSum_eq hind hdec]

@[simp, grind =]
theorem size_r4ToConforming (π : PatternPerm) : (r4ToConforming π).size = π.size := by
  have key : ∀ n (σ : PatternPerm), σ.size = n → (r4ToConforming σ).size = σ.size := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz
      by_cases h5 : 5 ≤ σ.size
      · by_cases hdec : σ.IsSumReducible
        · have hsp := splitLeftSumIndec_spec hdec
          have hsz_sum : (splitLeftSumIndec σ hdec).1.size +
              (splitLeftSumIndec σ hdec).2.size = σ.size := by
            rw [← size_directSum, hsp.2]
          have hlt2 : (splitLeftSumIndec σ hdec).2.size < n := by
            have := (splitLeftSumIndec σ hdec).1.size_pos; omega
          have ih2 := ih _ hlt2 (splitLeftSumIndec σ hdec).2 rfl
          conv_lhs => rw [← hsp.2, r4ToConforming_directSum (by rw [hsp.2]; exact h5) hsp.1]
          rw [size_directSum, ih2]
          split_ifs with h2413
          · rw [h2413] at hsz_sum
            rw [size_perm3142, size_perm2413] at *; omega
          · omega
        · rw [r4ToConforming_of_not_isSumDecomposable hdec]
          split_ifs with h2413
          · rw [h2413, size_perm3142, size_perm2413]
          · rfl
      · rw [r4ToConforming_of_le_four (by omega)]
        split_ifs with h2413
        · rw [h2413, size_perm3142, size_perm2413]
        · rfl
  exact key π.size π rfl

@[simp, grind =]
theorem size_conformingToR4 (π : PatternPerm) : (conformingToR4 π).size = π.size := by
  have key : ∀ n (σ : PatternPerm), σ.size = n → (conformingToR4 σ).size = σ.size := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz
      by_cases h5 : 5 ≤ σ.size
      · by_cases hdec : σ.IsSumReducible
        · have hsp := splitRightSumIndec_spec hdec
          have hsz_sum : (splitRightSumIndec σ hdec).1.size +
              (splitRightSumIndec σ hdec).2.size = σ.size := by
            rw [← size_directSum, hsp.2]
          have hlt1 : (splitRightSumIndec σ hdec).1.size < n := by
            have := (splitRightSumIndec σ hdec).2.size_pos; omega
          have ih1 := ih _ hlt1 (splitRightSumIndec σ hdec).1 rfl
          conv_lhs => rw [← hsp.2, conformingToR4_directSum (by rw [hsp.2]; exact h5) hsp.1]
          rw [size_directSum, ih1]
          split_ifs with h3142
          · rw [h3142] at hsz_sum
            rw [size_perm2413, size_perm3142] at *; omega
          · omega
        · rw [conformingToR4_of_not_isSumDecomposable hdec]
          split_ifs with h3142
          · rw [h3142, size_perm2413, size_perm3142]
          · rfl
      · rw [conformingToR4_of_le_four (by omega)]
        split_ifs with h3142
        · rw [h3142, size_perm2413, size_perm3142]
        · rfl
  exact key π.size π rfl

private lemma swapLeft_mem {α : PatternPerm} (h : α ∈ leftR4Factors) :
    (if α = perm2413 then perm3142 else α) ∈ rightConformingFactors ∧
      (if (if α = perm2413 then perm3142 else α) = perm3142 then perm2413
        else (if α = perm2413 then perm3142 else α)) = α := by
  rw [leftR4Factors_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [rightConformingFactors_def]; decide)

private lemma swapRight_mem {β : PatternPerm} (h : β ∈ rightConformingFactors) :
    (if β = perm3142 then perm2413 else β) ∈ leftR4Factors ∧
      (if (if β = perm3142 then perm2413 else β) = perm2413 then perm3142
        else (if β = perm3142 then perm2413 else β)) = β := by
  rw [rightConformingFactors_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [leftR4Factors_def]; decide)

/-- `r4ToConforming` maps every `R_4`-avoiding permutation to a conforming permutation. -/
theorem isConformingPerm_r4ToConforming {π : PatternPerm} (hR4 : π.AvoidsPOP popR4) :
    IsConformingPerm (r4ToConforming π) := by
  have key : ∀ n (σ : PatternPerm), σ.size = n → σ.AvoidsPOP popR4 →
      IsConformingPerm (r4ToConforming σ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz hσR4
      by_cases h5 : 5 ≤ σ.size
      · have hdec := isSumDecomposable_of_avoids_popR4 h5 hσR4
        have hsp := splitLeftSumIndec_spec hdec
        let α := (splitLeftSumIndec σ hdec).1
        let β := (splitLeftSumIndec σ hdec).2
        have hpi : α.directSum β = σ := hsp.2
        have hR4' : (α.directSum β).AvoidsPOP popR4 := by rw [hpi]; exact hσR4
        have ⟨_, hβR4⟩ := (avoidsPOP_popR4_directSum_iff α β).mp hR4'
        have hα_mem : α ∈ leftR4Factors := left_factor_of_avoids_popR4 hR4' hsp.1
        have hα_conf : IsConformingPerm (if α = perm2413 then perm3142 else α) :=
          (mem_rightConformingFactors_props (swapLeft_mem hα_mem).1).2.1
        have hlt2 : β.size < n := by
          have hsz_sum : α.size + β.size = σ.size := by rw [← size_directSum, hpi]
          have := α.size_pos; omega
        have hβ_conf := ih β.size hlt2 β rfl hβR4
        rw [← hpi, r4ToConforming_directSum (by rw [hpi]; exact h5) hsp.1]
        exact (isConformingPerm_directSum_iff _ _).mpr ⟨hβ_conf, hα_conf⟩
      · rw [r4ToConforming_of_le_four (by omega)]
        have hpos := σ.size_pos
        rcases (by omega : σ.size ≤ 3 ∨ σ.size = 4) with h3 | h4
        · split_ifs with h2413
          · exact isConformingPerm_perm3142
          · exact isConformingPerm_of_size_le_three h3
        · exact isConformingPerm_swapLeft_of_size_four h4 hσR4
  exact key π.size π rfl hR4

theorem r4ToConforming_mem_conformingSet {n : ℕ} {π : PatternPerm}
    (hmem : π ∈ avoidsPOPOfSize n popR4) : r4ToConforming π ∈ conformingSet n := by
  rcases mem_avoidsPOPOfSize.mp hmem with ⟨hsz, hR4⟩
  exact mem_conformingSet.mpr
    ⟨by rw [size_r4ToConforming, hsz], isConformingPerm_r4ToConforming hR4⟩

/-- `conformingToR4` maps every conforming permutation to an `R_4`-avoiding permutation. -/
theorem avoidsPOP_conformingToR4 {π : PatternPerm} (hc : IsConformingPerm π) :
    (conformingToR4 π).AvoidsPOP popR4 := by
  have key : ∀ n (σ : PatternPerm), σ.size = n → IsConformingPerm σ →
      (conformingToR4 σ).AvoidsPOP popR4 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz hσc
      by_cases h5 : 5 ≤ σ.size
      · obtain ⟨β, hβ_mem, α, hα_mem, hpi⟩ :=
          right_factor_of_conforming h5 (mem_conformingSet.mpr ⟨rfl, hσc⟩)
        have hβ_props := mem_rightConformingFactors_props hβ_mem
        have hα_conf : IsConformingPerm α := (mem_conformingSet.mp hα_mem).2
        have hlt1 : α.size < n := by
          have hsz_sum : α.size + β.size = σ.size := by rw [← size_directSum, ← hpi]
          have := β.size_pos; omega
        have hα_R4 := ih α.size hlt1 α rfl hα_conf
        have hβ_R4 : (if β = perm3142 then perm2413 else β).AvoidsPOP popR4 :=
          (mem_leftR4Factors_props (swapRight_mem hβ_mem).1).2.1
        rw [hpi, conformingToR4_directSum (by rw [← hpi]; exact h5) hβ_props.1]
        exact (avoidsPOP_popR4_directSum_iff _ _).mpr ⟨hβ_R4, hα_R4⟩
      · rw [conformingToR4_of_le_four (by omega)]
        have hpos := σ.size_pos
        rcases (by omega : σ.size ≤ 3 ∨ σ.size = 4) with h3 | h4
        · split_ifs with h3142
          · exact avoidsPOP_popR4_perm2413
          · exact avoidsPOP_of_size_lt (by rw [size_popR4]; omega)
        · exact avoidsPOP_swapRight_of_size_four h4 hσc
  exact key π.size π rfl hc

theorem conformingToR4_mem_avoidsPOP {n : ℕ} {π : PatternPerm} (hmem : π ∈ conformingSet n) :
    conformingToR4 π ∈ avoidsPOPOfSize n popR4 := by
  rcases mem_conformingSet.mp hmem with ⟨hsz, hc⟩
  exact mem_avoidsPOPOfSize.mpr
    ⟨by rw [size_conformingToR4, hsz], avoidsPOP_conformingToR4 hc⟩

/-- Left inverse identity `θ⁻¹(θ(π)) = π` on `R_4`-avoiding permutations. -/
theorem conformingToR4_r4ToConforming {π : PatternPerm} (hR4 : π.AvoidsPOP popR4) :
    conformingToR4 (r4ToConforming π) = π := by
  have key : ∀ n (σ : PatternPerm), σ.size = n → σ.AvoidsPOP popR4 →
      conformingToR4 (r4ToConforming σ) = σ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz hσR4
      by_cases h5 : 5 ≤ σ.size
      · have hdec := isSumDecomposable_of_avoids_popR4 h5 hσR4
        have hsp := splitLeftSumIndec_spec hdec
        let α := (splitLeftSumIndec σ hdec).1
        let β := (splitLeftSumIndec σ hdec).2
        have hpi : α.directSum β = σ := hsp.2
        have hR4' : (α.directSum β).AvoidsPOP popR4 := by rw [hpi]; exact hσR4
        have ⟨_, hβR4⟩ := (avoidsPOP_popR4_directSum_iff α β).mp hR4'
        have hα_mem : α ∈ leftR4Factors := left_factor_of_avoids_popR4 hR4' hsp.1
        have hsw := swapLeft_mem hα_mem
        have hα'_ind : (if α = perm2413 then perm3142 else α).IsSumIrreducible :=
          (mem_rightConformingFactors_props hsw.1).1
        have hlt2 : β.size < n := by
          have hsz_sum : α.size + β.size = σ.size := by rw [← size_directSum, hpi]
          have := α.size_pos; omega
        have h5' : 5 ≤ ((r4ToConforming β).directSum
            (if α = perm2413 then perm3142 else α)).size := by
          rw [size_directSum, size_r4ToConforming]
          have hsz_sum : α.size + β.size = σ.size := by rw [← size_directSum, hpi]
          split_ifs with h2413
          · rw [h2413, size_perm2413] at hsz_sum; rw [size_perm3142]; omega
          · omega
        rw [← hpi, r4ToConforming_directSum (by rw [hpi]; exact h5) hsp.1,
          conformingToR4_directSum h5' hα'_ind, hsw.2, ih β.size hlt2 β rfl hβR4]
      · rw [r4ToConforming_of_le_four (by omega)]
        split_ifs with h2413
        · rw [conformingToR4_of_le_four (by rw [size_perm3142])]
          simp [h2413]
        · rw [conformingToR4_of_le_four (by omega)]
          split_ifs with h3142
          · exfalso; subst h3142; exact not_avoidsPOP_popR4_perm3142 hσR4
          · rfl
  exact key π.size π rfl hR4

/-- Right inverse identity `θ(θ⁻¹(π)) = π` on conforming permutations. -/
theorem r4ToConforming_conformingToR4 {π : PatternPerm} (hc : IsConformingPerm π) :
    r4ToConforming (conformingToR4 π) = π := by
  have key : ∀ n (σ : PatternPerm), σ.size = n → IsConformingPerm σ →
      r4ToConforming (conformingToR4 σ) = σ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz hσc
      by_cases h5 : 5 ≤ σ.size
      · obtain ⟨β, hβ_mem, α, hα_mem, hpi⟩ :=
          right_factor_of_conforming h5 (mem_conformingSet.mpr ⟨rfl, hσc⟩)
        have hβ_props := mem_rightConformingFactors_props hβ_mem
        have hα_conf : IsConformingPerm α := (mem_conformingSet.mp hα_mem).2
        have hsw := swapRight_mem hβ_mem
        have hβ'_ind : (if β = perm3142 then perm2413 else β).IsSumIrreducible :=
          (mem_leftR4Factors_props hsw.1).1
        have hlt1 : α.size < n := by
          have hsz_sum : α.size + β.size = σ.size := by rw [← size_directSum, ← hpi]
          have := β.size_pos; omega
        have h5' : 5 ≤ ((if β = perm3142 then perm2413 else β).directSum
            (conformingToR4 α)).size := by
          rw [size_directSum, size_conformingToR4]
          have hsz_sum : α.size + β.size = σ.size := by rw [← size_directSum, ← hpi]
          split_ifs with h3142
          · rw [h3142, size_perm3142] at hsz_sum; rw [size_perm2413]; omega
          · omega
        rw [hpi, conformingToR4_directSum (by rw [← hpi]; exact h5) hβ_props.1,
          r4ToConforming_directSum h5' hβ'_ind, hsw.2, ih α.size hlt1 α rfl hα_conf]
      · rw [conformingToR4_of_le_four (by omega)]
        split_ifs with h3142
        · rw [r4ToConforming_of_le_four (by rw [size_perm2413])]
          simp [h3142]
        · rw [r4ToConforming_of_le_four (by omega)]
          split_ifs with h2413
          · exfalso; subst h2413; exact not_isConformingPerm_perm2413 hσc
          · rfl
  exact key π.size π rfl hc

/-- Explicit repaired bijection `Av_n(R_4) ≃ 𝔖_n`. -/
def r4ToConformingEquiv (n : ℕ) : avoidsPOPOfSize n popR4 ≃ conformingSet n where
  toFun x := ⟨r4ToConforming x.val, r4ToConforming_mem_conformingSet x.prop⟩
  invFun y := ⟨conformingToR4 y.val, conformingToR4_mem_avoidsPOP y.prop⟩
  left_inv x := Subtype.ext (conformingToR4_r4ToConforming (mem_avoidsPOPOfSize.mp x.prop).2)
  right_inv y := Subtype.ext (r4ToConforming_conformingToR4 (mem_conformingSet.mp y.prop).2)

@[simp, grind =]
theorem r4ToConformingEquiv_apply (n : ℕ) (x : avoidsPOPOfSize n popR4) :
    ((r4ToConformingEquiv n x : conformingSet n) : PatternPerm) = r4ToConforming x.val := by
  rfl

@[simp, grind =]
theorem r4ToConformingEquiv_symm_apply (n : ℕ) (y : conformingSet n) :
    (((r4ToConformingEquiv n).symm y : avoidsPOPOfSize n popR4) : PatternPerm) =
      conformingToR4 y.val := by
  rfl

/-- Global repaired bijection between all $R_4$-avoiding permutations and all conforming
permutations. -/
def r4ToConformingEquivAll :
    {π : PatternPerm // π.AvoidsPOP popR4} ≃ {π : PatternPerm // IsConformingPerm π} where
  toFun x := ⟨r4ToConforming x.val, isConformingPerm_r4ToConforming x.prop⟩
  invFun y := ⟨conformingToR4 y.val, avoidsPOP_conformingToR4 y.prop⟩
  left_inv x := Subtype.ext (conformingToR4_r4ToConforming x.prop)
  right_inv y := Subtype.ext (r4ToConforming_conformingToR4 y.prop)

@[simp, grind =]
theorem r4ToConformingEquivAll_apply (x : {π : PatternPerm // π.AvoidsPOP popR4}) :
    ((r4ToConformingEquivAll x : {π : PatternPerm // IsConformingPerm π}) : PatternPerm) =
      r4ToConforming x.val := by
  rfl

@[simp, grind =]
theorem r4ToConformingEquivAll_symm_apply (y : {π : PatternPerm // IsConformingPerm π}) :
    ((r4ToConformingEquivAll.symm y : {π : PatternPerm // π.AvoidsPOP popR4}) : PatternPerm) =
      conformingToR4 y.val := by
  rfl

end Papers.arxiv_2101_12061
