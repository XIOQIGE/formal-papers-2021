module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron M. Adin, Yuval Roichman, "On characters
   of wreath products", arXiv:2107.11899, https://arxiv.org/abs/2107.11899, DOI:
   https://doi.org/10.5070/c62257894. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.WreathProduct.MurnaghanNakayama.AbelianCyclic
public import Papers.arxiv_2107_11899.BoundaryQuotient
public import Papers.arxiv_2107_11899.RowColorSign

import TauCeti.Combinatorics.Young.OfRowLens

/-!
# The Boundary Peeling Algorithm and Wreath Murnaghan–Nakayama Rule

This module formalizes the equivalence between rim-hook tileability and empty $r$-cores,
boundary peeling sequences, the modular zero-counting peeling sign $\epsilon(P)$, the bijection
between boundary peelings of $\varphi_r(\boldsymbol{\lambda})$ and $r$-partite ribbon tableaux
of shape $\boldsymbol{\lambda}$, Theorem 2.11, and the $r = 3$
benchmark peeling computation of Example 2.13 from Section 2.2 of Adin and Roichman,
*On characters of wreath products*.

## Main declarations

- `Papers.arxiv_2107_11899.isRimHookTileable_iff_hasEmptyCore`,
  `Papers.arxiv_2107_11899.hasEmptyCore_phiQuotient`,
  `Papers.arxiv_2107_11899.exists_phiQuotient_of_hasEmptyCore`:
  equivalence between $r$-ribbon tileability (`IsRimHookTileable r mu`) and having empty $r$-core
  in the James–Kerber $r$-abacus decomposition (`HasEmptyCore r mu`), identifying the image of
  $\varphi_r$ with partitions of empty $r$-core.
- `Papers.arxiv_2107_11899.BoundaryPeeling`,
  `Papers.arxiv_2107_11899.countZerosCongruentMod`,
  `Papers.arxiv_2107_11899.countZerosBetween`,
  `Papers.arxiv_2107_11899.rPeelingSign`,
  `Papers.arxiv_2107_11899.onePeelingSign`:
  padded boundary peeling sequences, modular and total intermediate zero counts, and peeling
  signs.
- `Papers.arxiv_2107_11899.boundaryPeelingEquivMultiRibbonTableau`,
  `Papers.arxiv_2107_11899.rPeelingSign_eq_prod_stepHeight`:
  canonical equivalence between boundary peelings of $\varphi_r(\boldsymbol{\lambda})$ and
  $r$-partite ribbon tableaux of shape $\boldsymbol{\lambda}$ matching peeling signs with
  ribbon heights.
- `Papers.arxiv_2107_11899.character_spechtKerberFDRepOfSize_cyclic_eq_sum_boundaryPeeling`,
  `Papers.arxiv_2107_11899.character_spechtKerberFDRepOfSize_commGroup_inr_eq_sum_boundaryPeeling`
  (Theorem 2.11 `\label{thm:MN_boundary}`): trivial-color wreath product characters as
  signed sums over boundary peelings.
- `Papers.arxiv_2107_11899.example_peelingAlgorithm_r3`:
  concrete verification of Example 2.13 ($r = 3$, $\lambda = (10, 6, 6, 6, 4, 1)$, modular zero
  counts $0, 1, 1, 1$, peeling sign $-1$).

## Source correspondence

- `main.tex` (Section 2.2 `\label{sec:peelings}`):
  - Remark 2.8: `isRimHookTileable_iff_hasEmptyCore`,
    `hasEmptyCore_phiQuotient`, `exists_phiQuotient_of_hasEmptyCore`.
  - Theorem 2.11: `BoundaryPeeling`, `countZerosCongruentMod`,
    `countZerosBetween`, `rPeelingSign`, `onePeelingSign`,
    `boundaryPeelingEquivMultiRibbonTableau`, `rPeelingSign_eq_prod_stepHeight`,
    `character_spechtKerberFDRepOfSize_cyclic_eq_sum_boundaryPeeling`,
    `character_spechtKerberFDRepOfSize_commGroup_inr_eq_sum_boundaryPeeling`.
  - Example 2.13: `example_peelingAlgorithm_r3`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11899

/-! ### 1. Equivalence of Rim-Hook Tileability and Empty $r$-Core -/

private theorem int_mul_add_eq_imp {r u q j₁ j₂ : ℤ} (hr : 0 < r)
    (hj₁0 : 0 ≤ j₁) (hj₁ : j₁ < r) (hj₂0 : 0 ≤ j₂) (hj₂ : j₂ < r)
    (h : r * u + j₁ = r * q + j₂) : u = q ∧ j₁ = j₂ := by
  rcases lt_trichotomy u q with hlt | rfl | hgt
  · have : r * (u + 1) ≤ r * q := Int.mul_le_mul_of_nonneg_left (by omega) hr.le
    linarith
  · exact ⟨rfl, by linarith⟩
  · have : r * (q + 1) ≤ r * u := Int.mul_le_mul_of_nonneg_left (by omega) hr.le
    linarith

private theorem shiftedBetaSet_add_box {ν : YoungDiagram} {c q : ℤ} {i₀ : ℕ}
    (hq1 : ν.intBetaNumber i₀ + c = q - 1) (hq_not : q ∉ ν.shiftedBetaSet c) :
    ∃ ν' : YoungDiagram, ν'.shiftedBetaSet c = (ν.shiftedBetaSet c \ {q - 1}) ∪ {q} := by
  have hi₀_prev : ∀ i₁, i₀ = i₁ + 1 → ν.rowLen i₀ < ν.rowLen i₁ := by
    rintro i₁ rfl
    have hle := ν.rowLen_anti i₁ (i₁ + 1) (Nat.le_succ i₁)
    by_contra hge
    apply hq_not
    rw [YoungDiagram.mem_shiftedBetaSet_iff]
    refine ⟨i₁, ?_⟩
    simp only [YoungDiagram.intBetaNumber_apply] at hq1 ⊢
    omega
  let n := max (ν.colLen 0) (i₀ + 1)
  let f : Fin n → ℕ := fun i ↦ if i.1 = i₀ then ν.rowLen i₀ + 1 else ν.rowLen i.1
  have hf : Antitone f := by
    intro a b hab
    dsimp only [f]
    rcases eq_or_lt_of_le (Fin.le_def.mp hab) with heq | hlt
    · simp [heq]
    · by_cases ha : a.1 = i₀
      · have hb : b.1 ≠ i₀ := by omega
        simp only [ha, ↓reduceIte, hb]
        have := ν.rowLen_anti i₀ b.1 (by omega)
        omega
      · by_cases hb : b.1 = i₀
        · simp only [ha, ↓reduceIte, hb]
          obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₀ = i₁ + 1 := ⟨i₀ - 1, by omega⟩
          have hlt1 := hi₀_prev i₁ hi₁
          have hle1 := ν.rowLen_anti a.1 i₁ (by omega)
          omega
        · simp only [ha, ↓reduceIte, hb]
          exact ν.rowLen_anti a.1 b.1 hab
  let ν' := YoungDiagram.ofRowLensFin f hf
  have hrow' : ∀ i : ℕ, ν'.rowLen i = if i = i₀ then ν.rowLen i₀ + 1 else ν.rowLen i := by
    intro i
    by_cases hin : i < n
    · have h := YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hin⟩
      simpa [ν', f] using h
    · have h := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.not_lt.mp hin)
      have hne : i ≠ i₀ := by omega
      have hν0 := ν.rowLen_eq_zero_of_colLen_le (by omega : ν.colLen 0 ≤ i)
      simpa [ν', hne, hν0] using h
  refine ⟨ν', ?_⟩
  ext z
  simp only [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff, YoungDiagram.intBetaNumber_apply, hrow']
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      right
      simp only [YoungDiagram.intBetaNumber_apply] at hq1
      omega
    · simp only [hi, ↓reduceIte]
      left
      refine ⟨⟨i, rfl⟩, fun hq1' ↦ hi ?_⟩
      have hinj := ν.strictAnti_intBetaNumber.injective
      have heq_β : ν.intBetaNumber i = ν.intBetaNumber i₀ := by
        simp only [YoungDiagram.intBetaNumber_apply] at hq1 ⊢
        omega
      exact hinj heq_β
  · rintro (⟨⟨i, rfl⟩, hne⟩ | rfl)
    · have hi : i ≠ i₀ := fun h ↦ hne (by
        subst h; simpa [YoungDiagram.intBetaNumber_apply] using hq1)
      exact ⟨i, by simp [hi]⟩
    · refine ⟨i₀, ?_⟩
      simp only [↓reduceIte]
      simp only [YoungDiagram.intBetaNumber_apply] at hq1
      omega

private theorem hasEmptyCore_of_isRimHook_of_hasEmptyCore {r : ℕ} (hr : 0 < r)
    {mu mu' : YoungDiagram} (hrim : mu.IsRimHook mu') (hcard : mu'.card + r = mu.card)
    (hcore' : HasEmptyCore r mu') : HasEmptyCore r mu := by
  obtain ⟨a, b, hab, hrows⟩ := hrim.exists_rimHookRows_eq_Icc
  have hb_col : b < mu.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
  let k := max (mu.colLen 0) (mu'.colLen 0) + 1
  have hbk : b < k := by omega
  let x : ℤ := mu.intBetaNumber a
  have hadd := hrim.card_add_betaNumber hrows hbk
  have h1 := mu'.betaNumber_eq_intBetaNumber_add hbk
  have h2 := mu.betaNumber_eq_intBetaNumber_add (hab.trans_lt hbk)
  have hxb : mu'.intBetaNumber b = x - (r : ℤ) := by dsimp only [x]; omega
  have hβ_range :
      Set.range mu'.intBetaNumber = (Set.range mu.intBetaNumber \ {x}) ∪ {x - (r : ℤ)} := by
    ext z
    simp only [Set.mem_range, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_or_ge i a with hia | hai
      · have hβ : mu'.betaNumber (k + i) i = mu.betaNumber (k + i) i :=
          YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
            (by rw [hrows, Finset.mem_Icc]; omega)
        have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
        have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
        have heq_i : mu'.intBetaNumber i = mu.intBetaNumber i := by omega
        rw [heq_i]
        exact Or.inl ⟨⟨i, rfl⟩, fun hxi ↦ by
          have : i = a := mu.strictAnti_intBetaNumber.injective hxi
          omega⟩
      · rcases lt_trichotomy i b with hib | rfl | hbi
        · have hβ := hrim.betaNumber_eq_betaNumber_succ hrows hai hib (by omega : b < k + i)
          have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i + 1 < k + i)
          have heq_i : mu'.intBetaNumber i = mu.intBetaNumber (i + 1) := by omega
          rw [heq_i]
          exact Or.inl ⟨⟨i + 1, rfl⟩, fun hxi ↦ by
            have : i + 1 = a := mu.strictAnti_intBetaNumber.injective hxi
            omega⟩
        · exact Or.inr hxb
        · have hβ : mu'.betaNumber (k + i) i = mu.betaNumber (k + i) i :=
            YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
              (by rw [hrows, Finset.mem_Icc]; omega)
          have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have heq_i : mu'.intBetaNumber i = mu.intBetaNumber i := by omega
          rw [heq_i]
          exact Or.inl ⟨⟨i, rfl⟩, fun hxi ↦ by
            have : i = a := mu.strictAnti_intBetaNumber.injective hxi
            omega⟩
    · rintro (⟨⟨i, rfl⟩, hne_x⟩ | rfl)
      · have hia_ne : i ≠ a := fun h ↦ hne_x (by subst h; rfl)
        rcases lt_or_ge i a with hia | hai
        · refine ⟨i, ?_⟩
          have hβ : mu'.betaNumber (k + i) i = mu.betaNumber (k + i) i :=
            YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
              (by rw [hrows, Finset.mem_Icc]; omega)
          have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
          omega
        · rcases le_or_gt i b with hib | hbi
          · refine ⟨i - 1, ?_⟩
            have hβ := hrim.betaNumber_eq_betaNumber_succ hrows (by omega : a ≤ i - 1)
              (by omega : i - 1 < b) (by omega : b < k + i)
            have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i - 1 < k + i)
            have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i - 1 + 1 < k + i)
            rw [show i - 1 + 1 = i by omega] at hβ h2'
            omega
          · refine ⟨i, ?_⟩
            have hβ : mu'.betaNumber (k + i) i = mu.betaNumber (k + i) i :=
              YoungDiagram.betaNumber_eq_of_notMem_rimHookRows hrim.le
                (by rw [hrows, Finset.mem_Icc]; omega)
            have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
            have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
            omega
      · exact ⟨b, hxb⟩
  have hr_pos : (0 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr hr
  have hx_not' : x ∉ Set.range mu'.intBetaNumber := by
    rw [hβ_range]
    rintro (⟨_, hne⟩ | heq)
    · exact hne rfl
    · rw [Set.mem_singleton_iff] at heq; linarith
  have hβ_mu :
      Set.range mu.intBetaNumber = (Set.range mu'.intBetaNumber \ {x - (r : ℤ)}) ∪ {x} := by
    ext z
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_cases hzx : z = x
      · exact Or.inr hzx
      · left
        refine ⟨?_, fun hzr ↦ ?_⟩
        · rw [hβ_range]; exact Or.inl ⟨hz, hzx⟩
        · have hzr_eq : z = x - (r : ℤ) := Set.mem_singleton_iff.mp hzr
          obtain ⟨i, rfl⟩ := hz
          rcases le_or_gt i a with hia | hai
          · have hanti : mu.intBetaNumber a ≤ mu.intBetaNumber i :=
              mu.strictAnti_intBetaNumber.antitone hia
            dsimp only [x] at hzr_eq; linarith
          · rcases le_or_gt i b with hib | hbi
            · have hβ := hrim.betaNumber_eq_betaNumber_succ hrows (by omega : a ≤ i - 1)
                (by omega : i - 1 < b) (by omega : b < k + i)
              have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i - 1 < k + i)
              have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i - 1 + 1 < k + i)
              rw [show i - 1 + 1 = i by omega] at hβ h2'
              have hanti : mu'.intBetaNumber b < mu'.intBetaNumber (i - 1) :=
                mu'.strictAnti_intBetaNumber (by omega : i - 1 < b)
              linarith
            · have hβ := @YoungDiagram.betaNumber_eq_of_notMem_rimHookRows mu mu' i (k + i)
                hrim.le (by rw [hrows, Finset.mem_Icc]; omega : i ∉ mu.rimHookRows mu')
              have h1' := mu'.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
              have h2' := mu.betaNumber_eq_intBetaNumber_add (by omega : i < k + i)
              have hanti : mu'.intBetaNumber i < mu'.intBetaNumber b :=
                mu'.strictAnti_intBetaNumber hbi
              linarith
    · rintro (⟨hz', hne⟩ | rfl)
      · rw [hβ_range] at hz'
        rcases hz' with ⟨hz, _⟩ | heq
        · exact hz
        · exact False.elim (hne heq)
      · exact ⟨a, rfl⟩
  let q : ℤ := x / (r : ℤ)
  have hrem_nn : 0 ≤ x % (r : ℤ) := Int.emod_nonneg x hr_pos.ne'
  have hrem_lt : (x % (r : ℤ)).toNat < r := by
    have := Int.emod_lt_of_pos x hr_pos; omega
  let j₀ : Fin r := ⟨(x % (r : ℤ)).toNat, hrem_lt⟩
  have hx_decomp : x = (r : ℤ) * q + (j₀.1 : ℤ) := by
    have htoNat : ((x % (r : ℤ)).toNat : ℤ) = x % (r : ℤ) := Int.toNat_of_nonneg hrem_nn
    dsimp only [q, j₀]
    rw [htoNat, Int.mul_ediv_add_emod]
  have hxr_decomp : x - (r : ℤ) = (r : ℤ) * (q - 1) + (j₀.1 : ℤ) := by linarith
  have hrun_eq : ∀ j : Fin r, j ≠ j₀ → mu.abacusRunner r j.1 = mu'.abacusRunner r j.1 := by
    intro j hj
    ext u
    simp only [YoungDiagram.mem_abacusRunner_iff, ← Set.mem_range, hβ_mu, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff]
    have hj1_0 : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg _
    have hj1 : (j.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j.2
    have hj0_0 : (0 : ℤ) ≤ (j₀.1 : ℤ) := Nat.cast_nonneg _
    have hj0 : (j₀.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j₀.2
    have hne1 : (r : ℤ) * u + (j.1 : ℤ) ≠ x - (r : ℤ) := by
      intro h
      rw [hxr_decomp] at h
      have hmod := (int_mul_add_eq_imp hr_pos hj1_0 hj1 hj0_0 hj0 h).2
      exact hj (Fin.ext (Int.ofNat.inj hmod))
    have hne2 : (r : ℤ) * u + (j.1 : ℤ) ≠ x := by
      intro h
      rw [hx_decomp] at h
      have hmod := (int_mul_add_eq_imp hr_pos hj1_0 hj1 hj0_0 hj0 h).2
      exact hj (Fin.ext (Int.ofNat.inj hmod))
    constructor
    · rintro (⟨hmem, _⟩ | heq)
      · exact hmem
      · exact False.elim (hne2 heq)
    · intro hmem
      exact Or.inl ⟨hmem, hne1⟩
  have hrun_j₀ :
      mu.abacusRunner r j₀.1 = (mu'.abacusRunner r j₀.1 \ {q - 1}) ∪ {q} := by
    ext u
    simp only [YoungDiagram.mem_abacusRunner_iff, ← Set.mem_range, hβ_mu, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff]
    have hj0_0 : (0 : ℤ) ≤ (j₀.1 : ℤ) := Nat.cast_nonneg _
    have hj0 : (j₀.1 : ℤ) < (r : ℤ) := Nat.cast_lt.mpr j₀.2
    have heq1 : (r : ℤ) * u + (j₀.1 : ℤ) = x - (r : ℤ) ↔ u = q - 1 := by
      rw [hxr_decomp]
      exact ⟨fun h ↦ (int_mul_add_eq_imp hr_pos hj0_0 hj0 hj0_0 hj0 h).1,
        fun h ↦ by rw [h]⟩
    have heq2 : (r : ℤ) * u + (j₀.1 : ℤ) = x ↔ u = q := by
      rw [hx_decomp]
      exact ⟨fun h ↦ (int_mul_add_eq_imp hr_pos hj0_0 hj0 hj0_0 hj0 h).1,
        fun h ↦ by rw [h]⟩
    rw [heq1, heq2]
  have hq1_mem : q - 1 ∈ mu'.abacusRunner r j₀.1 := by
    rw [YoungDiagram.mem_abacusRunner_iff]
    exact ⟨b, by rw [hxb, hxr_decomp]⟩
  have hq_not : q ∉ mu'.abacusRunner r j₀.1 := by
    rw [YoungDiagram.mem_abacusRunner_iff]
    rintro ⟨i, hi⟩
    exact hx_not' ⟨i, by rw [hi, ← hx_decomp]⟩
  let c := mu'.pAbacusCharge r hr
  let ν' := (mu'.pCoreQuotientEquiv r hr).2
  have hrun_ν' : ∀ j : Fin r, mu'.abacusRunner r j.1 = (ν' j).shiftedBetaSet (c j) :=
    fun j ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv r hr mu' j
  have hrun_bot : ∀ j : Fin r,
      (⊥ : YoungDiagram).abacusRunner r j.1 = (⊥ : YoungDiagram).shiftedBetaSet (c j) := by
    intro j
    have h := YoungDiagram.abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot r hr mu' j
    rwa [hcore'.2] at h
  rw [hrun_ν' j₀] at hq1_mem hq_not hrun_j₀
  obtain ⟨i₀, hi₀⟩ := YoungDiagram.mem_shiftedBetaSet_iff.mp hq1_mem
  obtain ⟨ν_new, hν_new⟩ := shiftedBetaSet_add_box hi₀ hq_not
  refine ⟨hr, ?_⟩
  have hpq : mu.pCoreQuotientEquiv r hr =
      (⟨⊥, YoungDiagram.isCore_bot r⟩, Function.update ν' j₀ ν_new) := by
    rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
    refine ⟨c, fun j ↦ ?_, hrun_bot⟩
    dsimp only
    rcases eq_or_ne j j₀ with rfl | hj
    · simp only [Function.update_self, hrun_j₀, hν_new]
    · rw [Function.update_of_ne hj, hrun_eq j hj, hrun_ν' j]
  exact congrArg (fun p ↦ (p.1 : YoungDiagram)) hpq

/-- **Equivalence between rim-hook tileability and empty $r$-cores**: for every $0 < r$ and
every Young diagram `mu`, `mu` admits a tiling by $r$-ribbons (`IsRimHookTileable r mu`) if and
only if its $r$-core in the James–Kerber $r$-abacus decomposition is empty (`HasEmptyCore r mu`).
-/
theorem isRimHookTileable_iff_hasEmptyCore {r : ℕ} (hr : 0 < r) (mu : YoungDiagram) :
    IsRimHookTileable r mu ↔ HasEmptyCore r mu := by
  constructor
  · rintro ⟨t, T, hT⟩
    induction t generalizing mu with
    | zero =>
      rw [(YoungDiagram.ribbonTableauZeroEquiv mu T).down]
      exact hasEmptyCore_bot hr
    | succ t ih =>
      let p := YoungDiagram.ribbonTableauSuccEquiv mu t T
      have hcore' : HasEmptyCore r p.1.1 := ih p.1.1 p.2 fun i ↦ by
        simpa [p] using hT i.castSucc
      have hrim : mu.IsRimHook p.1.1 := YoungDiagram.mem_rimHookSubdiagrams.mp p.1.2
      have hcard : p.1.1.card + r = mu.card := by
        have hp1 : p.1.1 = T.chain (Fin.last t).castSucc :=
          YoungDiagram.ribbonTableauSuccEquiv_fst_coe mu t T
        have hstep : T.stepLen (Fin.last t) = mu.card - p.1.1.card := by
          rw [YoungDiagram.RibbonTableau.stepLen_def, Fin.succ_last, T.chain_last, hp1]
        have hlt := hrim.card_lt
        have hlast := hT (Fin.last t)
        omega
      exact hasEmptyCore_of_isRimHook_of_hasEmptyCore hr hrim hcard hcore'
  · generalize hn : mu.card = n
    induction n using Nat.strong_induction_on generalizing mu with
    | ind n ih =>
      intro hcore
      by_cases hbot : mu = ⊥
      · subst hbot
        exact ⟨0, (YoungDiagram.ribbonTableauZeroEquiv ⊥).symm ⟨rfl⟩, fun i ↦ Fin.elim0 i⟩
      · obtain ⟨mu', hrim, hcard, hcore'⟩ := exists_rimHook_of_hasEmptyCore_ne_bot hcore hbot
        obtain ⟨t, T, hT⟩ := ih mu'.card (by omega) mu' rfl hcore'
        let p : Σ ν : mu.rimHookSubdiagrams, ν.1.RibbonTableau t :=
          ⟨⟨mu', YoungDiagram.mem_rimHookSubdiagrams.mpr hrim⟩, T⟩
        refine ⟨t + 1, (YoungDiagram.ribbonTableauSuccEquiv mu t).symm p, fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [p, YoungDiagram.stepLen_ribbonTableauSuccEquiv_symm_last]
          omega
        · simp [p, hT i']

/-- Every diagram in the image of $\varphi_r$ has empty $r$-core (`HasEmptyCore r`). -/
theorem hasEmptyCore_phiQuotient {r : ℕ} (hr : 0 < r) (lam : MultiPartition r) :
    HasEmptyCore r (phiQuotient lam) :=
  (isRimHookTileable_iff_hasEmptyCore hr _).mp (isRimHookTileable_phiQuotient hr lam)

/-- Every diagram with empty $r$-core (`HasEmptyCore r`) lies in the image of $\varphi_r$. -/
theorem exists_phiQuotient_of_hasEmptyCore {r : ℕ} (hr : 0 < r) {mu : YoungDiagram}
    (h : HasEmptyCore r mu) :
    ∃ lam : MultiPartition r, phiQuotient lam = mu :=
  exists_phiQuotient_of_isRimHookTileable hr ((isRimHookTileable_iff_hasEmptyCore hr mu).mpr h)

/-! ### 2. Padded Boundary Peeling Sequences and Modular Zero Counts -/

/-- A **$K$-padded boundary peeling sequence** of shape `lam` and step composition `μ : Fin t → ℕ`:
a chain `⊥ = λ⁽⁰⁾ ⊂ λ⁽¹⁾ ⊂ ⋯ ⊂ λ⁽ᵗ⁾ = lam` together with swap positions `pos : Fin t → ℕ` such
that at each step `i : Fin t`, `λ⁽ⁱ⁾` is obtained from `λ⁽ⁱ⁺¹⁾` by swapping `true` at `pos i`
with `false` at `pos i + r * μ i` in `paddedBoundarySeq (chain i.succ) K`. -/
@[ext]
structure BoundaryPeeling (r t K : ℕ) (lam : YoungDiagram) (μ : Fin t → ℕ) where
  /-- The chain `⊥ = λ⁽⁰⁾ ⊂ λ⁽¹⁾ ⊂ ⋯ ⊂ λ⁽ᵗ⁾ = lam` of Young diagrams. -/
  chain : Fin (t + 1) → YoungDiagram
  /-- The chain begins at `⊥`. -/
  chain_zero : chain 0 = ⊥
  /-- The chain terminates at `lam`. -/
  chain_last : chain (Fin.last t) = lam
  /-- Swap positions `q_i` in the `K`-padded boundary sequences. -/
  pos : Fin t → ℕ
  /-- Each step `i : Fin t` is a padded boundary peeling step of length `r * μ i` at `pos i`. -/
  isStep : ∀ i : Fin t,
    IsPaddedBoundaryPeelingStep (chain i.succ) (chain i.castSucc) K (r * μ i) (pos i)

attribute [scoped simp, scoped grind =] BoundaryPeeling.chain_zero BoundaryPeeling.chain_last

/-- Decidable equality on `BoundaryPeeling r t K lam μ` via its chain and swap positions. -/
instance instDecidableEqBoundaryPeeling (r t K : ℕ) (lam : YoungDiagram) (μ : Fin t → ℕ) :
    DecidableEq (BoundaryPeeling r t K lam μ) :=
  fun P₁ P₂ ↦ decidable_of_iff (P₁.chain = P₂.chain ∧ P₁.pos = P₂.pos)
    ⟨fun ⟨hc, hp⟩ ↦ BoundaryPeeling.ext hc hp, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

/-- Transport a boundary peeling sequence along an equality of target shapes. -/
@[expose] def BoundaryPeeling.castShape {r t K : ℕ} {lam₁ lam₂ : YoungDiagram} {μ : Fin t → ℕ}
    (h : lam₁ = lam₂) (P : BoundaryPeeling r t K lam₁ μ) :
    BoundaryPeeling r t K lam₂ μ where
  chain := P.chain
  chain_zero := P.chain_zero
  chain_last := P.chain_last.trans h
  pos := P.pos
  isStep := P.isStep

/-- Defining equation for `BoundaryPeeling.castShape`. -/
theorem BoundaryPeeling.castShape_def {r t K : ℕ} {lam₁ lam₂ : YoungDiagram} {μ : Fin t → ℕ}
    (h : lam₁ = lam₂) (P : BoundaryPeeling r t K lam₁ μ) :
    P.castShape h = ⟨P.chain, P.chain_zero, P.chain_last.trans h, P.pos, P.isStep⟩ := rfl

@[simp, grind =]
theorem BoundaryPeeling.chain_castShape {r t K : ℕ} {lam₁ lam₂ : YoungDiagram} {μ : Fin t → ℕ}
    (h : lam₁ = lam₂) (P : BoundaryPeeling r t K lam₁ μ) :
    (P.castShape h).chain = P.chain := rfl

@[simp, grind =]
theorem BoundaryPeeling.pos_castShape {r t K : ℕ} {lam₁ lam₂ : YoungDiagram} {μ : Fin t → ℕ}
    (h : lam₁ = lam₂) (P : BoundaryPeeling r t K lam₁ μ) :
    (P.castShape h).pos = P.pos := rfl

private def boundaryPeelingToRibbonTableau {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) :
    {T : lam.RibbonTableau t // T.stepLen = fun i ↦ r * μ i} :=
  ⟨{ chain := P.chain
     chain_zero := P.chain_zero
     chain_last := P.chain_last
     isRimHook_step := fun i ↦ (exists_rows_of_isPaddedBoundaryPeelingStep (P.isStep i)).2.1 },
   funext fun i ↦ by
     rw [YoungDiagram.RibbonTableau.stepLen_def]
     exact (exists_rows_of_isPaddedBoundaryPeelingStep (P.isStep i)).2.2.1⟩

private theorem colLen_chain_le_of_ribbonTableau {lam : YoungDiagram} {t K : ℕ}
    (hk : lam.colLen 0 ≤ K) (T : lam.RibbonTableau t) (j : Fin (t + 1)) :
    (T.chain j).colLen 0 ≤ K := by
  obtain ⟨m, hm⟩ := j
  suffices H : ∀ (d : ℕ) (m : ℕ) (hm : m + d = t),
      (T.chain ⟨m, by omega⟩).colLen 0 ≤ K from H (t - m) m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm
    have hlast : (⟨m, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp; omega)
    rw [hlast, T.chain_last]
    exact hk
  | succ d ih =>
    intro m hm
    have hstep := T.isRimHook_step ⟨m, by omega⟩
    have hle1 : (T.chain ⟨m, by omega⟩).colLen 0 ≤ (T.chain ⟨m + 1, by omega⟩).colLen 0 :=
      YoungDiagram.colLen_le_of_le hstep.le 0
    exact hle1.trans (ih (m + 1) (by omega))

private noncomputable def ribbonTableauToBoundaryPeeling {r t K : ℕ} {lam : YoungDiagram}
    {μ : Fin t → ℕ} (hk : lam.colLen 0 ≤ K)
    (T : {T : lam.RibbonTableau t // T.stepLen = fun i ↦ r * μ i}) :
    BoundaryPeeling r t K lam μ :=
  have hex : ∀ i : Fin t, ∃ q : ℕ,
      IsPaddedBoundaryPeelingStep (T.1.chain i.succ) (T.1.chain i.castSucc) K (r * μ i) q := by
    intro i
    have hlen := congrFun T.2 i
    rw [YoungDiagram.RibbonTableau.stepLen_def] at hlen
    exact (isPaddedBoundaryPeelingStep_iff_isRimHook
      (colLen_chain_le_of_ribbonTableau hk T.1 i.succ)).mpr ⟨T.1.isRimHook_step i, hlen⟩
  { chain := T.1.chain
    chain_zero := T.1.chain_zero
    chain_last := T.1.chain_last
    pos := fun i ↦ (hex i).choose
    isStep := fun i ↦ (hex i).choose_spec }

/-- Canonical equivalence between `BoundaryPeeling r t K lam μ` and single-diagram ribbon tableaux
of shape `lam` with step lengths `fun i ↦ r * μ i` whenever `lam.colLen 0 ≤ K`. -/
noncomputable def boundaryPeelingEquivRibbonTableau {r t K : ℕ} {lam : YoungDiagram}
    {μ : Fin t → ℕ} (hk : lam.colLen 0 ≤ K) :
    BoundaryPeeling r t K lam μ ≃
      {T : lam.RibbonTableau t // T.stepLen = fun i ↦ r * μ i} where
  toFun := boundaryPeelingToRibbonTableau
  invFun := ribbonTableauToBoundaryPeeling hk
  left_inv P := by
    refine BoundaryPeeling.ext rfl (funext fun i ↦ ?_)
    have huniq := existsUnique_isPaddedBoundaryPeelingStep_of_isRimHook
      (colLen_chain_le_of_ribbonTableau hk (boundaryPeelingToRibbonTableau P).1 i.succ)
      (P.isStep i |> exists_rows_of_isPaddedBoundaryPeelingStep |>.2.1)
      (P.isStep i |> exists_rows_of_isPaddedBoundaryPeelingStep |>.2.2.1)
    exact huniq.unique ((ribbonTableauToBoundaryPeeling hk
      (boundaryPeelingToRibbonTableau P)).isStep i) (P.isStep i)
  right_inv T := Subtype.ext (YoungDiagram.RibbonTableau.ext rfl)

/-- Constructive `Fintype` instance on `BoundaryPeeling r t K lam μ`. -/
noncomputable instance instFintypeBoundaryPeeling (r t K : ℕ) (lam : YoungDiagram) (μ : Fin t → ℕ) :
    Fintype (BoundaryPeeling r t K lam μ) :=
  if hk : lam.colLen 0 ≤ K then
    Fintype.ofEquiv _ (boundaryPeelingEquivRibbonTableau hk).symm
  else
    @Fintype.ofIsEmpty _ ⟨fun P ↦ hk <| by
      cases t with
      | zero =>
        have hbot : lam = ⊥ := P.chain_last.symm.trans P.chain_zero
        rw [hbot]; simp
      | succ t' =>
        have hs := (P.isStep (Fin.last t')).1
        rw [Fin.succ_last, P.chain_last] at hs
        exact hs⟩

/-- Number of `false` entries in `s` strictly between `a` and `b` (`a < p < b`). -/
@[expose] def countZerosBetween (s : List Bool) (a b : ℕ) : ℕ :=
  ((Finset.Ioo a b).filter fun p ↦ s.getD p true = false).card

/-- Definitional equation for `countZerosBetween`. -/
theorem countZerosBetween_def (s : List Bool) (a b : ℕ) :
    countZerosBetween s a b = ((Finset.Ioo a b).filter fun p ↦ s.getD p true = false).card := rfl

/-- Number of `false` entries in `s` strictly between `a` and `b` (`a < p < b`) whose index `p`
satisfies `p % r = a % r` (Step (4) of Theorem 2.11). -/
@[expose] def countZerosCongruentMod (r : ℕ) (s : List Bool) (a b : ℕ) : ℕ :=
  ((Finset.Ioo a b).filter fun p ↦ p % r = a % r ∧ s.getD p true = false).card

/-- Definitional equation for `countZerosCongruentMod`. -/
theorem countZerosCongruentMod_def (r : ℕ) (s : List Bool) (a b : ℕ) :
    countZerosCongruentMod r s a b =
      ((Finset.Ioo a b).filter fun p ↦ p % r = a % r ∧ s.getD p true = false).card := rfl

/-- For `r = 1`, `countZerosCongruentMod 1 s a b` coincides with `countZerosBetween s a b`. -/
@[simp, grind =]
theorem countZerosCongruentMod_one (s : List Bool) (a b : ℕ) :
    countZerosCongruentMod 1 s a b = countZerosBetween s a b := by
  simp [countZerosCongruentMod_def, countZerosBetween_def, Nat.mod_one]

private theorem count_false_eq_card_filter_range : ∀ (l : List Bool),
    l.count false = ((Finset.range l.length).filter fun k ↦ l.getD k true = false).card
  | [] => by simp
  | b :: xs => by
    have hshift :
        ((Finset.range (xs.length + 1)).filter fun k ↦ (b :: xs).getD k true = false) =
          (if b = false then {0} else ∅) ∪
            ((Finset.range xs.length).filter fun k ↦ xs.getD k true = false).map
              ⟨(· + 1), Nat.succ_injective⟩ := by
      ext k; cases k <;> cases b <;> simp
    simp only [List.count_cons, List.length_cons, hshift]
    cases b <;> simp [count_false_eq_card_filter_range xs, Nat.add_comm]

/-- For `a < b`, `countZerosBetween s a b` equals `((s.drop (a + 1)).take (b - a - 1)).count false`.
-/
theorem countZerosBetween_eq_count_false_drop_take (s : List Bool) {a b : ℕ} (hab : a < b) :
    countZerosBetween s a b = ((s.drop (a + 1)).take (b - a - 1)).count false := by
  rw [countZerosBetween_def]
  let l := (s.drop (a + 1)).take (b - a - 1)
  have hlen : l.length = min (b - a - 1) (s.length - (a + 1)) := by simp [l]
  rw [count_false_eq_card_filter_range l]
  refine Finset.card_bij (fun p _ ↦ p - (a + 1)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
    have hps : p < s.length := by
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hge)] at hp
      cases hp.2
    simp only [Finset.mem_filter, Finset.mem_range, hlen]
    refine ⟨by omega, ?_⟩
    have hget : l.getD (p - (a + 1)) true = s.getD p true := by
      dsimp only [l]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
        List.getD_eq_getElem s true hps]
      congr 1; omega
    rw [hget]; exact hp.2
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hp₁ hp₂
    omega
  · simp only [Finset.mem_filter, Finset.mem_range, hlen] at hk
    refine ⟨a + 1 + k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hget : l.getD k true = s.getD (a + 1 + k) true := by
      dsimp only [l]
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk.1), List.getElem_take,
        List.getElem_drop, List.getD_eq_getElem s true (by omega)]
    rw [← hget]; exact hk.2

/-- Sign contribution `(-1 : ℤ) ^ countZerosCongruentMod r ...` of step `i` in a boundary peeling
`P` (Step (4) of Theorem 2.11). -/
@[expose] def BoundaryPeeling.stepSign {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) (i : Fin t) : ℤ :=
  (-1 : ℤ) ^ countZerosCongruentMod r (paddedBoundarySeq (P.chain i.succ) K)
    (P.pos i) (P.pos i + r * μ i)

/-- Definitional equation for `BoundaryPeeling.stepSign`. -/
theorem BoundaryPeeling.stepSign_def {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) (i : Fin t) :
    P.stepSign i = (-1 : ℤ) ^ countZerosCongruentMod r (paddedBoundarySeq (P.chain i.succ) K)
      (P.pos i) (P.pos i + r * μ i) := rfl

/-- Total $r$-peeling sign $\epsilon(P) = \prod_{i} \mathrm{stepSign}(P, i) \in \{1, -1\}$ of a
boundary peeling `P`. -/
@[expose] def rPeelingSign {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) : ℤ :=
  ∏ i : Fin t, P.stepSign i

/-- Definitional equation for `rPeelingSign`. -/
theorem rPeelingSign_def {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) :
    rPeelingSign P = ∏ i : Fin t, P.stepSign i := rfl

/-- Uncolored $1$-peeling sign contribution at step `i` (`countZerosBetween`). -/
@[expose] def BoundaryPeeling.oneStepSign {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) (i : Fin t) : ℤ :=
  (-1 : ℤ) ^ countZerosBetween (paddedBoundarySeq (P.chain i.succ) K)
    (P.pos i) (P.pos i + r * μ i)

/-- Definitional equation for `BoundaryPeeling.oneStepSign`. -/
theorem BoundaryPeeling.oneStepSign_def {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) (i : Fin t) :
    P.oneStepSign i = (-1 : ℤ) ^ countZerosBetween (paddedBoundarySeq (P.chain i.succ) K)
      (P.pos i) (P.pos i + r * μ i) := rfl

/-- Total uncolored $1$-peeling sign $\prod_{i} (-1)^{\mathrm{countZerosBetween}(\dots)}$ of a
boundary peeling `P`. -/
@[expose] def onePeelingSign {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) : ℤ :=
  ∏ i : Fin t, P.oneStepSign i

/-- Definitional equation for `onePeelingSign`. -/
theorem onePeelingSign_def {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) :
    onePeelingSign P = ∏ i : Fin t, P.oneStepSign i := rfl

/-- Reinterpret a `BoundaryPeeling r t K lam μ` as a `1`-peeling with step lengths
`fun i ↦ r * μ i`. -/
@[expose] def BoundaryPeeling.toOnePeeling {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) :
    BoundaryPeeling 1 t K lam (fun i ↦ r * μ i) where
  chain := P.chain
  chain_zero := P.chain_zero
  chain_last := P.chain_last
  pos := P.pos
  isStep := fun i ↦ by simpa [one_mul] using P.isStep i

@[simp, grind =]
theorem rPeelingSign_toOnePeeling {r t K : ℕ} {lam : YoungDiagram} {μ : Fin t → ℕ}
    (P : BoundaryPeeling r t K lam μ) :
    rPeelingSign P.toOnePeeling = onePeelingSign P := by
  rw [rPeelingSign_def, onePeelingSign_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [BoundaryPeeling.stepSign_def, BoundaryPeeling.oneStepSign_def, BoundaryPeeling.toOnePeeling]

/-! ### 3. Bijection Between Boundary Peelings and $r$-Partite Ribbon Tableaux -/

private theorem getD_paddedBoundarySeq_eq_false_iff {mu : YoungDiagram} {N p : ℕ}
    (hN : mu.colLen 0 ≤ N) :
    (paddedBoundarySeq mu N).getD p true = false ↔
      ∃ i < N, mu.betaNumber N i = p := by
  by_cases hp : p < (paddedBoundarySeq mu N).length
  · rw [List.getD_eq_getElem _ _ hp, getElem_paddedBoundarySeq_eq_false_iff hN hp]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hp), Option.getD_none]
    refine ⟨by simp, fun ⟨i, hi, heq⟩ ↦ False.elim (hp ?_)⟩
    rw [← heq, length_paddedBoundarySeq hN, YoungDiagram.betaNumber_def]
    have := mu.rowLen_anti 0 i (Nat.zero_le i); omega

private theorem getD_paddedBoundarySeq_phiQuotient {r K : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K)
    (j : Fin r) (s : ℕ) :
    (paddedBoundarySeq (phiQuotient blam) (r * K)).getD (r * s + j.1) true =
      (paddedBoundarySeq (blam j) K).getD s true := by
  have hphi := betaNumber_phiQuotient_image hr blam hK
  refine Bool.eq_iff_iff.mpr ?_
  have hiff1 : (paddedBoundarySeq (phiQuotient blam) (r * K)).getD (r * s + j.1) true = true ↔
      ¬ ((paddedBoundarySeq (phiQuotient blam) (r * K)).getD (r * s + j.1) true = false) := by
    cases (paddedBoundarySeq (phiQuotient blam) (r * K)).getD (r * s + j.1) true <;> simp
  have hiff2 : (paddedBoundarySeq (blam j) K).getD s true = true ↔
      ¬ ((paddedBoundarySeq (blam j) K).getD s true = false) := by
    cases (paddedBoundarySeq (blam j) K).getD s true <;> simp
  rw [hiff1, hiff2, not_iff_not, getD_paddedBoundarySeq_eq_false_iff hphi.1,
    getD_paddedBoundarySeq_eq_false_iff (hK j)]
  constructor
  · rintro ⟨idx, hidx, heq⟩
    have hmem : r * s + j.1 ∈ (Finset.univ : Finset (Fin (r * K))).image
        (fun idx : Fin (r * K) ↦ (phiQuotient blam).betaNumber (r * K) idx.1) :=
      Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, heq⟩
    rw [hphi.2, Finset.mem_image] at hmem
    obtain ⟨⟨j', i'⟩, _, heq'⟩ := hmem
    dsimp only at heq'
    have hmod := congrArg (· % r) heq'
    simp only [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j'.2,
      Nat.mod_eq_of_lt j.2] at hmod
    have hj_eq : j' = j := Fin.ext hmod
    subst hj_eq
    have hmul : r * (blam j').betaNumber K i'.1 = r * s := by omega
    exact ⟨i'.1, i'.2, Nat.eq_of_mul_eq_mul_left hr hmul⟩
  · rintro ⟨i, hi, rfl⟩
    have hmem : r * (blam j).betaNumber K i + j.1 ∈
        (Finset.univ : Finset (Fin r × Fin K)).image
          (fun p : Fin r × Fin K ↦ r * (blam p.1).betaNumber K p.2.1 + p.1.1) :=
      Finset.mem_image.mpr ⟨(j, ⟨i, hi⟩), Finset.mem_univ _, rfl⟩
    rw [← hphi.2, Finset.mem_image] at hmem
    obtain ⟨idx, _, heq⟩ := hmem
    exact ⟨idx.1, idx.2, heq⟩

/-- **Modular zero count equals component rim-hook height**: when peeling an `m`-rim hook from
`blam j` at position `q₀` corresponds to peeling an `(r * m)`-rim hook from `phiQuotient blam`
at `r * q₀ + j`, the modular zero count `countZerosCongruentMod` equals `(blam j).rimHookHeight nu`.
-/
theorem countZerosCongruentMod_phiQuotient_eq_rimHookHeight {r K m q₀ : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K)
    {j : Fin r} {nu : YoungDiagram}
    (hstep₀ : IsPaddedBoundaryPeelingStep (blam j) nu K m q₀) :
    countZerosCongruentMod r (paddedBoundarySeq (phiQuotient blam) (r * K))
      (r * q₀ + j.1) ((r * q₀ + j.1) + r * m) =
      (blam j).rimHookHeight nu := by
  have hm : 0 < m := hstep₀.2.1
  have hsub : q₀ + m - q₀ - 1 = m - 1 := by omega
  have hj_mod : (r * q₀ + j.1) % r = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  rw [rimHookHeight_eq_count_false_between hstep₀, ← hsub,
    ← countZerosBetween_eq_count_false_drop_take (paddedBoundarySeq (blam j) K)
      (by omega : q₀ < q₀ + m), countZerosCongruentMod_def, countZerosBetween_def]
  refine Finset.card_bij (fun p _ ↦ p / r) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun s hs ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hp ⊢
    obtain ⟨⟨hp1, hp2⟩, hmod, hget⟩ := hp
    rw [hj_mod] at hmod
    have hp_eq : p = r * (p / r) + j.1 := by rw [← hmod]; exact (Nat.div_add_mod p r).symm
    refine ⟨⟨by nlinarith [j.2], by nlinarith [j.2]⟩, ?_⟩
    rwa [hp_eq, getD_paddedBoundarySeq_phiQuotient hr blam hK j (p / r)] at hget
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hp₁ hp₂
    have h1 : p₁ = r * (p₁ / r) + j.1 := by
      rw [← hj_mod, ← hp₁.2.1]; exact (Nat.div_add_mod p₁ r).symm
    have h2 : p₂ = r * (p₂ / r) + j.1 := by
      rw [← hj_mod, ← hp₂.2.1]; exact (Nat.div_add_mod p₂ r).symm
    rw [h1, h2, h]
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hs ⊢
    have hp_mod : (r * s + j.1) % r = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    refine ⟨r * s + j.1, ⟨⟨by nlinarith, by nlinarith⟩, hp_mod.trans hj_mod.symm, ?_⟩, ?_⟩
    · rw [getD_paddedBoundarySeq_phiQuotient hr blam hK j s]; exact hs.2
    · rw [Nat.mul_add_div hr, Nat.div_eq_of_lt j.2, add_zero]

private theorem sigma_plift_ext {α : Type*} (P : α → Prop) {a b : α}
    (hab : a = b) (ha : PLift (P a)) (hb : PLift (P b)) :
    (⟨a, ha⟩ : Σ x : α, PLift (P x)) = ⟨b, hb⟩ := by
  subst hab; exact congrArg (Sigma.mk a) (Subsingleton.elim ha hb)

private theorem sigma_plift_prod_ext {α : Type*} (P : α → Prop) (β : α → Type*)
    {a b : α} (hab : a = b) (ha : PLift (P a)) (hb : PLift (P b))
    (ya : β a) (yb : β b) (hy : hab ▸ ya = yb) :
    (⟨a, (ha, ya)⟩ : Σ x : α, PLift (P x) × β x) = ⟨b, (hb, yb)⟩ := by
  subst hab
  exact congrArg (Sigma.mk a) (Prod.ext (Subsingleton.elim ha hb) hy)

private theorem ndrec_prod_fst_boundaryPeeling {r t K : ℕ} {p₁ p₂ : YoungDiagram × ℕ}
    {μ : Fin t → ℕ} (h : p₁ = p₂) (P : BoundaryPeeling r t K p₁.1 μ) :
    (h ▸ P).chain = P.chain ∧ (h ▸ P).pos = P.pos := by
  cases h; exact ⟨rfl, rfl⟩

private def boundaryPeelingZeroEquiv (r K : ℕ) (lam : YoungDiagram) (μ : Fin 0 → ℕ) :
    BoundaryPeeling r 0 K lam μ ≃ PLift (lam = ⊥) where
  toFun P := ⟨P.chain_last.symm.trans P.chain_zero⟩
  invFun h :=
    { chain := fun _ ↦ ⊥, chain_zero := rfl, chain_last := h.down.symm,
      pos := fun i ↦ Fin.elim0 i, isStep := fun i ↦ Fin.elim0 i }
  left_inv P := BoundaryPeeling.ext
    (funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; exact P.chain_zero.symm)
    (funext fun i ↦ Fin.elim0 i)
  right_inv _ := Subsingleton.elim _ _

private def boundaryPeelingSuccEquiv (r t K : ℕ) (lam : YoungDiagram) (μ : Fin (t + 1) → ℕ) :
    BoundaryPeeling r (t + 1) K lam μ ≃
      Σ (p : YoungDiagram × ℕ),
        PLift (IsPaddedBoundaryPeelingStep lam p.1 K (r * μ (Fin.last t)) p.2) ×
          BoundaryPeeling r t K p.1 (fun i ↦ μ i.castSucc) where
  toFun P :=
    ⟨(P.chain (Fin.last t).castSucc, P.pos (Fin.last t)),
      ⟨by have h := P.isStep (Fin.last t); rwa [Fin.succ_last, P.chain_last] at h⟩,
      { chain := fun k ↦ P.chain k.castSucc, chain_zero := P.chain_zero, chain_last := rfl,
        pos := fun i ↦ P.pos i.castSucc, isStep := fun i ↦ P.isStep i.castSucc }⟩
  invFun x :=
    { chain := Fin.lastCases lam x.2.2.chain
      chain_zero := by
        have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
        rw [h0, Fin.lastCases_castSucc, x.2.2.chain_zero]
      chain_last := Fin.lastCases_last
      pos := Fin.lastCases x.1.2 x.2.2.pos
      isStep := fun i ↦ Fin.lastCases
        (by rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, x.2.2.chain_last,
              Fin.lastCases_last]
            exact x.2.1.down)
        (fun j ↦ by
          rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
            Fin.lastCases_castSucc]
          exact x.2.2.isStep j) i }
  left_inv P := BoundaryPeeling.ext
    (funext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by simp) k)
    (funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i)
  right_inv x := by
    rcases x with ⟨⟨nu, q⟩, ⟨hstep⟩, P'⟩
    have hnu : Fin.lastCases lam P'.chain (Fin.last t).castSucc = nu := by
      simp [P'.chain_last]
    have hq : Fin.lastCases q P'.pos (Fin.last t) = q := Fin.lastCases_last
    have hp : (Fin.lastCases lam P'.chain (Fin.last t).castSucc,
        Fin.lastCases q P'.pos (Fin.last t)) = (nu, q) := Prod.ext hnu hq
    refine sigma_plift_prod_ext
      (fun p ↦ IsPaddedBoundaryPeelingStep lam p.1 K (r * μ (Fin.last t)) p.2)
      (fun p ↦ BoundaryPeeling r t K p.1 (fun i ↦ μ i.castSucc))
      hp _ _ _ _ ?_
    exact BoundaryPeeling.ext
      (funext fun k ↦ by rw [(ndrec_prod_fst_boundaryPeeling hp _).1]; simp)
      (funext fun i ↦ by rw [(ndrec_prod_fst_boundaryPeeling hp _).2]; simp)

private def multiRibbonTableauZeroEquiv {r : ℕ} (blam : MultiPartition r) (μ : Fin 0 → ℕ) :
    {T : MultiPartition.RibbonTableau blam 0 // T.stepLen = μ} ≃
      PLift (blam = MultiPartition.empty r) where
  toFun T := ⟨T.1.chain_last.symm.trans T.1.chain_zero⟩
  invFun h :=
    ⟨{ chain := fun _ ↦ MultiPartition.empty r, chain_zero := rfl, chain_last := h.down.symm,
       exists_isRimHook_step := fun i ↦ Fin.elim0 i },
     funext fun i ↦ Fin.elim0 i⟩
  left_inv T := Subtype.ext (MultiPartition.RibbonTableau.ext (funext fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k; exact T.1.chain_zero.symm))
  right_inv _ := Subsingleton.elim _ _

private def multiRibbonTableauSuccInv {r t : ℕ} (blam : MultiPartition r) (μ : Fin (t + 1) → ℕ)
    (x : Σ (p : Fin r × YoungDiagram),
      PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = μ (Fin.last t)) ×
        {T' : MultiPartition.RibbonTableau (Function.update blam p.1 p.2) t //
          T'.stepLen = fun i ↦ μ i.castSucc}) :
    {T : MultiPartition.RibbonTableau blam (t + 1) // T.stepLen = μ} :=
  let T : MultiPartition.RibbonTableau blam (t + 1) :=
    { chain := Fin.lastCases blam x.2.2.1.chain
      chain_zero := by
        have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
        rw [h0, Fin.lastCases_castSucc, x.2.2.1.chain_zero]
      chain_last := Fin.lastCases_last
      exists_isRimHook_step := fun i ↦ Fin.lastCases
        ⟨x.1.1, by
          rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, x.2.2.1.chain_last,
            Function.update_self]
          exact x.2.1.down.1,
         fun k hk ↦ by
          rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, x.2.2.1.chain_last,
            Function.update_of_ne hk]⟩
        (fun q ↦ by
          rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact x.2.2.1.exists_isRimHook_step q) i }
  have hidx_last : T.stepIndex (Fin.last t) = x.1.1 := by
    rw [MultiPartition.RibbonTableau.stepIndex_eq_iff]
    dsimp only [T]
    rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, x.2.2.1.chain_last,
      Function.update_self]
    exact x.2.1.down.1
  have hidx_cast : ∀ q : Fin t, T.stepIndex q.castSucc = x.2.2.1.stepIndex q := fun q ↦ by
    rw [MultiPartition.RibbonTableau.stepIndex_eq_iff]
    dsimp only [T]
    rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact x.2.2.1.isRimHook_stepIndex q
  ⟨T, funext fun i ↦ Fin.lastCases
    (by
      rw [MultiPartition.RibbonTableau.stepLen_def, hidx_last]
      dsimp only [T]
      rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, x.2.2.1.chain_last,
        Function.update_self]
      exact x.2.1.down.2)
    (fun q ↦ by
      have hlen := congrFun x.2.2.2 q
      rw [MultiPartition.RibbonTableau.stepLen_def] at hlen
      rw [MultiPartition.RibbonTableau.stepLen_def, hidx_cast q]
      dsimp only [T]
      rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact hlen) i⟩

private def multiRibbonTableauSuccEquiv {r t : ℕ} (blam : MultiPartition r) (μ : Fin (t + 1) → ℕ) :
    {T : MultiPartition.RibbonTableau blam (t + 1) // T.stepLen = μ} ≃
      Σ (p : Fin r × YoungDiagram),
        PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = μ (Fin.last t)) ×
          {T' : MultiPartition.RibbonTableau (Function.update blam p.1 p.2) t //
            T'.stepLen = fun i ↦ μ i.castSucc} where
  toFun T :=
    let j := T.1.stepIndex (Fin.last t)
    let nu := T.1.chain (Fin.last t).castSucc j
    have hrim : (blam j).IsRimHook nu := by
      have h := T.1.isRimHook_stepIndex (Fin.last t)
      rwa [Fin.succ_last, T.1.chain_last] at h
    have hcard : (blam j).card - nu.card = μ (Fin.last t) := by
      have hlen := congrFun T.2 (Fin.last t)
      rw [MultiPartition.RibbonTableau.stepLen_def, Fin.succ_last, T.1.chain_last] at hlen
      exact hlen
    have hpen : T.1.chain (Fin.last t).castSucc = Function.update blam j nu := by
      funext k
      rcases eq_or_ne k j with rfl | hkj
      · simp [nu]
      · rw [Function.update_of_ne hkj]
        have h := T.1.chain_succ_eq_of_ne_stepIndex (Fin.last t) hkj
        rw [Fin.succ_last, T.1.chain_last] at h
        exact h.symm
    let T' : MultiPartition.RibbonTableau (Function.update blam j nu) t :=
      { chain := fun k ↦ T.1.chain k.castSucc, chain_zero := T.1.chain_zero, chain_last := hpen,
        exists_isRimHook_step := fun i ↦ T.1.exists_isRimHook_step i.castSucc }
    have hidx : ∀ i : Fin t, T'.stepIndex i = T.1.stepIndex i.castSucc := fun i ↦
      (T'.stepIndex_eq_iff i (T.1.stepIndex i.castSucc)).mpr
        (T.1.isRimHook_stepIndex i.castSucc)
    ⟨(j, nu), ⟨hrim, hcard⟩,
      ⟨T', funext fun i ↦ by
        have hlen := congrFun T.2 i.castSucc
        rw [MultiPartition.RibbonTableau.stepLen_def] at hlen
        rw [MultiPartition.RibbonTableau.stepLen_def, hidx i]
        exact hlen⟩⟩
  invFun := multiRibbonTableauSuccInv blam μ
  left_inv T := Subtype.ext (MultiPartition.RibbonTableau.ext (funext fun k ↦
    Fin.lastCases
      (by dsimp only [multiRibbonTableauSuccInv]
          exact Fin.lastCases_last.trans T.1.chain_last.symm)
      (fun j ↦ by dsimp only [multiRibbonTableauSuccInv]; exact Fin.lastCases_castSucc j) k))
  right_inv x := by
    rcases x with ⟨⟨j, nu⟩, ⟨hrim, hcard⟩, ⟨T', hT'⟩⟩
    set T := (multiRibbonTableauSuccInv blam μ ⟨(j, nu), ⟨hrim, hcard⟩, ⟨T', hT'⟩⟩).1
    have hidx : T.stepIndex (Fin.last t) = j := by
      rw [MultiPartition.RibbonTableau.stepIndex_eq_iff]
      dsimp only [T, multiRibbonTableauSuccInv]
      rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, T'.chain_last,
        Function.update_self]
      exact hrim
    have hnu : T.chain (Fin.last t).castSucc j = nu := by
      dsimp only [T, multiRibbonTableauSuccInv]
      rw [Fin.lastCases_castSucc, T'.chain_last, Function.update_self]
    have hp : (T.stepIndex (Fin.last t),
        T.chain (Fin.last t).castSucc (T.stepIndex (Fin.last t))) = (j, nu) := by
      refine Prod.ext hidx ?_; rw [hidx]; exact hnu
    refine sigma_plift_prod_ext
      (fun p ↦ (blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = μ (Fin.last t))
      (fun p ↦ {S : MultiPartition.RibbonTableau (Function.update blam p.1 p.2) t //
        S.stepLen = fun i ↦ μ i.castSucc})
      hp _ _ _ _ ?_
    refine Subtype.ext (MultiPartition.RibbonTableau.ext (funext fun k ↦ ?_))
    have hcast : ∀ {p₁ p₂ : Fin r × YoungDiagram} (h : p₁ = p₂)
        (S : {S : MultiPartition.RibbonTableau (Function.update blam p₁.1 p₁.2) t //
          S.stepLen = fun i ↦ μ i.castSucc}),
        (h ▸ S).1.chain k = S.1.chain k := fun h _ ↦ by cases h; rfl
    rw [hcast]
    exact Fin.lastCases
      (by dsimp only [T, multiRibbonTableauSuccInv]; rw [Fin.lastCases_castSucc, T'.chain_last])
      (fun q ↦ by dsimp only [T, multiRibbonTableauSuccInv]; rw [Fin.lastCases_castSucc]) k

private noncomputable def lastStepQuotientToFun {r K m : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K)
    (x : Σ (p : YoungDiagram × ℕ),
      PLift (IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K) (r * m) p.2)) :
    Σ (p : Fin r × YoungDiagram),
      PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = m) :=
  have hm : 0 < m := Nat.pos_of_mul_pos_left x.2.down.2.1
  have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK hm x.2.down
  have hstep₀ := hex.choose_spec.choose_spec.choose_spec.2.1
  ⟨(hex.choose, hex.choose_spec.choose),
    ⟨(exists_rows_of_isPaddedBoundaryPeelingStep hstep₀).2.1,
     (exists_rows_of_isPaddedBoundaryPeelingStep hstep₀).2.2.1⟩⟩

private noncomputable def lastStepQuotientInvFun {r K m : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K)
    (y : Σ (p : Fin r × YoungDiagram),
      PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = m)) :
    Σ (p : YoungDiagram × ℕ),
      PLift (IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K) (r * m) p.2) :=
  have hex₀ := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK y.1.1)).mpr y.2.down
  ⟨(phiQuotient (Function.update blam y.1.1 y.1.2), r * hex₀.choose + y.1.1.1),
    ⟨isPaddedBoundaryPeelingStep_phiQuotient hr blam hK hex₀.choose_spec⟩⟩

private noncomputable def lastStepQuotientEquiv {r K m : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) :
    (Σ (p : YoungDiagram × ℕ),
        PLift (IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K) (r * m) p.2)) ≃
      (Σ (p : Fin r × YoungDiagram),
        PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = m)) where
  toFun := lastStepQuotientToFun hr blam hK
  invFun := lastStepQuotientInvFun hr blam hK
  left_inv x := by
    rcases x with ⟨⟨x1a, x1b⟩, hx2⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_left hx2.down.2.1
    have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK hm hx2.down
    obtain ⟨hq_eq, hstep₀, hmu_eq⟩ := hex.choose_spec.choose_spec.choose_spec
    have hrows := exists_rows_of_isPaddedBoundaryPeelingStep hstep₀
    have hq_uniq :
        ((isPaddedBoundaryPeelingStep_iff_isRimHook (hK hex.choose)).mpr
          ⟨hrows.2.1, hrows.2.2.1⟩).choose = hex.choose_spec.choose_spec.choose :=
      (existsUnique_isPaddedBoundaryPeelingStep_of_isRimHook
        (hK hex.choose) hrows.2.1 hrows.2.2.1).unique
        ((isPaddedBoundaryPeelingStep_iff_isRimHook (hK hex.choose)).mpr
          ⟨hrows.2.1, hrows.2.2.1⟩).choose_spec hstep₀
    have h1 : (lastStepQuotientInvFun hr blam hK
        (lastStepQuotientToFun hr blam hK ⟨(x1a, x1b), hx2⟩)).1.1 = x1a := hmu_eq.symm
    have h2 : (lastStepQuotientInvFun hr blam hK
        (lastStepQuotientToFun hr blam hK ⟨(x1a, x1b), hx2⟩)).1.2 = x1b := by
      change r * ((isPaddedBoundaryPeelingStep_iff_isRimHook (hK hex.choose)).mpr
        ⟨hrows.2.1, hrows.2.2.1⟩).choose + hex.choose.1 = x1b
      rw [hq_uniq]; exact hq_eq.symm
    have hp : (lastStepQuotientInvFun hr blam hK
        (lastStepQuotientToFun hr blam hK ⟨(x1a, x1b), hx2⟩)).1 = (x1a, x1b) :=
      Prod.ext h1 h2
    exact sigma_plift_ext
      (fun p ↦ IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K) (r * m) p.2)
      hp _ _
  right_inv y := by
    rcases y with ⟨⟨j, nu⟩, ⟨hrim⟩⟩
    have hex₀ := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK j)).mpr hrim
    set q₀ := hex₀.choose
    have hstep₀ : IsPaddedBoundaryPeelingStep (blam j) nu K m q₀ := hex₀.choose_spec
    have hfwd := isPaddedBoundaryPeelingStep_phiQuotient hr blam hK hstep₀
    have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK hstep₀.2.1 hfwd
    obtain ⟨hq_eq, _, hmu_eq⟩ := hex.choose_spec.choose_spec.choose_spec
    have hj_mod : (r * q₀ + j.1) % r = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hj'_mod : (r * hex.choose_spec.choose_spec.choose + hex.choose.1) % r = hex.choose.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hex.choose.2]
    have hj_eq : hex.choose = j := Fin.ext (by rw [← hj'_mod, ← hq_eq, hj_mod])
    have hupd_eq := phiQuotient_injective hr hmu_eq.symm
    have hnu_eq : hex.choose_spec.choose = nu := by
      have h1 := congrFun hupd_eq j
      rw [Function.update_self] at h1
      have h2 : Function.update blam hex.choose hex.choose_spec.choose j =
          hex.choose_spec.choose := by
        convert Function.update_self hex.choose hex.choose_spec.choose blam using 2
        exact hj_eq.symm
      exact h2.symm.trans h1
    have hp : (lastStepQuotientToFun hr blam hK
        (lastStepQuotientInvFun hr blam hK ⟨(j, nu), ⟨hrim⟩⟩)).1 = (j, nu) := by
      change (hex.choose, hex.choose_spec.choose) = (j, nu)
      exact Prod.ext hj_eq hnu_eq
    exact sigma_plift_ext
      (fun p ↦ (blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = m)
      hp _ _

private noncomputable def boundaryPeelingSuccStepToFun {r t K : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (μ : Fin (t + 1) → ℕ)
    (ih : ∀ {blam' : MultiPartition r}, (∀ j : Fin r, (blam' j).colLen 0 ≤ K) →
      (μ' : Fin t → ℕ) → BoundaryPeeling r t (r * K) (phiQuotient blam') μ' ≃
        {T : MultiPartition.RibbonTableau blam' t // T.stepLen = μ'})
    (x : Σ (p : YoungDiagram × ℕ),
      PLift (IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K)
        (r * μ (Fin.last t)) p.2) ×
        BoundaryPeeling r t (r * K) p.1 (fun i ↦ μ i.castSucc)) :
    Σ (p : Fin r × YoungDiagram),
      PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = μ (Fin.last t)) ×
        {T' : MultiPartition.RibbonTableau (Function.update blam p.1 p.2) t //
          T'.stepLen = fun i ↦ μ i.castSucc} :=
  let y := lastStepQuotientEquiv hr blam hK ⟨x.1, x.2.1⟩
  have hm : 0 < μ (Fin.last t) := Nat.pos_of_mul_pos_left x.2.1.down.2.1
  have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK hm x.2.1.down
  have hK' : ∀ j', (Function.update blam y.1.1 y.1.2 j').colLen 0 ≤ K := fun j' ↦ by
    rcases eq_or_ne j' y.1.1 with rfl | hne
    · simp only [Function.update_self]
      exact (exists_rows_of_isPaddedBoundaryPeelingStep
        hex.choose_spec.choose_spec.choose_spec.2.1).1
    · rw [Function.update_of_ne hne]; exact hK j'
  have hmu_eq : x.1.1 = phiQuotient (Function.update blam y.1.1 y.1.2) :=
    hex.choose_spec.choose_spec.choose_spec.2.2
  ⟨y.1, y.2, ih hK' (fun i ↦ μ i.castSucc) (x.2.2.castShape hmu_eq)⟩

private noncomputable def boundaryPeelingSuccStepInvFun {r t K : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (μ : Fin (t + 1) → ℕ)
    (ih : ∀ {blam' : MultiPartition r}, (∀ j : Fin r, (blam' j).colLen 0 ≤ K) →
      (μ' : Fin t → ℕ) → BoundaryPeeling r t (r * K) (phiQuotient blam') μ' ≃
        {T : MultiPartition.RibbonTableau blam' t // T.stepLen = μ'})
    (y : Σ (p : Fin r × YoungDiagram),
      PLift ((blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = μ (Fin.last t)) ×
        {T' : MultiPartition.RibbonTableau (Function.update blam p.1 p.2) t //
          T'.stepLen = fun i ↦ μ i.castSucc}) :
    Σ (p : YoungDiagram × ℕ),
      PLift (IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K)
        (r * μ (Fin.last t)) p.2) ×
        BoundaryPeeling r t (r * K) p.1 (fun i ↦ μ i.castSucc) :=
  let x := (lastStepQuotientEquiv hr blam hK).symm ⟨y.1, y.2.1⟩
  have hex₀ := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK y.1.1)).mpr y.2.1.down
  have hK' : ∀ j', (Function.update blam y.1.1 y.1.2 j').colLen 0 ≤ K := fun j' ↦ by
    rcases eq_or_ne j' y.1.1 with rfl | hne
    · simp only [Function.update_self]
      exact (exists_rows_of_isPaddedBoundaryPeelingStep hex₀.choose_spec).1
    · rw [Function.update_of_ne hne]; exact hK j'
  ⟨x.1, x.2, (ih hK' (fun i ↦ μ i.castSucc)).symm y.2.2⟩

private theorem ndrec_boundaryPeelingEquiv_left' {r t K : ℕ}
    {nu₁ nu₂ : YoungDiagram} {q₁ q₂ : ℕ} (hp : (nu₁, q₁) = (nu₂, q₂)) {μ : Fin t → ℕ}
    {α : Type*} (e : BoundaryPeeling r t (r * K) (nu₁, q₁).1 μ ≃ α)
    (heq : (nu₂, q₂).1 = (nu₁, q₁).1) (P' : BoundaryPeeling r t (r * K) (nu₂, q₂).1 μ) :
    hp ▸ (e.symm (e (P'.castShape heq))) = P' := by
  cases hp; exact e.symm_apply_apply P'

private theorem ndrec_boundaryPeelingEquiv_right {r t K : ℕ}
    {blam : MultiPartition r} {p₁ p₂ : Fin r × YoungDiagram} (hp : p₁ = p₂) {μ : Fin t → ℕ}
    (f : ∀ {blam' : MultiPartition r}, (∀ j : Fin r, (blam' j).colLen 0 ≤ K) →
      BoundaryPeeling r t (r * K) (phiQuotient blam') μ ≃
        {T : MultiPartition.RibbonTableau blam' t // T.stepLen = μ})
    (hK₁ : ∀ j : Fin r, (Function.update blam p₁.1 p₁.2 j).colLen 0 ≤ K)
    (hK₂ : ∀ j : Fin r, (Function.update blam p₂.1 p₂.2 j).colLen 0 ≤ K)
    (heq : phiQuotient (Function.update blam p₂.1 p₂.2) =
      phiQuotient (Function.update blam p₁.1 p₁.2))
    (T' : {T : MultiPartition.RibbonTableau (Function.update blam p₂.1 p₂.2) t // T.stepLen = μ}) :
    hp ▸ (f hK₁ (((f hK₂).symm T').castShape heq)) = T' := by
  subst hp; exact (f hK₁).apply_symm_apply T'

/-- **Canonical equivalence between boundary peelings and $r$-partite ribbon tableaux**:
for `0 < r`, `blam : MultiPartition r`, and `∀ j, (blam j).colLen 0 ≤ K`, padded boundary
peelings `BoundaryPeeling r t (r * K) (phiQuotient blam) μ` correspond bijectively to
$r$-partite ribbon tableaux `{T : MultiPartition.RibbonTableau blam t // T.stepLen = μ}`. -/
noncomputable def boundaryPeelingEquivMultiRibbonTableau {r t K : ℕ} (hr : 0 < r)
    {blam : MultiPartition r} (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (μ : Fin t → ℕ) :
    BoundaryPeeling r t (r * K) (phiQuotient blam) μ ≃
      {T : MultiPartition.RibbonTableau blam t // T.stepLen = μ} :=
  match t with
  | 0 =>
    (boundaryPeelingZeroEquiv r (r * K) (phiQuotient blam) μ).trans
      (Equiv.trans
        { toFun := fun h ↦ ⟨phiQuotient_injective hr (h.down.trans (phiQuotient_empty r).symm)⟩
          invFun := fun h ↦ ⟨congrArg phiQuotient h.down |>.trans (phiQuotient_empty r)⟩
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
        (multiRibbonTableauZeroEquiv blam μ).symm)
  | t + 1 =>
    (boundaryPeelingSuccEquiv r t (r * K) (phiQuotient blam) μ).trans
      (Equiv.trans
        { toFun := boundaryPeelingSuccStepToFun hr blam hK μ
            (fun hK' μ' ↦ boundaryPeelingEquivMultiRibbonTableau hr hK' μ')
          invFun := boundaryPeelingSuccStepInvFun hr blam hK μ
            (fun hK' μ' ↦ boundaryPeelingEquivMultiRibbonTableau hr hK' μ')
          left_inv := fun x ↦ by
            rcases x with ⟨⟨nu, q⟩, ⟨hstep⟩, P'⟩
            have hp : ((lastStepQuotientEquiv hr blam hK).symm
                ((lastStepQuotientEquiv hr blam hK) ⟨(nu, q), ⟨hstep⟩⟩)).1 = (nu, q) :=
              congrArg Sigma.fst
                ((lastStepQuotientEquiv hr blam hK).symm_apply_apply ⟨(nu, q), ⟨hstep⟩⟩)
            refine sigma_plift_prod_ext
              (fun p ↦ IsPaddedBoundaryPeelingStep (phiQuotient blam) p.1 (r * K)
                (r * μ (Fin.last t)) p.2)
              (fun p ↦ BoundaryPeeling r t (r * K) p.1 (fun i ↦ μ i.castSucc))
              hp _ _ _ _ ?_
            exact ndrec_boundaryPeelingEquiv_left' hp _ _ P'
          right_inv := fun y ↦ by
            rcases y with ⟨⟨j, nu⟩, ⟨hrim⟩, T'⟩
            have hp : ((lastStepQuotientEquiv hr blam hK)
                ((lastStepQuotientEquiv hr blam hK).symm ⟨(j, nu), ⟨hrim⟩⟩)).1 = (j, nu) :=
              congrArg Sigma.fst
                ((lastStepQuotientEquiv hr blam hK).apply_symm_apply ⟨(j, nu), ⟨hrim⟩⟩)
            refine sigma_plift_prod_ext
              (fun p ↦ (blam p.1).IsRimHook p.2 ∧ (blam p.1).card - p.2.card = μ (Fin.last t))
              (fun p ↦ {S : MultiPartition.RibbonTableau (Function.update blam p.1 p.2) t //
                S.stepLen = fun i ↦ μ i.castSucc})
              hp _ _ _ _ ?_
            exact ndrec_boundaryPeelingEquiv_right hp
              (fun hK' ↦ boundaryPeelingEquivMultiRibbonTableau hr hK' _) _ _ _ T' }
        (multiRibbonTableauSuccEquiv blam μ).symm)

/-- **Step-sign preservation under `boundaryPeelingEquivMultiRibbonTableau`**: for every boundary
peeling `P : BoundaryPeeling r t (r * K) (phiQuotient blam) μ`, the modular peeling sign
`rPeelingSign P` equals the ribbon-tableau height sign `∏ i, (-1 : ℤ) ^ T.1.stepHeight i`. -/
theorem rPeelingSign_eq_prod_stepHeight {r t K : ℕ} (hr : 0 < r)
    {blam : MultiPartition r} (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (μ : Fin t → ℕ)
    (P : BoundaryPeeling r t (r * K) (phiQuotient blam) μ) :
    rPeelingSign P =
      ∏ i : Fin t,
        (-1 : ℤ) ^ (boundaryPeelingEquivMultiRibbonTableau hr hK μ P).1.stepHeight i := by
  induction t generalizing blam with
  | zero =>
    simp [rPeelingSign_def]
  | succ t ih =>
    rw [rPeelingSign_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hstep := P.isStep (Fin.last t)
    rw [Fin.succ_last, P.chain_last] at hstep
    have hm : 0 < μ (Fin.last t) := Nat.pos_of_mul_pos_left hstep.2.1
    have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr blam hK hm hstep
    set j := hex.choose
    set nu := hex.choose_spec.choose
    set q₀ := hex.choose_spec.choose_spec.choose
    obtain ⟨hq_eq, hstep₀, hmu_eq⟩ := hex.choose_spec.choose_spec.choose_spec
    have hK' : ∀ j', (Function.update blam j nu j').colLen 0 ≤ K := fun j' ↦ by
      rcases eq_or_ne j' j with rfl | hne
      · simp only [Function.update_self]
        exact (exists_rows_of_isPaddedBoundaryPeelingStep hstep₀).1
      · rw [Function.update_of_ne hne]; exact hK j'
    let P' : BoundaryPeeling r t (r * K) (phiQuotient (Function.update blam j nu))
        (fun i ↦ μ i.castSucc) :=
      { chain := fun k ↦ P.chain k.castSucc, chain_zero := P.chain_zero, chain_last := hmu_eq,
        pos := fun i ↦ P.pos i.castSucc, isStep := fun i ↦ P.isStep i.castSucc }
    have hih := ih hK' (fun i ↦ μ i.castSucc) P'
    have hrim_pair := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK j) (mu := nu)).mp ⟨q₀, hstep₀⟩
    let T' := boundaryPeelingEquivMultiRibbonTableau hr hK' (fun i ↦ μ i.castSucc) P'
    let T_top := (multiRibbonTableauSuccInv blam μ ⟨(j, nu), ⟨hrim_pair⟩, T'⟩).1
    have hsucc_eq : (boundaryPeelingEquivMultiRibbonTableau hr hK μ P).1 = T_top := rfl
    have hidx_top_last : T_top.stepIndex (Fin.last t) = j := by
      rw [MultiPartition.RibbonTableau.stepIndex_eq_iff]
      dsimp only [T_top, multiRibbonTableauSuccInv]
      rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, T'.1.chain_last,
        Function.update_self]
      exact hrim_pair.1
    have hidx_top_cast : ∀ i : Fin t, T_top.stepIndex i.castSucc = T'.1.stepIndex i := fun i ↦ by
      rw [MultiPartition.RibbonTableau.stepIndex_eq_iff]
      dsimp only [T_top, multiRibbonTableauSuccInv]
      rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact T'.1.isRimHook_stepIndex i
    have hlast_sign :
        P.stepSign (Fin.last t) =
          (-1 : ℤ) ^ (boundaryPeelingEquivMultiRibbonTableau hr hK μ P).1.stepHeight
            (Fin.last t) := by
      rw [BoundaryPeeling.stepSign_def, Fin.succ_last, P.chain_last, hq_eq,
        countZerosCongruentMod_phiQuotient_eq_rimHookHeight hr blam hK hstep₀, hsucc_eq,
        MultiPartition.RibbonTableau.stepHeight_def, Fin.succ_last, T_top.chain_last,
        hidx_top_last]
      dsimp only [T_top, multiRibbonTableauSuccInv, j, nu]
      rw [Fin.lastCases_castSucc, T'.1.chain_last, Function.update_self]
    have hcast_prod : (∏ i : Fin t, P.stepSign i.castSucc) = rPeelingSign P' := rfl
    have htab_cast :
        ∀ i : Fin t,
          (boundaryPeelingEquivMultiRibbonTableau hr hK μ P).1.stepHeight i.castSucc =
            T'.1.stepHeight i := fun i ↦ by
      rw [hsucc_eq, MultiPartition.RibbonTableau.stepHeight_def,
        MultiPartition.RibbonTableau.stepHeight_def, hidx_top_cast i]
      dsimp only [T_top, multiRibbonTableauSuccInv]
      rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    have hprod :
        (∏ i : Fin t, (-1 : ℤ) ^ T'.1.stepHeight i) =
          ∏ i : Fin t,
            (-1 : ℤ) ^ (boundaryPeelingEquivMultiRibbonTableau hr hK μ P).1.stepHeight
              i.castSucc :=
      Finset.prod_congr rfl fun i _ ↦ by rw [htab_cast i]
    rw [hcast_prod, hih, hlast_sign, hprod]

/-! ### 4. Theorem 2.11: Boundary Peeling Character Formula -/

private def stepLenEquiv {r t : ℕ} (blam : MultiPartition r) {μ₁ μ₂ : Fin t → ℕ}
    (hlen : ∀ i : Fin t, μ₁ i = μ₂ i) :
    {T : MultiPartition.RibbonTableau blam t // T.stepLen = μ₁} ≃
      {T : MultiPartition.RibbonTableau blam t // T.stepLen = μ₂} where
  toFun T := ⟨T.1, T.2.trans (funext hlen)⟩
  invFun T := ⟨T.1, T.2.trans (funext fun i ↦ (hlen i).symm)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem sum_stepHeight_eq_sum_rPeelingSign {r t K : ℕ} (hr : 0 < r)
    {blam : MultiPartition r} (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (μ : Fin t → ℕ) :
    (∑ T : {T : MultiPartition.RibbonTableau blam t // T.stepLen = μ},
        ((∏ i : Fin t, (-1 : ℤ) ^ T.1.stepHeight i : ℤ) : ℂ)) =
      ∑ P : BoundaryPeeling r t (r * K) (phiQuotient blam) μ, (rPeelingSign P : ℂ) := by
  rw [← Fintype.sum_equiv (boundaryPeelingEquivMultiRibbonTableau hr hK μ) _ _ (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [rPeelingSign_eq_prod_stepHeight hr hK μ P]

/-- **Theorem 2.11 (`\label{thm:MN_boundary}`, cyclic group)**: for `0 < r`, an $r$-multipartition
`blam` of size `n` with component heights bounded by `K`, a composition `c` of `n`, and any element
`π : WreathProduct (Multiplicative (ZMod r)) (Fin n)` with ordered cycle decomposition `π_c` of
cycle lengths `c.blocksFun` and trivial cycle colors `∏ y ∈ π_c i, π.left y = 1`, the irreducible
character value at `π` equals the sum of `(rPeelingSign P : ℂ)` over all padded boundary peelings
`P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun`. -/
theorem character_spechtKerberFDRepOfSize_cyclic_eq_sum_boundaryPeeling {r n K : ℕ} (hr : 0 < r)
    (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (c : Composition n)
    (π : TauCeti.WreathProduct (Multiplicative (ZMod r)) (Fin n))
    {π_c : Fin c.length → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering π π_c)
    (hlen : ∀ i : Fin c.length, (π_c i).card = c.blocksFun i)
    (htriv : ∀ i : Fin c.length, (∏ y ∈ π_c i, π.left y) = 1) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
      (TauCeti.WreathProduct.cyclicSimpleFamily r) n ⟨blam, hblam⟩).character π =
      ∑ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
        (rPeelingSign P : ℂ) := by
  have : NeZero r := ⟨hr.ne'⟩
  rw [TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_cyclic hr blam hblam π hc,
    Fintype.sum_equiv (stepLenEquiv blam hlen) _ (fun T ↦
      ((∏ i : Fin c.length, (-1 : ℤ) ^ T.1.stepHeight i : ℤ) : ℂ)) (fun T ↦ by
        have htriv_prod :
            (∏ i : Fin c.length, TauCeti.WreathProduct.primitiveRootOfUnity r ^
              ((T.1.stepIndex i : ℕ) * (Multiplicative.toAdd (∏ y ∈ π_c i, π.left y)).val)) =
              1 :=
          Finset.prod_eq_one fun i _ ↦ by simp [htriv i, ZMod.val_zero]
        rw [htriv_prod, mul_one]; push_cast; rfl),
    sum_stepHeight_eq_sum_rPeelingSign hr hK c.blocksFun]

/-- Specialization of `character_spechtKerberFDRepOfSize_cyclic_eq_sum_boundaryPeeling` to the
canonical block-cycle permutation `SemidirectProduct.inr (compositionPerm c)`. -/
theorem character_spechtKerberFDRepOfSize_cyclic_inr_compositionPerm_eq_sum_boundaryPeeling
    {r n K : ℕ} (hr : 0 < r) (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (c : Composition n) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
      (TauCeti.WreathProduct.cyclicSimpleFamily r) n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr (RepresentationTheory.WreathProduct.compositionPerm c)) =
      ∑ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
        (rPeelingSign P : ℂ) :=
  character_spechtKerberFDRepOfSize_cyclic_eq_sum_boundaryPeeling hr blam hblam hK c _
    (RepresentationTheory.WreathProduct.isCycleOrdering_compositionCycles c _ rfl)
    (RepresentationTheory.WreathProduct.card_compositionCycles c)
    (fun _ ↦ Finset.prod_eq_one fun _ _ ↦ rfl)

/-- **Boundary-peeling formula over a finite commutative base group**: for `0 < r`, any finite
commutative group `G`, any family of linear characters `ψ : Fin r → (G →* ℂˣ)`, and any unsigned
permutation `SemidirectProduct.inr σ` with ordered cycle decomposition `π_c` of cycle lengths
`c.blocksFun`, the character value equals the same boundary-peeling sum. -/
theorem character_spechtKerberFDRepOfSize_commGroup_inr_eq_sum_boundaryPeeling
    {G : Type*} [CommGroup G] [Finite G] {r n K : ℕ} (hr : 0 < r)
    (ψ : Fin r → (G →* ℂˣ)) (blam : MultiPartition r) (hblam : MultiPartition.size blam = n)
    (hK : ∀ j : Fin r, (blam j).colLen 0 ≤ K) (c : Composition n)
    (σ : Equiv.Perm (Fin n)) {π_c : Fin c.length → Finset (Fin n)}
    (hc : RepresentationTheory.WreathProduct.IsCycleOrdering
      (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) π_c)
    (hlen : ∀ i : Fin c.length, (π_c i).card = c.blocksFun i) :
    (RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize
      (fun j ↦ TauCeti.WreathProduct.linearCharFDRep (ψ j)) n ⟨blam, hblam⟩).character
      (SemidirectProduct.inr σ) =
      ∑ P : BoundaryPeeling r c.length (r * K) (phiQuotient blam) c.blocksFun,
        (rPeelingSign P : ℂ) := by
  rw [TauCeti.WreathProduct.character_spechtKerberFDRepOfSize_commGroup_inr ψ blam hblam σ hc,
    Fintype.sum_equiv (stepLenEquiv blam hlen) _ (fun T ↦
      ((∏ i : Fin c.length, (-1 : ℤ) ^ T.1.stepHeight i : ℤ) : ℂ)) (fun _ ↦ by push_cast; rfl),
    sum_stepHeight_eq_sum_rPeelingSign hr hK c.blocksFun]

/-! ### 5. Benchmark Verification of Example 2.13 ($r = 3$) -/

private theorem isPaddedBoundaryPeelingStep_of_paddedBoundarySeq_eq {lam lam' : YoungDiagram}
    {K m q : ℕ} {s : List Bool} (hK : lam.colLen 0 ≤ K) (hK' : lam'.colLen 0 ≤ K)
    (hs : paddedBoundarySeq lam K = s) (hm : 0 < m) (hq : q + m < s.length)
    (h1 : s[q] = true) (h2 : s[q + m] = false)
    (heq : falseIndices (paddedBoundarySeq lam' K) =
      falseIndices ((s.set q false).set (q + m) true)) :
    IsPaddedBoundaryPeelingStep lam lam' K m q := by
  subst hs
  refine ⟨hK, hm, by omega, hq, h1, h2, ?_⟩
  rw [← ofBoundarySeq_paddedBoundarySeq hK']
  exact ofBoundarySeq_eq_of_falseIndices_eq heq

/-- Concrete benchmark verification of Example 2.13 (`main.tex` lines 765–794): for $r = 3$,
$\lambda = \varphi_3((4, 3), (2), (1, 1)) = (10, 6, 6, 6, 4, 1)$ of size $33$, building from $\bot$
with step lengths $\mu = (3, 2, 4, 2)$ (peeling lengths $(2, 4, 2, 3)$ in reverse) at positions
$(0, 2, 3, 4)$ gives modular intermediate zero counts $1, 1, 1, 0$ modulo $3$, contributing
$(-1)^{1 + 1 + 1 + 0} = -1$. -/
theorem example_peelingAlgorithm_r3 :
    let d43 := ofBoundarySeq [true, true, true, false, true, false]
    let d21 := ofBoundarySeq [true, false, true, false]
    let d20 := ofBoundarySeq [true, true, false]
    let d11 := ofBoundarySeq [true, false, false]
    let lam0 := phiQuotient (![d43, d20, d11] : MultiPartition 3)
    let lam1 := phiQuotient (![d43, ⊥, d11] : MultiPartition 3)
    let lam2 := phiQuotient (![d21, ⊥, d11] : MultiPartition 3)
    let lam3 := phiQuotient (![d21, ⊥, ⊥] : MultiPartition 3)
    let μ : Fin 4 → ℕ := ![3, 2, 4, 2]
    let pos : Fin 4 → ℕ := ![0, 2, 3, 4]
    let chain : Fin 5 → YoungDiagram := ![⊥, lam3, lam2, lam1, lam0]
    ∃ P : BoundaryPeeling 3 4 6 lam0 μ,
      P.chain = chain ∧
      P.pos = pos ∧
      countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 1) 6) (P.pos 0) (P.pos 0 + 3 * μ 0) = 1 ∧
      countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 2) 6) (P.pos 1) (P.pos 1 + 3 * μ 1) = 1 ∧
      countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 3) 6) (P.pos 2) (P.pos 2 + 3 * μ 2) = 1 ∧
      countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 4) 6) (P.pos 3) (P.pos 3 + 3 * μ 3) = 0 ∧
      rPeelingSign P = -1 := by
  intro d43 d21 d20 d11 lam0 lam1 lam2 lam3 μ pos chain
  have hcol_gt : ∀ (s : List Bool) (k : ℕ) (hk : k < s.count false),
      0 < (ofBoundarySeq s).rowLen k → k < (ofBoundarySeq s).colLen 0 := fun s k _ h ↦
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hcol43 : d43.colLen 0 = 2 := le_antisymm (colLen_zero_ofBoundarySeq_le _)
    (hcol_gt _ 1 (by decide) (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
  have hcol21 : d21.colLen 0 = 2 := le_antisymm (colLen_zero_ofBoundarySeq_le _)
    (hcol_gt _ 1 (by decide) (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
  have hcol20 : d20.colLen 0 = 1 := le_antisymm (colLen_zero_ofBoundarySeq_le _)
    (hcol_gt _ 0 (by decide) (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
  have hcol11 : d11.colLen 0 = 2 := le_antisymm (colLen_zero_ofBoundarySeq_le _)
    (hcol_gt _ 1 (by decide) (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
  have hK0 : ∀ j : Fin 3, (![d43, d20, d11] j).colLen 0 ≤ 2 := fun j ↦ by
    fin_cases j <;> simp [hcol43, hcol20, hcol11]
  have hK1 : ∀ j : Fin 3, (![d43, ⊥, d11] j).colLen 0 ≤ 2 := fun j ↦ by
    fin_cases j <;> simp [hcol43, hcol11]
  have hK2 : ∀ j : Fin 3, (![d21, ⊥, d11] j).colLen 0 ≤ 2 := fun j ↦ by
    fin_cases j <;> simp [hcol21, hcol11]
  have hK3 : ∀ j : Fin 3, (![d21, ⊥, ⊥] j).colLen 0 ≤ 2 := fun j ↦ by
    fin_cases j <;> simp [hcol21]
  have hbot : paddedBoundarySeq ⊥ 2 = [false, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by simp), boundarySeq_bot]; simp
  have hb43 : paddedBoundarySeq d43 2 = [true, true, true, false, true, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol43,
      boundarySeq_ofBoundarySeq]; decide
  have hb21 : paddedBoundarySeq d21 2 = [true, false, true, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol21,
      boundarySeq_ofBoundarySeq]; decide
  have hb20 : paddedBoundarySeq d20 2 = [false, true, true, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol20,
      boundarySeq_ofBoundarySeq]; decide
  have hb11 : paddedBoundarySeq d11 2 = [true, false, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol11,
      boundarySeq_ofBoundarySeq]; decide
  have hbase0 : IsPaddedBoundaryPeelingStep d21 ⊥ 2 3 0 :=
    isPaddedBoundaryPeelingStep_of_paddedBoundarySeq_eq (by omega) (by simp) hb21
      (by omega) (by decide) rfl rfl (by rw [hbot]; decide)
  have hbase1 : IsPaddedBoundaryPeelingStep d11 ⊥ 2 2 0 :=
    isPaddedBoundaryPeelingStep_of_paddedBoundarySeq_eq (by omega) (by simp) hb11
      (by omega) (by decide) rfl rfl (by rw [hbot]; decide)
  have hbase2 : IsPaddedBoundaryPeelingStep d43 d21 2 4 1 :=
    isPaddedBoundaryPeelingStep_of_paddedBoundarySeq_eq (by omega) (by omega) hb43
      (by omega) (by decide) rfl rfl (by rw [hb21]; decide)
  have hbase3 : IsPaddedBoundaryPeelingStep d20 ⊥ 2 2 1 :=
    isPaddedBoundaryPeelingStep_of_paddedBoundarySeq_eq (by omega) (by simp) hb20
      (by omega) (by decide) rfl rfl (by rw [hbot]; decide)
  have hstep0 : IsPaddedBoundaryPeelingStep lam3 ⊥ 6 (3 * μ 0) (pos 0) := by
    have hs := isPaddedBoundaryPeelingStep_phiQuotient (by decide : 0 < 3)
      (![d21, ⊥, ⊥] : MultiPartition 3) hK3 (j := 0) hbase0
    rw [show Function.update (![d21, ⊥, ⊥] : MultiPartition 3) 0 ⊥ = MultiPartition.empty 3 from
      funext fun j ↦ by fin_cases j <;> rfl, phiQuotient_empty] at hs; simpa [lam3, μ, pos] using hs
  have hstep1 : IsPaddedBoundaryPeelingStep lam2 lam3 6 (3 * μ 1) (pos 1) := by
    have hs := isPaddedBoundaryPeelingStep_phiQuotient (by decide : 0 < 3)
      (![d21, ⊥, d11] : MultiPartition 3) hK2 (j := 2) hbase1
    rw [show Function.update (![d21, ⊥, d11] : MultiPartition 3) 2 ⊥ = ![d21, ⊥, ⊥] from
      funext fun j ↦ by fin_cases j <;> rfl] at hs; simpa [lam2, lam3, μ, pos] using hs
  have hstep2 : IsPaddedBoundaryPeelingStep lam1 lam2 6 (3 * μ 2) (pos 2) := by
    have hs := isPaddedBoundaryPeelingStep_phiQuotient (by decide : 0 < 3)
      (![d43, ⊥, d11] : MultiPartition 3) hK1 (j := 0) hbase2
    rw [show Function.update (![d43, ⊥, d11] : MultiPartition 3) 0 d21 = ![d21, ⊥, d11] from
      funext fun j ↦ by fin_cases j <;> rfl] at hs; simpa [lam1, lam2, μ, pos] using hs
  have hstep3 : IsPaddedBoundaryPeelingStep lam0 lam1 6 (3 * μ 3) (pos 3) := by
    have hs := isPaddedBoundaryPeelingStep_phiQuotient (by decide : 0 < 3)
      (![d43, d20, d11] : MultiPartition 3) hK0 (j := 1) hbase3
    rw [show Function.update (![d43, d20, d11] : MultiPartition 3) 1 ⊥ = ![d43, ⊥, d11] from
      funext fun j ↦ by fin_cases j <;> rfl] at hs; simpa [lam0, lam1, μ, pos] using hs
  let P : BoundaryPeeling 3 4 6 lam0 μ :=
    { chain := chain, chain_zero := rfl, chain_last := rfl, pos := pos,
      isStep := fun i ↦ by fin_cases i <;> assumption }
  have hc0 : countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 1) 6) (P.pos 0)
      (P.pos 0 + 3 * μ 0) = 1 := by
    have h := countZerosCongruentMod_phiQuotient_eq_rimHookHeight (by decide : 0 < 3)
      (![d21, ⊥, ⊥] : MultiPartition 3) hK3 (j := 0) hbase0
    have hr := rimHookHeight_eq_count_false_between hbase0; rw [hb21] at hr
    simpa [P, chain, lam3, pos, μ, hr.trans (by decide : _ = 1)] using h
  have hc1 : countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 2) 6) (P.pos 1)
      (P.pos 1 + 3 * μ 1) = 1 := by
    have h := countZerosCongruentMod_phiQuotient_eq_rimHookHeight (by decide : 0 < 3)
      (![d21, ⊥, d11] : MultiPartition 3) hK2 (j := 2) hbase1
    have hr := rimHookHeight_eq_count_false_between hbase1; rw [hb11] at hr
    simpa [P, chain, lam2, pos, μ, hr.trans (by decide : _ = 1)] using h
  have hc2 : countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 3) 6) (P.pos 2)
      (P.pos 2 + 3 * μ 2) = 1 := by
    have h := countZerosCongruentMod_phiQuotient_eq_rimHookHeight (by decide : 0 < 3)
      (![d43, ⊥, d11] : MultiPartition 3) hK1 (j := 0) hbase2
    have hr := rimHookHeight_eq_count_false_between hbase2; rw [hb43] at hr
    simpa [P, chain, lam1, pos, μ, hr.trans (by decide : _ = 1)] using h
  have hc3 : countZerosCongruentMod 3 (paddedBoundarySeq (P.chain 4) 6) (P.pos 3)
      (P.pos 3 + 3 * μ 3) = 0 := by
    have h := countZerosCongruentMod_phiQuotient_eq_rimHookHeight (by decide : 0 < 3)
      (![d43, d20, d11] : MultiPartition 3) hK0 (j := 1) hbase3
    have hr := rimHookHeight_eq_count_false_between hbase3; rw [hb20] at hr
    simpa [P, chain, lam0, pos, μ, hr.trans (by decide : _ = 0)] using h
  refine ⟨P, rfl, rfl, hc0, hc1, hc2, hc3, ?_⟩
  rw [rPeelingSign_def, Fin.prod_univ_four]; simp only [BoundaryPeeling.stepSign_def]
  rw [show (0 : Fin 4).succ = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
    show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl, hc0, hc1, hc2, hc3]
  decide

end Papers.arxiv_2107_11899
