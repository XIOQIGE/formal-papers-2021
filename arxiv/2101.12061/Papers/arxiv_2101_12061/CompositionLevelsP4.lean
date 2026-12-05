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

public import Papers.arxiv_2101_12061.CompositionLevelsP3

/-!
# Structural Decomposition and Enumeration of $Av_n(P_4)$

Formalization of Lemma 4.5 (Section 4.2, `\label{lemma:av9-avn(P4)}`) of Yap, Wehlau, and Zaguia,
*Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under
standard Lean axioms:

- **Simple permutations avoiding $P_4$**: `isSimplePerm_avoids_popP4_iff` and
  `isSimplePerm_avoids_popP4_of_two_le` (`1`, `12`, `21`, and `3142`).
- **Block constraints and avoidance equivalences**: `eq_perm1_of_skewSumPerm_avoids_popP4`,
  `eq_perm1_or_perm21_of_directSum_avoids_popP4`, `avoidsPOP_popP4_directSum_perm1_left_iff`,
  `avoidsPOP_popP4_directSum_perm21_left_iff`, `avoidsPOP_popP4_skewSum_perm1_right_iff`,
  `avoidsPOP_popP4_inflate_perm3142_iff`, and proof-claim erratum witness
  `erratum_lemma_4_5_proof_claims`.
- **Four-way partition and enumeration**: `popP4SetA`..`popP4SetD`, `avoidsPOP_popP4_partition`,
  `card_avoids_popP4` (`|Av_n(P_4)| = n * F(n)`), and `table_seqs_P4_formulas`
  (`table:av9-seqs-P4`).
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Helper lemmas for Lemma 4.5 -/

private lemma card_fin_Icc_eq {n : ℕ} (a b : Fin n) :
    (Finset.Icc a b).card = b.val + 1 - a.val := by
  have hmap : (Finset.Icc a b).map Fin.valEmbedding = Finset.Icc a.val b.val := by
    ext m
    simp only [Finset.mem_map, Finset.mem_Icc, Fin.valEmbedding_apply, Fin.le_def]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, hxm⟩ ↦ ⟨hxm ▸ ha, hxm ▸ hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨m, lt_of_le_of_lt hb b.isLt⟩, ⟨ha, hb⟩, rfl⟩⟩
  have hcard := congrArg Finset.card hmap
  rwa [Finset.card_map, Nat.card_Icc] at hcard

/-- Size of the four-block `3142` inflation `3142[1, 1, σ, 1]`. -/
theorem size_inflate_perm3142 (σ : PatternPerm) :
    (perm3142.inflate ![perm1, perm1, σ, perm1]).size = 3 + σ.size := by
  let α : Fin perm3142.size → PatternPerm := ![perm1, perm1, σ, perm1]
  have h : (perm3142.inflate α).size = ∑ r : Fin perm3142.size, (α r).size :=
    size_inflate perm3142 α
  change (perm3142.inflate α).size = 3 + σ.size
  rw [h]
  have hsum : (∑ r : Fin perm3142.size, (α r).size) =
      (α 0).size + (α 1).size + (α 2).size + (α 3).size := by
    have heq := Fintype.sum_equiv (Fin.castOrderIso size_perm3142).toEquiv
      (fun r ↦ (α r).size) (fun r : Fin 4 ↦ (α (r.cast size_perm3142.symm)).size)
      (fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_four]
    have h0c : (0 : Fin 4).cast size_perm3142.symm = 0 := Fin.ext (by simp [size_perm3142])
    have h1c : (1 : Fin 4).cast size_perm3142.symm = 1 := Fin.ext (by simp [size_perm3142])
    have h2c : (2 : Fin 4).cast size_perm3142.symm = 2 := Fin.ext (by simp [size_perm3142])
    have h3c : (3 : Fin 4).cast size_perm3142.symm = 3 := Fin.ext (by simp [size_perm3142])
    rw [h0c, h1c, h2c, h3c]
  have h0 : α 0 = perm1 := rfl
  have h1 : α 1 = perm1 := rfl
  have h2 : α 2 = σ := rfl
  have h3 : α 3 = perm1 := rfl
  rw [hsum, h0, h1, h2, h3, size_perm1]
  omega

/-! ### Simple permutations avoiding $P_4$ -/

/-- Lemma 4.5(a): A simple permutation avoids $P_4$ if and only if it is `1`, `12`, `21`, or
`3142`. -/
theorem isSimplePerm_avoids_popP4_iff {π : PatternPerm} (hπ : π.IsSimplePerm) :
    π.AvoidsPOP popP4 ↔ π = perm1 ∨ π = perm12 ∨ π = perm21 ∨ π = perm3142 := by
  refine ⟨fun hav ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl | rfl
    · exact avoidsPOP_popP4_witnesses.1
    · exact avoidsPOP_popP4_witnesses.2.1
    · exact avoidsPOP_popP4_witnesses.2.2.1
    · exact avoidsPOP_popP4_witnesses.2.2.2.2.1⟩
  by_cases h1 : π.size = 1
  · exact Or.inl (eq_perm1_of_size_eq_one h1)
  by_cases h2 : π.size = 2
  · rcases eq_of_size_eq_two h2 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  by_cases h3 : π.size = 3
  · exact absurd hπ (not_isSimplePerm_of_size_eq_three h3)
  have h4 : 4 ≤ π.size := by have := π.size_pos; omega
  have h3142 : perm3142 ≤ π := by
    rcases hπ.perm2413_le_or_perm3142_le h4 with hle | hle
    · exact absurd (hav.anti_left hle) avoidsPOP_popP4_witnesses.2.2.2.2.2
    · exact hle
  obtain ⟨p₀, p₁, p₂, p₃, h01, h12, h23, hv13, hv30, hv02⟩ := (perm3142_le_iff π).mp h3142
  have hp4 := (avoidsPOP_popP4_iff π).mp hav
  have hcol_01 : ∀ x : Fin π.size, ¬ (p₀ < x ∧ x < p₁) := fun x ⟨hx0, hx1⟩ ↦
    (hp4 p₀ x p₁ p₂ hx0 hx1 h12).trans (hv13.trans hv30) |> lt_irrefl _
  have hcol_gt3 : ∀ x : Fin π.size, ¬ (p₃ < x) := fun x hx3 ↦
    lt_asymm hv30 (hp4 p₀ p₁ p₃ x h01 (h12.trans h23) hx3)
  have hleft_lt : ∀ x : Fin π.size, x < p₀ → π.perm x < π.perm p₁ := fun x hx0 ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · exact absurd (π.perm.injective heq) (hx0.trans h01).ne'
    · exact lt_asymm hgt (hp4 x p₀ p₁ p₂ hx0 h01 h12)
  have hmid_gt : ∀ x : Fin π.size, p₁ < x → x < p₃ → π.perm p₀ < π.perm x := fun x h1x hx3 ↦ by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · exact absurd (π.perm.injective heq) (h01.trans h1x).ne'
    · exact lt_asymm hlt (hp4 p₀ p₁ x p₃ h01 h1x hx3)
  have hp0_zero : p₀.val = 0 := by
    by_contra hpos
    have hsum : π.IsSumReducible := by
      rw [isSumReducible_iff]
      refine ⟨p₀.val, Nat.pos_of_ne_zero hpos, p₀.isLt, fun i j hi hj ↦ ?_⟩
      have hip1 : π.perm i < π.perm p₁ := hleft_lt i (Fin.lt_def.mpr hi)
      have hp0j : p₀ ≤ j := Fin.le_def.mpr hj
      have hj_le_p3 : j ≤ p₃ := by
        by_contra hgt
        exact hcol_gt3 j (not_le.mp hgt)
      rcases eq_or_lt_of_le hp0j with rfl | hp0_lt_j
      · exact hip1.trans (hv13.trans hv30)
      · rcases lt_trichotomy j p₁ with hjp1 | rfl | hp1j
        · exact absurd ⟨hp0_lt_j, hjp1⟩ (hcol_01 j)
        · exact hip1
        · rcases eq_or_lt_of_le hj_le_p3 with rfl | hjp3
          · exact hip1.trans hv13
          · exact hip1.trans (hv13.trans (hv30.trans (hmid_gt j hp1j hjp3)))
    exact (isSumIrreducible_iff π).mp (hπ.isSumIrreducible (by omega)) hsum
  have hp3_last : p₃.val = π.size - 1 := by
    have h1 : p₃.val < π.size := p₃.isLt
    have h2 : ¬ p₃ < ⟨π.size - 1, by omega⟩ := hcol_gt3 ⟨π.size - 1, by omega⟩
    rw [Fin.lt_def] at h2
    simp only at h2
    omega
  have hp1_one : p₁.val = 1 := by
    have h01' : 0 < p₁.val := by rw [Fin.lt_def] at h01; omega
    by_contra hne
    have h1lt : (1 : ℕ) < p₁.val := by omega
    have hlt0 : p₀ < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp [hp0_zero])
    have hlt1 : (⟨1, by omega⟩ : Fin π.size) < p₁ := Fin.lt_def.mpr (by simp [h1lt])
    exact hcol_01 ⟨1, by omega⟩ ⟨hlt0, hlt1⟩
  have hsz4 : π.size = 4 := by
    by_contra hne4
    have h5 : 5 ≤ π.size := by omega
    let a : Fin π.size := ⟨2, by omega⟩
    let b : Fin π.size := ⟨π.size - 2, by omega⟩
    have hab_le : a ≤ b := Fin.le_def.mpr (by simp only [a, b]; omega)
    let c : Fin π.size := ⟨3, by omega⟩
    let d : Fin π.size := ⟨π.size - 1, by omega⟩
    have hcd_le : c ≤ d := Fin.le_def.mpr (by simp only [c, d]; omega)
    have hsub : (Finset.Icc a b).image π.perm ⊆ Finset.Icc c d := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      simp only [Finset.mem_Icc, Fin.le_def, a, b] at hx
      have h1x : p₁ < x := Fin.lt_def.mpr (by simp only [hp1_one]; omega)
      have hx3 : x < p₃ := Fin.lt_def.mpr (by simp only [hp3_last]; omega)
      have h0x : π.perm p₀ < π.perm x := hmid_gt x h1x hx3
      have h1v : (π.perm p₁).val < (π.perm p₃).val := Fin.lt_def.mp hv13
      have h3v : (π.perm p₃).val < (π.perm p₀).val := Fin.lt_def.mp hv30
      have h0v : (π.perm p₀).val < (π.perm x).val := Fin.lt_def.mp h0x
      have hxmax : (π.perm x).val < π.size := (π.perm x).isLt
      simp only [Finset.mem_Icc, Fin.le_def, c, d]
      omega
    have hcard : (Finset.Icc c d).card ≤ ((Finset.Icc a b).image π.perm).card := by
      rw [Finset.card_image_of_injective _ π.perm.injective, card_fin_Icc_eq, card_fin_Icc_eq]
      simp only [a, b, c, d]
      omega
    have himg : (Finset.Icc a b).image π.perm = Finset.Icc c d :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hint : π.IsInterval a b := (isInterval_iff π a b).mpr ⟨hab_le, c, d, hcd_le, himg⟩
    rcases (isSimplePerm_iff π).mp hπ a b hint with heq | ⟨ha0, _⟩
    · have : a.val = b.val := congrArg Fin.val heq
      simp only [a, b] at this; omega
    · simp only [a] at ha0; omega
  rcases (isSimplePerm_iff_of_size_eq_four hsz4).mp hπ with rfl | rfl
  · exact absurd hav avoidsPOP_popP4_witnesses.2.2.2.2.2
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Simple permutations of size `≥ 2` avoiding $P_4$ are precisely `12`, `21`, and `3142`. -/
theorem isSimplePerm_avoids_popP4_of_two_le {π : PatternPerm} (hπ : π.IsSimplePerm)
    (h2 : 2 ≤ π.size) : π.AvoidsPOP popP4 ↔ π = perm12 ∨ π = perm21 ∨ π = perm3142 := by
  rw [isSimplePerm_avoids_popP4_iff hπ]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · simp at h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro h; exact Or.inr h

/-! ### Block constraints and avoidance equivalences for Lemma 4.5 -/

/-- Lemma 4.5(b): if `α ⊖ β` avoids $P_4$ and `2 ≤ α.size`, then `β = 1`. -/
theorem eq_perm1_of_skewSumPerm_avoids_popP4_of_two_le {α β : PatternPerm} (h2 : 2 ≤ α.size)
    (hav : (α.skewSum β).AvoidsPOP popP4) : β = perm1 := by
  by_contra hne
  have hβ2 : 2 ≤ β.size := by
    have := β.size_pos
    by_contra hlt
    exact hne (eq_perm1_of_size_eq_one (by omega))
  have hp4 := (avoidsPOP_popP4_iff (α.skewSum β)).mp hav
  have hsz := size_skewSum α β
  let i : Fin (α.skewSum β).size := ⟨0, by omega⟩
  let j : Fin (α.skewSum β).size := ⟨1, by omega⟩
  let m : Fin (α.skewSum β).size := ⟨α.size, by omega⟩
  let r : Fin (α.skewSum β).size := ⟨α.size + 1, by omega⟩
  have hlt := hp4 i j m r (Fin.lt_def.mpr (by simp [i, j]))
    (Fin.lt_def.mpr (by simp [j, m]; omega)) (Fin.lt_def.mpr (by simp [m, r]))
  rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum] at hlt
  have hi_lt : i.val < α.size := by simp [i]; omega
  have hm_ge : ¬ m.val < α.size := by simp [m]
  rw [dite_eq_left_of_eq_true (eq_true hi_lt), dite_eq_right_of_eq_false (eq_false hm_ge)] at hlt
  have hlt_β := (β.perm ⟨m.val - α.size, by simp [m]; omega⟩).isLt
  omega

/-- Lemma 4.5(b) (`\label{lemma:av9-avn(P4)}`): if `21[α, β]` avoids $P_4$ and `α ≠ 1` is
skew-sum indecomposable, then `β = 1`. -/
theorem eq_perm1_of_skewSumPerm_avoids_popP4 {α β : PatternPerm}
    (_hind : α.IsSkewIrreducible) (hne : α ≠ perm1)
    (hav : (α.skewSum β).AvoidsPOP popP4) : β = perm1 :=
  eq_perm1_of_skewSumPerm_avoids_popP4_of_two_le
    (by have := α.size_pos; by_contra hlt; exact hne (eq_perm1_of_size_eq_one (by omega))) hav

/-- Lemma 4.5(c) (`\label{lemma:av9-avn(P4)}`): if `12[α, β]` avoids $P_4$ and `α` is sum
indecomposable, then `α = 1` or `α = 21`. -/
theorem eq_perm1_or_perm21_of_directSum_avoids_popP4 {α β : PatternPerm}
    (hind : α.IsSumIrreducible) (hav : (α.directSum β).AvoidsPOP popP4) :
    α = perm1 ∨ α = perm21 := by
  have hα3 : α.AvoidsPOP popP3 := by
    rw [avoidsPOP_popP3_iff]
    intro i j m hij hjm
    have hszd := size_directSum α β
    have hlt := (avoidsPOP_popP4_iff (α.directSum β)).mp hav
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨m.val, by omega⟩
      ⟨α.size, by have := β.size_pos; omega⟩
      (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm) (Fin.lt_def.mpr (by dsimp; exact m.isLt))
    rw [Fin.lt_def, val_perm_directSum, val_perm_directSum,
      dite_eq_left_of_eq_true (eq_true (by dsimp; exact i.isLt)),
      dite_eq_left_of_eq_true (eq_true (by dsimp; exact m.isLt))] at hlt
    exact Fin.lt_def.mpr (by dsimp at hlt; exact hlt)
  exact eq_perm1_or_perm21_of_isSumIndecomposable_of_avoids_popP3 hind hα3

/-- Sharp Claim 1 of Lemma 4.5: `12[1, σ]` avoids $P_4$ iff `σ` avoids $P_4$. -/
theorem avoidsPOP_popP4_directSum_perm1_left_iff (σ : PatternPerm) :
    (perm1.directSum σ).AvoidsPOP popP4 ↔ σ.AvoidsPOP popP4 := by
  refine ⟨fun h ↦ h.anti_left (le_directSum_right perm1 σ), fun h ↦ ?_⟩
  rw [avoidsPOP_popP4_iff] at h ⊢
  intro i j m r hij hjm hmr
  have hij' : i.val < j.val := hij
  have hjm' : j.val < m.val := hjm
  have hmr' : m.val < r.val := hmr
  have hsz1 : perm1.size = 1 := size_perm1
  have hszd : (perm1.directSum σ).size = 1 + σ.size := by rw [size_directSum, hsz1]
  rw [Fin.lt_def, val_perm_directSum, val_perm_directSum]
  by_cases hi : i.val < perm1.size
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    by_cases hm : m.val < perm1.size
    · omega
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      have h0 : (perm1.perm ⟨i.val, hi⟩).val = 0 := Fin.val_eq_zero _
      omega
  · have hm : ¬ m.val < perm1.size := by omega
    rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hm)]
    have hi_lt' := i.isLt
    have hj_lt' := j.isLt
    have hm_lt' := m.isLt
    have hr_lt' := r.isLt
    have hlt := h ⟨i.val - perm1.size, by omega⟩ ⟨j.val - perm1.size, by omega⟩
      ⟨m.val - perm1.size, by omega⟩ ⟨r.val - perm1.size, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))
    rw [Fin.lt_def] at hlt
    omega

/-- Sharp Claim 2 of Lemma 4.5: `12[21, σ]` avoids $P_4$ iff `σ` avoids $P_4$. -/
theorem avoidsPOP_popP4_directSum_perm21_left_iff (σ : PatternPerm) :
    (perm21.directSum σ).AvoidsPOP popP4 ↔ σ.AvoidsPOP popP4 := by
  refine ⟨fun h ↦ h.anti_left (le_directSum_right perm21 σ), fun h ↦ ?_⟩
  rw [avoidsPOP_popP4_iff] at h ⊢
  intro i j m r hij hjm hmr
  have hij' : i.val < j.val := hij
  have hjm' : j.val < m.val := hjm
  have hmr' : m.val < r.val := hmr
  have hsz21 : perm21.size = 2 := size_perm21
  have hszd : (perm21.directSum σ).size = 2 + σ.size := by rw [size_directSum, hsz21]
  rw [Fin.lt_def, val_perm_directSum, val_perm_directSum]
  have hm : ¬ m.val < perm21.size := by omega
  rw [dite_eq_right_of_eq_false (eq_false hm)]
  by_cases hi : i.val < perm21.size
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hlt := (perm21.perm ⟨i.val, hi⟩).isLt
    omega
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    have hi_lt' := i.isLt
    have hj_lt' := j.isLt
    have hm_lt' := m.isLt
    have hr_lt' := r.isLt
    have hlt := h ⟨i.val - perm21.size, by omega⟩ ⟨j.val - perm21.size, by omega⟩
      ⟨m.val - perm21.size, by omega⟩ ⟨r.val - perm21.size, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))
    rw [Fin.lt_def] at hlt
    omega

/-- Sharp Claim 3 of Lemma 4.5: `21[σ, 1]` avoids $P_4$ iff `σ` avoids $P_3$. -/
theorem avoidsPOP_popP4_skewSum_perm1_right_iff (σ : PatternPerm) :
    (σ.skewSum perm1).AvoidsPOP popP4 ↔ σ.AvoidsPOP popP3 := by
  rw [avoidsPOP_popP4_iff, avoidsPOP_popP3_iff]
  constructor
  · intro h i j m hij hjm
    have hszs := size_skewSum σ perm1
    have hsz1 : perm1.size = 1 := size_perm1
    have hlt := h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨m.val, by omega⟩ ⟨σ.size, by omega⟩
      (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm) (Fin.lt_def.mpr (by dsimp; exact m.isLt))
    rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum,
      dite_eq_left_of_eq_true (eq_true (by dsimp; exact i.isLt)),
      dite_eq_left_of_eq_true (eq_true (by dsimp; exact m.isLt))] at hlt
    dsimp at hlt
    exact Fin.lt_def.mpr (by omega)
  · intro h i j m r hij hjm hmr
    have hij' : i.val < j.val := hij
    have hjm' : j.val < m.val := hjm
    have hmr' : m.val < r.val := hmr
    have hsz1 : perm1.size = 1 := size_perm1
    have hszs : (σ.skewSum perm1).size = σ.size + 1 := by rw [size_skewSum, hsz1]
    have hr_lt := r.isLt
    have hm_lt : m.val < σ.size := by omega
    have hj_lt : j.val < σ.size := by omega
    have hi_lt : i.val < σ.size := by omega
    rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum,
      dite_eq_left_of_eq_true (eq_true hi_lt), dite_eq_left_of_eq_true (eq_true hm_lt)]
    have hlt := h ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ ⟨m.val, hm_lt⟩
      (Fin.lt_def.mpr hij') (Fin.lt_def.mpr hjm')
    rw [Fin.lt_def] at hlt
    omega

/-- Sharp Claim 4 of Lemma 4.5: `3142[1, 1, σ, 1]` avoids $P_4$ iff `σ` avoids $P_3$. -/
theorem avoidsPOP_popP4_inflate_perm3142_iff (σ : PatternPerm) :
    (perm3142.inflate ![perm1, perm1, σ, perm1]).AvoidsPOP popP4 ↔ σ.AvoidsPOP popP3 := by
  let α : Fin perm3142.size → PatternPerm := ![perm1, perm1, σ, perm1]
  change (perm3142.inflate α).AvoidsPOP popP4 ↔ σ.AvoidsPOP popP3
  rw [avoidsPOP_popP4_iff, avoidsPOP_popP3_iff]
  constructor
  · intro h i j m hij hjm
    have hlt := h (inflateBlockEmb perm3142 α 2 i) (inflateBlockEmb perm3142 α 2 j)
      (inflateBlockEmb perm3142 α 2 m) (inflateBlockEmb perm3142 α 3 0)
      (inflateBlockEmb_lt_iff.mpr (Or.inr ⟨rfl, hij⟩))
      (inflateBlockEmb_lt_iff.mpr (Or.inr ⟨rfl, hjm⟩))
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
    rw [← inflateBlockPatternEmb_apply perm3142 α 2 i,
      ← inflateBlockPatternEmb_apply perm3142 α 2 m] at hlt
    exact ((inflateBlockPatternEmb perm3142 α 2).perm_apply_lt_iff i m).mp hlt
  · intro h x y z w hxy hyz hzw
    obtain ⟨rx, ix, rfl⟩ := exists_inflateBlockEmb perm3142 α x
    obtain ⟨ry, iy, rfl⟩ := exists_inflateBlockEmb perm3142 α y
    obtain ⟨rz, iz, rfl⟩ := exists_inflateBlockEmb perm3142 α z
    obtain ⟨rw_, iw, rfl⟩ := exists_inflateBlockEmb perm3142 α w
    have hxy' : rx ≤ ry := by
      by_contra hlt
      exact not_lt_of_ge hxy.le (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hlt)))
    have hyz' : ry ≤ rz := by
      by_contra hlt
      exact not_lt_of_ge hyz.le (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hlt)))
    have hzw' : rz ≤ rw_ := by
      by_contra hlt
      exact not_lt_of_ge hzw.le (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hlt)))
    have hn3 : rz ≠ 3 := by
      rintro rfl
      have hrw : rw_ = 3 := le_antisymm (Fin.le_last rw_) hzw'
      subst hrw
      rw [inflateBlockEmb_lt_iff] at hzw
      rcases hzw with hlt | ⟨_, hizw⟩
      · exact absurd hlt (lt_irrefl _)
      · have h1 : iz.val < 1 := iz.isLt
        have h2 : iw.val < 1 := iw.isLt
        rw [Fin.lt_def] at hizw; omega
    by_cases hrxz : rx = rz
    · have hrx2 : rx = 2 := by
        have hx2 : rx = ry := le_antisymm hxy' (hrxz ▸ hyz')
        subst hrxz; subst hx2
        rw [inflateBlockEmb_lt_iff] at hxy hyz
        rcases hxy with hlt | ⟨_, hixy⟩
        · exact absurd hlt (lt_irrefl _)
        · rcases hyz with hlt | ⟨_, hiyz⟩
          · exact absurd hlt (lt_irrefl _)
          · fin_cases rx
            · have h1 : ix.val < 1 := ix.isLt; have h2 : iy.val < 1 := iy.isLt
              rw [Fin.lt_def] at hixy; omega
            · have h1 : ix.val < 1 := ix.isLt; have h2 : iy.val < 1 := iy.isLt
              rw [Fin.lt_def] at hixy; omega
            · rfl
            · exact absurd rfl hn3
      have hrz : rz = 2 := hrxz.symm.trans hrx2
      subst hrxz; subst hrx2
      have hxy2 : ry = 2 := le_antisymm hyz' hxy'
      subst hxy2
      rw [inflateBlockEmb_lt_iff] at hxy hyz
      rcases hxy with hlt | ⟨_, hixy⟩
      · exact absurd hlt (lt_irrefl _)
      · rcases hyz with hlt | ⟨_, hiyz⟩
        · exact absurd hlt (lt_irrefl _)
        · rw [← inflateBlockPatternEmb_apply perm3142 α 2 ix,
            ← inflateBlockPatternEmb_apply perm3142 α 2 iz,
            (inflateBlockPatternEmb perm3142 α 2).perm_apply_lt_iff]
          exact h ix iy iz hixy hiyz
    · rw [perm_inflate_block_lt_iff hrxz]
      have hrxz_lt : rx < rz := lt_of_le_of_ne (hxy'.trans hyz') hrxz
      have not_01 : ¬ (rx = 0 ∧ rz = 1) := by
        rintro ⟨rfl, rfl⟩
        have hy_cases : ry = 0 ∨ ry = 1 := by
          have h1 : ry.val ≤ (1 : Fin perm3142.size).val := Fin.le_def.mp hyz'
          have h1v : (1 : Fin perm3142.size).val = 1 := rfl
          have : ry.val = 0 ∨ ry.val = 1 := by omega
          exact this.imp Fin.ext Fin.ext
        rcases hy_cases with rfl | rfl
        · rw [inflateBlockEmb_lt_iff] at hxy
          rcases hxy with hlt | ⟨_, hixy⟩
          · exact absurd hlt (lt_irrefl _)
          · have h1 : ix.val < 1 := ix.isLt; have h2 : iy.val < 1 := iy.isLt
            rw [Fin.lt_def] at hixy; omega
        · rw [inflateBlockEmb_lt_iff] at hyz
          rcases hyz with hlt | ⟨_, hiyz⟩
          · exact absurd hlt (lt_irrefl _)
          · have h1 : iy.val < 1 := iy.isLt; have h2 : iz.val < 1 := iz.isLt
            rw [Fin.lt_def] at hiyz; omega
      have hsz4 : perm3142.size = 4 := size_perm3142
      have hr4 : rx.val < 4 := by have := rx.isLt; omega
      have hs4 : rz.val < 4 := by have := rz.isLt; omega
      have hlt_nat : rx.val < rz.val := hrxz_lt
      have hz3 : rz.val ≠ 3 := fun h ↦ hn3 (Fin.ext (by simp [h]))
      have hn01' : ¬ (rx.val = 0 ∧ rz.val = 1) := fun ⟨h0, h1⟩ ↦
        not_01 ⟨Fin.ext (by simp [h0]), Fin.ext (by simp [h1])⟩
      have hcases : (rx.val = 0 ∧ rz.val = 2) ∨ (rx.val = 1 ∧ rz.val = 2) := by omega
      have h0 : (perm3142.perm (0 : Fin perm3142.size)).val = 2 := by decide
      have h1 : (perm3142.perm (1 : Fin perm3142.size)).val = 0 := by decide
      have h2 : (perm3142.perm (2 : Fin perm3142.size)).val = 3 := by decide
      have hrx_eq : (rx = 0 ∧ rz = 2) ∨ (rx = 1 ∧ rz = 2) :=
        hcases.imp (fun ⟨a, b⟩ ↦ ⟨Fin.ext a, Fin.ext b⟩) (fun ⟨a, b⟩ ↦ ⟨Fin.ext a, Fin.ext b⟩)
      rcases hrx_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Fin.lt_def, h0, h2]; decide
      · rw [Fin.lt_def, h1, h2]; decide

private lemma not_avoidsPOP_popP3_perm312 : ¬ perm312.AvoidsPOP popP3 := by
  intro h
  have hlt := (avoidsPOP_popP3_iff perm312).mp h 0 1 2 (by decide) (by decide)
  rw [Fin.lt_def] at hlt
  erw [val_perm_perm312 0, val_perm_perm312 2] at hlt
  simp at hlt

/-- Erratum to the proof of Lemma 4.5 (`L2032, L2033, L2035`): items 1, 2, and 4 in the
proof list accidentally swap `P_3` and `P_4`, refuted by `σ = perm312` at `n = 4, 5, 6`
(respectively `12[1, 312] ∈ Av_4(P_4)`, `12[21, 312] ∈ Av_5(P_4)`, and
`3142[1, 1, 312, 1] ∉ Av_6(P_4)`). -/
theorem erratum_lemma_4_5_proof_claims :
    perm312 ∈ avoidsPOPOfSize 3 popP4 ∧
    ¬ perm312.AvoidsPOP popP3 ∧
    perm1.directSum perm312 ∈ avoidsPOPOfSize 4 popP4 ∧
    perm21.directSum perm312 ∈ avoidsPOPOfSize 5 popP4 ∧
    ¬ (perm3142.inflate ![perm1, perm1, perm312, perm1]).AvoidsPOP popP4 := by
  refine ⟨by rw [table6_avoidsPOP_popP4_checks.2.2.2.2.2.2.1, permsOfSize_three_eq]; simp,
    not_avoidsPOP_popP3_perm312, ?_, ?_, ?_⟩
  · rw [mem_avoidsPOPOfSize]
    exact ⟨by simp [size_directSum, size_perm1, size_perm312],
      (avoidsPOP_popP4_directSum_perm1_left_iff perm312).mpr avoidsPOP_popP4_witnesses.2.2.2.1⟩
  · rw [mem_avoidsPOPOfSize]
    exact ⟨by simp [size_directSum, size_perm21, size_perm312],
      (avoidsPOP_popP4_directSum_perm21_left_iff perm312).mpr avoidsPOP_popP4_witnesses.2.2.2.1⟩
  · rw [avoidsPOP_popP4_inflate_perm3142_iff]
    exact not_avoidsPOP_popP3_perm312

/-! ### Four-way partition and enumeration of $Av_n(P_4)$ -/

/-- Embedding `σ ↦ 12[1, σ]`. -/
def popP4MapA : PatternPerm ↪ PatternPerm where
  toFun σ := perm1.directSum σ
  inj' _ _ h := (directSum_inj_of_size_eq rfl h).2

/-- Embedding `σ ↦ 12[21, σ]`. -/
def popP4MapB : PatternPerm ↪ PatternPerm where
  toFun σ := perm21.directSum σ
  inj' _ _ h := (directSum_inj_of_size_eq rfl h).2

/-- Embedding `σ ↦ 21[σ, 1]`. -/
def popP4MapC : PatternPerm ↪ PatternPerm where
  toFun σ := σ.skewSum perm1
  inj' _ _ h := (skewSum_inj_of_isSkewIrreducible_right
    isSkewIrreducible_perm1 isSkewIrreducible_perm1 h).1

/-- Embedding `σ ↦ 3142[1, 1, σ, 1]`. -/
def popP4MapD : PatternPerm ↪ PatternPerm where
  toFun σ := perm3142.inflate ![perm1, perm1, σ, perm1]
  inj' _ _ h := by
    have hf := inflate_blocks_unique_of_four_le isSimplePerm_perm3142 (by decide) h
    simpa using congrFun hf 2

theorem popP4MapA_def :
    popP4MapA = ⟨fun σ ↦ perm1.directSum σ, fun _ _ h ↦ (directSum_inj_of_size_eq rfl h).2⟩ := by
  rfl

theorem popP4MapB_def :
    popP4MapB = ⟨fun σ ↦ perm21.directSum σ, fun _ _ h ↦ (directSum_inj_of_size_eq rfl h).2⟩ := by
  rfl

theorem popP4MapC_def :
    popP4MapC = ⟨fun σ ↦ σ.skewSum perm1, fun _ _ h ↦
      (skewSum_inj_of_isSkewIrreducible_right
        isSkewIrreducible_perm1 isSkewIrreducible_perm1 h).1⟩ := by rfl

theorem popP4MapD_def :
    popP4MapD = ⟨fun σ ↦ perm3142.inflate ![perm1, perm1, σ, perm1], fun _ _ h ↦ by
      have hf := inflate_blocks_unique_of_four_le isSimplePerm_perm3142 (by decide) h
      simpa using congrFun hf 2⟩ := by rfl

@[simp, grind =] theorem popP4MapA_apply (σ : PatternPerm) :
    popP4MapA σ = perm1.directSum σ := by rfl
@[simp, grind =] theorem popP4MapB_apply (σ : PatternPerm) :
    popP4MapB σ = perm21.directSum σ := by rfl
@[simp, grind =] theorem popP4MapC_apply (σ : PatternPerm) :
    popP4MapC σ = σ.skewSum perm1 := by rfl
@[simp, grind =] theorem popP4MapD_apply (σ : PatternPerm) :
    popP4MapD σ = perm3142.inflate ![perm1, perm1, σ, perm1] := by rfl

/-- Set $A_n = \{12[1, \sigma] : \sigma \in Av_{n-1}(P_4)\}$ (Lemma 4.5). -/
def popP4SetA (n : ℕ) : Finset PatternPerm := (avoidsPOPOfSize (n - 1) popP4).map popP4MapA
/-- Set $B_n = \{12[21, \sigma] : \sigma \in Av_{n-2}(P_4)\}$ (Lemma 4.5). -/
def popP4SetB (n : ℕ) : Finset PatternPerm := (avoidsPOPOfSize (n - 2) popP4).map popP4MapB
/-- Set $C_n = \{21[\sigma, 1] : \sigma \in Av_{n-1}(P_3)\}$ (Lemma 4.5). -/
def popP4SetC (n : ℕ) : Finset PatternPerm := (avoidsPOPOfSize (n - 1) popP3).map popP4MapC
/-- Set $D_n = \{3142[1, 1, \sigma, 1] : \sigma \in Av_{n-3}(P_3)\}$ (Lemma 4.5). -/
def popP4SetD (n : ℕ) : Finset PatternPerm := (avoidsPOPOfSize (n - 3) popP3).map popP4MapD

theorem popP4SetA_def (n : ℕ) :
    popP4SetA n = (avoidsPOPOfSize (n - 1) popP4).map popP4MapA := by rfl
theorem popP4SetB_def (n : ℕ) :
    popP4SetB n = (avoidsPOPOfSize (n - 2) popP4).map popP4MapB := by rfl
theorem popP4SetC_def (n : ℕ) :
    popP4SetC n = (avoidsPOPOfSize (n - 1) popP3).map popP4MapC := by rfl
theorem popP4SetD_def (n : ℕ) :
    popP4SetD n = (avoidsPOPOfSize (n - 3) popP3).map popP4MapD := by rfl

@[simp, grind =] theorem mem_popP4SetA {n : ℕ} {π : PatternPerm} :
    π ∈ popP4SetA n ↔ ∃ σ ∈ avoidsPOPOfSize (n - 1) popP4, perm1.directSum σ = π := by
  simp [popP4SetA_def]

@[simp, grind =] theorem mem_popP4SetB {n : ℕ} {π : PatternPerm} :
    π ∈ popP4SetB n ↔ ∃ σ ∈ avoidsPOPOfSize (n - 2) popP4, perm21.directSum σ = π := by
  simp [popP4SetB_def]

@[simp, grind =] theorem mem_popP4SetC {n : ℕ} {π : PatternPerm} :
    π ∈ popP4SetC n ↔ ∃ σ ∈ avoidsPOPOfSize (n - 1) popP3, σ.skewSum perm1 = π := by
  simp [popP4SetC_def]

@[simp, grind =] theorem mem_popP4SetD {n : ℕ} {π : PatternPerm} :
    π ∈ popP4SetD n ↔
      ∃ σ ∈ avoidsPOPOfSize (n - 3) popP3, perm3142.inflate ![perm1, perm1, σ, perm1] = π := by
  simp [popP4SetD_def]

private lemma avoidsPOP_popP4_perm3142_blocks {α : Fin perm3142.size → PatternPerm}
    (hav : (perm3142.inflate α).AvoidsPOP popP4) :
    α 0 = perm1 ∧ α 1 = perm1 ∧ α 3 = perm1 := by
  have hp4 := (avoidsPOP_popP4_iff (perm3142.inflate α)).mp hav
  refine ⟨?_, ?_, ?_⟩
  · refine eq_perm1_of_size_eq_one ?_
    by_contra hne
    have h2 : 2 ≤ (α 0).size := by have := (α 0).size_pos; omega
    have hlt := hp4 (inflateBlockEmb perm3142 α 0 ⟨0, by omega⟩)
      (inflateBlockEmb perm3142 α 0 ⟨1, by omega⟩)
      (inflateBlockEmb perm3142 α 1 0) (inflateBlockEmb perm3142 α 2 0)
      (inflateBlockEmb_lt_iff.mpr (Or.inr ⟨rfl, Fin.lt_def.mpr (by simp)⟩))
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
    rw [perm_inflate_block_lt_iff (by decide)] at hlt
    exact absurd hlt (by decide)
  · refine eq_perm1_of_size_eq_one ?_
    by_contra hne
    have h2 : 2 ≤ (α 1).size := by have := (α 1).size_pos; omega
    have hlt := hp4 (inflateBlockEmb perm3142 α 0 0)
      (inflateBlockEmb perm3142 α 1 ⟨0, by omega⟩)
      (inflateBlockEmb perm3142 α 1 ⟨1, by omega⟩)
      (inflateBlockEmb perm3142 α 3 0)
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
      (inflateBlockEmb_lt_iff.mpr (Or.inr ⟨rfl, Fin.lt_def.mpr (by simp)⟩))
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
    rw [perm_inflate_block_lt_iff (by decide)] at hlt
    exact absurd hlt (by decide)
  · refine eq_perm1_of_size_eq_one ?_
    by_contra hne
    have h2 : 2 ≤ (α 3).size := by have := (α 3).size_pos; omega
    have hlt := hp4 (inflateBlockEmb perm3142 α 0 0)
      (inflateBlockEmb perm3142 α 1 0)
      (inflateBlockEmb perm3142 α 3 ⟨0, by omega⟩)
      (inflateBlockEmb perm3142 α 3 ⟨1, by omega⟩)
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
      (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
      (inflateBlockEmb_lt_iff.mpr (Or.inr ⟨rfl, Fin.lt_def.mpr (by simp)⟩))
    rw [perm_inflate_block_lt_iff (by decide)] at hlt
    exact absurd hlt (by decide)

/-- Pairwise disjointness and exhaustion of `Av_n(P_4) = A_n ⊔ B_n ⊔ C_n ⊔ D_n` for `n ≥ 4`
(Lemma 4.5). -/
theorem avoidsPOP_popP4_partition {n : ℕ} (hn : 4 ≤ n) :
    avoidsPOPOfSize n popP4 =
      popP4SetA n ∪ popP4SetB n ∪ popP4SetC n ∪ popP4SetD n ∧
    Disjoint (popP4SetA n) (popP4SetB n) ∧
    Disjoint (popP4SetA n) (popP4SetC n) ∧
    Disjoint (popP4SetA n) (popP4SetD n) ∧
    Disjoint (popP4SetB n) (popP4SetC n) ∧
    Disjoint (popP4SetB n) (popP4SetD n) ∧
    Disjoint (popP4SetC n) (popP4SetD n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext π
    simp only [Finset.mem_union, mem_popP4SetA, mem_popP4SetB, mem_popP4SetC, mem_popP4SetD,
      mem_avoidsPOPOfSize]
    constructor
    · rintro ⟨hsz, hav⟩
      obtain ⟨σ, hσ_simp, hσ2, α, rfl⟩ := exists_inflate_isSimplePerm_of_two_le (π := π) (by omega)
      have hσ_av : σ.AvoidsPOP popP4 := hav.anti_left (le_inflate_base σ α)
      rcases (isSimplePerm_avoids_popP4_of_two_le hσ_simp hσ2).mp hσ_av with
        rfl | rfl | rfl
      · have hdec : (perm12.inflate α).IsSumReducible :=
          (isSumReducible_iff_exists_directSum _).mpr ⟨α 0, α 1, perm12_inflate α⟩
        obtain ⟨⟨γ, δ⟩, ⟨hγ, hπ⟩, _⟩ := existsUnique_directSum_left_irreducible hdec
        dsimp only at hγ hπ
        have hπ' := hπ
        rw [hπ] at hsz hav
        rcases eq_perm1_or_perm21_of_directSum_avoids_popP4 hγ hav with rfl | rfl
        · left; left; left
          refine ⟨δ, ⟨?_, (avoidsPOP_popP4_directSum_perm1_left_iff δ).mp hav⟩, hπ'.symm⟩
          simp only [size_directSum, size_perm1] at hsz; omega
        · left; left; right
          refine ⟨δ, ⟨?_, (avoidsPOP_popP4_directSum_perm21_left_iff δ).mp hav⟩, hπ'.symm⟩
          simp only [size_directSum, size_perm21] at hsz; omega
      · have hdec : (perm21.inflate α).IsSkewReducible :=
          (isSkewReducible_iff_exists_skewSum _).mpr ⟨α 0, α 1, perm21_inflate α⟩
        obtain ⟨⟨γ, δ⟩, ⟨hγ, hπ⟩, _⟩ := existsUnique_skewSum_left_irreducible hdec
        dsimp only at hγ hπ
        have hπ' := hπ
        rw [hπ] at hsz hav
        have hγ_ne : γ ≠ perm1 := by
          rintro rfl
          have hsz1 : perm1.size = 1 := size_perm1
          have hszs := size_skewSum perm1 δ
          have hδ3 : 3 ≤ δ.size := by omega
          have hp4 := (avoidsPOP_popP4_iff (perm1.skewSum δ)).mp hav
          have hlt := hp4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp))
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum,
            dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
            dite_eq_right_of_eq_false (eq_false (by dsimp; omega))] at hlt
          have hδv := (δ.perm ⟨2 - perm1.size, by omega⟩).isLt
          omega
        obtain rfl := eq_perm1_of_skewSumPerm_avoids_popP4 hγ hγ_ne hav
        left; right
        refine ⟨γ, ⟨?_, (avoidsPOP_popP4_skewSum_perm1_right_iff γ).mp hav⟩, hπ'.symm⟩
        simp only [size_skewSum, size_perm1] at hsz; omega
      · obtain ⟨hα0, hα1, hα3⟩ := avoidsPOP_popP4_perm3142_blocks hav
        have hα_eq : α = ![perm1, perm1, α 2, perm1] := by
          funext r
          fin_cases r
          · exact hα0
          · exact hα1
          · rfl
          · exact hα3
        rw [hα_eq] at hsz hav ⊢
        right
        refine ⟨α 2, ⟨?_, (avoidsPOP_popP4_inflate_perm3142_iff (α 2)).mp hav⟩, rfl⟩
        rw [size_inflate_perm3142] at hsz
        omega
    · rintro (((⟨σ, ⟨hsz, hav⟩, rfl⟩ | ⟨σ, ⟨hsz, hav⟩, rfl⟩) | ⟨σ, ⟨hsz, hav⟩, rfl⟩) |
        ⟨σ, ⟨hsz, hav⟩, rfl⟩)
      · exact ⟨by simp [size_directSum, size_perm1, hsz]; omega,
          (avoidsPOP_popP4_directSum_perm1_left_iff σ).mpr hav⟩
      · exact ⟨by simp [size_directSum, size_perm21, hsz]; omega,
          (avoidsPOP_popP4_directSum_perm21_left_iff σ).mpr hav⟩
      · exact ⟨by simp [size_skewSum, size_perm1, hsz]; omega,
          (avoidsPOP_popP4_skewSum_perm1_right_iff σ).mpr hav⟩
      · exact ⟨by rw [size_inflate_perm3142]; omega,
          (avoidsPOP_popP4_inflate_perm3142_iff σ).mpr hav⟩
  all_goals
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [mem_popP4SetA, mem_popP4SetB, mem_popP4SetC, mem_popP4SetD] at h1 h2
  · rcases h1 with ⟨σ₁, _, rfl⟩
    rcases h2 with ⟨σ₂, _, heq⟩
    have hneq := (directSum_inj_of_isSumIrreducible_left
      isSumIrreducible_perm21 isSumIrreducible_perm1 heq).1
    have hsz := congrArg PatternPerm.size hneq
    simp at hsz
  · rcases h1 with ⟨σ₁, _, rfl⟩
    rcases h2 with ⟨σ₂, _, heq⟩
    exact not_isSumReducible_and_isSkewReducible (perm1.directSum σ₁)
      ⟨(isSumReducible_iff_exists_directSum _).mpr ⟨perm1, σ₁, rfl⟩,
        (isSkewReducible_iff_exists_skewSum _).mpr ⟨σ₂, perm1, heq.symm⟩⟩
  · rcases h1 with ⟨σ₁, _, rfl⟩
    rcases h2 with ⟨σ₂, _, heq⟩
    have hind := isSumIrreducible_inflate_of_isSimplePerm_of_four_le
      isSimplePerm_perm3142 (by decide) ![perm1, perm1, σ₂, perm1]
    rw [heq] at hind
    exact (isSumIrreducible_iff _).mp hind (isSumReducible_directSum perm1 σ₁)
  · rcases h1 with ⟨σ₁, _, rfl⟩
    rcases h2 with ⟨σ₂, _, heq⟩
    exact not_isSumReducible_and_isSkewReducible (perm21.directSum σ₁)
      ⟨isSumReducible_directSum perm21 σ₁,
        (isSkewReducible_iff_exists_skewSum _).mpr ⟨σ₂, perm1, heq.symm⟩⟩
  · rcases h1 with ⟨σ₁, _, rfl⟩
    rcases h2 with ⟨σ₂, _, heq⟩
    have hind := isSumIrreducible_inflate_of_isSimplePerm_of_four_le
      isSimplePerm_perm3142 (by decide) ![perm1, perm1, σ₂, perm1]
    rw [heq] at hind
    exact (isSumIrreducible_iff _).mp hind (isSumReducible_directSum perm21 σ₁)
  · rcases h1 with ⟨σ₁, _, rfl⟩
    rcases h2 with ⟨σ₂, _, heq⟩
    have hind := isSkewIrreducible_inflate_of_isSimplePerm_of_four_le
      isSimplePerm_perm3142 (by decide) ![perm1, perm1, σ₂, perm1]
    rw [heq] at hind
    exact (isSkewIrreducible_iff _).mp hind (isSkewReducible_skewSum σ₁ perm1)

/-- Cardinality of `avoidsPOPOfSize n popP4` as the sum of the four parts `A_n..D_n` for
`n ≥ 4`. -/
theorem card_avoids_popP4_eq_sum_parts {n : ℕ} (hn : 4 ≤ n) :
    (avoidsPOPOfSize n popP4).card =
      (popP4SetA n).card + (popP4SetB n).card + (popP4SetC n).card + (popP4SetD n).card := by
  obtain ⟨hunion, hAB, hAC, hAD, hBC, hBD, hCD⟩ := avoidsPOP_popP4_partition hn
  rw [hunion]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
  rw [Finset.card_union_of_disjoint hAB]

/-- Lemma 4.5 (`\label{lemma:av9-avn(P4)}`): `|Av_n(P_4)| = n * F(n)` for all `n ≥ 1`. -/
theorem card_avoids_popP4 (n : ℕ) (hn : 1 ≤ n) :
    (avoidsPOPOfSize n popP4).card = n * Nat.fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · omega
    · rw [table6_avoidsPOP_popP4_checks.1]; decide
    · rw [table6_avoidsPOP_popP4_checks.2.1]; decide
    · rw [table6_avoidsPOP_popP4_checks.2.2.1]; decide
    · rw [card_avoids_popP4_eq_sum_parts (by omega),
        popP4SetA_def, Finset.card_map, popP4SetB_def, Finset.card_map,
        popP4SetC_def, Finset.card_map, popP4SetD_def, Finset.card_map,
        show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega,
        ih (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega),
        card_avoids_popP3 (k + 3) (by omega), card_avoids_popP3 (k + 1) (by omega),
        show k + 3 + 1 = k + 4 by omega, show k + 1 + 1 = k + 2 by omega,
        Nat.fib_add_two (n := k + 2)]
      ring

/-- Table `table:av9-seqs-P4` general formulas for `n ≥ 1`: sum-decomposable vs.
sum-indecomposable counts in `Av_n(P_4)`. -/
theorem table_seqs_P4_formulas (n : ℕ) (hn : 1 ≤ n) :
    ((avoidsPOPOfSize n popP4).filter PatternPerm.IsSumReducible).card =
      (n - 1) * Nat.fib (n - 1) + (n - 2) * Nat.fib (n - 2) ∧
    ((avoidsPOPOfSize n popP4).filter PatternPerm.IsSumIrreducible).card =
      Nat.fib (n - 2) + Nat.fib n := by
  rcases n with _ | _ | _ | _ | k
  · omega
  · rw [table6_avoidsPOP_popP4_checks.2.2.2.2.1]; decide
  · rw [table6_avoidsPOP_popP4_checks.2.2.2.2.2.1]; decide
  · rw [table6_avoidsPOP_popP4_checks.2.2.2.2.2.2.1, permsOfSize_three_eq]
    decide
  · obtain ⟨hunion, hAB, hAC, hAD, hBC, hBD, hCD⟩ :=
      avoidsPOP_popP4_partition (n := k + 4) (by omega)
    have hdec_eq : (avoidsPOPOfSize (k + 4) popP4).filter PatternPerm.IsSumReducible =
        popP4SetA (k + 4) ∪ popP4SetB (k + 4) := by
      ext π
      rw [Finset.mem_filter, hunion]
      simp only [Finset.mem_union, mem_popP4SetA, mem_popP4SetB, mem_popP4SetC, mem_popP4SetD]
      constructor
      · rintro ⟨(((hA | hB) | ⟨σ, _, rfl⟩) | ⟨σ, _, rfl⟩), hdec⟩
        · exact Or.inl hA
        · exact Or.inr hB
        · exact absurd ⟨hdec, (isSkewReducible_iff_exists_skewSum _).mpr ⟨σ, perm1, rfl⟩⟩
            (not_isSumReducible_and_isSkewReducible _)
        · have hind := isSumIrreducible_inflate_of_isSimplePerm_of_four_le
            isSimplePerm_perm3142 (by decide) ![perm1, perm1, σ, perm1]
          exact absurd hdec ((isSumIrreducible_iff _).mp hind)
      · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
        · exact ⟨Or.inl (Or.inl (Or.inl ⟨σ, hσ, rfl⟩)),
            (isSumReducible_iff_exists_directSum _).mpr ⟨perm1, σ, rfl⟩⟩
        · exact ⟨Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩)),
            (isSumReducible_iff_exists_directSum _).mpr ⟨perm21, σ, rfl⟩⟩
    have hind_eq : (avoidsPOPOfSize (k + 4) popP4).filter PatternPerm.IsSumIrreducible =
        popP4SetC (k + 4) ∪ popP4SetD (k + 4) := by
      ext π
      rw [Finset.mem_filter, hunion]
      simp only [Finset.mem_union, mem_popP4SetA, mem_popP4SetB, mem_popP4SetC, mem_popP4SetD,
        isSumIrreducible_iff]
      constructor
      · rintro ⟨(((⟨σ, _, rfl⟩ | ⟨σ, _, rfl⟩) | hC) | hD), hind⟩
        · exact absurd ((isSumReducible_iff_exists_directSum _).mpr ⟨perm1, σ, rfl⟩) hind
        · exact absurd ((isSumReducible_iff_exists_directSum _).mpr ⟨perm21, σ, rfl⟩) hind
        · exact Or.inl hC
        · exact Or.inr hD
      · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
        · exact ⟨Or.inl (Or.inr ⟨σ, hσ, rfl⟩), fun hdec ↦
            not_isSumReducible_and_isSkewReducible (σ.skewSum perm1)
              ⟨hdec, (isSkewReducible_iff_exists_skewSum _).mpr ⟨σ, perm1, rfl⟩⟩⟩
        · exact ⟨Or.inr ⟨σ, hσ, rfl⟩,
            (isSumIrreducible_iff _).mp (isSumIrreducible_inflate_of_isSimplePerm_of_four_le
              isSimplePerm_perm3142 (by decide) ![perm1, perm1, σ, perm1])⟩
    rw [hdec_eq, hind_eq, Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hCD,
      popP4SetA_def, Finset.card_map, popP4SetB_def, Finset.card_map,
      popP4SetC_def, Finset.card_map, popP4SetD_def, Finset.card_map,
      show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 3 = k + 1 by omega,
      card_avoids_popP4 (k + 3) (by omega), card_avoids_popP4 (k + 2) (by omega),
      card_avoids_popP3 (k + 3) (by omega), card_avoids_popP3 (k + 1) (by omega),
      show k + 3 + 1 = k + 4 by omega, show k + 1 + 1 = k + 2 by omega]
    exact ⟨rfl, add_comm _ _⟩

end Papers.arxiv_2101_12061
