module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hajime Kaneko and Thomas Stoll, "Products of integers with few nonzero digits", arXiv:2112.03077,
https://arxiv.org/abs/2112.03077. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_03077.DyadicBlocks

/-!
# Minimum-Factor Bound for Odd Binary Products of Hamming Weight Four (`arXiv:2112.03077`)

Formalization of the remaining proof of Theorem 4 (Section 6 ,
Lines 589–853) from Hajime Kaneko and Thomas Stoll, *Products of integers with few nonzero digits*
(`main.tex`, `arXiv:2112.03077`), covering Cases 1–3 and the upper
bound `min a b < 2 ^ (18 * ℓ * m)`.

## Main declarations

* `NumberTheory.FewNonzeroDigits.min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four`:
  Theorem 4: if `3 ≤ ℓ`, `3 ≤ m`, `a, b` are odd with `a.popcount = ℓ`,
  `b.popcount = m`, and `(a * b).popcount = 4`, then `min a b < 2 ^ (18 * ℓ * m)`.
* `NumberTheory.FewNonzeroDigits.popcount_mul_eq_four_witness_seven_eleven`:
  non-vacuity witness at `(a = 7, b = 11, ℓ = 3, m = 3)`.

## Source correspondence

* `main.tex` (`arXiv:2112.03077`):
  * Section 2, Theorem (L168–174) —
    `min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four`
  * Section 6, Case 1 (L613–655), Case 2 (L657–720), Case 3 (L722–853) —
    `min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four`

## Formalization Notes

None.
-/

public section

namespace NumberTheory.FewNonzeroDigits

/-! ### Common arithmetic and dyadic-split helpers -/

private lemma mod_four_of_two_pow_add {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hdiv : 4 ∣ 2 + 2 ^ u + 2 ^ v) :
    (u = 1 ∧ 2 ≤ v) ∨ (2 ≤ u ∧ v = 1) := by
  have hmod2 : ∀ w : ℕ, 1 ≤ w → (w = 1 → 2 ^ w % 4 = 2) ∧ (2 ≤ w → 2 ^ w % 4 = 0) := by
    intro w _
    constructor
    · intro h1; subst h1; norm_num
    · intro h2
      have hd : 4 ∣ 2 ^ w := by simpa using Nat.pow_dvd_pow 2 h2
      exact Nat.mod_eq_zero_of_dvd hd
  rcases eq_or_lt_of_le hu with rfl | hu2 <;> rcases eq_or_lt_of_le hv with rfl | hv2
  · exfalso; norm_num at hdiv
  · exact Or.inl ⟨rfl, hv2⟩
  · exact Or.inr ⟨hu2, rfl⟩
  · exfalso
    have h1 := (hmod2 u hu).2 hu2
    have h2 := (hmod2 v hv).2 hv2
    omega

private lemma prod_mod_four_eq_three {a' b' : ℕ} (ha' : a' % 4 = 2 ∨ a' % 4 = 0)
    (hb' : b' % 4 = 2 ∨ b' % 4 = 0) (hne : a' % 4 ≠ b' % 4) :
    ((1 + a') * (1 + b')) % 4 = 3 := by
  rcases ha' with ha2 | ha0 <;> rcases hb' with hb2 | hb0
  · exact absurd (ha2.trans hb2.symm) hne
  · rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod 1 b', ha2, hb0]
  · rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod 1 b', ha0, hb2]
  · exact absurd (ha0.trans hb0.symm) hne

private lemma tail_mod_four_eq {n : ℕ} (hn : Odd n) (hpop : 3 ≤ n.popcount) {S : Finset ℕ}
    (h1 : 1 ∈ S) (hle : ∀ i ∈ S, 1 ≤ i ∧ i < n.popcount) :
    (∑ i ∈ S, 2 ^ aExp n i) % 4 = 2 ^ aExp n 1 % 4 := by
  have hdvd_tail : 4 ∣ ∑ i ∈ S.erase 1, 2 ^ aExp n i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi_ne : i ≠ 1 := Finset.ne_of_mem_erase hi
    have hi_bd := hle i (Finset.mem_of_mem_erase hi)
    have h1_lt : aExp n 1 < aExp n i := aExp_lt (by omega) hi_bd.2
    have h1_pos : 0 < aExp n 1 := aExp_pos_of_odd hn (by omega) (by omega)
    simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ aExp n i)
  rw [← Finset.add_sum_erase S (fun i ↦ 2 ^ aExp n i) h1]
  obtain ⟨q, hq⟩ := hdvd_tail
  rw [hq, Nat.add_mul_mod_self_left]

private lemma popcount_Ico_aExp {n a b : ℕ} (hb : b ≤ n.popcount) :
    (∑ i ∈ Finset.Ico a b, 2 ^ aExp n i).popcount = (Finset.Ico a b).card := by
  classical
  have hinj : ∀ i ∈ Finset.Ico a b, ∀ j ∈ Finset.Ico a b, aExp n i = aExp n j → i = j :=
    fun i hi j hj heq ↦ (aExp_strictMonoOn n).injOn
      ((Finset.mem_Ico.mp hi).2.trans_le hb) ((Finset.mem_Ico.mp hj).2.trans_le hb) heq
  have himg : ∑ i ∈ Finset.Ico a b, 2 ^ aExp n i =
      ∑ e ∈ (Finset.Ico a b).image (aExp n), 2 ^ e :=
    (Finset.sum_image fun x hx y hy h ↦ hinj x hx y hy h).symm
  rw [himg, Nat.popcount_def]
  have hbits : Finset.equivBitIndices (∑ e ∈ (Finset.Ico a b).image (aExp n), 2 ^ e) =
      (Finset.Ico a b).image (aExp n) := by
    change Finset.equivBitIndices (Finset.equivBitIndices.symm ((Finset.Ico a b).image (aExp n))) =
      _
    simp
  rw [hbits, Finset.card_image_of_injOn fun x hx y hy h ↦ hinj x hx y hy h]

private lemma dyadic_split_three_mono_of_popcount_eq_three {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (c : ι → ℕ) (hpop : (∑ u ∈ s, 2 ^ c u).popcount = 3) :
    ∃ s₁ s₂ s₃ : Finset ι, ∃ x₁ x₂ x₃ : ℕ,
      x₁ < x₂ ∧ x₂ < x₃ ∧
      s₁ ⊆ s ∧ s₂ ⊆ s ∧ s₃ ⊆ s ∧
      s₁.Nonempty ∧ s₂.Nonempty ∧ s₃.Nonempty ∧
      Disjoint s₁ s₂ ∧ Disjoint s₁ s₃ ∧ Disjoint s₂ s₃ ∧
      s₁ ∪ s₂ ∪ s₃ = s ∧
      ∑ u ∈ s₁, 2 ^ c u = 2 ^ x₁ ∧
      ∑ u ∈ s₂, 2 ^ c u = 2 ^ x₂ ∧
      ∑ u ∈ s₃, 2 ^ c u = 2 ^ x₃ ∧
      (∀ u ∈ s₁, ∀ v ∈ s₂, c u ≤ c v) ∧
      (∀ u ∈ s₂, ∀ v ∈ s₃, c u ≤ c v) := by
  classical
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hsum⟩ := exists_eq_sum_three_two_pow_of_popcount_eq_three hpop
  have hsum₁ : ∑ u ∈ s, 2 ^ c u = 2 ^ x₁ + (2 ^ x₂ + 2 ^ x₃) := by rw [hsum, add_assoc]
  have hR₁ : 0 < 2 ^ x₂ + 2 ^ x₃ := Nat.add_pos_left (Nat.two_pow_pos x₂) _
  have hdvd₁ : 2 ^ (x₁ + 1) ∣ 2 ^ x₂ + 2 ^ x₃ :=
    Nat.dvd_add (Nat.pow_dvd_pow 2 hx₁₂) (Nat.pow_dvd_pow 2 (hx₁₂.trans hx₂₃))
  obtain ⟨s₁, hs₁_sub, hs₁_ne, -, hs₁_sum, hrem_sum, hmono₁⟩ :=
    exists_greedy_dyadic_split c hR₁ hdvd₁ hsum₁
  have hR₂ : 0 < 2 ^ x₃ := Nat.two_pow_pos x₃
  have hdvd₂ : 2 ^ (x₂ + 1) ∣ 2 ^ x₃ := Nat.pow_dvd_pow 2 hx₂₃
  obtain ⟨s₂, hs₂_sub_rem, hs₂_ne, hs₃_ne, hs₂_sum, hs₃_sum, hmono₂⟩ :=
    exists_greedy_dyadic_split c (s := s \ s₁) hR₂ hdvd₂ hrem_sum
  set s₃ := (s \ s₁) \ s₂
  have hs₂_sub : s₂ ⊆ s := hs₂_sub_rem.trans Finset.sdiff_subset
  have hs₃_sub : s₃ ⊆ s := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hdisj₁₂ : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
    (Finset.mem_sdiff.mp (hs₂_sub_rem hu₂)).2 hu₁
  have hdisj₁₃ : Disjoint s₁ s₃ := Finset.disjoint_left.mpr fun _ hu₁ hu₃ ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₃).1).2 hu₁
  have hdisj₂₃ : Disjoint s₂ s₃ := Finset.disjoint_left.mpr fun _ hu₂ hu₃ ↦
    (Finset.mem_sdiff.mp hu₃).2 hu₂
  have hunion : s₁ ∪ s₂ ∪ s₃ = s := by
    ext u
    simp only [s₃, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hu | hu) | ⟨⟨hu, _⟩, _⟩)
      · exact hs₁_sub hu
      · exact hs₂_sub hu
      · exact hu
    · intro hu
      by_cases h1 : u ∈ s₁
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : u ∈ s₂
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨⟨hu, h1⟩, h2⟩
  refine ⟨s₁, s₂, s₃, x₁, x₂, x₃, hx₁₂, hx₂₃, hs₁_sub, hs₂_sub, hs₃_sub, hs₁_ne, hs₂_ne, hs₃_ne,
    hdisj₁₂, hdisj₁₃, hdisj₂₃, hunion, hs₁_sum, hs₂_sum, hs₃_sum, ?_, ?_⟩
  · exact fun u hu v hv ↦ hmono₁ u hu v (hs₂_sub_rem hv)
  · exact fun u hu v hv ↦ hmono₂ u hu v hv

private lemma sum_product_two_pow_aExp_eq {a b : ℕ} (S T : Finset ℕ) :
    ∑ u ∈ S ×ˢ T, 2 ^ (aExp a u.1 + aExp b u.2) =
      (∑ i ∈ S, 2 ^ aExp a i) * (∑ j ∈ T, 2 ^ aExp b j) := by
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]

/-! ### Case 1: small spans `a_{ℓ-1} - a₁ ≤ 4ℓm` and `b_{m-1} - b₁ ≤ 13ℓm` -/

private lemma case1_T1_T2_popcount {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (ha_big : 18 * (ℓ * m) ≤ aExp a (ℓ - 1)) (hb_big : 18 * (ℓ * m) ≤ aExp b (m - 1))
    (ha_span : aExp a (ℓ - 1) - aExp a 1 ≤ 4 * (ℓ * m))
    (hb_span : aExp b (m - 1) - aExp b 1 ≤ 13 * (ℓ * m)) :
    let S₂ : Finset (ℕ × ℕ) :=
      (Finset.Ico 1 ℓ).image (fun i ↦ (i, 0)) ∪ (Finset.Ico 1 m).image (fun j ↦ (0, j))
    let S₁ : Finset (ℕ × ℕ) := Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 m
    Disjoint ((Finset.Ico 1 ℓ).image fun i ↦ (i, 0))
        ((Finset.Ico 1 m).image fun j ↦ (0, j)) ∧
      2 ≤ S₂.card ∧
      (∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 ∧
      (∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 2 := by
  intro S₂ S₁
  have ha_ge : ∀ i, 1 ≤ i → i < ℓ → 14 * (ℓ * m) ≤ aExp a i := fun i hi1 hiℓ ↦ by
    have h1 : aExp a 1 ≤ aExp a i := aExp_le hi1 (by rw [ha]; exact hiℓ); omega
  have ha_diff : ∀ i i', 1 ≤ i → i < ℓ → 1 ≤ i' → i' < ℓ →
      aExp a i' ≤ aExp a i + 4 * (ℓ * m) := fun i i' hi1 hiℓ _ hi'ℓ ↦ by
    have h1 : aExp a 1 ≤ aExp a i := aExp_le hi1 (by rw [ha]; exact hiℓ)
    have h2 : aExp a i' ≤ aExp a (ℓ - 1) := aExp_le (by omega) (by rw [ha]; omega); omega
  have hb_ge : ∀ j, 1 ≤ j → j < m → 5 * (ℓ * m) ≤ aExp b j := fun j hj1 hjm ↦ by
    have h1 : aExp b 1 ≤ aExp b j := aExp_le hj1 (by rw [hb]; exact hjm); omega
  have hb_diff : ∀ j j', 1 ≤ j → j < m → 1 ≤ j' → j' < m →
      aExp b j' ≤ aExp b j + 13 * (ℓ * m) := fun j j' hj1 hjm _ hj'm ↦ by
    have h1 : aExp b 1 ≤ aExp b j := aExp_le hj1 (by rw [hb]; exact hjm)
    have h2 : aExp b j' ≤ aExp b (m - 1) := aExp_le (by omega) (by rw [hb]; omega); omega
  have hS₁_sub : S₁ ⊆ offOrigin ℓ m := by
    intro ⟨i, j⟩ hmem
    simp only [S₁, Finset.mem_product, Finset.mem_Ico] at hmem
    exact mem_offOrigin.mpr ⟨hmem.1.2, hmem.2.2, fun h ↦ by have := congrArg Prod.fst h; omega⟩
  have hS₂_sub : S₂ ⊆ offOrigin ℓ m := by
    intro ⟨i, j⟩ hmem
    simp only [S₂, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hmem
    rcases hmem with ⟨i', ⟨hi'1, hi'ℓ⟩, heq⟩ | ⟨j', ⟨hj'1, hj'm⟩, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact mem_offOrigin.mpr ⟨hi'ℓ, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact mem_offOrigin.mpr ⟨by omega, hj'm, fun h ↦ by have := congrArg Prod.snd h; omega⟩
  have hunion : S₁ ∪ S₂ = offOrigin ℓ m := by
    ext ⟨i, j⟩
    constructor
    · rintro h
      rcases Finset.mem_union.mp h with h | h
      · exact hS₁_sub h
      · exact hS₂_sub h
    · intro hoff
      have hm0 := mem_offOrigin.mp hoff
      rcases eq_or_ne i 0 with rfl | hi0
      · have hj0 : j ≠ 0 := fun h ↦ hm0.2.2 (by simp [h])
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hm0.2.1⟩, rfl⟩))
      · rcases eq_or_ne j 0 with rfl | hj0
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hm0.1⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hm0.1⟩,
              Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hm0.2.1⟩⟩)
  have hgap : ∀ u ∈ S₁, ∀ v ∈ S₂,
      aExp a v.1 + aExp b v.2 + ℓ * m ≤ aExp a u.1 + aExp b u.2 := by
    intro ⟨i, j⟩ hu ⟨i', j'⟩ hv
    dsimp only
    simp only [S₁, Finset.mem_product, Finset.mem_Ico] at hu
    simp only [S₂, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hv
    rcases hv with ⟨x, ⟨hx1, hxℓ⟩, heq⟩ | ⟨y, ⟨hy1, hym⟩, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rw [aExp_zero_of_odd hb_odd, add_zero]
      have hda := ha_diff i x hu.1.1 hu.1.2 hx1 hxℓ
      have hbj := hb_ge j hu.2.1 hu.2.2
      omega
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rw [aExp_zero_of_odd ha_odd, zero_add]
      have hdb := hb_diff j y hu.2.1 hu.2.2 hy1 hym
      have hai := ha_ge i hu.1.1 hu.1.2
      omega
  have hpop3 : (∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 3 := by
    have h := popcount_mul_eq_one_add_popcount_sum_offOrigin ha_odd hb_odd
    rw [ha, hb, hab] at h; omega
  have hadd := popcount_union_sum_eq_add_of_gap hS₂_sub hgap
  rw [hunion, hpop3] at hadd
  have hT₂_prod : ∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2) =
      (∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i) * (∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j) := by
    dsimp only [S₁]
    exact sum_product_two_pow_aExp_eq _ _
  have hsum_a_pos : 0 < ∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le)
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.two_pow_pos _⟩
  have hpop_b_tail : 2 ≤ (∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j).popcount := by
    rw [popcount_Ico_aExp (by omega), Nat.card_Ico]; omega
  have hT₂_ge2 : 2 ≤ (∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount := by
    rw [hT₂_prod]
    exact popcount_mul_ge_two hsum_a_pos hpop_b_tail
  have hT₁_ge1 : 1 ≤ (∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount :=
    one_le_popcount_sum_two_pow ⟨(1, 0), Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)⟩ _
  have hdisj_S₂ : Disjoint ((Finset.Ico 1 ℓ).image fun i ↦ (i, 0))
      ((Finset.Ico 1 m).image fun j ↦ (0, j)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h1 h2
    omega
  have hS₂_card : 2 ≤ S₂.card := by
    dsimp only [S₂]
    rw [Finset.card_union_of_disjoint hdisj_S₂,
      Finset.card_image_of_injective _ (fun x y h ↦ by simpa using h),
      Finset.card_image_of_injective _ (fun x y h ↦ by simpa using h),
      Nat.card_Ico, Nat.card_Ico]
    omega
  exact ⟨hdisj_S₂, hS₂_card, by omega, by omega⟩

private lemma case1_aExp_one_eq {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hS₂_card : 2 ≤ ((Finset.Ico 1 ℓ).image (fun i ↦ (i, 0)) ∪
      (Finset.Ico 1 m).image (fun j ↦ (0, j))).card)
    (hT₁_eq1 : (∑ u ∈ (Finset.Ico 1 ℓ).image (fun i ↦ (i, 0)) ∪
      (Finset.Ico 1 m).image (fun j ↦ (0, j)), 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1) :
    aExp a 1 = aExp b 1 := by
  let S₂ : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 ℓ).image (fun i ↦ (i, 0)) ∪ (Finset.Ico 1 m).image (fun j ↦ (0, j))
  have hp10 : (1, 0) ∈ S₂ := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)
  have hp01 : (0, 1) ∈ S₂ := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)
  rcases lt_trichotomy (aExp a 1) (aExp b 1) with hlt | heq | hgt
  · exfalso
    have hmin : ∀ u ∈ S₂, aExp a 1 + aExp b 0 ≤ aExp a u.1 + aExp b u.2 := by
      intro ⟨i, j⟩ hu
      rw [aExp_zero_of_odd hb_odd, add_zero]
      simp only [S₂, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hu
      rcases hu with ⟨i', ⟨hi'1, hi'ℓ⟩, heq⟩ | ⟨j', ⟨hj'1, hj'm⟩, heq⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rw [aExp_zero_of_odd hb_odd, add_zero]
        exact aExp_le hi'1 (by rw [ha]; exact hi'ℓ)
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rw [aExp_zero_of_odd ha_odd, zero_add]
        exact (hlt.trans_le (aExp_le hj'1 (by rw [hb]; exact hj'm))).le
    obtain ⟨⟨i', j'⟩, hu', hne', heq'⟩ :=
      exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one
        (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2) hS₂_card hT₁_eq1 hp10 hmin
    dsimp only at heq'
    rw [aExp_zero_of_odd hb_odd, add_zero] at heq'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hu'
    rcases hu' with ⟨x, ⟨hx1, hxℓ⟩, heq⟩ | ⟨y, ⟨hy1, hym⟩, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have hx_ne : x ≠ 1 := fun hx ↦ hne' (by simp [hx])
      have hlt_a : aExp a 1 < aExp a x := aExp_lt (by omega) (by rw [ha]; exact hxℓ)
      rw [aExp_zero_of_odd hb_odd, add_zero] at heq'; omega
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have hle_b : aExp b 1 ≤ aExp b y := aExp_le hy1 (by rw [hb]; exact hym)
      rw [aExp_zero_of_odd ha_odd, zero_add] at heq'; omega
  · exact heq
  · exfalso
    have hmin : ∀ u ∈ S₂, aExp a 0 + aExp b 1 ≤ aExp a u.1 + aExp b u.2 := by
      intro ⟨i, j⟩ hu
      rw [aExp_zero_of_odd ha_odd, zero_add]
      simp only [S₂, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hu
      rcases hu with ⟨i', ⟨hi'1, hi'ℓ⟩, heq⟩ | ⟨j', ⟨hj'1, hj'm⟩, heq⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rw [aExp_zero_of_odd hb_odd, add_zero]
        exact (hgt.trans_le (aExp_le hi'1 (by rw [ha]; exact hi'ℓ))).le
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rw [aExp_zero_of_odd ha_odd, zero_add]
        exact aExp_le hj'1 (by rw [hb]; exact hj'm)
    obtain ⟨⟨i', j'⟩, hu', hne', heq'⟩ :=
      exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one
        (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2) hS₂_card hT₁_eq1 hp01 hmin
    dsimp only at heq'
    rw [aExp_zero_of_odd ha_odd, zero_add] at heq'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hu'
    rcases hu' with ⟨x, ⟨hx1, hxℓ⟩, heq⟩ | ⟨y, ⟨hy1, hym⟩, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have hle_a : aExp a 1 ≤ aExp a x := aExp_le hx1 (by rw [ha]; exact hxℓ)
      rw [aExp_zero_of_odd hb_odd, add_zero] at heq'; omega
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have hy_ne : y ≠ 1 := fun hy ↦ hne' (by simp [hy])
      have hlt_b : aExp b 1 < aExp b y := aExp_lt (by omega) (by rw [hb]; exact hym)
      rw [aExp_zero_of_odd ha_odd, zero_add] at heq'; omega

private lemma tail_factor_props {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hn : n.popcount = ℓ) :
    let X := 1 + ∑ i ∈ Finset.Ico 2 ℓ, 2 ^ (aExp n i - aExp n 1)
    ∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp n i = 2 ^ aExp n 1 * X ∧
      Odd X ∧ 3 ≤ X ∧ X % 4 = (1 + 2 ^ (aExp n 2 - aExp n 1)) % 4 := by
  intro X
  have hX_eq : ∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp n i = 2 ^ aExp n 1 * X := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < ℓ)]
    dsimp only [X]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ico := Finset.mem_Ico.mp hi
    have hle := aExp_le (by omega : 1 ≤ i) (by rw [hn]; exact hi_ico.2)
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hX_odd : Odd X := by
    dsimp only [X]; rw [add_comm]
    refine Even.add_one (even_iff_two_dvd.mpr (Finset.dvd_sum fun i hi ↦ ?_))
    have hi_ico := Finset.mem_Ico.mp hi
    have hlt := aExp_lt (by omega : 1 < i) (by rw [hn]; exact hi_ico.2)
    simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ aExp n i - aExp n 1)
  have hX_ge3 : 3 ≤ X := by
    have hle : 2 ^ (aExp n 2 - aExp n 1) ≤ ∑ i ∈ Finset.Ico 2 ℓ, 2 ^ (aExp n i - aExp n 1) :=
      Finset.single_le_sum (f := fun i ↦ 2 ^ (aExp n i - aExp n 1)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨le_rfl, hℓ⟩)
    have hlt := aExp_lt (by omega : 1 < 2) (by rw [hn]; omega)
    have h2 : 2 ≤ 2 ^ (aExp n 2 - aExp n 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ aExp n 2 - aExp n 1)
    omega
  have hX_mod4 : X % 4 = (1 + 2 ^ (aExp n 2 - aExp n 1)) % 4 := by
    dsimp only [X]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < ℓ)]
    have hdvd : 4 ∣ ∑ i ∈ Finset.Ico 3 ℓ, 2 ^ (aExp n i - aExp n 1) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have h12 : aExp n 1 < aExp n 2 := aExp_lt (by omega) (by rw [hn]; omega)
      have h2i : aExp n 2 < aExp n i :=
        aExp_lt (Finset.mem_Ico.mp hi).1 (by rw [hn]; exact (Finset.mem_Ico.mp hi).2)
      simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ aExp n i - aExp n 1)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, ← add_assoc, Nat.add_mul_mod_self_left]
  exact ⟨hX_eq, hX_odd, hX_ge3, hX_mod4⟩

private lemma popcount_mul_eq_four_case1 {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (ha_big : 18 * (ℓ * m) ≤ aExp a (ℓ - 1)) (hb_big : 18 * (ℓ * m) ≤ aExp b (m - 1))
    (ha_span : aExp a (ℓ - 1) - aExp a 1 ≤ 4 * (ℓ * m))
    (hb_span : aExp b (m - 1) - aExp b 1 ≤ 13 * (ℓ * m)) :
    False := by
  let S₂ : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 ℓ).image (fun i ↦ (i, 0)) ∪ (Finset.Ico 1 m).image (fun j ↦ (0, j))
  let S₁ : Finset (ℕ × ℕ) := Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 m
  obtain ⟨hdisj_S₂, hS₂_card, hT₁_eq1, hT₂_eq2⟩ :=
    case1_T1_T2_popcount hℓ hm ha_odd hb_odd ha hb hab ha_big hb_big ha_span hb_span
  have ha1_eq_b1 : aExp a 1 = aExp b 1 :=
    case1_aExp_one_eq hℓ hm ha_odd hb_odd ha hb hS₂_card hT₁_eq1
  let A := 1 + ∑ i ∈ Finset.Ico 2 ℓ, 2 ^ (aExp a i - aExp a 1)
  let B := 1 + ∑ j ∈ Finset.Ico 2 m, 2 ^ (aExp b j - aExp b 1)
  obtain ⟨hA_eq, hA_odd, hA_ge3, hA_mod4⟩ := tail_factor_props hℓ ha
  obtain ⟨hB_eq, hB_odd, hB_ge3, hB_mod4⟩ := tail_factor_props hm hb
  have hT₂_factor : ∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2) =
      2 ^ (aExp a 1 + aExp b 1) * (A * B) := by
    change ∑ u ∈ Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 m, 2 ^ (aExp a u.1 + aExp b u.2) = _
    rw [sum_product_two_pow_aExp_eq, hA_eq, hB_eq, pow_add]; ring
  have hAB_pop : (A * B).popcount = 2 := by
    rwa [hT₂_factor, Nat.popcount_two_pow_mul] at hT₂_eq2
  have hAB_mod4 : (A * B) % 4 = 1 := by
    obtain ⟨k, hk⟩ := hA_odd.mul hB_odd
    rw [hk, Nat.popcount_two_mul_add_one] at hAB_pop
    obtain ⟨z, hz⟩ := Nat.popcount_eq_one_iff.mp (by omega : k.popcount = 1)
    have hAB_eq : A * B = 2 ^ (z + 1) + 1 := by rw [hk, hz, pow_succ']
    have hge9 : 9 ≤ A * B := Nat.mul_le_mul hA_ge3 hB_ge3
    have hz3 : 3 ≤ z + 1 := by
      by_contra hlt
      have hle4 : 2 ^ (z + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨q, hq⟩ := (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ z + 1) : 4 ∣ 2 ^ (z + 1))
    rw [hAB_eq, hq, add_comm]
    omega
  have hT₁_eq_sum : ∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ aExp a 1 * (A + B) := by
    have hS₂_sum : ∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2) =
        (∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i) + (∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j) := by
      dsimp only [S₂]
      rw [Finset.sum_union hdisj_S₂,
        Finset.sum_image (fun x _ y _ h ↦ by simpa using h),
        Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
      simp_rw [aExp_zero_of_odd hb_odd, aExp_zero_of_odd ha_odd, add_zero, zero_add]
    have hB_eq' : ∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j = 2 ^ aExp a 1 * B := by
      change ∑ j ∈ Finset.Ico 1 m, 2 ^ aExp b j = 2 ^ aExp a 1 *
        (1 + ∑ j ∈ Finset.Ico 2 m, 2 ^ (aExp b j - aExp b 1))
      rw [hB_eq, ha1_eq_b1]
    rw [hS₂_sum, hA_eq, hB_eq']
    dsimp only [A, B]
    ring
  have hAB_sum_pop : (A + B).popcount = 1 := by
    rwa [hT₁_eq_sum, Nat.popcount_two_pow_mul] at hT₁_eq1
  obtain ⟨w, hw⟩ := Nat.popcount_eq_one_iff.mp hAB_sum_pop
  have hw2 : 2 ≤ w := by
    by_contra hlt
    have hpow2 : 2 ^ w ≤ 2 := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w ≤ 1)
    omega
  have hdvd4_AB : 4 ∣ A + B := by rw [hw]; simpa using Nat.pow_dvd_pow 2 hw2
  have hu1 : 1 ≤ aExp a 2 - aExp a 1 := by
    have hlt := aExp_lt (by omega : 1 < 2) (by rw [ha]; omega); omega
  have hv1 : 1 ≤ aExp b 2 - aExp b 1 := by
    have hlt := aExp_lt (by omega : 1 < 2) (by rw [hb]; omega); omega
  have hdvd4_exp : 4 ∣ 2 + 2 ^ (aExp a 2 - aExp a 1) + 2 ^ (aExp b 2 - aExp b 1) := by omega
  rcases mod_four_of_two_pow_add hu1 hv1 hdvd4_exp with ⟨hu_eq, hv_ge⟩ | ⟨hu_ge, hv_eq⟩
  · have hA3 : A % 4 = 3 := by rw [hA_mod4, hu_eq]; norm_num
    have hB1 : B % 4 = 1 := by
      obtain ⟨q, hq⟩ := (by simpa using Nat.pow_dvd_pow 2 hv_ge : 4 ∣ 2 ^ (aExp b 2 - aExp b 1))
      rw [hB_mod4, hq, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, hA3, hB1] at hAB_mod4
    omega
  · have hB3 : B % 4 = 3 := by rw [hB_mod4, hv_eq]; norm_num
    have hA1 : A % 4 = 1 := by
      obtain ⟨q, hq⟩ := (by simpa using Nat.pow_dvd_pow 2 hu_ge : 4 ∣ 2 ^ (aExp a 2 - aExp a 1))
      rw [hA_mod4, hq, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, hA1, hB3] at hAB_mod4
    omega

private lemma case2_jump_block_bounds {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (hb_span : 13 * (ℓ * m) < aExp b (m - 1) - aExp b 1) :
    ∃ κ : ℕ, 1 < κ ∧ κ < m ∧
      (∀ j ∈ Finset.Ico κ m, ∀ j' ∈ Finset.Ico 1 κ, aExp b j' + 5 * (ℓ * m) ≤ aExp b j) ∧
      (∀ j ∈ Finset.Ico κ m, 5 * (ℓ * m) ≤ aExp b j) ∧
      (∀ j ∈ Finset.Ico κ m, ∀ j' ∈ Finset.Ico κ m, aExp b j' ≤ aExp b j + 7 * (ℓ * m)) := by
  have hlm_ge9 : 9 ≤ ℓ * m := Nat.mul_le_mul hℓ hm
  set bsB := greedyBlocks (aExp b) m (ℓ * m)
  have hpair := greedyBlocks_length_pair_mem hℓ hm ha_odd hb_odd ha hb hab
  change ((greedyBlocks (aExp a) ℓ (ℓ * m)).length, bsB.length) ∈
    ({(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} : Set (ℕ × ℕ)) at hpair
  have hrb_le : bsB.length ≤ 3 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair; omega
  let jumps := (Finset.Ico 1 bsB.length).filter
    fun p ↦ 5 * (ℓ * m) < aExp b (bsB[p]?.getD 0) - aExp b (bsB[p]?.getD 0 - 1)
  have hget_at : ∀ p (hp : p < bsB.length), bsB[p]?.getD 0 = bsB[p] := fun p hp ↦ by
    rw [List.getElem?_eq_getElem hp]; rfl
  have hjumps_ne : jumps.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hjump_le : ∀ p, ∀ hp1 : p + 1 < bsB.length,
        aExp b (bsB[p + 1]) - aExp b (bsB[p + 1] - 1) ≤ 5 * (ℓ * m) := by
      intro p hp1
      have hnot := hemp (Finset.mem_Ico.mpr ⟨by omega, hp1⟩)
      rw [hget_at (p + 1) hp1] at hnot
      omega
    have htele : aExp b (m - 1) - aExp b 1 ≤
        bsB.length * (ℓ * m) + (bsB.length - 1) * (5 * (ℓ * m)) :=
      greedyBlocks_telescoping_le_zero (aExp b) (n := m) (W := ℓ * m)
        (D := 5 * (ℓ * m)) (by omega) hjump_le
    have hbd1 : bsB.length * (ℓ * m) ≤ 3 * (ℓ * m) := Nat.mul_le_mul_right _ hrb_le
    have hbd2 : (bsB.length - 1) * (5 * (ℓ * m)) ≤ 2 * (5 * (ℓ * m)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  set p₀ := jumps.max' hjumps_ne
  have hp₀_mem := Finset.mem_filter.mp (Finset.max'_mem jumps hjumps_ne)
  have hp₀_ico := Finset.mem_Ico.mp hp₀_mem.1
  have hp₀_1 : 1 ≤ p₀ := hp₀_ico.1
  have hp₀_lt : p₀ < bsB.length := hp₀_ico.2
  have hp₀_jump : 5 * (ℓ * m) < aExp b bsB[p₀] - aExp b (bsB[p₀] - 1) := by
    have hget := hp₀_mem.2
    rwa [hget_at p₀ hp₀_lt] at hget
  set κ := bsB[p₀]
  have hκ_mem : 1 ≤ κ ∧ κ < m := greedyBlocks_mem_Ico (aExp b) hp₀_lt
  have h0_lt : 0 < bsB.length := by omega
  have hκ_gt1 : 1 < κ := by
    have hstrict := greedyBlocks_strictMono (aExp b) h0_lt hp₀_lt hp₀_1
    rwa [greedyBlocks_zero (aExp b) (by omega)] at hstrict
  have hb_gap : ∀ j ∈ Finset.Ico κ m, ∀ j' ∈ Finset.Ico 1 κ,
      aExp b j' + 5 * (ℓ * m) ≤ aExp b j := by
    intro j hj j' hj'
    have hle1 : aExp b j' ≤ aExp b (κ - 1) :=
      aExp_le (by have := (Finset.mem_Ico.mp hj').2; omega) (by rw [hb]; omega)
    have hle2 : aExp b κ ≤ aExp b j :=
      aExp_le (Finset.mem_Ico.mp hj).1 (by rw [hb]; exact (Finset.mem_Ico.mp hj).2)
    have hle_κ : aExp b (κ - 1) ≤ aExp b κ := aExp_le (by omega) (by rw [hb]; omega)
    omega
  have hb_ge_Λ₂ : ∀ j ∈ Finset.Ico κ m, 5 * (ℓ * m) ≤ aExp b j := fun j hj ↦ by
    have hg := hb_gap j hj 1 (Finset.mem_Ico.mpr ⟨le_rfl, hκ_gt1⟩); omega
  have hb_span_Λ₂ : ∀ j ∈ Finset.Ico κ m, ∀ j' ∈ Finset.Ico κ m,
      aExp b j' ≤ aExp b j + 7 * (ℓ * m) := by
    intro j hj j' hj'
    have hjump_after : ∀ p, p₀ ≤ p → ∀ hp1 : p + 1 < bsB.length,
        aExp b bsB[p + 1] - aExp b (bsB[p + 1] - 1) ≤ 5 * (ℓ * m) := by
      intro p hp hp1
      by_contra hgt
      have hmem_j : p + 1 ∈ jumps := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hp1⟩, by rw [hget_at (p + 1) hp1]; omega⟩
      have hle := Finset.le_max' jumps (p + 1) hmem_j
      omega
    have htele : aExp b (m - 1) - aExp b κ ≤
        (bsB.length - p₀) * (ℓ * m) + (bsB.length - p₀ - 1) * (5 * (ℓ * m)) :=
      greedyBlocks_telescoping_le (aExp b) hp₀_lt hjump_after
    have hbd1 : (bsB.length - p₀) * (ℓ * m) ≤ 2 * (ℓ * m) := Nat.mul_le_mul_right _ (by omega)
    have hbd2 : (bsB.length - p₀ - 1) * (5 * (ℓ * m)) ≤ 1 * (5 * (ℓ * m)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h1 : aExp b κ ≤ aExp b j :=
      aExp_le (Finset.mem_Ico.mp hj).1 (by rw [hb]; exact (Finset.mem_Ico.mp hj).2)
    have h2 : aExp b j' ≤ aExp b (m - 1) :=
      aExp_le (by have := (Finset.mem_Ico.mp hj').2; omega) (by rw [hb]; omega)
    have hκ_top : aExp b κ ≤ aExp b (m - 1) := aExp_le (by omega) (by rw [hb]; omega)
    omega
  exact ⟨κ, hκ_gt1, hκ_mem.2, hb_gap, hb_ge_Λ₂, hb_span_Λ₂⟩

private lemma popcount_mul_eq_four_case2 {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (ha_big : 18 * (ℓ * m) ≤ aExp a (ℓ - 1))
    (ha_span : aExp a (ℓ - 1) - aExp a 1 ≤ 4 * (ℓ * m))
    (hb_span : 13 * (ℓ * m) < aExp b (m - 1) - aExp b 1) :
    False := by
  have hlm_ge9 : 9 ≤ ℓ * m := Nat.mul_le_mul hℓ hm
  have ha_ge : ∀ i, 1 ≤ i → i < ℓ → 14 * (ℓ * m) ≤ aExp a i := fun i hi1 hiℓ ↦ by
    have h1 : aExp a 1 ≤ aExp a i := aExp_le hi1 (by rw [ha]; exact hiℓ); omega
  have ha_diff : ∀ i i', 1 ≤ i → i < ℓ → 1 ≤ i' → i' < ℓ →
      aExp a i' ≤ aExp a i + 4 * (ℓ * m) := fun i i' hi1 hiℓ _ hi'ℓ ↦ by
    have h1 : aExp a 1 ≤ aExp a i := aExp_le hi1 (by rw [ha]; exact hiℓ)
    have h2 : aExp a i' ≤ aExp a (ℓ - 1) := aExp_le (by omega) (by rw [ha]; omega); omega
  obtain ⟨κ, hκ_gt1, hκ_lt, hb_gap, hb_ge_Λ₂, hb_span_Λ₂⟩ :=
    case2_jump_block_bounds hℓ hm ha_odd hb_odd ha hb hab hb_span
  let Λ₂ := Finset.Ico κ m
  let S₁ : Finset (ℕ × ℕ) := Finset.Ico 1 ℓ ×ˢ Λ₂
  let S₂ : Finset (ℕ × ℕ) := offOrigin ℓ m \ S₁
  have hS₁_sub : S₁ ⊆ offOrigin ℓ m := by
    intro ⟨i, j⟩ hmem
    simp only [S₁, Λ₂, Finset.mem_product, Finset.mem_Ico] at hmem
    exact mem_offOrigin.mpr ⟨hmem.1.2, hmem.2.2, fun h ↦ by have := congrArg Prod.fst h; omega⟩
  have hS₂_sub : S₂ ⊆ offOrigin ℓ m := Finset.sdiff_subset
  have hunion : S₁ ∪ S₂ = offOrigin ℓ m := Finset.union_sdiff_of_subset hS₁_sub
  have hgap : ∀ u ∈ S₁, ∀ v ∈ S₂,
      aExp a v.1 + aExp b v.2 + ℓ * m ≤ aExp a u.1 + aExp b u.2 := by
    intro ⟨i, j⟩ hu ⟨i', j'⟩ hv
    dsimp only
    simp only [S₁, Finset.mem_product, Finset.mem_Ico] at hu
    have hv_off := mem_offOrigin.mp (hS₂_sub hv)
    have hv_not := (Finset.mem_sdiff.mp hv).2
    simp only [S₁, Finset.mem_product, Finset.mem_Ico, not_and] at hv_not
    by_cases hi'0 : i' = 0
    · subst hi'0; rw [aExp_zero_of_odd ha_odd, zero_add]
      have hj'0 : j' ≠ 0 := fun h ↦ hv_off.2.2 (by simp [h])
      have hai := ha_ge i hu.1.1 hu.1.2
      rcases lt_or_ge j' κ with hj'κ | hj'κ
      · have hg := hb_gap j hu.2 j' (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj'0, hj'κ⟩); omega
      · have hs := hb_span_Λ₂ j hu.2 j' (Finset.mem_Ico.mpr ⟨hj'κ, hv_off.2.1⟩); omega
    · have hi'1 : 1 ≤ i' := Nat.pos_of_ne_zero hi'0
      have hj'κ : j' < κ := by
        by_contra hge
        exact hv_not ⟨hi'1, hv_off.1⟩ (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hge, hv_off.2.1⟩)
      have hda := ha_diff i i' hu.1.1 hu.1.2 hi'1 hv_off.1
      by_cases hj'0 : j' = 0
      · subst hj'0; rw [aExp_zero_of_odd hb_odd, add_zero]
        have hbj := hb_ge_Λ₂ j hu.2; omega
      · have hg := hb_gap j hu.2 j' (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj'0, hj'κ⟩); omega
  have hpop3 : (∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 3 := by
    have h := popcount_mul_eq_one_add_popcount_sum_offOrigin ha_odd hb_odd
    rw [ha, hb, hab] at h; omega
  have hadd := popcount_union_sum_eq_add_of_gap hS₂_sub hgap
  rw [hunion, hpop3] at hadd
  set T₁ := ∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2)
  set T₂ := ∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2)
  have hT₂_prod : T₂ = (∑ j ∈ Λ₂, 2 ^ aExp b j) * (∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i) := by
    dsimp only [T₂, S₁]
    rw [Finset.sum_product_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [add_comm, pow_add]
  have hsum_Λ₂_pos : 0 < ∑ j ∈ Λ₂, 2 ^ aExp b j :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le)
      ⟨κ, Finset.mem_Ico.mpr ⟨le_rfl, hκ_lt⟩, Nat.two_pow_pos _⟩
  have hpop_a_tail : 2 ≤ (∑ i ∈ Finset.Ico 1 ℓ, 2 ^ aExp a i).popcount := by
    rw [popcount_Ico_aExp (by omega), Nat.card_Ico]; omega
  have hT₂_ge2 : 2 ≤ T₂.popcount := by
    rw [hT₂_prod]
    exact popcount_mul_ge_two hsum_Λ₂_pos hpop_a_tail
  have h0κ_mem : (0, κ) ∈ S₂ := Finset.mem_sdiff.mpr
    ⟨mem_offOrigin.mpr ⟨by omega, hκ_lt, fun h ↦ by have := congrArg Prod.snd h; omega⟩,
      fun h ↦ by simp only [S₁, Finset.mem_product, Finset.mem_Ico] at h; omega⟩
  have h01_mem : (0, 1) ∈ S₂ := Finset.mem_sdiff.mpr
    ⟨mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.snd h; omega⟩,
      fun h ↦ by simp only [S₁, Finset.mem_product, Finset.mem_Ico] at h; omega⟩
  have hT₁_ge2 : 2 ≤ T₁.popcount := by
    refine two_le_popcount_sum_of_abs_diff_ge hS₂_sub h0κ_mem h01_mem ?_
    rw [aExp_zero_of_odd ha_odd, Nat.cast_zero, zero_add, zero_add]
    have hg := hb_gap κ (Finset.mem_Ico.mpr ⟨le_rfl, hκ_lt⟩) 1
      (Finset.mem_Ico.mpr ⟨le_rfl, hκ_gt1⟩)
    have hle_diff : (ℓ * m : ℤ) ≤ (aExp b κ : ℤ) - (aExp b 1 : ℤ) := by omega
    exact hle_diff.trans (le_abs_self _)
  omega

/-! ### Case 3: both spans exceed `4ℓm` -/

private lemma case3_greedy_lengths_eq_two {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (ha_span : 4 * (ℓ * m) < aExp a (ℓ - 1) - aExp a 1)
    (hb_span : 4 * (ℓ * m) < aExp b (m - 1) - aExp b 1) :
    (greedyBlocks (aExp a) ℓ (ℓ * m)).length = 2 ∧
      (greedyBlocks (aExp b) m (ℓ * m)).length = 2 := by
  have hlm_ge9 : 9 ≤ ℓ * m := Nat.mul_le_mul hℓ hm
  set bsA := greedyBlocks (aExp a) ℓ (ℓ * m)
  set bsB := greedyBlocks (aExp b) m (ℓ * m)
  have hra_ge2 : 2 ≤ bsA.length := by
    have hpos : 1 ≤ bsA.length := greedyBlocks_pos_length (aExp a) (by omega)
    by_contra hlt
    have hra1 : bsA.length = 1 := by omega
    have hspan : aExp a (ℓ - 1) ≤ aExp a ((greedyBlocks (aExp a) ℓ (ℓ * m))[0]'hpos) + ℓ * m :=
      greedyBlocks_block_span (aExp a) (n := ℓ) (W := ℓ * m) (p := 0) (i := ℓ - 1)
        (by change 0 < bsA.length; omega)
        (by rw [greedyBlocks_zero (aExp a) (by omega)]; omega)
        (by rw [nextBlockEnd_of_le (by change bsA.length ≤ 1; omega)]; omega)
    rw [greedyBlocks_zero (aExp a) (by omega)] at hspan
    omega
  have hrb_ge2 : 2 ≤ bsB.length := by
    have hpos : 1 ≤ bsB.length := greedyBlocks_pos_length (aExp b) (by omega)
    by_contra hlt
    have hrb1 : bsB.length = 1 := by omega
    have hspan : aExp b (m - 1) ≤ aExp b ((greedyBlocks (aExp b) m (ℓ * m))[0]'hpos) + ℓ * m :=
      greedyBlocks_block_span (aExp b) (n := m) (W := ℓ * m) (p := 0) (i := m - 1)
        (by change 0 < bsB.length; omega)
        (by rw [greedyBlocks_zero (aExp b) (by omega)]; omega)
        (by rw [nextBlockEnd_of_le (by change bsB.length ≤ 1; omega)]; omega)
    rw [greedyBlocks_zero (aExp b) (by omega)] at hspan
    omega
  have hpair := greedyBlocks_length_pair_mem hℓ hm ha_odd hb_odd ha hb hab
  change (bsA.length, bsB.length) ∈
    ({(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} : Set (ℕ × ℕ)) at hpair
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair
  omega

private lemma case3_block_bounds {n N W : ℕ} (hn3 : 3 ≤ n) (hodd : Odd N) (hN : N.popcount = n)
    (hlen : (greedyBlocks (aExp N) n W).length = 2)
    (hspan_big : 4 * W < aExp N (n - 1) - aExp N 1) :
    let κ := (greedyBlocks (aExp N) n W)[1]'(by omega)
    (1 < κ ∧ κ < n) ∧
      (∀ i ∈ Finset.Ico κ n, ∀ i' < n, aExp N i' ≤ aExp N i + W) ∧
      (∀ i ∈ Finset.Ico κ n, ∀ i' < κ, aExp N i' + 2 * W ≤ aExp N i) := by
  intro κ
  have h1 : 1 < (greedyBlocks (aExp N) n W).length := by omega
  have h0 : 0 < (greedyBlocks (aExp N) n W).length := by omega
  have hκ_mem : 1 ≤ κ ∧ κ < n := greedyBlocks_mem_Ico (aExp N) h1
  have hκ_gt1 : 1 < κ := by
    have hst : (greedyBlocks (aExp N) n W)[0]'h0 < κ :=
      greedyBlocks_strictMono (aExp N) h0 h1 Nat.zero_lt_one
    rwa [greedyBlocks_zero (aExp N) (by omega)] at hst
  have h_span : ∀ i ∈ Finset.Ico κ n, ∀ i' < n, aExp N i' ≤ aExp N i + W := by
    intro i hi i' hi'
    have hi_ico := Finset.mem_Ico.mp hi
    by_cases hle : i' ≤ i
    · exact (aExp_le hle (by rw [hN]; exact hi_ico.2)).trans (Nat.le_add_right _ _)
    · have hspan : aExp N i' ≤ aExp N κ + W :=
        greedyBlocks_block_span (aExp N) (n := n) (W := W) (p := 1) (i := i') h1
          (by omega) (by rw [nextBlockEnd_of_le (by omega)]; exact hi')
      have hle_i : aExp N κ ≤ aExp N i := aExp_le hi_ico.1 (by rw [hN]; exact hi_ico.2)
      omega
  have h_gap : ∀ i ∈ Finset.Ico κ n, ∀ i' < κ, aExp N i' + 2 * W ≤ aExp N i := by
    intro i hi i' hi'
    have htop := h_span i hi (n - 1) (by omega)
    have hi'_le : aExp N i' ≤ aExp N 1 + W := by
      rcases eq_or_ne i' 0 with rfl | hi'0
      · rw [aExp_zero_of_odd hodd]; omega
      · have hspan : aExp N i' ≤ aExp N ((greedyBlocks (aExp N) n W)[0]'h0) + W :=
          greedyBlocks_block_span (aExp N) (n := n) (W := W) (p := 0) (i := i') h0
            (by rw [greedyBlocks_zero (aExp N) (by omega)]; omega)
            (by rw [nextBlockEnd_of_lt h1]; exact hi')
        rwa [greedyBlocks_zero (aExp N) (by omega)] at hspan
    omega
  exact ⟨⟨hκ_gt1, hκ_mem.2⟩, h_span, h_gap⟩

private lemma case3_block_setup {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (ha_span : 4 * (ℓ * m) < aExp a (ℓ - 1) - aExp a 1)
    (hb_span : 4 * (ℓ * m) < aExp b (m - 1) - aExp b 1) :
    (∀ i' < ℓ - 1, aExp a i' + 2 * (ℓ * m) ≤ aExp a (ℓ - 1)) ∧
      (∀ j' < m - 1, aExp b j' + 2 * (ℓ * m) ≤ aExp b (m - 1)) := by
  obtain ⟨hlenA, hlenB⟩ :=
    case3_greedy_lengths_eq_two hℓ hm ha_odd hb_odd ha hb hab ha_span hb_span
  have hA1 : 1 < (greedyBlocks (aExp a) ℓ (ℓ * m)).length := by omega
  have hB1 : 1 < (greedyBlocks (aExp b) m (ℓ * m)).length := by omega
  set κA := (greedyBlocks (aExp a) ℓ (ℓ * m))[1]'hA1
  set κB := (greedyBlocks (aExp b) m (ℓ * m))[1]'hB1
  obtain ⟨hκA_bd, ha_616, ha_618⟩ := case3_block_bounds hℓ ha_odd ha hlenA ha_span
  obtain ⟨hκB_bd, hb_617, hb_619⟩ := case3_block_bounds hm hb_odd hb hlenB hb_span
  let Λ₂ := Finset.Ico κA ℓ
  let Θ₂ := Finset.Ico κB m
  let S₂ : Finset (ℕ × ℕ) := Λ₂ ×ˢ Θ₂
  let S₁ : Finset (ℕ × ℕ) := offOrigin ℓ m \ S₂
  have hS₂_sub : S₂ ⊆ offOrigin ℓ m := by
    intro ⟨i, j⟩ hmem
    simp only [S₂, Λ₂, Θ₂, Finset.mem_product, Finset.mem_Ico] at hmem
    exact mem_offOrigin.mpr ⟨hmem.1.2, hmem.2.2, fun h ↦ by have := congrArg Prod.fst h; omega⟩
  have hS₁_sub : S₁ ⊆ offOrigin ℓ m := Finset.sdiff_subset
  have hunion : S₂ ∪ S₁ = offOrigin ℓ m := Finset.union_sdiff_of_subset hS₂_sub
  have hgap : ∀ u ∈ S₂, ∀ v ∈ S₁,
      aExp a v.1 + aExp b v.2 + ℓ * m ≤ aExp a u.1 + aExp b u.2 := by
    intro ⟨i, j⟩ hu ⟨i', j'⟩ hv
    dsimp only
    simp only [S₂, Finset.mem_product] at hu
    have hv_off := mem_offOrigin.mp (hS₁_sub hv)
    have hv_not := (Finset.mem_sdiff.mp hv).2
    by_cases hi' : i' < κA
    · have ha1 := ha_618 i hu.1 i' hi'
      have hb1 := hb_617 j hu.2 j' hv_off.2.1; omega
    · have hj' : j' < κB := by
        by_contra hge
        have hmem_S₂ : (i', j') ∈ S₂ :=
          Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hi', hv_off.1⟩,
            Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hge, hv_off.2.1⟩⟩
        exact hv_not hmem_S₂
      have ha1 := ha_616 i hu.1 i' hv_off.1
      have hb1 := hb_619 j hu.2 j' hj'; omega
  have hpop3 : (∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 3 := by
    have h := popcount_mul_eq_one_add_popcount_sum_offOrigin ha_odd hb_odd
    rw [ha, hb, hab] at h; omega
  have hadd := popcount_union_sum_eq_add_of_gap hS₁_sub hgap
  rw [hunion, hpop3] at hadd
  set T₁ := ∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2)
  set T₂ := ∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2)
  have hκA0_mem : (κA, 0) ∈ S₁ := Finset.mem_sdiff.mpr
    ⟨mem_offOrigin.mpr ⟨hκA_bd.2, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩,
      fun h ↦ by simp only [S₂, Θ₂, Finset.mem_product, Finset.mem_Ico] at h; omega⟩
  have h10_mem : (1, 0) ∈ S₁ := Finset.mem_sdiff.mpr
    ⟨mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩,
      fun h ↦ by simp only [S₂, Λ₂, Finset.mem_product, Finset.mem_Ico] at h; omega⟩
  have hT₁_ge2 : 2 ≤ T₁.popcount := by
    refine two_le_popcount_sum_of_abs_diff_ge hS₁_sub hκA0_mem h10_mem ?_
    rw [aExp_zero_of_odd hb_odd, Nat.cast_zero, add_zero, add_zero]
    have hg := ha_618 κA (Finset.mem_Ico.mpr ⟨le_rfl, hκA_bd.2⟩) 1 hκA_bd.1
    have hle_diff : (ℓ * m : ℤ) ≤ (aExp a κA : ℤ) - (aExp a 1 : ℤ) := by omega
    exact hle_diff.trans (le_abs_self _)
  have hT₂_ge1 : 1 ≤ T₂.popcount := one_le_popcount_sum_two_pow
    ⟨(κA, κB), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hκA_bd.2⟩,
      Finset.mem_Ico.mpr ⟨le_rfl, hκB_bd.2⟩⟩⟩ _
  have hT₂_eq1 : T₂.popcount = 1 := by omega
  have hT₂_prod : T₂ = (∑ i ∈ Λ₂, 2 ^ aExp a i) * (∑ j ∈ Θ₂, 2 ^ aExp b j) := by
    dsimp only [T₂, S₂]
    exact sum_product_two_pow_aExp_eq _ _
  have hΛ₂_card : Λ₂.card = 1 := by
    have hge1 : 1 ≤ Λ₂.card := by simp only [Λ₂, Nat.card_Ico]; omega
    by_contra hne
    have hcard_ge2 : 2 ≤ (Finset.Ico κA ℓ).card := by change 2 ≤ Λ₂.card; omega
    have hpop_Λ₂ : 2 ≤ (∑ i ∈ Λ₂, 2 ^ aExp a i).popcount := by
      dsimp only [Λ₂]; rw [popcount_Ico_aExp (by omega)]; exact hcard_ge2
    have hsum_Θ₂_pos : 0 < ∑ j ∈ Θ₂, 2 ^ aExp b j :=
      Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le)
        ⟨κB, Finset.mem_Ico.mpr ⟨le_rfl, hκB_bd.2⟩, Nat.two_pow_pos _⟩
    have hge2_T₂ : 2 ≤ T₂.popcount := by
      rw [hT₂_prod, mul_comm]; exact popcount_mul_ge_two hsum_Θ₂_pos hpop_Λ₂
    omega
  have hΘ₂_card : Θ₂.card = 1 := by
    have hge1 : 1 ≤ Θ₂.card := by simp only [Θ₂, Nat.card_Ico]; omega
    by_contra hne
    have hcard_ge2 : 2 ≤ (Finset.Ico κB m).card := by change 2 ≤ Θ₂.card; omega
    have hpop_Θ₂ : 2 ≤ (∑ j ∈ Θ₂, 2 ^ aExp b j).popcount := by
      dsimp only [Θ₂]; rw [popcount_Ico_aExp (by omega)]; exact hcard_ge2
    have hsum_Λ₂_pos : 0 < ∑ i ∈ Λ₂, 2 ^ aExp a i :=
      Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le)
        ⟨κA, Finset.mem_Ico.mpr ⟨le_rfl, hκA_bd.2⟩, Nat.two_pow_pos _⟩
    have hge2_T₂ : 2 ≤ T₂.popcount := by
      rw [hT₂_prod]; exact popcount_mul_ge_two hsum_Λ₂_pos hpop_Θ₂
    omega
  have hκA_eq : κA = ℓ - 1 := by simp [Λ₂, Nat.card_Ico] at hΛ₂_card; omega
  have hκB_eq : κB = m - 1 := by simp [Θ₂, Nat.card_Ico] at hΘ₂_card; omega
  refine ⟨fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · exact ha_618 (ℓ - 1) (Finset.mem_Ico.mpr ⟨hκA_eq.le, by omega⟩) i' (by omega)
  · exact hb_619 (m - 1) (Finset.mem_Ico.mpr ⟨hκB_eq.le, by omega⟩) j' (by omega)

private lemma case3_element_memberships {ℓ m a b x₁ x₂ x₃ : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (ha_span : 4 * (ℓ * m) < aExp a (ℓ - 1) - aExp a 1)
    (hb_span : 4 * (ℓ * m) < aExp b (m - 1) - aExp b 1)
    (ha_gap : ∀ i' < ℓ - 1, aExp a i' + 2 * (ℓ * m) ≤ aExp a (ℓ - 1))
    (hb_gap : ∀ j' < m - 1, aExp b j' + 2 * (ℓ * m) ≤ aExp b (m - 1))
    {Ξ₁ Ξ₂ Ξ₃ : Finset (ℕ × ℕ)} (h₁ : Ξ₁ ⊆ offOrigin ℓ m) (h₂ : Ξ₂ ⊆ offOrigin ℓ m)
    (h₃ : Ξ₃ ⊆ offOrigin ℓ m) (hΞ₂_ne : Ξ₂.Nonempty)
    (hunionΞ : Ξ₁ ∪ Ξ₂ ∪ Ξ₃ = offOrigin ℓ m)
    (hsum₁ : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x₁)
    (hsum₂ : ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x₂)
    (hsum₃ : ∑ u ∈ Ξ₃, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x₃)
    (hmono₁₂ : ∀ u ∈ Ξ₁, ∀ v ∈ Ξ₂, aExp a u.1 + aExp b u.2 ≤ aExp a v.1 + aExp b v.2)
    (hmono₂₃ : ∀ u ∈ Ξ₂, ∀ v ∈ Ξ₃, aExp a u.1 + aExp b u.2 ≤ aExp a v.1 + aExp b v.2) :
    (∀ i, 1 ≤ i → i ≤ ℓ - 2 → (i, 0) ∈ Ξ₁) ∧
      (∀ j, 1 ≤ j → j ≤ m - 2 → (0, j) ∈ Ξ₁) ∧
      (ℓ - 1, 0) ∈ Ξ₂ ∧ (0, m - 1) ∈ Ξ₂ ∧ (ℓ - 1, m - 1) ∈ Ξ₃ ∧
      (∀ i, 1 ≤ i → i ≤ ℓ - 2 → (i, m - 1) ∈ Ξ₂) ∧
      (∀ j, 1 ≤ j → j ≤ m - 2 → (ℓ - 1, j) ∈ Ξ₂) ∧
      (∀ i j, 1 ≤ i → i ≤ ℓ - 2 → 1 ≤ j → j ≤ m - 2 → (i, j) ∈ Ξ₁) := by
  have hpop₁ : (∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hsum₁, Nat.popcount_two_pow]
  have hpop₂ : (∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hsum₂, Nat.popcount_two_pow]
  have hpop₃ : (∑ u ∈ Ξ₃, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hsum₃, Nat.popcount_two_pow]
  have hlm_ge9 : 9 ≤ ℓ * m := Nat.mul_le_mul hℓ hm
  let c : ℕ × ℕ → ℕ := fun u ↦ aExp a u.1 + aExp b u.2
  have hmono₁₂' : ∀ u ∈ Ξ₁, ∀ v ∈ Ξ₂, c u ≤ c v := hmono₁₂
  have hmono₂₃' : ∀ u ∈ Ξ₂, ∀ v ∈ Ξ₃, c u ≤ c v := hmono₂₃
  have hmono₁₃ : ∀ u ∈ Ξ₁, ∀ w ∈ Ξ₃, c u ≤ c w := fun u hu w hw ↦ by
    obtain ⟨v, hv⟩ := hΞ₂_ne
    exact (hmono₁₂' u hu v hv).trans (hmono₂₃' v hv w hw)
  have hnot_pair : ∀ {u v : ℕ × ℕ}, c u + ℓ * m ≤ c v →
      ¬ (u ∈ Ξ₁ ∧ v ∈ Ξ₁) ∧ ¬ (u ∈ Ξ₂ ∧ v ∈ Ξ₂) ∧ ¬ (u ∈ Ξ₃ ∧ v ∈ Ξ₃) := by
    intro u v hle
    exact not_same_part_of_abs_diff_ge h₁ h₂ h₃ hpop₁ hpop₂ hpop₃ (u := u) (v := v)
      (by
        have hneg : (ℓ * m : ℤ) ≤ -((c u : ℤ) - (c v : ℤ)) := by omega
        exact hneg.trans (neg_le_abs _))
  have hchain : ∀ u₁ u₂ u₃ : ℕ × ℕ,
      u₁ ∈ offOrigin ℓ m → u₂ ∈ offOrigin ℓ m → u₃ ∈ offOrigin ℓ m →
      c u₁ + ℓ * m ≤ c u₂ → c u₂ + ℓ * m ≤ c u₃ → u₁ ∈ Ξ₁ ∧ u₂ ∈ Ξ₂ ∧ u₃ ∈ Ξ₃ := by
    intro u₁ u₂ u₃ hu₁ hu₂ hu₃ hg₁₂ hg₂₃
    have hn₁₂ := hnot_pair hg₁₂
    have hn₂₃ := hnot_pair hg₂₃
    have hu₁' : u₁ ∈ Ξ₁ ∪ Ξ₂ ∪ Ξ₃ := hunionΞ ▸ hu₁
    have hu₂' : u₂ ∈ Ξ₁ ∪ Ξ₂ ∪ Ξ₃ := hunionΞ ▸ hu₂
    have hu₃' : u₃ ∈ Ξ₁ ∪ Ξ₂ ∪ Ξ₃ := hunionΞ ▸ hu₃
    simp only [Finset.mem_union] at hu₁' hu₂' hu₃'
    have hu₂_2 : u₂ ∈ Ξ₂ := by
      rcases hu₂' with (h2_1 | h2_2) | h2_3
      · exfalso
        rcases hu₁' with (h1_1 | h1_2) | h1_3
        · exact hn₁₂.1 ⟨h1_1, h2_1⟩
        · have := hmono₁₂' u₂ h2_1 u₁ h1_2; omega
        · have := hmono₁₃ u₂ h2_1 u₁ h1_3; omega
      · exact h2_2
      · exfalso
        rcases hu₃' with (h3_1 | h3_2) | h3_3
        · have := hmono₁₃ u₃ h3_1 u₂ h2_3; omega
        · have := hmono₂₃' u₃ h3_2 u₂ h2_3; omega
        · exact hn₂₃.2.2 ⟨h2_3, h3_3⟩
    have hu₁_1 : u₁ ∈ Ξ₁ := by
      rcases hu₁' with (h1_1 | h1_2) | h1_3
      · exact h1_1
      · exact absurd ⟨h1_2, hu₂_2⟩ hn₁₂.2.1
      · have hle : c u₂ ≤ c u₁ := hmono₂₃' u₂ hu₂_2 u₁ h1_3; omega
    have hu₃_3 : u₃ ∈ Ξ₃ := by
      rcases hu₃' with (h3_1 | h3_2) | h3_3
      · have hle : c u₃ ≤ c u₂ := hmono₁₂' u₃ h3_1 u₂ hu₂_2; omega
      · exact absurd ⟨hu₂_2, h3_2⟩ hn₂₃.2.1
      · exact h3_3
    exact ⟨hu₁_1, hu₂_2, hu₃_3⟩
  have htop_mem : (ℓ - 1, m - 1) ∈ offOrigin ℓ m :=
    mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
  have ha_top_mem : (ℓ - 1, 0) ∈ offOrigin ℓ m :=
    mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
  have hb_top_mem : (0, m - 1) ∈ offOrigin ℓ m :=
    mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.snd h; omega⟩
  have hbm1_ge : 4 * (ℓ * m) < aExp b (m - 1) := by
    have hb1_pos : 0 < aExp b 1 := aExp_pos_of_odd hb_odd (by omega) (by rw [hb]; omega); omega
  have ham1_ge : 4 * (ℓ * m) < aExp a (ℓ - 1) := by
    have ha1_pos : 0 < aExp a 1 := aExp_pos_of_odd ha_odd (by omega) (by rw [ha]; omega); omega
  have hi0_parts : ∀ i, 1 ≤ i → i ≤ ℓ - 2 →
      (i, 0) ∈ Ξ₁ ∧ (ℓ - 1, 0) ∈ Ξ₂ ∧ (ℓ - 1, m - 1) ∈ Ξ₃ := fun i hi1 hiℓ2 ↦ by
    have hmem_i : (i, 0) ∈ offOrigin ℓ m :=
      mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
    have hg1 : c (i, 0) + ℓ * m ≤ c (ℓ - 1, 0) := by
      dsimp only [c]; rw [aExp_zero_of_odd hb_odd, add_zero, add_zero]
      have := ha_gap i (by omega); omega
    have hg2 : c (ℓ - 1, 0) + ℓ * m ≤ c (ℓ - 1, m - 1) := by
      dsimp only [c]; rw [aExp_zero_of_odd hb_odd, add_zero]; omega
    exact hchain (i, 0) (ℓ - 1, 0) (ℓ - 1, m - 1) hmem_i ha_top_mem htop_mem hg1 hg2
  have hj0_parts : ∀ j, 1 ≤ j → j ≤ m - 2 →
      (0, j) ∈ Ξ₁ ∧ (0, m - 1) ∈ Ξ₂ ∧ (ℓ - 1, m - 1) ∈ Ξ₃ := fun j hj1 hjm2 ↦ by
    have hmem_j : (0, j) ∈ offOrigin ℓ m :=
      mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.snd h; omega⟩
    have hg1 : c (0, j) + ℓ * m ≤ c (0, m - 1) := by
      dsimp only [c]; rw [aExp_zero_of_odd ha_odd, zero_add, zero_add]
      have := hb_gap j (by omega); omega
    have hg2 : c (0, m - 1) + ℓ * m ≤ c (ℓ - 1, m - 1) := by
      dsimp only [c]; rw [aExp_zero_of_odd ha_odd, zero_add]; omega
    exact hchain (0, j) (0, m - 1) (ℓ - 1, m - 1) hmem_j hb_top_mem htop_mem hg1 hg2
  have h10_Ξ₁ : (1, 0) ∈ Ξ₁ := (hi0_parts 1 le_rfl (by omega)).1
  have h01_Ξ₁ : (0, 1) ∈ Ξ₁ := (hj0_parts 1 le_rfl (by omega)).1
  have ham1_Ξ₂ : (ℓ - 1, 0) ∈ Ξ₂ := (hi0_parts 1 le_rfl (by omega)).2.1
  have hbm1_Ξ₂ : (0, m - 1) ∈ Ξ₂ := (hj0_parts 1 le_rfl (by omega)).2.1
  have htop_Ξ₃ : (ℓ - 1, m - 1) ∈ Ξ₃ := (hi0_parts 1 le_rfl (by omega)).2.2
  have him_Ξ₂ : ∀ i, 1 ≤ i → i ≤ ℓ - 2 → (i, m - 1) ∈ Ξ₂ := fun i hi1 hiℓ2 ↦ by
    have hmem_im : (i, m - 1) ∈ offOrigin ℓ m :=
      mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
    have hnot1 := hnot_pair (u := (1, 0)) (v := (i, m - 1)) (by
      dsimp only [c]; rw [aExp_zero_of_odd hb_odd, add_zero]
      have ha1_le : aExp a 1 ≤ aExp a i := aExp_le hi1 (by rw [ha]; omega); omega)
    have hnot3 := hnot_pair (u := (i, m - 1)) (v := (ℓ - 1, m - 1)) (by
      dsimp only [c]; have := ha_gap i (by omega); omega)
    have hmem_u := hunionΞ ▸ hmem_im
    simp only [Finset.mem_union] at hmem_u
    rcases hmem_u with (h_1 | h_2) | h_3
    · exact absurd ⟨h10_Ξ₁, h_1⟩ hnot1.1
    · exact h_2
    · exact absurd ⟨h_3, htop_Ξ₃⟩ hnot3.2.2
  have hlj_Ξ₂ : ∀ j, 1 ≤ j → j ≤ m - 2 → (ℓ - 1, j) ∈ Ξ₂ := fun j hj1 hjm2 ↦ by
    have hmem_lj : (ℓ - 1, j) ∈ offOrigin ℓ m :=
      mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.snd h; omega⟩
    have hnot1 := hnot_pair (u := (0, 1)) (v := (ℓ - 1, j)) (by
      dsimp only [c]; rw [aExp_zero_of_odd ha_odd, zero_add]
      have hb1_le : aExp b 1 ≤ aExp b j := aExp_le hj1 (by rw [hb]; omega); omega)
    have hnot3 := hnot_pair (u := (ℓ - 1, j)) (v := (ℓ - 1, m - 1)) (by
      dsimp only [c]; have := hb_gap j (by omega); omega)
    have hmem_u := hunionΞ ▸ hmem_lj
    simp only [Finset.mem_union] at hmem_u
    rcases hmem_u with (h_1 | h_2) | h_3
    · exact absurd ⟨h01_Ξ₁, h_1⟩ hnot1.1
    · exact h_2
    · exact absurd ⟨h_3, htop_Ξ₃⟩ hnot3.2.2
  have ha_622 : ∀ i, 1 ≤ i → i ≤ ℓ - 2 → aExp a i < ℓ * m := fun i hi1 hiℓ2 ↦ by
    have hdiff := abs_diff_lt_of_subset_offOrigin_popcount_eq_one h₂ hpop₂
      (him_Ξ₂ i hi1 hiℓ2) hbm1_Ξ₂
    dsimp only at hdiff
    rw [aExp_zero_of_odd ha_odd, Nat.cast_zero, zero_add, add_sub_cancel_right,
      abs_of_nonneg (Nat.cast_nonneg _)] at hdiff
    exact Int.ofNat_lt.mp hdiff
  have hij_Ξ₁ : ∀ i j, 1 ≤ i → i ≤ ℓ - 2 → 1 ≤ j → j ≤ m - 2 → (i, j) ∈ Ξ₁ :=
    fun i j hi1 hiℓ2 hj1 hjm2 ↦ by
      have hmem_ij : (i, j) ∈ offOrigin ℓ m :=
        mem_offOrigin.mpr ⟨by omega, by omega, fun h ↦ by have := congrArg Prod.fst h; omega⟩
      have hgap_b := hb_gap j (by omega)
      have hai := ha_622 i hi1 hiℓ2
      have hnot2 := hnot_pair (u := (i, j)) (v := (0, m - 1)) (by
        dsimp only [c]; rw [aExp_zero_of_odd ha_odd, zero_add]; omega)
      have hnot3 := hnot_pair (u := (i, j)) (v := (ℓ - 1, m - 1)) (by dsimp only [c]; omega)
      have hmem_u := hunionΞ ▸ hmem_ij
      simp only [Finset.mem_union] at hmem_u
      rcases hmem_u with (h_1 | h_2) | h_3
      · exact h_1
      · exact absurd ⟨h_2, hbm1_Ξ₂⟩ hnot2.2.1
      · exact absurd ⟨h_3, htop_Ξ₃⟩ hnot3.2.2
  exact ⟨fun i hi1 hiℓ2 ↦ (hi0_parts i hi1 hiℓ2).1, fun j hj1 hjm2 ↦ (hj0_parts j hj1 hjm2).1,
    ham1_Ξ₂, hbm1_Ξ₂, htop_Ξ₃, him_Ξ₂, hlj_Ξ₂, hij_Ξ₁⟩

private lemma case3_classify_parts {ℓ m a b x₁ x₂ x₃ : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (ha_span : 4 * (ℓ * m) < aExp a (ℓ - 1) - aExp a 1)
    (hb_span : 4 * (ℓ * m) < aExp b (m - 1) - aExp b 1)
    (ha_gap : ∀ i' < ℓ - 1, aExp a i' + 2 * (ℓ * m) ≤ aExp a (ℓ - 1))
    (hb_gap : ∀ j' < m - 1, aExp b j' + 2 * (ℓ * m) ≤ aExp b (m - 1))
    {Ξ₁ Ξ₂ Ξ₃ : Finset (ℕ × ℕ)} (h₁ : Ξ₁ ⊆ offOrigin ℓ m) (h₂ : Ξ₂ ⊆ offOrigin ℓ m)
    (h₃ : Ξ₃ ⊆ offOrigin ℓ m) (hΞ₂_ne : Ξ₂.Nonempty)
    (hd₁₂ : Disjoint Ξ₁ Ξ₂) (hd₁₃ : Disjoint Ξ₁ Ξ₃) (hd₂₃ : Disjoint Ξ₂ Ξ₃)
    (hunionΞ : Ξ₁ ∪ Ξ₂ ∪ Ξ₃ = offOrigin ℓ m)
    (hsum₁ : ∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x₁)
    (hsum₂ : ∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x₂)
    (hsum₃ : ∑ u ∈ Ξ₃, 2 ^ (aExp a u.1 + aExp b u.2) = 2 ^ x₃)
    (hmono₁₂ : ∀ u ∈ Ξ₁, ∀ v ∈ Ξ₂, aExp a u.1 + aExp b u.2 ≤ aExp a v.1 + aExp b v.2)
    (hmono₂₃ : ∀ u ∈ Ξ₂, ∀ v ∈ Ξ₃, aExp a u.1 + aExp b u.2 ≤ aExp a v.1 + aExp b v.2) :
    Ξ₁ = ((Finset.Ico 1 (ℓ - 1)).image fun i ↦ (i, 0)) ∪
        ((Finset.Ico 1 (m - 1)).image fun j ↦ (0, j)) ∪
        (Finset.Ico 1 (ℓ - 1) ×ˢ Finset.Ico 1 (m - 1)) ∧
      Ξ₂ = ({(ℓ - 1, 0), (0, m - 1)} : Finset (ℕ × ℕ)) ∪
        ((Finset.Ico 1 (ℓ - 1)).image fun i ↦ (i, m - 1)) ∪
        ((Finset.Ico 1 (m - 1)).image fun j ↦ (ℓ - 1, j)) := by
  obtain ⟨hi0_Ξ₁, hj0_Ξ₁, ham1_Ξ₂, hbm1_Ξ₂, htop_Ξ₃, him_Ξ₂, hlj_Ξ₂, hij_Ξ₁⟩ :=
    case3_element_memberships hℓ hm ha_odd hb_odd ha hb ha_span hb_span ha_gap hb_gap
      h₁ h₂ h₃ hΞ₂_ne hunionΞ hsum₁ hsum₂ hsum₃ hmono₁₂ hmono₂₃
  constructor
  · ext ⟨i, j⟩
    constructor
    · intro hmem
      have hoff := mem_offOrigin.mp (h₁ hmem)
      rcases eq_or_lt_of_le (by omega : i ≤ ℓ - 1) with rfl | hi_lt
      · exfalso
        rcases eq_or_lt_of_le (by omega : j ≤ m - 1) with rfl | hj_lt
        · exact Finset.disjoint_left.mp hd₁₃ hmem htop_Ξ₃
        · rcases eq_or_ne j 0 with rfl | hj0
          · exact Finset.disjoint_left.mp hd₁₂ hmem ham1_Ξ₂
          · exact Finset.disjoint_left.mp hd₁₂ hmem (hlj_Ξ₂ j (Nat.pos_of_ne_zero hj0) (by omega))
      · rcases eq_or_lt_of_le (by omega : j ≤ m - 1) with rfl | hj_lt
        · exfalso
          rcases eq_or_ne i 0 with rfl | hi0
          · exact Finset.disjoint_left.mp hd₁₂ hmem hbm1_Ξ₂
          · exact Finset.disjoint_left.mp hd₁₂ hmem (him_Ξ₂ i (Nat.pos_of_ne_zero hi0) (by omega))
        · rcases eq_or_ne i 0 with rfl | hi0
          · have hj0 : j ≠ 0 := fun h ↦ hoff.2.2 (by simp [h])
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hj_lt⟩, rfl⟩))
          · rcases eq_or_ne j 0 with rfl | hj0
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hi_lt⟩, rfl⟩))
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr
                ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hi_lt⟩,
                  Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hj_lt⟩⟩)
    · intro hmem
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
        Finset.mem_product] at hmem
      rcases hmem with (⟨x, ⟨hx1, hxℓ⟩, heq⟩ | ⟨y, ⟨hy1, hym⟩, heq⟩) | ⟨⟨hx1, hxℓ⟩, ⟨hy1, hym⟩⟩
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact hi0_Ξ₁ x hx1 (by omega)
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact hj0_Ξ₁ y hy1 (by omega)
      · exact hij_Ξ₁ i j hx1 (by omega) hy1 (by omega)
  · ext ⟨i, j⟩
    constructor
    · intro hmem
      have hoff := mem_offOrigin.mp (h₂ hmem)
      rcases eq_or_lt_of_le (by omega : i ≤ ℓ - 1) with rfl | hi_lt
      · rcases eq_or_lt_of_le (by omega : j ≤ m - 1) with rfl | hj_lt
        · exact absurd hmem (Finset.disjoint_left.mp hd₂₃.symm htop_Ξ₃)
        · rcases eq_or_ne j 0 with rfl | hj0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hj_lt⟩, rfl⟩)
      · rcases eq_or_lt_of_le (by omega : j ≤ m - 1) with rfl | hj_lt
        · rcases eq_or_ne i 0 with rfl | hi0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi0, hi_lt⟩, rfl⟩))
        · exfalso
          rcases eq_or_ne i 0 with rfl | hi0
          · have hj0 : j ≠ 0 := fun h ↦ hoff.2.2 (by simp [h])
            exact Finset.disjoint_left.mp hd₁₂ (hj0_Ξ₁ j (Nat.pos_of_ne_zero hj0) (by omega)) hmem
          · rcases eq_or_ne j 0 with rfl | hj0
            · exact Finset.disjoint_left.mp hd₁₂
                (hi0_Ξ₁ i (Nat.pos_of_ne_zero hi0) (by omega)) hmem
            · exact Finset.disjoint_left.mp hd₁₂
                (hij_Ξ₁ i j (Nat.pos_of_ne_zero hi0) (by omega)
                  (Nat.pos_of_ne_zero hj0) (by omega)) hmem
    · intro hmem
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_Ico] at hmem
      rcases hmem with ((heq | heq) | ⟨x, ⟨hx1, hxℓ⟩, heq⟩) | ⟨y, ⟨hy1, hym⟩, heq⟩
      · rcases heq with ⟨rfl, rfl⟩; exact ham1_Ξ₂
      · rcases heq with ⟨rfl, rfl⟩; exact hbm1_Ξ₂
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact him_Ξ₂ x hx1 (by omega)
      · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact hlj_Ξ₂ y hy1 (by omega)

private lemma case3_aExp_last_eq {a b ℓ m x₂ : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hx2_eq : 2 ^ x₂ = 2 ^ aExp a (ℓ - 1) + 2 ^ aExp b (m - 1) +
      (∑ i ∈ Finset.Ico 1 (ℓ - 1), 2 ^ aExp a i) * 2 ^ aExp b (m - 1) +
      (∑ j ∈ Finset.Ico 1 (m - 1), 2 ^ aExp b j) * 2 ^ aExp a (ℓ - 1)) :
    aExp a (ℓ - 1) = aExp b (m - 1) := by
  let a' := ∑ i ∈ Finset.Ico 1 (ℓ - 1), 2 ^ aExp a i
  let b' := ∑ j ∈ Finset.Ico 1 (m - 1), 2 ^ aExp b j
  have hx2_ab : 2 ^ x₂ = 2 ^ aExp a (ℓ - 1) + 2 ^ aExp b (m - 1) +
      a' * 2 ^ aExp b (m - 1) + b' * 2 ^ aExp a (ℓ - 1) := hx2_eq
  have ha'_even : Even a' := even_iff_two_dvd.mpr (Finset.dvd_sum fun i hi ↦
    Nat.pow_dvd_pow 2 (aExp_pos_of_odd ha_odd (Finset.mem_Ico.mp hi).1
      ((Finset.mem_Ico.mp hi).2.trans_le (by rw [ha]; omega))))
  have hb'_even : Even b' := even_iff_two_dvd.mpr (Finset.dvd_sum fun j hj ↦
    Nat.pow_dvd_pow 2 (aExp_pos_of_odd hb_odd (Finset.mem_Ico.mp hj).1
      ((Finset.mem_Ico.mp hj).2.trans_le (by rw [hb]; omega))))
  rcases lt_trichotomy (aExp a (ℓ - 1)) (aExp b (m - 1)) with hlt | heq | hgt
  · exfalso
    obtain ⟨kb, hkb⟩ := hb'_even
    have hpow1 : 2 ^ aExp b (m - 1) =
        2 ^ aExp a (ℓ - 1) * (2 * 2 ^ (aExp b (m - 1) - aExp a (ℓ - 1) - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ aExp b (m - 1) - aExp a (ℓ - 1)),
        ← pow_add, Nat.add_sub_of_le hlt.le]
    have hfactor : 2 ^ x₂ = 2 ^ aExp a (ℓ - 1) *
        (1 + 2 * (kb + 2 ^ (aExp b (m - 1) - aExp a (ℓ - 1) - 1) * (1 + a'))) := by
      rw [hx2_ab, hkb, hpow1]; ring
    have hodd_q : Odd (1 + 2 * (kb + 2 ^ (aExp b (m - 1) - aExp a (ℓ - 1) - 1) * (1 + a'))) :=
      ⟨kb + 2 ^ (aExp b (m - 1) - aExp a (ℓ - 1) - 1) * (1 + a'), by ring⟩
    have hdvd :
        (1 + 2 * (kb + 2 ^ (aExp b (m - 1) - aExp a (ℓ - 1) - 1) * (1 + a'))) ∣ 2 ^ x₂ :=
      ⟨_, by rw [hfactor, mul_comm]⟩
    have heq1 := (odd_dvd_two_pow_iff hodd_q).mp hdvd
    have hpos_pow : 0 < 2 ^ (aExp b (m - 1) - aExp a (ℓ - 1) - 1) * (1 + a') := by positivity
    omega
  · exact heq
  · exfalso
    obtain ⟨ka, hka⟩ := ha'_even
    have hpow1 : 2 ^ aExp a (ℓ - 1) =
        2 ^ aExp b (m - 1) * (2 * 2 ^ (aExp a (ℓ - 1) - aExp b (m - 1) - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ aExp a (ℓ - 1) - aExp b (m - 1)),
        ← pow_add, Nat.add_sub_of_le hgt.le]
    have hfactor : 2 ^ x₂ = 2 ^ aExp b (m - 1) *
        (1 + 2 * (ka + 2 ^ (aExp a (ℓ - 1) - aExp b (m - 1) - 1) * (1 + b'))) := by
      rw [hx2_ab, hka, hpow1]; ring
    have hodd_q : Odd (1 + 2 * (ka + 2 ^ (aExp a (ℓ - 1) - aExp b (m - 1) - 1) * (1 + b'))) :=
      ⟨ka + 2 ^ (aExp a (ℓ - 1) - aExp b (m - 1) - 1) * (1 + b'), by ring⟩
    have hdvd :
        (1 + 2 * (ka + 2 ^ (aExp a (ℓ - 1) - aExp b (m - 1) - 1) * (1 + b'))) ∣ 2 ^ x₂ :=
      ⟨_, by rw [hfactor, mul_comm]⟩
    have heq1 := (odd_dvd_two_pow_iff hodd_q).mp hdvd
    have hpos_pow : 0 < 2 ^ (aExp a (ℓ - 1) - aExp b (m - 1) - 1) * (1 + b') := by positivity
    omega

private lemma popcount_mul_eq_four_case3 {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (ha_span : 4 * (ℓ * m) < aExp a (ℓ - 1) - aExp a 1)
    (h_symm : aExp a (ℓ - 1) - aExp a 1 ≤ aExp b (m - 1) - aExp b 1) :
    False := by
  have hb_span : 4 * (ℓ * m) < aExp b (m - 1) - aExp b 1 := lt_of_lt_of_le ha_span h_symm
  obtain ⟨ha_gap, hb_gap⟩ :=
    case3_block_setup hℓ hm ha_odd hb_odd ha hb hab ha_span hb_span
  have hpop3 : (∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 3 := by
    have h := popcount_mul_eq_one_add_popcount_sum_offOrigin ha_odd hb_odd
    rw [ha, hb, hab] at h; omega
  obtain ⟨Ξ₁, Ξ₂, Ξ₃, x₁, x₂, x₃, _, _, h₁, h₂, h₃, _, hΞ₂_ne, _,
      hd₁₂, hd₁₃, hd₂₃, hunionΞ, hsum₁, hsum₂, hsum₃, hmono₁₂, hmono₂₃⟩ :=
    dyadic_split_three_mono_of_popcount_eq_three
      (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2) hpop3
  obtain ⟨hΞ₁_eq, hΞ₂_eq⟩ := case3_classify_parts hℓ hm ha_odd hb_odd ha hb
    ha_span hb_span ha_gap hb_gap h₁ h₂ h₃ hΞ₂_ne hd₁₂ hd₁₃ hd₂₃ hunionΞ
    hsum₁ hsum₂ hsum₃ hmono₁₂ hmono₂₃
  let Λ₁' := Finset.Ico 1 (ℓ - 1)
  let Θ₁' := Finset.Ico 1 (m - 1)
  let a' := ∑ i ∈ Λ₁', 2 ^ aExp a i
  let b' := ∑ j ∈ Θ₁', 2 ^ aExp b j
  have ha'_ge2 : 2 ≤ a' := by
    have hle : 2 ^ aExp a 1 ≤ a' :=
      Finset.single_le_sum (f := fun i ↦ 2 ^ aExp a i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hpos : 1 ≤ aExp a 1 := aExp_pos_of_odd ha_odd (by omega) (by rw [ha]; omega)
    have h2 : 2 ≤ 2 ^ aExp a 1 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos
    exact h2.trans hle
  have hb'_ge2 : 2 ≤ b' := by
    have hle : 2 ^ aExp b 1 ≤ b' :=
      Finset.single_le_sum (f := fun j ↦ 2 ^ aExp b j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hpos : 1 ≤ aExp b 1 := aExp_pos_of_odd hb_odd (by omega) (by rw [hb]; omega)
    have h2 : 2 ≤ 2 ^ aExp b 1 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos
    exact h2.trans hle
  have h1_x1_eq : 1 + 2 ^ x₁ = (1 + a') * (1 + b') := by
    have hdisj_ab : Disjoint (Λ₁'.image fun i ↦ (i, 0)) (Θ₁'.image fun j ↦ (0, j)) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1' h2'
      simp only [Λ₁', Θ₁', Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h1' h2'; omega
    have hdisj_p : Disjoint (Λ₁'.image (fun i ↦ (i, 0)) ∪ Θ₁'.image (fun j ↦ (0, j)))
        (Λ₁' ×ˢ Θ₁') := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1' h2'
      simp only [Λ₁', Θ₁', Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
        Finset.mem_product, Prod.mk.injEq] at h1' h2'; omega
    have hsum_x1 : 2 ^ x₁ = a' + b' + a' * b' := by
      rw [← hsum₁, hΞ₁_eq, Finset.sum_union hdisj_p, Finset.sum_union hdisj_ab,
        Finset.sum_image (fun x _ y _ h ↦ by simpa using h),
        Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
      simp_rw [aExp_zero_of_odd hb_odd, aExp_zero_of_odd ha_odd, add_zero, zero_add]
      rw [sum_product_two_pow_aExp_eq Λ₁' Θ₁']
    rw [hsum_x1]; ring
  have hprod_mod4_one : ((1 + a') * (1 + b')) % 4 = 1 := by
    have hmul_ge : 4 ≤ a' * b' := Nat.mul_le_mul ha'_ge2 hb'_ge2
    have h2x_ge : 8 ≤ 2 ^ x₁ := by
      have hx1_eq : 2 ^ x₁ = a' + b' + a' * b' := by
        have h1 : 1 + 2 ^ x₁ = 1 + a' + b' + a' * b' := by rw [h1_x1_eq]; ring
        omega
      omega
    have hx_ge : 2 ≤ x₁ := by
      by_contra hlt
      have hle2 : 2 ^ x₁ ≤ 2 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : x₁ ≤ 1)
      omega
    obtain ⟨q, hq⟩ := (by simpa using Nat.pow_dvd_pow 2 hx_ge : 4 ∣ 2 ^ x₁)
    rw [← h1_x1_eq, hq]; omega
  have hx2_eq : 2 ^ x₂ = 2 ^ aExp a (ℓ - 1) + 2 ^ aExp b (m - 1) +
      a' * 2 ^ aExp b (m - 1) + b' * 2 ^ aExp a (ℓ - 1) := by
    have hdisj1 : Disjoint ({(ℓ - 1, 0), (0, m - 1)} : Finset (ℕ × ℕ))
        (Λ₁'.image (fun i ↦ (i, m - 1))) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1' h2'
      simp only [Λ₁', Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Ico, Prod.mk.injEq] at h1' h2'; omega
    have hdisj2 : Disjoint (({(ℓ - 1, 0), (0, m - 1)} : Finset (ℕ × ℕ)) ∪
        Λ₁'.image (fun i ↦ (i, m - 1))) (Θ₁'.image (fun j ↦ (ℓ - 1, j))) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1' h2'
      simp only [Λ₁', Θ₁', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h1' h2'; omega
    have hpair_ne : ((ℓ - 1, 0) : ℕ × ℕ) ≠ (0, m - 1) := by
      intro h; have := congrArg Prod.fst h; omega
    rw [← hsum₂, hΞ₂_eq, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      Finset.sum_pair hpair_ne,
      Finset.sum_image (fun x _ y _ h ↦ by simpa using h),
      Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
    simp_rw [aExp_zero_of_odd hb_odd, aExp_zero_of_odd ha_odd, add_zero, zero_add]
    have hsumA : ∑ i ∈ Λ₁', 2 ^ (aExp a i + aExp b (m - 1)) = a' * 2 ^ aExp b (m - 1) := by
      dsimp only [a']; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add]
    have hsumB : ∑ j ∈ Θ₁', 2 ^ (aExp a (ℓ - 1) + aExp b j) = b' * 2 ^ aExp a (ℓ - 1) := by
      dsimp only [b']; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, mul_comm]
    rw [hsumA, hsumB]
  have ham1_eq_bm1 : aExp a (ℓ - 1) = aExp b (m - 1) :=
    case3_aExp_last_eq hℓ hm ha_odd hb_odd ha hb hx2_eq
  have hpop_sum2 : (2 + a' + b').popcount = 1 := by
    have hfactor : 2 ^ x₂ = 2 ^ aExp a (ℓ - 1) * (2 + a' + b') := by
      rw [hx2_eq, ← ham1_eq_bm1]; ring
    have hpop : (2 ^ aExp a (ℓ - 1) * (2 + a' + b')).popcount = 1 := by
      rw [← hfactor, Nat.popcount_two_pow]
    rwa [Nat.popcount_two_pow_mul] at hpop
  obtain ⟨w, hw⟩ := Nat.popcount_eq_one_iff.mp hpop_sum2
  have hw2 : 2 ≤ w := by
    by_contra hlt
    have hpow2 : 2 ^ w ≤ 2 := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w ≤ 1)
    omega
  have hdvd4_sum : 4 ∣ 2 + a' + b' := by rw [hw]; simpa using Nat.pow_dvd_pow 2 hw2
  have ha'_mod : a' % 4 = 2 ^ aExp a 1 % 4 :=
    tail_mod_four_eq ha_odd (by omega) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      fun i hi ↦ ⟨(Finset.mem_Ico.mp hi).1,
        (Finset.mem_Ico.mp hi).2.trans_le (by rw [ha]; omega)⟩
  have hb'_mod : b' % 4 = 2 ^ aExp b 1 % 4 :=
    tail_mod_four_eq hb_odd (by omega) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      fun j hj ↦ ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans_le (by rw [hb]; omega)⟩
  have ha1_pos : 1 ≤ aExp a 1 := aExp_pos_of_odd ha_odd (by omega) (by rw [ha]; omega)
  have hb1_pos : 1 ≤ aExp b 1 := aExp_pos_of_odd hb_odd (by omega) (by rw [hb]; omega)
  have hdvd4_exp : 4 ∣ 2 + 2 ^ aExp a 1 + 2 ^ aExp b 1 := by omega
  have hcases := mod_four_of_two_pow_add ha1_pos hb1_pos hdvd4_exp
  have ha'_alt : a' % 4 = 2 ∨ a' % 4 = 0 := by
    rcases hcases with ⟨ha1, _⟩ | ⟨ha2, _⟩
    · left; rw [ha'_mod, ha1]; norm_num
    · right; rw [ha'_mod]; exact Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 ha2)
  have hb'_alt : b' % 4 = 2 ∨ b' % 4 = 0 := by
    rcases hcases with ⟨_, hb2⟩ | ⟨_, hb1⟩
    · right; rw [hb'_mod]; exact Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 hb2)
    · left; rw [hb'_mod, hb1]; norm_num
  have hne_mod : a' % 4 ≠ b' % 4 := by
    rcases hcases with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · have h1 : a' % 4 = 2 := by rw [ha'_mod, ha1]; norm_num
      have h2 : b' % 4 = 0 := by
        rw [hb'_mod]; exact Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 hb2)
      omega
    · have h1 : a' % 4 = 0 := by
        rw [ha'_mod]; exact Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 ha2)
      have h2 : b' % 4 = 2 := by rw [hb'_mod, hb1]; norm_num
      omega
  have hmod3 := prod_mod_four_eq_three ha'_alt hb'_alt hne_mod
  omega

private lemma min_lt_two_pow_eighteen_mul_of_symm {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4)
    (h_symm : aExp a (ℓ - 1) - aExp a 1 ≤ aExp b (m - 1) - aExp b 1) :
    min a b < 2 ^ (18 * ℓ * m) := by
  by_contra hge
  have hmin_ge : 2 ^ (18 * ℓ * m) ≤ min a b := Nat.le_of_not_gt hge
  have ha_ge : 2 ^ (18 * ℓ * m) ≤ a := hmin_ge.trans (min_le_left a b)
  have hb_ge : 2 ^ (18 * ℓ * m) ≤ b := hmin_ge.trans (min_le_right a b)
  have ha_big : 18 * (ℓ * m) ≤ aExp a (ℓ - 1) := by
    have hle := le_aExp_last_of_pow_le (Nat.popcount_pos_iff.mpr ha_odd.pos) ha_ge
    rw [ha, mul_assoc 18 ℓ m] at hle
    exact hle
  have hb_big : 18 * (ℓ * m) ≤ aExp b (m - 1) := by
    have hle := le_aExp_last_of_pow_le (Nat.popcount_pos_iff.mpr hb_odd.pos) hb_ge
    rw [hb, mul_assoc 18 ℓ m] at hle
    exact hle
  by_cases ha_span : aExp a (ℓ - 1) - aExp a 1 ≤ 4 * (ℓ * m)
  · by_cases hb_span : aExp b (m - 1) - aExp b 1 ≤ 13 * (ℓ * m)
    · exact popcount_mul_eq_four_case1 hℓ hm ha_odd hb_odd ha hb hab
        ha_big hb_big ha_span hb_span
    · exact popcount_mul_eq_four_case2 hℓ hm ha_odd hb_odd ha hb hab
        ha_big ha_span (Nat.lt_of_not_ge hb_span)
  · exact popcount_mul_eq_four_case3 hℓ hm ha_odd hb_odd ha hb hab
      (Nat.lt_of_not_ge ha_span) h_symm

/-! ### Main Theorem 4 and non-vacuity witness -/

/-- If `ℓ, m ≥ 3` and `a, b` are odd natural numbers with `a.popcount = ℓ`, `b.popcount = m`, and
`(a * b).popcount = 4`, then `min a b < 2 ^ (18 * ℓ * m)`. -/
theorem min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four {ℓ m a b : ℕ}
    (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha : a.popcount = ℓ) (hb : b.popcount = m) (hab : (a * b).popcount = 4) :
    min a b < 2 ^ (18 * ℓ * m) := by
  rcases le_total (aExp a (ℓ - 1) - aExp a 1) (aExp b (m - 1) - aExp b 1) with hle | hge
  · exact min_lt_two_pow_eighteen_mul_of_symm hℓ hm ha_odd hb_odd ha hb hab hle
  · have hab' : (b * a).popcount = 4 := by rwa [mul_comm]
    have hswap := min_lt_two_pow_eighteen_mul_of_symm hm hℓ hb_odd ha_odd hb ha hab' hge
    rwa [min_comm b a, mul_right_comm 18 m ℓ] at hswap

/-- Non-vacuity witness for the weight-four minimum-factor bound: `a = 7, b = 11` (`ℓ = 3, m = 3`,
`77 = 64 + 8 + 4 + 1`, `(7 * 11).popcount = 4`, `min 7 11 < 2 ^ (18 * 3 * 3)`). -/
theorem popcount_mul_eq_four_witness_seven_eleven :
    Odd 7 ∧ Odd 11 ∧ (7 : ℕ).popcount = 3 ∧ (11 : ℕ).popcount = 3 ∧
      (7 * 11).popcount = 4 ∧ min 7 11 < 2 ^ (18 * 3 * 3) := by
  have hodd7 : Odd 7 := ⟨3, rfl⟩
  have hodd11 : Odd 11 := ⟨5, rfl⟩
  have h3 : (3 : ℕ).popcount = 2 := by
    rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have h7 : (7 : ℕ).popcount = 3 := by
    rw [show (7 : ℕ) = 1 + 2 ^ 1 * 3 by norm_num, popcount_add_mul_two_pow_eq (by norm_num), h3]
    simp [Nat.popcount_one]
  have h11 : (11 : ℕ).popcount = 3 := by
    rw [show (11 : ℕ) = 3 + 2 ^ 3 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num), h3]
    simp [Nat.popcount_one]
  have h77 : (7 * 11).popcount = 4 := by
    rw [show (7 : ℕ) * 11 = 1 + 2 ^ 2 * 19 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      show (19 : ℕ) = 3 + 2 ^ 4 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num), h3]
    simp [Nat.popcount_one]
  have hlt := min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four
    (by omega) (by omega) hodd7 hodd11 h7 h11 h77
  exact ⟨hodd7, hodd11, h7, h11, h77, hlt⟩

end NumberTheory.FewNonzeroDigits
