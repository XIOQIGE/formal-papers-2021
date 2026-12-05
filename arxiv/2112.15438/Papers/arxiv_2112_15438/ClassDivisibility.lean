module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups",
   arXiv:2112.15438, https://arxiv.org/abs/2112.15438, DOI:
   https://doi.org/10.1016/j.laa.2022.03.008. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15438.Sufficiency

/-!
# Divisibility and Parity of Cyclic and Oriented Class Character Sums

Formalizes the first half of Section 5 (`main.tex` L715–837) of Monu Kadyan and Bikash
Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*
(`arXiv:2112.15438`), under standard Lean axioms.

## Main declarations

- **Cyclic and oriented class sums (`\label{Tn(q)IsIntegerForAll}`)**:
  `cClassSum`, `tClassSum`, `two_mul_zClassSum_eq_cClassSum_add_tClassSum`,
  `zClassSum_eq_cClassSum_div_two_add_tClassSum_div_two`, `tClassSum_mem_range_intCast`,
  `cClassSum_eq_adjMixedCharEig`.
- **Coset translation, Ramanujan-sum identity, `9 ∣ ord(x)` reduction, divisibility by `3`, and
  parity (`\label{Sum3mequalRamanujan}`, `\label{Tn(q)SumEqualTo3TimesSum}`,
  `\label{3DividesTn(q)}`, `\label{3DividesTn(q)SameParity}`)**:
  `image_add_cyclicClass_three_nsmul`, `image_add_cyclicClass_three_nsmul_of_mod_one`,
  `image_add_cyclicClass_three_nsmul_of_mod_two`, `tClassSum_eq_ite_three_mul_cClassSum`,
  `tClassSum_eq_zero_or_pm_three_mul_cClassSum`,
  `tClassSum_eq_three_mul_sum_coprimeModThree_of_nine_dvd`,
  `tClassSum_eq_three_mul_sum_coprimeModThree`, `tClassSum_div_three_mem_range_intCast`,
  `exists_int_tClassSum_eq_three_mul`, `cClassSum_and_tClassSum_div_three_same_parity`.

## Source correspondence

- `main.tex` (`arXiv:2112.15438`): definitions of `C_x(α)` and
  `T_y(α)` (L721–723), `\label{Tn(q)IsIntegerForAll}` (L725), unlabelled coset lemma
  `x^m [x^3] = ⟨⟨±x⟩⟩` (L741), `\label{Sum3mequalRamanujan}` (L751),
  `\label{Tn(q)SumEqualTo3TimesSum}` (L799), `\label{3DividesTn(q)}` (L825), and
  `\label{3DividesTn(q)SameParity}` (L832). Note that `\label{Tn(q)SumEqualTo3TimesSum}` holds
  without requiring `¬ 3 ∣ m`.
-/

public section

namespace Papers.arxiv_2112_15438

open scoped BigOperators Pointwise

private lemma neg_addChar_apply {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (x : G) :
    (-ψ) x = ψ (-x) := by
  have h1 : ψ x * (-ψ) x = 1 := by
    calc ψ x * (-ψ) x = (ψ + -ψ) x := (AddChar.add_apply ψ (-ψ) x).symm
      _ = 1 := by rw [add_neg_cancel, AddChar.zero_apply]
  have h2 : ψ x * ψ (-x) = 1 := by
    rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)

private lemma pow_three_eq_one_cases_eisenstein {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = Complex.omegaThree ∨ z = Complex.omegaThree ^ 2 := by
  obtain ⟨i, hi3, hi⟩ := Complex.isPrimitiveRoot_omegaThree.eq_pow_of_pow_eq_one hz
  interval_cases i
  · exact Or.inl (by simpa using hi.symm)
  · exact Or.inr (Or.inl (by simpa using hi.symm))
  · exact Or.inr (Or.inr hi.symm)

private lemma omegaSix_eq_half_add :
    Complex.omegaSix = (1 / 2 : ℂ) + Complex.I * Real.sqrt 3 / 2 := by
  rw [Complex.omegaSix_def]; ring


section OpenAddCommGroup_1
open AddCommGroup

/-! ### 1. Cyclic and Oriented Class Sums `C_x(ψ)` and `T_x(ψ)` -/

section EisensteinClassSums

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The cyclic-class character sum `C_x(ψ) = ∑ s ∈ [x], ψ(s)`. -/
noncomputable def cClassSum (x : G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  exact ∑ s ∈ (cyclicClass x).toFinset, ψ s

/-- Definitional expansion of `cClassSum`. -/
lemma cClassSum_def (x : G) [Fintype (cyclicClass x)] (ψ : AddChar G ℂ) :
    cClassSum x ψ = ∑ s ∈ (cyclicClass x).toFinset, ψ s := by
  rw [cClassSum]
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

/-- `C_{-x}(ψ) = C_x(ψ)`. -/
@[simp] theorem cClassSum_neg (x : G) (ψ : AddChar G ℂ) : cClassSum (-x) ψ = cClassSum x ψ := by
  classical
  have _ : Fintype (cyclicClass (-x)) := Fintype.ofFinite _
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  rw [cClassSum_def, cClassSum_def]
  exact Finset.sum_congr (by ext s; simp [cyclicClass_neg]) fun _ _ ↦ rfl

/-- `C_x(-ψ) = C_x(ψ)`. -/
@[simp] theorem cClassSum_neg_char (x : G) (ψ : AddChar G ℂ) :
    cClassSum x (-ψ) = cClassSum x ψ := by
  classical
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  rw [cClassSum_def, cClassSum_def]
  refine Finset.sum_bij (fun s _ ↦ -s)
    (fun s hs ↦ by
      rw [Set.mem_toFinset, ← cyclicClass_neg]
      simpa [Set.mem_toFinset] using hs)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun s hs ↦ ⟨-s, by
      rw [Set.mem_toFinset, ← cyclicClass_neg]
      simpa [Set.mem_toFinset] using hs, neg_neg s⟩)
    (fun s _ ↦ neg_addChar_apply ψ s)

/-- Elements generating the same cyclic subgroup yield equal `cClassSum`. -/
theorem cClassSum_eq_of_sameCyclicSubgroup {x y : G} (hxy : sameCyclicSubgroup x y)
    (ψ : AddChar G ℂ) : cClassSum x ψ = cClassSum y ψ := by
  classical
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  have _ : Fintype (cyclicClass y) := Fintype.ofFinite _
  have hcls : cyclicClass x = cyclicClass y := cyclicClass_eq_iff.mpr hxy
  rw [cClassSum_def, cClassSum_def]
  exact Finset.sum_congr (by ext s; simp [hcls]) fun _ _ ↦ rfl

/-- `cClassSum x ψ` is a rational integer for every `x : G` and `ψ : AddChar G ℂ`. -/
theorem cClassSum_mem_range_intCast (x : G) (ψ : AddChar G ℂ) :
    ∃ k : ℤ, cClassSum x ψ = (k : ℂ) := by
  classical
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  rw [cClassSum_def]
  exact AddChar.sum_cyclicClass_eq_ramanujanSum x ψ

/-- `star (cClassSum x ψ) = cClassSum x ψ`. -/
@[simp] theorem star_cClassSum (x : G) (ψ : AddChar G ℂ) :
    star (cClassSum x ψ) = cClassSum x ψ := by
  obtain ⟨k, hk⟩ := cClassSum_mem_range_intCast x ψ
  rw [hk, star_intCast]

/-- `cClassSum x ψ` is real. -/
@[simp] theorem cClassSum_im_eq_zero (x : G) (ψ : AddChar G ℂ) : (cClassSum x ψ).im = 0 := by
  obtain ⟨k, hk⟩ := cClassSum_mem_range_intCast x ψ
  rw [hk, Complex.intCast_im]

/-- The oriented-class imaginary character sum `T_y(ψ) = ∑ s ∈ ⟨⟨y⟩⟩, i √3 (ψ(s) - ψ(-s))`. -/
noncomputable def tClassSum (y : G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  have _ : Fintype (orientedCyclicClass y) := Fintype.ofFinite _
  exact ∑ s ∈ (orientedCyclicClass y).toFinset, Complex.I * Real.sqrt 3 * (ψ s - ψ (-s))

/-- Definitional expansion of `tClassSum`. -/
lemma tClassSum_def (y : G) [Fintype (orientedCyclicClass y)] (ψ : AddChar G ℂ) :
    tClassSum y ψ =
      ∑ s ∈ (orientedCyclicClass y).toFinset, Complex.I * Real.sqrt 3 * (ψ s - ψ (-s)) := by
  rw [tClassSum]
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

/-- Outside `gammaThree G`, `orientedCyclicClass y = ∅`, so `tClassSum y ψ = 0`. -/
@[simp] theorem tClassSum_of_notMem_gammaThree {y : G} (hy : y ∉ gammaThree G)
    (ψ : AddChar G ℂ) : tClassSum y ψ = 0 := by
  classical
  have _ : Fintype (orientedCyclicClass y) := Fintype.ofFinite _
  have hemp : (orientedCyclicClass y).toFinset = ∅ := by
    ext z; simp [mem_orientedCyclicClass, orientedCyclicRel_iff, hy]
  rw [tClassSum_def, hemp, Finset.sum_empty]

/-- `T_{-y}(ψ) = -T_y(ψ)`. -/
@[simp] theorem tClassSum_neg (y : G) (ψ : AddChar G ℂ) : tClassSum (-y) ψ = -tClassSum y ψ := by
  classical
  have _ : Fintype (orientedCyclicClass (-y)) := Fintype.ofFinite _
  have _ : Fintype (orientedCyclicClass y) := Fintype.ofFinite _
  rw [tClassSum_def, tClassSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun s _ ↦ -s)
    (fun s hs ↦ by
      rw [Set.mem_toFinset] at hs ⊢
      rw [← neg_orientedCyclicClass, Set.mem_neg] at hs
      exact hs)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun s hs ↦ ⟨-s, by
      rw [Set.mem_toFinset] at hs ⊢
      rw [← neg_orientedCyclicClass, Set.mem_neg, neg_neg]
      exact hs, neg_neg s⟩)
    (fun s _ ↦ by rw [neg_neg]; ring)

/-- Elements in the same oriented cyclic class yield equal `tClassSum`. -/
theorem tClassSum_eq_of_orientedCyclicRel {x y : G} (hxy : orientedCyclicRel x y)
    (ψ : AddChar G ℂ) : tClassSum x ψ = tClassSum y ψ := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  have _ : Fintype (orientedCyclicClass y) := Fintype.ofFinite _
  have hcls : orientedCyclicClass x = orientedCyclicClass y :=
    (orientedCyclicClass_eq_iff (orientedCyclicRel_iff.mp hxy).1 y).mpr hxy
  rw [tClassSum_def, tClassSum_def]
  exact Finset.sum_congr (by ext s; simp [hcls]) fun _ _ ↦ rfl

/-- Fundamental identity `2 Z_x(ψ) = C_x(ψ) + T_x(ψ)` for `x ∈ gammaThree G`. -/
theorem two_mul_zClassSum_eq_cClassSum_add_tClassSum {x : G} (hx : x ∈ gammaThree G)
    (ψ : AddChar G ℂ) : 2 * zClassSum x ψ = cClassSum x ψ + tClassSum x ψ := by
  classical
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  have _ : Fintype (orientedCyclicClass (-x)) := Fintype.ofFinite _
  have hdisj : Disjoint (orientedCyclicClass x).toFinset (orientedCyclicClass (-x)).toFinset :=
    Finset.disjoint_coe.mp
      (by simpa only [Set.coe_toFinset] using disjoint_orientedCyclicClass_neg x)
  have hunion : (cyclicClass x).toFinset =
      (orientedCyclicClass x).toFinset ∪ (orientedCyclicClass (-x)).toFinset := by
    ext s
    simp only [Set.mem_toFinset, Finset.mem_union]
    rw [cyclicClass_eq_orientedCyclicClass_union_neg hx, Set.mem_union]
  have hneg_sum : ∑ s ∈ (orientedCyclicClass (-x)).toFinset, ψ s =
      ∑ s ∈ (orientedCyclicClass x).toFinset, ψ (-s) := by
    refine Finset.sum_bij (fun s _ ↦ -s)
      (fun s hs ↦ by
        rw [Set.mem_toFinset]
        rw [Set.mem_toFinset, ← neg_orientedCyclicClass, Set.mem_neg] at hs
        exact hs)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun s hs ↦ ⟨-s, by
        rw [Set.mem_toFinset, ← neg_orientedCyclicClass, Set.mem_neg, neg_neg]
        exact Set.mem_toFinset.mp hs, neg_neg s⟩)
      (fun s _ ↦ by rw [neg_neg])
  have hc : cClassSum x ψ = ∑ s ∈ (orientedCyclicClass x).toFinset, (ψ s + ψ (-s)) := by
    rw [cClassSum_def, hunion, Finset.sum_union hdisj, hneg_sum, ← Finset.sum_add_distrib]
  rw [zClassSum_def, hc, tClassSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Complex.omegaSix_pow_five, Complex.star_omegaSix, omegaSix_eq_half_add]
  ring

/-- Identity `Z_x(ψ) = C_x(ψ) / 2 + T_x(ψ) / 2` for `x ∈ gammaThree G`. -/
theorem zClassSum_eq_cClassSum_div_two_add_tClassSum_div_two {x : G} (hx : x ∈ gammaThree G)
    (ψ : AddChar G ℂ) : zClassSum x ψ = cClassSum x ψ / 2 + tClassSum x ψ / 2 := by
  linear_combination (two_mul_zClassSum_eq_cClassSum_add_tClassSum hx ψ) / 2

/-- For `x ∈ gammaThree G` and every `ψ : AddChar G ℂ`, `tClassSum x ψ` is a
rational integer. -/
theorem tClassSum_mem_range_intCast {x : G} (hx : x ∈ gammaThree G) (ψ : AddChar G ℂ) :
    ∃ k : ℤ, tClassSum x ψ = (k : ℂ) := by
  obtain ⟨z, hz⟩ := zClassSum_mem_range_intCast hx ψ
  obtain ⟨c, hc⟩ := cClassSum_mem_range_intCast x ψ
  refine ⟨2 * z - c, ?_⟩
  have h2 := two_mul_zClassSum_eq_cClassSum_add_tClassSum hx ψ
  push_cast
  linear_combination -h2 + 2 * hz - hc

end EisensteinClassSums

section CClassSumAdjEig

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `C_x(ψ)` equals the mixed adjacency character eigenvalue on `cyclicClass x`. -/
theorem cClassSum_eq_adjMixedCharEig (x : G) (ψ : AddChar G ℂ) :
    cClassSum x ψ = adjMixedCharEig G (cyclicClass x) ψ := by
  classical
  have _ : Fintype (cyclicClass x) := Fintype.ofFinite _
  rw [cClassSum_def, adjMixedCharEig_def]
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

end CClassSumAdjEig

/-! ### 2. Coset Decomposition and Divisibility by 3 for `T_x(ψ)` -/

section DivisibilityByThree

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma coprime_add_three_mul_of_coprime {m r : ℕ} (hm3 : ¬ 3 ∣ m) (hr : r.Coprime m) :
    (m + 3 * r).Coprime (3 * m) := by
  rw [Nat.coprime_mul_iff_right]
  refine ⟨?_, ?_⟩
  · have hmod3 : m % 3 ≠ 0 := fun h ↦ hm3 (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three, Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_left,
      ← Nat.gcd_rec, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3, hr⟩

private lemma addOrderOf_three_nsmul {x : G} {m : ℕ} (hord : addOrderOf x = 3 * m) :
    addOrderOf (3 • x) = m := by
  rw [addOrderOf_nsmul x, hord, Nat.gcd_eq_right (dvd_mul_right 3 m),
    Nat.mul_div_cancel_left m (by decide)]

private lemma totient_three_mul_of_not_three_dvd {m : ℕ} (hm3 : ¬ 3 ∣ m) :
    (3 * m).totient = 2 * m.totient := by
  have hcop : Nat.Coprime 3 m := Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr hm3
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]

private lemma image_add_cyclicClass_three_nsmul_aux {x : G} {m r : ℕ}
    (hord : addOrderOf x = 3 * m) (hm3 : ¬ 3 ∣ m) (hr : r = 1 ∨ r = 2)
    (hsub : (m • x + ·) '' cyclicClass (3 • x) ⊆
      {y : G | ∃ k ∈ Nat.coprimeModThree (3 * m) r, y = k • x}) :
    (m • x + ·) '' cyclicClass (3 • x) =
      {y : G | ∃ k ∈ Nat.coprimeModThree (3 * m) r, y = k • x} := by
  classical
  have _ : Fintype (cyclicClass (3 • x)) := Fintype.ofFinite _
  have hm0 : 0 < m := by have := addOrderOf_pos x; omega
  let LHS : Finset G := (cyclicClass (3 • x)).toFinset.image (m • x + ·)
  let RHS : Finset G := (Nat.coprimeModThree (3 * m) r).image (· • x)
  have hLHS_coe : (LHS : Set G) = (m • x + ·) '' cyclicClass (3 • x) := by simp [LHS]
  have hRHS_coe : (RHS : Set G) = {y : G | ∃ k ∈ Nat.coprimeModThree (3 * m) r, y = k • x} := by
    ext y; simp only [RHS, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨k, hk, hy.symm⟩, fun ⟨k, hk, hy⟩ ↦ ⟨k, hk, hy.symm⟩⟩
  have hsubF : LHS ⊆ RHS := by
    rw [← Finset.coe_subset, hLHS_coe, hRHS_coe]; exact hsub
  have hcard_LHS : LHS.card = m.totient := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h),
      card_toFinset_cyclicClass, addOrderOf_three_nsmul hord]
  have hcard_RHS : RHS.card = m.totient := by
    rw [Finset.card_image_of_injOn]
    · rcases hr with rfl | rfl
      · rw [Nat.card_coprimeModThree_one (by omega) (dvd_mul_right 3 m),
          totient_three_mul_of_not_three_dvd hm3, Nat.mul_div_cancel_left _ (by decide)]
      · rw [Nat.card_coprimeModThree_two (by omega) (dvd_mul_right 3 m),
          totient_three_mul_of_not_three_dvd hm3, Nat.mul_div_cancel_left _ (by decide)]
    · intro a ha b hb hab
      have ha' := Nat.mem_coprimeModThree.mp (Finset.mem_coe.mp ha)
      have hb' := Nat.mem_coprimeModThree.mp (Finset.mem_coe.mp hb)
      exact nsmul_injOn_Icc_addOrderOf x
        (Set.mem_Icc.mpr ⟨ha'.1, hord ▸ ha'.2.1.le⟩)
        (Set.mem_Icc.mpr ⟨hb'.1, hord ▸ hb'.2.1.le⟩) hab
  have heq : LHS = RHS := Finset.eq_of_subset_of_card_le hsubF (by omega)
  rw [← hLHS_coe, ← hRHS_coe, heq]

/-- Coset translation formula: if `addOrderOf x = 3 * m` with `¬ 3 ∣ m`, then
`(m • x + ·) '' [3 • x] = ⟨⟨x⟩⟩` when `m % 3 = 1`, and `⟨⟨-x⟩⟩` when `m % 3 = 2`. -/
theorem image_add_cyclicClass_three_nsmul {x : G} {m : ℕ} (hord : addOrderOf x = 3 * m)
    (hm3 : ¬ 3 ∣ m) :
    (m • x + ·) '' cyclicClass (3 • x) =
      if m % 3 = 1 then orientedCyclicClass x else orientedCyclicClass (-x) := by
  have hx : x ∈ gammaThree G := mem_gammaThree.mpr (hord ▸ dvd_mul_right 3 m)
  have hm0 : 0 < m := by have := addOrderOf_pos x; omega
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
    have := Nat.dvd_iff_mod_eq_zero.not.mp hm3; omega
  have hsub_aux : ∀ r : ℕ, m % 3 = r →
      (m • x + ·) '' cyclicClass (3 • x) ⊆
        {y : G | ∃ k ∈ Nat.coprimeModThree (3 * m) r, y = k • x} := by
    rintro r rfl _ ⟨y, hy, rfl⟩
    rw [mem_cyclicClass_iff_exists_mem_filter_coprime, addOrderOf_three_nsmul hord] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hj_cop : j.Coprime m := (Finset.mem_filter.mp hj).2
    have hcop : (m + 3 * j).Coprime (3 * m) := coprime_add_three_mul_of_coprime hm3 hj_cop
    let k := (m + 3 * j) % (3 * m)
    have hk_cop : k.Coprime (3 * m) := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop.gcd_eq_one
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0, Nat.coprime_zero_left] at hk_cop
      have : 3 ≤ 3 * m := by omega
      omega
    have hk_mod : k % 3 = m % 3 := by
      have hdiv := Nat.div_add_mod (m + 3 * j) (3 * m)
      change (3 * m) * ((m + 3 * j) / (3 * m)) + k = m + 3 * j at hdiv
      have hdiv' : 3 * (m * ((m + 3 * j) / (3 * m))) + k = 3 * j + m := by linarith
      have h3m := congrArg (· % 3) hdiv'
      rw [Nat.mul_add_mod, Nat.mul_add_mod] at h3m
      exact h3m
    refine ⟨k, Nat.mem_coprimeModThree.mpr ⟨hk_pos, Nat.mod_lt _ (by omega), hk_cop, hk_mod⟩, ?_⟩
    change m • x + j • 3 • x = k • x
    rw [smul_smul, ← add_nsmul, mul_comm j 3, ← mod_addOrderOf_nsmul x (m + 3 * j), hord]
  rcases hmod with hm1 | hm2
  · simp only [hm1, ↓reduceIte, orientedCyclicClass_eq_setOf_coprimeModThree_one hx, hord]
    exact image_add_cyclicClass_three_nsmul_aux hord hm3 (Or.inl rfl) (hsub_aux 1 hm1)
  · have hne : m % 3 ≠ 1 := by omega
    simp only [hne, ↓reduceIte, orientedCyclicClass_neg_eq_setOf_coprimeModThree_two hx, hord]
    exact image_add_cyclicClass_three_nsmul_aux hord hm3 (Or.inr rfl) (hsub_aux 2 hm2)

/-- Specialization of `image_add_cyclicClass_three_nsmul` when `m % 3 = 1`. -/
theorem image_add_cyclicClass_three_nsmul_of_mod_one {x : G} {m : ℕ}
    (hord : addOrderOf x = 3 * m) (hm1 : m % 3 = 1) :
    (m • x + ·) '' cyclicClass (3 • x) = orientedCyclicClass x := by
  have hm3 : ¬ 3 ∣ m := Nat.dvd_iff_mod_eq_zero.not.mpr (by omega)
  simpa [hm1] using image_add_cyclicClass_three_nsmul hord hm3

/-- Specialization of `image_add_cyclicClass_three_nsmul` when `m % 3 = 2`. -/
theorem image_add_cyclicClass_three_nsmul_of_mod_two {x : G} {m : ℕ}
    (hord : addOrderOf x = 3 * m) (hm2 : m % 3 = 2) :
    (m • x + ·) '' cyclicClass (3 • x) = orientedCyclicClass (-x) := by
  have hm3 : ¬ 3 ∣ m := Nat.dvd_iff_mod_eq_zero.not.mpr (by omega)
  have hne : m % 3 ≠ 1 := by omega
  simpa [hne] using image_add_cyclicClass_three_nsmul hord hm3

private lemma sum_image_add_cyclicClass_three_nsmul {x : G} {m : ℕ}
    (hord : addOrderOf x = 3 * m) (hm3 : ¬ 3 ∣ m) (ψ : AddChar G ℂ) :
    tClassSum x ψ =
      (if m % 3 = 1 then (1 : ℂ) else -1) *
        (-2 * Real.sqrt 3 * (ψ (m • x)).im * cClassSum (3 • x) ψ) := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  have _ : Fintype (orientedCyclicClass (-x)) := Fintype.ofFinite _
  have _ : Fintype (cyclicClass (3 • x)) := Fintype.ofFinite _
  have him := (image_add_cyclicClass_three_nsmul hord hm3).symm
  have hsgn : tClassSum x ψ =
      (if m % 3 = 1 then (1 : ℂ) else -1) *
        ∑ s ∈ ((cyclicClass (3 • x)).toFinset.image (m • x + ·)),
          Complex.I * Real.sqrt 3 * (ψ s - ψ (-s)) := by
    by_cases hm1 : m % 3 = 1
    · simp only [hm1, ↓reduceIte] at him ⊢
      rw [one_mul, tClassSum_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp only [Set.mem_toFinset, Finset.mem_image]
      rw [him]; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩
    · simp only [hm1, ↓reduceIte] at him ⊢
      rw [show tClassSum x ψ = -tClassSum (-x) ψ by rw [tClassSum_neg, neg_neg], tClassSum_def]
      have hcongr : ∑ s ∈ (orientedCyclicClass (-x)).toFinset,
          Complex.I * Real.sqrt 3 * (ψ s - ψ (-s)) =
          ∑ s ∈ ((cyclicClass (3 • x)).toFinset.image (m • x + ·)),
            Complex.I * Real.sqrt 3 * (ψ s - ψ (-s)) := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext s; simp only [Set.mem_toFinset, Finset.mem_image]
        rw [him]; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩
      rw [hcongr]; ring
  rw [hsgn, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
  have hsplit : ∑ y ∈ (cyclicClass (3 • x)).toFinset,
      Complex.I * Real.sqrt 3 * (ψ (m • x + y) - ψ (-(m • x + y))) =
      Complex.I * Real.sqrt 3 *
        (ψ (m • x) * ∑ y ∈ (cyclicClass (3 • x)).toFinset, ψ y -
          ψ (-(m • x)) * ∑ y ∈ (cyclicClass (3 • x)).toFinset, ψ (-y)) := by
    simp_rw [neg_add, ψ.map_add_eq_mul]
    have h1 : ∀ y : G, Complex.I * Real.sqrt 3 * (ψ (m • x) * ψ y - ψ (-(m • x)) * ψ (-y)) =
        Complex.I * Real.sqrt 3 * (ψ (m • x) * ψ y) -
          Complex.I * Real.sqrt 3 * (ψ (-(m • x)) * ψ (-y)) := fun y ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hneg_sum : ∑ y ∈ (cyclicClass (3 • x)).toFinset, ψ (-y) =
      ∑ y ∈ (cyclicClass (3 • x)).toFinset, ψ y := by
    refine Finset.sum_bij (fun y _ ↦ -y)
      (fun y hy ↦ by
        rw [Set.mem_toFinset, ← cyclicClass_neg]; simpa [Set.mem_toFinset] using hy)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun y hy ↦ ⟨-y, by
        rw [Set.mem_toFinset, ← cyclicClass_neg]; simpa [Set.mem_toFinset] using hy, neg_neg y⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, hneg_sum, ← cClassSum_def (3 • x) ψ, ψ.map_neg_eq_conj]
  have hsub : ψ (m • x) * cClassSum (3 • x) ψ -
      (starRingEnd ℂ) (ψ (m • x)) * cClassSum (3 • x) ψ =
      (2 * (ψ (m • x)).im * Complex.I) * cClassSum (3 • x) ψ := by
    rw [← sub_mul, Complex.sub_conj]; push_cast; ring
  rw [hsub]
  have hsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (if m % 3 = 1 then (1 : ℂ) else -1) *
        (Complex.I * Real.sqrt 3 * ((2 * (ψ (m • x)).im * Complex.I) * cClassSum (3 • x) ψ))
      = (if m % 3 = 1 then (1 : ℂ) else -1) *
          (2 * Real.sqrt 3 * (ψ (m • x)).im * (Complex.I * Complex.I) * cClassSum (3 • x) ψ) := by
          ring
    _ = (if m % 3 = 1 then (1 : ℂ) else -1) *
          (-2 * Real.sqrt 3 * (ψ (m • x)).im * cClassSum (3 • x) ψ) := by
          rw [hsq]; ring

/-- Exact signed Ramanujan-sum formula: when `addOrderOf x = 3 * m` with `¬ 3 ∣ m`, `T_x(ψ)`
equals `0` if `ψ (m • x) = 1`, `-(3 * C_{3 • x}(ψ))` when `m % 3 = 1 ↔ ψ (m • x) = ω₃`, and
`3 * C_{3 • x}(ψ)` otherwise. -/
theorem tClassSum_eq_ite_three_mul_cClassSum {x : G} {m : ℕ} (hord : addOrderOf x = 3 * m)
    (hm3 : ¬ 3 ∣ m) (ψ : AddChar G ℂ) :
    tClassSum x ψ =
      if ψ (m • x) = 1 then 0
      else if (m % 3 = 1 ↔ ψ (m • x) = Complex.omegaThree) then -(3 * cClassSum (3 • x) ψ)
      else 3 * cClassSum (3 • x) ψ := by
  have hpow : (ψ (m • x)) ^ 3 = 1 := by
    rw [← ψ.map_nsmul_eq_pow, ← mul_nsmul', ← hord, addOrderOf_nsmul_eq_zero, ψ.map_zero_eq_one]
  have hcalc := sum_image_add_cyclicClass_three_nsmul hord hm3 ψ
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
    have := Nat.dvd_iff_mod_eq_zero.not.mp hm3; omega
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hω_ne1 : Complex.omegaThree ≠ 1 := by
    intro h; have := congrArg Complex.im h
    simp only [Complex.omegaThree_im, Complex.one_im] at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hω2_im : (Complex.omegaThree ^ 2).im = -(Real.sqrt 3 / 2) := by
    rw [Complex.omegaThree_sq_eq_star, Complex.star_omegaThree]; simp; ring
  have hω2_ne1 : Complex.omegaThree ^ 2 ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [hω2_im, Complex.one_im] at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hω2_ne_ω : Complex.omegaThree ^ 2 ≠ Complex.omegaThree := by
    intro h; have := congrArg Complex.im h; rw [hω2_im, Complex.omegaThree_im] at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  rcases pow_three_eq_one_cases_eisenstein hpow with h1 | hω | hω2
  · simp only [h1, ↓reduceIte, hcalc, Complex.one_im]; norm_num
  · simp only [hω, hω_ne1, ↓reduceIte, hcalc, Complex.omegaThree_im]
    rcases hmod with hm1 | hm2
    · simp only [hm1, ↓reduceIte]
      calc (1 : ℂ) * (-2 * ↑(Real.sqrt 3) * ↑(Real.sqrt 3 / 2) * cClassSum (3 • x) ψ)
          = -(↑(Real.sqrt 3 * Real.sqrt 3)) * cClassSum (3 • x) ψ := by push_cast; ring
        _ = -(3 * cClassSum (3 • x) ψ) := by rw [hsq]; norm_num
    · have hne1 : m % 3 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte]
      calc (-1 : ℂ) * (-2 * ↑(Real.sqrt 3) * ↑(Real.sqrt 3 / 2) * cClassSum (3 • x) ψ)
          = (↑(Real.sqrt 3 * Real.sqrt 3)) * cClassSum (3 • x) ψ := by push_cast; ring
        _ = 3 * cClassSum (3 • x) ψ := by rw [hsq]; norm_num
  · simp only [hω2, hω2_ne1, hω2_ne_ω, ↓reduceIte, hcalc, hω2_im]
    rcases hmod with hm1 | hm2
    · simp only [hm1, ↓reduceIte]
      calc (1 : ℂ) * (-2 * ↑(Real.sqrt 3) * ↑(-(Real.sqrt 3 / 2)) * cClassSum (3 • x) ψ)
          = (↑(Real.sqrt 3 * Real.sqrt 3)) * cClassSum (3 • x) ψ := by push_cast; ring
        _ = 3 * cClassSum (3 • x) ψ := by rw [hsq]; norm_num
    · have hne1 : m % 3 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte]
      calc (-1 : ℂ) * (-2 * ↑(Real.sqrt 3) * ↑(-(Real.sqrt 3 / 2)) * cClassSum (3 • x) ψ)
          = -(↑(Real.sqrt 3 * Real.sqrt 3)) * cClassSum (3 • x) ψ := by push_cast; ring
        _ = -(3 * cClassSum (3 • x) ψ) := by rw [hsq]; norm_num

/-- When `addOrderOf x = 3 * m` with `¬ 3 ∣ m`, `T_x(ψ)` equals `0` if `ψ (m • x) = 1` and
`± 3 C_{3 • x}(ψ)` otherwise. -/
theorem tClassSum_eq_zero_or_pm_three_mul_cClassSum {x : G} {m : ℕ} (hord : addOrderOf x = 3 * m)
    (hm3 : ¬ 3 ∣ m) (ψ : AddChar G ℂ) :
    (ψ (m • x) = 1 → tClassSum x ψ = 0) ∧
    (ψ (m • x) ≠ 1 →
      tClassSum x ψ = 3 * cClassSum (3 • x) ψ ∨ tClassSum x ψ = -(3 * cClassSum (3 • x) ψ)) := by
  have heq := tClassSum_eq_ite_three_mul_cClassSum hord hm3 ψ
  refine ⟨fun h1 ↦ by simp only [h1, ↓reduceIte] at heq; exact heq, fun hne ↦ ?_⟩
  simp only [hne, ↓reduceIte] at heq
  split_ifs at heq
  · exact Or.inr heq
  · exact Or.inl heq

/-- When `9 ∣ addOrderOf x`, `T_x(ψ)` vanishes unless `ψ ((addOrderOf x / 3) • x) = 1`, in which
case it equals `3` times the reduced `i √3` sum over `Nat.coprimeModThree (addOrderOf x / 3) 1`. -/
theorem tClassSum_eq_three_mul_sum_coprimeModThree_of_nine_dvd {x : G} (hx9 : 9 ∣ addOrderOf x)
    (ψ : AddChar G ℂ) :
    tClassSum x ψ =
      if ψ ((addOrderOf x / 3) • x) = 1 then
        3 * (Complex.I * Real.sqrt 3 *
          ∑ r ∈ Nat.coprimeModThree (addOrderOf x / 3) 1, (ψ (r • x) - ψ (-(r • x))))
      else 0 := by
  classical
  have _ : Fintype (orientedCyclicClass x) := Fintype.ofFinite _
  let k := addOrderOf x
  have hk0 : 0 < k := addOrderOf_pos x
  have hk3 : 3 ∣ k := (by decide : 3 ∣ 9).trans hx9
  have hx3 : x ∈ gammaThree G := mem_gammaThree.mpr hk3
  have hto : (orientedCyclicClass x).toFinset = (Nat.coprimeModThree k 1).image (· • x) := by
    ext y; simp only [Set.mem_toFinset, Finset.mem_image,
      orientedCyclicClass_eq_setOf_coprimeModThree_one hx3, Set.mem_ofPred_eq]
    exact ⟨fun ⟨r, hr, hy⟩ ↦ ⟨r, hr, hy.symm⟩, fun ⟨r, hr, hy⟩ ↦ ⟨r, hr, hy.symm⟩⟩
  have hinj : Set.InjOn (· • x) (Nat.coprimeModThree k 1 : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' := Nat.mem_coprimeModThree.mp (Finset.mem_coe.mp ha)
    have hb' := Nat.mem_coprimeModThree.mp (Finset.mem_coe.mp hb)
    exact nsmul_injOn_Icc_addOrderOf x
      (Set.mem_Icc.mpr ⟨ha'.1, ha'.2.1.le⟩) (Set.mem_Icc.mpr ⟨hb'.1, hb'.2.1.le⟩) hab
  have hsum_t : tClassSum x ψ = Complex.I * Real.sqrt 3 *
      ∑ r ∈ Nat.coprimeModThree k 1, (ψ (r • x) - ψ (-(r • x))) := by
    rw [tClassSum_def, hto, Finset.sum_image hinj, ← Finset.mul_sum]
  have hsplit := Nat.sum_coprimeModThree_of_nine_dvd hk0 hx9 1 (fun r ↦ ψ (r • x) - ψ (-(r • x)))
  let z : ℂ := ψ ((k / 3) • x)
  have hz3 : z ^ 3 = 1 := by
    dsimp [z]; rw [← ψ.map_nsmul_eq_pow, ← mul_nsmul', Nat.mul_div_cancel' hk3,
      addOrderOf_nsmul_eq_zero, ψ.map_zero_eq_one]
  have h3d : k / 3 + 2 * (k / 3) = k := by
    have := Nat.mul_div_cancel' hk3; omega
  have h2d : (2 * (k / 3)) • x = (k / 3) • x + (k / 3) • x := by
    rw [← add_nsmul, two_mul]
  have hψ2 : ψ ((2 * (k / 3)) • x) = z ^ 2 := by
    rw [h2d, ψ.map_add_eq_mul]; dsimp [z]; ring
  have hshift1 : ∀ r : ℕ, ψ ((r + k / 3) • x) - ψ (-((r + k / 3) • x)) =
      z * ψ (r • x) - z ^ 2 * ψ (-(r • x)) := fun r ↦ by
    have hpos : ψ ((r + k / 3) • x) = z * ψ (r • x) := by
      rw [add_nsmul, ψ.map_add_eq_mul]; dsimp [z]; ring
    have hneg : ψ (-((r + k / 3) • x)) = z ^ 2 * ψ (-(r • x)) := by
      have hneg_eq : -((k / 3) • x) = (2 * (k / 3)) • x := neg_eq_of_add_eq_zero_right <| by
        rw [← add_nsmul, h3d, addOrderOf_nsmul_eq_zero]
      rw [add_nsmul, neg_add, ψ.map_add_eq_mul, hneg_eq, hψ2]; ring
    rw [hpos, hneg]
  have hshift2 : ∀ r : ℕ, ψ ((r + 2 * (k / 3)) • x) - ψ (-((r + 2 * (k / 3)) • x)) =
      z ^ 2 * ψ (r • x) - z * ψ (-(r • x)) := fun r ↦ by
    have hpos : ψ ((r + 2 * (k / 3)) • x) = z ^ 2 * ψ (r • x) := by
      rw [add_nsmul, ψ.map_add_eq_mul, hψ2]; ring
    have hneg : ψ (-((r + 2 * (k / 3)) • x)) = z * ψ (-(r • x)) := by
      have hneg_eq : -((2 * (k / 3)) • x) = (k / 3) • x := neg_eq_of_add_eq_zero_right <| by
        rw [← add_nsmul, add_comm (2 * (k / 3)), h3d, addOrderOf_nsmul_eq_zero]
      rw [add_nsmul, neg_add, ψ.map_add_eq_mul, hneg_eq]; dsimp [z]; ring
    rw [hpos, hneg]
  have hsum_eq : ∑ r ∈ Nat.coprimeModThree k 1, (ψ (r • x) - ψ (-(r • x))) =
      (1 + z + z ^ 2) * ∑ r ∈ Nat.coprimeModThree (k / 3) 1, (ψ (r • x) - ψ (-(r • x))) := by
    rw [hsplit, Finset.sum_congr rfl (fun r _ ↦ hshift1 r),
      Finset.sum_congr rfl (fun r _ ↦ hshift2 r), Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum_t, hsum_eq]
  change Complex.I * Real.sqrt 3 * ((1 + z + z ^ 2) * _) = if z = 1 then _ else _
  by_cases hz1 : z = 1
  · simp only [hz1, ↓reduceIte]; ring
  · simp only [hz1, ↓reduceIte]
    have hfac : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination hz3
    have hzero : 1 + z + z ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz1)
    rw [hzero]; ring

/-- When `addOrderOf x = 3 ^ t * m` with `2 ≤ t`, `T_x(ψ)` equals
`3 i √3 ∑_{r ∈ G_{3^(t-1) m, 3}^1(1)} (ψ(r • x) - ψ(-(r • x)))` if
`ψ ((addOrderOf x / 3) • x) = 1`, and `0` otherwise. -/
theorem tClassSum_eq_three_mul_sum_coprimeModThree {x : G} {t m : ℕ} (ht : 2 ≤ t)
    (hord : addOrderOf x = 3 ^ t * m) (ψ : AddChar G ℂ) :
    tClassSum x ψ =
      if ψ ((addOrderOf x / 3) • x) = 1 then
        3 * (Complex.I * Real.sqrt 3 *
          ∑ r ∈ Nat.coprimeModThree (3 ^ (t - 1) * m) 1, (ψ (r • x) - ψ (-(r • x))))
      else 0 := by
  have hx9 : 9 ∣ addOrderOf x := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' ht
    rw [hord, hu, pow_add, show (3 ^ 2 : ℕ) = 9 by decide]
    exact ⟨3 ^ u * m, by ring⟩
  have hdiv : addOrderOf x / 3 = 3 ^ (t - 1) * m := by
    conv_lhs => rw [hord, show t = t - 1 + 1 by omega, pow_succ', mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [tClassSum_eq_three_mul_sum_coprimeModThree_of_nine_dvd hx9 ψ, hdiv]

/-- For every `x ∈ gammaThree G` and `ψ : AddChar G ℂ`, `tClassSum x ψ / 3` is a rational
integer. -/
theorem tClassSum_div_three_mem_range_intCast {x : G} (hx : x ∈ gammaThree G) (ψ : AddChar G ℂ) :
    ∃ k : ℤ, tClassSum x ψ / 3 = (k : ℂ) := by
  let k := addOrderOf x
  have hk0 : 0 < k := addOrderOf_pos x
  by_cases hx9 : 9 ∣ k
  · have hformula := tClassSum_eq_three_mul_sum_coprimeModThree_of_nine_dvd hx9 ψ
    by_cases h1 : ψ ((k / 3) • x) = 1
    · simp only [show ψ ((addOrderOf x / 3) • x) = 1 from h1, ↓reduceIte] at hformula
      let w : ℂ := Complex.I * Real.sqrt 3 *
        ∑ r ∈ Nat.coprimeModThree (k / 3) 1, (ψ (r • x) - ψ (-(r • x)))
      have hw_eq : tClassSum x ψ / 3 = w := by
        change tClassSum x ψ = 3 * w at hformula
        rw [hformula]; ring
      have hw_rat : w ∈ Set.range (Rat.cast : ℚ → ℂ) := by
        obtain ⟨z, hz⟩ := tClassSum_mem_range_intCast hx ψ
        refine ⟨(z : ℚ) / 3, ?_⟩
        rw [← hw_eq, hz]; push_cast; ring
      have hw_int : IsIntegral ℤ w := by
        refine Complex.isIntegral_I_mul_sqrt_three.mul (IsIntegral.sum _ fun r _ ↦ ?_)
        have hpow1 : (ψ (r • x)) ^ k = 1 := by
          rw [← ψ.map_nsmul_eq_pow, ← mul_nsmul', mul_comm k r, mul_nsmul',
            addOrderOf_nsmul_eq_zero, smul_zero, ψ.map_zero_eq_one]
        have hpow2 : (ψ (-(r • x))) ^ k = 1 := by
          rw [← ψ.map_nsmul_eq_pow, smul_neg, ← mul_nsmul', mul_comm k r, mul_nsmul',
            addOrderOf_nsmul_eq_zero, smul_zero, neg_zero, ψ.map_zero_eq_one]
        exact (IsIntegral.of_pow hk0 (hpow1.symm ▸ isIntegral_one)).sub
          (IsIntegral.of_pow hk0 (hpow2.symm ▸ isIntegral_one))
      rw [hw_eq]
      obtain ⟨z, hz⟩ := Complex.isIntegral_and_mem_range_ratCast_iff.mp ⟨hw_int, hw_rat⟩
      exact ⟨z, hz.symm⟩
    · simp only [show ψ ((addOrderOf x / 3) • x) ≠ 1 from h1, ↓reduceIte] at hformula
      exact ⟨0, by rw [hformula, zero_div, Int.cast_zero]⟩
  · obtain ⟨m, hm⟩ := mem_gammaThree.mp hx
    have hm3 : ¬ 3 ∣ m := fun hd ↦ hx9
      (show 9 ∣ k by rw [show k = 3 * m from hm]; exact mul_dvd_mul_left 3 hd)
    have hpm := tClassSum_eq_zero_or_pm_three_mul_cClassSum hm hm3 ψ
    by_cases h1 : ψ (m • x) = 1
    · exact ⟨0, by rw [hpm.1 h1, zero_div, Int.cast_zero]⟩
    · obtain ⟨c, hc⟩ := cClassSum_mem_range_intCast (3 • x) ψ
      rcases hpm.2 h1 with hpos | hneg
      · exact ⟨c, by rw [hpos, hc]; ring⟩
      · exact ⟨-c, by rw [hneg, hc]; push_cast; ring⟩

/-- For every `x ∈ gammaThree G` and `ψ : AddChar G ℂ`, `tClassSum x ψ = 3 * k` for some
`k : ℤ`. -/
theorem exists_int_tClassSum_eq_three_mul {x : G} (hx : x ∈ gammaThree G) (ψ : AddChar G ℂ) :
    ∃ k : ℤ, tClassSum x ψ = 3 * (k : ℂ) := by
  obtain ⟨k, hk⟩ := tClassSum_div_three_mem_range_intCast hx ψ
  exact ⟨k, by linear_combination 3 * hk⟩

/-- For every `x ∈ gammaThree G` and `ψ : AddChar G ℂ`, `cClassSum x ψ` and `tClassSum x ψ / 3`
are integers of the same parity. -/
theorem cClassSum_and_tClassSum_div_three_same_parity {x : G} (hx : x ∈ gammaThree G)
    (ψ : AddChar G ℂ) :
    ∃ c t : ℤ, cClassSum x ψ = (c : ℂ) ∧ tClassSum x ψ / 3 = (t : ℂ) ∧ Even (c - t) := by
  obtain ⟨c, hc⟩ := cClassSum_mem_range_intCast x ψ
  obtain ⟨t, ht⟩ := tClassSum_div_three_mem_range_intCast hx ψ
  obtain ⟨z, hz⟩ := zClassSum_mem_range_intCast hx ψ
  have h2z := two_mul_zClassSum_eq_cClassSum_add_tClassSum hx ψ
  have ht3 : tClassSum x ψ = 3 * (t : ℂ) := by linear_combination 3 * ht
  rw [hz, hc, ht3] at h2z
  have hZ : (2 * z : ℤ) = c + 3 * t := by exact_mod_cast h2z
  exact ⟨c, t, hc, ht, ⟨z - 2 * t, by omega⟩⟩

end DivisibilityByThree
end OpenAddCommGroup_1

end Papers.arxiv_2112_15438
