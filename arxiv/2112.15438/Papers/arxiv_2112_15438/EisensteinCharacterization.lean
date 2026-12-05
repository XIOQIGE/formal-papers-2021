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

public import Papers.arxiv_2112_15438.ClassDivisibility
public import Papers.arxiv_2112_15438.HSCharacterization

/-!
# Characterization of Eisenstein Integral Mixed Cayley Graphs over Abelian Groups

Formalizes the second half of Section 5 (`main.tex` L839–893) of Monu Kadyan and Bikash
Bhattacharjya, *HS-integral and Eisenstein integral mixed Cayley graphs over abelian groups*
(`arXiv:2112.15438`), proving under standard Lean axioms that a finite abelian mixed Cayley graph
is Eisenstein integral if and only if it is HS-integral.

## Main declarations

- **Symmetric and skew-Eisenstein character sums (L839–844)**: `symmCharSum`,
  `skewEisensteinCharSum`, `skewEisensteinCharSum_sub_neg`, `two_mul_skewEisensteinCharSum_eq`,
  `adjMixedCharEig_eq_symmCharSum_add_skewEisensteinCharSum_add_omegaThree`.
- **Eisenstein integrality characterizations (`\label{CharaEisensteinIntegral}`,
  `\label{CharaEisensteinIntegral1}`, `\label{MinCharacEisensteinInteg}`)**:
  `isEisensteinIntegral_addCayley_iff_symmCharSum_add_skew_int`,
  `isEisensteinIntegral_addCayley_iff_two_mul_same_parity`,
  `isEisensteinIntegral_addCayley_iff_symmCharSum_and_skew_int`,
  `isEisensteinIntegral_addCayley_iff_isHSIntegral`,
  `isEisensteinIntegral_addCayley_iff_mem_algebras`,
  `isEisensteinIntegral_cayley_iff_isHSIntegral`.
- **Section 5 explicit `ℤ₃ × ℤ₃` example (L885–892)**:
  `mixedCayley_zmod_three_sq_eisenstein_ex`.

## Source correspondence

- `main.tex` (`arXiv:2112.15438`): definitions of `f_α(S)` and
  `g_α(S)` and decomposition of `∑_{s ∈ S} ψ_α(s)` (L839–844),
  `\label{CharaEisensteinIntegral}` (L846), `\label{CharaEisensteinIntegral1}` (L857),
  `\label{MinCharacEisensteinInteg}` (L864), and Section 5 `ℤ₃ × ℤ₃` example (L885–892). Note that
  `\label{CharaEisensteinIntegral}`, `\label{CharaEisensteinIntegral1}`, and
  `\label{MinCharacEisensteinInteg}` hold unconditionally on `Digraph.addCayley Γ S` without
  restricting `(0 : Γ) ∉ S`.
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


private lemma eisensteinWeight_add_star (ω : ℂ) (hω : ω = 1 / 2 - Complex.I * Real.sqrt 3 / 6) :
    ω + star ω = 1 := by
  subst hω; apply Complex.ext
  · simp; norm_num
  · simp; ring

private lemma eisensteinWeight_sub_star (ω : ℂ) (hω : ω = 1 / 2 - Complex.I * Real.sqrt 3 / 6) :
    ω - star ω = -(Complex.I * Real.sqrt 3 / 3) := by
  subst hω; apply Complex.ext
  · simp
  · simp; ring

private lemma eisensteinWeight_add_omegaThree_mul_sub (ω : ℂ)
    (hω : ω = 1 / 2 - Complex.I * Real.sqrt 3 / 6) :
    ω + Complex.omegaThree * (ω - star ω) = 1 := by
  rw [eisensteinWeight_sub_star ω hω, hω, Complex.omegaThree_def]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp; linarith
  · simp; ring

private lemma eisensteinWeight_star_add_omegaThree_mul_sub (ω : ℂ)
    (hω : ω = 1 / 2 - Complex.I * Real.sqrt 3 / 6) :
    star ω + Complex.omegaThree * (star ω - ω) = 0 := by
  have h1 := eisensteinWeight_add_omegaThree_mul_sub ω hω
  have h2 := eisensteinWeight_add_star ω hω
  linear_combination h2 - h1


section OpenAddCommGroup_1
open AddCommGroup
/-! ### 3. Symmetric/Skew-Eisenstein Decomposition and Characterization of Eisenstein Integrality -/

private lemma sdiff_skewPart_neg_mem {G : Type*} [AddCommGroup G] {S : Set G} {s : G}
    (hs : s ∈ S \ skewPart S) : -s ∈ S \ skewPart S := by
  simp only [Set.mem_sdiff, mem_skewPart, neg_neg, not_and, not_not] at hs ⊢
  exact ⟨hs.2 hs.1, fun _ ↦ hs.1⟩

section EisensteinDecomposition

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The symmetric-part character sum `f_ψ(S) = ∑ s ∈ S \ skewPart S, ψ(s)`. -/
noncomputable def symmCharSum (S : Set G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  have _ : Fintype ↑(S \ skewPart S) := Fintype.ofFinite _
  exact ∑ s ∈ (S \ skewPart S).toFinset, ψ s

/-- Definitional expansion of `symmCharSum`. -/
lemma symmCharSum_def (S : Set G) [Fintype ↑(S \ skewPart S)] (ψ : AddChar G ℂ) :
    symmCharSum S ψ = ∑ s ∈ (S \ skewPart S).toFinset, ψ s := by
  rw [symmCharSum]
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

/-- The skew-part Eisenstein character sum
`g_ψ(S) = ∑ s ∈ skewPart S, (ω ψ(s) + star ω ψ(-s))` where `ω = 1/2 - i √3 / 6`. -/
noncomputable def skewEisensteinCharSum (S : Set G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  have _ : Fintype (skewPart S) := Fintype.ofFinite _
  let ω : ℂ := 1 / 2 - Complex.I * Real.sqrt 3 / 6
  exact ∑ s ∈ (skewPart S).toFinset, (ω * ψ s + star ω * ψ (-s))

/-- Definitional expansion of `skewEisensteinCharSum`. -/
lemma skewEisensteinCharSum_def (S : Set G) [Fintype (skewPart S)] (ψ : AddChar G ℂ) :
    skewEisensteinCharSum S ψ =
      ∑ s ∈ (skewPart S).toFinset,
        ((1 / 2 - Complex.I * Real.sqrt 3 / 6) * ψ s +
          star (1 / 2 - Complex.I * Real.sqrt 3 / 6) * ψ (-s)) := by
  rw [skewEisensteinCharSum]
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

/-- Symmetry `f_{-ψ}(S) = f_ψ(S)` for `symmCharSum`. -/
@[simp] theorem symmCharSum_neg_char (S : Set G) (ψ : AddChar G ℂ) :
    symmCharSum S (-ψ) = symmCharSum S ψ := by
  classical
  have _ : Fintype ↑(S \ skewPart S) := Fintype.ofFinite _
  rw [symmCharSum_def, symmCharSum_def]
  refine Finset.sum_bij (fun s _ ↦ -s)
    (fun s hs ↦ Set.mem_toFinset.mpr (sdiff_skewPart_neg_mem (Set.mem_toFinset.mp hs)))
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun s hs ↦ ⟨-s, Set.mem_toFinset.mpr (sdiff_skewPart_neg_mem (Set.mem_toFinset.mp hs)),
      neg_neg s⟩)
    (fun s _ ↦ neg_addChar_apply ψ s)

/-- `star (symmCharSum S ψ) = symmCharSum S ψ`. -/
@[simp] theorem star_symmCharSum (S : Set G) (ψ : AddChar G ℂ) :
    star (symmCharSum S ψ) = symmCharSum S ψ := by
  classical
  have _ : Fintype ↑(S \ skewPart S) := Fintype.ofFinite _
  rw [symmCharSum_def, star_sum]
  refine Finset.sum_bij (fun s _ ↦ -s)
    (fun s hs ↦ Set.mem_toFinset.mpr (sdiff_skewPart_neg_mem (Set.mem_toFinset.mp hs)))
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun s hs ↦ ⟨-s, Set.mem_toFinset.mpr (sdiff_skewPart_neg_mem (Set.mem_toFinset.mp hs)),
      neg_neg s⟩)
    (fun s _ ↦ by rw [Complex.star_def, ← ψ.map_neg_eq_conj])

/-- `symmCharSum S ψ` has zero imaginary part. -/
@[simp] theorem im_symmCharSum_eq_zero (S : Set G) (ψ : AddChar G ℂ) :
    (symmCharSum S ψ).im = 0 := by
  have him := congrArg Complex.im (star_symmCharSum S ψ)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- `f_ψ(S)` is an algebraic integer over `ℤ`. -/
theorem isIntegral_symmCharSum (S : Set G) (ψ : AddChar G ℂ) :
    IsIntegral ℤ (symmCharSum S ψ) := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype ↑(S \ skewPart S) := Fintype.ofFinite _
  rw [symmCharSum_def]
  refine IsIntegral.sum _ fun s _ ↦ ?_
  have hpow : (ψ s) ^ Fintype.card G = 1 := by
    rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]
  exact IsIntegral.of_pow Fintype.card_pos (hpow.symm ▸ isIntegral_one)

/-- `star (skewEisensteinCharSum S ψ) = skewEisensteinCharSum S ψ`. -/
@[simp] theorem star_skewEisensteinCharSum (S : Set G) (ψ : AddChar G ℂ) :
    star (skewEisensteinCharSum S ψ) = skewEisensteinCharSum S ψ := by
  classical
  have _ : Fintype (skewPart S) := Fintype.ofFinite _
  rw [skewEisensteinCharSum_def, star_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : star (ψ s) = ψ (-s) := by rw [Complex.star_def, ← ψ.map_neg_eq_conj]
  have h2 : star (ψ (-s)) = ψ s := by rw [Complex.star_def, ← ψ.map_neg_eq_conj, neg_neg]
  rw [star_add, star_mul', star_mul', star_star, h1, h2]
  ring

/-- `skewEisensteinCharSum S ψ` has zero imaginary part. -/
@[simp] theorem im_skewEisensteinCharSum_eq_zero (S : Set G) (ψ : AddChar G ℂ) :
    (skewEisensteinCharSum S ψ).im = 0 := by
  have him := congrArg Complex.im (star_skewEisensteinCharSum S ψ)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Difference formula `g_ψ(S) - g_{-ψ}(S) = ∑ s ∈ skewPart S, (-i √3 / 3) * (ψ s - ψ (-s))`.
-/
theorem skewEisensteinCharSum_sub_neg (S : Set G) [Fintype (skewPart S)] (ψ : AddChar G ℂ) :
    skewEisensteinCharSum S ψ - skewEisensteinCharSum S (-ψ) =
      ∑ s ∈ (skewPart S).toFinset, (-(Complex.I * Real.sqrt 3 / 3)) * (ψ s - ψ (-s)) := by
  rw [skewEisensteinCharSum_def, skewEisensteinCharSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [neg_addChar_apply, neg_addChar_apply, neg_neg]
  have hsub := eisensteinWeight_sub_star _ rfl
  linear_combination (ψ s - ψ (-s)) * hsub

/-- Identity `2 * g_ψ(S) = ∑_{s ∈ O ∪ -O} ψ(s) - ∑_{s ∈ O} (i √3 / 3)(ψ(s) - ψ(-s))` for
`O = skewPart S`. -/
theorem two_mul_skewEisensteinCharSum_eq (S : Set G) [Fintype (skewPart S)]
    [Fintype ↑(skewPart S ∪ -skewPart S)] (ψ : AddChar G ℂ) :
    2 * skewEisensteinCharSum S ψ =
      (∑ s ∈ (skewPart S ∪ -skewPart S).toFinset, ψ s) -
      ∑ s ∈ (skewPart S).toFinset, (Complex.I * Real.sqrt 3 / 3) * (ψ s - ψ (-s)) := by
  classical
  have _ : Fintype ↑(-skewPart S) := Fintype.ofFinite _
  have hdisj : Disjoint (skewPart S).toFinset (-skewPart S).toFinset :=
    Finset.disjoint_coe.mp (by simpa only [Set.coe_toFinset] using disjoint_skewPart_neg S)
  have hunion : (skewPart S ∪ -skewPart S).toFinset =
      (skewPart S).toFinset ∪ (-skewPart S).toFinset := by
    ext s; simp
  have hneg_sum : ∑ s ∈ (-skewPart S).toFinset, ψ s = ∑ s ∈ (skewPart S).toFinset, ψ (-s) := by
    refine Finset.sum_bij (fun s _ ↦ -s)
      (fun s hs ↦ by simpa only [Set.mem_toFinset, Set.mem_neg] using hs)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun s hs ↦ ⟨-s, by simpa only [Set.mem_toFinset, Set.mem_neg, neg_neg] using hs, neg_neg s⟩)
      (fun _ _ ↦ by rw [neg_neg])
  rw [skewEisensteinCharSum_def, hunion, Finset.sum_union hdisj, hneg_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hadd := eisensteinWeight_add_star _ rfl
  have hsub := eisensteinWeight_sub_star _ rfl
  linear_combination ψ s * (hadd + hsub) + ψ (-s) * (hadd - hsub)

end EisensteinDecomposition

section EisensteinAdjDecomposition

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Splitting identity `adjMixedCharEig G S ψ = f_ψ(S) + g_ψ(S) + ω₃ (g_ψ(S) - g_{-ψ}(S))`. -/
theorem adjMixedCharEig_eq_symmCharSum_add_skewEisensteinCharSum_add_omegaThree (S : Set G)
    (ψ : AddChar G ℂ) :
    adjMixedCharEig G S ψ =
      (symmCharSum S ψ + skewEisensteinCharSum S ψ) +
        Complex.omegaThree * (skewEisensteinCharSum S ψ - skewEisensteinCharSum S (-ψ)) := by
  classical
  have _ : Fintype ↑(S \ skewPart S) := Fintype.ofFinite _
  have _ : Fintype (skewPart S) := Fintype.ofFinite _
  have hpart : Finset.univ.filter (fun x : G ↦ x ∈ S) =
      (S \ skewPart S).toFinset ∪ (skewPart S).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Set.mem_toFinset, Set.mem_sdiff, mem_skewPart]
    tauto
  have hdisj : Disjoint (S \ skewPart S).toFinset (skewPart S).toFinset :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_toFinset.mp h1).2 (Set.mem_toFinset.mp h2)
  rw [adjMixedCharEig_def, hpart, Finset.sum_union hdisj, ← symmCharSum_def S ψ,
    add_assoc, skewEisensteinCharSum_def, skewEisensteinCharSum_def]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [neg_addChar_apply, neg_addChar_apply, neg_neg]
  have h1 := eisensteinWeight_add_omegaThree_mul_sub _ rfl
  have h2 := eisensteinWeight_star_add_omegaThree_mul_sub _ rfl
  linear_combination -(ψ s * h1) - ψ (-s) * h2

end EisensteinAdjDecomposition

end OpenAddCommGroup_1

section OpenDigraph_2
open Digraph

section EisensteinCharacterization

private lemma isEisensteinInteger_add_omegaThree_mul_iff {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    Complex.IsEisensteinInteger (a + Complex.omegaThree * b) ↔
      (∃ k₁ : ℤ, a = (k₁ : ℂ)) ∧ (∃ k₂ : ℤ, b = (k₂ : ℂ)) := by
  constructor
  · rintro ⟨k₁, k₂, h⟩
    have him := congrArg Complex.im h
    have hmul_im1 : (Complex.omegaThree * b).im = b.re * (Real.sqrt 3 / 2) := by
      rw [Complex.mul_im, Complex.omegaThree_re, Complex.omegaThree_im, hb]; ring
    have hmul_im2 : ((k₂ : ℂ) * Complex.omegaThree).im = (k₂ : ℝ) * (Real.sqrt 3 / 2) := by
      simp [Complex.omegaThree_im]
    rw [Complex.add_im, ha, zero_add, hmul_im1, Complex.add_im, Complex.intCast_im, zero_add,
      hmul_im2] at him
    have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hbre : b.re = (k₂ : ℝ) := mul_right_cancel₀ hsqrt him
    have hbeq : b = (k₂ : ℂ) := Complex.ext hbre (by simp [hb])
    have haeq : a = (k₁ : ℂ) := by
      rw [hbeq] at h
      linear_combination h
    exact ⟨⟨k₁, haeq⟩, ⟨k₂, hbeq⟩⟩
  · rintro ⟨⟨k₁, rfl⟩, ⟨k₂, rfl⟩⟩
    exact ⟨k₁, k₂, by ring⟩

/-- `Digraph.addCayley Γ S` is Eisenstein integral iff `symmCharSum S ψ + skewEisensteinCharSum S ψ`
is an integer for every `ψ : AddChar Γ ℂ`. -/
theorem isEisensteinIntegral_addCayley_iff_symmCharSum_add_skew_int
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (S : Set Γ) :
    (addCayley Γ S).IsEisensteinIntegral ↔
      ∀ ψ : AddChar Γ ℂ,
        ∃ k : ℤ,
          symmCharSum S ψ + skewEisensteinCharSum S ψ = (k : ℂ) := by
  rw [isEisensteinIntegral_addCayley_iff]
  constructor
  · intro h ψ
    have hE := h ψ
    rw [adjMixedCharEig_eq_symmCharSum_add_skewEisensteinCharSum_add_omegaThree] at hE
    have ha : (symmCharSum S ψ + skewEisensteinCharSum S ψ).im = 0 := by
      simp
    have hb : (skewEisensteinCharSum S ψ -
        skewEisensteinCharSum S (-ψ)).im = 0 := by
      simp
    exact ((isEisensteinInteger_add_omegaThree_mul_iff ha hb).mp hE).1
  · intro h ψ
    obtain ⟨k₁, hk₁⟩ := h ψ
    obtain ⟨k₂, hk₂⟩ := h (-ψ)
    rw [symmCharSum_neg_char] at hk₂
    rw [adjMixedCharEig_eq_symmCharSum_add_skewEisensteinCharSum_add_omegaThree]
    refine ⟨k₁, k₁ - k₂, ?_⟩
    have hdiff : skewEisensteinCharSum S ψ -
        skewEisensteinCharSum S (-ψ) = ((k₁ - k₂ : ℤ) : ℂ) := by
      push_cast; linear_combination hk₁ - hk₂
    rw [hk₁, hdiff]; push_cast; ring

/-- `Digraph.addCayley Γ S` is Eisenstein integral iff for every `ψ : AddChar Γ ℂ`,
`2 * symmCharSum S ψ` and `2 * skewEisensteinCharSum S ψ` are integers of the same parity. -/
theorem isEisensteinIntegral_addCayley_iff_two_mul_same_parity {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] (S : Set Γ) :
    (addCayley Γ S).IsEisensteinIntegral ↔
      ∀ ψ : AddChar Γ ℂ, ∃ a b : ℤ,
        2 * symmCharSum S ψ = (a : ℂ) ∧
        2 * skewEisensteinCharSum S ψ = (b : ℂ) ∧ Even (a - b) := by
  classical
  have _ : Fintype (skewPart S) := Fintype.ofFinite _
  have _ : Fintype ↑(skewPart S ∪ -skewPart S) := Fintype.ofFinite _
  rw [isEisensteinIntegral_addCayley_iff_symmCharSum_add_skew_int]
  constructor
  · intro h ψ
    obtain ⟨k₁, hk₁⟩ := h ψ
    have hdiff_int : ∀ χ : AddChar Γ ℂ, ∃ m : ℤ,
        ∑ s ∈ (skewPart S).toFinset,
          Complex.I * ((-1 / 3 : ℚ) : ℂ) * Real.sqrt 3 * (χ s - χ (-s)) = (m : ℂ) := by
      intro χ
      obtain ⟨m₁, hm₁⟩ := h χ
      obtain ⟨m₂, hm₂⟩ := h (-χ)
      rw [symmCharSum_neg_char] at hm₂
      refine ⟨m₁ - m₂, ?_⟩
      have hdiff := skewEisensteinCharSum_sub_neg S χ
      have hsum : (∑ s ∈ (skewPart S).toFinset,
            Complex.I * ((-1 / 3 : ℚ) : ℂ) * Real.sqrt 3 * (χ s - χ (-s))) =
          skewEisensteinCharSum S χ - skewEisensteinCharSum S (-χ) := by
        rw [hdiff]
        exact Finset.sum_congr (by ext s; simp) fun s _ ↦ by push_cast; ring
      rw [hsum]; push_cast; linear_combination hm₁ - hm₂
    have hdiff_symm : ∀ α : Γ, ∃ m : ℤ,
        ∑ s ∈ (skewPart S).toFinset,
          Complex.I * ((-1 / 3 : ℚ) : ℂ) * Real.sqrt 3 *
            (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) =
          (m : ℂ) :=
      fun α ↦ hdiff_int (symmIsoAddChar Γ α)
    have hunion_int := forall_sum_union_neg_mem_range_intCast_of_sum_mul_sqrt_three_int
      (disjoint_skewPart_neg S) (by norm_num : (-1 / 3 : ℚ) ≠ 0) hdiff_symm
    obtain ⟨α, rfl⟩ := (symmIsoAddChar Γ).surjective ψ
    obtain ⟨u, hu⟩ := hunion_int α
    obtain ⟨d, hd⟩ := hdiff_symm α
    have h2g : 2 * skewEisensteinCharSum S (symmIsoAddChar Γ α) =
        ((u + d : ℤ) : ℂ) := by
      rw [two_mul_skewEisensteinCharSum_eq S (symmIsoAddChar Γ α), hu]
      have hsub : (∑ s ∈ (skewPart S).toFinset,
            (Complex.I * Real.sqrt 3 / 3) *
              (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s))) =
          -(d : ℂ) := by
        rw [← hd, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
      rw [hsub, Int.cast_add]; ring
    have h2f : 2 * symmCharSum S (symmIsoAddChar Γ α) =
        ((2 * k₁ - (u + d) : ℤ) : ℂ) := by
      rw [Int.cast_add] at h2g
      push_cast; linear_combination 2 * hk₁ - h2g
    exact ⟨2 * k₁ - (u + d), u + d, h2f, h2g, ⟨k₁ - (u + d), by omega⟩⟩
  · intro h ψ
    obtain ⟨a, b, ha, hb, k, hk⟩ := h ψ
    refine ⟨b + k, ?_⟩
    have h2 : 2 * (symmCharSum S ψ + skewEisensteinCharSum S ψ) =
        2 * ((b + k : ℤ) : ℂ) := by
      rw [mul_add, ha, hb]; push_cast
      linear_combination (by exact_mod_cast hk : (a : ℂ) - b = k + k)
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- `Digraph.addCayley Γ S` is Eisenstein integral iff for every `ψ : AddChar Γ ℂ`, both
`symmCharSum S ψ` and `skewEisensteinCharSum S ψ` are integers. -/
theorem isEisensteinIntegral_addCayley_iff_symmCharSum_and_skew_int
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (S : Set Γ) :
    (addCayley Γ S).IsEisensteinIntegral ↔
      ∀ ψ : AddChar Γ ℂ,
        (∃ a : ℤ, symmCharSum S ψ = (a : ℂ)) ∧
        (∃ b : ℤ, skewEisensteinCharSum S ψ = (b : ℂ)) := by
  rw [isEisensteinIntegral_addCayley_iff_two_mul_same_parity]
  constructor
  · intro h ψ
    obtain ⟨a, b, ha, hb, hev⟩ := h ψ
    have hf_rat : symmCharSum S ψ ∈ Set.range (Rat.cast : ℚ → ℂ) :=
      ⟨(a : ℚ) / 2, by push_cast; linear_combination -ha / 2⟩
    obtain ⟨f_int, hf_int⟩ := Complex.isIntegral_and_mem_range_ratCast_iff.mp
      ⟨isIntegral_symmCharSum S ψ, hf_rat⟩
    have ha_even : a = 2 * f_int := by
      have : (a : ℂ) = (2 * f_int : ℤ) := by push_cast; linear_combination -ha - 2 * hf_int
      exact_mod_cast this
    obtain ⟨d, hd⟩ := hev
    have hb_even : b = 2 * (f_int - d) := by omega
    refine ⟨⟨f_int, hf_int.symm⟩, ⟨f_int - d, ?_⟩⟩
    have h2 : 2 * skewEisensteinCharSum S ψ = 2 * ((f_int - d : ℤ) : ℂ) := by
      rw [hb, hb_even]; push_cast; ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  · intro h ψ
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h ψ
    exact ⟨2 * a, 2 * b, by push_cast; rw [ha], by push_cast; rw [hb], ⟨a - b, by omega⟩⟩

private lemma same_cyclicClass_eq_orientedCyclicClass_of_mem_orientedEisensteinAlgebra
    {Γ : Type*} [AddCommGroup Γ] [Finite Γ] {O : Set Γ}
    (hO : O ∈ orientedEisensteinAlgebra Γ) {x y : Γ} (hx : x ∈ O) (hy : y ∈ O)
    (hcyc : AddCommGroup.cyclicClass x = AddCommGroup.cyclicClass y) :
    orientedCyclicClass x = orientedCyclicClass y := by
  obtain ⟨hdisj, hsub, hcls⟩ :=
    mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass.mp hO
  have hy_mem : y ∈ AddCommGroup.cyclicClass x := hcyc ▸ AddCommGroup.self_mem_cyclicClass y
  rw [cyclicClass_eq_orientedCyclicClass_union_neg (hsub hx)] at hy_mem
  rcases hy_mem with hy1 | hy2
  · exact (orientedCyclicClass_eq_iff (hsub hx) y).mpr
      (mem_orientedCyclicClass.mp hy1)
  · have hny : -y ∈ orientedCyclicClass x := by
      rwa [← neg_orientedCyclicClass] at hy2
    exact False.elim (Set.disjoint_left.mp hdisj hy (by simpa using hcls x hx hny))

/-- A finite abelian mixed Cayley digraph `Digraph.addCayley Γ S` is Eisenstein integral if and
only if it is HS-integral (holding unconditionally for every `S : Set Γ`). -/
theorem isEisensteinIntegral_addCayley_iff_isHSIntegral {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (S : Set Γ) : (addCayley Γ S).IsEisensteinIntegral ↔ (addCayley Γ S).IsHSIntegral := by
  classical
  have _ : Fintype (skewPart S) := Fintype.ofFinite _
  have _ : Fintype ↑(S \ skewPart S) := Fintype.ofFinite _
  have _ : Fintype ↑(skewPart S ∪ -skewPart S) := Fintype.ofFinite _
  have _ : ∀ y : Γ, Fintype (orientedCyclicClass y) := fun _ ↦ Fintype.ofFinite _
  have _ : ∀ y : Γ, Fintype (AddCommGroup.cyclicClass y) := fun _ ↦ Fintype.ofFinite _
  rw [isEisensteinIntegral_addCayley_iff_symmCharSum_and_skew_int,
    isHSIntegral_addCayley_iff_mem_algebras]
  have hf_eq : ∀ ψ : AddChar Γ ℂ, symmCharSum S ψ =
      AddCommGroup.hsMixedCharEig Γ (S \ skewPart S) ψ := by
    intro ψ
    have hsymm : -(S \ skewPart S) = S \ skewPart S := by
      ext x; simp only [Set.mem_neg, Set.mem_sdiff, mem_skewPart, neg_neg, not_and,
        not_not]; tauto
    rw [symmCharSum_def, hsMixedCharEig_eq_skewPart]
    simp only [skewPart_eq_empty_of_symm hsymm, Set.sdiff_empty, Set.toFinset_empty,
      Finset.sum_empty, add_zero]
  have hf_iff : (∀ ψ : AddChar Γ ℂ, ∃ a : ℤ, symmCharSum S ψ = (a : ℂ)) ↔
      S \ skewPart S ∈ AddCommGroup.subgroupBooleanAlgebra Γ := by
    have hsymm : -(S \ skewPart S) = S \ skewPart S := by
      ext x; simp only [Set.mem_neg, Set.mem_sdiff, mem_skewPart, neg_neg, not_and,
        not_not]; tauto
    rw [← isHSIntegral_symm_addCayley_iff_mem_subgroupBooleanAlgebra hsymm,
      isHSIntegral_addCayley_iff]
    simp_rw [hf_eq]
  constructor
  · intro h
    refine ⟨hf_iff.mp (fun ψ ↦ (h ψ).1), ?_⟩
    have hdiff : ∀ α : Γ, ∃ k : ℤ, ∑ s ∈ (skewPart S).toFinset,
        Complex.I * ((-1 / 3 : ℚ) : ℂ) * Real.sqrt 3 *
          (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s)) =
        (k : ℂ) := by
      intro α
      obtain ⟨b₁, hb₁⟩ := (h (symmIsoAddChar Γ α)).2
      obtain ⟨b₂, hb₂⟩ := (h (-symmIsoAddChar Γ α)).2
      refine ⟨b₁ - b₂, ?_⟩
      have hsub := skewEisensteinCharSum_sub_neg S (symmIsoAddChar Γ α)
      have hsum : (∑ s ∈ (skewPart S).toFinset,
            Complex.I * ((-1 / 3 : ℚ) : ℂ) * Real.sqrt 3 *
              (symmIsoAddChar Γ α s - symmIsoAddChar Γ α (-s))) =
          skewEisensteinCharSum S (symmIsoAddChar Γ α) -
            skewEisensteinCharSum S (-symmIsoAddChar Γ α) := by
        rw [hsub]
        exact Finset.sum_congr (by ext s; simp) fun s _ ↦ by push_cast; ring
      rw [hsum, hb₁, hb₂, Int.cast_sub]
    exact mem_orientedEisensteinAlgebra_of_forall_sum_mul_sqrt_three_int
      (disjoint_skewPart_neg S) (by norm_num) hdiff
  · rintro ⟨hB, hE⟩ ψ
    refine ⟨hf_iff.mpr hB ψ, ?_⟩
    let O : Set Γ := skewPart S
    obtain ⟨_, hsub3, hcls⟩ :=
      mem_orientedEisensteinAlgebra_iff_subset_gammaThree_and_orientedCyclicClass.mp hE
    let C : Finset (Set Γ) := O.toFinset.image orientedCyclicClass
    have hrep_ex : ∀ A : Set Γ, A ∈ C → ∃ x ∈ O, A = orientedCyclicClass x := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
      exact ⟨x, Set.mem_toFinset.mp hx, rfl⟩
    choose rep hrep_mem hrep_eq using fun A (hA : A ∈ C) ↦ hrep_ex A hA
    have hpart_O : O.toFinset = C.biUnion (fun A ↦ A.toFinset) := by
      ext s
      simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_image, C]
      exact ⟨fun hs ↦ ⟨orientedCyclicClass s, ⟨s, hs, rfl⟩,
          self_mem_orientedCyclicClass (hsub3 hs)⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hsx⟩ ↦ hcls x hx hsx⟩
    have hdisj_C : (C : Set (Set Γ)).PairwiseDisjoint (fun A ↦ A.toFinset) := by
      rintro A hA B hB hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨y, _, rfl⟩
      exact Finset.disjoint_coe.mp (by
        simpa only [Set.coe_toFinset] using
          (orientedCyclicClass_eq_or_disjoint x y).resolve_left hne)
    have hpart_union : (O ∪ -O).toFinset =
        C.attach.biUnion (fun A ↦ (AddCommGroup.cyclicClass (rep A.1 A.2)).toFinset) := by
      ext s
      simp only [Set.mem_toFinset, Set.mem_union, Set.mem_neg, Finset.mem_biUnion,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro (hs | hs)
        · let A := orientedCyclicClass s
          have hAC : A ∈ C := Finset.mem_image.mpr ⟨s, Set.mem_toFinset.mpr hs, rfl⟩
          refine ⟨A, hAC, ?_⟩
          have hsA : s ∈ orientedCyclicClass (rep A hAC) := by
            rw [← hrep_eq A hAC]; exact self_mem_orientedCyclicClass (hsub3 hs)
          exact orientedCyclicClass_subset_cyclicClass _ hsA
        · let A := orientedCyclicClass (-s)
          have hAC : A ∈ C := Finset.mem_image.mpr ⟨-s, Set.mem_toFinset.mpr hs, rfl⟩
          refine ⟨A, hAC, ?_⟩
          have hnsA : -s ∈ orientedCyclicClass (rep A hAC) := by
            rw [← hrep_eq A hAC]; exact self_mem_orientedCyclicClass (hsub3 hs)
          have hns_cyc : -s ∈ AddCommGroup.cyclicClass (rep A hAC) :=
            orientedCyclicClass_subset_cyclicClass _ hnsA
          rwa [AddCommGroup.mem_cyclicClass_iff, AddSubgroup.zmultiples_neg] at hns_cyc
      · rintro ⟨A, hAC, hs⟩
        rw [cyclicClass_eq_orientedCyclicClass_union_neg
          (hsub3 (hrep_mem A hAC)), Set.mem_union] at hs
        rcases hs with hs1 | hs2
        · exact Or.inl (hcls _ (hrep_mem A hAC) hs1)
        · rw [← neg_orientedCyclicClass, Set.mem_neg] at hs2
          exact Or.inr (hcls _ (hrep_mem A hAC) hs2)
    have hdisj_C_cyc : (C.attach : Set {A // A ∈ C}).PairwiseDisjoint
        (fun A ↦ (AddCommGroup.cyclicClass (rep A.1 A.2)).toFinset) := by
      rintro ⟨A, hA⟩ _ ⟨B, hB⟩ _ hne
      have hneAB : A ≠ B := fun h ↦ hne (Subtype.ext h)
      refine Finset.disjoint_coe.mp (by
        simpa only [Set.coe_toFinset] using
          (AddCommGroup.cyclicClass_eq_or_disjoint (rep A hA) (rep B hB)).resolve_left fun heq ↦
            hneAB <| by
              rw [hrep_eq A hA, hrep_eq B hB]
              exact same_cyclicClass_eq_orientedCyclicClass_of_mem_orientedEisensteinAlgebra
                hE (hrep_mem A hA) (hrep_mem B hB) heq)
    have hsum_O : ∑ s ∈ O.toFinset, (Complex.I * Real.sqrt 3 / 3) * (ψ s - ψ (-s)) =
        ∑ A : C, tClassSum (rep A.1 A.2) ψ / 3 := by
      rw [hpart_O, Finset.sum_biUnion hdisj_C, ← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hA_eq : A.1.toFinset = (orientedCyclicClass (rep A.1 A.2)).toFinset := by
        have hEq := hrep_eq A.1 A.2
        ext s; simp only [Set.mem_toFinset]
        exact ⟨fun hs ↦ hEq ▸ hs, fun hs ↦ hEq.symm ▸ hs⟩
      rw [hA_eq, tClassSum_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum_union : ∑ s ∈ (O ∪ -O).toFinset, ψ s =
        ∑ A : C, cClassSum (rep A.1 A.2) ψ := by
      rw [hpart_union, Finset.sum_biUnion hdisj_C_cyc]
      change ∑ A : C, ∑ s ∈ (AddCommGroup.cyclicClass (rep A.1 A.2)).toFinset, ψ s = _
      exact Finset.sum_congr rfl fun A _ ↦ (cClassSum_def (rep A.1 A.2) ψ).symm
    have hpair : ∀ A : C, ∃ k : ℤ,
        cClassSum (rep A.1 A.2) ψ -
          tClassSum (rep A.1 A.2) ψ / 3 = (2 * k : ℂ) := by
      intro A
      obtain ⟨c, t, hc, ht, k, hk⟩ := cClassSum_and_tClassSum_div_three_same_parity
        (hsub3 (hrep_mem A.1 A.2)) ψ
      refine ⟨k, ?_⟩
      rw [hc, ht]; linear_combination (by exact_mod_cast hk : (c : ℂ) - t = k + k)
    choose k hk using hpair
    refine ⟨∑ A : C, k A, ?_⟩
    have h2g := two_mul_skewEisensteinCharSum_eq S ψ
    have hcongr1 : (∑ s ∈ (O ∪ -O).toFinset, ψ s) =
        ∑ s ∈ (skewPart S ∪ -skewPart S).toFinset, ψ s :=
      Finset.sum_congr (by ext s; simp [O]) fun _ _ ↦ rfl
    have hcongr2 : (∑ s ∈ O.toFinset, (Complex.I * Real.sqrt 3 / 3) * (ψ s - ψ (-s))) =
        ∑ s ∈ (skewPart S).toFinset,
          (Complex.I * Real.sqrt 3 / 3) * (ψ s - ψ (-s)) :=
      Finset.sum_congr (by ext s; simp [O]) fun _ _ ↦ rfl
    rw [← hcongr1, ← hcongr2, hsum_union, hsum_O, ← Finset.sum_sub_distrib] at h2g
    have hsum_k : 2 * skewEisensteinCharSum S ψ =
        2 * ((∑ A : C, k A : ℤ) : ℂ) := by
      rw [h2g, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ hk A
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum_k

/-- Algebraic characterization of Eisenstein integral mixed abelian Cayley digraphs:
`Digraph.addCayley Γ S` is Eisenstein integral iff `S \ skewPart S ∈ subgroupBooleanAlgebra Γ`
and `skewPart S ∈ orientedEisensteinAlgebra Γ`. -/
theorem isEisensteinIntegral_addCayley_iff_mem_algebras {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (S : Set Γ) :
    (addCayley Γ S).IsEisensteinIntegral ↔
      S \ skewPart S ∈ AddCommGroup.subgroupBooleanAlgebra Γ ∧
      skewPart S ∈ orientedEisensteinAlgebra Γ :=
  (isEisensteinIntegral_addCayley_iff_isHSIntegral S).trans
    (isHSIntegral_addCayley_iff_mem_algebras S)

/-- Multiplicative Cayley group characterization: for any finite abelian group `Γ` and subset
`S : Set Γ`, `Digraph.cayley Γ S` is Eisenstein integral if and only if it is HS-integral. -/
theorem isEisensteinIntegral_cayley_iff_isHSIntegral {Γ : Type*} [CommGroup Γ] [Fintype Γ]
    (S : Set Γ) : (cayley Γ S).IsEisensteinIntegral ↔ (cayley Γ S).IsHSIntegral := by
  let e : (cayley Γ S).Iso (addCayley (Additive Γ) (Additive.ofMul '' S)) :=
    { toEquiv := Additive.ofMul
      map_rel_iff' := by
        intro x y
        simp only [addCayley_adj, cayley_adj, Set.mem_image]
        exact ⟨fun ⟨z, hz, hzeq⟩ ↦
            (show z = x⁻¹ * y by
              simpa [toMul_add, toMul_neg] using congrArg Additive.toMul hzeq) ▸ hz,
          fun h ↦ ⟨x⁻¹ * y, h, by simp [ofMul_mul, ofMul_inv]⟩⟩ }
  rw [e.isEisensteinIntegral_iff, e.isHSIntegral_iff]
  exact isEisensteinIntegral_addCayley_iff_isHSIntegral _

end EisensteinCharacterization

/-! ### 4. Explicit Mixed Cayley Example -/

section SectionFiveExample

private lemma adj_prodChar_zmod3_pair (a b x y : ZMod 3) :
    (prodEquiv (AddChar.zmodAddEquiv a, AddChar.zmodAddEquiv b)) (x, y) =
      Complex.omegaThree ^ ((a.val * x.val + b.val * y.val) % 3) := by
  simp only [prodEquiv_apply, zmodAddEquiv_apply_eq_exp, Nat.cast_ofNat,
    ← Complex.omegaThree_eq_exp, ← pow_add]
  conv_lhs => rw [← Nat.div_add_mod (a.val * x.val + b.val * y.val) 3]
  rw [pow_add, pow_mul, Complex.omegaThree_pow_three, one_pow, one_mul]

/-- Explicit mixed Cayley example on `ZMod 3 × ZMod 3` with `S = {(0, 1), (1, 0), (2, 0)}`:
`Digraph.addCayley (ZMod 3 × ZMod 3) S` is both HS-integral and Eisenstein integral, with the 9
adjacency eigenvalues `3, 2 + ω₃, 1 - ω₃, 0, -1 + ω₃, -2 - ω₃, 0, -1 + ω₃, -2 - ω₃` (all
Eisenstein integers). -/
theorem mixedCayley_zmod_three_sq_eisenstein_ex :
    let S : Set (ZMod 3 × ZMod 3) := {(0, 1), (1, 0), (2, 0)}
    let ψ : ZMod 3 × ZMod 3 → AddChar (ZMod 3 × ZMod 3) ℂ :=
      fun α ↦ prodEquiv (AddChar.zmodAddEquiv α.1, AddChar.zmodAddEquiv α.2)
    (addCayley (ZMod 3 × ZMod 3) S).IsHSIntegral ∧
    (addCayley (ZMod 3 × ZMod 3) S).IsEisensteinIntegral ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 0)) = 3 ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 1)) = 2 + Complex.omegaThree ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (0, 2)) = 1 - Complex.omegaThree ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 0)) = 0 ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 1)) = -1 + Complex.omegaThree ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (1, 2)) = -2 - Complex.omegaThree ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 0)) = 0 ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 1)) = -1 + Complex.omegaThree ∧
    AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (2, 2)) = -2 - Complex.omegaThree ∧
    (∀ α : ZMod 3 × ZMod 3,
      Complex.IsEisensteinInteger (AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ α))) := by
  intro S ψ
  classical
  have hHS : (addCayley (ZMod 3 × ZMod 3) S).IsHSIntegral :=
    mixedCayley_zmod_three_sq_ex2.2.2.2.2.1
  have hEis : (addCayley (ZMod 3 × ZMod 3) S).IsEisensteinIntegral :=
    (isEisensteinIntegral_addCayley_iff_isHSIntegral S).mpr hHS
  have hfilt : Finset.univ.filter (fun x : ZMod 3 × ZMod 3 ↦ x ∈ S) =
      {((0 : ZMod 3), (1 : ZMod 3)), (1, 0), (2, 0)} := by
    ext ⟨u, v⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  have hω2 : Complex.omegaThree ^ 2 = -1 - Complex.omegaThree := by
    linear_combination Complex.omegaThree_sq_add_omegaThree_add_one
  have heig : ∀ a b : ZMod 3, AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ (a, b)) =
      Complex.omegaThree ^ (b.val % 3) +
        Complex.omegaThree ^ (a.val % 3) +
        Complex.omegaThree ^ ((2 * a.val) % 3) := by
    intro a b
    rw [AddCommGroup.adjMixedCharEig_def, hfilt,
      Finset.sum_insert
        (by decide : ((0 : ZMod 3), (1 : ZMod 3)) ∉ ({(1, 0), (2, 0)} : Finset _)),
      Finset.sum_pair (by decide : ((1 : ZMod 3), (0 : ZMod 3)) ≠ (2, 0))]
    change ψ (a, b) (0, 1) + (ψ (a, b) (1, 0) + ψ (a, b) (2, 0)) = _
    rw [show ψ (a, b) = prodEquiv (AddChar.zmodAddEquiv a, AddChar.zmodAddEquiv b) from rfl,
      adj_prodChar_zmod3_pair a b 0 1, adj_prodChar_zmod3_pair a b 1 0,
      adj_prodChar_zmod3_pair a b 2 0, hv0, hv1, hv2]
    simp only [mul_zero, zero_add, add_zero, mul_one]
    rw [mul_comm a.val 2, add_assoc]
  have hall : ∀ α : ZMod 3 × ZMod 3,
      Complex.IsEisensteinInteger (AddCommGroup.adjMixedCharEig (ZMod 3 × ZMod 3) S (ψ α)) := by
    intro α
    exact (isEisensteinIntegral_addCayley_iff S).mp hEis (ψ α)
  refine ⟨hHS, hEis, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hall⟩
  all_goals
    simp only [heig, hv0, hv1, hv2]
    norm_num [hω2]
  all_goals ring

end SectionFiveExample

end OpenDigraph_2

end Papers.arxiv_2112_15438
