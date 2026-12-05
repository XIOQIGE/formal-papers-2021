module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_01274.Continuants
public import Papers.arxiv_2104_01274.Presentation
public import Papers.arxiv_2104_01274.MinimalityPowers
public import Papers.arxiv_2104_01274.StrongPureWord

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Criteria for Minimality and Uniqueness of Continuant Presentations

Formalizes Section 4.4 (`01_ordner/06_Minimality.tex`, lines 154–337) of Christian H. A. Streib,
*Minimal Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer Coefficients*
(`arXiv:2104.01274v1`).

## Main declarations

* `eq_of_isCanonicalMinimalSeq_of_continuant_eq`, `IsCanonicalMinimalSeq.isMinimalPresentation`:
  injectivity of `continuant` on `IsCanonicalMinimalSeq` and minimality of canonical minimal
  sequences.
* `existsUnique_isCanonicalMinimalSeq`, `existsUnique_canonical_minimal_presentation`,
  `canonicalMinimalPresentation`, `canonicalMinimalPresentation_pair_zero`: Theorem 4.9
  (``).
* `isMinimalPresentation_iff_isMinimalSeq`, `existsUnique_isMinimalPresentation_iff`,
  `InteriorTwoFlip`, `isMinimalPresentation_iff_reflTransGen_interiorTwoFlip`,
  `isMinimalSeq_two_four_two`, `continuant_two_four_two_flips`: complete minimality criteria,
  uniqueness criterion (`3 ≤ |c[i]|` on interior entries), interior `±2` sign-flip equivalence,
  and non-reducibility of `(a, ±2, ±4, ±2, b)` (``).
* Local confluence identities from Part (II) of the proof of Theorem 4.9 (Cases 1–3 and tail
  Cases 1.1, 1.2, 3.1, 3.2, 4.1, 4.2).
* `minimalPresentation_example_a`–`minimalPresentation_example_e`: Example 4.10(a)–(e).

## Formalization Notes

None.
-/

public section
open scoped MatrixGroups
namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Uniqueness and Minimality of `IsCanonicalMinimalSeq` (Theorem 4.9) -/

private lemma isStrongPureSeq_shiftEndpoints {c : List ℤ} (hc : IsCanonicalMinimalSeq c)
    {k l : ℤ} (hk0 : 0 ≤ k) (hk : 4 ≤ c.head ((isCanonicalMinimalSeq_iff c).mp hc).1 + k)
    (hl : 4 ≤ c.getLast ((isCanonicalMinimalSeq_iff c).mp hc).1 + l) :
    IsStrongPureSeq (shiftEndpoints k l c) := by
  have hc' := (isCanonicalMinimalSeq_iff c).mp hc
  have hcan := (isCanonicalMinimalSeq_iff _).mp (hc.shiftEndpoints k l); have hne := hcan.1
  have hbd : ∀ h : shiftEndpoints k l c ≠ [],
      4 ≤ (shiftEndpoints k l c).head h ∧ 4 ≤ (shiftEndpoints k l c).getLast h := fun h ↦ by
    rcases c with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact absurd rfl hc'.1
    · simp only [List.head_cons, List.getLast_singleton] at hk hl
      simp only [shiftEndpoints_singleton, List.head_cons, List.getLast_singleton]; omega
    · have h2 : 2 ≤ (a :: b :: rest).length := by simp
      rw [shiftEndpoints_head k l h2, shiftEndpoints_getLast k l h2]; exact ⟨hk, hl⟩
  refine (isStrongPureSeq_iff _).mpr ⟨hne, fun x hx ↦ ?_, hbd, fun h232 ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    if hi0 : i = 0 then subst hi0; have := (hbd hne).1; rw [List.head_eq_getElem] at this; omega
    else if hil : i + 1 = (shiftEndpoints k l c).length then
      have := (hbd hne).2; rw [List.getLast_eq_getElem] at this
      have : (shiftEndpoints k l c)[i] =
          (shiftEndpoints k l c)[(shiftEndpoints k l c).length - 1] := by congr 1; omega
      omega
    else exact hcan.2.1 i (by omega) (by omega)
  · obtain ⟨u, v, m, heq⟩ := (has232_iff _).mp h232
    have hu : u ≠ [] := fun hnil ↦ by
      have hh := congrArg List.head? heq; rw [List.head?_eq_some_head hne, hnil] at hh
      have : (shiftEndpoints k l c).head hne = 2 := by simpa using hh
      have := (hbd hne).1; omega
    have hv : v ≠ [] := fun hnil ↦ by
      have hl' := congrArg List.getLast? heq
      rw [List.getLast?_eq_some_getLast hne, hnil, List.append_nil,
        List.getLast?_append_of_ne_nil _ (by simp)] at hl'
      have : (shiftEndpoints k l c).getLast hne = 2 := by simpa using hl'
      have := (hbd hne).2; omega
    exact hcan.2.2 ((hasInterior232_iff _).mpr ⟨u, v, hu, hv, m, heq⟩)

/-- Two canonical minimal sequences representing the same element of `PSL(2, ℤ)` are equal. -/
theorem eq_of_isCanonicalMinimalSeq_of_continuant_eq {c₁ c₂ : List ℤ}
    (h₁ : IsCanonicalMinimalSeq c₁) (h₂ : IsCanonicalMinimalSeq c₂)
    (heq : continuant c₁ = continuant c₂) : c₁ = c₂ := by
  have h₁' := (isCanonicalMinimalSeq_iff c₁).mp h₁; have h₂' := (isCanonicalMinimalSeq_iff c₂).mp h₂
  let k : ℤ := max 0 (max (4 - c₁.head h₁'.1) (4 - c₂.head h₂'.1))
  let l : ℤ := max 0 (max (4 - c₁.getLast h₁'.1) (4 - c₂.getLast h₂'.1))
  have hsp₁ : IsStrongPureSeq (shiftEndpoints k l c₁) :=
    isStrongPureSeq_shiftEndpoints h₁ (le_max_left _ _)
      (by have : 4 - c₁.head h₁'.1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _); omega)
      (by have : 4 - c₁.getLast h₁'.1 ≤ l := le_trans (le_max_left _ _) (le_max_right _ _); omega)
  have hsp₂ : IsStrongPureSeq (shiftEndpoints k l c₂) :=
    isStrongPureSeq_shiftEndpoints h₂ (le_max_left _ _)
      (by have : 4 - c₂.head h₂'.1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _); omega)
      (by have : 4 - c₂.getLast h₂'.1 ≤ l := le_trans (le_max_right _ _) (le_max_right _ _); omega)
  have hcont : continuant (shiftEndpoints k l c₁) = continuant (shiftEndpoints k l c₂) := by
    rw [continuant_shiftEndpoints k l h₁'.1, continuant_shiftEndpoints k l h₂'.1, heq]
  exact shiftEndpoints_injective k l (eq_of_isStrongPureSeq_of_continuant_eq hsp₁ hsp₂ hcont)

/-- Every canonical minimal sequence is a minimal presentation of its continuant. -/
theorem IsCanonicalMinimalSeq.isMinimalPresentation {c : List ℤ} (hc : IsCanonicalMinimalSeq c) :
    IsMinimalPresentation (continuant c) c :=
  (isMinimalPresentation_iff _ _).mpr
    ⟨isPresentation_continuant_of_ne_nil ((isCanonicalMinimalSeq_iff c).mp hc).1, fun c' hc' ↦ by
      obtain ⟨c'', hcan'', hcont'', hle⟩ := exists_isCanonicalMinimalSeq_le_length hc'.ne_nil
      exact (eq_of_isCanonicalMinimalSeq_of_continuant_eq hcan'' hc
        (hcont''.trans hc'.continuant_eq)) ▸ hle⟩

/-- A sequence is a canonical minimal presentation of `g` if and only if it is a minimal
presentation of `g` containing no interior `-2`. -/
theorem isPresentation_and_isCanonicalMinimalSeq_iff (g : PSL(2, ℤ)) (c : List ℤ) :
    (IsPresentation g c ∧ IsCanonicalMinimalSeq c) ↔
      IsMinimalPresentation g c ∧ ∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), c[i] ≠ -2 := by
  refine ⟨fun ⟨hp, hcan⟩ ↦ ⟨hp.continuant_eq ▸ hcan.isMinimalPresentation, fun i hi₁ hi₂ ↦ by
      rcases ((isCanonicalMinimalSeq_iff c).mp hcan).2.1 i hi₁ hi₂ with h | h <;> omega⟩,
    fun ⟨hmin, hno⟩ ↦ ?_⟩
  have hms := (isMinimalSeq_iff c).mp hmin.isMinimalSeq
  refine ⟨((isMinimalPresentation_iff g c).mp hmin).1,
    (isCanonicalMinimalSeq_iff c).mpr ⟨hms.1, fun i hi₁ hi₂ ↦ ?_, hms.2.2.1⟩⟩
  have hge := hms.2.1 i hi₁ hi₂; have hne := hno i hi₁ hi₂; rw [le_abs] at hge; omega

/-- Every element of `PSL(2, ℤ)` has a unique presentation satisfying `IsCanonicalMinimalSeq`. -/
theorem existsUnique_isCanonicalMinimalSeq (g : PSL(2, ℤ)) :
    ∃! c : List ℤ, IsPresentation g c ∧ IsCanonicalMinimalSeq c := by
  have hncf := isPresentation_ncfPresentation g
  obtain ⟨c, hcan, hcont, _⟩ := exists_isCanonicalMinimalSeq_le_length hncf.ne_nil
  exact ⟨c, ⟨(isPresentation_iff g c).mpr ⟨((isCanonicalMinimalSeq_iff c).mp hcan).1,
      hcont.trans hncf.continuant_eq⟩, hcan⟩,
    fun c' ⟨hp', hcan'⟩ ↦ eq_of_isCanonicalMinimalSeq_of_continuant_eq hcan' hcan
      (hp'.continuant_eq.trans (hcont.trans hncf.continuant_eq).symm)⟩

/-- Every element of `PSL(2, ℤ)` has a unique minimal continuant presentation without `-2` as an
interior entry. -/
theorem existsUnique_canonical_minimal_presentation (g : PSL(2, ℤ)) :
    ∃! c : List ℤ, IsMinimalPresentation g c ∧
      ∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), c[i] ≠ -2 := by
  simpa only [isPresentation_and_isCanonicalMinimalSeq_iff] using
    existsUnique_isCanonicalMinimalSeq g

/-- The unique canonical minimal continuant presentation (without interior `-2`) of `g`. -/
noncomputable def canonicalMinimalPresentation (g : PSL(2, ℤ)) : List ℤ :=
  (existsUnique_isCanonicalMinimalSeq g).choose
/-- Defining formula for `canonicalMinimalPresentation`. -/
theorem canonicalMinimalPresentation_def (g : PSL(2, ℤ)) :
    canonicalMinimalPresentation g = (existsUnique_isCanonicalMinimalSeq g).choose := by rfl
/-- Specification of `canonicalMinimalPresentation g`. -/
theorem canonicalMinimalPresentation_spec (g : PSL(2, ℤ)) :
    IsPresentation g (canonicalMinimalPresentation g) ∧
      IsCanonicalMinimalSeq (canonicalMinimalPresentation g) :=
  (existsUnique_isCanonicalMinimalSeq g).choose_spec.1
/-- `canonicalMinimalPresentation g` is a presentation of `g`. -/
theorem isPresentation_canonicalMinimalPresentation (g : PSL(2, ℤ)) :
    IsPresentation g (canonicalMinimalPresentation g) := (canonicalMinimalPresentation_spec g).1
/-- `canonicalMinimalPresentation g` satisfies `IsCanonicalMinimalSeq`. -/
theorem isCanonicalMinimalSeq_canonicalMinimalPresentation (g : PSL(2, ℤ)) :
    IsCanonicalMinimalSeq (canonicalMinimalPresentation g) :=
  (canonicalMinimalPresentation_spec g).2
/-- `canonicalMinimalPresentation g` is a minimal presentation of `g`. -/
theorem isMinimalPresentation_canonicalMinimalPresentation (g : PSL(2, ℤ)) :
    IsMinimalPresentation g (canonicalMinimalPresentation g) :=
  ((isPresentation_and_isCanonicalMinimalSeq_iff g _).mp (canonicalMinimalPresentation_spec g)).1
/-- Evaluating `continuant` on `canonicalMinimalPresentation g` recovers `g`. -/
@[simp, grind =] theorem continuant_canonicalMinimalPresentation (g : PSL(2, ℤ)) :
    continuant (canonicalMinimalPresentation g) = g :=
  (isPresentation_canonicalMinimalPresentation g).continuant_eq
/-- `canonicalMinimalPresentation g` is always nonempty. -/
theorem canonicalMinimalPresentation_ne_nil (g : PSL(2, ℤ)) :
    canonicalMinimalPresentation g ≠ [] := (isPresentation_canonicalMinimalPresentation g).ne_nil
/-- Uniqueness characterization of `canonicalMinimalPresentation`. -/
theorem canonicalMinimalPresentation_eq {g : PSL(2, ℤ)} {c : List ℤ}
    (hp : IsPresentation g c) (hc : IsCanonicalMinimalSeq c) :
    canonicalMinimalPresentation g = c :=
  ((existsUnique_isCanonicalMinimalSeq g).choose_spec.2 c ⟨hp, hc⟩).symm
/-- On any canonical minimal sequence `c`, `canonicalMinimalPresentation (continuant c) = c`. -/
theorem canonicalMinimalPresentation_continuant {c : List ℤ} (hc : IsCanonicalMinimalSeq c) :
    canonicalMinimalPresentation (continuant c) = c :=
  canonicalMinimalPresentation_eq
    (isPresentation_continuant_of_ne_nil ((isCanonicalMinimalSeq_iff c).mp hc).1) hc
private lemma isCanonicalMinimalSeq_of_length_le_two {c : List ℤ} (hne : c ≠ [])
    (hle : c.length ≤ 2) : IsCanonicalMinimalSeq c :=
  (isCanonicalMinimalSeq_iff c).mpr ⟨hne, fun _ hi₁ hi₂ ↦ by omega, fun h ↦ by
    obtain ⟨u, v, hu, hv, l, heq⟩ := (hasInterior232_iff c).mp h
    have hlen := congrArg List.length heq; have := List.length_pos_iff_ne_nil.mpr hu
    have := List.length_pos_iff_ne_nil.mpr hv; simp at hlen; omega⟩
/-- Any pair `[m, 0]` is the canonical minimal presentation of `continuant [m, 0]` (covering the
upper-triangular case `c = 0`). -/
theorem canonicalMinimalPresentation_pair_zero (m : ℤ) :
    canonicalMinimalPresentation (continuant [m, 0]) = [m, 0] :=
  canonicalMinimalPresentation_continuant
    (isCanonicalMinimalSeq_of_length_le_two (by simp) (by simp))
/-- Any singleton `[m]` is the canonical minimal presentation of `continuant [m]`. -/
theorem canonicalMinimalPresentation_singleton (m : ℤ) :
    canonicalMinimalPresentation (continuant [m]) = [m] :=
  canonicalMinimalPresentation_continuant
    (isCanonicalMinimalSeq_of_length_le_two (by simp) (by simp))
/-- For an upper-triangular lift `A ∈ SL(2, ℤ)` (`A 1 0 = 0`), the canonical minimal presentation
of `(A : PSL(2, ℤ))` is `[A 0 0 * A 0 1, 0]`. -/
theorem canonicalMinimalPresentation_mk_of_one_zero_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    canonicalMinimalPresentation (A : PSL(2, ℤ)) = [A 0 0 * A 0 1, 0] := by
  rw [mk_eq_continuant_pair_zero_of_eq_zero A hc, canonicalMinimalPresentation_pair_zero]

/-! ### 2. Complete Minimality Criteria and Interior `±2` Flips (``) -/

/-- Master minimality characterization: `c` is a minimal presentation of `g ∈ PSL(2, ℤ)` if and
only if `c` presents `g` and satisfies `IsMinimalSeq c`. -/
theorem isMinimalPresentation_iff_isMinimalSeq (g : PSL(2, ℤ)) (c : List ℤ) :
    IsMinimalPresentation g c ↔ IsPresentation g c ∧ IsMinimalSeq c := by
  refine ⟨fun h ↦ ⟨((isMinimalPresentation_iff g c).mp h).1, h.isMinimalSeq⟩, fun ⟨hp, hms⟩ ↦ ?_⟩
  by_cases hneg : ∃ i, ∃ (_ : 0 < i) (_ : i + 1 < c.length), c[i] = -2
  · obtain ⟨c', hcan', hcont', hlen', _⟩ :=
      exists_isCanonicalMinimalSeq_of_has_interior_neg_two hms hneg
    have hmin' := (isMinimalPresentation_iff _ _).mp hcan'.isMinimalPresentation
    exact (isMinimalPresentation_iff g c).mpr ⟨hp, fun d hd ↦ hlen' ▸ hmin'.2 d
      ((isPresentation_iff _ _).mpr
        ⟨hd.ne_nil, hd.continuant_eq.trans (hp.continuant_eq.symm.trans hcont'.symm)⟩)⟩
  · push Not at hneg; have hms' := (isMinimalSeq_iff c).mp hms
    have hcan : IsCanonicalMinimalSeq c := (isCanonicalMinimalSeq_iff c).mpr
      ⟨hms'.1, fun i hi₁ hi₂ ↦ by
        have hge := hms'.2.1 i hi₁ hi₂; have hne := hneg i hi₁ hi₂; rw [le_abs] at hge; omega,
        hms'.2.2.1⟩
    exact hp.continuant_eq ▸ hcan.isMinimalPresentation

/-- A single interior `±2` sign flip replacing `[a, 2, b]` with `[a - 1, -2, b - 1]` or replacing
`[a, -2, b]` with `[a + 1, 2, b + 1]` inside a surrounding context `u ++ _ ++ v`. -/
inductive InteriorTwoFlip : List ℤ → List ℤ → Prop
  | twoToNegTwo (u v : List ℤ) (a b : ℤ) :
      InteriorTwoFlip (u ++ [a, 2, b] ++ v) (u ++ [a - 1, -2, b - 1] ++ v)
  | negTwoToTwo (u v : List ℤ) (a b : ℤ) :
      InteriorTwoFlip (u ++ [a, -2, b] ++ v) (u ++ [a + 1, 2, b + 1] ++ v)
/-- `InteriorTwoFlip` is symmetric. -/
theorem InteriorTwoFlip.symm {c₁ c₂ : List ℤ} (h : InteriorTwoFlip c₁ c₂) :
    InteriorTwoFlip c₂ c₁ := by cases h with
  | twoToNegTwo u v a b =>
    simpa [sub_add_cancel] using InteriorTwoFlip.negTwoToTwo u v (a - 1) (b - 1)
  | negTwoToTwo u v a b =>
    simpa [add_sub_cancel_right] using InteriorTwoFlip.twoToNegTwo u v (a + 1) (b + 1)
/-- Every interior `±2` sign flip preserves the represented element of `PSL(2, ℤ)`. -/
theorem InteriorTwoFlip.continuant_eq {c₁ c₂ : List ℤ} (h : InteriorTwoFlip c₁ c₂) :
    continuant c₁ = continuant c₂ := by cases h with
  | twoToNegTwo u v a b => simpa [List.append_assoc] using continuant_append_replicate_two u v a b 1
  | negTwoToTwo u v a b =>
    simpa [List.append_assoc] using continuant_append_replicate_neg_two u v a b 1
/-- Every interior `±2` sign flip preserves sequence length. -/
theorem InteriorTwoFlip.length_eq {c₁ c₂ : List ℤ} (h : InteriorTwoFlip c₁ c₂) :
    c₁.length = c₂.length := by cases h <;> simp
/-- The left-hand sequence of an `InteriorTwoFlip` is nonempty. -/
theorem InteriorTwoFlip.ne_nil_left {c₁ c₂ : List ℤ} (h : InteriorTwoFlip c₁ c₂) : c₁ ≠ [] := by
  cases h <;> simp
/-- The right-hand sequence of an `InteriorTwoFlip` is nonempty. -/
theorem InteriorTwoFlip.ne_nil_right {c₁ c₂ : List ℤ} (h : InteriorTwoFlip c₁ c₂) : c₂ ≠ [] := by
  cases h <;> simp

private lemma split_interior_index {c : List ℤ} {i : ℕ} (hi₁ : 0 < i) (hi₂ : i + 1 < c.length) :
    c = c.take (i - 1) ++ [c[i - 1], c[i], c[i + 1]] ++ c.drop (i + 2) := by
  have hd0 : c.drop (i - 1) = c[i - 1] :: c.drop i := by
    simpa [Nat.sub_add_cancel hi₁] using List.drop_eq_getElem_cons (l := c) (i := i - 1) (by omega)
  conv_lhs => rw [← List.take_append_drop (i - 1) c, hd0,
    List.drop_eq_getElem_cons (l := c) (i := i) (by omega),
    List.drop_eq_getElem_cons (l := c) (i := i + 1) hi₂]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- A minimal presentation `c` of `g ∈ PSL(2, ℤ)` is the unique minimal presentation of `g` if and
only if every interior entry `c[i]` (`0 < i`, `i + 1 < c.length`) satisfies `3 ≤ |c[i]|`. -/
theorem existsUnique_isMinimalPresentation_iff (g : PSL(2, ℤ)) {c : List ℤ}
    (hc : IsMinimalPresentation g c) :
    (∀ c', IsMinimalPresentation g c' → c' = c) ↔
      ∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 3 ≤ |c[i]| := by
  have hc' := (isMinimalPresentation_iff g c).mp hc
  have hms := (isMinimalSeq_iff c).mp hc.isMinimalSeq
  refine ⟨fun huniq i hi₁ hi₂ ↦ by_contra fun hlt ↦ ?_, fun h3 c' hmin' ↦ ?_⟩
  · have hge := hms.2.1 i hi₁ hi₂; have hsp := split_interior_index hi₁ hi₂
    set u := c.take (i - 1); set a := c[i - 1]; set b := c[i + 1]; set v := c.drop (i + 2)
    have hu_len : u.length = i - 1 := by simp [u]; omega
    have hmid (a' y' b' : ℤ) : (u ++ [a', y', b'] ++ v)[i]? = some y' := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem?_append_right (by omega), hu_len, show i - (i - 1) = 1 by omega]; rfl
    have hstep : ∃ d, InteriorTwoFlip c d ∧ d[i]? ≠ some c[i] := by
      rcases (show c[i] = 2 ∨ c[i] = -2 by rw [le_abs] at hge; rw [not_le, abs_lt] at hlt; omega)
        with h2 | hm2
      · exact ⟨u ++ [a - 1, -2, b - 1] ++ v,
          by rw [hsp, h2]; exact .twoToNegTwo u v a b, by rw [hmid]; simp [h2]⟩
      · exact ⟨u ++ [a + 1, 2, b + 1] ++ v,
          by rw [hsp, hm2]; exact .negTwoToTwo u v a b, by rw [hmid]; simp [hm2]⟩
    obtain ⟨d, hfl, hne⟩ := hstep
    have hd : IsMinimalPresentation g d := (isMinimalPresentation_iff g d).mpr
      ⟨(isPresentation_iff g d).mpr
        ⟨hfl.ne_nil_right, hfl.continuant_eq.symm.trans hc'.1.continuant_eq⟩,
        fun e he ↦ hfl.length_eq ▸ hc'.2 e he⟩
    exact hne (by rw [huniq d hd, List.getElem?_eq_getElem (by omega)])
  · have hp' := ((isMinimalPresentation_iff g c').mp hmin').1
    have hcan : IsCanonicalMinimalSeq c := (isCanonicalMinimalSeq_iff c).mpr
      ⟨hc'.1.ne_nil, fun i hi₁ hi₂ ↦ by have := h3 i hi₁ hi₂; rw [le_abs] at this; omega, hms.2.2.1⟩
    by_cases hneg : ∃ i, ∃ (_ : 0 < i) (_ : i + 1 < c'.length), c'[i] = -2
    · obtain ⟨c'', hcan'', hcont'', _, j, hj₁, hj₂, hj2⟩ :=
        exists_isCanonicalMinimalSeq_of_has_interior_neg_two hmin'.isMinimalSeq hneg
      have heq := eq_of_isCanonicalMinimalSeq_of_continuant_eq hcan'' hcan
        (hcont''.trans (hp'.continuant_eq.trans hc'.1.continuant_eq.symm))
      subst heq; have := h3 j hj₁ hj₂; rw [hj2] at this; norm_num at this
    · push Not at hneg
      exact eq_of_isCanonicalMinimalSeq_of_continuant_eq
        ((isPresentation_and_isCanonicalMinimalSeq_iff g c').mpr ⟨hmin', hneg⟩).2 hcan
        (hp'.continuant_eq.trans hc'.1.continuant_eq.symm)

private lemma reflTransGen_interiorTwoFlip_symm {c₁ c₂ : List ℤ}
    (h : Relation.ReflTransGen InteriorTwoFlip c₁ c₂) :
    Relation.ReflTransGen InteriorTwoFlip c₂ c₁ :=
  h.rec .refl fun _ hst ih ↦ (Relation.ReflTransGen.single hst.symm).trans ih
private lemma reflTransGen_interiorTwoFlip_props {c₁ c₂ : List ℤ}
    (h : Relation.ReflTransGen InteriorTwoFlip c₁ c₂) :
    continuant c₁ = continuant c₂ ∧ c₁.length = c₂.length ∧ (c₁ ≠ [] ↔ c₂ ≠ []) :=
  h.rec ⟨rfl, rfl, Iff.rfl⟩ fun _ hst ih ↦
    ⟨ih.1.trans hst.continuant_eq, ih.2.1.trans hst.length_eq,
      ih.2.2.trans ⟨fun _ ↦ hst.ne_nil_right, fun _ ↦ hst.ne_nil_left⟩⟩
private def interiorNegWeight (c : List ℤ) : ℕ :=
  ((c.drop 1).dropLast.map fun x : ℤ ↦ (-x).toNat).sum
private lemma interiorNegWeight_flip_lt (u v : List ℤ) (a b : ℤ) :
    interiorNegWeight (u ++ [a + 1, 2, b + 1] ++ v) <
      interiorNegWeight (u ++ [a, -2, b] ++ v) := by
  have hmid (x y z : ℤ) : ((u ++ [x, y, z] ++ v).drop 1).dropLast =
      (if u = [] then [] else u.tail ++ [x]) ++ [y] ++
        (if v = [] then [] else [z] ++ v.dropLast) := by
    rw [show (u ++ [x, y, z] ++ v).drop 1 =
      (if u = [] then [] else u.tail ++ [x]) ++ [y, z] ++ v by cases u <;> simp [List.append_assoc]]
    rcases v with _ | ⟨_, _⟩ <;> simp [List.dropLast_append_of_ne_nil, List.append_assoc]
  simp only [interiorNegWeight, hmid, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have hu : ((if u = [] then [] else u.tail ++ [a + 1]).map fun x : ℤ ↦ (-x).toNat).sum ≤
      ((if u = [] then [] else u.tail ++ [a]).map fun x : ℤ ↦ (-x).toNat).sum := by
    split_ifs <;> simp; omega
  have hv : ((if v = [] then [] else [b + 1] ++ v.dropLast).map fun x : ℤ ↦ (-x).toNat).sum ≤
      ((if v = [] then [] else [b] ++ v.dropLast).map fun x : ℤ ↦ (-x).toNat).sum := by
    split_ifs <;> simp; omega
  omega
private lemma exists_reflTransGen_interiorTwoFlip_to_canonical {g : PSL(2, ℤ)} {c : List ℤ}
    (hc : IsMinimalPresentation g c) :
    ∃ c₀ : List ℤ, IsCanonicalMinimalSeq c₀ ∧ continuant c₀ = g ∧
      Relation.ReflTransGen InteriorTwoFlip c c₀ := by
  suffices ∀ s d, IsMinimalPresentation g d → interiorNegWeight d = s →
      ∃ d₀, IsCanonicalMinimalSeq d₀ ∧ continuant d₀ = g ∧
        Relation.ReflTransGen InteriorTwoFlip d d₀ from this (interiorNegWeight c) c hc rfl
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
    intro d hd hsum; have hd' := (isMinimalPresentation_iff g d).mp hd
    if hneg : ∃ i, ∃ (_ : 0 < i) (_ : i + 1 < d.length), d[i] = -2 then
      obtain ⟨i, hi₁, hi₂, hi⟩ := hneg; have hsp := split_interior_index hi₁ hi₂
      set u := d.take (i - 1); set a := d[i - 1]; set b := d[i + 1]; set v := d.drop (i + 2)
      set d₁ := u ++ [a + 1, 2, b + 1] ++ v
      have hstep : InteriorTwoFlip d d₁ := by rw [hsp, hi]; exact .negTwoToTwo u v a b
      have hd₁ : IsMinimalPresentation g d₁ := (isMinimalPresentation_iff g d₁).mpr
        ⟨(isPresentation_iff g d₁).mpr
          ⟨hstep.ne_nil_right, hstep.continuant_eq.symm.trans hd'.1.continuant_eq⟩,
          fun e he ↦ hstep.length_eq ▸ hd'.2 e he⟩
      obtain ⟨d₀, hcan₀, hcont₀, hpath⟩ :=
        ih _ (by rw [← hsum, hsp, hi]; exact interiorNegWeight_flip_lt u v a b) d₁ hd₁ rfl
      exact ⟨d₀, hcan₀, hcont₀, .head hstep hpath⟩
    else
      push Not at hneg
      exact ⟨d, ((isPresentation_and_isCanonicalMinimalSeq_iff g d).mpr ⟨hd, hneg⟩).2,
        hd'.1.continuant_eq, .refl⟩

/-- Minimal presentation equivalence: given any minimal presentation `c` of `g ∈ PSL(2, ℤ)`,
another sequence `c'` is a minimal presentation of `g` if and only if `c'` is reachable from `c`
by finitely many interior `±2` sign flips (`InteriorTwoFlip`). -/
theorem isMinimalPresentation_iff_reflTransGen_interiorTwoFlip {g : PSL(2, ℤ)} {c : List ℤ}
    (hc : IsMinimalPresentation g c) (c' : List ℤ) :
    IsMinimalPresentation g c' ↔ Relation.ReflTransGen InteriorTwoFlip c c' := by
  refine ⟨fun hc' ↦ ?_, fun hpath ↦ ?_⟩
  · obtain ⟨c₀, hcan₀, hcont₀, hpath⟩ := exists_reflTransGen_interiorTwoFlip_to_canonical hc
    obtain ⟨c₀', hcan₀', hcont₀', hpath'⟩ := exists_reflTransGen_interiorTwoFlip_to_canonical hc'
    have heq :=
      eq_of_isCanonicalMinimalSeq_of_continuant_eq hcan₀ hcan₀' (hcont₀.trans hcont₀'.symm)
    exact hpath.trans (heq ▸ reflTransGen_interiorTwoFlip_symm hpath')
  · have hc' := (isMinimalPresentation_iff g c).mp hc
    obtain ⟨hcont, hlen, hne⟩ := reflTransGen_interiorTwoFlip_props hpath
    exact (isMinimalPresentation_iff g c').mpr
      ⟨(isPresentation_iff g c').mpr ⟨hne.mp hc'.1.ne_nil, hcont.symm.trans hc'.1.continuant_eq⟩,
        fun d hd ↦ hlen ▸ hc'.2 d hd⟩

private lemma isMinimalSeq_five {a x y z b : ℤ} (hx : 2 ≤ |x|) (hy : 2 ≤ |y|) (hz : 2 ≤ |z|)
    (h2 : ¬ (x = 2 ∧ y = 2) ∧ ¬ (y = 2 ∧ z = 2) ∧ ¬ (x = 2 ∧ y = 3 ∧ z = 2))
    (hm2 : ¬ (x = -2 ∧ y = -2) ∧ ¬ (y = -2 ∧ z = -2) ∧ ¬ (x = -2 ∧ y = -3 ∧ z = -2)) :
    IsMinimalSeq [a, x, y, z, b] := by
  have hrun (e m : ℤ) (h : ¬ (x = e ∧ y = e) ∧ ¬ (y = e ∧ z = e) ∧ ¬ (x = e ∧ y = m ∧ z = e)) :
      ¬ ∃ u v : List ℤ, u ≠ [] ∧ v ≠ [] ∧ ∃ l : ℕ,
        [a, x, y, z, b] = u ++ [e] ++ List.replicate l m ++ [e] ++ v := by
    rintro ⟨u, v, hu, hv, l, heq⟩; have hlen := congrArg List.length heq
    have := List.length_pos_iff_ne_nil.mpr hu; have := List.length_pos_iff_ne_nil.mpr hv
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hlen
    rcases l with _ | _ | l
    · rcases (show u.length = 1 ∨ u.length = 2 by omega) with h1 | h2'
      · obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp h1
        simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_nil,
          List.cons.injEq] at heq
        exact h.1 ⟨heq.2.1, heq.2.2.1⟩
      · obtain ⟨_, _, rfl⟩ := List.length_eq_two.mp h2'
        simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_nil,
          List.cons.injEq] at heq
        exact h.2.1 ⟨heq.2.2.1, heq.2.2.2.1⟩
    · obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 by omega)
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.cons.injEq] at heq
      exact h.2.2 ⟨heq.2.1, heq.2.2.1, heq.2.2.2.1⟩
    · omega
  refine (isMinimalSeq_iff _).mpr ⟨by simp, fun i hi₁ hi₂ ↦ ?_,
    fun h ↦ hrun 2 3 h2 ((hasInterior232_iff _).mp h),
    fun h ↦ hrun (-2) (-3) hm2 ((hasInteriorNeg232_iff _).mp h)⟩
  have := (by simp at hi₂; omega : i < 4); interval_cases i <;> simpa
/-- Every five-entry sequence `[a, 2, 4, 2, b]` satisfies `IsMinimalSeq`. -/
theorem isMinimalSeq_two_four_two (a b : ℤ) : IsMinimalSeq [a, 2, 4, 2, b] :=
  isMinimalSeq_five (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
/-- Interior `±2` sign-flip identities for `[a, 2, 4, 2, b]`. -/
theorem continuant_two_four_two_flips (a b : ℤ) :
    continuant [a, 2, 4, 2, b] = continuant [a - 1, -2, 2, -2, b - 1] ∧
      continuant [a, 2, 4, 2, b] = continuant [a - 1, -3, -2, -3, b - 1] := by
  have h12 : continuant [a, 2, 4, 2, b] = continuant [a - 1, -2, 2, -2, b - 1] :=
    (show InteriorTwoFlip [a, 2, 4, 2, b] [a - 1, -2, 3, 2, b] by
      simpa using InteriorTwoFlip.twoToNegTwo [] [2, b] a 4).continuant_eq.trans
    (show InteriorTwoFlip [a - 1, -2, 3, 2, b] [a - 1, -2, 2, -2, b - 1] by
      simpa using InteriorTwoFlip.twoToNegTwo [a - 1, -2] [] 3 b).continuant_eq
  exact ⟨h12, h12.trans (show InteriorTwoFlip [a - 1, -2, 2, -2, b - 1]
    [a - 1, -3, -2, -3, b - 1] by simpa using InteriorTwoFlip.twoToNegTwo [a - 1] [b - 1] (-2) (-2)
    ).continuant_eq⟩
/-- All three flip variants of `[a, 2, 4, 2, b]` are minimal presentations of the same element. -/
theorem isMinimalPresentation_two_four_two (a b : ℤ) :
    let g := continuant [a, 2, 4, 2, b]
    IsMinimalPresentation g [a, 2, 4, 2, b] ∧
      IsMinimalPresentation g [a - 1, -2, 2, -2, b - 1] ∧
      IsMinimalPresentation g [a - 1, -3, -2, -3, b - 1] := by
  intro g
  have hm := (isMinimalPresentation_iff_isMinimalSeq g _).mpr
    ⟨isPresentation_continuant_of_ne_nil (by simp), isMinimalSeq_two_four_two a b⟩
  have hm' := (isMinimalPresentation_iff g _).mp hm
  obtain ⟨hf1, hf2⟩ := continuant_two_four_two_flips a b
  exact ⟨hm, (isMinimalPresentation_iff g _).mpr
      ⟨(isPresentation_iff g _).mpr ⟨by simp, hf1.symm⟩, fun d hd ↦ by simpa using hm'.2 d hd⟩,
    (isMinimalPresentation_iff g _).mpr
      ⟨(isPresentation_iff g _).mpr ⟨by simp, hf2.symm⟩, fun d hd ↦ by simpa using hm'.2 d hd⟩⟩
/-- Every five-entry sequence `[a, -2, -4, -2, b]` satisfies `IsMinimalSeq`. -/
theorem isMinimalSeq_neg_two_neg_four_neg_two (a b : ℤ) : IsMinimalSeq [a, -2, -4, -2, b] :=
  isMinimalSeq_five (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
/-- Interior `±2` sign-flip identities for `[a, -2, -4, -2, b]`. -/
theorem continuant_neg_two_neg_four_neg_two_flips (a b : ℤ) :
    continuant [a, -2, -4, -2, b] = continuant [a + 1, 2, -2, 2, b + 1] ∧
      continuant [a, -2, -4, -2, b] = continuant [a + 1, 3, 2, 3, b + 1] := by
  have h12 : continuant [a, -2, -4, -2, b] = continuant [a + 1, 2, -2, 2, b + 1] :=
    (show InteriorTwoFlip [a, -2, -4, -2, b] [a + 1, 2, -3, -2, b] by
      simpa using InteriorTwoFlip.negTwoToTwo [] [-2, b] a (-4)).continuant_eq.trans
    (show InteriorTwoFlip [a + 1, 2, -3, -2, b] [a + 1, 2, -2, 2, b + 1] by
      simpa using InteriorTwoFlip.negTwoToTwo [a + 1, 2] [] (-3) b).continuant_eq
  exact ⟨h12, h12.trans (show InteriorTwoFlip [a + 1, 2, -2, 2, b + 1]
    [a + 1, 3, 2, 3, b + 1] by simpa using InteriorTwoFlip.negTwoToTwo [a + 1] [b + 1] 2 2
    ).continuant_eq⟩

/-! ### 3. Local Confluence Identities from the Proof of Theorem 4.9 -/

/-- Local confluence for two adjacent `(2, 3^k, 2)` and `(2, 3^l, 2)` blocks: their continuant
equals that of `[a - 1] ++ (-3)^k ++ [-4] ++ (-3)^l ++ [b - 1]`. -/
theorem continuant_two_threes_two_threes_two (a b : ℤ) (k l : ℕ) :
    continuant ([a, 2] ++ List.replicate k 3 ++ [2] ++ List.replicate l 3 ++ [2, b]) =
      continuant
        ([a - 1] ++ List.replicate k (-3) ++ [-4] ++ List.replicate l (-3) ++ [b - 1]) := by
  cases l with
  | zero =>
    have h1 := continuant_append_two_threes_two ([] : List ℤ) [b] a 2 k
    have h2 := (continuant_append_pair_eq_add_one ([a - 1] ++ List.replicate k (-3)) []
      (-4 : ℤ) (b - 1)).symm
    rw [List.replicate_succ'] at h1
    simp only [List.nil_append, List.append_nil, List.replicate_zero, List.append_assoc,
      List.cons_append] at h1 h2 ⊢
    rw [h1]; simpa [sub_add_cancel] using h2
  | succ l' =>
    have h1 := continuant_append_two_threes_two ([] : List ℤ) (List.replicate l' 3 ++ [2, b]) a 3 k
    have h2 := continuant_append_two_threes_two ([a - 1] ++ List.replicate k (-3)) [] (-3) b l'
    rw [List.replicate_succ'] at h1
    simp only [List.nil_append, List.append_nil, List.replicate_succ, List.append_assoc,
      List.cons_append] at h1 h2 ⊢
    rw [h1]; exact h2

/-- Local confluence identity `M(a, 2^k, 3, 2^l, b) = M(a - 1, -(k + 2), -(l + 2), b - 1)`. -/
theorem continuant_twos_three_twos (a b : ℤ) (k l : ℕ) :
    continuant ([a] ++ List.replicate k 2 ++ [3] ++ List.replicate l 2 ++ [b]) =
      continuant [a - 1, -((k : ℤ) + 2), -((l : ℤ) + 2), b - 1] := by
  have h1 := continuant_append_replicate_two ([] : List ℤ) (List.replicate l 2 ++ [b]) a 3 k
  have h2 := continuant_append_replicate_two ([a - 1] : List ℤ) [] (-((k : ℤ) + 1)) b (l + 1)
  simp only [List.nil_append, List.append_nil, List.replicate_succ, List.append_assoc,
    List.cons_append] at h1 h2 ⊢
  rw [h1, show (3 : ℤ) - 1 = 2 by norm_num, h2]
  exact congrArg continuant (by
    simp only [List.cons.injEq, Nat.cast_add, Nat.cast_one, true_and, and_true]; omega)

/-- Local confluence identity `M(a, 2, 3^k, 2^l, b) = M(a - 1, (-3)^k, -(l + 2), b - 1)` for all
`k, l : ℕ`. -/
theorem continuant_two_threes_twos (a b : ℤ) (k l : ℕ) :
    continuant ([a, 2] ++ List.replicate k 3 ++ List.replicate l 2 ++ [b]) =
      continuant ([a - 1] ++ List.replicate k (-3) ++ [-((l : ℤ) + 2), b - 1]) := by
  rcases l with _ | _ | m
  · induction k generalizing a with
    | zero => simpa using continuant_append_replicate_two ([] : List ℤ) [] a b 1
    | succ k ih =>
      have h1 := continuant_append_replicate_two ([] : List ℤ) (List.replicate k 3 ++ [b]) a 3 1
      rw [List.replicate_one] at h1
      simp only [List.nil_append, List.replicate_zero, List.replicate_succ, List.append_assoc,
        List.cons_append] at h1 ⊢
      rw [h1]; have h2 := ih (-2)
      simp only [List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append] at h2
      have h3 : continuant ([a - 1] ++ (-2 :: 2 :: (List.replicate k 3 ++ [b]))) =
          continuant ([a - 1] ++ (-3 :: (List.replicate k (-3) ++ [-2, b - 1]))) := by
        simp only [continuant_append]; exact congrArg (continuant [a - 1] * ·) (by simpa using h2)
      simpa [List.append_assoc] using h3
  · simpa [List.replicate_succ', List.append_assoc] using
      continuant_append_two_threes_two ([] : List ℤ) [] a b k
  · have h1 := continuant_append_two_threes_two ([] : List ℤ) (List.replicate m 2 ++ [b]) a 2 k
    have h2 := continuant_append_replicate_two ([a - 1] ++ List.replicate (k + 1) (-3)) [] 1 b m
    have h3 := continuant_append_zero_collapse ([a - 1] ++ List.replicate k (-3)) [b - 1]
      (-3 : ℤ) (-((m : ℤ) + 1))
    rw [List.replicate_succ'] at h1 h2
    simp only [List.nil_append, List.append_nil, List.replicate_succ, List.append_assoc,
      List.cons_append] at h1 h2 h3 ⊢
    rw [h1, show (2 : ℤ) - 1 = 1 by norm_num, h2, show (1 : ℤ) - 1 = 0 by norm_num, h3]
    exact congrArg continuant (by
      simp only [List.cons.injEq, true_and]; congr 1
      simp only [List.cons.injEq, Nat.cast_add, Nat.cast_one, and_true]; omega)

private lemma continuant_append_zero_zero (u : List ℤ) :
    continuant (u ++ [0, 0]) = continuant u := by
  rw [continuant_append, continuant_zero_zero, mul_one]
/-- Tail reduction identity `M(a, 2, 3^k, 2, 1, 0) = M(a - 1, (-3)^(k + 1))`. -/
theorem continuant_two_threes_two_one_zero (a : ℤ) (k : ℕ) :
    continuant ([a, 2] ++ List.replicate k 3 ++ [2, 1, 0]) =
      continuant ([a - 1] ++ List.replicate (k + 1) (-3)) := by
  have h1 := continuant_append_two_threes_two ([] : List ℤ) [0] a 1 k
  simp only [List.nil_append, sub_self, List.append_assoc, List.cons_append] at h1 ⊢
  rw [h1]; simpa [List.append_assoc] using
    continuant_append_zero_zero ([a - 1] ++ List.replicate (k + 1) (-3))
/-- Tail reduction identity `M(a, 2^k, 1, 0) = M(a - 1, -(k + 1))`. -/
theorem continuant_twos_one_zero (a : ℤ) (k : ℕ) :
    continuant ([a] ++ List.replicate k 2 ++ [1, 0]) = continuant [a - 1, -((k : ℤ) + 1)] := by
  simpa [sub_add_cancel] using (continuant_append_pair_neg_succ ([] : List ℤ) (a - 1) k).symm
/-- Tail reduction identity `M(a, 2, 3^k, 2, -1, 0) = M(a, 2, 3^(k + 1), 1)`. -/
theorem continuant_two_threes_two_neg_one_zero (a : ℤ) (k : ℕ) :
    continuant ([a, 2] ++ List.replicate k 3 ++ [2, -1, 0]) =
      continuant ([a, 2] ++ List.replicate (k + 1) 3 ++ [1]) := by
  simpa [List.replicate_succ', List.append_assoc] using
    (continuant_append_pair_eq_sub_one ([a, 2] ++ List.replicate k 3) [] (3 : ℤ) 1).symm
/-- Tail reduction identity `M(a, 2^(k + 1), -1, 0) = M(a - 1, -(k + 1), 2, 1)`. -/
theorem continuant_twos_neg_one_zero (a : ℤ) (k : ℕ) :
    continuant ([a] ++ List.replicate (k + 1) 2 ++ [-1, 0]) =
      continuant [a - 1, -((k : ℤ) + 1), 2, 1] := by
  have h1 := continuant_append_replicate_two ([] : List ℤ) [0] a (-1) (k + 1)
  have h2 := continuant_append_replicate_neg_two ([a - 1] : List ℤ) [] (-((k + 1 : ℕ) + 1 : ℤ)) 0 1
  simp only [List.nil_append, List.append_nil, List.replicate_one, List.append_assoc,
    List.cons_append] at h1 h2 ⊢
  rw [h1, show (-1 : ℤ) - 1 = -2 by norm_num, h2]
  exact congrArg continuant (by
    simp only [List.cons.injEq, Nat.cast_add, Nat.cast_one, true_and, and_true]; omega)
/-- Tail reduction identity `M(a, 2, 3^k, 2, -2, 0) = M(a - 1, (-3)^(k + 2), 0)`. -/
theorem continuant_two_threes_two_neg_two_zero (a : ℤ) (k : ℕ) :
    continuant ([a, 2] ++ List.replicate k 3 ++ [2, -2, 0]) =
      continuant ([a - 1] ++ List.replicate (k + 2) (-3) ++ [0]) := by
  simpa [List.replicate_succ', List.append_assoc] using
    continuant_append_two_threes_two ([] : List ℤ) [0] a (-2) k
/-- Tail reduction identity `M(a, 2^(k + 1), -2, 0) = M(a - 1, -(k + 2), -3, 0)`. -/
theorem continuant_twos_neg_two_zero (a : ℤ) (k : ℕ) :
    continuant ([a] ++ List.replicate (k + 1) 2 ++ [-2, 0]) =
      continuant [a - 1, -((k : ℤ) + 2), -3, 0] := by
  have h := continuant_append_replicate_two ([] : List ℤ) [0] a (-2) (k + 1)
  simp only [List.nil_append, List.append_assoc, List.cons_append] at h ⊢
  rw [h]; exact congrArg continuant (by
    simp only [List.cons.injEq, Nat.cast_add, Nat.cast_one, true_and, and_true]; omega)

/-! ### 4. Worked Examples: Example 4.10(a)–(e) (`06_Minimality.tex` lines 316–337) -/

private lemma mk_eq_continuant_of_sl_eq {A : SL(2, ℤ)} {c : List ℤ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.continuant c) :
    (A : PSL(2, ℤ)) = continuant c := by
  rw [← mk_continuant]
  exact congrArg QuotientGroup.mk (Subtype.ext (h.trans (SpecialLinearGroup.coe_continuant c).symm))
private lemma not_hasInterior232_of_subsingleton_two {c : List ℤ}
    (h : ∀ i j (_ : 0 < i) (_ : i + 1 < c.length) (_ : 0 < j) (_ : j + 1 < c.length),
      c[i] = 2 → c[j] = 2 → i = j) : ¬ HasInterior232 c := by
  intro h232; obtain ⟨u, v, hu, hv, l, rfl⟩ := (hasInterior232_iff c).mp h232
  have hu' := List.length_pos_iff_ne_nil.mpr hu; have hv' := List.length_pos_iff_ne_nil.mpr hv
  have hs : (u ++ [2] ++ List.replicate l 3 ++ [2] ++ v)[u.length]? = some 2 := by
    simp [List.append_assoc]
  have ht : (u ++ [2] ++ List.replicate l 3 ++ [2] ++ v)[u.length + l + 1]? = some 2 := by
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.getElem?_append_right (by omega : u.length ≤ u.length + l + 1),
      show u.length + l + 1 - u.length = l + 1 by omega, List.getElem?_cons_succ]; simp
  have := h u.length (u.length + l + 1) hu' (by simp) (by omega) (by simp; omega)
    (Option.some.inj ((List.getElem?_eq_getElem (by simp)).symm.trans hs))
    (Option.some.inj ((List.getElem?_eq_getElem (by simp; omega)).symm.trans ht))
  omega
private lemma unique_minimal_of_interior_ge_three {g : PSL(2, ℤ)} {c : List ℤ}
    (hp : IsPresentation g c) (h3 : ∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 3 ≤ |c[i]|) :
    IsMinimalPresentation g c ∧ canonicalMinimalPresentation g = c ∧
      ∀ c', IsMinimalPresentation g c' → c' = c := by
  have hcan : IsCanonicalMinimalSeq c := (isCanonicalMinimalSeq_iff c).mpr
    ⟨hp.ne_nil, fun i hi₁ hi₂ ↦ by have := h3 i hi₁ hi₂; rw [le_abs] at this; omega,
      not_hasInterior232_of_subsingleton_two fun i _ hi₁ hi₂ _ _ hi _ ↦ by
        have := h3 i hi₁ hi₂; rw [hi] at this; norm_num at this⟩
  have hmin := hp.continuant_eq ▸ hcan.isMinimalPresentation
  exact ⟨hmin, canonicalMinimalPresentation_eq hp hcan,
    (existsUnique_isMinimalPresentation_iff g hmin).mpr h3⟩
private lemma isNCFPresentation_of_eq {g : PSL(2, ℤ)} {c : List ℤ} (hge : 2 ≤ c.length)
    (hlast : c.getLast? = some 0) (heq : g = continuant c)
    (hmid : ∀ i (hi : i + 2 < c.length), 1 ≤ i → 2 ≤ c[i]) : IsNCFPresentation g c :=
  (isNCFPresentation_iff _ _).mpr
    ⟨(isPresentation_iff _ _).mpr ⟨List.ne_nil_of_length_pos (by omega), heq.symm⟩,
      (isNCFNormalSeq_iff _).mpr ⟨hge, hlast, hmid⟩⟩
private lemma nonunique_minimal_of_flips {g : PSL(2, ℤ)} {c c' : List ℤ} (heq : g = continuant c)
    (hne_c : c ≠ []) (hdom : ∀ i (_ : 0 < i) (hi₂ : i + 1 < c.length), 2 ≤ c[i] ∨ c[i] ≤ -3)
    (hsub : ∀ i j (_ : 0 < i) (_ : i + 1 < c.length) (_ : 0 < j) (_ : j + 1 < c.length),
      c[i] = 2 → c[j] = 2 → i = j)
    (hflips : Relation.ReflTransGen InteriorTwoFlip c c') (hne : c' ≠ c) :
    IsMinimalPresentation g c ∧ canonicalMinimalPresentation g = c ∧
      IsMinimalPresentation g c' ∧ ¬ ∀ d, IsMinimalPresentation g d → d = c := by
  have hcan : IsCanonicalMinimalSeq c := (isCanonicalMinimalSeq_iff c).mpr
    ⟨hne_c, hdom, not_hasInterior232_of_subsingleton_two hsub⟩
  have hmin1 := heq ▸ hcan.isMinimalPresentation
  have hmin2 := (isMinimalPresentation_iff_reflTransGen_interiorTwoFlip hmin1 c').mpr hflips
  have hcan_eq := canonicalMinimalPresentation_eq ((isPresentation_iff _ _).mpr ⟨hne_c, heq.symm⟩)
    hcan
  exact ⟨hmin1, hcan_eq, hmin2, fun huniq ↦ hne (huniq c' hmin2)⟩

/-- `A = [[503, 152], [182, 55]]` has NCF presentation `[3, 5, 2, 2, 2, 5, 2, 2, 1, 0]` and unique
minimal presentation `[3, 4, -4, 3, -3]`. -/
theorem minimalPresentation_example_a :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![503, 152], ![182, 55]], by decide⟩
    let g : PSL(2, ℤ) := (A : PSL(2, ℤ))
    g = continuant [3, 4, -5, -1, 2, -3] ∧ IsNCFPresentation g [3, 5, 2, 2, 2, 5, 2, 2, 1, 0] ∧
      g = continuant [3, 4, -4, 3, -3] ∧ IsMinimalPresentation g [3, 4, -4, 3, -3] ∧
      canonicalMinimalPresentation g = [3, 4, -4, 3, -3] ∧
      ∀ c', IsMinimalPresentation g c' → c' = [3, 4, -4, 3, -3] := by
  intro A g
  have h2 : g = continuant [3, 4, -4, 3, -3] := mk_eq_continuant_of_sl_eq (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.singleContinuant_mul])
  have hncf_eq : g = continuant [3, 5, 2, 2, 2, 5, 2, 2, 1, 0] :=
    h2.trans ((continuant_append_zero_zero _).symm.trans
      ((show continuant [3, 4, -4, 4, 2, 2, 1, 0] = continuant [3, 4, -4, 3, -3, 0, 0] by
          simpa using continuant_append_replicate_two [3, 4, -4] [0] (4 : ℤ) 1 2).symm.trans
        (show continuant [3, 5, 2, 2, 2, 5, 2, 2, 1, 0] = continuant [3, 4, -4, 4, 2, 2, 1, 0] by
          simpa using continuant_append_replicate_two [3] [2, 2, 1, 0] (5 : ℤ) 5 3).symm))
  exact ⟨h2.trans (by simpa using continuant_append_pair_eq_sub_one [3, 4] [-3] (-4 : ℤ) 3),
    isNCFPresentation_of_eq (by simp) rfl hncf_eq fun i hi _ ↦ by
      have := (by simp at hi; omega : i < 8); interval_cases i <;> norm_num,
    h2, unique_minimal_of_interior_ge_three ((isPresentation_iff _ _).mpr ⟨by simp, h2.symm⟩)
      fun i hi₁ hi₂ ↦ by have := (by simp at hi₂; omega : i < 4); interval_cases i <;> norm_num⟩

/-- `B = [[-144, -55], [55, 21]]` has NCF presentation `[-2, 2, 3, 3, 3, 2, 1, 0]` and unique
minimal presentation `[-3, -3, -3, -3, -3]`. -/
theorem minimalPresentation_example_b :
    let B : SL(2, ℤ) := ⟨Matrix.of ![![-144, -55], ![55, 21]], by decide⟩
    let g : PSL(2, ℤ) := (B : PSL(2, ℤ))
    IsNCFPresentation g [-2, 2, 3, 3, 3, 2, 1, 0] ∧ g = continuant [-3, -3, -3, -3, -3] ∧
      IsMinimalPresentation g [-3, -3, -3, -3, -3] ∧
      canonicalMinimalPresentation g = [-3, -3, -3, -3, -3] ∧
      ∀ c', IsMinimalPresentation g c' → c' = [-3, -3, -3, -3, -3] := by
  intro B g
  have h2 : g = continuant [-3, -3, -3, -3, -3] := mk_eq_continuant_of_sl_eq (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.singleContinuant_mul])
  have hncf_eq : g = continuant [-2, 2, 3, 3, 3, 2, 1, 0] :=
    h2.trans (by simpa using (continuant_two_threes_two_one_zero (-2) 3).symm)
  exact ⟨isNCFPresentation_of_eq (by simp) rfl hncf_eq fun i hi _ ↦ by
      have := (by simp at hi; omega : i < 6); interval_cases i <;> norm_num,
    h2, unique_minimal_of_interior_ge_three ((isPresentation_iff _ _).mpr ⟨by simp, h2.symm⟩)
      fun i hi₁ hi₂ ↦ by have := (by simp at hi₂; omega : i < 4); interval_cases i <;> norm_num⟩

/-- `C = [[591, -374], [128, -81]]` has distinct minimal presentations `[5, 3, 3, 3, 2, 3, 2]`
(canonical) and `[5, 3, 3, 2, -3, -2, 1]`. -/
theorem minimalPresentation_example_c :
    let C : SL(2, ℤ) := ⟨Matrix.of ![![591, -374], ![128, -81]], by decide⟩
    let g : PSL(2, ℤ) := (C : PSL(2, ℤ))
    g = continuant [4, -2, -3, -2, 2, 2, 3, 2] ∧ IsNCFPresentation g [5, 3, 3, 3, 2, 3, 2, 0, 0] ∧
      IsMinimalPresentation g [5, 3, 3, 3, 2, 3, 2] ∧
      canonicalMinimalPresentation g = [5, 3, 3, 3, 2, 3, 2] ∧
      IsMinimalPresentation g [5, 3, 3, 2, -3, -2, 1] ∧
      ¬ ∀ c', IsMinimalPresentation g c' → c' = [5, 3, 3, 3, 2, 3, 2] := by
  intro C g
  have hmin_eq : g = continuant [5, 3, 3, 3, 2, 3, 2] := mk_eq_continuant_of_sl_eq (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.singleContinuant_mul])
  have hf1 : InteriorTwoFlip [5, 3, 3, 3, 2, 3, 2] [5, 3, 3, 2, -2, 2, 2] := by
    simpa using InteriorTwoFlip.twoToNegTwo [5, 3, 3] [2] 3 3
  have hf2 : InteriorTwoFlip [5, 3, 3, 2, -2, 2, 2] [5, 3, 3, 2, -3, -2, 1] := by
    simpa using InteriorTwoFlip.twoToNegTwo [5, 3, 3, 2] [] (-2) 2
  exact ⟨hmin_eq.trans (by
      simpa using
        (continuant_append_neg_two_neg_threes_neg_two ([] : List ℤ) [2, 3, 2] 4 2 1).symm),
    isNCFPresentation_of_eq (by simp) rfl (hmin_eq.trans (continuant_append_zero_zero _).symm)
      fun i hi _ ↦ by have := (by simp at hi; omega : i < 7); interval_cases i <;> norm_num,
    nonunique_minimal_of_flips hmin_eq (by simp)
      (fun i hi₁ hi₂ ↦ by have := (by simp at hi₂; omega : i < 6); interval_cases i <;> norm_num)
      (fun i j hi₁ hi₂ hj₁ hj₂ hi hj ↦ by
        have := (by simp at hi₂; omega : i < 6); have := (by simp at hj₂; omega : j < 6)
        interval_cases i <;> interval_cases j <;> simp_all)
      (.head hf1 (.single hf2)) (by decide)⟩

/-- `D = [[-145, 52], [382, -137]]` has NCF presentation `[0, 3, 3, 4, 5, 3, 0, 0]` and unique
minimal presentation `[0, 3, 3, 4, 5, 3]`. -/
theorem minimalPresentation_example_d :
    let D : SL(2, ℤ) := ⟨Matrix.of ![![-145, 52], ![382, -137]], by decide⟩
    let g : PSL(2, ℤ) := (D : PSL(2, ℤ))
    IsNCFPresentation g [0, 3, 3, 4, 5, 3, 0, 0] ∧ g = continuant [0, 3, 3, 4, 5, 3] ∧
      IsMinimalPresentation g [0, 3, 3, 4, 5, 3] ∧
      canonicalMinimalPresentation g = [0, 3, 3, 4, 5, 3] ∧
      ∀ c', IsMinimalPresentation g c' → c' = [0, 3, 3, 4, 5, 3] := by
  intro D g
  have h2 : g = continuant [0, 3, 3, 4, 5, 3] := mk_eq_continuant_of_sl_eq (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.singleContinuant_mul])
  exact ⟨isNCFPresentation_of_eq (by simp) rfl (h2.trans (continuant_append_zero_zero _).symm)
      fun i hi _ ↦ by have := (by simp at hi; omega : i < 6); interval_cases i <;> norm_num,
    h2, unique_minimal_of_interior_ge_three ((isPresentation_iff _ _).mpr ⟨by simp, h2.symm⟩)
      fun i hi₁ hi₂ ↦ by have := (by simp at hi₂; omega : i < 5); interval_cases i <;> norm_num⟩

/-- `E = [[119, -44], [46, -17]]` has distinct minimal presentations `[3, 3, 2, 4, 3]` (canonical)
and `[3, 2, -2, 3, 3]`. -/
theorem minimalPresentation_example_e :
    let E : SL(2, ℤ) := ⟨Matrix.of ![![119, -44], ![46, -17]], by decide⟩
    let g : PSL(2, ℤ) := (E : PSL(2, ℤ))
    IsNCFPresentation g [3, 3, 2, 4, 3, 0, 0] ∧ IsMinimalPresentation g [3, 3, 2, 4, 3] ∧
      canonicalMinimalPresentation g = [3, 3, 2, 4, 3] ∧
      IsMinimalPresentation g [3, 2, -2, 3, 3] ∧
      ¬ ∀ c', IsMinimalPresentation g c' → c' = [3, 3, 2, 4, 3] := by
  intro E g
  have hmin_eq : g = continuant [3, 3, 2, 4, 3] := mk_eq_continuant_of_sl_eq (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.singleContinuant_mul])
  have hf : InteriorTwoFlip [3, 3, 2, 4, 3] [3, 2, -2, 3, 3] := by
    simpa using InteriorTwoFlip.twoToNegTwo [3] [3] 3 4
  exact ⟨isNCFPresentation_of_eq (by simp) rfl (hmin_eq.trans (continuant_append_zero_zero _).symm)
      fun i hi _ ↦ by have := (by simp at hi; omega : i < 5); interval_cases i <;> norm_num,
    nonunique_minimal_of_flips hmin_eq (by simp)
      (fun i hi₁ hi₂ ↦ by have := (by simp at hi₂; omega : i < 4); interval_cases i <;> norm_num)
      (fun i j hi₁ hi₂ hj₁ hj₂ hi hj ↦ by
        have := (by simp at hi₂; omega : i < 4); have := (by simp at hj₂; omega : j < 4)
        interval_cases i <;> interval_cases j <;> simp_all)
      (.single hf) (by decide)⟩

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
