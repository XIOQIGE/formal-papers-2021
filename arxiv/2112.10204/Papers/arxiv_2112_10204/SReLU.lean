module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal Taş, Hülya Aytimur, Şaban Güvenç,
   "New Fixed Figure Results with the Notion of $k$-Ellipse", arXiv:2112.10204,
   https://arxiv.org/abs/2112.10204, DOI: https://doi.org/10.5937/MatMor2301037A. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2112_10204.FixedKEllipse

/-!
# Application to the $S$-Shaped Rectified Linear Activation Unit ($SReLU$)

This module formalizes Section 3 (`An Application to (SReLU)`) of `arXiv:2112.10204`:
- The general four-parameter $S$-Shaped Rectified Linear Activation Unit `srelu`.
- The concrete specialization `sreluExample` ($t_l = -6, t_r = 6, a_l = 2, a_r = 3$) and its
  exact fixed-point set $\mathrm{Fix}(SReLU) = [-6, 6]$.
- Exact evaluation and fixed-figure verification for the three $3$-ellipses
  $E[-1, 0, 1; 15] = \{-5, 5\}$, $E[-2, 0, 2; 6] = \{-2, 2\}$, and
  $E[-\alpha, 0, \alpha; 9] = \{-3, 3\}$ ($|\alpha| \le 3$; fixed for all $\alpha \in \mathbb{R}$).
- Verification that `sreluExample` satisfies $(E_k 1)$, $(E_k 2)$, $(E_k' 1)$, $(E_k' 2)$, and
  $(E_k'' 2)$ on these $3$-ellipses while failing $(E_k 3)$ and $(E_k' 3)$, and that it fixes
  infinitely many distinct $3$-ellipses on $\mathbb{R}$.

## Main declarations

- `srelu`: four-parameter $SReLU$ activation function on $\mathbb{R}$.
- `sreluExample`: concrete $SReLU$ instance with $t_l = -6, t_r = 6, a_l = 2, a_r = 3$.
- `fixedPoints_sreluExample`: proof that $\mathrm{Fix}(\mathrm{sreluExample}) = [-6, 6]$.
- `sreluEllipse1_eq`, `sreluEllipse2_eq`, `sreluEllipse3_eq`: evaluation of the three
  $3$-ellipses in Section 3.
- `sreluExample_fixes_ellipses`, `sreluExample_satisfies_ek12_not_ek3`,
  `sreluExample_infinite_fixedKEllipses`: fixed-figure properties and infinitude of fixed
  $3$-ellipses of `sreluExample`.

## Source correspondence

- `fixed_k-ellipse.tex` (`arXiv:2112.10204`), Section 3
  (`An Application to (SReLU)`, lines 1174–1275):
  - General $SReLU$ formula (lines 1183–1192): `srelu`.
  - Parameter specialization $t_l = -6, t_r = 6, a_l = 2, a_r = 3$ (lines 1194–1208):
    `sreluExample`, `sreluExample_eq`, `fixedPoints_sreluExample`.
  - $3$-ellipses $E[-1, 0, 1; 15]$, $E[-2, 0, 2; 6]$, and $E[-\alpha, 0, \alpha; 9]$
    (lines 1229–1262): `sreluEllipse1_eq`, `sreluEllipse2_eq`, `sreluEllipse3_eq`,
    `sreluExample_fixes_ellipses`.
  - Conditions $(E_k 1)$, $(E_k 2)$, $(E_k' 1)$, $(E_k' 2)$, $(E_k'' 2)$, failure of
    $(E_k 3)$ and $(E_k' 3)$, and infinitude of fixed $3$-ellipses (lines 1265–1274):
    `sreluExample_satisfies_ek12_not_ek3`, `sreluExample_infinite_fixedKEllipses`.

## Formalization Notes

- In Section 3 (lines 1250–1262), the third $3$-ellipse is written as
  $E[-\alpha, 0, \alpha; 9] = \{x \in \mathbb{R} : |x + \alpha| + |x| + |x - \alpha| = 9,
  \alpha \in \mathbb{R}\} = \{-3, 3\}$. That equality holds whenever $|\alpha| \le 3$
  (`sreluEllipse3_eq`), whereas for $3 < |\alpha| \le \frac{9}{2}$ one has
  $E[-\alpha, 0, \alpha; 9] = \{2|\alpha| - 9, 9 - 2|\alpha|\}$ (`sreluEllipse3_eq_of_three_lt`)
  and for $|\alpha| > \frac{9}{2}$ one has $|x + \alpha| + |x| + |x - \alpha| \ge 2|\alpha| > 9$
  so the $3$-ellipse is empty (`sreluEllipse3_eq_empty_of_nine_halves_lt`); in every case
  $E[-\alpha, 0, \alpha; 9] \subseteq [-6, 6]$ is fixed by `sreluExample` for all
  $\alpha \in \mathbb{R}$ (`sreluExample_fixes_ellipses`).
-/

public section

namespace Papers.arxiv_2112_10204

section SReLUDefinition

/-- Four-parameter $S$-Shaped Rectified Linear Activation Unit ($SReLU$):
$SReLU(x) = t_l + a_l (x - t_l)$ for $x \le t_l$, $SReLU(x) = x$ for $t_l < x < t_r$, and
$SReLU(x) = t_r + a_r (x - t_r)$ for $x \ge t_r$. -/
noncomputable def srelu (t_l a_l t_r a_r x : ℝ) : ℝ :=
  if x ≤ t_l then t_l + a_l * (x - t_l)
  else if x < t_r then x
  else t_r + a_r * (x - t_r)

lemma srelu_def (t_l a_l t_r a_r : ℝ) :
    srelu t_l a_l t_r a_r = fun x ↦
      if x ≤ t_l then t_l + a_l * (x - t_l)
      else if x < t_r then x
      else t_r + a_r * (x - t_r) := by
  unfold srelu; rfl

lemma srelu_of_le {t_l a_l t_r a_r x : ℝ} (hx : x ≤ t_l) :
    srelu t_l a_l t_r a_r x = t_l + a_l * (x - t_l) := by
  unfold srelu
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim

lemma srelu_of_Ioo {t_l a_l t_r a_r x : ℝ} (h1 : t_l < x) (h2 : x < t_r) :
    srelu t_l a_l t_r a_r x = x := by
  unfold srelu
  rw [ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr h1 hle).elim),
    ite_eq_left_iff.mpr (fun hge ↦ (hge h2).elim)]

lemma srelu_of_ge {t_l a_l t_r a_r x : ℝ} (hlt : t_l < t_r) (hx : t_r ≤ x) :
    srelu t_l a_l t_r a_r x = t_r + a_r * (x - t_r) := by
  unfold srelu
  rw [ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr (lt_of_lt_of_le hlt hx) hle).elim),
    ite_eq_right_iff.mpr (fun hlt' ↦ (not_lt.mpr hx hlt').elim)]

/-- Every point in the closed interval $[t_l, t_r]$ (when $t_l < t_r$) is a fixed point of
`srelu t_l a_l t_r a_r`. -/
lemma srelu_eq_self_of_mem_Icc {t_l a_l t_r a_r x : ℝ} (hlt : t_l < t_r)
    (hx : x ∈ Set.Icc t_l t_r) :
    srelu t_l a_l t_r a_r x = x := by
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · rw [srelu_of_le le_rfl]; ring
  · rcases eq_or_lt_of_le hx.2 with rfl | h2
    · rw [srelu_of_ge hlt le_rfl]; ring
    · exact srelu_of_Ioo h1 h2

/-- Concrete $SReLU$ activation function from Section 3 with $t_l = -6$, $t_r = 6$, $a_l = 2$,
and $a_r = 3$. -/
noncomputable def sreluExample (x : ℝ) : ℝ :=
  srelu (-6) 2 6 3 x

lemma sreluExample_eq (x : ℝ) :
    sreluExample x = if x ≤ -6 then 2 * x + 6 else if x < 6 then x else 3 * x - 12 := by
  unfold sreluExample srelu
  split_ifs <;> ring

/-- Exact fixed-point set of `sreluExample`: $\mathrm{Fix}(\mathrm{sreluExample}) = [-6, 6]$. -/
theorem fixedPoints_sreluExample :
    Function.fixedPoints sreluExample = Set.Icc (-6) 6 := by
  ext x
  simp only [Function.mem_fixedPoints_iff, sreluExample_eq, Set.mem_Icc]
  split_ifs with h1 h2
  · refine ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨hl, _⟩ ↦ by linarith⟩
  · refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨_, hr⟩ ↦ by linarith⟩

end SReLUDefinition

section SReLUFixedEllipses

private lemma abs_symm_foci_cases {a x r : ℝ} (ha : 0 ≤ a) :
    |x + a| + |x| + |x - a| = r ↔
      (x ≤ -a ∧ -3 * x = r) ∨ (-a < x ∧ x ≤ 0 ∧ 2 * a - x = r) ∨
        (0 < x ∧ x ≤ a ∧ 2 * a + x = r) ∨ (a < x ∧ 3 * x = r) := by
  by_cases h1 : x ≤ -a
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor
    · intro hsum; exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨_, h⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _⟩) <;> linarith
  · push Not at h1
    by_cases hx0 : x ≤ 0
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos hx0, abs_of_nonpos (by linarith)]
      constructor
      · intro hsum; exact Or.inr (Or.inl ⟨h1, hx0, by linarith⟩)
      · rintro (⟨hle, _⟩ | ⟨_, _, h⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _⟩) <;> linarith
    · push Not at hx0
      by_cases h2 : x ≤ a
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        constructor
        · intro hsum; exact Or.inr (Or.inr (Or.inl ⟨hx0, h2, by linarith⟩))
        · rintro (⟨hle, _⟩ | ⟨_, hle, _⟩ | ⟨_, _, h⟩ | ⟨hlt, _⟩) <;> linarith
      · push Not at h2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        constructor
        · intro hsum; exact Or.inr (Or.inr (Or.inr ⟨h2, by linarith⟩))
        · rintro (⟨hle, _⟩ | ⟨_, hle, _⟩ | ⟨_, hle, _⟩ | ⟨_, h⟩) <;> linarith

private lemma abs_symm_pair_eq_abs_abs (x α : ℝ) :
    |x + α| + |x - α| = |x + (|α|)| + |x - (|α|)| := by
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
  · rw [abs_of_nonpos hα]
    have h1 : x + -α = x - α := (sub_eq_add_neg x α).symm
    have h2 : x - -α = x + α := sub_neg_eq_add x α
    rw [h1, h2, add_comm]

/-- First $3$-ellipse in Section 3: $E[-1, 0, 1; 15] = \{-5, 5\}$. -/
theorem sreluEllipse1_eq :
    kEllipse (![(-1 : ℝ), 0, 1]) 15 = {-5, 5} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_symm_foci_cases (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; constructor <;> norm_num
    · right; right; right; constructor <;> norm_num

/-- Second $3$-ellipse in Section 3: $E[-2, 0, 2; 6] = \{-2, 2\}$. -/
theorem sreluEllipse2_eq :
    kEllipse (![(-2 : ℝ), 0, 2]) 6 = {-2, 2} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_symm_foci_cases (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · right; linarith
    · linarith
  · rintro (rfl | rfl)
    · left; constructor <;> norm_num
    · right; right; left; constructor <;> norm_num

/-- Third $3$-ellipse in Section 3: for $|\alpha| \le 3$,
$E[-\alpha, 0, \alpha; 9] = \{-3, 3\}$. -/
theorem sreluEllipse3_eq {α : ℝ} (hα : |α| ≤ 3) :
    kEllipse (![-α, 0, α]) 9 = {-3, 3} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hrewrite : |x + α| + |x| + |x - α| = |x + (|α|)| + |x| + |x - (|α|)| := by
    linarith [abs_symm_pair_eq_abs_abs x α]
  rw [hrewrite, abs_symm_foci_cases (abs_nonneg α)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · right; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; exact ⟨by linarith, by norm_num⟩
    · rcases eq_or_lt_of_le hα with hα3 | hα3
      · right; right; left; exact ⟨by norm_num, by linarith, by linarith⟩
      · right; right; right; exact ⟨by linarith, by norm_num⟩

/-- For $3 < |\alpha| \le \frac{9}{2}$,
$E[-\alpha, 0, \alpha; 9] = \{2|\alpha| - 9, 9 - 2|\alpha|\}$. -/
theorem sreluEllipse3_eq_of_three_lt {α : ℝ} (hα1 : 3 < |α|) (hα2 : |α| ≤ 9 / 2) :
    kEllipse (![-α, 0, α]) 9 = {2 * |α| - 9, 9 - 2 * |α|} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hrewrite : |x + α| + |x| + |x - α| = |x + (|α|)| + |x| + |x - (|α|)| := by
    linarith [abs_symm_pair_eq_abs_abs x α]
  rw [hrewrite, abs_symm_foci_cases (abs_nonneg α)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · linarith
    · left; linarith
    · right; linarith
    · linarith
  · rintro (rfl | rfl)
    · right; left; exact ⟨by linarith, by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hα2 with hαeq | hαlt
      · right; left; exact ⟨by linarith, by linarith, by linarith⟩
      · right; right; left; exact ⟨by linarith, by linarith, by linarith⟩

/-- For $|\alpha| > \frac{9}{2}$, $E[-\alpha, 0, \alpha; 9] = \emptyset$. -/
theorem sreluEllipse3_eq_empty_of_nine_halves_lt {α : ℝ} (hα : 9 / 2 < |α|) :
    kEllipse (![-α, 0, α]) 9 = ∅ := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_empty_iff_false, iff_false]
  have hrewrite : |x + α| + |x| + |x - α| = |x + (|α|)| + |x| + |x - (|α|)| := by
    linarith [abs_symm_pair_eq_abs_abs x α]
  rw [hrewrite, abs_symm_foci_cases (abs_nonneg α)]
  rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩) <;> linarith

/-- Section 3: `sreluExample` fixes $E[-1, 0, 1; 15]$, $E[-2, 0, 2; 6]$, and
$E[-\alpha, 0, \alpha; 9]$ for every $\alpha \in \mathbb{R}$. -/
theorem sreluExample_fixes_ellipses (α : ℝ) :
    IsFixedKEllipse sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      IsFixedKEllipse sreluExample (![(-2 : ℝ), 0, 2]) 6 ∧
      IsFixedKEllipse sreluExample (![-α, 0, α]) 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isFixedKEllipse_iff, sreluEllipse1_eq]
    rintro x (rfl | rfl) <;> simp [sreluExample_eq] <;> norm_num
  · rw [isFixedKEllipse_iff, sreluEllipse2_eq]
    rintro x (rfl | rfl) <;> simp [sreluExample_eq] <;> norm_num
  · by_cases hα : |α| ≤ 3
    · rw [isFixedKEllipse_iff, sreluEllipse3_eq hα]
      rintro x (rfl | rfl) <;> simp [sreluExample_eq] <;> norm_num
    · push Not at hα
      by_cases hα2 : |α| ≤ 9 / 2
      · rw [isFixedKEllipse_iff, sreluEllipse3_eq_of_three_lt hα hα2]
        rintro x (rfl | rfl) <;>
          exact srelu_eq_self_of_mem_Icc (by norm_num) ⟨by linarith, by linarith⟩
      · push Not at hα2
        rw [isFixedKEllipse_iff, sreluEllipse3_eq_empty_of_nine_halves_lt hα2]
        intro _ hx
        exact hx.elim

/-- Section 3: on $E[-1, 0, 1; 15] = \{-5, 5\}$, `sreluExample` satisfies $(E_k 1)$, $(E_k 2)$,
$(E_k' 1)$, $(E_k' 2)$, and $(E_k'' 2)$, while failing $(E_k 3)$ and $(E_k' 3)$. -/
theorem sreluExample_satisfies_ek12_not_ek3 :
    SatisfiesEk1 sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      SatisfiesEk2 sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      SatisfiesEkPrime1 sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      SatisfiesEkPrime2 sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      SatisfiesEkDoublePrime2 sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      ¬ SatisfiesEk3 sreluExample (![(-1 : ℝ), 0, 1]) 15 ∧
      ¬ SatisfiesEkPrime3 sreluExample (![(-1 : ℝ), 0, 1]) 15 := by
  have hfix := (sreluExample_fixes_ellipses 0).1
  obtain ⟨h1, h2⟩ := ek1_ek2_of_isFixedKEllipse hfix
  obtain ⟨hp1, hp2⟩ := ekPrime1_ekPrime2_of_isFixedKEllipse hfix
  refine ⟨h1, h2, hp1, hp2, ekDoublePrime2_of_isFixedKEllipse hfix, ?_, ?_⟩
  · rw [satisfiesEk3_iff, sreluEllipse1_eq]
    rintro ⟨h, ⟨hh0, _⟩, hbound⟩
    have h4 : (4 : ℝ) ∉ ({-5, 5} : Set ℝ) := by norm_num
    have hle := hbound 5 (by simp) 4 h4
    simp [Real.dist_eq, sreluExample_eq] at hle
    norm_num at hle
  · rw [satisfiesEkPrime3_iff, sreluEllipse1_eq]
    rintro ⟨h, ⟨_, hh1⟩, hbound⟩
    have h4 : (4 : ℝ) ∉ ({-5, 5} : Set ℝ) := by norm_num
    have hle := hbound 5 (by simp) 4 h4
    simp [Real.dist_eq, sreluExample_eq] at hle
    norm_num at hle
    linarith

/-- Family of fixed $3$-ellipses $E[-1, 0, 1; 3t] = \{-t, t\}$ for $t \in [1, 6]$. -/
lemma sreluFamilyEllipse_eq {t : ℝ} (ht1 : 1 ≤ t) :
    kEllipse (![(-1 : ℝ), 0, 1]) (3 * t) = {-t, t} := by
  ext x
  rw [kEllipse_three_iff]
  simp only [Real.dist_eq, sub_neg_eq_add, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_symm_foci_cases (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
    · left; linarith
    · linarith
    · right; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; constructor <;> linarith
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
      · right; right; right; constructor <;> linarith

/-- Section 3: `sreluExample` fixes infinitely many distinct $3$-ellipses on $\mathbb{R}$. -/
theorem sreluExample_infinite_fixedKEllipses :
    Set.Infinite {E : Set ℝ |
      ∃ (foci : Fin 3 → ℝ) (r : ℝ), E = kEllipse foci r ∧ IsFixedKEllipse sreluExample foci r} := by
  have hinj : Set.InjOn (fun t : ℝ ↦ kEllipse (![(-1 : ℝ), 0, 1]) (3 * t)) (Set.Icc 1 6) := by
    intro s hs t ht heq
    dsimp only at heq
    have hmem : t ∈ kEllipse (![(-1 : ℝ), 0, 1]) (3 * t) := by
      rw [sreluFamilyEllipse_eq ht.1]; simp
    rw [← heq, sreluFamilyEllipse_eq hs.1] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hneg | rfl
    · linarith [hs.1, ht.1]
    · rfl
  refine Set.Infinite.mono ?_ ((Set.Icc_infinite (by norm_num : (1 : ℝ) < 6)).image hinj)
  rintro _ ⟨t, ht, hE⟩
  refine ⟨![-1, 0, 1], 3 * t, hE.symm, ?_⟩
  rw [isFixedKEllipse_iff]
  intro y hy
  have hmem : y ∈ ({-t, t} : Set ℝ) := by
    rwa [sreluFamilyEllipse_eq ht.1] at hy
  rcases hmem with hy_eq | hy_eq
  · subst hy_eq
    exact srelu_eq_self_of_mem_Icc (by norm_num) ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩
  · subst hy_eq
    exact srelu_eq_self_of_mem_Icc (by norm_num) ⟨by linarith [ht.1], ht.2⟩

end SReLUFixedEllipses

end Papers.arxiv_2112_10204
