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
public import Papers.arxiv_2104_01274.WordNormalForm
public import Papers.arxiv_2104_01274.MinimalityPowers
public import Papers.arxiv_2104_01274.Minimality
public import Papers.arxiv_2104_01274.LengthTwoSyllables
public import Papers.arxiv_2104_01274.ProperSyllables
public import Papers.arxiv_2104_01274.LengthTwoConjugacy

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Conjugacy Classes of Continuant Presentations in `PSL(2, ℤ)`
Formalizes Sections 5.2–5.4 (`01_ordner/07_Conjugacy.tex`, ll. 37–318) of Christian H. A. Streib,
*Minimal Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer Coefficients*
(`arXiv:2104.01274v1`).
## Source correspondence (`01_ordner/07_Conjugacy.tex`, `arXiv:2104.01274v1`)
* Def. 5.1 (`df:pure`): `IsProperSeq.isMinimalSeq`, `IsProperSeq.isMinimalPresentation`,
  `InteriorTwoFlip.isProperSeq`, `isProperMatrix_iff_{exists,forall}_minimal`.
* Lem. 5.3 (`lm:presentation`), Cor. 5.4 (`cor:round`): `conj_singleContinuant_{last,head_inv}`,
  `conj_continuant_rotate_{drop,take_inv}`, `conj_continuant_rotate`, `isConj_continuant_rotate`.
* Lem. 5.5 (`lm:reduzione`), Lem. 5.6 (`lm:additional`): `isConj_continuant_triple_{twos,neg_twos}`,
  `isConj_continuant_{two_threes_two,neg_two_neg_threes_neg_two}_short`,
  `exists_shorter_isConj_of_not_isProper{Seq,Matrix}`,
  `exists_proper_shorter_or_lt_three_of_not_isProperMatrix`.
* Ex. 5.7(a)–(e) (`bsp:dimhigh`): `example_dimhigh_a`–`example_dimhigh_e`.
* Lem. 5.8 (`lm:proof`), Cor. 5.9 (`cor:proof`): `conj_singleContinuant_of_isProperMatrix`,
  `isMinimalForConjClass_of_isProper{Seq,Matrix}`.
* Thm. 5.10, Ex. 5.11: `counterexample_pure_conj_replicate_three`,
  `theorem_conj_pure_classification`, `theorem_conj_pure_unique_of_ne_replicate_three`,
  `theorem_conj_proper_to_pure`, `theorem_conj_not_proper_to_pure_or_le_two`,
  `example_conj_pure_orbit`.
## Formalization Notes (`arXiv:2104.01274v1`)
* `07_Conjugacy.tex` l. 294 (Thm. 5.10(i)): `List.replicate n (±3)` (`n ≥ 3`) are pure, conjugate,
  not rotated (`counterexample_pure_conj_replicate_three`); see `theorem_conj_pure_classification`.
* `07_Conjugacy.tex` l. 163 (Ex. 5.7(d)): final entry is `-5`, not `5` (`example_dimhigh_d`).
-/

public section
open scoped MatrixGroups
namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Conjugation as Cyclic Permutation and Sign-Negation Automorphism -/
/-- Conjugating `continuant (init ++ [a])` by `singleContinuant a` moves `a` to the front. -/
theorem conj_singleContinuant_last (init : List ℤ) (a : ℤ) :
    singleContinuant a * continuant (init ++ [a]) * (singleContinuant a)⁻¹ =
      continuant (a :: init) := by
  simp only [continuant_append, continuant_cons, continuant_nil, mul_one]; group
/-- Conjugating `continuant (a :: tail)` by `(singleContinuant a)⁻¹` moves `a` to the end. -/
theorem conj_singleContinuant_head_inv (a : ℤ) (tail : List ℤ) :
    (singleContinuant a)⁻¹ * continuant (a :: tail) * singleContinuant a =
      continuant (tail ++ [a]) := by
  simp only [continuant_append, continuant_cons, continuant_nil, mul_one]; group
private lemma continuant_take_mul_drop (c : List ℤ) (k : ℕ) :
    continuant c = continuant (c.take (k % c.length)) * continuant (c.drop (k % c.length)) := by
  rw [← continuant_append, List.take_append_drop]
/-- Conjugating `continuant c` by `continuant (c.drop (k % c.length))` yields `c.rotate k`. -/
theorem conj_continuant_rotate_drop (c : List ℤ) (k : ℕ) :
    continuant (c.drop (k % c.length)) * continuant c *
        (continuant (c.drop (k % c.length)))⁻¹ = continuant (c.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod, continuant_append, continuant_take_mul_drop c k]; group
/-- Conjugating `continuant c` by `(continuant (c.take (k % c.length)))⁻¹` yields `c.rotate k`. -/
theorem conj_continuant_rotate_take_inv (c : List ℤ) (k : ℕ) :
    (continuant (c.take (k % c.length)))⁻¹ * continuant c *
        continuant (c.take (k % c.length)) = continuant (c.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod, continuant_append, continuant_take_mul_drop c k]; group
/-- Every cyclic rotation of a continuant sequence represents a conjugate element of `PSL(2, ℤ)`. -/
theorem conj_continuant_rotate (c : List ℤ) (k : ℕ) :
    ∃ B : PSL(2, ℤ), B * continuant c * B⁻¹ = continuant (c.rotate k) :=
  ⟨continuant (c.drop (k % c.length)), conj_continuant_rotate_drop c k⟩
/-- Cyclic rotation of a continuant sequence preserves the `PSL(2, ℤ)` conjugacy class. -/
theorem isConj_continuant_rotate (c : List ℤ) (k : ℕ) :
    IsConj (continuant c) (continuant (c.rotate k)) := isConj_continuant_of_isRotated ⟨k, rfl⟩
private def flipSignMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![M 0 0, -M 0 1], ![-M 1 0, M 1 1]]
private def flipSignSL : SL(2, ℤ) →* SL(2, ℤ) := MonoidHom.mk'
  (fun A ↦ ⟨flipSignMat A, by
    have := A.prop; rw [Matrix.det_fin_two] at this ⊢; simp [flipSignMat]; omega⟩)
  fun A B ↦ Subtype.ext (by
    change flipSignMat ((A : Matrix (Fin 2) (Fin 2) ℤ) * B) = flipSignMat A * flipSignMat B
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [flipSignMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
private lemma isConj_continuant_map_neg {c₁ c₂ : List ℤ}
    (h : IsConj (continuant c₁) (continuant c₂)) :
    IsConj (continuant (c₁.map Neg.neg)) (continuant (c₂.map Neg.neg)) := by
  let φ : PSL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp flipSignSL) fun A hA ↦ by
      rcases mk_eq_mk_iff.mp ((QuotientGroup.eq_one_iff A).mpr hA) with rfl | h
      · simp
      · rw [show A = -1 by rw [← neg_neg A, ← h]]
        change (flipSignSL (-1 : SL(2, ℤ)) : PSL(2, ℤ)) = 1
        rw [show flipSignSL (-1 : SL(2, ℤ)) = -1 from Subtype.ext (by
          change flipSignMat (-1 : Matrix (Fin 2) (Fin 2) ℤ) = -1
          ext i j; fin_cases i <;> fin_cases j <;> simp [flipSignMat]), mk_neg]; rfl
  have hs (a : ℤ) : φ (singleContinuant a) = singleContinuant (-a) := by
    rw [← mk_singleContinuant, ← mk_singleContinuant]
    change (flipSignSL (SpecialLinearGroup.singleContinuant a) : PSL(2, ℤ)) = _
    rw [show flipSignSL (SpecialLinearGroup.singleContinuant a) =
        -SpecialLinearGroup.singleContinuant (-a) from Subtype.ext (by
      change flipSignMat (SpecialLinearGroup.singleContinuant a : Matrix _ _ _) = _
      rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_singleContinuant,
        SpecialLinearGroup.coe_singleContinuant]
      ext i j; fin_cases i <;> fin_cases j <;> simp [flipSignMat]), mk_neg]
  have hc (c : List ℤ) : φ (continuant c) = continuant (c.map Neg.neg) := by
    induction c with | nil => simp | cons _ _ ih => simp [continuant_cons, hs, ih]
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨φ u, by rw [← hc, ← hc, ← hu]; simp only [map_mul, map_inv]⟩
private lemma isRotated_of_append {α : Type*} {a b : List α} (c d : List α)
    (h1 : a = c ++ d) (h2 : b = d ++ c) : List.IsRotated a b := h1 ▸ h2 ▸ List.isRotated_append
private lemma isRotated_mid {α : Type*} (u m v : List α) :
    List.IsRotated (u ++ m ++ v) (m ++ (v ++ u)) :=
  isRotated_of_append u (m ++ v) (by simp) (by simp)

/-! ### 2. Proper Matrices, Minimal Presentations, and Proper-to-Pure Conversion -/
/-- Every proper sequence is a minimal sequence. -/
theorem IsProperSeq.isMinimalSeq {c : List ℤ} (h : IsProperSeq c) : IsMinimalSeq c :=
  (isMinimalSeq_iff c).mpr ⟨h.ne_nil, fun _ _ _ ↦ h.two_le_abs (List.getElem_mem (by omega)),
    fun h232 ↦ let ⟨u, v, _, _, l, e⟩ := (hasInterior232_iff c).mp h232
      h.not_hasCyclic232 ((hasCyclic232_iff c).mpr ⟨c, .refl c, u, v, l, e⟩),
    fun hneg ↦ let ⟨u, v, _, _, l, e⟩ := (hasInteriorNeg232_iff c).mp hneg
      h.not_hasCyclicNeg232 ((hasCyclicNeg232_iff c).mpr ⟨c, .refl c, u, v, l, e⟩)⟩
/-- Every proper sequence is a minimal presentation of its continuant in `PSL(2, ℤ)`. -/
theorem IsProperSeq.isMinimalPresentation {c : List ℤ} (h : IsProperSeq c) :
    IsMinimalPresentation (continuant c) c :=
  (isMinimalPresentation_iff_isMinimalSeq _ _).mpr
    ⟨isPresentation_continuant_of_ne_nil h.ne_nil, h.isMinimalSeq⟩
private lemma isRotated_split {α : Type*} {a b : List α} (h : List.IsRotated a b) :
    ∃ p q, a = p ++ q ∧ b = q ++ p :=
  let ⟨k, hk⟩ := h; ⟨a.take (k % a.length), a.drop (k % a.length),
    (List.take_append_drop _ _).symm, hk ▸ List.rotate_eq_drop_append_take_mod⟩
private lemma split_replicate_cons {α : Type*} {v r : List α} {m e : α} :
    ∀ {u : List α} {l : ℕ}, u ++ v = List.replicate l m ++ e :: r →
      (∃ t, u = List.replicate l m ++ e :: t) ∨
      (u = List.replicate u.length m ∧ ∃ k, l = u.length + k ∧ v = List.replicate k m ++ e :: r)
  | [], l, h => .inr ⟨rfl, l, by simp, by simpa using h⟩
  | _ :: u', 0, h => .inl ⟨u', by simp only [List.replicate_zero, List.nil_append,
      List.cons_append, List.cons.injEq] at h; simp [h.1]⟩
  | _ :: u', l + 1, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact (split_replicate_cons h.2).elim (fun ⟨t, ht⟩ ↦ .inl ⟨t, by simp [h.1, ht,
        List.replicate_succ]⟩) fun ⟨hu, k, hl, hv⟩ ↦ .inr ⟨by rw [h.1, List.length_cons,
          List.replicate_succ, ← hu], k, by simp only [List.length_cons]; omega, hv⟩
private lemma snoc_eq_left {α : Type*} {u r t : List α} {x e y : α}
    (h : u ++ [x] = r ++ e :: (t ++ [y])) : u = r ++ e :: t :=
  List.append_inj_left' (by simpa [List.append_assoc] using h : u ++ [x] = (r ++ e :: t) ++ [y]) rfl
private lemma isProperSeq_flip_neg_two_head {a b : ℤ} {w : List ℤ}
    (h : IsProperSeq ([a, -2, b] ++ w)) : IsProperSeq ([a + 1, 2, b + 1] ++ w) := by
  set d₁ : List ℤ := [a, -2, b] ++ w; set d₂ : List ℤ := [a + 1, 2, b + 1] ++ w
  have hc2 c' hr u v l he := h.not_hasCyclic232 ((hasCyclic232_iff d₁).mpr ⟨c', hr, u, v, l, he⟩)
  have hcm c' hr u v l he :=
    h.not_hasCyclicNeg232 ((hasCyclicNeg232_iff d₁).mpr ⟨c', hr, u, v, l, he⟩)
  have hne_m2 (x : ℤ) (hx : x ∈ d₁) (he : x ≠ -2) : x ≤ -3 ∨ 2 ≤ x := by
    have := le_abs.mp (h.two_le_abs hx); omega
  have har := hne_m2 a (by simp [d₁]) fun e ↦ hcm d₁ (.refl d₁) [] (b :: w) 0 (by simp [d₁, e])
  have hbr := hne_m2 b (by simp [d₁]) fun e ↦ hcm d₁ (.refl d₁) [a] w 0 (by simp [d₁, e])
  refine (isProperSeq_iff d₂).mpr ⟨by simp [d₂], fun x hx ↦ ?_, fun h232 ↦ ?_, fun hneg ↦ ?_,
    fun h23 ↦ ?_, fun hm23 ↦ ?_⟩
  · simp only [d₂, List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx <;> [exact le_abs.mpr (by omega); norm_num;
      exact le_abs.mpr (by omega); exact h.two_le_abs (by simp [d₁, hx])]
  · obtain ⟨_, hr, u, v, l, rfl⟩ := (hasCyclic232_iff d₂).mp h232
    obtain ⟨p, q, hpq, hqp⟩ := isRotated_split (b := 2 :: (List.replicate l 3 ++ 2 :: (v ++ u)))
      (hr.trans (isRotated_of_append u (2 :: List.replicate l 3 ++ 2 :: v) (by simp) (by simp)))
    rcases p with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, w₁⟩⟩⟩ <;>
      simp only [d₂, List.nil_append, List.cons_append, List.cons.injEq] at hpq
    · subst hpq; simp only [List.append_nil, List.cons.injEq] at hqp; omega
    · rcases hpq with ⟨rfl, rfl⟩; rcases l with _ | l' <;> simp only [List.replicate_zero,
        List.replicate_succ, List.nil_append, List.cons_append, List.cons.injEq] at hqp <;>
        [omega; rcases split_replicate_cons (u := w) (v := [a + 1])
          (by simpa [List.append_assoc] using hqp.2.2.symm) with ⟨t, rfl⟩ | ⟨_, k, _, hk⟩]
      · exact hc2 d₁ (.refl d₁) [a, -2] t l' (by simp [d₁, show b = 2 by omega])
      · rcases k with _ | _ <;> simp only [List.replicate_zero, List.replicate_succ,
          List.nil_append, List.cons_append, List.cons.injEq] at hk <;> [omega; simp at hk]
    · rcases hpq with ⟨rfl, rfl, rfl⟩; simp only [List.cons_append, List.cons.injEq] at hqp; omega
    · rcases hpq with ⟨rfl, rfl, rfl, hw⟩; rcases q with _ | ⟨x, w₂'⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hqp <;>
        [omega; rcases split_replicate_cons (u := w₂') (v := (a + 1) :: 2 :: (b + 1) :: w₁)
          (by simpa [List.append_assoc] using hqp.2.symm) with ⟨t, rfl⟩ | ⟨hw₂, k, _, hk⟩]
      · exact hc2 d₁ (.refl d₁) ([a, -2, b] ++ w₁) t l (by simp [d₁, hw, ← hqp.1])
      · rcases k with _ | _ | _ <;> simp only [List.replicate_zero, List.replicate_succ,
          List.nil_append, List.cons_append, List.cons.injEq] at hk <;>
          [omega; exact hc2 (([2] ++ List.replicate w₂'.length 3 ++ [2]) ++ (-2 :: b :: w₁))
            (isRotated_of_append ([a, -2, b] ++ w₁) (2 :: List.replicate w₂'.length 3)
              (by rw [show d₁ = [a, -2, b] ++ w from rfl, hw, ← hqp.1, ← hw₂]; simp)
              (by simp [show a = 2 by omega])) [] (-2 :: b :: w₁) w₂'.length (by simp); omega]
  · obtain ⟨_, hr, u, v, l, rfl⟩ := (hasCyclicNeg232_iff d₂).mp hneg
    set r := List.replicate l (-3 : ℤ)
    obtain ⟨p, q, hpq, hqp⟩ := isRotated_split (b := -2 :: (r ++ -2 :: (v ++ u)))
      (hr.trans (isRotated_of_append u (-2 :: r ++ -2 :: v) (by simp) (by simp)))
    have hne2 : ∀ k t s, (2 : ℤ) :: s ≠ List.replicate k (-3) ++ -2 :: t := fun
      | 0, _, _ => by simp | _ + 1, _, _ => by simp [List.replicate_succ]
    have hsp {s t : List ℤ} (hs : s ++ [a + 1] ++ 2 :: t = r ++ -2 :: (v ++ u)) :
        (s = r ∧ a = -3) ∨ ∃ t', s = r ++ -2 :: t' := by
      rcases split_replicate_cons (u := s ++ [a + 1]) (v := 2 :: t)
        (by simpa [List.append_assoc] using hs) with ⟨t', ht⟩ | ⟨_, k, _, hk⟩
      · rcases t'.eq_nil_or_concat with rfl | ⟨t'', _, rfl⟩
        · have ⟨e1, e2⟩ : s = r ∧ a + 1 = -2 := by simpa [List.append_assoc] using ht
          exact .inl ⟨e1, by omega⟩
        · exact .inr ⟨t'', snoc_eq_left (by simpa [List.concat_eq_append] using ht)⟩
      · exact absurd hk (hne2 k (v ++ u) t)
    rcases p with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, w₁⟩⟩⟩ <;>
      simp only [d₂, List.nil_append, List.cons_append, List.cons.injEq] at hpq
    · subst hpq; simp only [List.append_nil, List.cons.injEq] at hqp
      exact hne2 l (v ++ u) ((b + 1) :: w) (by simpa [List.append_assoc] using hqp.2.symm)
    · rcases hpq with ⟨rfl, rfl⟩; simp only [List.cons_append, List.cons.injEq] at hqp; omega
    · rcases hpq with ⟨rfl, rfl, rfl⟩; simp only [List.cons_append, List.cons.injEq] at hqp
      rcases hsp (t := []) (by simpa [List.append_assoc] using hqp.2.symm) with ⟨hw, ha3⟩ | ⟨t', hw⟩
      · exact h.not_isCyclicNegTwoThrees ((isCyclicNegTwoThrees_iff d₁).mpr ⟨l + 2,
          isRotated_of_append [a] ([-2, b] ++ w) (by simp [d₁]) (by
            rw [ha3, show b = -3 by omega, hw]; simp only [r, List.cons_append, List.nil_append]
            rw [← List.replicate_succ', ← List.replicate_succ])⟩)
      · exact hcm d₁ (.refl d₁) [a] t' (l + 1) (by rw [show d₁ = [a, -2, b] ++ w from rfl,
          show b = -3 by omega, hw, List.replicate_succ]; simp [r])
    · rcases hpq with ⟨rfl, rfl, rfl, hw⟩; rcases q with _ | ⟨x, w₂'⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hqp
      · exact hne2 l (v ++ u) ((b + 1) :: w₁) (by simpa [List.append_assoc] using hqp.2.symm)
      · rcases hsp (t := (b + 1) :: w₁) (by simpa [List.append_assoc] using hqp.2.symm) with
          ⟨hw₂, ha3⟩ | ⟨t', hw₂⟩
        · exact hcm (([-2] ++ List.replicate (l + 1) (-3) ++ [-2]) ++ (b :: w₁))
            (isRotated_of_append ([a, -2, b] ++ w₁) (-2 :: r)
              (by rw [show d₁ = [a, -2, b] ++ w from rfl, hw, ← hqp.1, hw₂]; simp)
              (by rw [ha3, List.replicate_succ']; simp [r])) [] (b :: w₁) (l + 1) (by simp)
        · exact hcm d₁ (.refl d₁) ([a, -2, b] ++ w₁) t' l (by simp [d₁, hw, ← hqp.1, hw₂, r])
  · obtain ⟨l, hr⟩ := (isCyclicTwoThrees_iff d₂).mp h23
    have hp := List.perm_replicate.mp (((List.Perm.swap 2 (a + 1) ((b + 1) :: w)).symm.trans
      hr.perm).cons_inv)
    match l, hp with
    | 0, hp | 1, hp => simp at hp
    | l' + 2, hp =>
      simp only [List.replicate_succ, List.cons.injEq] at hp
      exact hc2 ([2] ++ w ++ [2, -2]) (isRotated_of_append [2, -2] ([2] ++ w)
        (by simp [d₁, show a = 2 by omega, show b = 2 by omega]) (by simp))
        [] [-2] l' (by rw [hp.2.2]; simp)
  · obtain ⟨l, hr⟩ := (isCyclicNegTwoThrees_iff d₂).mp hm23
    have hm := hr.mem_iff.mp (by simp [d₂] : (2 : ℤ) ∈ d₂)
    simp only [List.mem_cons, List.mem_replicate] at hm; omega

/-- Flipping an interior `±2` entry preserves `IsProperSeq`. -/
theorem InteriorTwoFlip.isProperSeq {c₁ c₂ : List ℤ} (hfl : InteriorTwoFlip c₁ c₂)
    (h : IsProperSeq c₁) : IsProperSeq c₂ := by
  have hneg (u v : List ℤ) (a b : ℤ) (h1 : IsProperSeq (u ++ [a, -2, b] ++ v)) :=
    (isProperSeq_iff_of_isRotated (isRotated_mid u [a + 1, 2, b + 1] v).symm).mp
      (isProperSeq_flip_neg_two_head
        ((isProperSeq_iff_of_isRotated (isRotated_mid u [a, -2, b] v)).mp h1))
  cases hfl with
  | negTwoToTwo u v a b => exact hneg u v a b h
  | twoToNegTwo u v a b =>
    simpa [List.map_append, List.map_map, show -(-a + 1) = a - 1 by omega,
      show -(-b + 1) = b - 1 by omega] using (hneg (u.map Neg.neg) (v.map Neg.neg) (-a) (-b)
        (by simpa [List.map_append] using h.map_neg)).map_neg
/-- A matrix `g ∈ PSL(2, ℤ)` is proper iff it has a minimal presentation that is proper. -/
theorem isProperMatrix_iff_exists_minimal (g : PSL(2, ℤ)) :
    IsProperMatrix g ↔ ∃ c, IsMinimalPresentation g c ∧ IsProperSeq c :=
  ⟨fun hg ↦ let ⟨c, hp, hpr⟩ := (isProperMatrix_iff g).mp hg
     ⟨c, hp.continuant_eq ▸ hpr.isMinimalPresentation, hpr⟩,
   fun ⟨c, hmin, hpr⟩ ↦
     (isProperMatrix_iff g).mpr ⟨c, ((isMinimalPresentation_iff g c).mp hmin).1, hpr⟩⟩
/-- A matrix `g ∈ PSL(2, ℤ)` is proper iff every minimal presentation of `g` is proper. -/
theorem isProperMatrix_iff_forall_minimal (g : PSL(2, ℤ)) :
    IsProperMatrix g ↔ ∀ c, IsMinimalPresentation g c → IsProperSeq c :=
  ⟨fun hg c hmin ↦ let ⟨_, hmin₀, hpr₀⟩ := (isProperMatrix_iff_exists_minimal g).mp hg
     ((isMinimalPresentation_iff_reflTransGen_interiorTwoFlip hmin₀ c).mp hmin).rec hpr₀
       fun _ hst ih ↦ hst.isProperSeq ih,
   fun hall ↦ (isProperMatrix_iff_exists_minimal g).mpr
     ⟨_, isMinimalPresentation_canonicalMinimalPresentation g,
       hall _ (isMinimalPresentation_canonicalMinimalPresentation g)⟩⟩
private def negSum (c : List ℤ) : ℕ := (c.map fun x ↦ (-x).toNat).sum
private lemma exists_rot_interior_of_mem {c : List ℤ} {x : ℤ} (hx : x ∈ c) (hlen : 3 ≤ c.length) :
    ∃ (a b : ℤ) (w : List ℤ), List.IsRotated c ([a, x, b] ++ w) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  have hl : 2 ≤ (v ++ u).length := by
    simp only [List.length_append, List.length_cons] at hlen ⊢; omega
  rcases (v ++ u).eq_nil_or_concat with h0 | ⟨_ | ⟨b, w⟩, a, hvu⟩
  · simp [h0] at hl
  · simp [hvu] at hl
  · exact ⟨a, b, w, (isRotated_of_append u (x :: v) rfl (by simp) :
      List.IsRotated _ (x :: (v ++ u))).trans (isRotated_of_append ([x, b] ++ w) [a]
        (by rw [hvu, List.concat_eq_append]; simp) (by simp))⟩
/-- Every proper sequence of length at least `3` is conjugate to a pure sequence of equal length. -/
theorem exists_isPureSeq_isConj_of_isProperSeq {c : List ℤ} (hc : IsProperSeq c)
    (hlen : 3 ≤ c.length) :
    ∃ c', IsPureSeq c' ∧ c'.length = c.length ∧ IsConj (continuant c) (continuant c') := by
  generalize hsum : negSum c = s
  induction s using Nat.strong_induction_on generalizing c with | ind s ih =>
    by_cases hneg : ∃ x ∈ c, x = -2
    · obtain ⟨_, hmem, rfl⟩ := hneg; obtain ⟨a, b, w, hrot⟩ := exists_rot_interior_of_mem hmem hlen
      set e : List ℤ := [a, -2, b] ++ w; set e' : List ℤ := [a + 1, 2, b + 1] ++ w
      have hfl : InteriorTwoFlip e e' := by simpa [e, e'] using InteriorTwoFlip.negTwoToTwo [] w a b
      have hlt : negSum e' < s := by
        rw [← hsum, show negSum c = negSum e from (hrot.perm.map _).sum_eq]
        simp only [negSum, e, e', List.cons_append, List.nil_append, List.map_cons, List.sum_cons]
        omega
      obtain ⟨c', hc', hclen, hconj'⟩ := ih _ hlt
        (hfl.isProperSeq ((isProperSeq_iff_of_isRotated hrot).mp hc))
        (by rw [← hfl.length_eq, ← hrot.perm.length_eq]; exact hlen) rfl
      exact ⟨c', hc', hclen.trans (hfl.length_eq.symm.trans hrot.perm.length_eq.symm),
        (isConj_continuant_of_isRotated hrot).trans (hfl.continuant_eq ▸ hconj')⟩
    · push Not at hneg; exact ⟨c, (isPureSeq_iff c).mpr ⟨hc, hneg⟩, rfl, IsConj.refl _⟩

/-! ### 3. Finding Shorter Conjugates of Non-Proper Matrices -/
private lemma continuant_two_threes_two_tail (a : ℤ) (l : ℕ) :
    continuant ([a, 2] ++ List.replicate l 3 ++ [2]) =
      continuant ([a - 1] ++ List.replicate l (-3) ++ [-2, 1]) := by
  apply mul_right_cancel (b := singleContinuant (0 : ℤ))
  have h1 := continuant_append_two_threes_two ([] : List ℤ) [] a 0 l
  rw [List.replicate_succ'] at h1
  have hm (u : List ℤ) : continuant u * singleContinuant 0 = continuant (u ++ [0]) := by
    simp only [continuant_append, continuant_cons, continuant_nil, mul_one]
  rw [hm, hm]
  exact (by simpa [List.append_assoc] using h1 :
      _ = continuant ([a - 1] ++ List.replicate l (-3) ++ [-3, -1])).trans (by
    simpa [List.append_assoc] using
      continuant_append_pair_eq_add_one ([a - 1] ++ List.replicate l (-3)) [] (-3 : ℤ) (-1))
/-- `[a, 2] ++ List.replicate l 3 ++ [2]` is conjugate to `List.replicate (l+1) (-3) ++ [a - 2]`. -/
theorem isConj_continuant_two_threes_two_short (a : ℤ) (l : ℕ) :
    IsConj (continuant ([a, 2] ++ List.replicate l 3 ++ [2]))
      (continuant (List.replicate (l + 1) (-3) ++ [a - 2])) := by
  rw [continuant_two_threes_two_tail]
  exact (show continuant (List.replicate l (-3) ++ [-2, 1, a - 1]) =
      continuant (List.replicate (l + 1) (-3) ++ [a - 2]) by
    rw [List.replicate_succ']; simpa [show a - 2 + 1 = a - 1 by omega, List.append_assoc] using
      (continuant_append_pair_eq_add_one (List.replicate l (-3)) [] (-3 : ℤ) (a - 2)).symm) ▸
    isConj_continuant_of_isRotated
      (isRotated_of_append [a - 1] (List.replicate l (-3) ++ [-2, 1]) (by simp) (by simp))
/-- `[a, -2] ++ List.replicate l (-3) ++ [-2]` is conjugate to `List.replicate (l+1) 3 ++ [a+2]`. -/
theorem isConj_continuant_neg_two_neg_threes_neg_two_short (a : ℤ) (l : ℕ) :
    IsConj (continuant ([a, -2] ++ List.replicate l (-3) ++ [-2]))
      (continuant (List.replicate (l + 1) 3 ++ [a + 2])) := by
  simpa [List.map_append, List.map_replicate, show -(-a - 2) = a + 2 by omega] using
    isConj_continuant_map_neg (isConj_continuant_two_threes_two_short (-a) l)
/-- The triples `[a, 2, 2]`, `[2, a, 2]`, and `[2, 2, a]` are conjugate to `[-3, a - 2]`. -/
theorem isConj_continuant_triple_twos (a : ℤ) :
    IsConj (continuant [a, 2, 2]) (continuant [-3, a - 2]) ∧
    IsConj (continuant [2, a, 2]) (continuant [-3, a - 2]) ∧
    IsConj (continuant [2, 2, a]) (continuant [-3, a - 2]) :=
  have h1 := isConj_continuant_two_threes_two_short a 0
  ⟨h1, (isConj_continuant_of_isRotated ⟨1, rfl⟩).trans h1,
    (isConj_continuant_of_isRotated ⟨2, rfl⟩).trans h1⟩
/-- The triples `[a, -2, -2]`, `[-2, a, -2]`, and `[-2, -2, a]` are conjugate to `[3, a + 2]`. -/
theorem isConj_continuant_triple_neg_twos (a : ℤ) :
    IsConj (continuant [a, -2, -2]) (continuant [3, a + 2]) ∧
    IsConj (continuant [-2, a, -2]) (continuant [3, a + 2]) ∧
    IsConj (continuant [-2, -2, a]) (continuant [3, a + 2]) :=
  have h1 := isConj_continuant_neg_two_neg_threes_neg_two_short a 0
  ⟨h1, (isConj_continuant_of_isRotated ⟨1, rfl⟩).trans h1,
    (isConj_continuant_of_isRotated ⟨2, rfl⟩).trans h1⟩
private lemma isConj_continuant_two_threes_short {m : ℕ} (hm : 2 ≤ m) :
    ∃ c' : List ℤ, c' ≠ [] ∧
      IsConj (continuant ((2 : ℤ) :: List.replicate m 3)) (continuant c') ∧
      c'.length < ((2 : ℤ) :: List.replicate m 3).length := by
  match m, hm with
  | 2, _ => exact ⟨[-4, -3], by simp,
      (isConj_continuant_of_isRotated (⟨2, rfl⟩ : List.IsRotated ([2, 3, 3] : List ℤ) _)).trans <|
      (show continuant ([3, 2, 3] : List ℤ) = continuant [2, -2, 2] by
        simpa using continuant_append_replicate_two ([] : List ℤ) [] 3 3 1) ▸
      (isConj_continuant_of_isRotated (⟨2, rfl⟩ : List.IsRotated [2, -2, 2] _)).trans <|
      (show continuant ([2, 2, -2] : List ℤ) = continuant [1, -2, -3] by
        simpa using continuant_append_replicate_two ([] : List ℤ) [] 2 (-2) 1) ▸
      (isConj_continuant_of_isRotated (⟨2, rfl⟩ : List.IsRotated [1, -2, -3] _)).trans
        ((show continuant ([-3, 1, -2] : List ℤ) = continuant [-4, -3] by
          simpa using (continuant_pair_eq_add_one (-4 : ℤ) (-3)).symm) ▸ IsConj.refl _), by simp⟩
  | k + 3, _ =>
    set rk := List.replicate k (-3 : ℤ); set r1 := List.replicate (k + 1) (3 : ℤ)
    refine ⟨List.replicate (k + 2) (-3) ++ [-4], by simp, ?_, by simp⟩
    have h1 : continuant (([3, 2] : List ℤ) ++ r1 ++ [3]) =
        continuant ([2, -3] ++ rk ++ [-2, 2]) := by
      simpa [rk, r1, List.replicate_succ, List.append_assoc] using
        continuant_two_threes_twos 3 3 (k + 1) 0
    have h2 : continuant (rk ++ [-2, 2, 2, -3]) =
        continuant (List.replicate (k + 2) (-3) ++ [-4]) := by
      rw [show List.replicate (k + 2) (-3 : ℤ) ++ [-4] = rk ++ [-3, -3, -4] by
            rw [List.replicate_succ', List.replicate_succ']; simp [rk]]
      simpa [List.append_assoc] using continuant_append_replicate_two rk [] (-2 : ℤ) (-3) 2
    exact (isConj_continuant_of_isRotated (c₂ := ([3, 2] : List ℤ) ++ r1 ++ [3])
      (isRotated_of_append ([2] ++ r1 ++ [3]) [3]
        (by rw [List.replicate_succ', List.replicate_succ']; simp [r1]) (by simp))).trans (h1 ▸
      (isConj_continuant_of_isRotated (c₂ := rk ++ [-2, 2, 2, -3])
        (isRotated_of_append [2, -3] (rk ++ [-2, 2]) (by simp) (by simp))).trans
        (h2 ▸ IsConj.refl _))
private lemma exists_shorter_of_hasCyclic232 {c : List ℤ} (h232 : HasCyclic232 c)
    (hlen : 3 ≤ c.length) :
    ∃ c' : List ℤ, c' ≠ [] ∧ IsConj (continuant c) (continuant c') ∧ c'.length < c.length := by
  obtain ⟨_, hr₁, u, v, l, rfl⟩ := (hasCyclic232_iff c).mp h232
  have hr₂ : List.IsRotated c ((v ++ u) ++ [2] ++ List.replicate l 3 ++ [2]) := hr₁.trans
    (isRotated_of_append (u ++ [2] ++ List.replicate l 3 ++ [2]) v (by simp) (by simp))
  obtain ⟨w, l', hw_ne, hrot⟩ : ∃ (w : List ℤ) (l' : ℕ), w ≠ [] ∧
      List.IsRotated c (w ++ [2] ++ List.replicate l' 3 ++ [2]) :=
    if hvu : v ++ u = [] then
      have hl1 : l ≠ 0 := by have h := hr₂.perm.length_eq; simp only [hvu, List.nil_append,
        List.length_append, List.length_singleton, List.length_replicate] at h; omega
      ⟨List.replicate l 3, 0, by simp [hl1], hr₂.trans
        (isRotated_of_append [2] (List.replicate l 3 ++ [2]) (by simp [hvu]) (by simp))⟩
    else ⟨v ++ u, l, hvu, hr₂⟩
  have hlen' : c.length = w.length + l' + 2 := by
    have h := hrot.perm.length_eq
    simp only [List.length_append, List.length_singleton, List.length_replicate] at h; omega
  rcases w.eq_nil_or_concat with rfl | ⟨_ | ⟨x, r'⟩, a, rfl⟩
  · exact absurd rfl hw_ne
  · exact ⟨List.replicate (l' + 1) (-3) ++ [a - 2], by simp,
      (isConj_continuant_of_isRotated hrot).trans
        (by simpa [List.append_assoc] using isConj_continuant_two_threes_two_short a l'),
      by simp only [List.concat_eq_append, List.nil_append, List.length_singleton] at hlen'
         simp only [List.length_append, List.length_replicate, List.length_singleton]; omega⟩
  · rw [List.concat_eq_append] at hrot hlen'
    set p := r' ++ [a - 1] ++ List.replicate l' (-3)
    refine ⟨p ++ [-3, x - 1], by simp, ?_,
      by simp only [p, List.length_append, List.length_cons, List.length_nil] at hlen' ⊢
         simp only [List.length_replicate]; omega⟩
    have htail : continuant ((x :: r' ++ [a]) ++ [2] ++ List.replicate l' 3 ++ [2]) =
        continuant (x :: (p ++ [-2, 1])) := by
      rw [show (x :: r' ++ [a]) ++ [2] ++ List.replicate l' 3 ++ [2] =
            (x :: r') ++ ([a, 2] ++ List.replicate l' 3 ++ [2]) by simp,
          show x :: (p ++ [-2, 1]) = (x :: r') ++ ([a - 1] ++ List.replicate l' (-3) ++ [-2, 1]) by
            simp [p], continuant_append (x :: r'), continuant_append (x :: r'),
          continuant_two_threes_two_tail]
    exact (isConj_continuant_of_isRotated hrot).trans (htail ▸
      (show continuant (p ++ [-2, 1, x]) = continuant (p ++ [-3, x - 1]) by
        simpa [sub_add_cancel, List.append_assoc] using
          (continuant_append_pair_eq_add_one p [] (-3 : ℤ) (x - 1)).symm) ▸
      isConj_continuant_of_isRotated (isRotated_of_append [x] (p ++ [-2, 1]) (by simp) (by simp)))
/-- Any non-proper sequence of length at least `3` is conjugate to a strictly shorter sequence. -/
theorem exists_shorter_isConj_of_not_isProperSeq {c : List ℤ} (hnp : ¬ IsProperSeq c)
    (hlen : 3 ≤ c.length) :
    ∃ c' : List ℤ, c' ≠ [] ∧ IsConj (continuant c) (continuant c') ∧ c'.length < c.length := by
  let P (d : List ℤ) := ∃ c' : List ℤ, c' ≠ [] ∧ IsConj (continuant d) (continuant c') ∧
    c'.length < d.length
  have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases habs : ∃ x ∈ c, |x| < 2
  · obtain ⟨x, hx, hlt⟩ := habs; obtain ⟨a, b, w, hrot⟩ := exists_rot_interior_of_mem hx hlen
    have hlen' : c.length = w.length + 3 := by
      have h := hrot.perm.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
    have hmk (p : List ℤ) (hp : p ≠ []) (hpl : p.length ≤ 2)
        (heq : continuant ([a, x, b] ++ w) = continuant (p ++ w)) : P c :=
      ⟨p ++ w, by simp [hp], heq ▸ isConj_continuant_of_isRotated hrot,
        by simp only [List.length_append]; omega⟩
    rcases (show x = 1 ∨ x = -1 ∨ x = 0 by rw [abs_lt] at hlt; omega) with rfl | rfl | rfl
    · exact hmk [a - 1, b - 1] (by simp) (by simp) (by simpa [sub_add_cancel] using
        (continuant_append_pair_eq_add_one [] w (a - 1) (b - 1)).symm)
    · exact hmk [a + 1, b + 1] (by simp) (by simp) (by simpa [add_sub_cancel_right] using
        (continuant_append_pair_eq_sub_one [] w (a + 1) (b + 1)).symm)
    · exact hmk [a + b] (by simp) (by simp)
        (by simpa using continuant_append_zero_collapse [] w a b)
  · push Not at habs
    have hneg_lift : P (c.map Neg.neg) → P c := fun ⟨c', hc', hj, hl⟩ ↦
      ⟨c'.map Neg.neg, by simp [hc'], by simpa [List.map_map] using isConj_continuant_map_neg hj,
        by simpa using hl⟩
    have h23_of {d : List ℤ} (h23 : IsCyclicTwoThrees d) (hd : 3 ≤ d.length) : P d := by
      obtain ⟨m, hr⟩ := (isCyclicTwoThrees_iff d).mp h23
      have hm : 2 ≤ m := by
        have h := hr.perm.length_eq; simp only [List.length_cons, List.length_replicate] at h; omega
      obtain ⟨c', hc', hj, hl⟩ := isConj_continuant_two_threes_short hm
      exact ⟨c', hc', (isConj_continuant_of_isRotated hr).trans hj, hr.perm.length_eq ▸ hl⟩
    classical
    exact if h232 : HasCyclic232 c then exists_shorter_of_hasCyclic232 h232 hlen
      else if hneg232 : HasCyclicNeg232 c then hneg_lift (exists_shorter_of_hasCyclic232
        ((hasCyclic232_map_neg_iff c).mpr hneg232) (by simpa using hlen))
      else if h23 : IsCyclicTwoThrees c then h23_of h23 hlen
      else hneg_lift (h23_of ((isCyclicTwoThrees_map_neg_iff c).mpr (Classical.byContradiction
        fun hno ↦ hnp ((isProperSeq_iff c).mpr ⟨hne, habs, h232, hneg232, h23, hno⟩)))
        (by simpa using hlen))
/-- Non-proper matrices of minimal length `≥ 3` conjugate to a strictly shorter presentation. -/
theorem exists_shorter_isConj_of_not_isProperMatrix {g : PSL(2, ℤ)} {c : List ℤ}
    (hg : ¬ IsProperMatrix g) (hc : IsMinimalPresentation g c) (hlen : 3 ≤ c.length) :
    ∃ h c', IsConj g h ∧ IsPresentation h c' ∧ c'.length < c.length :=
  let hp := ((isMinimalPresentation_iff g c).mp hc).1
  let ⟨c', hc'_ne, hconj, hlt⟩ := exists_shorter_isConj_of_not_isProperSeq
    (fun hpr ↦ hg ((isProperMatrix_iff g).mpr ⟨c, hp, hpr⟩)) hlen
  ⟨continuant c', c', hp.continuant_eq ▸ hconj, isPresentation_continuant_of_ne_nil hc'_ne, hlt⟩
private lemma exists_proper_or_lt_three_le_length {g : PSL(2, ℤ)} {c : List ℤ}
    (hc : IsMinimalPresentation g c) :
    ∃ h c', IsConj g h ∧ IsMinimalPresentation h c' ∧ c'.length ≤ c.length ∧
      (IsProperMatrix h ∨ c'.length < 3) := by
  generalize hlen : c.length = n
  induction n using Nat.strong_induction_on generalizing g c with | ind n ih =>
    if hlt : c.length < 3 then exact ⟨g, c, IsConj.refl g, hc, hlen.le, .inr hlt⟩
    else if hpr : IsProperMatrix g then exact ⟨g, c, IsConj.refl g, hc, hlen.le, .inl hpr⟩
    else
      obtain ⟨h₁, c₁, hc₁, hp₁, hlt₁⟩ :=
        exists_shorter_isConj_of_not_isProperMatrix hpr hc (by omega)
      have hd₁ := isMinimalPresentation_canonicalMinimalPresentation h₁
      have hd₁_lt := lt_of_le_of_lt (((isMinimalPresentation_iff h₁ _).mp hd₁).2 c₁ hp₁)
        (by omega : c₁.length < n)
      obtain ⟨h', c', hc₂, hm', hle', hd⟩ := ih _ hd₁_lt hd₁ rfl
      exact ⟨h', c', hc₁.trans hc₂, hm', hle'.trans (by omega), hd⟩
/-- Non-proper matrices of minimal length `≥ 3` conjugate to shorter proper ones or length `< 3`. -/
theorem exists_proper_shorter_or_lt_three_of_not_isProperMatrix {g : PSL(2, ℤ)} {c : List ℤ}
    (hg : ¬ IsProperMatrix g) (hc : IsMinimalPresentation g c) (hlen : 3 ≤ c.length) :
    ∃ h c', IsConj g h ∧ IsMinimalPresentation h c' ∧
      ((IsProperMatrix h ∧ c'.length < c.length) ∨ c'.length < 3) := by
  obtain ⟨h₁, c₁, hc₁, hp₁, hlt₁⟩ := exists_shorter_isConj_of_not_isProperMatrix hg hc hlen
  have hd₁ := isMinimalPresentation_canonicalMinimalPresentation h₁
  have hd₁_lt := lt_of_le_of_lt (((isMinimalPresentation_iff h₁ _).mp hd₁).2 c₁ hp₁) hlt₁
  obtain ⟨h', c', hc₂, hm', hle', hd⟩ := exists_proper_or_lt_three_le_length hd₁
  exact ⟨h', c', hc₁.trans hc₂, hm',
    hd.elim (fun hpr ↦ .inl ⟨hpr, lt_of_le_of_lt hle' hd₁_lt⟩) .inr⟩

/-! ### 4. Minimality of Proper Presentations for Their Whole Conjugacy Class -/
/-- Every proper sequence of length at least `3` is minimal for its entire conjugacy class. -/
theorem isMinimalForConjClass_of_isProperSeq {c : List ℤ} (hc : IsProperSeq c)
    (hlen : 3 ≤ c.length) : IsMinimalForConjClass (continuant c) c := by
  obtain ⟨p, hp, hplen, hcp⟩ := exists_isPureSeq_isConj_of_isProperSeq hc hlen
  refine (isMinimalForConjClass_iff _ _).mpr
    ⟨isPresentation_continuant_of_ne_nil hc.ne_nil, fun h d hch hpd ↦ ?_⟩
  have hd₀ := isMinimalPresentation_canonicalMinimalPresentation h
  have hd₀_le := ((isMinimalPresentation_iff h _).mp hd₀).2 d hpd
  obtain ⟨h', d', hhh', hd'_min, hd'_le, hdisj⟩ := exists_proper_or_lt_three_le_length hd₀
  have hd'_p := ((isMinimalPresentation_iff h' d').mp hd'_min).1
  have hp_h' : IsConj (continuant p) h' := hcp.symm.trans (hch.trans hhh')
  have hge3 : 3 ≤ d'.length := by
    by_contra hlt; rcases d' with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
    · exact hd'_p.ne_nil rfl
    · exact not_isConj_singleton_of_isPureSeq hp (by omega) x (hd'_p.continuant_eq ▸ hp_h')
    · exact not_isConj_pair_of_isPureSeq hp (by omega) x y (hd'_p.continuant_eq ▸ hp_h')
    · simp only [List.length_cons] at hlt; omega
  obtain ⟨q, hq, hqlen, hd'q⟩ := exists_isPureSeq_isConj_of_isProperSeq
    ((isProperMatrix_iff_forall_minimal h').mp (hdisj.elim id fun _ ↦ by omega) d' hd'_min) hge3
  have := length_eq_of_isPureSeq_of_isConj hp hq (hp_h'.trans (hd'_p.continuant_eq ▸ hd'q)); omega
/-- A minimal presentation of length `≥ 3` of a proper matrix is minimal for its conjugacy class. -/
theorem isMinimalForConjClass_of_isProperMatrix {g : PSL(2, ℤ)} {c : List ℤ}
    (hg : IsProperMatrix g) (hmin : IsMinimalPresentation g c) (hlen : 3 ≤ c.length) :
    IsMinimalForConjClass g c :=
  ((isMinimalPresentation_iff g c).mp hmin).1.continuant_eq ▸
    isMinimalForConjClass_of_isProperSeq ((isProperMatrix_iff_forall_minimal g).mp hg c hmin) hlen
/-- Conjugating a proper matrix `g` of minimal length `n ≥ 3` by `singleContinuant x` yields `D` of
minimal length `≥ n`; length `n` gives properness, while `> n` makes `D` non-proper and every
proper conjugate `E` of `D` has minimal presentations that are proper of length `n`. -/
theorem conj_singleContinuant_of_isProperMatrix {g : PSL(2, ℤ)} {a : List ℤ}
    (hg : IsProperMatrix g) (ha : IsMinimalPresentation g a) (hlen : 3 ≤ a.length) (x : ℤ) :
    let D : PSL(2, ℤ) := singleContinuant x * g * (singleContinuant x)⁻¹
    (∀ d, IsMinimalPresentation D d → a.length ≤ d.length) ∧
    (∀ d, IsMinimalPresentation D d → d.length = a.length → IsProperSeq d ∧ IsProperMatrix D) ∧
    (∀ d, IsMinimalPresentation D d → a.length < d.length → ¬ IsProperMatrix D ∧
      ∀ E e, IsConj D E → IsProperMatrix E → IsMinimalPresentation E e →
        IsProperSeq e ∧ e.length = a.length) := by
  intro D; have hconj : IsConj g D := isConj_iff.mpr ⟨singleContinuant x, rfl⟩
  have hminC :=
    (isMinimalForConjClass_iff g a).mp (isMinimalForConjClass_of_isProperMatrix hg ha hlen)
  have hap := ((isMinimalPresentation_iff g a).mp ha).1
  have hlb {E e} (hDE : IsConj D E) (he : IsMinimalPresentation E e) : a.length ≤ e.length :=
    hminC.2 E e (hconj.trans hDE) ((isMinimalPresentation_iff E e).mp he).1
  refine ⟨fun d hd ↦ hlb (IsConj.refl D) hd, fun d hd hdeq ↦ ?_, fun d hd hdlt ↦ ?_⟩
  · have hDpr : IsProperMatrix D := Classical.byContradiction fun hDnp ↦ by
      obtain ⟨E, e, hDE, he, hdisj⟩ :=
        exists_proper_shorter_or_lt_three_of_not_isProperMatrix hDnp hd (by omega)
      have := hlb hDE he; rcases hdisj with ⟨_, hlt⟩ | hlt <;> omega
    exact ⟨(isProperMatrix_iff_forall_minimal D).mp hDpr d hd, hDpr⟩
  · refine ⟨fun hDpr ↦ ?_, fun E e hDE hEpr he ↦ ?_⟩
    · have := ((isMinimalForConjClass_iff D d).mp
        (isMinimalForConjClass_of_isProperMatrix hDpr hd (by omega))).2 g a hconj.symm hap; omega
    · have hge := hlb hDE he
      have hle := ((isMinimalForConjClass_iff E e).mp (isMinimalForConjClass_of_isProperMatrix
        hEpr he (by omega))).2 g a (hconj.trans hDE).symm hap
      exact ⟨(isProperMatrix_iff_forall_minimal E).mp hEpr e he, by omega⟩

/-! ### 5. Classification of Pure Presentations in Conjugacy Classes -/
/-- Every pure sequence is a canonical minimal sequence. -/
theorem IsPureSeq.isCanonicalMinimalSeq {c : List ℤ} (hc : IsPureSeq c) :
    IsCanonicalMinimalSeq c := by
  have hms := (isMinimalSeq_iff c).mp hc.isProperSeq.isMinimalSeq
  refine (isCanonicalMinimalSeq_iff c).mpr ⟨hms.1, fun i hi₁ hi₂ ↦ ?_, hms.2.2.1⟩
  have := le_abs.mp (hms.2.1 i hi₁ hi₂)
  have := hc.ne_neg_two (List.getElem_mem (l := c) (n := i) (by omega)); omega
/-- Two pure sequences representing the same element of `PSL(2, ℤ)` are equal. -/
theorem eq_of_isPureSeq_of_continuant_eq {a b : List ℤ} (ha : IsPureSeq a) (hb : IsPureSeq b)
    (heq : continuant a = continuant b) : a = b :=
  eq_of_isCanonicalMinimalSeq_of_continuant_eq ha.isCanonicalMinimalSeq hb.isCanonicalMinimalSeq heq
private lemma pure_c2 {c : List ℤ} (hne : c ≠ []) (hdom : ∀ x ∈ c, x = 2 ∨ 3 ≤ |x|)
    (hcnt : c.count 2 ≤ 1) (hnot : c.count 2 = 0 ∨ ∃ x ∈ c, x ≠ 2 ∧ x ≠ 3) : IsPureSeq c := by
  have hm2 (x : ℤ) (hx : x ∈ c) : x ≠ -2 :=
    (hdom x hx).elim (by omega) fun h3 ↦ by have := le_abs.mp h3; omega
  have hnm {d} (hr : List.IsRotated c d) (h2 : (-2 : ℤ) ∈ d) := hm2 (-2) (hr.mem_iff.mpr h2) rfl
  refine (isPureSeq_iff c).mpr ⟨(isProperSeq_iff c).mpr ⟨hne, fun x hx ↦
    (hdom x hx).elim (fun e ↦ e ▸ (by norm_num : (2 : ℤ) ≤ |2|)) (le_trans (by norm_num)),
    fun h ↦ by obtain ⟨_, hr, _, _, _, rfl⟩ := (hasCyclic232_iff c).mp h
               have := hr.perm.count_eq (a := (2 : ℤ))
               simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
                 List.count_nil] at this; omega,
    fun h ↦ let ⟨_, hr, _, _, _, rfl⟩ := (hasCyclicNeg232_iff c).mp h; hnm hr (by simp),
    fun h ↦ by obtain ⟨_, hr⟩ := (isCyclicTwoThrees_iff c).mp h
               rcases hnot with h0 | ⟨x, hx, hx2, hx3⟩
               · have := List.count_pos_iff.mpr (hr.mem_iff.mpr (by simp : (2 : ℤ) ∈ _)); omega
               · have hm := hr.mem_iff.mp hx; simp only [List.mem_cons, List.mem_replicate] at hm
                 rcases hm with rfl | ⟨_, rfl⟩ <;> [exact hx2 rfl; exact hx3 rfl],
    fun h ↦ let ⟨_, hr⟩ := (isCyclicNegTwoThrees_iff c).mp h; hnm hr (by simp)⟩, hm2⟩
private lemma pure_dec {c : List ℤ} (h : c ≠ [] ∧ (∀ x ∈ c, x = 2 ∨ 3 ≤ |x|) ∧ c.count 2 ≤ 1 ∧
    (c.count 2 = 0 ∨ ∃ x ∈ c, x ≠ 2 ∧ x ≠ 3)) : IsPureSeq c := pure_c2 h.1 h.2.1 h.2.2.1 h.2.2.2
/-- `List.replicate n 3` and `List.replicate n (-3)` (`n ≥ 3`) are pure, conjugate, not rotated. -/
theorem counterexample_pure_conj_replicate_three {n : ℕ} (hn : 3 ≤ n) :
    IsPureSeq (List.replicate n 3) ∧ IsPureSeq (List.replicate n (-3)) ∧
    IsConj (continuant (List.replicate n 3)) (continuant (List.replicate n (-3))) ∧
    ¬ List.IsRotated (List.replicate n 3) (List.replicate n (-3)) := by
  have hp (a : ℤ) (ha : 3 ≤ |a|) (ha2 : a ≠ 2) : IsPureSeq (List.replicate n a) :=
    pure_c2 (by simp; omega) (fun x hx ↦ .inr (by rw [List.mem_replicate] at hx; rwa [hx.2]))
      (by simp [List.count_replicate, ha2]) (.inl (by simp [List.count_replicate, ha2]))
  refine ⟨hp 3 (by norm_num) (by decide), hp (-3) (by norm_num) (by decide),
    isConj_continuant_replicate_three_neg_three n, fun hrot ↦ ?_⟩
  have := List.mem_replicate.mp (hrot.mem_iff.mpr (List.mem_replicate.mpr ⟨by omega, rfl⟩)); omega
/-- Pure presentations in the conjugacy class of a pure sequence of length `≥ 3`. -/
theorem theorem_conj_pure_classification {a : List ℤ} (ha : IsPureSeq a) (hlen : 3 ≤ a.length) :
    (∀ b, List.IsRotated a b →
      IsPureSeq b ∧ IsMinimalPresentation (continuant b) b ∧
        IsMinimalForConjClass (continuant b) b ∧ IsConj (continuant a) (continuant b)) ∧
    (∀ b, IsPresentation (continuant a) b → IsPureSeq b → b = a) ∧
    (∀ B b, IsConj (continuant a) B → IsPresentation B b → IsPureSeq b →
      List.IsRotated a b ∨
        (a = List.replicate a.length 3 ∧ b = List.replicate a.length (-3)) ∨
        (a = List.replicate a.length (-3) ∧ b = List.replicate a.length 3)) := by
  refine ⟨fun b hrot ↦ let hb := (isPureSeq_iff_of_isRotated hrot).mp ha
    ⟨hb, hb.isProperSeq.isMinimalPresentation,
      isMinimalForConjClass_of_isProperSeq hb.isProperSeq (hrot.perm.length_eq ▸ hlen),
      isConj_continuant_of_isRotated hrot⟩,
    fun b hp hb ↦ eq_of_isPureSeq_of_continuant_eq hb ha hp.continuant_eq, fun B b hconj hp hb ↦ ?_⟩
  rcases (isConj_continuant_iff_of_isPureSeq ha hb).mp (hp.continuant_eq ▸ hconj) with
    hrot | ⟨n, _, ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩⟩
  · exact .inl hrot
  · exact .inr (.inl (by have hn : n = a.length := by simpa using (congrArg List.length ha3).symm
                         exact ⟨hn ▸ ha3, hn ▸ hb3⟩))
  · exact .inr (.inr (by have hn : n = a.length := by simpa using (congrArg List.length ha3).symm
                         exact ⟨hn ▸ ha3, hn ▸ hb3⟩))
/-- Away from constant `±3` sequences, pure conjugates of `continuant a` are exactly rotations. -/
theorem theorem_conj_pure_unique_of_ne_replicate_three {a : List ℤ} (ha : IsPureSeq a)
    (hlen : 3 ≤ a.length) (h3 : a ≠ List.replicate a.length 3)
    (hm3 : a ≠ List.replicate a.length (-3)) (b : List ℤ) :
    (IsPureSeq b ∧ ∃ B, IsConj (continuant a) B ∧ IsMinimalPresentation B b) ↔
      List.IsRotated a b := by
  have hcl := theorem_conj_pure_classification ha hlen
  refine ⟨fun ⟨hb, B, hconj, hmin⟩ ↦ ?_, fun hrot ↦
    let ⟨hb, hmin, _, hconj⟩ := hcl.1 b hrot; ⟨hb, continuant b, hconj, hmin⟩⟩
  rcases hcl.2.2 B b hconj ((isMinimalPresentation_iff B b).mp hmin).1 hb with
    hrot | ⟨e, _⟩ | ⟨e, _⟩ <;> [exact hrot; exact absurd e h3; exact absurd e hm3]
/-- Every proper matrix of minimal length `≥ 3` is conjugate to a pure matrix of equal length. -/
theorem theorem_conj_proper_to_pure {g : PSL(2, ℤ)} {a : List ℤ} (hg : IsProperMatrix g)
    (ha : IsMinimalPresentation g a) (hlen : 3 ≤ a.length) :
    ∃ h b, IsConj g h ∧ IsMinimalPresentation h b ∧ IsPureSeq b ∧ b.length = a.length :=
  let ⟨b, hb, hblen, hconj⟩ :=
    exists_isPureSeq_isConj_of_isProperSeq ((isProperMatrix_iff_forall_minimal g).mp hg a ha) hlen
  ⟨continuant b, b, ((isMinimalPresentation_iff g a).mp ha).1.continuant_eq ▸ hconj,
    hb.isProperSeq.isMinimalPresentation, hb, hblen⟩
/-- Non-proper matrices of minimal length `≥ 3` conjugate to a pure matrix or length `≤ 2`. -/
theorem theorem_conj_not_proper_to_pure_or_le_two {g : PSL(2, ℤ)} {a : List ℤ}
    (hg : ¬ IsProperMatrix g) (ha : IsMinimalPresentation g a) (hlen : 3 ≤ a.length) :
    ∃ h b, IsConj g h ∧ IsMinimalPresentation h b ∧
      ((IsPureMatrix h ∧ IsPureSeq b) ∨ b.length ≤ 2) := by
  obtain ⟨h₁, b₁, hc₁, hb₁, hdisj⟩ :=
    exists_proper_shorter_or_lt_three_of_not_isProperMatrix hg ha hlen
  if h3 : 3 ≤ b₁.length then
    obtain ⟨h₂, b₂, hc₂, hb₂, hp₂, _⟩ :=
      theorem_conj_proper_to_pure (hdisj.elim And.left fun _ ↦ by omega) hb₁ h3
    exact ⟨h₂, b₂, hc₁.trans hc₂, hb₂,
      .inl ⟨(isPureMatrix_iff h₂).mpr ⟨b₂, ((isMinimalPresentation_iff h₂ b₂).mp hb₂).1, hp₂⟩, hp₂⟩⟩
  else exact ⟨h₁, b₁, hc₁, hb₁, .inr (by omega)⟩

/-! ### 6. Worked Examples -/
private lemma sl_c (A : SL(2, ℤ)) (l : List ℤ) (s : Bool)
    (h : let M : Matrix (Fin 2) (Fin 2) ℤ := A
      let N := if s then Matrix.continuant l else -Matrix.continuant l
      M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1) :
    (A : PSL(2, ℤ)) = continuant l := by
  rw [← mk_continuant]; cases s
  · rw [show A = -SpecialLinearGroup.continuant l from Subtype.ext (by
      rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_continuant]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h]), mk_neg]
  · exact congrArg QuotientGroup.mk (Subtype.ext (by
      rw [SpecialLinearGroup.coe_continuant]; ext i j; fin_cases i <;> fin_cases j <;> simp [h]))
private lemma isMinPres_dec {c : List ℤ}
    (h : c ≠ [] ∧ (∀ i : Fin c.length, 0 < i.1 → i.1 + 1 < c.length → 2 ≤ c[i] ∨ c[i] ≤ -3) ∧
      (2 : ℤ) ∉ c) : IsMinimalPresentation (continuant c) c :=
  ((isCanonicalMinimalSeq_iff c).mpr ⟨h.1, fun i h1 h2 ↦ h.2.1 ⟨i, by omega⟩ h1 h2, fun hi ↦
    let ⟨_, _, _, _, _, e⟩ := (hasInterior232_iff c).mp hi
    h.2.2 (by rw [e]; simp)⟩).isMinimalPresentation
/-- Worked reduction of `M(3, 3, -4, 0) = [[8, -35], [3, -13]]` to `M(3, -1) = [[4, 3], [1, 1]]`. -/
theorem example_dimhigh_a :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![8, -35], ![3, -13]], by decide⟩
    let R : SL(2, ℤ) := ⟨Matrix.of ![![4, 3], ![1, 1]], by decide⟩
    let B : PSL(2, ℤ) := (singleContinuant 3)⁻¹
    (A : PSL(2, ℤ)) = continuant [3, 3, -4, 0] ∧ (R : PSL(2, ℤ)) = continuant [3, -1] ∧
      B * (A : PSL(2, ℤ)) * B⁻¹ = (R : PSL(2, ℤ)) ∧ ¬ IsProperMatrix (A : PSL(2, ℤ)) := by
  intro A R B; have hA := sl_c A [3, 3, -4, 0] false (by simp [A, singleContinuant_mul])
  have hR := sl_c R [3, -1] false (by simp [R, singleContinuant_mul])
  refine ⟨hA, hR, by rw [hA, hR, show B * continuant [3, 3, -4, 0] * B⁻¹ = continuant [3, -4, 0, 3]
    by simpa [B] using conj_singleContinuant_head_inv 3 [3, -4, 0]]; simpa using
    continuant_append_zero_collapse ([3] : List ℤ) [] (-4 : ℤ) 3, fun hpr ↦ by
    have h0 := ((isProperMatrix_iff_forall_minimal _).mp hpr _
      (hA.symm ▸ isMinPres_dec (by decide))).two_le_abs (by simp : (0 : ℤ) ∈ _); norm_num at h0⟩
/-- Two-step conjugation reduction of `M(1, -2, 5, -4, 2)` to `M(-5, -4, 5)`. -/
theorem example_dimhigh_b :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![150, -67], ![103, -46]], by decide⟩
    let Dm : SL(2, ℤ) := ⟨Matrix.of ![![88, 21], ![67, 16]], by decide⟩
    let Em : SL(2, ℤ) := ⟨Matrix.of ![![-100, 19], ![21, -4]], by decide⟩
    let D : PSL(2, ℤ) := singleContinuant 2 * (A : PSL(2, ℤ)) * (singleContinuant 2)⁻¹
    (A : PSL(2, ℤ)) = continuant [1, -2, 5, -4, 2] ∧
      D = continuant [1, -3, 5, -4] ∧ D = (Dm : PSL(2, ℤ)) ∧
      singleContinuant (-4) * D * (singleContinuant (-4))⁻¹ = continuant [-5, -4, 5] ∧
      continuant [-5, -4, 5] = (Em : PSL(2, ℤ)) ∧ IsPureSeq [-5, -4, 5] := by
  intro A Dm Em D; have hA := sl_c A [1, -2, 5, -4, 2] true (by simp [A, singleContinuant_mul])
  have hD : D = continuant [1, -3, 5, -4] := by
    rw [show D = continuant [2, 1, -2, 5, -4] by
      simp only [D, hA]; simpa using conj_singleContinuant_last [1, -2, 5, -4] 2]
    simpa using (continuant_append_pair_eq_add_one ([] : List ℤ) [5, -4] (1 : ℤ) (-3)).symm
  refine ⟨hA, hD, hD.trans (sl_c Dm _ true (by simp [Dm, singleContinuant_mul])).symm, by
    rw [hD, show singleContinuant (-4) * continuant [1, -3, 5, -4] * (singleContinuant (-4))⁻¹ =
      continuant [-4, 1, -3, 5] by simpa using conj_singleContinuant_last [1, -3, 5] (-4)]
    simpa using (continuant_append_pair_eq_add_one ([] : List ℤ) [5] (-5 : ℤ) (-4)).symm,
    (sl_c Em _ false (by simp [Em, singleContinuant_mul])).symm, pure_dec (by decide)⟩
/-- Conjugation reduction of `M(-2, 5, 5, 2, -2)` to `M(5, 3, 3, 6)`. -/
theorem example_dimhigh_c :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![-243, -95], ![110, 43]], by decide⟩
    let Em : SL(2, ℤ) := ⟨Matrix.of ![![208, -37], ![45, -8]], by decide⟩
    let B : PSL(2, ℤ) := (continuant [-2, 5])⁻¹
    (A : PSL(2, ℤ)) = continuant [-2, 5, 5, 2, -2] ∧
      B * (A : PSL(2, ℤ)) * B⁻¹ = continuant [5, 3, 3, 6] ∧
      continuant [5, 3, 3, 6] = (Em : PSL(2, ℤ)) ∧ IsPureSeq [5, 3, 3, 6] := by
  intro A Em B; have hA := sl_c A [-2, 5, 5, 2, -2] false (by simp [A, singleContinuant_mul])
  refine ⟨hA, by rw [hA, show B * continuant [-2, 5, 5, 2, -2] * B⁻¹ = continuant [5, 2, -2, -2, 5]
      by simpa [B] using conj_continuant_rotate_take_inv [-2, 5, 5, 2, -2] 2]; simpa using
    continuant_append_replicate_neg_two ([5] : List ℤ) [] (2 : ℤ) 5 2,
    (sl_c Em _ true (by simp [Em, singleContinuant_mul])).symm, pure_dec (by decide)⟩
/-- Conjugation reduction of `M(3, 2, -4, 3, -2, 5, 2, 3)` to `M(4, 2, 5, -3, -3, -3, -5)`. -/
theorem example_dimhigh_d :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![4132, -1687], ![1619, -661]], by decide⟩
    let Em : SL(2, ℤ) := ⟨Matrix.of ![![3266, 707], ![947, 205]], by decide⟩
    let B : PSL(2, ℤ) := (continuant [3, 2, -4])⁻¹
    (A : PSL(2, ℤ)) = continuant [3, 2, -4, 3, -2, 5, 2, 3] ∧
      B * (A : PSL(2, ℤ)) * B⁻¹ = continuant [3, -2, 4, -3, -3, -3, -5] ∧
      continuant [3, -2, 4, -3, -3, -3, -5] = (Em : PSL(2, ℤ)) ∧
      continuant [3, -2, 4, -3, -3, -3, -5] = continuant [4, 2, 5, -3, -3, -3, -5] ∧
      IsPureSeq [4, 2, 5, -3, -3, -3, -5] ∧
      continuant [3, -2, 4, -3, -3, -3, -5] ≠ continuant [4, 2, 5, -3, -3, -3, 5] := by
  intro A Em B
  have hA := sl_c A [3, 2, -4, 3, -2, 5, 2, 3] true (by simp [A, singleContinuant_mul])
  have hfl : continuant [3, -2, 4, -3, -3, -3, -5] = continuant [4, 2, 5, -3, -3, -3, -5] := by
    simpa using continuant_append_replicate_neg_two ([] : List ℤ) [-3, -3, -3, -5] (3 : ℤ) 4 1
  refine ⟨hA, by
    rw [hA, show B * continuant [3, 2, -4, 3, -2, 5, 2, 3] * B⁻¹ =
        continuant [3, -2, 5, 2, 3, 3, 2, -4] by
      simpa [B] using conj_continuant_rotate_take_inv [3, 2, -4, 3, -2, 5, 2, 3] 3]
    simpa using continuant_append_two_threes_two ([3, -2] : List ℤ) [] (5 : ℤ) (-4) 2,
    (sl_c Em _ false (by simp [Em, singleContinuant_mul])).symm, hfl, pure_dec (by decide),
    fun h ↦ absurd (eq_of_isPureSeq_of_continuant_eq (pure_dec (by decide)) (pure_dec (by decide))
      (hfl ▸ h)) (by decide)⟩
/-- Conjugation reduction of `M(3, 3, 2, 3, 3)` to `M(-3, -3, -3, -4)`. -/
theorem example_dimhigh_e :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![80, -31], ![31, -12]], by decide⟩
    let Em : SL(2, ℤ) := ⟨Matrix.of ![![-76, -21], ![29, 8]], by decide⟩
    let B₁ : PSL(2, ℤ) := (singleContinuant 3)⁻¹
    let B₂ : PSL(2, ℤ) := (continuant [2, -3])⁻¹
    (A : PSL(2, ℤ)) = continuant [3, 3, 2, 3, 3] ∧
      B₁ * (A : PSL(2, ℤ)) * B₁⁻¹ = continuant [3, 2, 3, 3, 3] ∧
      continuant [3, 2, 3, 3, 3] = continuant [2, -3, -3, -2, 2] ∧
      (B₂ * B₁) * (A : PSL(2, ℤ)) * (B₂ * B₁)⁻¹ = continuant [-3, -3, -3, -4] ∧
      continuant [-3, -3, -3, -4] = (Em : PSL(2, ℤ)) ∧ IsPureSeq [-3, -3, -3, -4] := by
  intro A Em B₁ B₂; have hA := sl_c A [3, 3, 2, 3, 3] true (by simp [A, singleContinuant_mul])
  have hB1 : B₁ * (A : PSL(2, ℤ)) * B₁⁻¹ = continuant [3, 2, 3, 3, 3] := by
    rw [hA]; simpa [B₁] using conj_singleContinuant_head_inv 3 [3, 2, 3, 3]
  have hmid : continuant [3, 2, 3, 3, 3] = continuant [2, -3, -3, -2, 2] := by
    simpa using continuant_two_threes_twos 3 3 2 0
  refine ⟨hA, hB1, hmid, by
    rw [show (B₂ * B₁) * (A : PSL(2, ℤ)) * (B₂ * B₁)⁻¹ = B₂ * (B₁ * (A : PSL(2, ℤ)) * B₁⁻¹) * B₂⁻¹
      by group, hB1, hmid, show B₂ * continuant [2, -3, -3, -2, 2] * B₂⁻¹ =
        continuant [-3, -2, 2, 2, -3] by
      simpa [B₂] using conj_continuant_rotate_take_inv [2, -3, -3, -2, 2] 2]
    simpa using continuant_append_replicate_two ([-3] : List ℤ) [] (-2 : ℤ) (-3) 2,
    (sl_c Em _ false (by simp [Em, singleContinuant_mul])).symm, pure_dec (by decide)⟩
/-- Conjugacy orbit of `A = [[47, -224], [17, -81]]` and its pure orbit `M(-3, 2, 5)`. -/
theorem example_conj_pure_orbit :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![47, -224], ![17, -81]], by decide⟩
    let B : SL(2, ℤ) := ⟨Matrix.of ![![30, 17], ![7, 4]], by decide⟩
    let P₁ : SL(2, ℤ) := ⟨Matrix.of ![![-32, 7], ![9, -2]], by decide⟩
    let P₂ : SL(2, ℤ) := ⟨Matrix.of ![![29, 9], ![16, 5]], by decide⟩
    let P₃ : SL(2, ℤ) := ⟨Matrix.of ![![37, -16], ![7, -3]], by decide⟩
    (A : PSL(2, ℤ)) = continuant [3, 5, 2, 2, 2, -4, 0] ∧
      (A : PSL(2, ℤ)) = continuant [3, 4, -4, -5, 0] ∧
      IsMinimalPresentation (A : PSL(2, ℤ)) [3, 4, -4, -5, 0] ∧ ¬ IsProperMatrix (A : PSL(2, ℤ)) ∧
      (B : PSL(2, ℤ)) = continuant [4, -4, -2] ∧ IsConj (A : PSL(2, ℤ)) (B : PSL(2, ℤ)) ∧
      IsProperMatrix (B : PSL(2, ℤ)) ∧ ¬ IsPureMatrix (B : PSL(2, ℤ)) ∧
      (P₁ : PSL(2, ℤ)) = continuant [-3, 2, 5] ∧ (P₂ : PSL(2, ℤ)) = continuant [2, 5, -3] ∧
      (P₃ : PSL(2, ℤ)) = continuant [5, -3, 2] ∧
      (singleContinuant 4)⁻¹ * (B : PSL(2, ℤ)) * singleContinuant 4 = (P₁ : PSL(2, ℤ)) ∧
      IsConj (A : PSL(2, ℤ)) (P₁ : PSL(2, ℤ)) ∧ IsConj (A : PSL(2, ℤ)) (P₂ : PSL(2, ℤ)) ∧
      IsConj (A : PSL(2, ℤ)) (P₃ : PSL(2, ℤ)) ∧
      ∀ Q b, (IsConj (A : PSL(2, ℤ)) Q ∧ IsPresentation Q b ∧ IsPureSeq b) ↔
        (b = [-3, 2, 5] ∨ b = [2, 5, -3] ∨ b = [5, -3, 2]) ∧ Q = continuant b := by
  intro A B P₁ P₂ P₃
  have hA2 := sl_c A [3, 4, -4, -5, 0] true (by simp [A, singleContinuant_mul])
  have hB := sl_c B [4, -4, -2] true (by simp [B, singleContinuant_mul])
  have hP1 := sl_c P₁ [-3, 2, 5] true (by simp [P₁, singleContinuant_mul])
  have hP2 := sl_c P₂ [2, 5, -3] false (by simp [P₂, singleContinuant_mul])
  have hP3 := sl_c P₃ [5, -3, 2] false (by simp [P₃, singleContinuant_mul])
  have hAmin := hA2.symm ▸ isMinPres_dec (c := [3, 4, -4, -5, 0]) (by decide)
  have hAB : IsConj (A : PSL(2, ℤ)) (B : PSL(2, ℤ)) := hA2 ▸ hB ▸
    (show continuant [4, -4, -5, 0, 3] = continuant [4, -4, -2] by
      simpa using continuant_append_zero_collapse ([4, -4] : List ℤ) [] (-5 : ℤ) 3) ▸
    isConj_continuant_of_isRotated ⟨1, rfl⟩
  have hBP1 : (singleContinuant 4)⁻¹ * (B : PSL(2, ℤ)) * singleContinuant 4 = (P₁ : PSL(2, ℤ)) := by
    rw [hB, hP1, conj_singleContinuant_head_inv 4 [-4, -2]]
    simpa using continuant_append_replicate_neg_two ([] : List ℤ) [] (-4 : ℤ) 4 1
  have hP1p : IsPureSeq [-3, 2, 5] := pure_dec (by decide)
  have hBpr : IsProperSeq [4, -4, -2] :=
    (isProperSeq_iff_of_isRotated (⟨2, rfl⟩ : List.IsRotated [-4, -2, 4] _)).mp
      ((show InteriorTwoFlip [-3, 2, 5] [-4, -2, 4] by
        simpa using InteriorTwoFlip.twoToNegTwo [] [] (-3) 5).isProperSeq hP1p.isProperSeq)
  have hBmin := hB.symm ▸ hBpr.isMinimalPresentation
  have hAP1 : IsConj (A : PSL(2, ℤ)) (P₁ : PSL(2, ℤ)) :=
    hAB.trans (isConj_iff.mpr ⟨(singleContinuant 4)⁻¹, by simpa [inv_inv] using hBP1⟩)
  refine ⟨hA2.trans (by
      simpa using (continuant_append_replicate_two ([3] : List ℤ) [0] 5 (-4) 3).symm),
    hA2, hAmin, fun hpr ↦ by
      have h0 := ((isProperMatrix_iff_forall_minimal _).mp hpr _ hAmin).two_le_abs
        (by simp : (0 : ℤ) ∈ _); norm_num at h0,
    hB, hAB, (isProperMatrix_iff _).mpr ⟨_, ((isMinimalPresentation_iff _ _).mp hBmin).1, hBpr⟩,
    fun hpu ↦ by
      obtain ⟨c, hpc, hcp⟩ := (isPureMatrix_iff _).mp hpu
      have heq := ((existsUnique_isMinimalPresentation_iff (B : PSL(2, ℤ)) hBmin).mpr
        fun i _ h2 ↦ by obtain rfl : i = 1 := by simp only [List.length_cons, List.length_nil] at h2
                                                 omega
                        norm_num) c (hpc.continuant_eq ▸ hcp.isProperSeq.isMinimalPresentation)
      subst heq; exact hcp.ne_neg_two (by simp) rfl,
    hP1, hP2, hP3, hBP1, hAP1, hAP1.trans (hP1 ▸ hP2 ▸ isConj_continuant_of_isRotated ⟨1, rfl⟩),
    hAP1.trans (hP1 ▸ hP3 ▸ isConj_continuant_of_isRotated ⟨2, rfl⟩), fun Q b ↦ ?_⟩
  have hrot : List.IsRotated ([-3, 2, 5] : List ℤ) b ↔
      b = [-3, 2, 5] ∨ b = [2, 5, -3] ∨ b = [5, -3, 2] :=
    ⟨fun ⟨k, hk⟩ ↦ by have : k % 3 < 3 := Nat.mod_lt k (by decide)
                      rw [← List.rotate_mod] at hk; interval_cases hkm : k % 3 <;> simp [← hk],
     fun h ↦ h.elim (· ▸ ⟨0, by simp⟩) (fun h' ↦ h'.elim (· ▸ ⟨1, rfl⟩) (· ▸ ⟨2, rfl⟩))⟩
  refine ⟨fun ⟨hAQ, hQb, hbp⟩ ↦ ⟨hrot.mp ((theorem_conj_pure_unique_of_ne_replicate_three hP1p
      (by simp) (by decide) (by decide) b).mp ⟨hbp, Q, hP1 ▸ hAP1.symm.trans hAQ,
        hQb.continuant_eq ▸ hbp.isProperSeq.isMinimalPresentation⟩), hQb.continuant_eq.symm⟩,
    fun ⟨hb, hQ⟩ ↦ hQ ▸ let hr := hrot.mpr hb; let hbp := (isPureSeq_iff_of_isRotated hr).mp hP1p
      ⟨hAP1.trans (hP1 ▸ isConj_continuant_of_isRotated hr),
        isPresentation_continuant_of_ne_nil hbp.isProperSeq.ne_nil, hbp⟩⟩

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
