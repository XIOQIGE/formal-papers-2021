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
public import Papers.arxiv_2104_01274.WordNormalForm
public import Papers.arxiv_2104_01274.StrongPureWord
public import Papers.arxiv_2104_01274.LengthTwoSyllables

/-!
# Cyclic `P`-Syllables, Master Pure Conjugacy, and Syllable Lower Bounds

Computes cyclic `P`-syllable invariants for `IsPureSeq`, proves `isConj_continuant_iff_of_isPureSeq`
(including `List.replicate n 3 ~ List.replicate n (-3)`), and proves length-`1`/`2` separation.
Supports `07_Conjugacy.tex` (``, ``, `arXiv:2104.01274v1`); as
proved below, `(List.replicate n 3, List.replicate n (-3))` (`1 ≤ n`) are the unique non-rotated
conjugate pure pairs (refining Theorem 5.10(i)). -/

public section
open scoped MatrixGroups
namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Cyclic Conjugacy, List Splitting, and Syllable Primitives -/

private lemma isRot_split {α : Type*} {a b : List α} (h : List.IsRotated a b) :
    ∃ u v, a = u ++ v ∧ b = v ++ u := let ⟨k, e⟩ := h
  ⟨_, _, (List.take_append_drop (k % a.length) a).symm, e ▸ List.rotate_eq_drop_append_take_mod⟩

/-- Cyclically rotated continuants yield conjugate elements in `PSL(2, ℤ)`. -/
theorem isConj_continuant_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    IsConj (continuant c₁) (continuant c₂) := by
  obtain ⟨u, v, rfl, rfl⟩ := isRot_split h
  rw [continuant_append, continuant_append, isConj_iff]; exact ⟨(continuant u)⁻¹, by group⟩

private lemma isConj_hyp_iff {g₁ g₂ : PSL(2, ℤ)} {s₁ s₂ : List PSyllable}
    (h₁ : conjClassSP g₁ = .hyp s₁) (h₂ : conjClassSP g₂ = .hyp s₂) :
    IsConj g₁ g₂ ↔ List.IsRotated s₁ s₂ := by
  rw [isConj_iff_conjClassSP_equiv, h₁, h₂, ConjClassSP.equiv_hyp_iff]
private lemma conjClassSP_hyp_of_isConj {g₁ g₂ : PSL(2, ℤ)} {s : List PSyllable}
    (hc : IsConj g₁ g₂) (h₂ : conjClassSP g₂ = .hyp s) :
    ∃ t, conjClassSP g₁ = .hyp t ∧ List.IsRotated t s := by
  have h := (isConj_iff_conjClassSP_equiv _ _).mp hc; rw [h₂] at h
  cases h₁ : conjClassSP g₁ with
  | hyp t => rw [h₁, ConjClassSP.equiv_hyp_iff] at h; exact ⟨t, rfl, h⟩
  | _ => rw [h₁] at h; simp [ConjClassSP.equiv_def] at h
private lemma map_neg_ge3 {b : List ℤ} (h : ∀ x ∈ b, x ≤ -3) : ∀ y ∈ b.map Neg.neg, 3 ≤ y :=
  fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := h x hx; omega
private lemma map_neg_ge2 {b : List ℤ} (h : ∀ x ∈ b, x ≤ -3) : ∀ y ∈ b.map Neg.neg, 2 ≤ y :=
  fun y hy ↦ by have := map_neg_ge3 h y hy; omega
private lemma isRot_mem {α : Type*} {c : List α} {x : α} (hx : x ∈ c) :
    ∃ r, List.IsRotated c (x :: r) := let ⟨u, v, e⟩ := List.append_of_mem hx
  ⟨v ++ u, e ▸ by simpa [List.append_assoc] using List.isRotated_append (l := u) (l' := x :: v)⟩
private lemma split_flatMap {α β : Type*} {f : α → List β} :
    ∀ {xs : List α} {u v : List β}, xs.flatMap f = u ++ v → v ≠ [] →
      ∃ p₁ x p₂ w₁ w₂, xs = p₁ ++ [x] ++ p₂ ∧ f x = w₁ ++ w₂ ∧ w₂ ≠ [] ∧
        u = p₁.flatMap f ++ w₁ ∧ v = w₂ ++ p₂.flatMap f
  | [], _, _, h, hv => absurd (List.append_eq_nil_iff.mp h.symm).2 hv
  | x :: xs, u, v, h, hv => by
    rcases List.append_eq_append_iff.mp (List.flatMap_cons.symm.trans h) with
      ⟨t, hu, hfx⟩ | ⟨_ | ⟨b, bs⟩, hfx, hv'⟩
    · obtain ⟨p₁, y, p₂, w₁, w₂, rfl, e, hw, ht, hv''⟩ := split_flatMap hfx hv
      exact ⟨x :: p₁, y, p₂, w₁, w₂, rfl, e, hw, by simp [hu, ht], hv''⟩
    · obtain ⟨p₁, y, p₂, w₁, w₂, rfl, e, hw, hu', hv''⟩ :=
        split_flatMap (u := []) (v := v) (by simpa using hv'.symm) hv
      exact ⟨x :: p₁, y, p₂, w₁, w₂, rfl, e, hw, by simp [hfx, hu'.symm], hv''⟩
    · exact ⟨[], x, xs, u, b :: bs, rfl, hfx, by simp, by simp, hv'⟩
private lemma rep_ne_le_left {a b : PSyllable} (hab : a ≠ b) {k : ℕ} {s u v : List PSyllable}
    (h : List.replicate k a ++ s = u ++ b :: v) :
    ∃ u', u = List.replicate k a ++ u' ∧ s = u' ++ b :: v := by
  rcases List.append_eq_append_iff.mp h with ⟨t, rfl, h'⟩ | ⟨_ | ⟨_, _⟩, h', h''⟩
  · exact ⟨t, rfl, h'⟩
  · simp only [List.append_nil] at h'; simp only [List.nil_append] at h''
    exact ⟨[], by simp [h'], h''.symm⟩
  · rw [List.cons_append, List.cons.injEq] at h''
    exact absurd (List.mem_replicate.mp (by rw [h', ← h''.1]; simp : b ∈ _)).2 hab.symm
private lemma has232_of_not_cyc {c : List ℤ} (h : ¬ HasCyclic232 c) : ¬ Has232 c := fun h' ↦
  let ⟨u, v, l, e⟩ := (has232_iff _).mp h'; h ((hasCyclic232_iff _).mpr ⟨c, .refl c, u, v, l, e⟩)
private lemma not_has232_mid {a b c : List ℤ} (h : ¬ Has232 (a ++ b ++ c)) : ¬ Has232 b :=
  fun h' ↦ let ⟨u, v, l, e⟩ := (has232_iff _).mp h'
    h ((has232_iff _).mpr ⟨a ++ u, v ++ c, l, by simp [e, List.append_assoc]⟩)
private lemma has232_reverse {c : List ℤ} : Has232 c.reverse ↔ Has232 c := by
  have fwd : ∀ d : List ℤ, Has232 d → Has232 d.reverse := fun d h ↦
    let ⟨u, v, l, e⟩ := (has232_iff _).mp h; (has232_iff _).mpr
      ⟨v.reverse, u.reverse, l, by simpa [List.append_assoc] using congrArg List.reverse e⟩
  exact ⟨fun h ↦ by simpa using fwd c.reverse h, fwd c⟩
private lemma not_has232_cons_3 {ys : List ℤ} (h : ¬ Has232 (2 :: 3 :: ys)) :
    ¬ Has232 (2 :: ys) := fun h' ↦ by
  obtain ⟨_ | ⟨_, as⟩, b, l, e⟩ := (has232_iff _).mp h'
  · simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at e
    exact h ((has232_iff _).mpr ⟨[], b, l + 1, by simp [List.replicate_succ, e]⟩)
  · simp only [List.cons_append, List.cons.injEq] at e
    exact h ((has232_iff _).mpr ⟨2 :: 3 :: as, b, l, by simp [e.2]⟩)
private lemma no11_negCont : ∀ {b : List ℤ}, (∀ x ∈ b, 3 ≤ x) → ∀ {t : List PSyllable},
    (∀ u v, t ≠ u ++ [.one, .one] ++ v) →
    ∀ u v, negContinuantSyllables b ++ t ≠ u ++ [.one, .one] ++ v
  | [], _, _, ht, u, v, e => ht u v (by simpa using e)
  | x :: xs, h3, _, ht, u, v, e => by
    have := h3 x (by simp)
    rw [negContinuantSyllables_cons, show (x - 2).toNat = (x - 3).toNat + 1 by omega,
      List.replicate_succ] at e
    rcases u with _ | ⟨_, _⟩; · simp at e
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨u'', _, h'⟩ := rep_ne_le_left (a := .two) (b := .one) (by decide)
      (k := (x - 3).toNat + 1) (by simpa [List.replicate_succ, List.append_assoc] using e.2)
    exact no11_negCont (b := xs) (fun y hy ↦ h3 y (by simp [hy])) ht u'' v
      (by simpa [List.append_assoc] using h')

/-! ### 2. `dblTwoFirst`, `isNegHead`, Reversal, and Involution Duality -/

private lemma negCont_eq_map_inv : ∀ b : List ℤ,
    negContinuantSyllables b = (posContinuantSyllables b).map PSyllable.inv
  | [] => by simp | _ :: xs => by simp [negCont_eq_map_inv xs]
private lemma negBlock_eq_map_inv (b : List ℤ) :
    negBlockSyllables b = (posBlockSyllables b).map PSyllable.inv := by
  rcases b with _ | ⟨_, _⟩ <;> simp [negCont_eq_map_inv]
private lemma two_cons_posCont_rev : ∀ c : List ℤ,
    .two :: (posContinuantSyllables c).reverse = posContinuantSyllables c.reverse ++ [.two]
  | [] => by simp
  | x :: xs => by
    rw [posContinuantSyllables_cons, List.cons_append, List.reverse_cons, List.reverse_append,
      List.reverse_replicate, List.reverse_cons, posContinuantSyllables_append,
      posContinuantSyllables_cons, posContinuantSyllables_nil, List.append_nil, ← List.cons_append,
      ← List.cons_append, two_cons_posCont_rev xs]; simp [List.append_assoc]
private lemma posBlockSyllables_reverse (P : List ℤ) :
    (posBlockSyllables P).reverse = posBlockSyllables P.reverse := by
  rcases P with _ | ⟨x, xs⟩; · simp
  rcases hPr : (x :: xs).reverse with _ | ⟨y, ys⟩; · simp at hPr
  have h := two_cons_posCont_rev (x :: xs)
  rw [hPr, posContinuantSyllables_cons, posContinuantSyllables_cons, List.cons_append,
    List.reverse_cons, List.cons_append] at h
  rw [show posBlockSyllables (x :: xs) = [.one] ++ (List.replicate (x - 2).toNat .one ++
      posContinuantSyllables xs) ++ [.one] by simp [posBlockSyllables_cons, List.append_assoc],
    List.reverse_append, List.reverse_append, List.append_cancel_right (List.cons.inj h).2]
  simp [posBlockSyllables_cons, List.append_assoc]
private lemma negBlockSyllables_reverse (b : List ℤ) :
    (negBlockSyllables b).reverse = negBlockSyllables b.reverse := by
  rw [negBlock_eq_map_inv, ← List.map_reverse, posBlockSyllables_reverse, ← negBlock_eq_map_inv]
private def dblTwoFirst : List PSyllable → Bool
  | .one :: .one :: _ => false | .two :: .two :: _ => true
  | _ :: rest => dblTwoFirst rest | [] => false
private def isNegHead : List PSyllable → Bool
  | .two :: .two :: .two :: _ => true | .two :: .two :: rest => dblTwoFirst rest | _ => false
private lemma dblTwoFirst_scan_to_22 {rest : List PSyllable} : ∀ l : List PSyllable,
    (∀ u v, l ≠ u ++ [.one, .one] ++ v) → dblTwoFirst (l ++ [.two, .two] ++ rest) = true
  | [], _ => rfl | [a], _ => by cases a <;> simp [dblTwoFirst]
  | a :: b :: cs, hno => by
    cases a <;> cases b <;> [exact absurd rfl (hno [] cs); skip; skip; simp [dblTwoFirst]]
    · simpa [dblTwoFirst] using dblTwoFirst_scan_to_22 (.two :: cs)
        (fun u v e ↦ hno (.one :: u) v (by simpa using congrArg (PSyllable.one :: ·) e))
    · simpa [dblTwoFirst] using dblTwoFirst_scan_to_22 (.one :: cs)
        (fun u v e ↦ hno (.two :: u) v (by simpa using congrArg (PSyllable.two :: ·) e))
private lemma dblTwoFirst_suffix_negBlock {b : List ℤ} (hb : b ≠ []) (h3 : ∀ x ∈ b, 3 ≤ x)
    {w₁ w₂ rest : List PSyllable} (heq : negBlockSyllables b = w₁ ++ w₂)
    (hw₂ : w₂.head? = some .one) : dblTwoFirst (w₂ ++ rest) = true := by
  have hno_all : ∀ u v, negBlockSyllables b ≠ u ++ [.one, .one] ++ v := fun u v e ↦ by
    rcases b with _ | ⟨x, ys⟩; · exact absurd rfl hb
    obtain ⟨u', _, h'⟩ := rep_ne_le_left (a := .two) (b := .one) (by decide)
      (k := (x - 2).toNat + 1)
      (by simpa [negBlockSyllables_cons, List.replicate_succ, List.append_assoc] using e)
    exact no11_negCont (b := ys) (t := [.two]) (fun y hy ↦ h3 y (by simp [hy]))
      (fun _ _ e' ↦ by have := congrArg List.length e'; simp at this; omega)
      u' v (by simpa [List.append_assoc] using h')
  obtain ⟨p, hp⟩ : ∃ p, negBlockSyllables b = p ++ [.two, .two] := by
    rcases hbr : b.reverse with _ | ⟨z, zs⟩; · exact absurd (List.reverse_eq_nil_iff.mp hbr) hb
    have := h3 z (List.mem_reverse.mp (by rw [hbr]; simp)); have hr := negBlockSyllables_reverse b
    rw [hbr, negBlockSyllables_cons, show (z - 2).toNat = (z - 3).toNat + 1 by omega,
      List.replicate_succ] at hr
    exact ⟨.two :: (negContinuantSyllables zs).reverse ++ List.replicate (z - 3).toNat .two,
      by simpa [List.append_assoc] using congrArg List.reverse hr⟩
  rcases List.append_eq_append_iff.mp (heq.symm.trans hp) with ⟨q, _, hq⟩ | ⟨t, _, ht⟩
  · simpa [hq, List.append_assoc] using dblTwoFirst_scan_to_22 (rest := rest) q
      (fun u v e ↦ hno_all (w₁ ++ u) (v ++ [.two, .two]) (by simp [heq, hq, e, List.append_assoc]))
  · exact absurd (ht ▸ List.mem_append_right t (List.mem_of_head? hw₂) :
      PSyllable.one ∈ [PSyllable.two, .two]) (by decide)
private lemma isNegHead_negBlock {b : List ℤ} (hb : b ≠ []) (h3 : ∀ x ∈ b, 3 ≤ x)
    (rest : List PSyllable) : isNegHead (negBlockSyllables b ++ rest) = true := by
  rcases b with _ | ⟨x, ys⟩; · exact absurd rfl hb
  have := h3 x (by simp)
  set s := List.replicate (x - 3).toNat PSyllable.two ++ negContinuantSyllables ys ++ [.two]
  have hpre : negBlockSyllables (x :: ys) = .two :: .two :: s := by
    rw [negBlockSyllables_cons, show (x - 2).toNat = (x - 3).toNat + 1 by omega,
      List.replicate_succ]; simp [s, List.append_assoc]
  rcases hs : s with _ | ⟨_ | _, es⟩ <;> [simp [s] at hs; skip; (rw [hpre, hs]; rfl)]
  rw [hpre, hs]; exact dblTwoFirst_suffix_negBlock hb h3 (w₁ := [.two, .two])
    (w₂ := .one :: es) (by rw [hpre, hs]; rfl) rfl
private lemma dblTwoFirst_posCont {d : List ℤ} (h2 : ∀ x ∈ d, 2 ≤ x) (hno : ¬ Has232 (2 :: d))
    (rest : List PSyllable) :
    (d ≠ [] → dblTwoFirst (posContinuantSyllables d ++ .one :: rest) = false) ∧
      dblTwoFirst (posContinuantSyllables d) = false := by
  induction d with
  | nil => simp [dblTwoFirst]
  | cons y ys ih =>
    have := h2 y (by simp)
    have : 3 ≤ y := by
      by_contra; exact hno ((has232_iff _).mpr ⟨[], ys, 0, by simp [show y = 2 by omega]⟩)
    rcases ys with _ | ⟨_, _⟩
    · rw [posContinuantSyllables_cons, posContinuantSyllables_nil, List.append_nil,
        show (y - 2).toNat = (y - 3).toNat + 1 by omega]
      refine ⟨fun _ ↦ ?_, ?_⟩ <;>
        rcases (y - 3).toNat with _ | _ | _ <;> simp [List.replicate_succ, dblTwoFirst]
    · by_cases hy4 : 4 ≤ y
      · rw [posContinuantSyllables_cons, show (y - 2).toNat = (y - 4).toNat + 2 by omega,
          List.replicate_succ, List.replicate_succ]; simp [dblTwoFirst]
      · obtain rfl : y = 3 := by omega
        have hih := ih (fun w hw ↦ h2 w (by simp [hw])) (not_has232_cons_3 hno)
        rw [posContinuantSyllables_cons, show (3 - 2 : ℤ).toNat = 1 by omega, List.replicate_one]
        exact ⟨fun _ ↦ by simpa [dblTwoFirst, posContinuantSyllables_cons] using hih.1 (by simp),
          by simpa [dblTwoFirst, posContinuantSyllables_cons] using hih.2⟩

/-! ### 3. Purely Positive and Purely Negative Classification & Injectivity -/

private lemma posCont_align {c : List ℤ} {w : List PSyllable}
    (hr : List.IsRotated (posContinuantSyllables c) (.two :: w)) :
    ∃ c', List.IsRotated c c' ∧ posContinuantSyllables c' = .two :: w := by
  obtain ⟨u, v, hsplit, hv⟩ : ∃ u v, posContinuantSyllables c = u ++ [.two] ++ v ∧ w = v ++ u := by
    obtain ⟨p, _ | ⟨_, v⟩, hpq, hrot⟩ := isRot_split hr
    · exact ⟨[], w, by simpa [hpq] using hrot.symm, by simp⟩
    · rw [List.cons_append, List.cons.injEq] at hrot; obtain ⟨rfl, rfl⟩ := hrot
      exact ⟨p, v, by simpa [List.append_assoc] using hpq, rfl⟩
  obtain ⟨p₁, x, p₂, w₁, w₂, rfl, hfx, hw₂, hu, hv'⟩ :=
    split_flatMap (by simpa [posContinuantSyllables_def] using hsplit) (List.cons_ne_nil .two v)
  have hw₁ : w₁ = [] := by
    rcases w₁ with _ | ⟨_, _⟩; · rfl
    rcases w₂ with _ | ⟨e₂, _⟩; · exact absurd rfl hw₂
    rw [List.cons_append, List.cons.injEq] at hfx
    have hv2 : e₂ = .two := by have := congrArg List.head? hv'; simpa using this.symm
    exact absurd (hv2.symm.trans (List.mem_replicate.mp (by rw [hfx.2]; simp : e₂ ∈ _)).2)
      (by decide)
  subst hw₁; simp only [List.nil_append, List.append_nil] at hfx hu hv'
  refine ⟨x :: (p₂ ++ p₁), by
      simpa [List.append_assoc] using List.isRotated_append (l := p₁) (l' := x :: p₂), ?_⟩
  simp only [posContinuantSyllables_def] at hu hv' ⊢
  rw [List.flatMap_cons, List.flatMap_append, hfx, ← hu, ← List.append_assoc, ← hv',
    List.cons_append, hv]
private lemma not_isNegHead_posCont_eq {d : List ℤ} {s t : List PSyllable}
    (hd : ∀ z ∈ d, 2 ≤ z) (hno : ¬ Has232 d) (hs : s = [] ∨ ∃ r, s = .one :: r)
    (heq : posContinuantSyllables d ++ s = .two :: .two :: t) :
    isNegHead (.two :: .two :: t) = false := by
  have hstep : ∀ {a : List ℤ} {u : List PSyllable}, (∀ z ∈ a, 2 ≤ z) →
      posContinuantSyllables a ++ s = .two :: .two :: u →
      ∃ a', a = 2 :: a' ∧ posContinuantSyllables a' ++ s = .two :: u := fun {a u} ha h ↦ by
    rcases a with _ | ⟨x, xs⟩; · rcases hs with rfl | ⟨_, rfl⟩ <;> simp at h
    simp only [posContinuantSyllables_cons, List.cons_append, List.cons.injEq, true_and] at h
    have := ha x (by simp); by_cases hx3 : 3 ≤ x
    · rw [show (x - 2).toNat = (x - 3).toNat + 1 by omega, List.replicate_succ] at h; simp at h
    · obtain rfl : x = 2 := by omega
      exact ⟨xs, rfl, by simpa using h⟩
  obtain ⟨d₁, rfl, h₁⟩ := hstep hd heq; rcases t with _ | ⟨_ | _, _⟩
  · rfl
  · have hd₁ := dblTwoFirst_posCont (fun z hz ↦ hd z (by simp [hz])) hno
    rcases hs with rfl | ⟨r, rfl⟩
    · rw [List.append_nil] at h₁; simpa [h₁, isNegHead, dblTwoFirst] using (hd₁ []).2
    · simpa [h₁, isNegHead, dblTwoFirst] using (hd₁ r).1 (fun h0 ↦ by subst h0; simp at h₁)
  · obtain ⟨d₂, rfl, _⟩ := hstep (fun z hz ↦ hd z (by simp [hz])) h₁
    exact absurd ((has232_iff _).mpr ⟨[], d₂, 0, by simp⟩) hno
private lemma not_isNegHead_pos_rot {c : List ℤ} (hc : IsPureSeq c) (hpos : ∀ x ∈ c, 2 ≤ x)
    {s : List PSyllable} (hrot : List.IsRotated (posContinuantSyllables c) s) :
    isNegHead s = false := by
  rcases s with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> try rfl
  obtain ⟨c', hrot_c, hsy⟩ := posCont_align hrot
  exact not_isNegHead_posCont_eq (fun z hz ↦ hpos z (hrot_c.mem_iff.mpr hz)) (has232_of_not_cyc
    ((hasCyclic232_iff_of_isRotated hrot_c).not.mp hc.isProperSeq.not_hasCyclic232))
    (.inl rfl) (by simpa using hsy)

/-- Cyclic rotation injectivity of `posContinuantSyllables` on integer lists with entries `≥ 2`. -/
theorem isRotated_posContinuantSyllables_iff {c₁ c₂ : List ℤ}
    (h₁ : ∀ x ∈ c₁, 2 ≤ x) (h₂ : ∀ x ∈ c₂, 2 ≤ x) :
    List.IsRotated (posContinuantSyllables c₁) (posContinuantSyllables c₂) ↔
      List.IsRotated c₁ c₂ := by
  have htw : ∀ (n : ℕ) (r : List ℤ), (List.replicate n PSyllable.one ++
      posContinuantSyllables r).takeWhile (· == .one) = List.replicate n .one := fun n r ↦ by
    induction n with
    | zero => rcases r with _ | ⟨_, _⟩ <;> simp | succ _ ih => simp [List.replicate_succ, ih]
  have hinj : ∀ {a b : List ℤ}, (∀ x ∈ a, 2 ≤ x) → (∀ x ∈ b, 2 ≤ x) →
      posContinuantSyllables a = posContinuantSyllables b → a = b := fun {a} ↦ by
    induction a with
    | nil => intro b _ _ h; rcases b with _ | ⟨_, _⟩ <;> [rfl; simp at h]
    | cons x₁ r₁ ih =>
      intro b ha hb h; rcases b with _ | ⟨x₂, r₂⟩; · simp at h
      simp only [posContinuantSyllables_cons, List.cons_append, List.cons.injEq, true_and] at h
      have hlen := congrArg (fun s ↦ (s.takeWhile (· == .one)).length) h
      rw [htw, htw, List.length_replicate, List.length_replicate] at hlen
      have := ha x₁ (by simp); have := hb x₂ (by simp); obtain rfl : x₁ = x₂ := by omega
      exact congrArg (x₁ :: ·) (ih (fun z hz ↦ ha z (by simp [hz]))
        (fun z hz ↦ hb z (by simp [hz])) (List.append_cancel_left h))
  refine ⟨fun hrot ↦ ?_, fun hrot ↦ ?_⟩
  · rcases c₂ with _ | ⟨_, _⟩
    · simpa using hrot
    · obtain ⟨c', hrot_c, hsy⟩ := posCont_align (by simpa [posContinuantSyllables_cons] using hrot)
      rwa [hinj (fun z hz ↦ h₁ z (hrot_c.mem_iff.mpr hz)) h₂
        (by simpa [posContinuantSyllables_cons] using hsy)] at hrot_c
  · obtain ⟨_, _, rfl, rfl⟩ := isRot_split hrot
    rw [posContinuantSyllables_append, posContinuantSyllables_append]; exact List.isRotated_append

/-- Cyclic rotation injectivity of `negContinuantSyllables` on integer lists with entries `≥ 2`. -/
theorem isRotated_negContinuantSyllables_iff {b₁ b₂ : List ℤ}
    (h₁ : ∀ x ∈ b₁, 2 ≤ x) (h₂ : ∀ x ∈ b₂, 2 ≤ x) :
    List.IsRotated (negContinuantSyllables b₁) (negContinuantSyllables b₂) ↔
      List.IsRotated b₁ b₂ := by
  rw [negCont_eq_map_inv, negCont_eq_map_inv, ← isRotated_posContinuantSyllables_iff h₁ h₂]
  exact ⟨fun h ↦ by simpa [List.map_map, Function.comp_def] using h.map PSyllable.inv,
    fun h ↦ h.map PSyllable.inv⟩

/-- Exact conjugacy between `continuant (List.replicate n 3)` and
`continuant (List.replicate n (-3))` in `PSL(2, ℤ)` for every `n : ℕ`. -/
theorem isConj_continuant_replicate_three_neg_three (n : ℕ) :
    IsConj (continuant (List.replicate n 3)) (continuant (List.replicate n (-3))) := by
  have hpow : ∀ (x : ℤ) (k : ℕ), continuant (List.replicate k x) = (continuant [x]) ^ k :=
    fun x k ↦ by induction k with | zero => simp | succ _ ih =>
      rw [List.replicate_succ, continuant_cons, ih, pow_succ', continuant_singleton]
  have h1 : IsConj (continuant [3]) (continuant [-3]) :=
    (isConj_hyp_iff (conjClassSP_continuant_pos (d := [3]) (by simp) (by simp))
      (by simpa using conjClassSP_continuant_map_neg (b := [3]) (by simp) (by simp))).mpr
      (by simpa using List.isRotated_append (l := [PSyllable.two]) (l' := [.one]))
  rw [hpow 3 n, hpow (-3) n]; obtain ⟨u, hu⟩ := isConj_iff.mp h1
  exact isConj_iff.mpr ⟨u, by rw [← hu, conj_pow]⟩

/-! ### 4. Mixed-Sign Pure Sequences and Block Uniqueness -/

private def IsAltBlock (pn : List ℤ × List ℤ) : Prop :=
  pn.1 ≠ [] ∧ (∀ x ∈ pn.1, 2 ≤ x) ∧ pn.2 ≠ [] ∧ (∀ y ∈ pn.2, y ≤ -3)
private def IsAltBlocks (bl : List (List ℤ × List ℤ)) : Prop :=
  bl ≠ [] ∧ ∀ pn ∈ bl, IsAltBlock pn
private def flatBl (bl : List (List ℤ × List ℤ)) : List ℤ := bl.flatMap fun pn ↦ pn.1 ++ pn.2
private def syllBl (bl : List (List ℤ × List ℤ)) : List PSyllable :=
  bl.flatMap fun pn ↦ posBlockSyllables pn.1 ++ negBlockSyllables (pn.2.map Neg.neg)
private lemma sign_all {c : List ℤ} (hc : IsPureSeq c) : ∀ x ∈ c, 2 ≤ x ∨ x ≤ -3 := fun x hx ↦ by
  have h2 := hc.isProperSeq.two_le_abs hx; have hne := hc.ne_neg_two hx
  rcases le_or_gt 0 x with h | h <;> [rw [abs_of_nonneg h] at h2; rw [abs_of_neg h] at h2] <;> omega
private lemma isPureSeq_sign_cases {c : List ℤ} (hc : IsPureSeq c) :
    (∀ x ∈ c, 2 ≤ x) ∨ (∀ x ∈ c, x ≤ -3) ∨ ((∃ x ∈ c, 2 ≤ x) ∧ (∃ y ∈ c, y ≤ -3)) := by
  by_cases hp : ∃ x ∈ c, 2 ≤ x
  · by_cases hn : ∃ y ∈ c, y ≤ -3; · exact .inr (.inr ⟨hp, hn⟩)
    left; push Not at hn; intro x hx; have := hn x hx; rcases sign_all hc x hx with h | h <;> omega
  · right; left; push Not at hp; intro x hx
    have := hp x hx; rcases sign_all hc x hx with h | h <;> omega
private lemma split_alt : ∀ (s : List ℤ), (∀ z ∈ s, 2 ≤ z ∨ z ≤ -3) →
    ∃ (N P : List ℤ) (bl : List (List ℤ × List ℤ)), (∀ y ∈ N, y ≤ -3) ∧ (∀ x ∈ P, 2 ≤ x) ∧
      (∀ pn ∈ bl, IsAltBlock pn) ∧ s = N ++ flatBl bl ++ P
  | [], _ => ⟨[], [], [], by simp, by simp, by simp, rfl⟩
  | a :: as, hall => by
    obtain ⟨N, P, bl, hN, hP, hbl, rfl⟩ := split_alt as (fun z hz ↦ hall z (by simp [hz]))
    rcases hall a (by simp) with ha2 | ha3
    · rcases N with _ | ⟨n, ns⟩
      · rcases bl with _ | ⟨⟨P₁, N₁⟩, rest⟩
        · exact ⟨[], a :: P, [], by simp, List.forall_mem_cons.mpr ⟨ha2, hP⟩, by simp,
            by simp [flatBl]⟩
        · obtain ⟨_, hP₁, hN₁, hN₁3⟩ := hbl (P₁, N₁) (by simp)
          exact ⟨[], P, (a :: P₁, N₁) :: rest, by simp, hP, List.forall_mem_cons.mpr ⟨⟨by simp,
            List.forall_mem_cons.mpr ⟨ha2, hP₁⟩, hN₁, hN₁3⟩, fun q hq ↦ hbl q (by simp [hq])⟩,
            by simp [flatBl]⟩
      · exact ⟨[], P, ([a], n :: ns) :: bl, by simp, hP, List.forall_mem_cons.mpr
          ⟨⟨by simp, by simpa using ha2, by simp, hN⟩, hbl⟩, by simp [flatBl, List.append_assoc]⟩
    · exact ⟨a :: N, P, bl, List.forall_mem_cons.mpr ⟨ha3, hN⟩, hP, hbl, rfl⟩
private lemma isPureSeq_mixed_blocks {c : List ℤ} (hc : IsPureSeq c)
    (hpos : ∃ x ∈ c, 2 ≤ x) (hneg : ∃ y ∈ c, y ≤ -3) :
    ∃ bl, IsAltBlocks bl ∧ List.IsRotated c (flatBl bl) ∧ ¬ HasCyclic232 (flatBl bl) := by
  obtain ⟨x, hx, hx2⟩ := hpos; obtain ⟨r, hr⟩ := isRot_mem hx
  obtain ⟨N, P, bl, hN, hP, hbl, heq⟩ :=
    split_alt (x :: r) (fun z hz ↦ sign_all hc z (hr.mem_iff.mpr hz))
  rcases N with _ | ⟨z, _⟩; swap; · have := hN z (by simp); simp at heq; omega
  have ⟨bl', hbl', hrot⟩ : ∃ bl', IsAltBlocks bl' ∧ List.IsRotated (x :: r) (flatBl bl') := by
    rcases eq_or_ne P [] with rfl | hP_ne
    · exact ⟨bl, ⟨fun h0 ↦ by simp [h0, flatBl] at heq, hbl⟩,
        by simp only [List.nil_append, List.append_nil] at heq; rw [heq]⟩
    · rcases bl with _ | ⟨⟨P₁, N₁⟩, rest⟩
      · obtain ⟨y, hy, hy3⟩ := hneg; have h := hr.mem_iff.mp hy
        rw [heq] at h; simp only [flatBl, List.flatMap_nil, List.nil_append] at h
        have := hP y h; omega
      · obtain ⟨_, hP₁2, hN₁, hN₁3⟩ := hbl (P₁, N₁) (by simp)
        refine ⟨(P ++ P₁, N₁) :: rest, ⟨by simp, List.forall_mem_cons.mpr ⟨⟨by simp [hP_ne],
          fun z hz ↦ (List.mem_append.mp hz).elim (hP z) (hP₁2 z), hN₁, hN₁3⟩,
          fun q hq ↦ hbl q (by simp [hq])⟩⟩, ?_⟩
        rw [heq, List.nil_append, show flatBl ((P ++ P₁, N₁) :: rest) =
          P ++ flatBl ((P₁, N₁) :: rest) by simp [flatBl, List.append_assoc]]
        exact List.isRotated_append
  exact ⟨bl', hbl', hr.trans hrot,
    (hasCyclic232_iff_of_isRotated (hr.trans hrot)).not.mp hc.isProperSeq.not_hasCyclic232⟩
private lemma spOfContinuant_flatBl : ∀ {bl : List (List ℤ × List ℤ)},
    (∀ pn ∈ bl, IsAltBlock pn) → spOfContinuant (flatBl bl) = wordOfPSyllables (syllBl bl)
  | [], _ => eq_of_isReducedSPWord_of_evalSPWord_eq (isReducedSPWord_spOfContinuant _)
      (isReducedSPWord_wordOfPSyllables _) (by simp [flatBl, syllBl])
  | pn :: rest, h => by
    obtain ⟨hP, hP2, hN, hN3⟩ := h pn (by simp)
    have hNs : spOfContinuant pn.2 =
        .S :: wordOfPSyllables (negBlockSyllables (pn.2.map Neg.neg)) := by
      simpa [List.map_map] using
        spOfContinuant_negBlock (b := pn.2.map Neg.neg) (by simp [hN]) (map_neg_ge2 hN3)
    refine eq_of_isReducedSPWord_of_evalSPWord_eq (isReducedSPWord_spOfContinuant _)
      (isReducedSPWord_wordOfPSyllables _) ?_
    rw [show flatBl (pn :: rest) = (pn.1 ++ pn.2) ++ flatBl rest by
        simp [flatBl, List.append_assoc],
      show syllBl (pn :: rest) = (posBlockSyllables pn.1 ++
        negBlockSyllables (pn.2.map Neg.neg)) ++ syllBl rest by simp [syllBl, List.append_assoc],
      evalSPWord_spOfContinuant, continuant_append, continuant_append,
      ← evalSPWord_spOfContinuant pn.1, ← evalSPWord_spOfContinuant pn.2,
      ← evalSPWord_spOfContinuant (flatBl rest), hNs,
      spOfContinuant_flatBl (bl := rest) (fun q hq ↦ h q (by simp [hq])), evalSPWord_cons,
      ← mul_assoc (evalSPWord _), ← evalSPWord_singleton .S, ← evalSPWord_append,
      spOfContinuant_posBlock hP hP2, ← evalSPWord_append, ← evalSPWord_append,
      ← wordOfPSyllables_append, ← wordOfPSyllables_append]
private lemma syllBl_head_last {bl : List (List ℤ × List ℤ)} (hb : IsAltBlocks bl) :
    (syllBl bl).head? = some .one ∧ (syllBl bl).getLast? = some .two := by
  refine ⟨?_, ?_⟩
  · rcases bl with _ | ⟨⟨_ | ⟨_, _⟩, N⟩, _⟩
    · exact absurd rfl hb.1
    · exact absurd rfl (hb.2 ([], N) (by simp)).1
    · rw [syllBl, List.flatMap_cons, posBlockSyllables_cons]; rfl
  · rcases bl.eq_nil_or_concat with rfl | ⟨bs, ⟨P, N⟩, rfl⟩; · exact absurd rfl hb.1
    rw [List.concat_eq_append] at hb ⊢
    rcases N with _ | ⟨y, ys⟩; · exact absurd rfl (hb.2 (P, []) (by simp)).2.2.1
    rw [show syllBl (bs ++ [(P, y :: ys)]) = (syllBl bs ++ posBlockSyllables P ++
        .two :: List.replicate (-y - 2).toNat .two ++ negContinuantSyllables (ys.map Neg.neg)) ++
        [.two] by simp [syllBl, List.append_assoc], List.getLast?_concat]
private lemma conjClassSP_flatBl {bl : List (List ℤ × List ℤ)} (hb : IsAltBlocks bl) :
    conjClassSP (continuant (flatBl bl)) = .hyp (syllBl bl) := by
  rw [conjClassSP_continuant, spOfContinuant_flatBl hb.2, conjClassOfReduced_wordOfPSyllables
    (fun h0 ↦ by have := (syllBl_head_last hb).1; rw [h0] at this; simp at this)]
private lemma dblTwoFirst_posBlock {P : List ℤ} (hP : P ≠ []) (h2 : ∀ x ∈ P, 2 ≤ x)
    (hno : ¬ Has232 P) (rest : List PSyllable) :
    dblTwoFirst (posBlockSyllables P ++ rest) = false := by
  rcases P with _ | ⟨x, _ | ⟨_, _⟩⟩; · exact absurd rfl hP
  · have hx := h2 x (by simp)
    rw [posBlockSyllables_singleton hx, show x.toNat = (x - 2).toNat + 2 by omega,
      List.replicate_succ, List.replicate_succ]; rfl
  · have := h2 x (by simp); by_cases hx3 : 3 ≤ x
    · rw [posBlockSyllables_cons, show (x - 2).toNat = (x - 3).toNat + 1 by omega,
        List.replicate_succ]; simp [dblTwoFirst]
    · obtain rfl : x = 2 := by omega
      simpa [dblTwoFirst, posBlockSyllables_cons, posContinuantSyllables_cons, List.append_assoc]
        using (dblTwoFirst_posCont (fun w hw ↦ h2 w (by simp [hw])) hno rest).1 (by simp)
private lemma syllBl_invariants {bl : List (List ℤ × List ℤ)} (hb : IsAltBlocks bl)
    (hno : ¬ HasCyclic232 (flatBl bl)) :
    (∃ u v, syllBl bl = u ++ [.one, .one] ++ v) ∧
      ∃ s, List.IsRotated (syllBl bl) s ∧ isNegHead s = true := by
  rcases hbl : bl with _ | ⟨⟨P, N⟩, rest⟩; · exact absurd hbl hb.1
  obtain ⟨hP, hP2, hN, hN3⟩ := hb.2 (P, N) (by rw [hbl]; simp)
  have hPno : ¬ Has232 P := not_has232_mid (a := []) (c := N ++ flatBl rest)
    (by simpa [flatBl, hbl, List.append_assoc] using (has232_of_not_cyc hno))
  obtain ⟨u₁, v₁, hu₁⟩ : ∃ u v, posBlockSyllables P = u ++ [.one, .one] ++ v := by
    by_contra h11; push Not at h11; have h1 := dblTwoFirst_scan_to_22 (rest := []) _ h11
    rw [List.append_nil, dblTwoFirst_posBlock hP hP2 hPno [.two, .two]] at h1; cases h1
  have hsb : syllBl ((P, N) :: rest) =
      posBlockSyllables P ++ (negBlockSyllables (N.map Neg.neg) ++ syllBl rest) := by
    simp [syllBl, List.append_assoc]
  refine ⟨⟨u₁, v₁ ++ (negBlockSyllables (N.map Neg.neg) ++ syllBl rest),
      by rw [hsb, hu₁]; simp [List.append_assoc]⟩, _, hsb ▸ List.isRotated_append,
    by rw [List.append_assoc]; exact isNegHead_negBlock (by simp [hN]) (map_neg_ge3 hN3) _⟩
private lemma not_isNegHead_suffix_posCont : ∀ {d : List ℤ} {p t rest : List PSyllable},
    (∀ z ∈ d, 2 ≤ z) → ¬ Has232 d →
    posContinuantSyllables d ++ [.one] = p ++ (.two :: .two :: t) →
    isNegHead (.two :: .two :: t ++ rest) = false
  | [], _, _, _, _, _, h => by have := congrArg List.length h; simp at this; omega
  | _ :: _, [], _, rest, hd, hno, h => not_isNegHead_posCont_eq hd hno (.inr ⟨rest, rfl⟩)
      (by simpa [List.append_assoc] using congrArg (· ++ rest) h)
  | y :: _, _ :: _, _, _, hd, hno, h => by
    simp only [posContinuantSyllables_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨_, _, hq⟩ := rep_ne_le_left (a := .one) (b := .two) (by decide)
      (by simpa [List.append_assoc] using h.2)
    exact not_isNegHead_suffix_posCont (fun z hz ↦ hd z (by simp [hz]))
      (not_has232_mid (a := [y]) (c := []) (by simpa using hno)) hq
private lemma not_isNegHead_posBlock_prefix_rev {P : List ℤ} (hP : P ≠ []) (h2 : ∀ x ∈ P, 2 ≤ x)
    (hno : ¬ Has232 P) {w₁ w₂ rest : List PSyllable} (heq : posBlockSyllables P = w₁ ++ w₂)
    (hw₁ : 2 ≤ w₁.length) : isNegHead (w₁.reverse ++ rest) = false := by
  have hlen : 2 ≤ w₁.reverse.length := by simpa using hw₁
  rcases hr₁ : w₁.reverse with _ | ⟨a, _ | ⟨b, t⟩⟩ <;>
    [simp [hr₁] at hlen; simp [hr₁] at hlen; cases a <;> [rfl; cases b]]
  · rfl
  rcases hPr : P.reverse with _ | ⟨x, xs⟩; · exact absurd (List.reverse_eq_nil_iff.mp hPr) hP
  obtain ⟨_, _, hdrop⟩ := rep_ne_le_left (a := .one) (b := .two) (by decide)
    (k := (x - 2).toNat + 1) (s := posContinuantSyllables xs ++ [.one]) (by
      rw [← hr₁, ← List.reverse_append, ← heq, posBlockSyllables_reverse, hPr,
        posBlockSyllables_cons]; simp [List.replicate_succ, List.append_assoc])
  exact not_isNegHead_suffix_posCont (d := xs)
    (fun z hz ↦ h2 z (List.mem_reverse.mp (by rw [hPr]; simp [hz])))
    (not_has232_mid (a := [x]) (c := []) (by simpa [hPr] using fun h ↦ hno (has232_reverse.mp h)))
    hdrop
private lemma strongPureTail_blocks_eq {bl₁ bl₂ : List (List ℤ × List ℤ)}
    (hb₁ : IsAltBlocks bl₁) (hb₂ : IsAltBlocks bl₂)
    (hno₁ : ¬ HasCyclic232 (flatBl bl₁)) (hno₂ : ¬ HasCyclic232 (flatBl bl₂))
    (hrot : List.IsRotated (syllBl bl₁) (syllBl bl₂)) :
    List.IsRotated (flatBl bl₁) (flatBl bl₂) := by
  have heq_of_eq : ∀ {a₁ a₂}, IsAltBlocks a₁ → IsAltBlocks a₂ → ¬ HasCyclic232 (flatBl a₁) →
      ¬ HasCyclic232 (flatBl a₂) → syllBl a₁ = syllBl a₂ → flatBl a₁ = flatBl a₂ :=
    fun {a₁ a₂} ha₁ ha₂ hn₁ hn₂ hs ↦ by
    have hsp : ∀ {bl}, IsAltBlocks bl → ¬ HasCyclic232 (flatBl bl) →
        IsStrongPureSeq (4 :: flatBl bl ++ [4]) := fun {bl} hb hno ↦ (isStrongPureSeq_iff _).mpr
      ⟨by simp, fun x hx ↦ by
        simp only [List.cons_append, List.mem_cons, List.mem_append, flatBl,
          List.mem_flatMap] at hx
        rcases hx with rfl | ⟨pn, hpn, hx'⟩ | hx
        · exact .inl (by omega)
        · exact hx'.elim (fun h ↦ .inl ((hb.2 pn hpn).2.1 x h))
            (fun h ↦ .inr ((hb.2 pn hpn).2.2.2 x h))
        · simp at hx; exact .inl (by omega),
      fun _ ↦ ⟨by simp, by simp⟩, fun h' ↦ by
        obtain ⟨_ | ⟨_, us⟩, v, l, e⟩ := (has232_iff _).mp h'; · simp at e
        simp only [List.cons_append, List.cons.injEq] at e
        rcases v.eq_nil_or_concat with rfl | ⟨vs, z, rfl⟩
        · have := List.append_inj_right' (by simpa [List.append_assoc] using e.2 :
            flatBl bl ++ [4] = (us ++ [2] ++ List.replicate l 3) ++ [2]) rfl; simp at this
        · exact has232_of_not_cyc hno ((has232_iff _).mpr ⟨us, vs, l, List.append_inj_left'
            (by simpa [List.concat_eq_append, List.append_assoc] using e.2 :
              flatBl bl ++ [4] = (us ++ [2] ++ List.replicate l 3 ++ [2] ++ vs) ++ [z]) rfl⟩)⟩
    have hc : continuant (flatBl a₁) = continuant (flatBl a₂) := by
      rw [← evalSPWord_spOfContinuant, ← evalSPWord_spOfContinuant,
        spOfContinuant_flatBl ha₁.2, spOfContinuant_flatBl ha₂.2, hs]
    simpa using congrArg List.dropLast (congrArg List.tail (eq_of_isStrongPureSeq_of_continuant_eq
      (hsp ha₁ hn₁) (hsp ha₂ hn₂) (by simp only [List.cons_append, continuant_cons,
        continuant_append, hc])))
  obtain ⟨u, v, huv, hvu⟩ := isRot_split hrot; replace hvu := hvu.symm
  rcases eq_or_ne v [] with rfl | hv_ne
  · simp only [List.append_nil] at huv; simp only [List.nil_append] at hvu
    rw [heq_of_eq hb₁ hb₂ hno₁ hno₂ (huv.trans hvu)]
  · obtain ⟨p₁, pn, p₂, w₁, w₂, hb₁_eq, hfpn, hw₂_ne, hu_eq, hv_eq⟩ := split_flatMap huv hv_ne
    obtain ⟨hP, hP2, hN, hN3⟩ := hb₁.2 pn (by rw [hb₁_eq]; simp)
    rcases eq_or_ne w₁ [] with rfl | hw₁_ne
    · simp only [List.nil_append] at hfpn; simp only [List.append_nil] at hu_eq
      set bl₁' := pn :: (p₂ ++ p₁)
      have hrf : List.IsRotated (flatBl bl₁) (flatBl bl₁') := hb₁_eq ▸ by
        simpa [bl₁', flatBl, List.append_assoc] using
          List.isRotated_append (l := flatBl p₁) (l' := flatBl (pn :: p₂))
      rw [← heq_of_eq ⟨by simp [bl₁'],
          fun q hq ↦ hb₁.2 q (by rw [hb₁_eq]; simp [bl₁'] at hq ⊢; tauto)⟩ hb₂
        ((hasCyclic232_iff_of_isRotated hrf).not.mp hno₁) hno₂
        (by rw [← hvu, hv_eq, hu_eq]; simp [bl₁', syllBl, hfpn, List.append_assoc])]; exact hrf
    · exfalso; rcases List.append_eq_append_iff.mp hfpn with ⟨_, _, hNe⟩ | ⟨_, hPe, _⟩
      · have hw₂_hd : w₂.head? = some .one := by
          simpa [← hvu, List.head?_append_of_ne_nil _ hv_ne, hv_eq,
            List.head?_append_of_ne_nil _ hw₂_ne] using (syllBl_head_last hb₂).1
        have h1 := dblTwoFirst_suffix_negBlock (by simp [hN]) (map_neg_ge3 hN3) hNe hw₂_hd
          (rest := syllBl p₂ ++ u)
        rw [← List.append_assoc, ← show v = w₂ ++ syllBl p₂ from hv_eq, hvu] at h1
        rcases h2 : bl₂ with _ | ⟨⟨P₂, N₂⟩, rest₂⟩; · exact absurd h2 hb₂.1
        obtain ⟨hP2_ne, hP2_pos, _, _⟩ := hb₂.2 (P₂, N₂) (by rw [h2]; simp)
        rw [h2, show syllBl ((P₂, N₂) :: rest₂) = posBlockSyllables P₂ ++
            (negBlockSyllables (N₂.map Neg.neg) ++ syllBl rest₂) by
              simp [syllBl, List.append_assoc],
          dblTwoFirst_posBlock hP2_ne hP2_pos (not_has232_mid (a := []) (c := N₂ ++ flatBl rest₂)
            (by simpa [flatBl, h2, List.append_assoc] using (has232_of_not_cyc hno₂)))] at h1
        cases h1
      · have hw₁_ge2 : 2 ≤ w₁.length := by
          have hl := (syllBl_head_last hb₂).2
          rw [← hvu, List.getLast?_append_of_ne_nil _ (by rw [hu_eq]; simp [hw₁_ne]), hu_eq,
            List.getLast?_append_of_ne_nil _ hw₁_ne] at hl
          rcases hP' : pn.1 with _ | ⟨_, _⟩; · exact absurd hP' hP
          rcases w₁ with _ | ⟨e₁, _ | ⟨_, _⟩⟩ <;> [exact absurd rfl hw₁_ne; skip; simp]
          simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst e₁
          simp only [hP', posBlockSyllables_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at hPe
          cases hPe.1
        have h1 := not_isNegHead_posBlock_prefix_rev hP hP2 (not_has232_mid (a := flatBl p₁)
          (c := pn.2 ++ flatBl p₂)
          (by simpa [flatBl, hb₁_eq, List.append_assoc] using (has232_of_not_cyc hno₁)))
          hPe hw₁_ge2 (rest := (syllBl p₁).reverse ++ v.reverse)
        rw [show w₁.reverse ++ ((syllBl p₁).reverse ++ v.reverse) = (syllBl bl₂).reverse by
          rw [← hvu, List.reverse_append, show u = syllBl p₁ ++ w₁ from hu_eq,
            List.reverse_append, List.append_assoc]] at h1
        rcases bl₂.eq_nil_or_concat with rfl | ⟨bs, ⟨P₂, N₂⟩, rfl⟩; · exact absurd rfl hb₂.1
        rw [List.concat_eq_append] at hb₂ h1
        obtain ⟨_, _, hN2_ne, hN2_neg⟩ := hb₂.2 (P₂, N₂) (by simp)
        rw [show syllBl (bs ++ [(P₂, N₂)]) = (syllBl bs ++ posBlockSyllables P₂) ++
            negBlockSyllables (N₂.map Neg.neg) by simp [syllBl, List.append_assoc],
          List.reverse_append, negBlockSyllables_reverse, isNegHead_negBlock (by simp [hN2_ne])
            (fun z hz ↦ map_neg_ge3 hN2_neg z (List.mem_reverse.mp hz))] at h1; cases h1

/-! ### 5. Master Pure Conjugacy Theorem and Syllable Lower Bounds -/

private lemma neg_pure_cc {b : List ℤ} (hb : b ≠ []) (hbn : ∀ x ∈ b, x ≤ -3) :
    conjClassSP (continuant b) = .hyp (negContinuantSyllables (b.map Neg.neg)) := by
  have hcc := conjClassSP_continuant_map_neg (b := b.map Neg.neg) (by simp [hb]) (map_neg_ge2 hbn)
  rwa [show (b.map Neg.neg).map Neg.neg = b by simp [List.map_map]] at hcc
private lemma neg_pure_not_rot11 {b : List ℤ} (hbn : ∀ x ∈ b, x ≤ -3)
    {s : List PSyllable} (hrot : List.IsRotated (negContinuantSyllables (b.map Neg.neg)) s)
    (u v : List PSyllable) : s ≠ u ++ [.one, .one] ++ v := fun hsub ↦ by
  obtain ⟨p, q, hpq, hqp⟩ := isRot_split hrot
  refine no11_negCont (b := b.map Neg.neg ++ b.map Neg.neg) (t := [])
    (fun y hy ↦ (List.mem_append.mp hy).elim (map_neg_ge3 hbn y) (map_neg_ge3 hbn y))
    (fun _ _ e ↦ by simp at e) (p ++ u) (v ++ q) ?_
  rw [List.append_nil, negCont_eq_map_inv, posContinuantSyllables_append, List.map_append,
    ← negCont_eq_map_inv, hpq, show (p ++ q) ++ (p ++ q) = p ++ (q ++ p) ++ q by
      simp [List.append_assoc], ← hqp, hsub]; simp [List.append_assoc]
private lemma pure_pos_rep3_or_ex4 {a : List ℤ} (hap : ∀ x ∈ a, 2 ≤ x) (hno : ¬ HasCyclic232 a)
    (hnt : ¬ IsCyclicTwoThrees a) (hlt4 : ∀ x ∈ a, x < 4) : a = List.replicate a.length 3 := by
  have hex : ∀ s : List ℤ, (∀ z ∈ s, z = 3 ∨ z = 2) → 2 ∈ s →
      ∃ l w, s = List.replicate l 3 ++ [2] ++ w := fun s ↦ by
    induction s with
    | nil => intro _ h; simp at h
    | cons z zs ih =>
      intro hs h2; rcases hs z (by simp) with rfl | rfl
      · obtain ⟨l, w, e⟩ := ih (fun w hw ↦ hs w (by simp [hw])) (by simpa using h2)
        exact ⟨l + 1, w, by simp [List.replicate_succ, e]⟩
      · exact ⟨0, zs, by simp⟩
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
  have := hap x hx; have := hlt4 x hx; by_contra; obtain rfl : x = 2 := by omega
  obtain ⟨r, hr⟩ := isRot_mem hx
  refine hnt ((isCyclicTwoThrees_iff _).mpr ⟨r.length, ?_⟩)
  have hr3 : ∀ y ∈ r, y = 3 := fun y hy ↦ by
    have hm := hr.mem_iff.mpr (List.mem_cons_of_mem _ hy); have := hap y hm; have := hlt4 y hm
    by_contra; obtain rfl : y = 2 := by omega
    obtain ⟨l, w, hsw⟩ := hex r (fun z hz ↦ by
      have hm' := hr.mem_iff.mpr (List.mem_cons_of_mem _ hz)
      have := hap z hm'; have := hlt4 z hm'; omega) hy
    exact hno ((hasCyclic232_iff _).mpr ⟨2 :: r, hr, [], w, l, by simp [hsw]⟩)
  rwa [← List.eq_replicate_iff.mpr ⟨rfl, hr3⟩]

/-- Master pure conjugacy theorem in `PSL(2, ℤ)`: two pure continuant sequences evaluate to
conjugate elements if and only if they are cyclic rotations of one another or form the constant
pair `(List.replicate n 3, List.replicate n (-3))` (`1 ≤ n`) in either order. -/
theorem isConj_continuant_iff_of_isPureSeq {c₁ c₂ : List ℤ} (h₁ : IsPureSeq c₁)
    (h₂ : IsPureSeq c₂) :
    IsConj (continuant c₁) (continuant c₂) ↔
      List.IsRotated c₁ c₂ ∨
        ∃ n : ℕ, 1 ≤ n ∧
          ((c₁ = List.replicate n 3 ∧ c₂ = List.replicate n (-3)) ∨
            (c₁ = List.replicate n (-3) ∧ c₂ = List.replicate n 3)) := by
  refine ⟨fun hconj ↦ ?_, ?_⟩
  · have hnn : ∀ {a b : List ℤ}, a ≠ [] → b ≠ [] → (∀ x ∈ a, x ≤ -3) → (∀ x ∈ b, x ≤ -3) →
        IsConj (continuant a) (continuant b) → List.IsRotated a b := fun ha hb han hbn hc ↦ by
      have hrm := (isRotated_negContinuantSyllables_iff (map_neg_ge2 han) (map_neg_ge2 hbn)).mp
        ((isConj_hyp_iff (neg_pure_cc ha han) (neg_pure_cc hb hbn)).mp hc)
      simpa [List.map_map] using hrm.map Neg.neg
    have hpn : ∀ {a b : List ℤ}, IsPureSeq a → (∀ x ∈ a, 2 ≤ x) → IsPureSeq b →
        (∀ x ∈ b, x ≤ -3) → IsConj (continuant a) (continuant b) →
        ∃ n, 1 ≤ n ∧ a = List.replicate n 3 ∧ b = List.replicate n (-3) :=
      fun {a b} ha hap hb hbn hc ↦ by
        have hrot := (isConj_hyp_iff (conjClassSP_continuant_pos ha.isProperSeq.ne_nil hap)
          (neg_pure_cc hb.isProperSeq.ne_nil hbn)).mp hc
        have ha3 : a = List.replicate a.length 3 := by
          refine pure_pos_rep3_or_ex4 hap ha.isProperSeq.not_hasCyclic232
            ha.isProperSeq.not_isCyclicTwoThrees fun x hx ↦ by_contra fun h4 ↦ ?_
          obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
          refine neg_pure_not_rot11 hbn hrot.symm (posContinuantSyllables u ++ [.two])
            (List.replicate (x - 4).toNat .one ++ posContinuantSyllables v) ?_
          rw [posContinuantSyllables_append, posContinuantSyllables_cons,
            show (x - 2).toNat = (x - 4).toNat + 2 by omega, List.replicate_succ,
            List.replicate_succ]; simp [List.append_assoc]
        obtain ⟨_, hk⟩ := hnn (by simp [ha.isProperSeq.ne_nil]) hb.isProperSeq.ne_nil
          (fun y hy ↦ by rw [List.mem_replicate] at hy; omega) hbn
          ((isConj_continuant_replicate_three_neg_three a.length).symm.trans (ha3 ▸ hc))
        rw [List.rotate_replicate] at hk
        exact ⟨a.length, List.length_pos_of_ne_nil ha.isProperSeq.ne_nil, ha3, hk.symm⟩
    have hpm : ∀ {a b : List ℤ}, IsPureSeq a → (∀ x ∈ a, 2 ≤ x) → IsPureSeq b →
        (∃ x ∈ b, 2 ≤ x) → (∃ y ∈ b, y ≤ -3) → ¬ IsConj (continuant a) (continuant b) :=
      fun ha hap hb hbp hbn hc ↦ by
        obtain ⟨bl, hbl, hrb, hnb⟩ := isPureSeq_mixed_blocks hb hbp hbn
        obtain ⟨_, hsr, hsn⟩ := (syllBl_invariants hbl hnb).2
        rw [not_isNegHead_pos_rot ha hap (((isConj_hyp_iff (conjClassSP_continuant_pos
          ha.isProperSeq.ne_nil hap) (conjClassSP_flatBl hbl)).mp
          (hc.trans (isConj_continuant_of_isRotated hrb))).trans hsr)] at hsn; cases hsn
    have hnm : ∀ {a b : List ℤ}, IsPureSeq a → (∀ x ∈ a, x ≤ -3) → IsPureSeq b →
        (∃ x ∈ b, 2 ≤ x) → (∃ y ∈ b, y ≤ -3) → ¬ IsConj (continuant a) (continuant b) :=
      fun ha han hb hbp hbn hc ↦ by
        obtain ⟨bl, hbl, hrb, hnb⟩ := isPureSeq_mixed_blocks hb hbp hbn
        obtain ⟨u, v, huv⟩ := (syllBl_invariants hbl hnb).1
        exact neg_pure_not_rot11 han ((isConj_hyp_iff (neg_pure_cc ha.isProperSeq.ne_nil han)
          (conjClassSP_flatBl hbl)).mp (hc.trans (isConj_continuant_of_isRotated hrb))) u v huv
    rcases isPureSeq_sign_cases h₁ with hp₁ | hn₁ | ⟨hp₁, hn₁⟩ <;>
      rcases isPureSeq_sign_cases h₂ with hp₂ | hn₂ | ⟨hp₂, hn₂⟩
    · exact .inl ((isRotated_posContinuantSyllables_iff hp₁ hp₂).mp ((isConj_hyp_iff
        (conjClassSP_continuant_pos h₁.isProperSeq.ne_nil hp₁)
        (conjClassSP_continuant_pos h₂.isProperSeq.ne_nil hp₂)).mp hconj))
    · obtain ⟨n, hn, e₁, e₂⟩ := hpn h₁ hp₁ h₂ hn₂ hconj; exact .inr ⟨n, hn, .inl ⟨e₁, e₂⟩⟩
    · exact absurd hconj (hpm h₁ hp₁ h₂ hp₂ hn₂)
    · obtain ⟨n, hn, e₂, e₁⟩ := hpn h₂ hp₂ h₁ hn₁ hconj.symm; exact .inr ⟨n, hn, .inr ⟨e₁, e₂⟩⟩
    · exact .inl (hnn h₁.isProperSeq.ne_nil h₂.isProperSeq.ne_nil hn₁ hn₂ hconj)
    · exact absurd hconj (hnm h₁ hn₁ h₂ hp₂ hn₂)
    · exact absurd hconj.symm (hpm h₂ hp₂ h₁ hp₁ hn₁)
    · exact absurd hconj.symm (hnm h₂ hn₂ h₁ hp₁ hn₁)
    · obtain ⟨bl₁, hbl₁, hr₁, hno₁⟩ := isPureSeq_mixed_blocks h₁ hp₁ hn₁
      obtain ⟨bl₂, hbl₂, hr₂, hno₂⟩ := isPureSeq_mixed_blocks h₂ hp₂ hn₂
      exact .inl (hr₁.trans ((strongPureTail_blocks_eq hbl₁ hbl₂ hno₁ hno₂ ((isConj_hyp_iff
        (conjClassSP_flatBl hbl₁) (conjClassSP_flatBl hbl₂)).mp
        ((isConj_continuant_of_isRotated hr₁).symm.trans
          (hconj.trans (isConj_continuant_of_isRotated hr₂))))).trans hr₂.symm))
  · rintro (h | ⟨n, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      [exact isConj_continuant_of_isRotated h; exact isConj_continuant_replicate_three_neg_three n;
       exact (isConj_continuant_replicate_three_neg_three n).symm]

/-- Conjugate pure continuant sequences in `PSL(2, ℤ)` have equal length. -/
theorem length_eq_of_isPureSeq_of_isConj {c₁ c₂ : List ℤ} (h₁ : IsPureSeq c₁) (h₂ : IsPureSeq c₂)
    (hconj : IsConj (continuant c₁) (continuant c₂)) : c₁.length = c₂.length := by
  rcases (isConj_continuant_iff_of_isPureSeq h₁ h₂).mp hconj with
    hrot | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact hrot.perm.length_eq; simp; simp]

private lemma pos_pure_count_ge3 {d : List ℤ} (h2 : ∀ x ∈ d, 2 ≤ x) (hno : ¬ HasCyclic232 d)
    (hnt : ¬ IsCyclicTwoThrees d) (hlen : 3 ≤ d.length) :
    3 ≤ (d.map fun x ↦ (x - 2).toNat).sum := by
  by_contra hlt; push Not at hlt
  by_cases h4 : ∃ x ∈ d, 4 ≤ x
  · obtain ⟨x, hx, hx4⟩ := h4; obtain ⟨r, hr⟩ := isRot_mem hx; have hrl := hr.perm.length_eq
    have hs : (r.map fun w ↦ (w - 2).toNat).sum = 0 := by
      have := (hr.perm.map fun w : ℤ ↦ (w - 2).toNat).sum_eq; simp at this; omega
    rcases r with _ | ⟨z₁, _ | ⟨z₂, zs⟩⟩ <;> [(simp at hrl; omega); (simp at hrl; omega); skip]
    have := h2 z₁ (hr.mem_iff.mpr (by simp)); have := h2 z₂ (hr.mem_iff.mpr (by simp))
    simp at hs; exact hno ((hasCyclic232_iff _).mpr ⟨x :: 2 :: 2 :: zs,
      by simpa [show z₁ = 2 by omega, show z₂ = 2 by omega] using hr, [x], zs, 0, by simp⟩)
  · push Not at h4; rw [pure_pos_rep3_or_ex4 h2 hno hnt h4] at hlt; simp at hlt; omega

/-- For any pure continuant sequence `c` of length at least `3`, its cyclic `P`-syllable invariant
is hyperbolic with at least `3` syllables of each type and is not a rotation of two single-letter
runs `List.replicate A .one ++ List.replicate B .two`. -/
theorem conjClassSP_isPureSeq_lower_bounds {c : List ℤ} (hc : IsPureSeq c) (hlen : 3 ≤ c.length) :
    ∃ s : List PSyllable, conjClassSP (continuant c) = .hyp s ∧
      3 ≤ s.count .one ∧ 3 ≤ s.count .two ∧
      ∀ A B : ℕ, ¬ List.IsRotated s (List.replicate A .one ++ List.replicate B .two) := by
  have hp2 : ∀ d : List ℤ, (posContinuantSyllables d).count .two = d.length := fun d ↦ by
    induction d with | nil => simp | cons _ _ ih => simp [List.count_replicate, ih]
  have hp1 : ∀ d : List ℤ, (posContinuantSyllables d).count .one =
      (d.map fun x ↦ (x - 2).toNat).sum := fun d ↦ by
    induction d with | nil => simp | cons _ _ ih => simp [ih]
  have hn1 : ∀ b : List ℤ, (negContinuantSyllables b).count .one = b.length := fun b ↦ by
    induction b with | nil => simp | cons _ _ ih => simp [List.count_replicate, ih]
  have hn2 : ∀ b : List ℤ, (∀ y ∈ b, 3 ≤ y) → b.length ≤ (negContinuantSyllables b).count .two :=
    fun b hb ↦ by induction b with | nil => simp | cons y ys ih =>
      have := hb y (by simp); have := ih (fun z hz ↦ hb z (by simp [hz])); simp; omega
  rcases isPureSeq_sign_cases hc with hp | hn | ⟨hp, hn⟩
  · refine ⟨posContinuantSyllables c, conjClassSP_continuant_pos hc.isProperSeq.ne_nil hp, ?_,
      by rw [hp2]; exact hlen, fun A B hrot ↦ ?_⟩
    · rw [hp1]; exact pos_pure_count_ge3 hp hc.isProperSeq.not_hasCyclic232
        hc.isProperSeq.not_isCyclicTwoThrees hlen
    · have hB : 3 ≤ B := by
        have := hrot.perm.count_eq (a := PSyllable.two); rw [hp2] at this
        simp [List.count_replicate] at this; omega
      have hf := not_isNegHead_pos_rot hc hp (hrot.trans List.isRotated_append)
      rw [show B = (B - 3) + 3 by omega, List.replicate_succ, List.replicate_succ,
        List.replicate_succ] at hf; simp [isNegHead] at hf
  · set b := c.map Neg.neg; have hblen : 3 ≤ b.length := by simp [b, hlen]
    refine ⟨negContinuantSyllables b, neg_pure_cc hc.isProperSeq.ne_nil hn,
      by rw [hn1]; exact hblen, hblen.trans (hn2 b (map_neg_ge3 hn)), fun A B hrot ↦ ?_⟩
    have hA : 3 ≤ A := by
      have := hrot.perm.count_eq (a := PSyllable.one); rw [hn1] at this
      simp [List.count_replicate] at this; omega
    refine neg_pure_not_rot11 hn hrot [] (List.replicate (A - 2) .one ++ List.replicate B .two) ?_
    rw [show A = (A - 2) + 2 by omega, List.replicate_succ, List.replicate_succ]; simp
  · obtain ⟨bl, hbl, hrot_c, hno_c⟩ := isPureSeq_mixed_blocks hc hp hn
    obtain ⟨s, hs_cc, hs_rot⟩ :=
      conjClassSP_hyp_of_isConj (isConj_continuant_of_isRotated hrot_c) (conjClassSP_flatBl hbl)
    have hbl3 : 3 ≤ (flatBl bl).length := by rw [← hrot_c.perm.length_eq]; exact hlen
    rcases hbl' : bl with _ | ⟨⟨P₁, N₁⟩, rest⟩; · exact absurd hbl' hbl.1
    obtain ⟨hP1_ne, hP1_pos, hN1_ne, hN1_neg⟩ := hbl.2 (P₁, N₁) (by rw [hbl']; simp)
    have hbl_c2 : 3 ≤ (syllBl bl).count .two := by
      rcases hN1 : N₁ with _ | ⟨y₁, _⟩; · exact absurd hN1 hN1_ne
      have := hN1_neg y₁ (by rw [hN1]; simp); simp [syllBl, hbl', hN1]; omega
    have hbl_c1 : 3 ≤ (syllBl bl).count .one := by
      rcases rest with _ | ⟨⟨P₂, N₂⟩, _⟩
      · rcases hP1 : P₁ with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd hP1 hP1_ne
        · rcases hN1 : N₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
            [exact absurd hN1 hN1_ne; simp [flatBl, hbl', hP1, hN1] at hbl3;
             (simp [syllBl, hbl', hP1, hN1, hn1]; omega)]
        · have := hP1_pos x (by rw [hP1]; simp); have := hP1_pos y (by rw [hP1]; simp)
          by_cases hsum : 1 ≤ (x - 2).toNat + (y - 2).toNat
          · simp [syllBl, hbl', hP1, hp1]; omega
          · exact absurd ((has232_iff _).mpr ⟨[], ys ++ N₁, 0, by
              simp [flatBl, hbl', hP1, show x = 2 by omega, show y = 2 by omega]⟩)
              (has232_of_not_cyc hno_c)
      · rcases P₁ with _ | ⟨_, _⟩; · exact absurd rfl hP1_ne
        rcases hP2 : P₂ with _ | ⟨_, _⟩
        · exact absurd hP2 (hbl.2 (P₂, N₂) (by rw [hbl']; simp)).1
        · simp [syllBl, hbl', hP2]; omega
    refine ⟨s, hs_cc, by rw [hs_rot.perm.count_eq]; exact hbl_c1,
      by rw [hs_rot.perm.count_eq]; exact hbl_c2, fun A B hrot ↦ ?_⟩
    have hrot' := hs_rot.symm.trans hrot
    have hA : 3 ≤ A := by
      have := hrot'.perm.count_eq (a := PSyllable.one); simp [List.count_replicate] at this; omega
    have hB : 3 ≤ B := by
      have := hrot'.perm.count_eq (a := PSyllable.two); simp [List.count_replicate] at this; omega
    have hbl₀ : IsAltBlocks [([(A : ℤ)], [-(B : ℤ)])] := ⟨by simp, by simp [IsAltBlock]; omega⟩
    have hno₀ : ¬ HasCyclic232 (flatBl [([(A : ℤ)], [-(B : ℤ)])]) := fun h ↦ by
      obtain ⟨r, hr, u, v, l, e⟩ := (hasCyclic232_iff _).mp h
      have hrl := hr.perm.length_eq; rw [e] at hrl; simp [flatBl] at hrl
      have hm : -(B : ℤ) ∈ r := hr.mem_iff.mp (by simp [flatBl])
      rw [e] at hm; simp [List.eq_nil_of_length_eq_zero (l := u) (by omega),
        List.eq_nil_of_length_eq_zero (l := v) (by omega), show l = 0 by omega] at hm; omega
    have hsy₀ : syllBl [([(A : ℤ)], [-(B : ℤ)])] =
        List.replicate A .one ++ List.replicate B .two := by
      rw [show syllBl [([(A : ℤ)], [-(B : ℤ)])] = posBlockSyllables [(A : ℤ)] ++
          negBlockSyllables [(B : ℤ)] by simp [syllBl], posBlockSyllables_singleton (by omega),
        negBlock_eq_map_inv, posBlockSyllables_singleton (by omega)]; simp
    have hfl := (strongPureTail_blocks_eq hbl hbl₀ hno_c hno₀ (hsy₀ ▸ hrot')).perm.length_eq
    rw [show (flatBl [([(A : ℤ)], [-(B : ℤ)])]).length = 2 by rfl] at hfl; omega

/-- No pure continuant sequence of length at least `3` is conjugate in `PSL(2, ℤ)` to a
length-`1` continuant. -/
theorem not_isConj_singleton_of_isPureSeq {c : List ℤ} (hc : IsPureSeq c) (hlen : 3 ≤ c.length)
    (x : ℤ) : ¬ IsConj (continuant c) (continuant [x]) := by
  intro hconj; obtain ⟨s, hs, h1, h2, _⟩ := conjClassSP_isPureSeq_lower_bounds hc hlen
  obtain ⟨_, ht, hrot⟩ := conjClassSP_hyp_of_isConj hconj.symm hs
  rcases length_one_count_le_one ht with hc' | hc' <;> rw [hrot.perm.count_eq] at hc' <;> omega

/-- No pure continuant sequence of length at least `3` is conjugate in `PSL(2, ℤ)` to a
length-`2` continuant. -/
theorem not_isConj_pair_of_isPureSeq {c : List ℤ} (hc : IsPureSeq c) (hlen : 3 ≤ c.length)
    (a₁ a₂ : ℤ) : ¬ IsConj (continuant c) (continuant [a₁, a₂]) := by
  intro hconj; obtain ⟨s, hs, h1, h2, hruns⟩ := conjClassSP_isPureSeq_lower_bounds hc hlen
  rcases length_two_syllable_bound_of_isConj hconj.symm hs with h | h | ⟨A, B, _, _, hrot⟩ <;>
    [omega; omega; exact hruns A B hrot]

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
