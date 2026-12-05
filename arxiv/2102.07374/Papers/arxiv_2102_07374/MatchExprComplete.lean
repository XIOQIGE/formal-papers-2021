module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.MatchExpr
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Completeness, Boolean Algebra Quotient, and Examples for Match Expressions

This module proves completeness of `MatchExprEquiv` via disjunctive normal forms
(Section 2.2, `main.tex:325-338`), constructs the `BooleanAlgebra` instance on the width-`n`
quotient `E_n / ≡` (`main.tex:228-230`), and formalizes Example 2 (`main.tex:298-324`).

## Main definitions

* `Papers.«arxiv-2102.07374».MatchExprW`: well-formed match expressions of fixed width `n`.
* `Papers.«arxiv-2102.07374».MatchExprQuot`: quotient `E_n / ≡` carrying a `BooleanAlgebra`
  instance.
* `Papers.«arxiv-2102.07374».dupWordExprInter`, `Papers.«arxiv-2102.07374».dupWordExprCompl`:
  the two `O(n)`-size expressions of Example 2 (`main.tex:302,309`).

## Main results

* `Papers.«arxiv-2102.07374».MatchExprEquiv.concat_inter_concat`: derived interchange law
  `(e₁ @ e₂) ⊓ (e₃ @ e₄) ≡ (e₁ ⊓ e₃) @ (e₂ ⊓ e₄)`.
* `Papers.«arxiv-2102.07374».matchExpr_sound_and_complete`: soundness and completeness of
  `MatchExprEquiv` with respect to `MatchExpr.eval`.
* `Papers.«arxiv-2102.07374».matchExpr_not_equiv_iff_symmDiff`: symmetric-difference
  witness characterization (`main.tex:335-338`).
* `Papers.«arxiv-2102.07374».example_dupWord_eval`: Example 2 (`main.tex:298-324`).
-/

public section

namespace Papers.arxiv_2102_07374

namespace MatchExprEquiv

private theorem add_congr' {e₁ e₁' e₂ e₂' : MatchExpr} (h₁ : MatchExprEquiv e₁ e₁')
    (h₂ : MatchExprEquiv e₂ e₂') (hw : e₁.width = e₂.width) :
    MatchExprEquiv (.add e₁ e₂) (.add e₁' e₂') :=
  add_congr hw h₁ h₂

private theorem inter_congr' {e₁ e₁' e₂ e₂' : MatchExpr} (h₁ : MatchExprEquiv e₁ e₁')
    (h₂ : MatchExprEquiv e₂ e₂') (hw : e₁.width = e₂.width) :
    MatchExprEquiv (.inter e₁ e₂) (.inter e₁' e₂') :=
  inter_congr hw h₁ h₂

private theorem bot_add {e : MatchExpr} (he : e.WellFormed) :
    MatchExprEquiv (.add (.bot e.width) e) e :=
  (add_comm (MatchExpr.wellFormed_bot e.width) he rfl).trans (add_bot he)

private theorem top_inter {e : MatchExpr} (he : e.WellFormed) :
    MatchExprEquiv (.inter (.top e.width) e) e :=
  (inter_comm (MatchExpr.wellFormed_top _) he (MatchExpr.width_top _)).trans (inter_top he)

private theorem bot_inter {e : MatchExpr} (he : e.WellFormed) :
    MatchExprEquiv (.inter (.bot e.width) e) (.bot e.width) := by
  have h1 := inter_absorb (MatchExpr.wellFormed_bot e.width) he rfl
  have h2 := bot_add he
  exact (inter_congr' (refl (MatchExpr.wellFormed_bot e.width)) h2.symm rfl).trans h1

private theorem inter_bot {e : MatchExpr} (he : e.WellFormed) :
    MatchExprEquiv (.inter e (.bot e.width)) (.bot e.width) :=
  (inter_comm he (MatchExpr.wellFormed_bot e.width) rfl).trans (bot_inter he)

private theorem add_top {e : MatchExpr} (he : e.WellFormed) :
    MatchExprEquiv (.add e (.top e.width)) (.top e.width) := by
  have h1 := add_absorb (MatchExpr.wellFormed_top e.width) he (MatchExpr.width_top e.width)
  have h2 := top_inter he
  exact (add_comm he (MatchExpr.wellFormed_top _) (MatchExpr.width_top _).symm).trans
    ((add_congr' (refl (MatchExpr.wellFormed_top _)) h2.symm (MatchExpr.width_top _)).trans h1)

private theorem compl_unique {e a b : MatchExpr} (he : e.WellFormed) (ha : a.WellFormed)
    (hb : b.WellFormed) (hwa : a.width = e.width) (hwb : b.width = e.width)
    (ha_add : MatchExprEquiv (.add e a) (.top e.width))
    (ha_inter : MatchExprEquiv (.inter e a) (.bot e.width))
    (hb_add : MatchExprEquiv (.add e b) (.top e.width))
    (hb_inter : MatchExprEquiv (.inter e b) (.bot e.width)) :
    MatchExprEquiv a b := by
  have h1 : MatchExprEquiv a (.inter a (.add e b)) := by
    have ht : MatchExprEquiv (.top a.width) (.add e b) := by rw [hwa]; exact hb_add.symm
    exact (inter_top ha).symm.trans
      (inter_congr' (refl ha) ht (MatchExpr.width_top a.width).symm)
  have h2 : MatchExprEquiv (.inter a (.add e b)) (.add (.inter a e) (.inter a b)) :=
    inter_add_distrib ha he hb hwa hwb.symm
  have h3 : MatchExprEquiv (.add (.inter a e) (.inter a b)) (.inter a b) := by
    have hae : MatchExprEquiv (.inter a e) (.bot e.width) :=
      (inter_comm ha he hwa).trans ha_inter
    have hab : (MatchExpr.inter a b).WellFormed := ⟨ha, hb, hwa.trans hwb.symm⟩
    have s := add_congr' hae (refl hab) rfl
    have hbot : MatchExprEquiv (.add (.bot e.width) (.inter a b)) (.inter a b) := by
      simpa [hwa] using bot_add hab
    exact s.trans hbot
  have h4 : MatchExprEquiv b (.inter b (.add e a)) := by
    have ht : MatchExprEquiv (.top b.width) (.add e a) := by rw [hwb]; exact ha_add.symm
    exact (inter_top hb).symm.trans
      (inter_congr' (refl hb) ht (MatchExpr.width_top b.width).symm)
  have h5 : MatchExprEquiv (.inter b (.add e a)) (.add (.inter b e) (.inter b a)) :=
    inter_add_distrib hb he ha hwb hwa.symm
  have h6 : MatchExprEquiv (.add (.inter b e) (.inter b a)) (.inter b a) := by
    have hbe : MatchExprEquiv (.inter b e) (.bot e.width) :=
      (inter_comm hb he hwb).trans hb_inter
    have hba : (MatchExpr.inter b a).WellFormed := ⟨hb, ha, hwb.trans hwa.symm⟩
    have s := add_congr' hbe (refl hba) rfl
    have hbot : MatchExprEquiv (.add (.bot e.width) (.inter b a)) (.inter b a) := by
      simpa [hwb] using bot_add hba
    exact s.trans hbot
  exact (h1.trans (h2.trans h3)).trans
    ((inter_comm ha hb (hwa.trans hwb.symm)).trans (h4.trans (h5.trans h6)).symm)

private theorem compl_compl {e : MatchExpr} (he : e.WellFormed) :
    MatchExprEquiv (.compl (.compl e)) e := by
  have hc : (MatchExpr.compl e).WellFormed := he
  have hcc : (MatchExpr.compl (.compl e)).WellFormed := he
  exact compl_unique hc hcc he rfl rfl (add_compl hc) (inter_compl hc)
    ((add_comm hc he rfl).trans (add_compl he)) ((inter_comm hc he rfl).trans (inter_compl he))

private theorem compl_top (n : ℕ) : MatchExprEquiv (.compl (.top n)) (.bot n) := by
  have ht := MatchExpr.wellFormed_top n
  have hwt := MatchExpr.width_top n
  have hct : (MatchExpr.compl (.top n)).WellFormed := ht
  have hb := MatchExpr.wellFormed_bot n
  refine compl_unique ht hct hb rfl hwt.symm (add_compl ht) (inter_compl ht) ?_ ?_
  · simpa [hwt] using add_bot ht
  · simpa [hwt] using inter_bot ht

private theorem compl_add {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
    (hw : e₁.width = e₂.width) :
    MatchExprEquiv (.compl (.add e₁ e₂)) (.inter (.compl e₁) (.compl e₂)) := by
  have hadd : (MatchExpr.add e₁ e₂).WellFormed := ⟨h₁, h₂, hw⟩
  have hcc : (MatchExpr.inter (.compl e₁) (.compl e₂)).WellFormed := ⟨h₁, h₂, hw⟩
  have hc₁ : (MatchExpr.compl e₁).WellFormed := h₁
  have hc₂ : (MatchExpr.compl e₂).WellFormed := h₂
  refine compl_unique hadd hadd hcc rfl rfl (add_compl hadd) (inter_compl hadd) ?_ ?_
  · have step1 := add_inter_distrib hadd hc₁ hc₂ rfl hw
    have left1 : MatchExprEquiv (.add (.add e₁ e₂) (.compl e₁)) (.top e₁.width) := by
      have s1 := add_congr' (add_comm h₁ h₂ hw) (refl hc₁) rfl
      have s2 := add_assoc h₂ h₁ hc₁ hw.symm rfl
      have s3 := add_congr' (refl h₂) (add_compl h₁) hw.symm
      have s4 : MatchExprEquiv (.add e₂ (.top e₁.width)) (.top e₁.width) := by
        rw [hw]; exact add_top h₂
      exact s1.trans (s2.trans (s3.trans s4))
    have right1 : MatchExprEquiv (.add (.add e₁ e₂) (.compl e₂)) (.top e₁.width) := by
      have s1 := add_assoc h₁ h₂ hc₂ hw rfl
      have s2 := add_congr' (refl h₁) (add_compl h₂) hw
      have s3 : MatchExprEquiv (.add e₁ (.top e₂.width)) (.top e₁.width) := by
        rw [← hw]; exact add_top h₁
      exact s1.trans (s2.trans s3)
    exact step1.trans ((inter_congr' left1 right1 rfl).trans
      (inter_idem (MatchExpr.wellFormed_top e₁.width)))
  · have step1 := (inter_comm hadd hcc rfl).trans (inter_add_distrib hcc h₁ h₂ rfl hw)
    have left1 : MatchExprEquiv (.inter (.inter (.compl e₁) (.compl e₂)) e₁) (.bot e₁.width) := by
      have s1 := inter_congr' (inter_comm hc₁ hc₂ hw) (refl h₁) rfl
      have s2 := inter_assoc hc₂ hc₁ h₁ hw.symm rfl
      have s3 := inter_congr' (refl hc₂) ((inter_comm hc₁ h₁ rfl).trans (inter_compl h₁)) hw.symm
      have s4 : MatchExprEquiv (.inter (.compl e₂) (.bot e₁.width)) (.bot e₁.width) := by
        rw [hw]; exact inter_bot hc₂
      exact s1.trans (s2.trans (s3.trans s4))
    have right1 : MatchExprEquiv (.inter (.inter (.compl e₁) (.compl e₂)) e₂) (.bot e₁.width) := by
      have s1 := inter_assoc hc₁ hc₂ h₂ hw rfl
      have s2 := inter_congr' (refl hc₁) ((inter_comm hc₂ h₂ rfl).trans (inter_compl h₂)) hw
      have s3 : MatchExprEquiv (.inter (.compl e₁) (.bot e₂.width)) (.bot e₁.width) := by
        rw [← hw]; exact inter_bot hc₁
      exact s1.trans (s2.trans s3)
    exact step1.trans ((add_congr' left1 right1 rfl).trans
      (add_bot (MatchExpr.wellFormed_bot e₁.width)))

private theorem concat_eq_inter_tops {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed) :
    MatchExprEquiv (.concat e₁ e₂)
      (.inter (.concat e₁ (.top e₂.width)) (.concat (.top e₁.width) e₂)) := by
  have h12 : (MatchExpr.concat e₁ e₂).WellFormed := ⟨h₁, h₂⟩
  have hL : (MatchExpr.concat (.compl e₁) (.top e₂.width)).WellFormed :=
    ⟨h₁, MatchExpr.wellFormed_top _⟩
  have hR : (MatchExpr.concat (.top e₁.width) (.compl e₂)).WellFormed :=
    ⟨MatchExpr.wellFormed_top _, h₂⟩
  have hw1 : (MatchExpr.concat (.compl e₁) (.top e₂.width)).width =
      (MatchExpr.concat (.top e₁.width) (.compl e₂)).width := by simp
  have hc3 := (compl_compl h12).symm.trans ((compl_congr (compl_concat h₁ h₂)).trans
    (compl_add hL hR hw1))
  have hleft : MatchExprEquiv (.compl (.concat (.compl e₁) (.top e₂.width)))
      (.concat e₁ (.top e₂.width)) := by
    have s1 := compl_concat (e₁ := .compl e₁) (e₂ := .top e₂.width) h₁ (MatchExpr.wellFormed_top _)
    simp only [MatchExpr.width_top] at s1
    have s2 := add_congr'
      (concat_congr (compl_compl h₁) (refl (MatchExpr.wellFormed_top e₂.width)))
      (concat_congr (refl (MatchExpr.wellFormed_top e₁.width)) (compl_top e₂.width))
      (by simp)
    have s3 := concat_bot (MatchExpr.wellFormed_top e₁.width) (n := e₂.width)
    simp only [MatchExpr.width_top] at s3
    have h1t : (MatchExpr.concat e₁ (.top e₂.width)).WellFormed := ⟨h₁, MatchExpr.wellFormed_top _⟩
    have s4 := add_congr' (refl h1t) s3 (by simp)
    have s5 : MatchExprEquiv (.add (.concat e₁ (.top e₂.width)) (.bot (e₁.width + e₂.width)))
        (.concat e₁ (.top e₂.width)) := by
      simpa using add_bot h1t
    exact s1.trans (s2.trans (s4.trans s5))
  have hright : MatchExprEquiv (.compl (.concat (.top e₁.width) (.compl e₂)))
      (.concat (.top e₁.width) e₂) := by
    have s1 := compl_concat (e₁ := .top e₁.width) (e₂ := .compl e₂) (MatchExpr.wellFormed_top _) h₂
    simp only [MatchExpr.width_top] at s1
    have s2 := add_congr'
      (concat_congr (compl_top e₁.width) (refl (MatchExpr.wellFormed_top e₂.width)))
      (concat_congr (refl (MatchExpr.wellFormed_top e₁.width)) (compl_compl h₂))
      (by simp)
    have s3 := bot_concat (n := e₁.width) (MatchExpr.wellFormed_top e₂.width)
    simp only [MatchExpr.width_top] at s3
    have ht2 : (MatchExpr.concat (.top e₁.width) e₂).WellFormed := ⟨MatchExpr.wellFormed_top _, h₂⟩
    have s4 := add_congr' s3 (refl ht2) (by simp)
    have s5 : MatchExprEquiv (.add (.bot (e₁.width + e₂.width)) (.concat (.top e₁.width) e₂))
        (.concat (.top e₁.width) e₂) := by
      simpa using bot_add ht2
    exact s1.trans (s2.trans (s4.trans s5))
  exact hc3.trans (inter_congr' hleft hright hw1)

/-- Key derived law: `(e₁ @ e₂) ⊓ (e₃ @ e₄) ≡ (e₁ ⊓ e₃) @ (e₂ ⊓ e₄)` for equal-width halves. -/
theorem concat_inter_concat {e₁ e₂ e₃ e₄ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
    (h₃ : e₃.WellFormed) (h₄ : e₄.WellFormed) (hw₁₃ : e₁.width = e₃.width)
    (hw₂₄ : e₂.width = e₄.width) :
    MatchExprEquiv (.inter (.concat e₁ e₂) (.concat e₃ e₄))
      (.concat (.inter e₁ e₃) (.inter e₂ e₄)) := by
  have w12 : (MatchExpr.concat e₁ e₂).width = (MatchExpr.concat e₃ e₄).width := by
    simp [hw₁₃, hw₂₄]
  have s1 := inter_congr' (concat_eq_inter_tops h₁ h₂) (concat_eq_inter_tops h₃ h₄) w12
  let A := MatchExpr.concat e₁ (.top e₂.width)
  let B := MatchExpr.concat (.top e₁.width) e₂
  let C := MatchExpr.concat e₃ (.top e₄.width)
  let D := MatchExpr.concat (.top e₃.width) e₄
  have hA : A.WellFormed := ⟨h₁, MatchExpr.wellFormed_top _⟩
  have hB : B.WellFormed := ⟨MatchExpr.wellFormed_top _, h₂⟩
  have hC : C.WellFormed := ⟨h₃, MatchExpr.wellFormed_top _⟩
  have hD : D.WellFormed := ⟨MatchExpr.wellFormed_top _, h₄⟩
  have wAB : A.width = B.width := by simp [A, B]
  have wAC : A.width = C.width := by simp [A, C, hw₁₃, hw₂₄]
  have wAD : A.width = D.width := by simp [A, D, hw₁₃, hw₂₄]
  have wBC : B.width = C.width := wAB.symm.trans wAC
  have wBD : B.width = D.width := wAB.symm.trans wAD
  have wCD : C.width = D.width := wAC.symm.trans wAD
  have hCD : (MatchExpr.inter C D).WellFormed := ⟨hC, hD, wCD⟩
  have hBD : (MatchExpr.inter B D).WellFormed := ⟨hB, hD, wBD⟩
  have swap4 : MatchExprEquiv (.inter (.inter A B) (.inter C D))
      (.inter (.inter A C) (.inter B D)) := by
    have t1 := inter_assoc hA hB hCD wAB wBC
    have t2 := (inter_assoc hB hC hD wBC wCD).symm
    have t3 := inter_congr' (inter_comm hB hC wBC) (refl hD) wBD
    have t4 := inter_assoc hC hB hD wBC.symm wBD
    have t5 := inter_congr' (refl hA) (t2.trans (t3.trans t4)) wAB
    have t6 := (inter_assoc hA hC hBD wAC wBC.symm).symm
    exact t1.trans (t5.trans t6)
  have hAC_eq : MatchExprEquiv (.inter A C) (.concat (.inter e₁ e₃) (.top e₂.width)) := by
    dsimp only [A, C]
    rw [← hw₂₄]
    exact (concat_inter_right h₁ h₃ (MatchExpr.wellFormed_top e₂.width) hw₁₃).symm
  have hBD_eq : MatchExprEquiv (.inter B D) (.concat (.top e₁.width) (.inter e₂ e₄)) := by
    dsimp only [B, D]
    rw [← hw₁₃]
    exact (concat_inter_left (MatchExpr.wellFormed_top e₁.width) h₂ h₄ hw₂₄).symm
  have h13 : (MatchExpr.inter e₁ e₃).WellFormed := ⟨h₁, h₃, hw₁₃⟩
  have h24 : (MatchExpr.inter e₂ e₄).WellFormed := ⟨h₂, h₄, hw₂₄⟩
  have hfinal := (concat_eq_inter_tops h13 h24).symm
  exact s1.trans (swap4.trans ((inter_congr' hAC_eq hBD_eq wAB).trans hfinal))

private theorem top_succ_left (n : ℕ) :
    MatchExprEquiv (.top (n + 1)) (.concat .any (.top n)) := by
  induction n with
  | zero =>
    exact (empty_concat MatchExpr.wellFormed_any).trans
      (concat_empty MatchExpr.wellFormed_any).symm
  | succ n ih =>
    have s1 := concat_congr ih (refl MatchExpr.wellFormed_any)
    have s2 := concat_assoc MatchExpr.wellFormed_any (MatchExpr.wellFormed_top n)
      MatchExpr.wellFormed_any
    exact s1.trans s2

private theorem concat_sumList_left {m n : ℕ} {e : MatchExpr} (he : e.WellFormed)
    (hwe : e.width = m) (es : List MatchExpr)
    (hwf : ∀ x ∈ es, x.WellFormed) (hw : ∀ x ∈ es, x.width = n) :
    MatchExprEquiv (.concat e (.sumList n es)) (.sumList (m + n) (es.map (.concat e))) := by
  induction es with
  | nil =>
    simpa [hwe] using concat_bot he (n := n)
  | cons x xs ih =>
    have hx := hwf x (by simp)
    have hwx := hw x (by simp)
    have hxs_wf : ∀ y ∈ xs, y.WellFormed := fun y hy => hwf y (by simp [hy])
    have hxs_w : ∀ y ∈ xs, y.width = n := fun y hy => hw y (by simp [hy])
    have hsum_wf := MatchExpr.wellFormed_sumList n xs hxs_wf hxs_w
    have hsum_w := MatchExpr.width_sumList n xs hxs_w
    have hex : (MatchExpr.concat e x).WellFormed := ⟨he, hx⟩
    have s1 := concat_add_left he hx hsum_wf (hwx.trans hsum_w.symm)
    have s2 := add_congr (by simp [hwx, hsum_w]) (refl hex) (ih hxs_wf hxs_w)
    exact s1.trans s2

private theorem concat_sumList_right {m n : ℕ} (es : List MatchExpr) {e : MatchExpr}
    (he : e.WellFormed) (hwe : e.width = n)
    (hwf : ∀ x ∈ es, x.WellFormed) (hw : ∀ x ∈ es, x.width = m) :
    MatchExprEquiv (.concat (.sumList m es) e)
      (.sumList (m + n) (es.map (fun x => .concat x e))) := by
  induction es with
  | nil =>
    simpa [hwe] using bot_concat he (n := m)
  | cons x xs ih =>
    have hx := hwf x (by simp)
    have hwx := hw x (by simp)
    have hxs_wf : ∀ y ∈ xs, y.WellFormed := fun y hy => hwf y (by simp [hy])
    have hxs_w : ∀ y ∈ xs, y.width = m := fun y hy => hw y (by simp [hy])
    have hsum_wf := MatchExpr.wellFormed_sumList m xs hxs_wf hxs_w
    have hsum_w := MatchExpr.width_sumList m xs hxs_w
    have hxe : (MatchExpr.concat x e).WellFormed := ⟨hx, he⟩
    have s1 := concat_add_right hx hsum_wf he (hwx.trans hsum_w.symm)
    have s2 := add_congr (by simp [hwx, hsum_w]) (refl hxe) (ih hxs_wf hxs_w)
    exact s1.trans s2

private theorem sumList_append (n : ℕ) (xs ys : List MatchExpr)
    (hwf₁ : ∀ x ∈ xs, x.WellFormed) (hw₁ : ∀ x ∈ xs, x.width = n)
    (hwf₂ : ∀ y ∈ ys, y.WellFormed) (hw₂ : ∀ y ∈ ys, y.width = n) :
    MatchExprEquiv (.add (.sumList n xs) (.sumList n ys)) (.sumList n (xs ++ ys)) := by
  induction xs with
  | nil =>
    have hwf := MatchExpr.wellFormed_sumList n ys hwf₂ hw₂
    have hw := MatchExpr.width_sumList n ys hw₂
    simpa [hw] using bot_add hwf
  | cons x xs ih =>
    have hx := hwf₁ x (by simp)
    have hwx := hw₁ x (by simp)
    have hxs_wf : ∀ z ∈ xs, z.WellFormed := fun z hz => hwf₁ z (by simp [hz])
    have hxs_w : ∀ z ∈ xs, z.width = n := fun z hz => hw₁ z (by simp [hz])
    have hsum_xs_wf := MatchExpr.wellFormed_sumList n xs hxs_wf hxs_w
    have hsum_xs_w := MatchExpr.width_sumList n xs hxs_w
    have hsum_ys_wf := MatchExpr.wellFormed_sumList n ys hwf₂ hw₂
    have hsum_ys_w := MatchExpr.width_sumList n ys hw₂
    have s1 := add_assoc hx hsum_xs_wf hsum_ys_wf
      (hwx.trans hsum_xs_w.symm) (hsum_xs_w.trans hsum_ys_w.symm)
    have s2 := add_congr (e₁ := x) (e₂ := .add (.sumList n xs) (.sumList n ys))
      (hwx.trans hsum_xs_w.symm) (refl hx) (ih hxs_wf hxs_w)
    exact s1.trans s2

private theorem add_mem_sumList {n : ℕ} {e : MatchExpr} {es : List MatchExpr}
    (he : e.WellFormed) (hwe : e.width = n)
    (hwf : ∀ x ∈ es, x.WellFormed) (hw : ∀ x ∈ es, x.width = n)
    (hmem : e ∈ es) :
    MatchExprEquiv (.add e (.sumList n es)) (.sumList n es) := by
  induction es with
  | nil => simp at hmem
  | cons x xs ih =>
    have hx := hwf x (by simp)
    have hwx := hw x (by simp)
    have hxs_wf : ∀ z ∈ xs, z.WellFormed := fun z hz => hwf z (by simp [hz])
    have hxs_w : ∀ z ∈ xs, z.width = n := fun z hz => hw z (by simp [hz])
    have hsum_xs_wf := MatchExpr.wellFormed_sumList n xs hxs_wf hxs_w
    have hsum_xs_w := MatchExpr.width_sumList n xs hxs_w
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact (add_assoc he he hsum_xs_wf rfl (hwe.trans hsum_xs_w.symm)).symm.trans
        (add_congr (hwe.trans hsum_xs_w.symm) (add_idem he) (refl hsum_xs_wf))
    · have s1 := (add_assoc he hx hsum_xs_wf (hwe.trans hwx.symm)
        (hwx.trans hsum_xs_w.symm)).symm
      have s2 := add_congr (e₁ := .add e x) (e₂ := .sumList n xs)
        (hwe.trans hsum_xs_w.symm) (add_comm he hx (hwe.trans hwx.symm)) (refl hsum_xs_wf)
      have s3 := add_assoc hx he hsum_xs_wf (hwx.trans hwe.symm) (hwe.trans hsum_xs_w.symm)
      have s4 := add_congr (e₁ := x) (e₂ := .add e (.sumList n xs))
        (hwx.trans hwe.symm) (refl hx) (ih hxs_wf hxs_w hmem')
      exact s1.trans (s2.trans (s3.trans s4))

private theorem sumList_add_subset {n : ℕ} (xs ys : List MatchExpr)
    (hwf₁ : ∀ x ∈ xs, x.WellFormed) (hw₁ : ∀ x ∈ xs, x.width = n)
    (hwf₂ : ∀ y ∈ ys, y.WellFormed) (hw₂ : ∀ y ∈ ys, y.width = n)
    (hsub : ∀ x ∈ xs, x ∈ ys) :
    MatchExprEquiv (.add (.sumList n xs) (.sumList n ys)) (.sumList n ys) := by
  induction xs with
  | nil =>
    have hwf := MatchExpr.wellFormed_sumList n ys hwf₂ hw₂
    have hw := MatchExpr.width_sumList n ys hw₂
    simpa [hw] using bot_add hwf
  | cons x xs ih =>
    have hx := hwf₁ x (by simp)
    have hwx := hw₁ x (by simp)
    have hxs_wf : ∀ z ∈ xs, z.WellFormed := fun z hz => hwf₁ z (by simp [hz])
    have hxs_w : ∀ z ∈ xs, z.width = n := fun z hz => hw₁ z (by simp [hz])
    have hsum_xs_wf := MatchExpr.wellFormed_sumList n xs hxs_wf hxs_w
    have hsum_xs_w := MatchExpr.width_sumList n xs hxs_w
    have hsum_ys_wf := MatchExpr.wellFormed_sumList n ys hwf₂ hw₂
    have hsum_ys_w := MatchExpr.width_sumList n ys hw₂
    have s1 := add_assoc hx hsum_xs_wf hsum_ys_wf
      (hwx.trans hsum_xs_w.symm) (hsum_xs_w.trans hsum_ys_w.symm)
    have s2 := add_congr (e₁ := x) (e₂ := .add (.sumList n xs) (.sumList n ys))
      (hwx.trans hsum_xs_w.symm) (refl hx)
      (ih hxs_wf hxs_w (fun z hz => hsub z (by simp [hz])))
    exact s1.trans (s2.trans (add_mem_sumList hx hwx hwf₂ hw₂ (hsub x (by simp))))

private theorem sumList_equiv_of_mem_iff {n : ℕ} (xs ys : List MatchExpr)
    (hwf₁ : ∀ x ∈ xs, x.WellFormed) (hw₁ : ∀ x ∈ xs, x.width = n)
    (hwf₂ : ∀ y ∈ ys, y.WellFormed) (hw₂ : ∀ y ∈ ys, y.width = n)
    (hiff : ∀ e, e ∈ xs ↔ e ∈ ys) :
    MatchExprEquiv (.sumList n xs) (.sumList n ys) := by
  have h1 := sumList_add_subset xs ys hwf₁ hw₁ hwf₂ hw₂ (fun x hx => (hiff x).mp hx)
  have h2 := sumList_add_subset ys xs hwf₂ hw₂ hwf₁ hw₁ (fun y hy => (hiff y).mpr hy)
  have hwf_x := MatchExpr.wellFormed_sumList n xs hwf₁ hw₁
  have hwf_y := MatchExpr.wellFormed_sumList n ys hwf₂ hw₂
  have hw_xy : (MatchExpr.sumList n xs).width = (MatchExpr.sumList n ys).width :=
    (MatchExpr.width_sumList n xs hw₁).trans (MatchExpr.width_sumList n ys hw₂).symm
  exact h2.symm.trans ((add_comm hwf_y hwf_x hw_xy.symm).trans h1)

private theorem sumList_congr {n : ℕ} (xs ys : List MatchExpr) (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), MatchExprEquiv xs[i] (ys[i]'(hlen ▸ hi)))
    (hw₁ : ∀ x ∈ xs, x.width = n) (hw₂ : ∀ y ∈ ys, y.width = n) :
    MatchExprEquiv (.sumList n xs) (.sumList n ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact refl (MatchExpr.wellFormed_bot n)
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : MatchExprEquiv x y := h 0 (by simp)
      have hxs : ∀ i (hi : i < xs.length),
          MatchExprEquiv xs[i] (ys[i]'(Nat.succ.inj hlen ▸ hi)) :=
        fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
      have hrec := ih ys (Nat.succ.inj hlen) hxs
        (fun z hz => hw₁ z (by simp [hz])) (fun z hz => hw₂ z (by simp [hz]))
      have hw : x.width = (MatchExpr.sumList n xs).width :=
        (hw₁ x (by simp)).trans
          (MatchExpr.width_sumList n xs (fun z hz => hw₁ z (by simp [hz]))).symm
      exact add_congr hw hxy hrec

private theorem top_equiv_sum_allWords (n : ℕ) :
    MatchExprEquiv (.top n) (.sumList n ((MatchExpr.allWords n).map MatchExpr.literal)) := by
  induction n with
  | zero =>
    exact (add_bot MatchExpr.wellFormed_empty).symm
  | succ n ih =>
    have s1 := top_succ_left n
    have s2 := concat_congr
      (one_add_zero.symm.trans (add_comm (MatchExpr.wellFormed_bit true)
        (MatchExpr.wellFormed_bit false) rfl)) ih
    have hwf_n : ∀ e ∈ (MatchExpr.allWords n).map MatchExpr.literal, e.WellFormed := by
      intro e he
      rcases List.mem_map.mp he with ⟨w, _, rfl⟩
      exact MatchExpr.wellFormed_literal w
    have hw_n : ∀ e ∈ (MatchExpr.allWords n).map MatchExpr.literal, e.width = n := by
      intro e he
      rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
      rw [MatchExpr.width_literal]
      exact MatchExpr.mem_allWords_iff.mp hw
    have hsum_wf := MatchExpr.wellFormed_sumList n _ hwf_n hw_n
    have s3 := concat_add_right (MatchExpr.wellFormed_bit false)
      (MatchExpr.wellFormed_bit true) hsum_wf rfl
    have s4L := concat_sumList_left (m := 1) (n := n) (MatchExpr.wellFormed_bit false) rfl _
      hwf_n hw_n
    have s4R := concat_sumList_left (m := 1) (n := n) (MatchExpr.wellFormed_bit true) rfl _
      hwf_n hw_n
    have hmapL : ((MatchExpr.allWords n).map MatchExpr.literal).map (.concat (.bit false)) =
        ((MatchExpr.allWords n).map (false :: ·)).map MatchExpr.literal := by
      simp [List.map_map, Function.comp_def]
    have hmapR : ((MatchExpr.allWords n).map MatchExpr.literal).map (.concat (.bit true)) =
        ((MatchExpr.allWords n).map (true :: ·)).map MatchExpr.literal := by
      simp [List.map_map, Function.comp_def]
    have s4L' : MatchExprEquiv (.concat (.bit false)
        (.sumList n ((MatchExpr.allWords n).map MatchExpr.literal)))
        (.sumList (n + 1) (((MatchExpr.allWords n).map (false :: ·)).map MatchExpr.literal)) := by
      simpa [hmapL, Nat.add_comm] using s4L
    have s4R' : MatchExprEquiv (.concat (.bit true)
        (.sumList n ((MatchExpr.allWords n).map MatchExpr.literal)))
        (.sumList (n + 1) (((MatchExpr.allWords n).map (true :: ·)).map MatchExpr.literal)) := by
      simpa [hmapR, Nat.add_comm] using s4R
    have hwfL : ∀ e ∈ ((MatchExpr.allWords n).map (false :: ·)).map MatchExpr.literal,
        e.WellFormed := by
      intro e he; rcases List.mem_map.mp he with ⟨w, _, rfl⟩; exact MatchExpr.wellFormed_literal w
    have hwL : ∀ e ∈ ((MatchExpr.allWords n).map (false :: ·)).map MatchExpr.literal,
        e.width = n + 1 := by
      intro e he
      rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
      rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp hu]
      omega
    have hwfR : ∀ e ∈ ((MatchExpr.allWords n).map (true :: ·)).map MatchExpr.literal,
        e.WellFormed := by
      intro e he; rcases List.mem_map.mp he with ⟨w, _, rfl⟩; exact MatchExpr.wellFormed_literal w
    have hwR : ∀ e ∈ ((MatchExpr.allWords n).map (true :: ·)).map MatchExpr.literal,
        e.width = n + 1 := by
      intro e he
      rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
      rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp hu]
      omega
    have s5 := add_congr' s4L' s4R' rfl
    have s6 := sumList_append (n + 1) _ _ hwfL hwL hwfR hwR
    simpa [List.map_append] using s1.trans (s2.trans (s3.trans (s5.trans s6)))

private theorem literal_append (u v : List Bool) :
    MatchExprEquiv (.concat (.literal u) (.literal v)) (.literal (u ++ v)) := by
  induction u with
  | nil => exact empty_concat (MatchExpr.wellFormed_literal v)
  | cons b bs ih =>
    exact (concat_assoc (MatchExpr.wellFormed_bit b) (MatchExpr.wellFormed_literal bs)
      (MatchExpr.wellFormed_literal v)).trans
      (concat_congr (refl (MatchExpr.wellFormed_bit b)) ih)

private theorem literal_inter_literal {u v : List Bool} (hlen : u.length = v.length) :
    MatchExprEquiv (.inter (.literal u) (.literal v))
      (if u = v then .literal u else .bot u.length) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simpa using inter_idem MatchExpr.wellFormed_empty
    | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      have hlen' : us.length = vs.length := Nat.succ.inj hlen
      have s1 := concat_inter_concat (e₁ := .bit a) (e₂ := .literal us)
        (e₃ := .bit b) (e₄ := .literal vs)
        (MatchExpr.wellFormed_bit a) (MatchExpr.wellFormed_literal us)
        (MatchExpr.wellFormed_bit b) (MatchExpr.wellFormed_literal vs)
        rfl (by simp [MatchExpr.width_literal, hlen'])
      by_cases hab : a = b
      · subst hab
        have hbit := inter_idem (MatchExpr.wellFormed_bit a)
        have hrec := ih hlen'
        by_cases huv : us = vs
        · subst huv
          simp only [↓reduceIte] at hrec ⊢
          exact s1.trans (concat_congr hbit hrec)
        · simp only [huv, ↓reduceIte, List.cons.injEq, true_and] at hrec ⊢
          have s2 := concat_congr hbit hrec
          have s3 := concat_bot (MatchExpr.wellFormed_bit a) (n := us.length)
          have hgoal := s1.trans (s2.trans s3)
          simpa [Nat.add_comm] using hgoal
      · have hbit : MatchExprEquiv (.inter (.bit a) (.bit b)) (.bot 1) := by
          cases a <;> cases b
          · exact absurd rfl hab
          · exact (inter_comm (MatchExpr.wellFormed_bit false)
              (MatchExpr.wellFormed_bit true) rfl).trans one_inter_zero
          · exact one_inter_zero
          · exact absurd rfl hab
        have husvs : (MatchExpr.inter (.literal us) (.literal vs)).WellFormed :=
          ⟨MatchExpr.wellFormed_literal us, MatchExpr.wellFormed_literal vs,
            by simp [MatchExpr.width_literal, hlen']⟩
        have s2 := concat_congr hbit (refl husvs)
        have s3 := bot_concat (n := 1) husvs
        have hne : (a :: us) ≠ (b :: vs) := fun h => hab (List.cons.inj h).1
        simp only [hne, ↓reduceIte]
        have hgoal := s1.trans (s2.trans s3)
        simpa [Nat.add_comm] using hgoal

private theorem inter_sumList_left {n : ℕ} {e : MatchExpr} (he : e.WellFormed)
    (hwe : e.width = n) (es : List MatchExpr)
    (hwf : ∀ x ∈ es, x.WellFormed) (hw : ∀ x ∈ es, x.width = n) :
    MatchExprEquiv (.inter e (.sumList n es)) (.sumList n (es.map (.inter e))) := by
  induction es with
  | nil =>
    simpa [hwe] using inter_bot he
  | cons x xs ih =>
    have hx := hwf x (by simp)
    have hwx := hw x (by simp)
    have hxs_wf : ∀ z ∈ xs, z.WellFormed := fun z hz => hwf z (by simp [hz])
    have hxs_w : ∀ z ∈ xs, z.width = n := fun z hz => hw z (by simp [hz])
    have hsum_wf := MatchExpr.wellFormed_sumList n xs hxs_wf hxs_w
    have hsum_w := MatchExpr.width_sumList n xs hxs_w
    have hex : (MatchExpr.inter e x).WellFormed := ⟨he, hx, hwe.trans hwx.symm⟩
    have s1 := inter_add_distrib he hx hsum_wf (hwe.trans hwx.symm) (hwx.trans hsum_w.symm)
    have s2 := add_congr (e₁ := .inter e x) (e₂ := .inter e (.sumList n xs))
      rfl (refl hex) (ih hxs_wf hxs_w)
    exact s1.trans s2

private theorem inter_sumList_right {n : ℕ} (es : List MatchExpr) {e : MatchExpr}
    (he : e.WellFormed) (hwe : e.width = n)
    (hwf : ∀ x ∈ es, x.WellFormed) (hw : ∀ x ∈ es, x.width = n) :
    MatchExprEquiv (.inter (.sumList n es) e) (.sumList n (es.map (fun x => .inter x e))) := by
  have hsum_wf := MatchExpr.wellFormed_sumList n es hwf hw
  have hsum_w := MatchExpr.width_sumList n es hw
  have s1 := inter_comm hsum_wf he (hsum_w.trans hwe.symm)
  have s2 := inter_sumList_left he hwe es hwf hw
  have s3 : MatchExprEquiv (.sumList n (es.map (.inter e)))
      (.sumList n (es.map (fun x => .inter x e))) := by
    refine sumList_congr _ _ (by simp) (fun i hi => ?_) ?_ ?_
    · simp only [List.getElem_map]
      have hi' : i < es.length := by simpa using hi
      exact inter_comm he (hwf es[i] (List.getElem_mem hi'))
        (hwe.trans (hw es[i] (List.getElem_mem hi')).symm)
    · intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact hwe
    · intro z hz; rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hw x hx
  exact s1.trans (s2.trans s3)

private theorem sumList_filter_bot {n : ℕ} (es : List MatchExpr)
    (hwf : ∀ x ∈ es, x.WellFormed) (hw : ∀ x ∈ es, x.width = n) :
    MatchExprEquiv (.sumList n es) (.sumList n (es.filter (fun x => decide (x ≠ .bot n)))) := by
  induction es with
  | nil => exact refl (MatchExpr.wellFormed_bot n)
  | cons x xs ih =>
    have hx := hwf x (by simp)
    have hwx := hw x (by simp)
    have hxs_wf : ∀ z ∈ xs, z.WellFormed := fun z hz => hwf z (by simp [hz])
    have hxs_w : ∀ z ∈ xs, z.width = n := fun z hz => hw z (by simp [hz])
    have hrec := ih hxs_wf hxs_w
    by_cases hxb : x = .bot n
    · subst hxb
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hwf_s := MatchExpr.wellFormed_sumList n xs hxs_wf hxs_w
      have hw_s := MatchExpr.width_sumList n xs hxs_w
      have hbot := bot_add hwf_s
      rw [hw_s] at hbot
      exact hbot.trans hrec
    · simp only [List.filter_cons, ne_eq, hxb, not_false_eq_true, decide_true, ↓reduceIte]
      have hw_s := MatchExpr.width_sumList n xs hxs_w
      exact add_congr (hwx.trans hw_s.symm) (refl hx) hrec

private theorem sumList_flatMap {n : ℕ} (ls : List (List MatchExpr))
    (hwf : ∀ l ∈ ls, ∀ x ∈ l, x.WellFormed) (hw : ∀ l ∈ ls, ∀ x ∈ l, x.width = n) :
    MatchExprEquiv (.sumList n (ls.map (MatchExpr.sumList n))) (.sumList n ls.flatten) := by
  induction ls with
  | nil => exact refl (MatchExpr.wellFormed_bot n)
  | cons l ls ih =>
    have hl_wf := hwf l (by simp)
    have hl_w := hw l (by simp)
    have hls_wf : ∀ m ∈ ls, ∀ x ∈ m, x.WellFormed := fun m hm => hwf m (by simp [hm])
    have hls_w : ∀ m ∈ ls, ∀ x ∈ m, x.width = n := fun m hm => hw m (by simp [hm])
    have hflat_wf : ∀ x ∈ ls.flatten, x.WellFormed := by
      intro x hx; rcases List.mem_flatten.mp hx with ⟨m, hm, hxm⟩; exact hls_wf m hm x hxm
    have hflat_w : ∀ x ∈ ls.flatten, x.width = n := by
      intro x hx; rcases List.mem_flatten.mp hx with ⟨m, hm, hxm⟩; exact hls_w m hm x hxm
    have hrec := ih hls_wf hls_w
    have hw_eq : (MatchExpr.sumList n l).width =
        (MatchExpr.sumList n (ls.map (MatchExpr.sumList n))).width := by
      rw [MatchExpr.width_sumList n l hl_w, MatchExpr.width_sumList n]
      intro z hz
      rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
      exact MatchExpr.width_sumList n m (hls_w m hm)
    exact (add_congr hw_eq (refl (MatchExpr.wellFormed_sumList n l hl_wf hl_w)) hrec).trans
      (sumList_append n l ls.flatten hl_wf hl_w hflat_wf hflat_w)

private theorem lit_sum_inter_lit_sum (n : ℕ) (ws₁ ws₂ : List (List Bool))
    (hl₁ : ∀ w ∈ ws₁, w.length = n) (hl₂ : ∀ w ∈ ws₂, w.length = n) :
    MatchExprEquiv
      (.inter (.sumList n (ws₁.map MatchExpr.literal)) (.sumList n (ws₂.map MatchExpr.literal)))
      (.sumList n ((ws₁.filter (fun w => decide (w ∈ ws₂))).map MatchExpr.literal)) := by
  have hwf₁ : ∀ x ∈ ws₁.map MatchExpr.literal, x.WellFormed := by
    intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
  have hw₁ : ∀ x ∈ ws₁.map MatchExpr.literal, x.width = n := by
    intro x hx; rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; simp [hl₁ w hw]
  have hwf₂ : ∀ x ∈ ws₂.map MatchExpr.literal, x.WellFormed := by
    intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
  have hw₂ : ∀ x ∈ ws₂.map MatchExpr.literal, x.width = n := by
    intro x hx; rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; simp [hl₂ w hw]
  have s1 := inter_sumList_right (ws₁.map MatchExpr.literal)
    (MatchExpr.wellFormed_sumList n _ hwf₂ hw₂) (MatchExpr.width_sumList n _ hw₂) hwf₁ hw₁
  have hterm : ∀ u ∈ ws₁, MatchExprEquiv
      (.inter (.literal u) (.sumList n (ws₂.map MatchExpr.literal)))
      (if u ∈ ws₂ then .literal u else .bot n) := by
    intro u hu
    have hlu := hl₁ u hu
    have t1 := inter_sumList_left (MatchExpr.wellFormed_literal u)
      (by simp [hlu]) (ws₂.map MatchExpr.literal) hwf₂ hw₂
    let mapped := ws₂.map (fun v => if u = v then MatchExpr.literal u else .bot n)
    have t2 : MatchExprEquiv
        (.sumList n ((ws₂.map MatchExpr.literal).map (.inter (.literal u))))
        (.sumList n mapped) := by
      refine sumList_congr _ _ (by simp [mapped]) (fun i hi => ?_) ?_ ?_
      · have hi' : i < ws₂.length := by simpa using hi
        simp only [mapped, List.getElem_map]
        have hlen := hlu.trans (hl₂ ws₂[i] (List.getElem_mem hi')).symm
        simpa [hlu] using literal_inter_literal hlen
      · intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; simp [hlu]
      · intro z hz
        rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
        split <;> simp [hlu]
    have hwf_m : ∀ z ∈ mapped, z.WellFormed := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
      split
      · exact MatchExpr.wellFormed_literal u
      · trivial
    have hw_m : ∀ z ∈ mapped, z.width = n := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
      split <;> simp [hlu]
    have t3 := sumList_filter_bot mapped hwf_m hw_m
    by_cases hu2 : u ∈ ws₂
    · simp only [hu2, ↓reduceIte]
      have hne : MatchExpr.literal u ≠ MatchExpr.bot n := by cases u <;> simp
      have hiff : ∀ e, e ∈ mapped.filter (fun x => decide (x ≠ .bot n)) ↔
          e ∈ [MatchExpr.literal u] := by
        intro e
        simp only [mapped, List.mem_filter, List.mem_map, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨⟨v, _, rfl⟩, hnb⟩
          by_cases huv : u = v
          · simp [huv]
          · simp [huv] at hnb
        · rintro rfl
          exact ⟨⟨u, hu2, by simp⟩, hne⟩
      have t4 := sumList_equiv_of_mem_iff _ [MatchExpr.literal u]
        (fun x hx => hwf_m x (List.mem_of_mem_filter hx))
        (fun x hx => hw_m x (List.mem_of_mem_filter hx))
        (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact MatchExpr.wellFormed_literal u)
        (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; simp [hlu])
        hiff
      have t5 := add_bot (MatchExpr.wellFormed_literal u)
      rw [MatchExpr.width_literal, hlu] at t5
      exact t1.trans (t2.trans (t3.trans (t4.trans t5)))
    · simp only [hu2, ↓reduceIte]
      have hfilt : mapped.filter (fun x => decide (x ≠ .bot n)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h => hu2 (h ▸ hv)
        simp [huv]
      rw [hfilt] at t3
      exact t1.trans (t2.trans t3)
  let reduced := ws₁.map (fun u => if u ∈ ws₂ then MatchExpr.literal u else .bot n)
  have s2 : MatchExprEquiv
      (.sumList n ((ws₁.map MatchExpr.literal).map
        (fun x => .inter x (.sumList n (ws₂.map MatchExpr.literal)))))
      (.sumList n reduced) := by
    refine sumList_congr _ _ (by simp [reduced]) (fun i hi => ?_) ?_ ?_
    · have hi' : i < ws₁.length := by simpa using hi
      simp only [reduced, List.getElem_map]
      exact hterm ws₁[i] (List.getElem_mem hi')
    · intro z hz; rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hw₁ x hx
    · intro z hz
      rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
      split <;> simp [hl₁ u hu]
  have hwf_r : ∀ z ∈ reduced, z.WellFormed := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨u, _, rfl⟩
    split
    · exact MatchExpr.wellFormed_literal u
    · trivial
  have hw_r : ∀ z ∈ reduced, z.width = n := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
    split <;> simp [hl₁ u hu]
  have s3 := sumList_filter_bot reduced hwf_r hw_r
  have hiff : ∀ e, e ∈ reduced.filter (fun x => decide (x ≠ .bot n)) ↔
      e ∈ (ws₁.filter (fun w => decide (w ∈ ws₂))).map MatchExpr.literal := by
    intro e
    simp only [reduced, List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hnb⟩
      by_cases hu2 : u ∈ ws₂
      · simp only [hu2, ↓reduceIte]
        exact ⟨u, ⟨hu, hu2⟩, rfl⟩
      · simp [hu2] at hnb
    · rintro ⟨u, ⟨hu, hu2⟩, rfl⟩
      have hne : MatchExpr.literal u ≠ MatchExpr.bot n := by cases u <;> simp
      exact ⟨⟨u, hu, by simp [hu2]⟩, hne⟩
  have s4 := sumList_equiv_of_mem_iff _ _
    (fun x hx => hwf_r x (List.mem_of_mem_filter hx))
    (fun x hx => hw_r x (List.mem_of_mem_filter hx))
    (fun x hx => by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact MatchExpr.wellFormed_literal _)
    (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      simp [hl₁ u (List.mem_of_mem_filter hu)])
    hiff
  exact s1.trans (s2.trans (s3.trans s4))

private theorem equiv_dnf {e : MatchExpr} (he : e.WellFormed) : MatchExprEquiv e e.dnf := by
  induction e with
  | empty =>
    simpa [MatchExpr.dnf_eq_sumList] using (add_bot MatchExpr.wellFormed_empty).symm
  | bit b =>
    cases b with
    | false =>
      have hdnf : (MatchExpr.bit false).dnf = .add (.concat (.bit false) .empty) (.bot 1) := rfl
      rw [hdnf]
      have hbe : (MatchExpr.concat (.bit false) .empty).WellFormed :=
        ⟨MatchExpr.wellFormed_bit false, MatchExpr.wellFormed_empty⟩
      exact (concat_empty (MatchExpr.wellFormed_bit false)).symm.trans (add_bot hbe).symm
    | true =>
      have hdnf : (MatchExpr.bit true).dnf = .add (.concat (.bit true) .empty) (.bot 1) := rfl
      rw [hdnf]
      have hbe : (MatchExpr.concat (.bit true) .empty).WellFormed :=
        ⟨MatchExpr.wellFormed_bit true, MatchExpr.wellFormed_empty⟩
      exact (concat_empty (MatchExpr.wellFormed_bit true)).symm.trans (add_bot hbe).symm
  | any =>
    have hdnf : MatchExpr.any.dnf =
        .add (.concat (.bit false) .empty) (.add (.concat (.bit true) .empty) (.bot 1)) := rfl
    rw [hdnf]
    have h0 : MatchExprEquiv (.bit false) (.concat (.bit false) .empty) :=
      (concat_empty (MatchExpr.wellFormed_bit false)).symm
    have h1 : MatchExprEquiv (.bit true) (.concat (.bit true) .empty) :=
      (concat_empty (MatchExpr.wellFormed_bit true)).symm
    have h1e : (MatchExpr.concat (.bit true) .empty).WellFormed :=
      ⟨MatchExpr.wellFormed_bit true, MatchExpr.wellFormed_empty⟩
    have h2 : MatchExprEquiv (.concat (.bit true) .empty)
        (.add (.concat (.bit true) .empty) (.bot 1)) := (add_bot h1e).symm
    exact one_add_zero.symm.trans
      ((add_comm (MatchExpr.wellFormed_bit true) (MatchExpr.wellFormed_bit false) rfl).trans
        (add_congr rfl h0 (h1.trans h2)))
  | bot n =>
    have hfilt : (MatchExpr.allWords n).filter (fun _ => false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro _ _; simp
    simp only [MatchExpr.dnf_eq_sumList, MatchExpr.width_bot, MatchExpr.matchesWord_bot, hfilt,
      List.map_nil, MatchExpr.sumList_nil]
    exact refl (MatchExpr.wellFormed_bot n)
  | concat e₁ e₂ ih₁ ih₂ =>
    have hih₁ := ih₁ he.1
    have hih₂ := ih₂ he.2
    let ws₁ := (MatchExpr.allWords e₁.width).filter (e₁.matchesWord ·)
    let ws₂ := (MatchExpr.allWords e₂.width).filter (e₂.matchesWord ·)
    have hl₁ : ∀ w ∈ ws₁, w.length = e₁.width := fun w hw =>
      MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw)
    have hl₂ : ∀ w ∈ ws₂, w.length = e₂.width := fun w hw =>
      MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw)
    have hwf₁ : ∀ x ∈ ws₁.map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw₁ : ∀ x ∈ ws₁.map MatchExpr.literal, x.width = e₁.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; simp [hl₁ w hw]
    have hwf₂ : ∀ x ∈ ws₂.map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw₂ : ∀ x ∈ ws₂.map MatchExpr.literal, x.width = e₂.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; simp [hl₂ w hw]
    have s1 := concat_congr hih₁ hih₂
    have s2 := concat_sumList_right (ws₁.map MatchExpr.literal)
      (MatchExpr.wellFormed_sumList _ _ hwf₂ hw₂) (MatchExpr.width_sumList _ _ hw₂) hwf₁ hw₁
    let row : List Bool → List MatchExpr := fun u => ws₂.map (fun v => .literal (u ++ v))
    have hrow : ∀ u ∈ ws₁, MatchExprEquiv
        (.concat (.literal u) (.sumList e₂.width (ws₂.map MatchExpr.literal)))
        (.sumList (e₁.width + e₂.width) (row u)) := by
      intro u hu
      have t1 := concat_sumList_left (m := e₁.width) (n := e₂.width)
        (MatchExpr.wellFormed_literal u) (by simp [hl₁ u hu])
        (ws₂.map MatchExpr.literal) hwf₂ hw₂
      have t2 : MatchExprEquiv
          (.sumList (e₁.width + e₂.width) ((ws₂.map MatchExpr.literal).map (.concat (.literal u))))
          (.sumList (e₁.width + e₂.width) (row u)) := by
        refine sumList_congr _ _ (by simp [row]) (fun i hi => ?_) ?_ ?_
        · simp only [row, List.getElem_map]
          exact literal_append u _
        · intro z hz
          rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
          simp [hl₁ u hu, hw₂ x hx]
        · intro z hz
          rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
          simp [MatchExpr.width_literal, hl₁ u hu, hl₂ v hv]
      exact t1.trans t2
    have s3 : MatchExprEquiv
        (.sumList (e₁.width + e₂.width) ((ws₁.map MatchExpr.literal).map
          (fun x => .concat x (.sumList e₂.width (ws₂.map MatchExpr.literal)))))
        (.sumList (e₁.width + e₂.width)
          ((ws₁.map row).map (MatchExpr.sumList (e₁.width + e₂.width)))) := by
      refine sumList_congr _ _ (by simp) (fun i hi => ?_) ?_ ?_
      · have hi' : i < ws₁.length := by simpa using hi
        simp only [List.getElem_map]
        exact hrow ws₁[i] (List.getElem_mem hi')
      · intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        simp [hw₁ x hx, MatchExpr.width_sumList _ _ hw₂]
      · intro z hz
        rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
        rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
        refine MatchExpr.width_sumList _ _ (fun y hy => ?_)
        rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
        simp [MatchExpr.width_literal, hl₁ u hu, hl₂ v hv]
    have hwf_rows : ∀ l ∈ ws₁.map row, ∀ x ∈ l, x.WellFormed := by
      intro l hl x hx
      rcases List.mem_map.mp hl with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
      exact MatchExpr.wellFormed_literal _
    have hw_rows : ∀ l ∈ ws₁.map row, ∀ x ∈ l, x.width = e₁.width + e₂.width := by
      intro l hl x hx
      rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      simp [MatchExpr.width_literal, hl₁ u hu, hl₂ v hv]
    have s4 := sumList_flatMap (ws₁.map row) hwf_rows hw_rows
    have hflat_wf : ∀ x ∈ (ws₁.map row).flatten, x.WellFormed := by
      intro x hx; rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩; exact hwf_rows l hl x hxl
    have hflat_w : ∀ x ∈ (ws₁.map row).flatten, x.width = e₁.width + e₂.width := by
      intro x hx; rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩; exact hw_rows l hl x hxl
    have htarget_wf : ∀ x ∈ ((MatchExpr.allWords (e₁.width + e₂.width)).filter
        ((MatchExpr.concat e₁ e₂).matchesWord ·)).map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have htarget_w : ∀ x ∈ ((MatchExpr.allWords (e₁.width + e₂.width)).filter
        ((MatchExpr.concat e₁ e₂).matchesWord ·)).map MatchExpr.literal,
        x.width = e₁.width + e₂.width := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw)]
    have hiff : ∀ x, x ∈ (ws₁.map row).flatten ↔
        x ∈ ((MatchExpr.allWords (e₁.width + e₂.width)).filter
          ((MatchExpr.concat e₁ e₂).matchesWord ·)).map MatchExpr.literal := by
      intro x
      simp only [List.mem_flatten, List.mem_map, List.mem_filter, MatchExpr.mem_allWords_iff]
      constructor
      · rintro ⟨l, ⟨u, hu, rfl⟩, hxl⟩
        rcases List.mem_map.mp hxl with ⟨v, hv, rfl⟩
        refine ⟨u ++ v, ⟨by simp [hl₁ u hu, hl₂ v hv], ?_⟩, rfl⟩
        rw [MatchExpr.matchesWord_eq_true_iff he]
        exact ⟨u, v, (MatchExpr.matchesWord_eq_true_iff he.1 u).mp (List.mem_filter.mp hu).2,
          (MatchExpr.matchesWord_eq_true_iff he.2 v).mp (List.mem_filter.mp hv).2, rfl⟩
      · rintro ⟨w, ⟨_, hmw⟩, rfl⟩
        rw [MatchExpr.matchesWord_eq_true_iff he] at hmw
        rcases hmw with ⟨u, v, hu, hv, rfl⟩
        have hlu := MatchExpr.length_eq_of_mem_eval he.1 hu
        have hlv := MatchExpr.length_eq_of_mem_eval he.2 hv
        refine ⟨row u, ⟨u, List.mem_filter.mpr ⟨MatchExpr.mem_allWords_iff.mpr hlu,
          (MatchExpr.matchesWord_eq_true_iff he.1 u).mpr hu⟩, rfl⟩, ?_⟩
        exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨MatchExpr.mem_allWords_iff.mpr hlv,
          (MatchExpr.matchesWord_eq_true_iff he.2 v).mpr hv⟩, rfl⟩
    have s5 := sumList_equiv_of_mem_iff _ _ hflat_wf hflat_w htarget_wf htarget_w hiff
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  | add e₁ e₂ ih₁ ih₂ =>
    have hw := he.2.2
    have s1 := add_congr hw (ih₁ he.1) (ih₂ he.2.1)
    let ws₁ := (MatchExpr.allWords e₁.width).filter (e₁.matchesWord ·)
    let ws₂ := (MatchExpr.allWords e₁.width).filter (e₂.matchesWord ·)
    have hwf₁ : ∀ x ∈ ws₁.map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw₁ : ∀ x ∈ ws₁.map MatchExpr.literal, x.width = e₁.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw')]
    have hwf₂ : ∀ x ∈ ws₂.map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw₂ : ∀ x ∈ ws₂.map MatchExpr.literal, x.width = e₁.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw')]
    have s2 : MatchExprEquiv (.add e₁.dnf e₂.dnf)
        (.sumList e₁.width (ws₁.map MatchExpr.literal ++ ws₂.map MatchExpr.literal)) := by
      rw [MatchExpr.dnf_eq_sumList, MatchExpr.dnf_eq_sumList, ← hw]
      exact sumList_append e₁.width _ _ hwf₁ hw₁ hwf₂ hw₂
    have hwf_t : ∀ x ∈ ((MatchExpr.allWords e₁.width).filter
        ((MatchExpr.add e₁ e₂).matchesWord ·)).map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw_t : ∀ x ∈ ((MatchExpr.allWords e₁.width).filter
        ((MatchExpr.add e₁ e₂).matchesWord ·)).map MatchExpr.literal, x.width = e₁.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw')]
    have s3 := sumList_equiv_of_mem_iff
      (ws₁.map MatchExpr.literal ++ ws₂.map MatchExpr.literal)
      (((MatchExpr.allWords e₁.width).filter ((MatchExpr.add e₁ e₂).matchesWord ·)).map
        MatchExpr.literal)
      (fun x hx => (List.mem_append.mp hx).elim (hwf₁ x) (hwf₂ x))
      (fun x hx => (List.mem_append.mp hx).elim (hw₁ x) (hw₂ x))
      hwf_t hw_t (fun x => by
        simp only [ws₁, ws₂, List.mem_append, List.mem_map, List.mem_filter,
          MatchExpr.matchesWord_add, Bool.or_eq_true]
        constructor
        · rintro (⟨w, ⟨hw', hm⟩, rfl⟩ | ⟨w, ⟨hw', hm⟩, rfl⟩)
          · exact ⟨w, ⟨hw', Or.inl hm⟩, rfl⟩
          · exact ⟨w, ⟨hw', Or.inr hm⟩, rfl⟩
        · rintro ⟨w, ⟨hw', hm | hm⟩, rfl⟩
          · exact Or.inl ⟨w, ⟨hw', hm⟩, rfl⟩
          · exact Or.inr ⟨w, ⟨hw', hm⟩, rfl⟩)
    exact s1.trans (s2.trans s3)
  | inter e₁ e₂ ih₁ ih₂ =>
    have hw := he.2.2
    have s1 := inter_congr hw (ih₁ he.1) (ih₂ he.2.1)
    let ws₁ := (MatchExpr.allWords e₁.width).filter (e₁.matchesWord ·)
    let ws₂ := (MatchExpr.allWords e₁.width).filter (e₂.matchesWord ·)
    have hl₁ : ∀ w ∈ ws₁, w.length = e₁.width := fun w hw' =>
      MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw')
    have hl₂ : ∀ w ∈ ws₂, w.length = e₁.width := fun w hw' =>
      MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw')
    have s2 : MatchExprEquiv (.inter e₁.dnf e₂.dnf)
        (.sumList e₁.width ((ws₁.filter (fun w => decide (w ∈ ws₂))).map MatchExpr.literal)) := by
      rw [MatchExpr.dnf_eq_sumList, MatchExpr.dnf_eq_sumList, ← hw]
      exact lit_sum_inter_lit_sum e₁.width ws₁ ws₂ hl₁ hl₂
    have hwf_a : ∀ x ∈ ((ws₁.filter (fun w => decide (w ∈ ws₂))).map MatchExpr.literal),
        x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw_a : ∀ x ∈ ((ws₁.filter (fun w => decide (w ∈ ws₂))).map MatchExpr.literal),
        x.width = e₁.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩
      simp [hl₁ w (List.mem_of_mem_filter hw')]
    have hwf_t : ∀ x ∈ ((MatchExpr.allWords e₁.width).filter
        ((MatchExpr.inter e₁ e₂).matchesWord ·)).map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw_t : ∀ x ∈ ((MatchExpr.allWords e₁.width).filter
        ((MatchExpr.inter e₁ e₂).matchesWord ·)).map MatchExpr.literal, x.width = e₁.width := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw')]
    have s3 := sumList_equiv_of_mem_iff _ _ hwf_a hw_a hwf_t hw_t (fun x => by
      simp only [ws₁, ws₂, List.mem_map, List.mem_filter, decide_eq_true_eq,
        MatchExpr.matchesWord_inter, Bool.and_eq_true]
      constructor
      · rintro ⟨w, ⟨⟨hw', hm₁⟩, _, hm₂⟩, rfl⟩
        exact ⟨w, ⟨hw', hm₁, hm₂⟩, rfl⟩
      · rintro ⟨w, ⟨hw', hm₁, hm₂⟩, rfl⟩
        exact ⟨w, ⟨⟨hw', hm₁⟩, hw', hm₂⟩, rfl⟩)
    exact s1.trans (s2.trans s3)
  | compl e ih =>
    have hih := ih he
    let n := e.width
    let ws := (MatchExpr.allWords n).filter (e.matchesWord ·)
    let wsC := (MatchExpr.allWords n).filter ((MatchExpr.compl e).matchesWord ·)
    have hl : ∀ w ∈ ws, w.length = n := fun w hw =>
      MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw)
    have hlC : ∀ w ∈ wsC, w.length = n := fun w hw =>
      MatchExpr.mem_allWords_iff.mp (List.mem_of_mem_filter hw)
    have hwf : ∀ x ∈ ws.map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw : ∀ x ∈ ws.map MatchExpr.literal, x.width = n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩; simp [hl w hw']
    have hwfC : ∀ x ∈ wsC.map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hwC : ∀ x ∈ wsC.map MatchExpr.literal, x.width = n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩; simp [hlC w hw']
    have hwf_all : ∀ x ∈ (MatchExpr.allWords n).map MatchExpr.literal, x.WellFormed := by
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact MatchExpr.wellFormed_literal _
    have hw_all : ∀ x ∈ (MatchExpr.allWords n).map MatchExpr.literal, x.width = n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨w, hw', rfl⟩
      simp [MatchExpr.mem_allWords_iff.mp hw']
    have hadd : MatchExprEquiv (.add e.dnf (MatchExpr.compl e).dnf) (.top n) := by
      have t1 := sumList_append n _ _ hwf hw hwfC hwC
      have t2 := sumList_equiv_of_mem_iff
        (ws.map MatchExpr.literal ++ wsC.map MatchExpr.literal)
        ((MatchExpr.allWords n).map MatchExpr.literal)
        (fun x hx => (List.mem_append.mp hx).elim (hwf x) (hwfC x))
        (fun x hx => (List.mem_append.mp hx).elim (hw x) (hwC x))
        hwf_all hw_all (fun x => by
          simp only [ws, wsC, List.mem_append, List.mem_map, List.mem_filter,
            MatchExpr.matchesWord_compl, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          constructor
          · rintro (⟨w, ⟨hw', _⟩, rfl⟩ | ⟨w, ⟨hw', _⟩, rfl⟩)
            · exact ⟨w, hw', rfl⟩
            · exact ⟨w, hw', rfl⟩
          · rintro ⟨w, hw', rfl⟩
            cases hmw : e.matchesWord w
            · exact Or.inr ⟨w, ⟨hw', MatchExpr.mem_allWords_iff.mp hw', hmw⟩, rfl⟩
            · exact Or.inl ⟨w, ⟨hw', hmw⟩, rfl⟩)
      exact t1.trans (t2.trans (top_equiv_sum_allWords n).symm)
    have hinter : MatchExprEquiv (.inter e.dnf (MatchExpr.compl e).dnf) (.bot n) := by
      have t1 := lit_sum_inter_lit_sum n ws wsC hl hlC
      have hfilt : ws.filter (fun w => decide (w ∈ wsC)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw'
        have hmw := (List.mem_filter.mp hw').2
        simp [wsC, hmw]
      rw [hfilt] at t1
      exact t1
    have hdnfwf : e.dnf.WellFormed := MatchExpr.wellFormed_sumList n _ hwf hw
    have hdnfw : e.dnf.width = n := MatchExpr.width_sumList n _ hw
    have hdnfCwf : (MatchExpr.compl e).dnf.WellFormed := MatchExpr.wellFormed_sumList n _ hwfC hwC
    have hdnfCw : (MatchExpr.compl e).dnf.width = n := MatchExpr.width_sumList n _ hwC
    exact (compl_congr hih).trans
      (compl_unique hdnfwf hdnfwf hdnfCwf rfl (hdnfCw.trans hdnfw.symm)
        (add_compl hdnfwf) (inter_compl hdnfwf)
        (by simpa [hdnfw] using hadd) (by simpa [hdnfw] using hinter))

/-- Completeness of match expression axioms with respect to `MatchExpr.eval`
(Section 2.2, `main.tex:330-334`). -/
theorem complete {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
    (hw : e₁.width = e₂.width) (heval : e₁.eval = e₂.eval) : MatchExprEquiv e₁ e₂ := by
  have hdnf : e₁.dnf = e₂.dnf := by
    simp only [MatchExpr.dnf_eq_sumList, hw]
    congr 2
    apply List.filter_congr
    intro w _
    rw [Bool.eq_iff_iff, MatchExpr.matchesWord_eq_true_iff h₁, MatchExpr.matchesWord_eq_true_iff h₂,
      heval]
  exact (equiv_dnf h₁).trans (hdnf ▸ (equiv_dnf h₂).symm)

end MatchExprEquiv

/-- Soundness and completeness of the equational theory of match expressions with respect to
the binary-string model (Section 2.2, `main.tex:325-334`). -/
theorem matchExpr_sound_and_complete {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
    (hw : e₁.width = e₂.width) :
    MatchExprEquiv e₁ e₂ ↔ e₁.eval = e₂.eval :=
  ⟨MatchExprEquiv.sound, MatchExprEquiv.complete h₁ h₂ hw⟩

/-- Symmetric-difference witness characterization for inequivalence of match expressions
(co-NP decision procedure, Section 2.2, `main.tex:335-338`). -/
theorem matchExpr_not_equiv_iff_symmDiff {e₁ e₂ : MatchExpr} (h₁ : e₁.WellFormed)
    (h₂ : e₂.WellFormed) (hw : e₁.width = e₂.width) :
    ¬ MatchExprEquiv e₁ e₂ ↔
      ∃ w : List Bool, w.length = e₁.width ∧ (w ∈ e₁.eval ↔ w ∉ e₂.eval) := by
  rw [matchExpr_sound_and_complete h₁ h₂ hw]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext w
    by_cases hl : w.length = e₁.width
    · have h := hall w hl
      tauto
    · constructor
      · intro hw₁; exact absurd (MatchExpr.length_eq_of_mem_eval h₁ hw₁) hl
      · intro hw₂; exact absurd ((MatchExpr.length_eq_of_mem_eval h₂ hw₂).trans hw.symm) hl
  · rintro ⟨w, _, hdiff⟩ heq
    rw [heq] at hdiff
    exact hdiff.mp (by tauto) (by tauto)

/-! ### Boolean Algebra Structure on Width-`n` Match Expressions Modulo Equivalence -/

/-- Well-formed match expressions of fixed width `n` (`E_n`). -/
@[ext] structure MatchExprW (n : ℕ) where
  /-- Underlying match expression. -/
  expr : MatchExpr
  /-- Well-formedness certificate. -/
  wf : expr.WellFormed
  /-- Width certificate `expr.width = n`. -/
  width_eq : expr.width = n

/-- Setoid of provable match-expression equivalence on `E_n`. -/
@[expose] def matchExprSetoid (n : ℕ) : Setoid (MatchExprW n) where
  r a b := MatchExprEquiv a.expr b.expr
  iseqv := ⟨fun a => MatchExprEquiv.refl a.wf, MatchExprEquiv.symm, MatchExprEquiv.trans⟩

/-- Quotient `E_n / ≡` of width-`n` match expressions modulo `MatchExprEquiv`. -/
abbrev MatchExprQuot (n : ℕ) : Type := Quotient (matchExprSetoid n)

/-- Semantic evaluation on `MatchExprQuot n` into `Set (Fin n → Bool)`. -/
def MatchExprQuot.evalFin {n : ℕ} : MatchExprQuot n → Set (Fin n → Bool) :=
  Quotient.lift (fun a => a.expr.evalFin n) (fun _ _ h => by
    ext π
    simp [MatchExpr.mem_evalFin, MatchExprEquiv.sound h])

@[simp] theorem MatchExprQuot.evalFin_mk {n : ℕ} (a : MatchExprW n) :
    MatchExprQuot.evalFin (⟦a⟧ : MatchExprQuot n) = a.expr.evalFin n := by rfl

/-- Semantic evaluation on `MatchExprQuot n` is injective (by completeness). -/
theorem MatchExprQuot.evalFin_injective (n : ℕ) :
    Function.Injective (MatchExprQuot.evalFin (n := n)) := by
  intro x y h
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  apply Quotient.sound
  refine MatchExprEquiv.complete a.wf b.wf (a.width_eq.trans b.width_eq.symm) ?_
  ext w
  by_cases hlen : w.length = n
  · let π : Fin n → Bool := fun i => w[i.val]'(by omega)
    have hof : List.ofFn π = w := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp [π]
    have hmem : π ∈ a.expr.evalFin n ↔ π ∈ b.expr.evalFin n := by
      simpa [MatchExprQuot.evalFin] using congrFun (congrArg Set.Mem h) π
    simpa [MatchExpr.mem_evalFin, hof] using hmem
  · constructor
    · intro ha; exact absurd ((MatchExpr.length_eq_of_mem_eval a.wf ha).trans a.width_eq) hlen
    · intro hb; exact absurd ((MatchExpr.length_eq_of_mem_eval b.wf hb).trans b.width_eq) hlen

/-- `(E_n / ≡, +, ⊓, ¯, ⊥, ⊤_n)` is a Boolean algebra (Section 2.2, `main.tex:228-230`). -/
instance instBooleanAlgebraMatchExprQuot (n : ℕ) : BooleanAlgebra (MatchExprQuot n) := by
  let supOp : MatchExprQuot n → MatchExprQuot n → MatchExprQuot n :=
    Quotient.lift₂ (fun a b => ⟦⟨.add a.expr b.expr, ⟨a.wf, b.wf, a.width_eq.trans b.width_eq.symm⟩,
      a.width_eq⟩⟧) (fun a b _ _ h₁ h₂ => Quotient.sound
        (MatchExprEquiv.add_congr (a.width_eq.trans b.width_eq.symm) h₁ h₂))
  let infOp : MatchExprQuot n → MatchExprQuot n → MatchExprQuot n :=
    Quotient.lift₂ (fun a b => ⟦⟨.inter a.expr b.expr,
      ⟨a.wf, b.wf, a.width_eq.trans b.width_eq.symm⟩, a.width_eq⟩⟧)
      (fun a b _ _ h₁ h₂ => Quotient.sound
        (MatchExprEquiv.inter_congr (a.width_eq.trans b.width_eq.symm) h₁ h₂))
  let complOp : MatchExprQuot n → MatchExprQuot n :=
    Quotient.lift (fun a => ⟦⟨.compl a.expr, a.wf, a.width_eq⟩⟧)
      (fun _ _ h => Quotient.sound (MatchExprEquiv.compl_congr h))
  let botEl : MatchExprQuot n := ⟦⟨.bot n, trivial, rfl⟩⟧
  let topEl : MatchExprQuot n := ⟦⟨.top n, MatchExpr.wellFormed_top n, MatchExpr.width_top n⟩⟧
  let sdiffOp : MatchExprQuot n → MatchExprQuot n → MatchExprQuot n :=
    fun x y => infOp x (complOp y)
  let himpOp : MatchExprQuot n → MatchExprQuot n → MatchExprQuot n :=
    fun x y => supOp (complOp x) y
  let leRel : MatchExprQuot n → MatchExprQuot n → Prop := fun x y => x.evalFin ⊆ y.evalFin
  let ltRel : MatchExprQuot n → MatchExprQuot n → Prop := fun x y => x.evalFin ⊂ y.evalFin
  exact @Function.Injective.booleanAlgebra (MatchExprQuot n) (Set (Fin n → Bool))
    ⟨supOp⟩ ⟨infOp⟩ ⟨leRel⟩ ⟨ltRel⟩ ⟨topEl⟩ ⟨botEl⟩ ⟨complOp⟩ ⟨sdiffOp⟩ ⟨himpOp⟩ _
    MatchExprQuot.evalFin (MatchExprQuot.evalFin_injective n)
    (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
    (fun x y => by
      induction x using Quotient.inductionOn; induction y using Quotient.inductionOn; rfl)
    (fun x y => by
      induction x using Quotient.inductionOn; induction y using Quotient.inductionOn; rfl)
    (by
      ext π
      change π ∈ (MatchExpr.top n).evalFin n ↔ π ∈ (Set.univ : Set (Fin n → Bool))
      simp)
    (by
      ext π
      change π ∈ (MatchExpr.bot n).evalFin n ↔ π ∈ (∅ : Set (Fin n → Bool))
      simp)
    (fun x => by
      induction x using Quotient.inductionOn with | h a =>
      ext π
      change π ∈ a.expr.compl.evalFin n ↔ π ∉ a.expr.evalFin n
      simp [MatchExpr.mem_evalFin, a.width_eq])
    (fun x y => by
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      ext π
      change π ∈ (a.expr.inter b.expr.compl).evalFin n ↔
        π ∈ a.expr.evalFin n ∧ π ∉ b.expr.evalFin n
      simp [MatchExpr.mem_evalFin, b.width_eq])
    (fun x y => by
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      ext π
      rw [himp_eq]
      change π ∈ (a.expr.compl.add b.expr).evalFin n ↔
        π ∈ b.expr.evalFin n ∪ (a.expr.evalFin n)ᶜ
      simp only [MatchExpr.mem_evalFin, MatchExpr.eval_add, MatchExpr.eval_compl, Set.mem_ofPred_eq,
        Set.mem_union, Set.mem_sdiff, List.length_ofFn, a.width_eq, true_and, Set.mem_compl_iff]
      tauto)

/-! ### Example 2 (`main.tex:298-324`) -/

/-- Helper expression matching width-`2n` strings where bits `i` and `n + i` are `b₁` and `b₂`. -/
@[expose] def twoBitMatch (n i : ℕ) (b₁ b₂ : Bool) : MatchExpr :=
  .concat (.concat (.concat (.concat (.top i) (.bit b₁)) (.top (n - 1))) (.bit b₂))
    (.top (n - 1 - i))

/-- First `O(n)`-size expression from Example 2 (`main.tex:302`) for `{ b ++ b | b ∈ 2^n }`. -/
@[expose] def dupWordExprInter (n : ℕ) : MatchExpr :=
  MatchExpr.interList (2 * n)
    ((List.range n).map fun i =>
      .add (twoBitMatch n i false false) (twoBitMatch n i true true))

/-- Second `O(n)`-size expression from Example 2 (`main.tex:309`) for `{ b ++ b | b ∈ 2^n }`. -/
@[expose] def dupWordExprCompl (n : ℕ) : MatchExpr :=
  .compl (MatchExpr.sumList (2 * n)
    ((List.range n).map fun i =>
      .add (twoBitMatch n i true false) (twoBitMatch n i false true)))

private theorem mem_eval_twoBitMatch {n i : ℕ} (hi : i < n) (b₁ b₂ : Bool) (w : List Bool) :
    w ∈ (twoBitMatch n i b₁ b₂).eval ↔
      ∃ hlen : w.length = 2 * n, w[i]'(by omega) = b₁ ∧ w[n + i]'(by omega) = b₂ := by
  simp only [twoBitMatch, MatchExpr.eval_concat, MatchExpr.eval_bit, MatchExpr.eval_top,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, w₅, ⟨_, _, ⟨_, w₃, ⟨w₁, _, h₁, rfl, rfl⟩, h₃, rfl⟩, rfl, rfl⟩, h₅, rfl⟩
    have hlen : ((((w₁ ++ [b₁]) ++ w₃) ++ [b₂]) ++ w₅).length = 2 * n := by
      simp only [List.length_append, List.length_singleton, h₁, h₃, h₅]
      omega
    refine ⟨hlen, ?_, ?_⟩
    · rw [List.getElem_append_left (by simp [h₁, h₃])]
      rw [List.getElem_append_left (by simp [h₁, h₃])]
      rw [List.getElem_append_left (by simp [h₁])]
      rw [List.getElem_append_right (by omega)]
      simp [h₁]
    · rw [List.getElem_append_left (by simp [h₁, h₃]; omega)]
      rw [List.getElem_append_right (by simp [h₁, h₃]; omega)]
      simp [h₁, h₃]
  · rintro ⟨hlen, hg₁, hg₂⟩
    let w₁ := w.take i
    let w₃ := (w.drop (i + 1)).take (n - 1)
    let w₅ := w.drop (n + i + 1)
    refine ⟨(((w₁ ++ [b₁]) ++ w₃) ++ [b₂]), w₅,
      ⟨((w₁ ++ [b₁]) ++ w₃), [b₂],
        ⟨w₁ ++ [b₁], w₃, ⟨w₁, [b₁], by simp [w₁, hlen]; omega, rfl, rfl⟩,
          by simp [w₃, hlen]; omega, rfl⟩, rfl, rfl⟩,
      by simp [w₅, hlen]; omega, ?_⟩
    apply List.ext_getElem
    · simp only [w₁, w₃, w₅, List.length_append, List.length_singleton, List.length_take,
        List.length_drop, hlen]
      omega
    · intro k hk₁ hk₂
      have hlw₁ : w₁.length = i := by simp [w₁, hlen]; omega
      have hlw₃ : w₃.length = n - 1 := by simp [w₃, hlen]; omega
      by_cases h4 : k < n + i + 1
      · rw [List.getElem_append_left (by simp [hlw₁, hlw₃]; omega)]
        by_cases h3 : k < n + i
        · rw [List.getElem_append_left (by simp [hlw₁, hlw₃]; omega)]
          by_cases h2 : k < i + 1
          · rw [List.getElem_append_left (by simp [hlw₁]; omega)]
            by_cases h1 : k < i
            · rw [List.getElem_append_left (by omega)]; simp [w₁]
            · have hk : k = i := by omega
              subst hk
              rw [List.getElem_append_right (by omega)]
              simp [hlw₁, hg₁]
          · rw [List.getElem_append_right (by simp [hlw₁]; omega)]
            simp only [w₃, List.getElem_take, List.getElem_drop, List.length_append,
              List.length_singleton, hlw₁]
            congr 1; omega
        · have hk : k = n + i := by omega
          subst hk
          rw [List.getElem_append_right (by simp [hlw₁, hlw₃]; omega)]
          simp [hg₂]
      · rw [List.getElem_append_right (by simp [hlw₁, hlw₃]; omega)]
        simp only [w₅, List.getElem_drop, List.length_append, List.length_singleton, hlw₁, hlw₃]
        congr 1; omega

/-- Example 2 (`main.tex:298-324`): both `O(n)`-size expressions capture `{ b ++ b | b ∈ 2^n }`
and are axiomatically equivalent. -/
theorem example_dupWord_eval (n : ℕ) :
    (dupWordExprInter n).eval = { w : List Bool | ∃ b : List Bool, b.length = n ∧ w = b ++ b } ∧
    (dupWordExprCompl n).eval = { w : List Bool | ∃ b : List Bool, b.length = n ∧ w = b ++ b } ∧
    MatchExprEquiv (dupWordExprInter n) (dupWordExprCompl n) := by
  have hwf_two : ∀ i < n, ∀ b₁ b₂, (twoBitMatch n i b₁ b₂).WellFormed ∧
      (twoBitMatch n i b₁ b₂).width = 2 * n := by
    intro i hi b₁ b₂
    refine ⟨⟨⟨⟨⟨MatchExpr.wellFormed_top _, trivial⟩, MatchExpr.wellFormed_top _⟩, trivial⟩,
      MatchExpr.wellFormed_top _⟩, ?_⟩
    simp only [twoBitMatch, MatchExpr.width_concat, MatchExpr.width_bit, MatchExpr.width_top]
    omega
  have h1 : (dupWordExprInter n).eval =
      { w : List Bool | ∃ b : List Bool, b.length = n ∧ w = b ++ b } := by
    ext w
    simp only [dupWordExprInter, MatchExpr.mem_eval_interList, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MatchExpr.eval_add, Set.mem_union,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hlen, hall⟩
      refine ⟨w.take n, by simp [hlen]; omega, ?_⟩
      apply List.ext_getElem (by simp [hlen]; omega)
      intro k hk₁ hk₂
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by simp [hlen]; omega)]
        simp
      · rw [List.getElem_append_right (by simp [hlen]; omega)]
        have hi : k - n < n := by omega
        have hpair := hall (k - n) hi
        rcases hpair with hff | htt
        · obtain ⟨_, hg₁, hg₂⟩ := (mem_eval_twoBitMatch hi false false w).mp hff
          simp only [List.length_take, hlen, min_eq_left (by omega : n ≤ 2 * n), List.getElem_take]
          rw [hg₁, ← hg₂]; congr 1; omega
        · obtain ⟨_, hg₁, hg₂⟩ := (mem_eval_twoBitMatch hi true true w).mp htt
          simp only [List.length_take, hlen, min_eq_left (by omega : n ≤ 2 * n), List.getElem_take]
          rw [hg₁, ← hg₂]; congr 1; omega
    · rintro ⟨b, hbl, rfl⟩
      refine ⟨by simp [hbl]; omega, fun i hi => ?_⟩
      cases hb : b[i]'(by omega)
      · left
        refine (mem_eval_twoBitMatch hi false false (b ++ b)).mpr ⟨by simp [hbl]; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact hb
        · rw [List.getElem_append_right (by omega)]; simpa [hbl] using hb
      · right
        refine (mem_eval_twoBitMatch hi true true (b ++ b)).mpr ⟨by simp [hbl]; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact hb
        · rw [List.getElem_append_right (by omega)]; simpa [hbl] using hb
  have hwf_inter : (dupWordExprInter n).WellFormed := by
    refine MatchExpr.wellFormed_interList (2 * n) _ (fun e he => ?_) (fun e he => ?_)
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi
      exact ⟨(hwf_two i hi' false false).1, (hwf_two i hi' true true).1,
        (hwf_two i hi' false false).2.trans (hwf_two i hi' true true).2.symm⟩
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      exact (hwf_two i (List.mem_range.mp hi) false false).2
  have hw_inter : (dupWordExprInter n).width = 2 * n := by
    refine MatchExpr.width_interList (2 * n) _ (fun e he => ?_)
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    exact (hwf_two i (List.mem_range.mp hi) false false).2
  have hwf_compl : (dupWordExprCompl n).WellFormed := by
    refine MatchExpr.wellFormed_sumList (2 * n) _ (fun e he => ?_) (fun e he => ?_)
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi
      exact ⟨(hwf_two i hi' true false).1, (hwf_two i hi' false true).1,
        (hwf_two i hi' true false).2.trans (hwf_two i hi' false true).2.symm⟩
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      exact (hwf_two i (List.mem_range.mp hi) true false).2
  have hw_sum : (MatchExpr.sumList (2 * n)
      ((List.range n).map fun i =>
        MatchExpr.add (twoBitMatch n i true false) (twoBitMatch n i false true))).width =
      2 * n := by
    refine MatchExpr.width_sumList (2 * n) _ (fun e he => ?_)
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    exact (hwf_two i (List.mem_range.mp hi) true false).2
  have hw_compl : (dupWordExprCompl n).width = 2 * n := hw_sum
  have h2 : (dupWordExprCompl n).eval = (dupWordExprInter n).eval := by
    ext w
    simp only [dupWordExprCompl, dupWordExprInter, MatchExpr.eval_compl, hw_sum,
      MatchExpr.mem_eval_sumList, MatchExpr.mem_eval_interList, Set.mem_sdiff, Set.mem_ofPred_eq,
      List.mem_map, List.mem_range, not_exists, not_and]
    constructor
    · rintro ⟨hlen, hnot⟩
      refine ⟨hlen, ?_⟩
      rintro e ⟨i, hi, rfl⟩
      have hni := hnot _ ⟨i, hi, rfl⟩
      simp only [MatchExpr.eval_add, Set.mem_union, not_or] at hni ⊢
      cases hbi : w[i]'(by omega) <;> cases hbni : w[n + i]'(by omega)
      · exact Or.inl ((mem_eval_twoBitMatch hi false false w).mpr ⟨hlen, hbi, hbni⟩)
      · exact absurd ((mem_eval_twoBitMatch hi false true w).mpr ⟨hlen, hbi, hbni⟩) hni.2
      · exact absurd ((mem_eval_twoBitMatch hi true false w).mpr ⟨hlen, hbi, hbni⟩) hni.1
      · exact Or.inr ((mem_eval_twoBitMatch hi true true w).mpr ⟨hlen, hbi, hbni⟩)
    · rintro ⟨hlen, hall⟩
      refine ⟨hlen, ?_⟩
      rintro e ⟨i, hi, rfl⟩ hbad
      have hgood := hall _ ⟨i, hi, rfl⟩
      simp only [MatchExpr.eval_add, Set.mem_union] at hbad hgood
      rcases hgood with hg | hg <;> rcases hbad with hb | hb
      · have h1 := (mem_eval_twoBitMatch hi false false w).mp hg
        have h2 := (mem_eval_twoBitMatch hi true false w).mp hb
        exact Bool.noConfusion (h1.2.1.symm.trans h2.2.1)
      · have h1 := (mem_eval_twoBitMatch hi false false w).mp hg
        have h2 := (mem_eval_twoBitMatch hi false true w).mp hb
        exact Bool.noConfusion (h1.2.2.symm.trans h2.2.2)
      · have h1 := (mem_eval_twoBitMatch hi true true w).mp hg
        have h2 := (mem_eval_twoBitMatch hi true false w).mp hb
        exact Bool.noConfusion (h1.2.2.symm.trans h2.2.2)
      · have h1 := (mem_eval_twoBitMatch hi true true w).mp hg
        have h2 := (mem_eval_twoBitMatch hi false true w).mp hb
        exact Bool.noConfusion (h1.2.1.symm.trans h2.2.1)
  exact ⟨h1, h2.trans h1, MatchExprEquiv.complete hwf_inter hwf_compl (hw_inter.trans hw_compl.symm)
    h2.symm⟩

end Papers.arxiv_2102_07374
