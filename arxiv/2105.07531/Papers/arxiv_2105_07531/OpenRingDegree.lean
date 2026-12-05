module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.AlgebraicProofInterface

/-!
# Bound Ring-Variable Degree and Pure-Index Ring Opening (§6.2 of `arXiv:2105.07531`)

This module defines syntactic bound-ring-variable degrees (`RingTerm.bvarDeg`,
`Formula.bvarDeg`) and proves pure-index scalar-multiple translation invariance under
`Formula.openRing`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


open MvPolynomial

/-! ### 1. Bound Ring-Variable Degree & Single-Target BVar Tracking -/

/-- Syntactic degree bound of a `RingTerm` with respect to bound ring de Bruijn index `k`. -/
@[expose] def RingTerm.bvarDeg {R : Type*} (k : ℕ) : RingTerm R → ℕ
  | .fvar _ | .oracle _ | .app _ _ _ => 0
  | .bvar j => if j = k then 1 else 0
  | .add t₁ t₂ => max (t₁.bvarDeg k) (t₂.bvarDeg k)
  | .neg t => t.bvarDeg k
  | .mul t₁ t₂ => t₁.bvarDeg k + t₂.bvarDeg k
  | .bigSum _ _ body => body.bvarDeg k

/-- Syntactic degree bound of an `IsIndPC` `Formula` with respect to bound ring index `k`. -/
@[expose] def Formula.bvarDeg {R : Type*} (k : ℕ) : Formula R → ℕ
  | .eqInd _ _ | .not _ | .existsInd _ _ | .existsRing _ _ => 0
  | .eqRing t₁ t₂ => max (t₁.bvarDeg k) (t₂.bvarDeg k)
  | .or φ ψ => φ.bvarDeg k + ψ.bvarDeg k
  | .and φ ψ => max (φ.bvarDeg k) (ψ.bvarDeg k)
  | .forallInd _ body => body.bvarDeg k
  | .forallRing _ body => body.bvarDeg (k + 1)

theorem RingTerm.bvarDeg_fvar {R : Type*} (k y : ℕ) :
    (RingTerm.fvar (R := R) y).bvarDeg k = 0 := rfl

theorem RingTerm.bvarDeg_bvar {R : Type*} (k j : ℕ) :
    (RingTerm.bvar (R := R) j).bvarDeg k = if j = k then 1 else 0 := rfl

theorem RingTerm.bvarDeg_oracle {R : Type*} (k : ℕ) (s : IndTerm) :
    (RingTerm.oracle (R := R) s).bvarDeg k = 0 := rfl

theorem RingTerm.bvarDeg_app {R : Type*} (k a : ℕ) (f : (Fin a → ℕ) → R)
    (args : Fin a → IndTerm) : (RingTerm.app a f args).bvarDeg k = 0 := rfl

theorem RingTerm.bvarDeg_add {R : Type*} (k : ℕ) (t₁ t₂ : RingTerm R) :
    (t₁.add t₂).bvarDeg k = max (t₁.bvarDeg k) (t₂.bvarDeg k) := rfl

theorem RingTerm.bvarDeg_neg {R : Type*} (k : ℕ) (t : RingTerm R) :
    t.neg.bvarDeg k = t.bvarDeg k := rfl

theorem RingTerm.bvarDeg_mul {R : Type*} (k : ℕ) (t₁ t₂ : RingTerm R) :
    (t₁.mul t₂).bvarDeg k = t₁.bvarDeg k + t₂.bvarDeg k := rfl

theorem RingTerm.bvarDeg_bigSum {R : Type*} (k v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    (RingTerm.bigSum v bd body).bvarDeg k = body.bvarDeg k := rfl

theorem Formula.bvarDeg_eqRing {R : Type*} (k : ℕ) (t₁ t₂ : RingTerm R) :
    (Formula.eqRing t₁ t₂).bvarDeg k = max (t₁.bvarDeg k) (t₂.bvarDeg k) := rfl

/-- `RingTerm` local-closure predicate allowing bound ring indices below `dr` PLUS a single target
bound ring index `k + dr`. -/
@[expose] def RingTerm.IsLCOnlyRingBVar {R : Type*} (di dr k : ℕ) : RingTerm R → Prop
  | .fvar _ => True
  | .bvar j => j < dr ∨ j = k + dr
  | .oracle s => s.IsLCAt di
  | .app _ _ args => ∀ j, (args j).IsLCAt di
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.IsLCOnlyRingBVar di dr k ∧ t₂.IsLCOnlyRingBVar di dr k
  | .neg t => t.IsLCOnlyRingBVar di dr k
  | .bigSum _ bound body => bound.IsLCAt di ∧ body.IsLCOnlyRingBVar (di + 1) dr k

/-- `Formula` local-closure predicate allowing bound ring indices below `dr` PLUS `k + dr`. -/
@[expose] def Formula.IsLCOnlyRingBVar {R : Type*} (di dr k : ℕ) : Formula R → Prop
  | .eqInd s₁ s₂ => s₁.IsLCAt di ∧ s₂.IsLCAt di
  | .eqRing t₁ t₂ => t₁.IsLCOnlyRingBVar di dr k ∧ t₂.IsLCOnlyRingBVar di dr k
  | .not φ => φ.IsLCOnlyRingBVar di dr k
  | .or φ ψ | .and φ ψ => φ.IsLCOnlyRingBVar di dr k ∧ ψ.IsLCOnlyRingBVar di dr k
  | .forallInd _ body | .existsInd _ body => body.IsLCOnlyRingBVar (di + 1) dr k
  | .forallRing _ body | .existsRing _ body => body.IsLCOnlyRingBVar di (dr + 1) k

theorem Formula.isLCOnlyRingBVar_of_isLCAt_one {R : Type*} {φ : Formula R}
    (h : φ.IsLCAt 0 1) : φ.IsLCOnlyRingBVar 0 0 0 := by
  have hrt : ∀ (di dr : ℕ) (t : RingTerm R), t.IsLCAt di (dr + 1) →
      t.IsLCOnlyRingBVar di dr 0 := by
    intro di dr t ht
    induction t generalizing di with
    | fvar _ | oracle _ | app _ _ _ => exact ht
    | bvar j => simp only [RingTerm.isLCAt_bvar, RingTerm.IsLCOnlyRingBVar] at ht ⊢; omega
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ di ht.1, ih₂ di ht.2⟩
    | neg _ ih => exact ih di ht
    | bigSum _ _ _ ih => exact ⟨ht.1, ih (di + 1) ht.2⟩
  have hf : ∀ (di dr : ℕ) (ψ : Formula R), ψ.IsLCAt di (dr + 1) →
      ψ.IsLCOnlyRingBVar di dr 0 := by
    intro di dr ψ hψ
    induction ψ generalizing di dr with
    | eqInd _ _ => exact hψ
    | eqRing t₁ t₂ => exact ⟨hrt di dr t₁ hψ.1, hrt di dr t₂ hψ.2⟩
    | not _ ih => exact ih di dr hψ
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ di dr hψ.1, ih₂ di dr hψ.2⟩
    | forallInd _ _ ih | existsInd _ _ ih => exact ih (di + 1) dr hψ
    | forallRing _ _ ih | existsRing _ _ ih => exact ih di (dr + 1) hψ
  exact hf 0 0 φ h

private theorem Formula.openRing_isLC_of_onlyRingBVar {R : Type*} {φ : Formula R} {k : ℕ}
    (h : φ.IsLCOnlyRingBVar 0 0 k) {r : RingTerm R} (hr : r.IsLC) :
    (φ.openRing k r).IsLC := by
  have hr_lift : ∀ (di dr : ℕ) (w : RingTerm R), w.IsLC → w.IsLCAt di dr := by
    intro di dr w hw
    have hgen : ∀ (d₀ d₁ : ℕ) (u : RingTerm R), u.IsLCAt d₀ 0 → d₀ ≤ d₁ → u.IsLCAt d₁ dr := by
      intro d₀ d₁ u hu hle
      induction u generalizing d₀ d₁ with
      | fvar _ => trivial
      | bvar j => exact False.elim (Nat.not_lt_zero j hu)
      | oracle s =>
        have hs : ∀ {a b : ℕ} {x : IndTerm}, x.IsLCAt a → a ≤ b → x.IsLCAt b := by
          intro a b x hx hab; induction x with
          | fvar _ => trivial
          | bvar j => exact lt_of_lt_of_le hx hab
          | app _ _ _ ihx => intro j; exact ihx j (hx j)
        exact hs hu hle
      | app _ _ args =>
        have hs : ∀ {a b : ℕ} {x : IndTerm}, x.IsLCAt a → a ≤ b → x.IsLCAt b := by
          intro a b x hx hxab; induction x with
          | fvar _ => trivial
          | bvar j => exact lt_of_lt_of_le hx hxab
          | app _ _ _ ihx => intro j; exact ihx j (hx j)
        exact fun j ↦ hs (hu j) hle
      | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ d₀ d₁ hu.1 hle, ih₂ d₀ d₁ hu.2 hle⟩
      | neg _ ih => exact ih d₀ d₁ hu hle
      | bigSum _ bound _ ih =>
        have hs : ∀ {a b : ℕ} {x : IndTerm}, x.IsLCAt a → a ≤ b → x.IsLCAt b := by
          intro a b x hx hxab; induction x with
          | fvar _ => trivial
          | bvar j => exact lt_of_lt_of_le hx hxab
          | app _ _ _ ihx => intro j; exact ihx j (hx j)
        exact ⟨hs hu.1 hle, ih (d₀ + 1) (d₁ + 1) hu.2 (by omega)⟩
    exact hgen 0 di w hw (Nat.zero_le di)
  have hrt : ∀ (di dr : ℕ) (t : RingTerm R), t.IsLCOnlyRingBVar di dr k →
      (t.openRing (k + dr) r).IsLCAt di dr := by
    intro di dr t ht
    induction t generalizing di with
    | fvar _ | oracle _ | app _ _ _ => exact ht
    | bvar j =>
      rcases ht with hj | rfl
      · rw [RingTerm.openRing_bvar, ite_eq_right (by omega)]; exact hj
      · rw [RingTerm.openRing_bvar, ite_eq_left rfl]; exact hr_lift di dr r hr
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ di ht.1, ih₂ di ht.2⟩
    | neg _ ih => exact ih di ht
    | bigSum _ _ _ ih => exact ⟨ht.1, ih (di + 1) ht.2⟩
  have hf : ∀ (di dr : ℕ) (ψ : Formula R), ψ.IsLCOnlyRingBVar di dr k →
      (ψ.openRing (k + dr) r).IsLCAt di dr := by
    intro di dr ψ hψ
    induction ψ generalizing di dr with
    | eqInd _ _ => exact hψ
    | eqRing t₁ t₂ => exact ⟨hrt di dr t₁ hψ.1, hrt di dr t₂ hψ.2⟩
    | not _ ih => exact ih di dr hψ
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ di dr hψ.1, ih₂ di dr hψ.2⟩
    | forallInd _ _ ih | existsInd _ _ ih => exact ih (di + 1) dr hψ
    | forallRing _ _ ih | existsRing _ _ ih =>
      simpa [Formula.openRing_eqInd, Formula.openRing_eqRing, Formula.openRing_not,
        Formula.openRing_or, Formula.openRing_and, Formula.openRing_forallInd,
        Formula.openRing_existsInd, Formula.openRing_forallRing, Formula.openRing_existsRing,
        Formula.isLCAt_eqInd, Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or,
        Formula.isLCAt_and, Formula.isLCAt_forallInd, Formula.isLCAt_existsInd,
        Formula.isLCAt_forallRing, Formula.isLCAt_existsRing,
        Nat.add_assoc] using ih di (dr + 1) hψ
  simpa using hf 0 0 φ h

theorem Formula.openInd_onlyRingBVar {R : Type*} {φ : Formula R} {k : ℕ}
    (h : φ.IsLCOnlyRingBVar 1 0 k) (i₀ : ℕ) :
    (φ.openInd 0 (.fvar i₀)).IsLCOnlyRingBVar 0 0 k := by
  have hs : ∀ (di : ℕ) (s : IndTerm), s.IsLCAt (di + 1) → (s.openInd di (.fvar i₀)).IsLCAt di := by
    intro di s hs_lc; induction s with
    | fvar _ => trivial
    | bvar j =>
      by_cases hj : j = di
      · subst hj; simp only [IndTerm.openInd_bvar, ↓reduceIte]; trivial
      · simp only [IndTerm.openInd_bvar, hj, ↓reduceIte, IndTerm.isLCAt_bvar] at hs_lc ⊢; omega
    | app _ _ _ ihs => intro j; exact ihs j (hs_lc j)
  have hrt : ∀ (di dr : ℕ) (t : RingTerm R), t.IsLCOnlyRingBVar (di + 1) dr k →
      (t.openInd di (.fvar i₀)).IsLCOnlyRingBVar di dr k := by
    intro di dr t ht
    induction t generalizing di with
    | fvar _ | bvar _ => exact ht
    | oracle s => exact hs di s ht
    | app _ _ args => intro j; exact hs di (args j) (ht j)
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ di ht.1, ih₂ di ht.2⟩
    | neg _ ih => exact ih di ht
    | bigSum _ bound _ ih => exact ⟨hs di bound ht.1, ih (di + 1) ht.2⟩
  have hf : ∀ (di dr : ℕ) (ψ : Formula R), ψ.IsLCOnlyRingBVar (di + 1) dr k →
      (ψ.openInd di (.fvar i₀)).IsLCOnlyRingBVar di dr k := by
    intro di dr ψ hψ
    induction ψ generalizing di dr with
    | eqInd s₁ s₂ => exact ⟨hs di s₁ hψ.1, hs di s₂ hψ.2⟩
    | eqRing t₁ t₂ => exact ⟨hrt di dr t₁ hψ.1, hrt di dr t₂ hψ.2⟩
    | not _ ih => exact ih di dr hψ
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ di dr hψ.1, ih₂ di dr hψ.2⟩
    | forallInd _ _ ih | existsInd _ _ ih => exact ih (di + 1) dr hψ
    | forallRing _ _ ih | existsRing _ _ ih => exact ih di (dr + 1) hψ
  exact hf 0 0 φ h

theorem Formula.openRing_zero_onlyRingBVar {R : Type*} {φ : Formula R} {k : ℕ}
    (h : φ.IsLCOnlyRingBVar 0 1 k) (z₀ : ℕ) :
    (φ.openRing 0 (.fvar z₀)).IsLCOnlyRingBVar 0 0 (k + 1) := by
  have hrt : ∀ (di dr : ℕ) (t : RingTerm R), t.IsLCOnlyRingBVar di (dr + 1) k →
      (t.openRing dr (.fvar z₀)).IsLCOnlyRingBVar di dr (k + 1) := by
    intro di dr t ht
    induction t generalizing di with
    | fvar _ | oracle _ | app _ _ _ => exact ht
    | bvar j =>
      by_cases hj : j = dr
      · subst hj; simp only [RingTerm.openRing_bvar, ↓reduceIte]; trivial
      · simp only [RingTerm.openRing_bvar, hj, ↓reduceIte, RingTerm.IsLCOnlyRingBVar] at ht ⊢
        omega
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ di ht.1, ih₂ di ht.2⟩
    | neg _ ih => exact ih di ht
    | bigSum _ _ _ ih => exact ⟨ht.1, ih (di + 1) ht.2⟩
  have hf : ∀ (di dr : ℕ) (ψ : Formula R), ψ.IsLCOnlyRingBVar di (dr + 1) k →
      (ψ.openRing dr (.fvar z₀)).IsLCOnlyRingBVar di dr (k + 1) := by
    intro di dr ψ hψ
    induction ψ generalizing di dr with
    | eqInd _ _ => exact hψ
    | eqRing t₁ t₂ => exact ⟨hrt di dr t₁ hψ.1, hrt di dr t₂ hψ.2⟩
    | not _ ih => exact ih di dr hψ
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ di dr hψ.1, ih₂ di dr hψ.2⟩
    | forallInd _ _ ih | existsInd _ _ ih => exact ih (di + 1) dr hψ
    | forallRing _ _ ih | existsRing _ _ ih => exact ih di (dr + 1) hψ
  exact hf 0 0 φ h

theorem RingTerm.bvarDeg_openInd {R : Type*} (t : RingTerm R) (ki kr : ℕ) (u : IndTerm) :
    (t.openInd ki u).bvarDeg kr = t.bvarDeg kr := by
  induction t generalizing ki with
  | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ => simp [RingTerm.openInd_add, RingTerm.bvarDeg, ih₁ ki, ih₂ ki]
  | neg _ ih => exact ih ki
  | mul _ _ ih₁ ih₂ => simp [RingTerm.openInd_mul, RingTerm.bvarDeg, ih₁ ki, ih₂ ki]
  | bigSum _ _ _ ih => exact ih (ki + 1)

theorem Formula.bvarDeg_openInd {R : Type*} (φ : Formula R) (ki kr : ℕ) (u : IndTerm) :
    (φ.openInd ki u).bvarDeg kr = φ.bvarDeg kr := by
  induction φ generalizing ki kr with
  | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ => rfl
  | eqRing t₁ t₂ =>
    simp [Formula.openInd_eqRing, Formula.bvarDeg, t₁.bvarDeg_openInd, t₂.bvarDeg_openInd]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.bvarDeg, ih₁ ki kr, ih₂ ki kr]
  | forallInd _ _ ih => exact ih (ki + 1) kr
  | forallRing _ _ ih => exact ih ki (kr + 1)

theorem Formula.bvarDeg_openRing_of_ne {R : Type*} (φ : Formula R) {kr m : ℕ}
    (hne : kr ≠ m) (z : ℕ) :
    (φ.openRing kr (.fvar z)).bvarDeg m = φ.bvarDeg m := by
  have hrt : ∀ (t : RingTerm R) {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
      (t.openRing k₁ (.fvar z)).bvarDeg k₂ = t.bvarDeg k₂ := by
    intro t k₁ k₂ hk
    induction t with
    | fvar _ | oracle _ | app _ _ _ => rfl
    | bvar j =>
      by_cases hj : j = k₁
      · subst hj; simp [RingTerm.openRing_bvar, RingTerm.bvarDeg, hk]
      · simp [RingTerm.openRing_bvar, RingTerm.bvarDeg, hj]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      simp [RingTerm.openRing_add, RingTerm.openRing_mul, RingTerm.bvarDeg, ih₁, ih₂]
    | neg _ ih | bigSum _ _ _ ih => exact ih
  induction φ generalizing kr m with
  | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ => rfl
  | eqRing t₁ t₂ => simp [Formula.openRing_eqRing, Formula.bvarDeg, hrt t₁ hne, hrt t₂ hne]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, Formula.bvarDeg, ih₁ hne, ih₂ hne]
  | forallInd _ _ ih => exact ih hne
  | forallRing _ _ ih => exact ih (Nat.succ_ne_succ_iff.mpr hne)

/-! ### 4. Semantic and Translation Comparison Under `openRing k` -/

theorem evalAlgRingAt_lc_stack_irrel {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) {t : RingTerm R} (ht : t.IsLC)
    (bi : List ℕ) (br : List S) :
    evalAlgRingAt A α bi br t = evalAlgRing A α t := by
  have hs_eq : ∀ (pre : List ℕ) (s : IndTerm), s.IsLCAt pre.length →
      evalIndTermAt α.ind (pre ++ bi) s = evalIndTermAt α.ind pre s := by
    intro pre s hs
    induction s with
    | fvar _ => rfl
    | bvar j => simp [evalIndTermAt_bvar, List.getElem?_append_left hs]
    | app _ _ _ ih => simp [evalIndTermAt_app, fun j ↦ ih j (hs j)]
  have hgen : ∀ (pre : List ℕ) (w : RingTerm R), w.IsLCAt pre.length 0 →
      evalAlgRingAt A α (pre ++ bi) br w = evalAlgRingAt A α pre [] w := by
    intro pre w hw
    induction w generalizing pre with
    | fvar _ => rfl
    | bvar j => exact False.elim (Nat.not_lt_zero j hw)
    | oracle s => simp [evalAlgRingAt_oracle, hs_eq pre s hw]
    | app _ _ _ => simp [evalAlgRingAt_app, fun j ↦ hs_eq pre _ (hw j)]
    | add _ _ ih₁ ih₂ => simp [evalAlgRingAt_add, ih₁ pre hw.1, ih₂ pre hw.2]
    | neg _ ih => simp [evalAlgRingAt_neg, ih pre hw]
    | mul _ _ ih₁ ih₂ => simp [evalAlgRingAt_mul, ih₁ pre hw.1, ih₂ pre hw.2]
    | bigSum _ _ _ ih =>
      simp only [evalAlgRingAt_bigSum, hs_eq pre _ hw.1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simpa [List.cons_append] using ih (m :: pre) (by simpa using hw.2)
  simpa [evalAlgRing_eq_at_nil] using hgen [] t ht

theorem evalAlgRingAt_openRing_eq_update {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (A : ℕ → S) (α : Assignment S) {t : RingTerm R} (ht : t.IsLC)
    (bi : List ℕ) (br : List S) (k : ℕ) {w : RingTerm R} {y' : ℕ}
    (hy' : y' ∉ w.freeRingVars) :
    evalAlgRingAt A α bi br (w.openRing (k + br.length) t) =
      evalAlgRingAt A (α.updateRing y' (evalAlgRing A α t)) bi br
        (w.openRing (k + br.length) (.fvar y')) := by
  induction w generalizing bi with
  | fvar z =>
    have hne : z ≠ y' := fun h ↦ hy' (h ▸ Finset.mem_singleton_self z)
    simp [RingTerm.openRing_fvar, evalAlgRingAt_fvar, hne]
  | bvar j =>
    by_cases hj : j = k + br.length
    · subst hj
      simp [RingTerm.openRing_bvar, evalAlgRingAt_fvar,
        evalAlgRingAt_lc_stack_irrel A α ht bi br]
    · simp [RingTerm.openRing_bvar, hj, evalAlgRingAt_bvar]
  | oracle _ | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ =>
    simp [RingTerm.openRing_add, evalAlgRingAt_add,
      ih₁ bi (fun h ↦ hy' (Finset.mem_union_left _ h)),
      ih₂ bi (fun h ↦ hy' (Finset.mem_union_right _ h))]
  | neg _ ih => simp [RingTerm.openRing_neg, evalAlgRingAt_neg, ih bi hy']
  | mul _ _ ih₁ ih₂ =>
    simp [RingTerm.openRing_mul, evalAlgRingAt_mul,
      ih₁ bi (fun h ↦ hy' (Finset.mem_union_left _ h)),
      ih₂ bi (fun h ↦ hy' (Finset.mem_union_right _ h))]
  | bigSum _ _ _ ih =>
    simp only [RingTerm.openRing_bigSum, evalAlgRingAt_bigSum]
    exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi) hy'

private theorem satisfiesAlg_openRing_iff_update {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (A : ℕ → S) (α : Assignment S) {t : RingTerm R} (ht : t.IsLC)
    (k : ℕ) {χ : Formula R} {y' : ℕ} (hy' : y' ∉ χ.freeRingVars) :
    SatisfiesAlg A α (χ.openRing k t) ↔
      SatisfiesAlg A (α.updateRing y' (evalAlgRing A α t)) (χ.openRing k (.fvar y')) := by
  have hgen : ∀ (bi : List ℕ) (br : List S) (ψ : Formula R), y' ∉ ψ.freeRingVars →
      (SatisfiesAlgAt A α bi br (ψ.openRing (k + br.length) t) ↔
        SatisfiesAlgAt A (α.updateRing y' (evalAlgRing A α t)) bi br
          (ψ.openRing (k + br.length) (.fvar y'))) := by
    intro bi br ψ hψ
    induction ψ generalizing bi br with
    | eqInd _ _ => rfl
    | eqRing t₁ t₂ =>
      simp only [Formula.openRing_eqRing, satisfiesAlgAt_eqRing]
      rw [evalAlgRingAt_openRing_eq_update A α ht bi br k (fun h ↦ hψ (Finset.mem_union_left _ h)),
        evalAlgRingAt_openRing_eq_update A α ht bi br k (fun h ↦ hψ (Finset.mem_union_right _ h))]
    | not _ ih => exact not_congr (ih bi br hψ)
    | or _ _ ih₁ ih₂ =>
      exact or_congr (ih₁ bi br fun h ↦ hψ (Finset.mem_union_left _ h))
        (ih₂ bi br fun h ↦ hψ (Finset.mem_union_right _ h))
    | and _ _ ih₁ ih₂ =>
      exact and_congr (ih₁ bi br fun h ↦ hψ (Finset.mem_union_left _ h))
        (ih₂ bi br fun h ↦ hψ (Finset.mem_union_right _ h))
    | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) br hψ
    | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) br hψ
    | forallRing _ _ ih =>
      refine forall_congr' fun a ↦ ?_
      have heq_len : k + br.length + 1 = k + (a :: br).length := by simp [Nat.add_assoc]
      simpa [Formula.openRing_eqInd, Formula.openRing_eqRing, Formula.openRing_not,
        Formula.openRing_or, Formula.openRing_and, Formula.openRing_forallInd,
        Formula.openRing_existsInd, Formula.openRing_forallRing, Formula.openRing_existsRing,
        heq_len] using ih bi (a :: br) hψ
    | existsRing _ _ ih =>
      refine exists_congr fun a ↦ ?_
      have heq_len : k + br.length + 1 = k + (a :: br).length := by simp [Nat.add_assoc]
      simpa [Formula.openRing_eqInd, Formula.openRing_eqRing, Formula.openRing_not,
        Formula.openRing_or, Formula.openRing_and, Formula.openRing_forallInd,
        Formula.openRing_existsInd, Formula.openRing_forallRing, Formula.openRing_existsRing,
        heq_len] using ih bi (a :: br) hψ
  simpa [satisfiesAlg_eq_at_nil] using hgen [] [] χ hy'

private theorem transRingTerm_eq_C_of_isPureIndex {R : Type*} [CommRing R] (α : Assignment R)
    {t : RingTerm R} (hpure : t.isPureIndex = true) :
    transRingTerm α t = C (evalStdRing (fun _ ↦ 0) α t) := by
  have hgen : ∀ (bi : List ℕ) (w : RingTerm R), w.isPureIndex = true →
      transRingTermAt α bi [] w = C (evalAlgRingAt (fun _ ↦ 0) α bi [] w) := by
    intro bi w hw
    induction w generalizing bi with
    | fvar _ | bvar _ | oracle _ => simp [RingTerm.isPureIndex_fvar,
      RingTerm.isPureIndex_bvar, RingTerm.isPureIndex_oracle] at hw
    | app _ _ _ => rfl
    | add _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp only [evalAlgRingAt_add, map_add]
      exact congrArg₂ (· + ·) (ih₁ bi h₁) (ih₂ bi h₂)
    | neg _ ih =>
      simp only [evalAlgRingAt_neg, map_neg]
      exact congrArg Neg.neg (ih bi hw)
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp only [evalAlgRingAt_mul, map_mul]
      exact congrArg₂ (· * ·) (ih₁ bi h₁) (ih₂ bi h₂)
    | bigSum _ _ _ ih =>
      simp only [transRingTermAt_eq_evalAlgRingAt, evalAlgRingAt_bigSum,
        Assignment.toMvPoly_eq_mk, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi) hw
  exact hgen [] t hpure

private theorem freeRingVars_eq_empty_of_isPureIndex {R : Type*} {t : RingTerm R}
    (hpure : t.isPureIndex = true) : t.freeRingVars = ∅ := by
  induction t with
  | fvar _ | bvar _ | oracle _ => simp [RingTerm.isPureIndex_fvar, RingTerm.isPureIndex_bvar,
    RingTerm.isPureIndex_oracle] at hpure
  | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hpure
    simp [RingTerm.freeRingVars_add, RingTerm.freeRingVars_mul, ih₁ h₁, ih₂ h₂]
  | neg _ ih | bigSum _ _ _ ih => exact ih hpure

private theorem eq_C_eval_zero_of_totalDegree_eq_zero {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hp : p.totalDegree = 0) :
    p = C (MvPolynomial.eval (fun _ ↦ 0) p) := by
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp
  have hev := congrArg (MvPolynomial.eval (fun _ : σ ↦ (0 : R))) hc
  rw [eval_C] at hev
  rwa [← hev] at hc

private theorem eqDeg_openRing_fvar_eq_zero_of_isPureIndex {R : Type*} {χ : Formula R}
    {k : ℕ} {t : RingTerm R} (hp : (χ.openRing k t).isPureIndex = true) (y' : ℕ) :
    (χ.openRing k (.fvar y')).eqDeg = 0 := by
  have hrt : ∀ (m : ℕ) (w : RingTerm R), (w.openRing m t).isPureIndex = true →
      (w.openRing m (.fvar y')).mulDeg = 0 := by
    intro m w hw
    induction w with
    | fvar _ | app _ _ _ => rfl
    | bvar j => by_cases hjk : j =
      m <;> simp [RingTerm.openRing_bvar, hjk, RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar]
    | oracle _ => simp [RingTerm.openRing_oracle, RingTerm.isPureIndex_oracle] at hw
    | add _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp [RingTerm.openRing_add, RingTerm.mulDeg_add, ih₁ h₁, ih₂ h₂]
    | neg _ ih | bigSum _ _ _ ih => exact ih hw
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp [RingTerm.openRing_mul, RingTerm.mulDeg_mul, ih₁ h₁, ih₂ h₂]
  induction χ generalizing k with
  | eqInd _ _ | not _ | existsInd _ _ | existsRing _ _ => rfl
  | eqRing t₁ t₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    simp [Formula.openRing_eqRing, Formula.eqDeg_eqRing, hrt k t₁ h₁, hrt k t₂ h₂]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    simp [Formula.openRing_or, Formula.eqDeg_or, ih₁ h₁, ih₂ h₂]
  | and _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    simp [Formula.openRing_and, Formula.eqDeg_and, ih₁ h₁, ih₂ h₂]
  | forallInd _ _ ih => exact ih hp
  | forallRing _ _ _ => simp [Formula.openRing_forallRing,
    Formula.isPureIndex_forallRing] at hp

theorem openRing_comm_of_isLC {R : Type*} {t : RingTerm R} (ht : t.IsLC)
    (χ : Formula R) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (r₂ : RingTerm R) (hr₂ : r₂.IsLC) :
    (χ.openRing k₁ t).openRing k₂ r₂ = (χ.openRing k₂ r₂).openRing k₁ t := by
  have hlc_id : ∀ {q : RingTerm R} (hq : q.IsLC) (k : ℕ) (u : RingTerm R),
      q.openRing k u = q := by
    intro q hq k u
    have hgen : ∀ (di : ℕ) (w : RingTerm R), w.IsLCAt di 0 → w.openRing k u = w := by
      intro di w hw
      induction w generalizing di with
      | fvar _ | oracle _ | app _ _ _ => rfl
      | bvar j => exact False.elim (Nat.not_lt_zero j hw)
      | add _ _ ih₁ ih₂ => simp [RingTerm.openRing_add, ih₁ di hw.1, ih₂ di hw.2]
      | neg _ ih => simp [RingTerm.openRing_neg, ih di hw]
      | mul _ _ ih₁ ih₂ => simp [RingTerm.openRing_mul, ih₁ di hw.1, ih₂ di hw.2]
      | bigSum _ _ _ ih => simp [RingTerm.openRing_bigSum, ih (di + 1) hw.2]
    exact hgen 0 q hq
  have hrt : ∀ (w : RingTerm R) {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      (w.openRing m₁ t).openRing m₂ r₂ = (w.openRing m₂ r₂).openRing m₁ t := by
    intro w m₁ m₂ hm
    induction w with
    | fvar _ | oracle _ | app _ _ _ => rfl
    | bvar j =>
      by_cases hj1 : j = m₁
      · subst hj1; simp [RingTerm.openRing_bvar, hm, hlc_id ht m₂ r₂]
      · by_cases hj2 : j = m₂
        · subst hj2; simp [RingTerm.openRing_bvar, Ne.symm hm, hlc_id hr₂ m₁ t]
        · simp [RingTerm.openRing_bvar, hj1, hj2]
    | add _ _ ih₁ ih₂ => simp [RingTerm.openRing_add, ih₁, ih₂]
    | neg _ ih => simp [RingTerm.openRing_neg, ih]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.openRing_mul, ih₁, ih₂]
    | bigSum _ _ _ ih => simp [RingTerm.openRing_bigSum, ih]
  induction χ generalizing k₁ k₂ with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ => simp [Formula.openRing_eqRing, hrt t₁ hne, hrt t₂ hne]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => simp [Formula.openRing_not,
    Formula.openRing_forallInd, Formula.openRing_existsInd, ih hne]
  | or _ _ ih₁ ih₂ => simp [Formula.openRing_or, ih₁ hne, ih₂ hne]
  | and _ _ ih₁ ih₂ => simp [Formula.openRing_and, ih₁ hne, ih₂ hne]
  | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.openRing_forallRing, Formula.openRing_existsRing,
      ih (Nat.succ_ne_succ_iff.mpr hne)]

theorem openInd_comm_openRing_of_isLC {R : Type*} {t : RingTerm R} (ht : t.IsLC)
    (χ : Formula R) (ki kr : ℕ) (u : IndTerm) :
    (χ.openRing kr t).openInd ki u = (χ.openInd ki u).openRing kr t := by
  have hs_id : ∀ (di k : ℕ) (s : IndTerm), s.IsLCAt di → di ≤ k → s.openInd k u = s := by
    intro di k s hs hle
    induction s with
    | fvar _ => rfl
    | bvar j =>
      simp only [IndTerm.isLCAt_bvar] at hs
      have hne : j ≠ k := by omega
      simp [IndTerm.openInd_bvar, hne]
    | app _ _ _ ih => simp [IndTerm.openInd_app, fun j ↦ ih j (hs j)]
  have ht_id : ∀ (k : ℕ), t.openInd k u = t := by
    intro k
    have hgen : ∀ (di m : ℕ) (w : RingTerm R), w.IsLCAt di 0 → di ≤ m → w.openInd m u = w := by
      intro di m w hw hle
      induction w generalizing di m with
      | fvar _ | bvar _ => rfl
      | oracle s => simp [RingTerm.openInd_oracle, hs_id di m s hw hle]
      | app _ _ _ => simp [RingTerm.openInd_app, fun j ↦ hs_id di m _ (hw j) hle]
      | add _ _ ih₁ ih₂ => simp [RingTerm.openInd_add, ih₁ di m hw.1 hle, ih₂ di m hw.2 hle]
      | neg _ ih => simp [RingTerm.openInd_neg, ih di m hw hle]
      | mul _ _ ih₁ ih₂ => simp [RingTerm.openInd_mul, ih₁ di m hw.1 hle, ih₂ di m hw.2 hle]
      | bigSum _ _ _ ih =>
        simp [RingTerm.openInd_bigSum, hs_id di m _ hw.1 hle,
          ih (di + 1) (m + 1) hw.2 (by omega)]
    exact hgen 0 k t ht (Nat.zero_le k)
  have hrt : ∀ (mr mi : ℕ) (w : RingTerm R),
      (w.openRing mr t).openInd mi u = (w.openInd mi u).openRing mr t := by
    intro mr mi w
    induction w generalizing mi with
    | fvar _ | oracle _ | app _ _ _ => rfl
    | bvar j =>
      by_cases hj : j = mr
      · subst hj; simp [RingTerm.openRing_bvar, RingTerm.openInd_bvar, ht_id mi]
      · simp [RingTerm.openRing_bvar, RingTerm.openInd_bvar, hj]
    | add _ _ ih₁ ih₂ => simp [RingTerm.openRing_add, RingTerm.openInd_add, ih₁ mi, ih₂ mi]
    | neg _ ih => simp [RingTerm.openRing_neg, RingTerm.openInd_neg, ih mi]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.openRing_mul, RingTerm.openInd_mul, ih₁ mi, ih₂ mi]
    | bigSum _ _ _ ih => simp [RingTerm.openRing_bigSum, RingTerm.openInd_bigSum, ih (mi + 1)]
  induction χ generalizing ki kr with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ => simp [Formula.openRing_eqRing, Formula.openInd_eqRing, hrt kr ki]
  | not _ ih => simp [Formula.openRing_not, Formula.openInd_not, ih ki kr]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, Formula.openInd_or, Formula.openInd_and,
      ih₁ ki kr, ih₂ ki kr]
  | forallInd _ _ ih | existsInd _ _ ih =>
    simp [Formula.openRing_forallInd, Formula.openRing_existsInd, Formula.openInd_forallInd,
      Formula.openInd_existsInd, ih (ki + 1) kr]
  | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.openRing_forallRing, Formula.openRing_existsRing,
      Formula.openInd_forallRing, Formula.openInd_existsRing, ih ki (kr + 1)]

theorem freeIndVars_openRing_fvar_eq' {R : Type*} (φ : Formula R) (k y : ℕ) :
    (φ.openRing k (.fvar y)).freeIndVars = φ.freeIndVars := by
  have hrt : ∀ (m : ℕ) (t : RingTerm R), (t.openRing m (.fvar y)).freeIndVars = t.freeIndVars := by
    intro m t; induction t with
    | fvar _ | oracle _ | app _ _ _ => rfl
    | bvar j => by_cases hj : j =
      m <;> simp [RingTerm.openRing_bvar, hj, RingTerm.freeIndVars_fvar,
        RingTerm.freeIndVars_bvar]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [RingTerm.openRing_add, RingTerm.openRing_mul,
      RingTerm.freeIndVars_add, RingTerm.freeIndVars_mul, ih₁, ih₂]
    | neg _ ih | bigSum _ _ _ ih => simp [RingTerm.openRing_neg, RingTerm.openRing_bigSum,
      RingTerm.freeIndVars_neg, RingTerm.freeIndVars_bigSum, ih]
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.openRing_eqRing, Formula.freeIndVars_eqRing, hrt k]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | forallRing _ _ ih | existsRing _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, Formula.freeIndVars_or,
      Formula.freeIndVars_and, ih₁ k, ih₂ k]

theorem freeRingVars_openInd_fvar_eq {R : Type*} (φ : Formula R) (k i : ℕ) :
    (φ.openInd k (.fvar i)).freeRingVars = φ.freeRingVars := by
  have hrt : ∀ (t : RingTerm R) (m : ℕ), (t.openInd m (.fvar i)).freeRingVars = t.freeRingVars := by
    intro t; induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro m; simp [RingTerm.openInd_add, RingTerm.openInd_mul, RingTerm.freeRingVars_add,
        RingTerm.freeRingVars_mul, ih₁ m, ih₂ m]
    | neg _ ih => intro m; exact ih m
    | bigSum _ _ _ ih => intro m; exact ih (m + 1)
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.openInd_eqRing, Formula.freeRingVars_eqRing, hrt _ k]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.freeRingVars_or,
      Formula.freeRingVars_and, ih₁ k, ih₂ k]

theorem freeRingVars_openRing_fvar_sub {R : Type*} (φ : Formula R) (k y : ℕ) :
    (φ.openRing k (.fvar y)).freeRingVars ⊆ φ.freeRingVars ∪ {y} := by
  have hrt : ∀ (m : ℕ) (t : RingTerm R),
      (t.openRing m (.fvar y)).freeRingVars ⊆ t.freeRingVars ∪ {y} := by
    intro m t; induction t with
    | fvar _ => exact Finset.subset_union_left
    | bvar j => by_cases hj : j =
      m <;> simp [RingTerm.openRing_bvar, hj, RingTerm.freeRingVars_fvar,
        RingTerm.freeRingVars_bvar]
    | oracle _ | app _ _ _ => simp [RingTerm.openRing_oracle, RingTerm.openRing_app,
      RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro z hz
      rcases Finset.mem_union.mp hz with h₁ | h₂
      · rcases Finset.mem_union.mp (ih₁ h₁) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ hb
      · rcases Finset.mem_union.mp (ih₂ h₂) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
        · exact Finset.mem_union_right _ hb
    | neg _ ih | bigSum _ _ _ ih => exact ih
  induction φ generalizing k with
  | eqInd _ _ => simp [Formula.openRing_eqInd, Formula.freeRingVars_eqInd]
  | eqRing t₁ t₂ =>
    intro z hz
    rcases Finset.mem_union.mp hz with h₁ | h₂
    · rcases Finset.mem_union.mp (hrt k t₁ h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (hrt k t₂ h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih k
  | forallRing _ _ ih | existsRing _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    intro z hz
    rcases Finset.mem_union.mp hz with h₁ | h₂
    · rcases Finset.mem_union.mp (ih₁ k h₁) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_right _ hb
    · rcases Finset.mem_union.mp (ih₂ k h₂) with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · exact Finset.mem_union_right _ hb

theorem assignment_updateInd_comm_updateRing {S : Type*} (α : Assignment S)
    (i m y : ℕ) (a : S) :
    (α.updateInd i m).updateRing y a = (α.updateRing y a).updateInd i m := rfl

theorem assignment_updateRing_comm {S : Type*} (α : Assignment S)
    {y₁ y₂ : ℕ} (hne : y₁ ≠ y₂) (a₁ a₂ : S) :
    (α.updateRing y₁ a₁).updateRing y₂ a₂ = (α.updateRing y₂ a₂).updateRing y₁ a₁ := by
  cases α
  simp only [Assignment.updateRing_eq_mk, Assignment.mk.injEq, true_and]
  funext z
  by_cases hz₁ : z = y₁
  · subst hz₁; simp [hne]
  · by_cases hz₂ : z = y₂
    · subst hz₂; simp [hz₁]
    · simp [hz₁, hz₂]

/-- Case 1 (`t.isPureIndex = true`): every `q ∈ transFormula α (χ.openRing k t)` is `0` or a
scalar multiple `C c * p` of some `p ∈ transFormula (α.updateRing y' c₀)
  (χ.openRing k (.fvar y'))`. -/
theorem pure_ringTerm_openRing_scalar_mul {R : Type*} [Field R]
    {t : RingTerm R} (ht : t.IsLC) (ht_pure : t.isPureIndex = true) :
    ∀ (n : ℕ) (χ : Formula R) (k : ℕ), χ.logicalSize = n →
      χ.IsLCOnlyRingBVar 0 0 k → χ.IsIndPC →
      ∀ (α : Assignment R) {y' : ℕ} (_hy' : y' ∉ χ.freeRingVars)
        {q : MvPolynomial ℕ R} (_hq : q ∈ transFormula α (χ.openRing k t)),
        q = 0 ∨ ∃ (c : R) (p : MvPolynomial ℕ R),
          p ∈ transFormula (α.updateRing y' (evalStdRing (fun _ ↦ 0) α t))
            (χ.openRing k (.fvar y')) ∧ q = C c * p := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro χ k hsz hχ_lc hχ_ind α y' hy' q hq
    let c₀ := evalStdRing (fun _ ↦ 0) α t
    let β := α.updateRing y' c₀
    by_cases hp_t : (χ.openRing k t).isPureIndex = true
    · by_cases hsat : SatisfiesStd (fun _ ↦ 0) α (χ.openRing k t)
      · rw [transFormula_of_isPureIndex_sat α hp_t hsat] at hq
        exact Or.inl (Set.mem_singleton_iff.mp hq)
      · rw [transFormula_of_isPureIndex_unsat α hp_t hsat, Set.mem_singleton_iff] at hq
        rw [hq]
        have hnsat_β : ¬ SatisfiesStd (fun _ ↦ 0) β (χ.openRing k (.fvar y')) := by
          intro hsat_β
          exact hsat ((satisfiesAlg_openRing_iff_update (fun _ ↦ (0 : R)) α ht k hy').mpr hsat_β)
        have hnot_eq := (satisfiesStd_iff_satisfiesEqSet_transFormula (fun _ ↦ (0 : R)) β
          (Formula.openRing_isLC_of_onlyRingBVar hχ_lc (r := .fvar y') trivial)
          (hχ_ind.openRing k (.fvar y'))).not.mp hnsat_β
        rw [satisfiesEqSet_iff] at hnot_eq
        push Not at hnot_eq
        obtain ⟨p, hp_mem, hp_ne⟩ := hnot_eq
        have hp_deg0 : p.totalDegree = 0 := by
          have hle := totalDegree_le_eqDeg_of_mem_transFormula
            (hχ_ind.openRing k (.fvar y')) β hp_mem
          rw [eqDeg_openRing_fvar_eq_zero_of_isPureIndex hp_t y'] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hp_C := eq_C_eval_zero_of_totalDegree_eq_zero hp_deg0
        let r := MvPolynomial.eval (fun _ ↦ 0) p
        refine Or.inr ⟨r⁻¹, p, hp_mem, ?_⟩
        rw [hp_C, ← map_mul, inv_mul_cancel₀ hp_ne, map_one]
    · have hp_y : ¬ (χ.openRing k (.fvar y')).isPureIndex = true := by
        intro hbad
        apply hp_t
        have hrt_mono : ∀ (w : RingTerm R) (m : ℕ),
            (w.openRing m (.fvar y')).isPureIndex = true → (w.openRing m t).isPureIndex = true := by
          intro w m hw
          induction w with
          | fvar _ | oracle _ | app _ _ _ => exact hw
          | bvar j =>
            by_cases hjk : j = m
            · subst hjk; simp [RingTerm.openRing_bvar, RingTerm.isPureIndex_fvar] at hw
            · simpa [RingTerm.openRing_fvar, RingTerm.openRing_bvar, RingTerm.openRing_oracle,
              RingTerm.openRing_app, RingTerm.openRing_add, RingTerm.openRing_neg,
              RingTerm.openRing_mul, RingTerm.openRing_bigSum, hjk] using hw
          | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
            exact Bool.and_eq_true_iff.mpr ⟨ih₁ h₁, ih₂ h₂⟩
          | neg _ ihw | bigSum _ _ _ ihw => exact ihw hw
        have hf_mono : ∀ (ψ : Formula R) (m : ℕ),
            (ψ.openRing m (.fvar y')).isPureIndex = true → (ψ.openRing m t).isPureIndex = true := by
          intro ψ; induction ψ with
          | eqInd _ _ | forallRing _ _ | existsRing _ _ => intro _ h; exact h
          | eqRing t₁ t₂ =>
            intro m h
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact Bool.and_eq_true_iff.mpr ⟨hrt_mono t₁ m h₁, hrt_mono t₂ m h₂⟩
          | not _ ihψ | forallInd _ _ ihψ | existsInd _ _ ihψ => intro m h; exact ihψ m h
          | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
            intro m h
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact Bool.and_eq_true_iff.mpr ⟨ih₁ m h₁, ih₂ m h₂⟩
        exact hf_mono χ k hbad
      cases χ with
      | eqInd _ _ => simp [Formula.openRing_eqInd, Formula.isPureIndex_eqInd] at hp_t
      | eqRing t₁ t₂ =>
        rw [Formula.openRing_eqRing, transFormula_eqRing_of_not_isPureIndex α hp_t] at hq
        have hrt_eq : ∀ (w : RingTerm R), y' ∉ w.freeRingVars →
            transRingTerm α (w.openRing k t) = transRingTerm β (w.openRing k (.fvar y')) := by
          intro w hw_y
          have h1 := evalAlgRingAt_openRing_eq_update MvPolynomial.X α.toMvPoly ht [] [] k hw_y
          dsimp only [List.length_nil, Nat.add_zero] at h1
          have htc : evalAlgRing MvPolynomial.X α.toMvPoly t = C c₀ :=
            transRingTerm_eq_C_of_isPureIndex α ht_pure
          have hβ : (α.toMvPoly).updateRing y' (C c₀) = β.toMvPoly := by
            cases α
            simp only [Assignment.toMvPoly_eq_mk, Assignment.updateRing_eq_mk,
              Assignment.mk.injEq, true_and, β]
            funext z
            by_cases hz : z = y' <;> simp [hz]
          rw [htc, hβ] at h1
          exact h1
        have heq₁ := hrt_eq t₁ fun h ↦ hy' (Finset.mem_union_left _ h)
        have heq₂ := hrt_eq t₂ fun h ↦ hy' (Finset.mem_union_right _ h)
        rw [Formula.openRing_eqRing, transFormula_eqRing_of_not_isPureIndex β hp_y]
        simp only [Set.mem_singleton_iff] at hq ⊢
        exact Or.inr ⟨1, q, hq.trans (by rw [heq₁, heq₂]), by simp⟩
      | not _ =>
        simp only [Formula.openRing_not, Formula.isPureIndex_not] at hp_t
        exact False.elim (hp_t (Formula.isPureIndex_of_not_isIndPC (hχ_ind.openRing k t)))
      | existsInd _ _ =>
        simp only [Formula.openRing_existsInd, Formula.isPureIndex_existsInd] at hp_t
        exact False.elim (hp_t (Formula.isPureIndex_of_existsInd_isIndPC (hχ_ind.openRing k t)))
      | existsRing _ _ =>
        exact False.elim (Formula.false_of_existsRing_isIndPC hχ_ind)
      | or ψ₁ ψ₂ =>
        rw [Formula.openRing_or, transFormula_or] at hq
        obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_or hχ_ind
        obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
        have hy₁ : y' ∉ ψ₁.freeRingVars := fun h ↦ hy' (Finset.mem_union_left _ h)
        have hy₂ : y' ∉ ψ₂.freeRingVars := fun h ↦ hy' (Finset.mem_union_right _ h)
        rcases ih ψ₁.logicalSize (by rw [← hsz]; simp [
          Formula.logicalSize_or]) ψ₁ k rfl hχ_lc.1 h₁
            α hy₁ hq₁ with rfl | ⟨c₁, p₁, hp₁, rfl⟩
        · exact Or.inl (zero_mul _)
        · rcases ih ψ₂.logicalSize (by rw [← hsz]; simp [
          Formula.logicalSize_or]) ψ₂ k rfl hχ_lc.2 h₂
              α hy₂ hq₂ with rfl | ⟨c₂, p₂, hp₂, rfl⟩
          · exact Or.inl (mul_zero _)
          · rw [Formula.openRing_or, transFormula_or]
            refine Or.inr ⟨c₁ * c₂, p₁ * p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, ?_⟩
            rw [map_mul]
            ring
      | and ψ₁ ψ₂ =>
        rw [Formula.openRing_and, transFormula_and_of_not_isPureIndex α hp_t] at hq
        obtain ⟨h₁, h₂⟩ := Formula.isIndPC_of_and hχ_ind
        have hy₁ : y' ∉ ψ₁.freeRingVars := fun h ↦ hy' (Finset.mem_union_left _ h)
        have hy₂ : y' ∉ ψ₂.freeRingVars := fun h ↦ hy' (Finset.mem_union_right _ h)
        rw [Formula.openRing_and, transFormula_and_of_not_isPureIndex β hp_y]
        rcases hq with hq₁ | hq₂
        · rcases ih ψ₁.logicalSize (by rw [← hsz]; simp [
          Formula.logicalSize_and]) ψ₁ k rfl hχ_lc.1 h₁
              α hy₁ hq₁ with rfl | ⟨c₁, p₁, hp₁, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c₁, p₁, Or.inl hp₁, rfl⟩
        · rcases ih ψ₂.logicalSize (by rw [← hsz]; simp [
          Formula.logicalSize_and]) ψ₂ k rfl hχ_lc.2 h₂
              α hy₂ hq₂ with rfl | ⟨c₂, p₂, hp₂, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c₂, p₂, Or.inr hp₂, rfl⟩
      | forallInd v θ =>
        have hθ_ind := Formula.isIndPC_of_forallInd hχ_ind
        let s_fv := (θ.openRing k t).freeIndVars ∪ θ.freeIndVars ∪ t.freeIndVars
        let i₀ := freshVarOfFinset s_fv
        have hi₀_mem := freshVarOfFinset_notMem s_fv
        have hi₀_θt : i₀ ∉ (θ.openRing k t).freeIndVars := fun h ↦
          hi₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hi₀_θ : i₀ ∉ θ.freeIndVars := fun h ↦
          hi₀_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hi₀_t : i₀ ∉ t.freeIndVars := fun h ↦
          hi₀_mem (Finset.mem_union_right _ h)
        have hi₀_θy : i₀ ∉ (θ.openRing k (.fvar y')).freeIndVars := by
          rwa [freeIndVars_openRing_fvar_eq']
        have hq' : q ∈ ⋃ m : ℕ,
            transFormula (α.updateInd i₀ m) ((θ.openRing k t).openInd 0 (.fvar i₀)) := by
          rwa [Formula.openRing_forallInd, transFormula_forallInd α v hi₀_θt hp_t] at hq
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hq'
        rw [openInd_comm_openRing_of_isLC ht θ 0 k (.fvar i₀)] at hm
        have hc₀_eq : evalStdRing (fun _ ↦ 0) (α.updateInd i₀ m) t = c₀ :=
          evalAlgRingAt_congr (fun _ ↦ 0) [] [] (α₁ := α.updateInd i₀ m) (α₂ := α) (t := t)
            (fun j hj ↦ by
              have hne : j ≠ i₀ := fun h ↦ hi₀_t (h ▸ hj)
              simp [hne]) (fun _ _ ↦ rfl)
        have hy'_open : y' ∉ (θ.openInd 0 (.fvar i₀)).freeRingVars := by
          rwa [freeRingVars_openInd_fvar_eq]
        rcases ih (θ.openInd 0 (.fvar i₀)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallInd]) _ k rfl
            (Formula.openInd_onlyRingBVar hχ_lc i₀) (hθ_ind.openInd 0 (.fvar i₀))
            (α.updateInd i₀ m) hy'_open hm with rfl | ⟨c, p, hp, rfl⟩
        · exact Or.inl rfl
        · rw [hc₀_eq, assignment_updateInd_comm_updateRing,
          ← openInd_comm_openRing_of_isLC (t := .fvar y') trivial θ 0 k (.fvar i₀)] at hp
          refine Or.inr ⟨c, p, ?_, rfl⟩
          rw [Formula.openRing_forallInd, transFormula_forallInd β v hi₀_θy hp_y]
          exact Set.mem_iUnion.mpr ⟨m, hp⟩
      | forallRing z θ =>
        have hθ_ind := Formula.isIndPC_of_forallRing hχ_ind
        let s_rv := (θ.openRing (k + 1) t).freeRingVars ∪ θ.freeRingVars ∪ {y'}
        let z₀ := freshVarOfFinset s_rv
        have hz₀_mem := freshVarOfFinset_notMem s_rv
        have hz₀_θt : z₀ ∉ (θ.openRing (k + 1) t).freeRingVars := fun h ↦
          hz₀_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hz₀_θ : z₀ ∉ θ.freeRingVars := fun h ↦
          hz₀_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hz₀_ne_y : z₀ ≠ y' := fun h ↦
          hz₀_mem (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
        have hz₀_θy : z₀ ∉ (θ.openRing (k + 1) (.fvar y')).freeRingVars := fun h ↦ by
          rcases Finset.mem_union.mp (freeRingVars_openRing_fvar_sub θ (k + 1) y' h) with ha | hb
          · exact hz₀_θ ha
          · exact hz₀_ne_y (Finset.mem_singleton.mp hb)
        have hq' : q ∈ ⋃ a : R,
            transFormula (α.updateRing z₀ a) ((θ.openRing (k + 1) t).openRing 0 (.fvar z₀)) := by
          rwa [Formula.openRing_forallRing, transFormula_forallRing α z hz₀_θt] at hq
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq'
        rw [openRing_comm_of_isLC ht θ (Nat.succ_ne_zero k) (.fvar z₀) trivial] at ha
        have hc₀_eq : evalStdRing (fun _ ↦ 0) (α.updateRing z₀ a) t = c₀ :=
          evalAlgRingAt_congr (fun _ ↦ 0) [] [] (α₁ := α.updateRing z₀ a) (α₂ := α) (t := t)
            (fun _ _ ↦ rfl) fun w hw ↦ by
              rw [freeRingVars_eq_empty_of_isPureIndex ht_pure] at hw
              exact False.elim (Finset.notMem_empty w hw)
        have hy'_open : y' ∉ (θ.openRing 0 (.fvar z₀)).freeRingVars := fun h ↦ by
          rcases Finset.mem_union.mp (freeRingVars_openRing_fvar_sub θ 0 z₀ h) with h₁ | h₂
          · exact hy' h₁
          · exact hz₀_ne_y (Finset.mem_singleton.mp h₂).symm
        rcases ih (θ.openRing 0 (.fvar z₀)).logicalSize
            (by rw [← hsz]; simp [Formula.logicalSize_forallRing]) _ (k + 1) rfl
            (Formula.openRing_zero_onlyRingBVar hχ_lc z₀) (hθ_ind.openRing 0 (.fvar z₀))
            (α.updateRing z₀ a) hy'_open ha with rfl | ⟨c, p, hp, rfl⟩
        · exact Or.inl rfl
        · rw [hc₀_eq, assignment_updateRing_comm α hz₀_ne_y a c₀,
          ← openRing_comm_of_isLC (t :=
            .fvar y') trivial θ (Nat.succ_ne_zero k) (.fvar z₀) trivial] at hp
          refine Or.inr ⟨c, p, ?_, rfl⟩
          rw [Formula.openRing_forallRing, transFormula_forallRing β z hz₀_θy]
          exact Set.mem_iUnion.mpr ⟨a, hp⟩

end Papers.arxiv_2105_07531
