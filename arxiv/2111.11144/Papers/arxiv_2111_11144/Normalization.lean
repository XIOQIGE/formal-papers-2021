module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan van Hulst, "A Complete Axiom System
   for 1-Free Kleene Star Expressions under Bisimilarity: An Elementary Proof",
   arXiv:2111.11144, https://arxiv.org/abs/2111.11144. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11144.Defs

import Papers.arxiv_2111_11144.Soundness

/-!
# Normal Forms and Right-Cancellation Congruence

This module formalizes Section 5 of Allan van Hulst, *A Complete Axiom System for 1-Free Kleene
Star Expressions under Bisimilarity: An Elementary Proof* (`arXiv:2111.11144`).

## Main definitions

- `Congr p q`: no non-empty reduct `p ⟶+ t` satisfies `t · q ↔_b q`.
- `NfMult p q`: binary normal-form predicate `nfmult(p, q)` for terms in a right context `q`.
- `Nf p`: unary normal-form predicate `nf(p)`.

## Main results

- `congruence` (`lem:congruence`): right-cancellation under `Congr`,
  `p · r ↔_b q · r ∧ congr(p, r) ∧ congr(q, r) → p ↔_b q`.
- `congr_right_compat`, `nfMult_right_compat` (`lem:right_compat`): right-compatibility of
  `Congr` and `NfMult` under bisimilarity.
- `nf_step`, `nfMult_step` (`lem:preserved`): preservation of `Nf` and `NfMult` under `⟶`.
- `congr_mult` (`lem:congr_mult`), `congr_ex` (`lem:congr_ex`): deriving bisimilar terms
  satisfying `Congr` (or exposing a deadlocked loop factor `r ↔_b s · 0`).
- `nf_mult_ex` (`lem:nf_mult_ex`): existence of a bisimilar `NfMult` term of non-increased
  star-nesting depth.
- `normalization` (`lem:normalization`): every term `p` has a bisimilar normal form `q` with
  `d(q) ≤ d(p)` (the paper's `main.tex:544` prints `d(p) ≤ d(q)`, whereas the introduction at
  `main.tex:68`, the proof at `main.tex:547`, and the application in `thm:completeness` at
  `main.tex:714` all use `d(q) ≤ d(p)`).
-/

public section

namespace Papers.arxiv_2111_11144

universe u

/-- Congruence precondition `congr(p, q)` (Section 5): no non-empty reduction sequence
`p ⟶+ t` satisfies `t · q ↔_b q`. -/
def Congr {A : Type u} (p q : Term A) : Prop :=
  ∀ t : Term A, PlusStep p t → ¬ Bisim (.emb (.mult t q)) (.emb q)

/-- Binary normal-form predicate `nfmult(p, q)` (Section 5). -/
@[expose] def NfMult {A : Type u} : Term A → Term A → Prop
  | .zero, _ => True
  | .act _, _ => True
  | .plus p₁ p₂, q => NfMult p₁ q ∧ NfMult p₂ q
  | .mult p₁ p₂, q => NfMult p₁ (.mult p₂ q) ∧ NfMult p₂ q
  | .star p₁ p₂, q =>
      NfMult p₁ (.mult (.star p₁ p₂) q) ∧ NfMult p₂ q ∧ Congr p₁ (.mult (.star p₁ p₂) q)

/-- Unary normal-form predicate `nf(p)` (Section 5). -/
@[expose] def Nf {A : Type u} : Term A → Prop
  | .zero => True
  | .act _ => True
  | .plus p₁ p₂ => Nf p₁ ∧ Nf p₂
  | .mult p₁ p₂ => NfMult p₁ p₂ ∧ Nf p₂
  | .star p₁ p₂ => NfMult p₁ (.star p₁ p₂) ∧ Nf p₂ ∧ Congr p₁ (.star p₁ p₂)

section BasicNormalization

variable {A : Type u}

/-- Elimination lemma for `Congr p q`. -/
theorem Congr.not_bisim {p q t : Term A} (h : Congr p q) (ht : PlusStep p t) :
    ¬ Bisim (.emb (.mult t q)) (.emb q) :=
  h t ht

/-- Introduction lemma for `Congr p q`. -/
theorem Congr.mk {p q : Term A}
    (h : ∀ t : Term A, PlusStep p t → ¬ Bisim (.emb (.mult t q)) (.emb q)) : Congr p q :=
  h

/-- `congr(0, r)` holds vacuously. -/
theorem congr_zero (r : Term A) : Congr .zero r :=
  Congr.mk fun _ ht => (not_plusStep_zero ht).elim

/-- `congr(a, r)` holds vacuously for every atomic action `a`. -/
theorem congr_act (a : A) (r : Term A) : Congr (.act a) r :=
  Congr.mk fun _ ht => (not_plusStep_act ht).elim

/-- `Congr` distributes over `+`. -/
theorem congr_plus {p₁ p₂ r : Term A} (h₁ : Congr p₁ r) (h₂ : Congr p₂ r) :
    Congr (.plus p₁ p₂) r :=
  Congr.mk fun t ht => by
    rcases plusStep_plus_iff.mp ht with ht₁ | ht₂
    · exact h₁.not_bisim ht₁
    · exact h₂.not_bisim ht₂

/-- `Congr` is preserved by `PlusStep`. -/
theorem congr_of_plusStep {p t r : Term A} (h : Congr p r) (ht : PlusStep p t) : Congr t r :=
  Congr.mk fun _ hu => h.not_bisim (Relation.TransGen.trans ht hu)

/-- `Congr` is preserved by `MultiStep`. -/
theorem congr_of_multiStep {p t r : Term A} (h : Congr p r) (ht : MultiStep p t) : Congr t r := by
  cases Relation.reflTransGen_iff_eq_or_transGen.mp ht with
  | inl heq => subst heq; exact h
  | inr hplus => exact congr_of_plusStep h hplus

/-- Lemma 6 (`lem:congruence`, Section 5): right-cancellation of bisimilarity under `Congr`. -/
theorem congruence {p q r : Term A}
    (hbis : Bisim (.emb (.mult p r)) (.emb (.mult q r)))
    (hp : Congr p r) (hq : Congr q r) :
    Bisim (.emb p) (.emb q) := by
  let R : Value A → Value A → Prop := fun x y ↦
    (x = .term ∧ y = .term) ∨
    ∃ p' q' : Term A, x = .emb p' ∧ y = .emb q' ∧
      MultiStep p p' ∧ MultiStep q q' ∧
      Bisim (.emb (.mult p' r)) (.emb (.mult q' r))
  refine Bisim.of_rel (R := R)
    (.inr ⟨p, q, rfl, rfl, .refl, .refl, hbis⟩) (IsBisimulation.mk ?_)
  intro x y hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨p', q', rfl, rfl, hpp', hqq', hprqr⟩
  · refine ⟨Iff.rfl, ?_, ?_⟩
    · intro a x' hx'; cases hx'
    · intro a y' hy'; cases hy'
  · refine ⟨by simp, ?_, ?_⟩
    · intro a x' hx'
      cases x' with
      | term =>
        obtain ⟨w, hw, hbw⟩ := hprqr.follow_fst (.mult_term hx')
        cases hw with
        | mult_left hq' =>
          exact (hq.not_bisim (hqq'.to_plusStep_of_step hq') hbw.symm).elim
        | mult_term hq' =>
          exact ⟨.term, hq', .inl ⟨rfl, rfl⟩⟩
      | emb p'' =>
        obtain ⟨w, hw, hbw⟩ := hprqr.follow_fst (.mult_left hx')
        cases hw with
        | mult_left hq' =>
          exact ⟨.emb _, hq', .inr ⟨p'', _, rfl, rfl,
            .tail hpp' ⟨a, hx'⟩, .tail hqq' ⟨a, hq'⟩, hbw⟩⟩
        | mult_term _ =>
          exact (hp.not_bisim (hpp'.to_plusStep_of_step hx') hbw).elim
    · intro a y' hy'
      cases y' with
      | term =>
        obtain ⟨w, hw, hbw⟩ := hprqr.follow_snd (.mult_term hy')
        cases hw with
        | mult_left hp' =>
          exact (hp.not_bisim (hpp'.to_plusStep_of_step hp') hbw).elim
        | mult_term hp' =>
          exact ⟨.term, hp', .inl ⟨rfl, rfl⟩⟩
      | emb q'' =>
        obtain ⟨w, hw, hbw⟩ := hprqr.follow_snd (.mult_left hy')
        cases hw with
        | mult_left hp' =>
          exact ⟨.emb _, hp', .inr ⟨_, q'', rfl, rfl,
            .tail hpp' ⟨a, hp'⟩, .tail hqq' ⟨a, hy'⟩, hbw⟩⟩
        | mult_term _ =>
          exact (hq.not_bisim (hqq'.to_plusStep_of_step hy') hbw.symm).elim

/-- Lemma 7, part 1 (`lem:right_compat`, Section 5): `Congr` is right-compatible under
bisimilarity. -/
theorem congr_right_compat {p q r : Term A}
    (hc : Congr p q) (hqr : Bisim (.emb q) (.emb r)) : Congr p r :=
  Congr.mk fun t ht htr =>
    hc.not_bisim ht ((bisim_mult (.refl (.emb t)) hqr).trans (htr.trans hqr.symm))

/-- Lemma 7, part 2 (`lem:right_compat`, Section 5): `NfMult` is right-compatible under
bisimilarity. -/
theorem nfMult_right_compat {p q r : Term A}
    (hnf : NfMult p q) (hqr : Bisim (.emb q) (.emb r)) : NfMult p r := by
  induction p generalizing q r with
  | zero => trivial
  | act _ => trivial
  | plus p₁ p₂ ih₁ ih₂ =>
    exact ⟨ih₁ hnf.1 hqr, ih₂ hnf.2 hqr⟩
  | mult p₁ p₂ ih₁ ih₂ =>
    exact ⟨ih₁ hnf.1 (bisim_mult (.refl _) hqr), ih₂ hnf.2 hqr⟩
  | star p₁ p₂ ih₁ ih₂ =>
    have hst : Bisim (.emb (.mult (.star p₁ p₂) q)) (.emb (.mult (.star p₁ p₂) r)) :=
      bisim_mult (.refl _) hqr
    exact ⟨ih₁ hnf.1 hst, ih₂ hnf.2.1 hqr, congr_right_compat hnf.2.2 hst⟩

/-- Lemma 8, part 1 (`lem:preserved`, Section 5): `NfMult` is preserved under transitions `⟶`. -/
theorem nfMult_step {p q r : Term A} {a : A}
    (hnf : NfMult p r) (hs : Step (.emb p) a (.emb q)) : NfMult q r := by
  induction p generalizing q r with
  | zero => cases hs
  | act _ => cases hs
  | plus p₁ p₂ ih₁ ih₂ =>
    cases hs with
    | plus_left h₁ => exact ih₁ hnf.1 h₁
    | plus_right h₂ => exact ih₂ hnf.2 h₂
  | mult p₁ p₂ ih₁ _ =>
    cases hs with
    | mult_left h₁ => exact ⟨ih₁ hnf.1 h₁, hnf.2⟩
    | mult_term _ => exact hnf.2
  | star p₁ p₂ ih₁ ih₂ =>
    cases hs with
    | star_left h₁ => exact ⟨ih₁ hnf.1 h₁, hnf⟩
    | star_term _ => exact hnf
    | star_right h₂ => exact ih₂ hnf.2.1 h₂

/-- `NfMult` is preserved under `MultiStep`. -/
theorem nfMult_of_multiStep {p q r : Term A}
    (hnf : NfMult p r) (h : MultiStep p q) : NfMult q r := by
  induction h with
  | refl => exact hnf
  | tail _ hstep ih =>
    obtain ⟨_, hs⟩ := hstep
    exact nfMult_step ih hs

/-- `NfMult` is preserved under `PlusStep`. -/
theorem nfMult_of_plusStep {p q r : Term A}
    (hnf : NfMult p r) (h : PlusStep p q) : NfMult q r :=
  nfMult_of_multiStep hnf h.to_reflTransGen

/-- Lemma 8, part 2 (`lem:preserved`, Section 5): `Nf` is preserved under transitions `⟶`. -/
theorem nf_step {p q : Term A} {a : A}
    (hnf : Nf p) (hs : Step (.emb p) a (.emb q)) : Nf q := by
  induction p generalizing q with
  | zero => cases hs
  | act _ => cases hs
  | plus p₁ p₂ ih₁ ih₂ =>
    cases hs with
    | plus_left h₁ => exact ih₁ hnf.1 h₁
    | plus_right h₂ => exact ih₂ hnf.2 h₂
  | mult p₁ p₂ _ _ =>
    cases hs with
    | mult_left h₁ => exact ⟨nfMult_step hnf.1 h₁, hnf.2⟩
    | mult_term _ => exact hnf.2
  | star p₁ p₂ _ ih₂ =>
    cases hs with
    | star_left h₁ => exact ⟨nfMult_step hnf.1 h₁, hnf⟩
    | star_term _ => exact hnf
    | star_right h₂ => exact ih₂ hnf.2.1 h₂

end BasicNormalization

/-! ### Constructing Congruence Witnesses (`lem:congr_mult`, `lem:congr_ex`) -/

section CongruenceExistence

variable {A : Type u}

/-- Shared star-case engine for both `congr_mult` and `congr_ex`.
Given normalized `p₁` and `s₂` satisfying `NfMult p₁ ((p₁ * s₂) · r)`,
`Congr p₁ ((p₁ * s₂) · r)`, `NfMult s₂ r`, `Congr s₂ r`, and a lower-depth `congr_mult`
oracle `h_ih` for terms `t` with `d(t) ≤ d(p₁)`, either `p₁ * s₂` already satisfies
`NfMult` and `Congr` in context `r`, or `r ↔_b s · 0` with `Nf (s · 0)` and
`d(s) ≤ 1 + max (d p₁) (d s₂)`. -/
private theorem congr_star_step {p₁ s₂ r : Term A}
    (h_nf_p₁ : NfMult p₁ (.mult (.star p₁ s₂) r))
    (h_congr_p₁ : Congr p₁ (.mult (.star p₁ s₂) r))
    (h_nf_s₂ : NfMult s₂ r)
    (h_congr_s₂ : Congr s₂ r)
    (h_ih : ∀ t u Z : Term A, starDepth t ≤ starDepth p₁ →
      NfMult (.mult t u) Z → Congr u Z →
      (∃ s : Term A, Bisim (.emb (.mult t (.mult u Z))) (.emb (.mult s Z)) ∧
        NfMult s Z ∧ Congr s Z ∧ starDepth s ≤ starDepth (.mult t u)) ∨
      (∃ s : Term A, Bisim (.emb Z) (.emb (.mult s .zero)) ∧
        Nf (.mult s .zero) ∧ starDepth s ≤ 1 + starDepth (.mult t u))) :
    (NfMult (.star p₁ s₂) r ∧ Congr (.star p₁ s₂) r) ∨
    (∃ s : Term A, Bisim (.emb r) (.emb (.mult s .zero)) ∧
      Nf (.mult s .zero) ∧ starDepth s ≤ 1 + max (starDepth p₁) (starDepth s₂)) := by
  classical
  -- Step 1: Check whether `(p₁ * s₂) · r ↔_b r`.
  by_cases h_loop : Bisim (.emb (.mult (.star p₁ s₂) r)) (.emb r)
  · right
    let s : Term A := .star (.plus p₁ s₂) .zero
    have hr_s : Bisim (.emb r) (.emb s) := by
      have h1 : Bisim (.emb r) (.emb (.plus (.mult (.star p₁ s₂) r) .zero)) :=
        h_loop.symm.trans (bisim_B6 _).symm
      exact (rsp_sound h1).trans (soundness (ax_star_star_zero p₁ s₂))
    have hs0 : Bisim (.emb (.mult s .zero)) (.emb s) :=
      soundness (ax_star_zero_mult (.plus p₁ s₂) .zero)
    have hs0_r : Bisim (.emb (.mult s .zero)) (.emb r) := hs0.trans hr_s.symm
    have hnf_s0 : Nf (.mult s .zero) := by
      refine ⟨?_, trivial⟩
      refine ⟨⟨?_, ?_⟩, trivial, ?_⟩
      · exact nfMult_right_compat h_nf_p₁ (h_loop.trans hs0_r.symm)
      · exact nfMult_right_compat h_nf_s₂ hs0_r.symm
      · exact congr_plus
          (congr_right_compat h_congr_p₁ (h_loop.trans hs0_r.symm))
          (congr_right_compat h_congr_s₂ hs0_r.symm)
    refine ⟨s, hr_s.trans hs0.symm, hnf_s0, ?_⟩
    simp only [s, starDepth_star, starDepth_plus, starDepth_zero]
    omega
  · -- Step 2: Check whether some `p₁ ⟶+ t` satisfies `t · ((p₁ * s₂) · r) ↔_b r`.
    by_cases h_ex : ∃ t : Term A, PlusStep p₁ t ∧
        Bisim (.emb (.mult t (.mult (.star p₁ s₂) r))) (.emb r)
    · right
      obtain ⟨t, ht_plus, ht_bis⟩ := h_ex
      have hdt : starDepth t ≤ starDepth p₁ := starDepth_le_of_plusStep ht_plus
      let X : Term A := .mult (.star p₁ s₂) r
      let W : Term A := .star (.plus p₁ (.mult s₂ t)) .zero
      -- Prove `X ↔_b W` via RSP, hence `r ↔_b t · W`.
      have hXW : Bisim (.emb X) (.emb W) := by
        apply rsp_sound
        have h1 : Bisim (.emb X) (.emb (.plus (.mult p₁ X) (.mult s₂ r))) :=
          soundness (ax_star_mult_unfold p₁ s₂ r)
        have h2 : Bisim (.emb (.plus (.mult p₁ X) (.mult s₂ r)))
            (.emb (.plus (.mult p₁ X) (.mult s₂ (.mult t X)))) :=
          bisim_plus (.refl _) (bisim_mult (.refl _) ht_bis.symm)
        have h3 : Bisim (.emb (.plus (.mult p₁ X) (.mult s₂ (.mult t X))))
            (.emb (.plus (.mult p₁ X) (.mult (.mult s₂ t) X))) :=
          bisim_plus (.refl _) (bisim_B5 s₂ t X).symm
        have h4 : Bisim (.emb (.plus (.mult p₁ X) (.mult (.mult s₂ t) X)))
            (.emb (.plus (.mult (.plus p₁ (.mult s₂ t)) X) .zero)) :=
          (bisim_B4 p₁ (.mult s₂ t) X).symm.trans (bisim_B6 _).symm
        exact h1.trans (h2.trans (h3.trans h4))
      have hr_tW : Bisim (.emb r) (.emb (.mult t W)) :=
        ht_bis.symm.trans (bisim_mult (.refl _) hXW)
      have hnf_p₁_W : NfMult p₁ W := nfMult_right_compat h_nf_p₁ hXW
      have hcongr_p₁_W : Congr p₁ W := congr_right_compat h_congr_p₁ hXW
      have hnf_t_W : NfMult t W := nfMult_of_plusStep hnf_p₁_W ht_plus
      have hcongr_t_W : Congr t W := congr_of_plusStep hcongr_p₁_W ht_plus
      have hnf_s₂_tW : NfMult s₂ (.mult t W) := nfMult_right_compat h_nf_s₂ hr_tW
      have hW0 : Bisim (.emb (.mult W .zero)) (.emb W) :=
        soundness (ax_star_zero_mult (.plus p₁ (.mult s₂ t)) .zero)
      -- Step 3: Check whether some `s₂ ⟶+ u` satisfies `(u · t) · W ↔_b W`.
      by_cases h_u : ∃ u : Term A, PlusStep s₂ u ∧
          Bisim (.emb (.mult (.mult u t) W)) (.emb W)
      · obtain ⟨u, hu_plus, hu_bis⟩ := h_u
        have hdu : starDepth u ≤ starDepth s₂ := starDepth_le_of_plusStep hu_plus
        let Z : Term A := .star (.mult t u) .zero
        have htW_Z : Bisim (.emb (.mult t W)) (.emb Z) := by
          apply rsp_sound
          have h1 : Bisim (.emb (.mult t W)) (.emb (.mult t (.mult (.mult u t) W))) :=
            bisim_mult (.refl _) hu_bis.symm
          have h2 : Bisim (.emb (.mult t (.mult (.mult u t) W)))
              (.emb (.mult (.mult t u) (.mult t W))) :=
            (bisim_mult (.refl _) (bisim_B5 u t W)).trans (bisim_B5 t u (.mult t W)).symm
          exact h1.trans (h2.trans (bisim_B6 _).symm)
        have hr_Z : Bisim (.emb r) (.emb Z) := hr_tW.trans htW_Z
        have huZ_W : Bisim (.emb (.mult u Z)) (.emb W) := by
          have h1 : Bisim (.emb (.mult u Z)) (.emb (.mult u (.mult t W))) :=
            bisim_mult (.refl _) htW_Z.symm
          exact h1.trans ((bisim_B5 u t W).symm.trans hu_bis)
        have hnf_tu_Z : NfMult (.mult t u) Z :=
          ⟨nfMult_right_compat hnf_t_W huZ_W.symm,
            nfMult_right_compat (nfMult_of_plusStep h_nf_s₂ hu_plus) hr_Z⟩
        have hcongr_u_Z : Congr u Z :=
          congr_right_compat (congr_of_plusStep h_congr_s₂ hu_plus) hr_Z
        rcases h_ih t u Z hdt hnf_tu_Z hcongr_u_Z with
          ⟨s', hs'_bis, hs'_nf, hs'_congr, hs'_depth⟩ | ⟨s', hs'_bis, hs'_nf, hs'_depth⟩
        · let s : Term A := .star s' .zero
          have hZ_s : Bisim (.emb Z) (.emb s) := by
            apply rsp_sound
            have h1 : Bisim (.emb Z) (.emb (.mult (.mult t u) Z)) :=
              (bisim_BKS1 (.mult t u) .zero).symm.trans (bisim_B6 _)
            have h2 : Bisim (.emb (.mult (.mult t u) Z)) (.emb (.mult s' Z)) :=
              (bisim_B5 t u Z).trans hs'_bis
            exact h1.trans (h2.trans (bisim_B6 _).symm)
          have hs0 : Bisim (.emb (.mult s .zero)) (.emb s) :=
            soundness (ax_star_zero_mult s' .zero)
          have hs0_Z : Bisim (.emb (.mult s .zero)) (.emb Z) := hs0.trans hZ_s.symm
          refine ⟨s, hr_Z.trans (hZ_s.trans hs0.symm), ?_, ?_⟩
          · exact ⟨⟨nfMult_right_compat hs'_nf hs0_Z.symm, trivial,
              congr_right_compat hs'_congr hs0_Z.symm⟩, trivial⟩
          · simp only [s, starDepth_star, starDepth_mult, starDepth_zero] at hs'_depth ⊢
            omega
        · refine ⟨s', hr_Z.trans hs'_bis, hs'_nf, ?_⟩
          simp only [starDepth_mult] at hs'_depth ⊢
          omega
      · -- No such `u` exists: `s = t · W` satisfies disjunct (2).
        have hcongr_p1s2t_W : Congr (.plus p₁ (.mult s₂ t)) W := by
          apply congr_plus hcongr_p₁_W
          apply Congr.mk
          intro v hv hvb
          rcases plusStep_mult_cases hv with ⟨u, hu, rfl⟩ | rfl | ht'
          · exact h_u ⟨u, hu, hvb⟩
          · exact h_loop (hXW.trans (hvb.symm.trans hr_tW.symm))
          · exact hcongr_t_W.not_bisim ht' hvb
        let s : Term A := .mult t W
        have hs0 : Bisim (.emb (.mult s .zero)) (.emb s) :=
          (bisim_B5 t W .zero).trans (bisim_mult (.refl _) hW0)
        refine ⟨s, hr_tW.trans hs0.symm, ?_, ?_⟩
        · refine ⟨⟨nfMult_right_compat hnf_t_W hW0.symm, ?_⟩, trivial⟩
          refine ⟨⟨nfMult_right_compat hnf_p₁_W hW0.symm,
            nfMult_right_compat hnf_s₂_tW (bisim_mult (.refl _) hW0.symm),
            nfMult_right_compat hnf_t_W hW0.symm⟩, trivial,
            congr_right_compat hcongr_p1s2t_W hW0.symm⟩
        · simp only [s, W, starDepth_mult, starDepth_star, starDepth_plus, starDepth_zero]
          omega
    · -- No `t` and no loop: `p₁ * s₂` itself satisfies `NfMult` and `Congr`.
      left
      refine ⟨⟨h_nf_p₁, h_nf_s₂, h_congr_p₁⟩, Congr.mk ?_⟩
      intro u hu hub
      rcases plusStep_star_cases hu with rfl | ⟨t, ht, rfl⟩ | hu₂
      · exact h_loop hub
      · exact h_ex ⟨t, ht, (bisim_B5 t (.star p₁ s₂) r).symm.trans hub⟩
      · exact h_congr_s₂.not_bisim hu₂ hub

/-- Lemma 9 (`lem:congr_mult`, Section 5): given `nfmult(p · q, r)` and `congr(q, r)`, either
there is `s` with `p · (q · r) ↔_b s · r`, `nfmult(s, r)`, `congr(s, r)`, `d(s) ≤ d(p · q)`,
or there is `s` with `r ↔_b s · 0`, `nf(s · 0)`, `d(s) ≤ 1 + d(p · q)`. -/
theorem congr_mult (p q r : Term A) (hnf : NfMult (.mult p q) r) (hc : Congr q r) :
    (∃ s : Term A, Bisim (.emb (.mult p (.mult q r))) (.emb (.mult s r)) ∧
      NfMult s r ∧ Congr s r ∧ starDepth s ≤ starDepth (.mult p q)) ∨
    (∃ s : Term A, Bisim (.emb r) (.emb (.mult s .zero)) ∧
      Nf (.mult s .zero) ∧ starDepth s ≤ 1 + starDepth (.mult p q)) := by
  classical
  -- Strong induction on `n = starDepth p`.
  suffices hmain : ∀ n : ℕ, ∀ p q r : Term A, starDepth p ≤ n →
      NfMult (.mult p q) r → Congr q r →
      (∃ s : Term A, Bisim (.emb (.mult p (.mult q r))) (.emb (.mult s r)) ∧
        NfMult s r ∧ Congr s r ∧ starDepth s ≤ starDepth (.mult p q)) ∨
      (∃ s : Term A, Bisim (.emb r) (.emb (.mult s .zero)) ∧
        Nf (.mult s .zero) ∧ starDepth s ≤ 1 + starDepth (.mult p q)) from
    hmain (starDepth p) p q r (le_refl _) hnf hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_d =>
    intro p
    induction p with
    | zero =>
      intro q r _ _ _
      left
      refine ⟨.zero, (bisim_B7 _).trans (bisim_B7 r).symm, trivial, congr_zero r, ?_⟩
      simp only [starDepth_zero, Nat.zero_le]
    | act a =>
      intro q r _ hnf hc
      left
      by_cases hqr : Bisim (.emb (.mult q r)) (.emb r)
      · refine ⟨.act a, bisim_mult (.refl _) hqr, trivial, congr_act a r, ?_⟩
        simp only [starDepth_act, Nat.zero_le]
      · refine ⟨.mult (.act a) q, (bisim_B5 (.act a) q r).symm, ⟨trivial, hnf.2⟩, ?_, le_refl _⟩
        apply Congr.mk
        intro t ht
        rcases plusStep_act_mult_iff.mp ht with rfl | hqt
        · exact hqr
        · exact hc.not_bisim hqt
    | plus p₁ p₂ ih₁ ih₂ =>
      intro q r hd hnf hc
      have hd₁ : starDepth p₁ ≤ n := le_trans (le_max_left _ _) hd
      have hd₂ : starDepth p₂ ≤ n := le_trans (le_max_right _ _) hd
      rcases ih₁ q r hd₁ ⟨hnf.1.1, hnf.2⟩ hc with
        ⟨s₁, hs₁_bis, hs₁_nf, hs₁_c, hs₁_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
      · rcases ih₂ q r hd₂ ⟨hnf.1.2, hnf.2⟩ hc with
          ⟨s₂, hs₂_bis, hs₂_nf, hs₂_c, hs₂_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
        · left
          refine ⟨.plus s₁ s₂, ?_, ⟨hs₁_nf, hs₂_nf⟩, congr_plus hs₁_c hs₂_c, ?_⟩
          · exact (bisim_B4 p₁ p₂ (.mult q r)).trans
              ((bisim_plus hs₁_bis hs₂_bis).trans (bisim_B4 s₁ s₂ r).symm)
          · simp only [starDepth_plus, starDepth_mult] at hs₁_d hs₂_d ⊢
            omega
        · right
          refine ⟨s, hs_bis, hs_nf, ?_⟩
          simp only [starDepth_plus, starDepth_mult] at hs_d ⊢
          omega
      · right
        refine ⟨s, hs_bis, hs_nf, ?_⟩
        simp only [starDepth_plus, starDepth_mult] at hs_d ⊢
        omega
    | mult p₁ p₂ ih₁ ih₂ =>
      intro q r hd hnf hc
      have hd₁ : starDepth p₁ ≤ n := le_trans (le_max_left _ _) hd
      have hd₂ : starDepth p₂ ≤ n := le_trans (le_max_right _ _) hd
      rcases ih₂ q r hd₂ ⟨hnf.1.2, hnf.2⟩ hc with
        ⟨s₂, hs₂_bis, hs₂_nf, hs₂_c, hs₂_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
      · have hnf₁ : NfMult (.mult p₁ s₂) r :=
          ⟨nfMult_right_compat hnf.1.1 hs₂_bis, hs₂_nf⟩
        rcases ih₁ s₂ r hd₁ hnf₁ hs₂_c with
          ⟨s, hs_bis, hs_nf, hs_c, hs_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
        · left
          refine ⟨s, (bisim_B5 p₁ p₂ (.mult q r)).trans
            ((bisim_mult (.refl _) hs₂_bis).trans hs_bis), hs_nf, hs_c, ?_⟩
          simp only [starDepth_mult] at hs₂_d hs_d ⊢
          omega
        · right
          refine ⟨s, hs_bis, hs_nf, ?_⟩
          simp only [starDepth_mult] at hs₂_d hs_d ⊢
          omega
      · right
        refine ⟨s, hs_bis, hs_nf, ?_⟩
        simp only [starDepth_mult] at hs_d ⊢
        omega
    | star p₁ p₂ _ ih₂ =>
      intro q r hd hnf hc
      have hd₁ : starDepth p₁ < n := by
        simp only [starDepth_star] at hd
        omega
      have hd₂ : starDepth p₂ ≤ n := le_trans (le_max_right _ _) hd
      rcases ih₂ q r hd₂ ⟨hnf.1.2.1, hnf.2⟩ hc with
        ⟨s₂, hs₂_bis, hs₂_nf, hs₂_c, hs₂_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
      · have hstar_eq : Bisim (.emb (.mult (.star p₁ p₂) (.mult q r)))
            (.emb (.mult (.star p₁ s₂) r)) :=
          (bisim_BKS2 p₁ p₂ (.mult q r)).trans <|
            (bisim_star (.refl _) hs₂_bis).trans (bisim_BKS2 p₁ s₂ r).symm
        have h_nf_p₁ : NfMult p₁ (.mult (.star p₁ s₂) r) :=
          nfMult_right_compat hnf.1.1 hstar_eq
        have h_congr_p₁ : Congr p₁ (.mult (.star p₁ s₂) r) :=
          congr_right_compat hnf.1.2.2 hstar_eq
        rcases congr_star_step h_nf_p₁ h_congr_p₁ hs₂_nf hs₂_c
            (fun t u Z hdt => ih_d (starDepth p₁) hd₁ t u Z hdt) with
          ⟨h_nf_st, h_c_st⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
        · left
          refine ⟨.star p₁ s₂, hstar_eq, h_nf_st, h_c_st, ?_⟩
          simp only [starDepth_star, starDepth_mult] at hs₂_d ⊢
          omega
        · right
          refine ⟨s, hs_bis, hs_nf, ?_⟩
          simp only [starDepth_star, starDepth_mult] at hs₂_d hs_d ⊢
          omega
      · right
        refine ⟨s, hs_bis, hs_nf, ?_⟩
        simp only [starDepth_star, starDepth_mult] at hs_d ⊢
        omega

/-- Lemma 10 (`lem:congr_ex`, Section 5): given `nfmult(p, r)`, either there is `q` with
`p · r ↔_b q · r`, `nfmult(q, r)`, `congr(q, r)`, `d(q) ≤ d(p)`, or there is `q` with
`r ↔_b q · 0`, `nf(q · 0)`, `d(q) ≤ 1 + d(p)`. -/
theorem congr_ex (p r : Term A) (hnf : NfMult p r) :
    (∃ q : Term A, Bisim (.emb (.mult p r)) (.emb (.mult q r)) ∧
      NfMult q r ∧ Congr q r ∧ starDepth q ≤ starDepth p) ∨
    (∃ q : Term A, Bisim (.emb r) (.emb (.mult q .zero)) ∧
      Nf (.mult q .zero) ∧ starDepth q ≤ 1 + starDepth p) := by
  induction p generalizing r with
  | zero =>
    left
    exact ⟨.zero, .refl _, trivial, congr_zero r, le_refl _⟩
  | act a =>
    left
    exact ⟨.act a, .refl _, trivial, congr_act a r, le_refl _⟩
  | plus p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ r hnf.1 with ⟨q₁, hq₁_bis, hq₁_nf, hq₁_c, hq₁_d⟩ | ⟨q, hq_bis, hq_nf, hq_d⟩
    · rcases ih₂ r hnf.2 with ⟨q₂, hq₂_bis, hq₂_nf, hq₂_c, hq₂_d⟩ | ⟨q, hq_bis, hq_nf, hq_d⟩
      · left
        refine ⟨.plus q₁ q₂, ?_, ⟨hq₁_nf, hq₂_nf⟩, congr_plus hq₁_c hq₂_c, ?_⟩
        · exact (bisim_B4 p₁ p₂ r).trans
            ((bisim_plus hq₁_bis hq₂_bis).trans (bisim_B4 q₁ q₂ r).symm)
        · simp only [starDepth_plus] at hq₁_d hq₂_d ⊢
          omega
      · right
        refine ⟨q, hq_bis, hq_nf, ?_⟩
        simp only [starDepth_plus] at hq_d ⊢
        omega
    · right
      refine ⟨q, hq_bis, hq_nf, ?_⟩
      simp only [starDepth_plus] at hq_d ⊢
      omega
  | mult p₁ p₂ _ ih₂ =>
    rcases ih₂ r hnf.2 with ⟨q₂, hq₂_bis, hq₂_nf, hq₂_c, hq₂_d⟩ | ⟨q, hq_bis, hq_nf, hq_d⟩
    · have hnf₁ : NfMult (.mult p₁ q₂) r :=
        ⟨nfMult_right_compat hnf.1 hq₂_bis, hq₂_nf⟩
      rcases congr_mult p₁ q₂ r hnf₁ hq₂_c with
        ⟨s, hs_bis, hs_nf, hs_c, hs_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
      · left
        refine ⟨s, (bisim_B5 p₁ p₂ r).trans
          ((bisim_mult (.refl _) hq₂_bis).trans hs_bis), hs_nf, hs_c, ?_⟩
        simp only [starDepth_mult] at hq₂_d hs_d ⊢
        omega
      · right
        refine ⟨s, hs_bis, hs_nf, ?_⟩
        simp only [starDepth_mult] at hq₂_d hs_d ⊢
        omega
    · right
      refine ⟨q, hq_bis, hq_nf, ?_⟩
      simp only [starDepth_mult] at hq_d ⊢
      omega
  | star p₁ p₂ _ ih₂ =>
    rcases ih₂ r hnf.2.1 with ⟨s₂, hs₂_bis, hs₂_nf, hs₂_c, hs₂_d⟩ | ⟨q, hq_bis, hq_nf, hq_d⟩
    · have hstar_eq : Bisim (.emb (.mult (.star p₁ p₂) r)) (.emb (.mult (.star p₁ s₂) r)) :=
        (bisim_BKS2 p₁ p₂ r).trans <|
          (bisim_star (.refl _) hs₂_bis).trans (bisim_BKS2 p₁ s₂ r).symm
      have h_nf_p₁ : NfMult p₁ (.mult (.star p₁ s₂) r) :=
        nfMult_right_compat hnf.1 hstar_eq
      have h_congr_p₁ : Congr p₁ (.mult (.star p₁ s₂) r) :=
        congr_right_compat hnf.2.2 hstar_eq
      rcases congr_star_step h_nf_p₁ h_congr_p₁ hs₂_nf hs₂_c
          (fun t u Z _ => congr_mult t u Z) with
        ⟨h_nf_st, h_c_st⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
      · left
        refine ⟨.star p₁ s₂, hstar_eq, h_nf_st, h_c_st, ?_⟩
        simp only [starDepth_star] at hs₂_d ⊢
        omega
      · right
        refine ⟨s, hs_bis, hs_nf, ?_⟩
        simp only [starDepth_star] at hs₂_d hs_d ⊢
        omega
    · right
      refine ⟨q, hq_bis, hq_nf, ?_⟩
      simp only [starDepth_star] at hq_d ⊢
      omega

/-- Lemma 11 (`lem:nf_mult_ex`, Section 5): for all `p, r ∈ T`, there exists `q ∈ T` such that
`p · r ↔_b q · r`, `nfmult(q, r)`, and `d(q) ≤ d(p)`. -/
theorem nf_mult_ex (p r : Term A) :
    ∃ q : Term A, Bisim (.emb (.mult p r)) (.emb (.mult q r)) ∧
      NfMult q r ∧ starDepth q ≤ starDepth p := by
  induction p generalizing r with
  | zero => exact ⟨.zero, .refl _, trivial, le_refl _⟩
  | act a => exact ⟨.act a, .refl _, trivial, le_refl _⟩
  | plus p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_bis, hq₁_nf, hq₁_d⟩ := ih₁ r
    obtain ⟨q₂, hq₂_bis, hq₂_nf, hq₂_d⟩ := ih₂ r
    refine ⟨.plus q₁ q₂, ?_, ⟨hq₁_nf, hq₂_nf⟩, ?_⟩
    · exact (bisim_B4 p₁ p₂ r).trans
        ((bisim_plus hq₁_bis hq₂_bis).trans (bisim_B4 q₁ q₂ r).symm)
    · simp only [starDepth_plus] at hq₁_d hq₂_d ⊢
      omega
  | mult p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₂, hq₂_bis, hq₂_nf, hq₂_d⟩ := ih₂ r
    obtain ⟨q₁, hq₁_bis, hq₁_nf, hq₁_d⟩ := ih₁ (.mult q₂ r)
    refine ⟨.mult q₁ q₂, ?_, ⟨hq₁_nf, hq₂_nf⟩, ?_⟩
    · exact (bisim_B5 p₁ p₂ r).trans <|
        (bisim_mult (.refl _) hq₂_bis).trans (hq₁_bis.trans (bisim_B5 q₁ q₂ r).symm)
    · simp only [starDepth_mult] at hq₁_d hq₂_d ⊢
      omega
  | star p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₂, hq₂_bis, hq₂_nf, hq₂_d⟩ := ih₂ r
    have hst_q₂ : Bisim (.emb (.mult (.star p₁ p₂) r)) (.emb (.mult (.star p₁ q₂) r)) :=
      (bisim_BKS2 p₁ p₂ r).trans <|
        (bisim_star (.refl _) hq₂_bis).trans (bisim_BKS2 p₁ q₂ r).symm
    obtain ⟨q₁, hq₁_bis, hq₁_nf, hq₁_d⟩ := ih₁ (.mult (.star p₁ q₂) r)
    rcases congr_ex q₁ (.mult (.star p₁ q₂) r) hq₁_nf with
      ⟨s, hs_bis, hs_nf, hs_c, hs_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
    · have hst_s : Bisim (.emb (.mult (.star p₁ q₂) r)) (.emb (.mult (.star s q₂) r)) := by
        have h1 : Bisim (.emb (.mult (.star p₁ q₂) r)) (.emb (.star s (.mult q₂ r))) := by
          apply rsp_sound
          have hunf : Bisim (.emb (.mult (.star p₁ q₂) r))
              (.emb (.plus (.mult p₁ (.mult (.star p₁ q₂) r)) (.mult q₂ r))) :=
            soundness (ax_star_mult_unfold p₁ q₂ r)
          exact hunf.trans (bisim_plus (hq₁_bis.trans hs_bis) (.refl _))
        exact h1.trans (bisim_BKS2 s q₂ r).symm
      refine ⟨.star s q₂, hst_q₂.trans hst_s, ?_, ?_⟩
      · exact ⟨nfMult_right_compat hs_nf hst_s, hq₂_nf, congr_right_compat hs_c hst_s⟩
      · simp only [starDepth_star] at hq₁_d hq₂_d hs_d ⊢
        omega
    · have h0r : Bisim (.emb .zero) (.emb (.mult .zero r)) := (bisim_B7 r).symm
      have hs0r : Bisim (.emb (.mult s .zero)) (.emb (.mult (.mult s .zero) r)) :=
        (bisim_mult (.refl _) h0r).trans (bisim_B5 s .zero r).symm
      refine ⟨.mult s .zero, hst_q₂.trans (hs_bis.trans hs0r), ?_, ?_⟩
      · exact ⟨nfMult_right_compat hs_nf.1 h0r, trivial⟩
      · simp only [starDepth_mult, starDepth_zero, starDepth_star] at hq₁_d hs_d ⊢
        omega

/-- Lemma 12 (`lem:normalization`, Section 5): every process term `p ∈ T` has a bisimilar
normal form `q ∈ T` with non-increased star-nesting depth `d(q) ≤ d(p)`. -/
theorem normalization (p : Term A) :
    ∃ q : Term A, Bisim (.emb p) (.emb q) ∧ Nf q ∧ starDepth q ≤ starDepth p := by
  induction p with
  | zero => exact ⟨.zero, .refl _, trivial, le_refl _⟩
  | act a => exact ⟨.act a, .refl _, trivial, le_refl _⟩
  | plus p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_bis, hq₁_nf, hq₁_d⟩ := ih₁
    obtain ⟨q₂, hq₂_bis, hq₂_nf, hq₂_d⟩ := ih₂
    refine ⟨.plus q₁ q₂, bisim_plus hq₁_bis hq₂_bis, ⟨hq₁_nf, hq₂_nf⟩, ?_⟩
    simp only [starDepth_plus] at hq₁_d hq₂_d ⊢
    omega
  | mult p₁ p₂ _ ih₂ =>
    obtain ⟨q₂, hq₂_bis, hq₂_nf, hq₂_d⟩ := ih₂
    obtain ⟨q₁, hq₁_bis, hq₁_nf, hq₁_d⟩ := nf_mult_ex p₁ q₂
    refine ⟨.mult q₁ q₂, (bisim_mult (.refl _) hq₂_bis).trans hq₁_bis, ⟨hq₁_nf, hq₂_nf⟩, ?_⟩
    simp only [starDepth_mult] at hq₁_d hq₂_d ⊢
    omega
  | star p₁ p₂ _ ih₂ =>
    obtain ⟨q₂, hq₂_bis, hq₂_nf, hq₂_d⟩ := ih₂
    have hst_q₂ : Bisim (.emb (.star p₁ p₂)) (.emb (.star p₁ q₂)) :=
      bisim_star (.refl _) hq₂_bis
    obtain ⟨q₁, hq₁_bis, hq₁_nf, hq₁_d⟩ := nf_mult_ex p₁ (.star p₁ q₂)
    rcases congr_ex q₁ (.star p₁ q₂) hq₁_nf with
      ⟨s, hs_bis, hs_nf, hs_c, hs_d⟩ | ⟨s, hs_bis, hs_nf, hs_d⟩
    · have hst_s : Bisim (.emb (.star p₁ q₂)) (.emb (.star s q₂)) := by
        apply rsp_sound
        exact (bisim_BKS1 p₁ q₂).symm.trans (bisim_plus (hq₁_bis.trans hs_bis) (.refl _))
      refine ⟨.star s q₂, hst_q₂.trans hst_s, ?_, ?_⟩
      · exact ⟨nfMult_right_compat hs_nf hst_s, hq₂_nf, congr_right_compat hs_c hst_s⟩
      · simp only [starDepth_star] at hq₁_d hq₂_d hs_d ⊢
        omega
    · refine ⟨.mult s .zero, hst_q₂.trans hs_bis, hs_nf, ?_⟩
      simp only [starDepth_mult, starDepth_zero, starDepth_star] at hq₁_d hs_d ⊢
      omega

end CongruenceExistence

end Papers.arxiv_2111_11144

end
