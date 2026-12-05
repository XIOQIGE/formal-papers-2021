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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2111_11144.Defs
public import Papers.arxiv_2111_11144.Normalization
public import Papers.arxiv_2111_11144.Summation

import Papers.arxiv_2111_11144.Soundness

/-!
# Completeness of the 1-Free Kleene Star Axiom System

This module formalizes Section 6 and the main theorem of Allan van Hulst, *A Complete Axiom
System for 1-Free Kleene Star Expressions under Bisimilarity: An Elementary Proof*
(`arXiv:2111.11144`).

## Main definitions

- `Tail p M`: `M` is a tail of `p` (`∃ q, p ⟶* q ∧ ∀ (a, u) ∈ M, q -(a)-> u`).
- `Next p`: `p` is next-provable (`∀ a u v, p -(a)-> u → u ↔_b v → teq(u, v)`).
- `DepthIH A n`: strong induction hypothesis for completeness on terms of star-nesting depth `< n`.
- `Obl p q r`: the proof obligation predicate `obl(p, q, r)` of Section 6.

## Main results

- `core` (`lem:core`): completeness for two star-sum forms sharing `p * q`.
- `complete_split` (`lem:complete_split`): `obl(p, q, s) → obl(p, q, r · s)`.
- `complete` (`lem:complete`): `obl(p, q, r)` holds unconditionally for all `p, q, r ∈ T`.
- `towards_split` (`lem:towards_split`): completeness for `p · r` under `nf(p · r)`, `next(r)`,
  and the depth induction hypothesis.
- `towards` (`lem:towards`): completeness for `p` under `nf(p)` and the depth induction hypothesis.
- `completeness` (`thm:completeness` and Section 2 Theorem): for all `p, q ∈ T`,
  `p ↔_b q → p = q`.
- `bisim_iff_ax`: combined soundness and completeness, `p ↔_b q ↔ p = q`.
-/

public section

namespace Papers.arxiv_2111_11144

universe u

/-- `M` is a tail of `p` (`tail(p, M)`, Section 6): there exists `q ∈ T` such that `p ⟶* q`
and every `(a, u) ∈ M` is a transition `q -(a)-> u`. -/
def Tail {A : Type u} (p : Term A) (M : Finset (A × Value A)) : Prop :=
  ∃ q : Term A, MultiStep p q ∧ ∀ x ∈ M, Step (.emb q) x.1 x.2

/-- A term `p` is next-provable (`next(p)`, Section 6) if every transition `p -(a)-> u` and
every `v ∈ V` with `u ↔_b v` satisfy `teq(u, v)`. -/
def Next {A : Type u} (p : Term A) : Prop :=
  ∀ (a : A) (u v : Value A), Step (.emb p) a u → Bisim u v → Teq u v

/-- Strong depth-induction hypothesis for completeness: for all `x, y ∈ T` with `d(x) < n`,
`x ↔_b y` implies `x = y`. -/
def DepthIH (A : Type u) (n : ℕ) : Prop :=
  ∀ x y : Term A, starDepth x < n → Bisim (.emb x) (.emb y) → Ax x y

/-- Proof obligation predicate `obl(p, q, r)` (Section 6). -/
def Obl {A : Type u} (p q r : Term A) : Prop :=
  ∀ (M N : Finset (A × Value A)),
    Bisim (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N))) (.emb r) →
    Tail p M →
    Next (sigma N) →
    Next q →
    Nf (.star p q) →
    DepthIH A (starDepth (.star p q)) →
    Ax (.plus (.mult (sigma M) (.star p q)) (sigma N)) r

section CompletenessHelpers

variable {A : Type u}

/-- Constructor for `Tail p M`. -/
theorem Tail.mk {p : Term A} {M : Finset (A × Value A)}
    (q : Term A) (hmq : MultiStep p q) (hstep : ∀ x ∈ M, Step (.emb q) x.1 x.2) :
    Tail p M :=
  ⟨q, hmq, hstep⟩

/-- `Tail` is downward closed under subset inclusion. -/
theorem Tail.mono {p : Term A} {M₁ M₂ : Finset (A × Value A)}
    (hsub : M₁ ⊆ M₂) (h : Tail p M₂) : Tail p M₁ := by
  obtain ⟨q, hmq, hstep⟩ := h
  exact ⟨q, hmq, fun x hx => hstep x (hsub hx)⟩

/-- Constructor for `Next p`. -/
theorem Next.mk {p : Term A}
    (h : ∀ (a : A) (u v : Value A), Step (.emb p) a u → Bisim u v → Teq u v) : Next p :=
  h

/-- `Next` is preserved by transition-set equality. -/
theorem Next.of_step_iff {p q : Term A}
    (hstep : ∀ a u, Step (.emb p) a u ↔ Step (.emb q) a u) (hp : Next p) : Next q :=
  fun a u v hqu hbis => hp a u v ((hstep a u).mpr hqu) hbis

/-- `Next (sigma N)` is downward closed under subset inclusion. -/
theorem Next.sigma_mono {N₁ N₂ : Finset (A × Value A)}
    (hsub : N₁ ⊆ N₂) (h : Next (sigma N₂)) : Next (sigma N₁) := by
  intro a u v hstep hbis
  rw [step_sigma_iff] at hstep
  exact h a u v (step_sigma_iff.mpr (hsub hstep)) hbis

/-- Deadlock `0` is vacuously next-provable. -/
theorem next_zero : Next (.zero : Term A) :=
  fun _ _ _ h _ => (not_step_zero h).elim

/-- Any next-provable term `p` bisimilar to `q` is axiomatically equal to `q`. -/
theorem ax_of_next_bisim {p q : Term A} (hp : Next p) (hbis : Bisim (.emb p) (.emb q)) :
    Ax p q := by
  apply next_ax
  · intro a p' hp'
    obtain ⟨q', hq', hb'⟩ := hbis.follow_fst hp'
    exact ⟨q', hq', hp a p' q' hp' hb'⟩
  · intro a q' hq'
    obtain ⟨p', hp', hb'⟩ := hbis.follow_snd hq'
    exact ⟨p', hp', hp a p' q' hp' hb'⟩

/-- Constructor for `DepthIH A n`. -/
theorem DepthIH.mk {n : ℕ}
    (h : ∀ x y : Term A, starDepth x < n → Bisim (.emb x) (.emb y) → Ax x y) :
    DepthIH A n :=
  h

/-- `DepthIH` is downward closed in the depth bound `n`. -/
theorem DepthIH.mono {m n : ℕ} (hmn : m ≤ n) (h : DepthIH A n) : DepthIH A m :=
  fun x y hdx hbis => h x y (lt_of_lt_of_le hdx hmn) hbis

/-- Splitting a star-sum form `σ(M) · (p * q) + σ(N)` bisimilar to a sum `t₁ + t₂` into
covering subsets `M₁, M₂ ⊆ M` and `N₁, N₂ ⊆ N` bisimilar to `t₁` and `t₂` respectively. -/
private theorem split_sum_bisim {p q t₁ t₂ : Term A} {M N : Finset (A × Value A)}
    (hbis : Bisim (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N)))
      (.emb (.plus t₁ t₂))) :
    ∃ M₁ M₂ N₁ N₂ : Finset (A × Value A),
      M₁ ⊆ M ∧ M₂ ⊆ M ∧ N₁ ⊆ N ∧ N₂ ⊆ N ∧
      (∀ x, x ∈ M ↔ x ∈ M₁ ∨ x ∈ M₂) ∧
      (∀ x, x ∈ N ↔ x ∈ N₁ ∨ x ∈ N₂) ∧
      Bisim (.emb (.plus (.mult (sigma M₁) (.star p q)) (sigma N₁))) (.emb t₁) ∧
      Bisim (.emb (.plus (.mult (sigma M₂) (.star p q)) (sigma N₂))) (.emb t₂) := by
  classical
  let M₁ := M.filter fun x ↦ ∃ v, Step (.emb t₁) x.1 v ∧ Bisim (multV x.2 (.star p q)) v
  let M₂ := M.filter fun x ↦ ∃ v, Step (.emb t₂) x.1 v ∧ Bisim (multV x.2 (.star p q)) v
  let N₁ := N.filter fun x ↦ ∃ v, Step (.emb t₁) x.1 v ∧ Bisim x.2 v
  let N₂ := N.filter fun x ↦ ∃ v, Step (.emb t₂) x.1 v ∧ Bisim x.2 v
  have hM_cov : ∀ x, x ∈ M ↔ x ∈ M₁ ∨ x ∈ M₂ := by
    intro ⟨a, u⟩
    constructor
    · intro hx
      have hst : Step (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N))) a
          (multV u (.star p q)) :=
        .plus_left (step_sigma_mult_iff.mpr ⟨u, hx, rfl⟩)
      obtain ⟨v, hv, hbv⟩ := hbis.follow_fst hst
      cases hv with
      | plus_left h₁ => exact .inl (Finset.mem_filter.mpr ⟨hx, v, h₁, hbv⟩)
      | plus_right h₂ => exact .inr (Finset.mem_filter.mpr ⟨hx, v, h₂, hbv⟩)
    · rintro (h₁ | h₂)
      · exact (Finset.mem_filter.mp h₁).1
      · exact (Finset.mem_filter.mp h₂).1
  have hN_cov : ∀ x, x ∈ N ↔ x ∈ N₁ ∨ x ∈ N₂ := by
    intro ⟨a, u⟩
    constructor
    · intro hx
      have hst : Step (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N))) a u :=
        .plus_right (step_sigma_iff.mpr hx)
      obtain ⟨v, hv, hbv⟩ := hbis.follow_fst hst
      cases hv with
      | plus_left h₁ => exact .inl (Finset.mem_filter.mpr ⟨hx, v, h₁, hbv⟩)
      | plus_right h₂ => exact .inr (Finset.mem_filter.mpr ⟨hx, v, h₂, hbv⟩)
    · rintro (h₁ | h₂)
      · exact (Finset.mem_filter.mp h₁).1
      · exact (Finset.mem_filter.mp h₂).1
  have hbis₁ : Bisim (.emb (.plus (.mult (sigma M₁) (.star p q)) (sigma N₁))) (.emb t₁) := by
    apply bisim_next
    · intro a w hw
      cases hw with
      | plus_left hm =>
        obtain ⟨u, hu, rfl⟩ := step_sigma_mult_iff.mp hm
        exact (Finset.mem_filter.mp hu).2
      | plus_right hn =>
        exact (Finset.mem_filter.mp (step_sigma_iff.mp hn)).2
    · intro a v hv
      obtain ⟨w, hw, hbw⟩ := hbis.follow_snd (.plus_left hv)
      cases hw with
      | plus_left hm =>
        obtain ⟨u, hu, rfl⟩ := step_sigma_mult_iff.mp hm
        exact ⟨multV u (.star p q),
          .plus_left (step_sigma_mult_iff.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, v, hv, hbw⟩, rfl⟩),
          hbw⟩
      | plus_right hn =>
        have hmem := step_sigma_iff.mp hn
        exact ⟨w, .plus_right (step_sigma_iff.mpr (Finset.mem_filter.mpr ⟨hmem, v, hv, hbw⟩)), hbw⟩
  have hbis₂ : Bisim (.emb (.plus (.mult (sigma M₂) (.star p q)) (sigma N₂))) (.emb t₂) := by
    apply bisim_next
    · intro a w hw
      cases hw with
      | plus_left hm =>
        obtain ⟨u, hu, rfl⟩ := step_sigma_mult_iff.mp hm
        exact (Finset.mem_filter.mp hu).2
      | plus_right hn =>
        exact (Finset.mem_filter.mp (step_sigma_iff.mp hn)).2
    · intro a v hv
      obtain ⟨w, hw, hbw⟩ := hbis.follow_snd (.plus_right hv)
      cases hw with
      | plus_left hm =>
        obtain ⟨u, hu, rfl⟩ := step_sigma_mult_iff.mp hm
        exact ⟨multV u (.star p q),
          .plus_left (step_sigma_mult_iff.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, v, hv, hbw⟩, rfl⟩),
          hbw⟩
      | plus_right hn =>
        have hmem := step_sigma_iff.mp hn
        exact ⟨w, .plus_right (step_sigma_iff.mpr (Finset.mem_filter.mpr ⟨hmem, v, hv, hbw⟩)), hbw⟩
  exact ⟨M₁, M₂, N₁, N₂, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _, hM_cov, hN_cov, hbis₁, hbis₂⟩

/-- Recombining two split star-sum axiomatic equalities into
`σ(M) · (p * q) + σ(N) = t₁ + t₂`. -/
private theorem ax_sum_of_split {p q t₁ t₂ : Term A} {M M₁ M₂ N N₁ N₂ : Finset (A × Value A)}
    (hM : ∀ x, x ∈ M ↔ x ∈ M₁ ∨ x ∈ M₂)
    (hN : ∀ x, x ∈ N ↔ x ∈ N₁ ∨ x ∈ N₂)
    (h₁ : Ax (.plus (.mult (sigma M₁) (.star p q)) (sigma N₁)) t₁)
    (h₂ : Ax (.plus (.mult (sigma M₂) (.star p q)) (sigma N₂)) t₂) :
    Ax (.plus (.mult (sigma M) (.star p q)) (sigma N)) (.plus t₁ t₂) := by
  have hMu : Ax (.mult (sigma M) (.star p q))
      (.plus (.mult (sigma M₁) (.star p q)) (.mult (sigma M₂) (.star p q))) :=
    (ax_mult_left (.star p q) (ax_sigma_union_of_mem_iff hM)).trans
      (Ax.B4 (sigma M₁) (sigma M₂) (.star p q))
  have hNu : Ax (sigma N) (.plus (sigma N₁) (sigma N₂)) :=
    ax_sigma_union_of_mem_iff hN
  exact (Ax.comp_plus hMu hNu).trans <|
    (ax_plus_interchange _ _ _ _).trans (Ax.comp_plus h₁ h₂)

/-- Helper step for `core`: if a transition of `σ(M) · (p * q) + σ(N)` matches a bisimilar
transition of `σ(K) · (p * q) + σ(L)`, then the targets are `Teq`-related. -/
private theorem core_step {M N K L : Finset (A × Value A)} {p q : Term A}
    {a : A} {u v : Value A}
    (htM : Tail p M) (htK : Tail p K)
    (hnN : Next (sigma N)) (hnL : Next (sigma L))
    (hnf : Nf (.star p q)) (hih : DepthIH A (starDepth (.star p q)))
    (hu : Step (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N))) a u)
    (hv : Step (.emb (.plus (.mult (sigma K) (.star p q)) (sigma L))) a v)
    (hbis : Bisim u v) :
    Teq u v := by
  cases hu with
  | plus_right huN => exact hnN a u v huN hbis
  | plus_left huM =>
    cases hv with
    | plus_right hvL => exact (hnL a v u hvL hbis.symm).symm
    | plus_left hvK =>
      obtain ⟨u₀, hu₀, rfl⟩ := step_sigma_mult_iff.mp huM
      obtain ⟨v₀, hv₀, rfl⟩ := step_sigma_mult_iff.mp hvK
      obtain ⟨qM, hqM_ms, hqM_step⟩ := htM
      obtain ⟨qK, hqK_ms, hqK_step⟩ := htK
      have hu₀_st : Step (.emb qM) a u₀ := hqM_step (a, u₀) hu₀
      have hv₀_st : Step (.emb qK) a v₀ := hqK_step (a, v₀) hv₀
      have hcongr : Congr p (.star p q) := hnf.2.2
      cases u₀ with
      | term =>
        cases v₀ with
        | term => exact Ax.refl (.star p q)
        | emb p'' =>
          have hp'' : PlusStep p p'' := hqK_ms.to_plusStep_of_step hv₀_st
          exact (hcongr.not_bisim hp'' hbis.symm).elim
      | emb p' =>
        have hp' : PlusStep p p' := hqM_ms.to_plusStep_of_step hu₀_st
        cases v₀ with
        | term =>
          exact (hcongr.not_bisim hp' hbis).elim
        | emb p'' =>
          have hp'' : PlusStep p p'' := hqK_ms.to_plusStep_of_step hv₀_st
          have hbis_p : Bisim (.emb p') (.emb p'') :=
            congruence hbis (congr_of_plusStep hcongr hp') (congr_of_plusStep hcongr hp'')
          have hdp' : starDepth p' < starDepth (.star p q) := by
            have hle : starDepth p' ≤ starDepth p := starDepth_le_of_plusStep hp'
            simp only [starDepth_star]
            omega
          exact ax_mult_left (.star p q) (hih p' p'' hdp' hbis_p)

/-- Lemma 13 (`lem:core`, Section 6): under `tail(p, M)`, `tail(p, K)`, `next(σ(N))`,
`next(σ(L))`, `nf(p * q)`, and the depth induction hypothesis at `d(p * q)`, bisimilarity of
`σ(M) · (p * q) + σ(N)` and `σ(K) · (p * q) + σ(L)` implies axiomatic equality. -/
theorem core {M N K L : Finset (A × Value A)} {p q : Term A}
    (htM : Tail p M) (htK : Tail p K)
    (hnN : Next (sigma N)) (hnL : Next (sigma L))
    (hnf : Nf (.star p q))
    (hih : DepthIH A (starDepth (.star p q)))
    (hbis : Bisim (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N)))
      (.emb (.plus (.mult (sigma K) (.star p q)) (sigma L)))) :
    Ax (.plus (.mult (sigma M) (.star p q)) (sigma N))
      (.plus (.mult (sigma K) (.star p q)) (sigma L)) := by
  apply next_ax
  · intro a u hu
    obtain ⟨v, hv, hbv⟩ := hbis.follow_fst hu
    exact ⟨v, hv, core_step htM htK hnN hnL hnf hih hu hv hbv⟩
  · intro a v hv
    obtain ⟨u, hu, hbu⟩ := hbis.follow_snd hv
    exact ⟨u, hu, core_step htM htK hnN hnL hnf hih hu hv hbu⟩

/-- Helper for `complete_split` (case `r = a`): resolving `Teq u (emb s)` from `Obl p q s`. -/
private theorem complete_split_act_step {p q s : Term A} {M N : Finset (A × Value A)}
    {a : A} {u : Value A}
    (hobl : Obl p q s)
    (htM : Tail p M) (hnN : Next (sigma N)) (hnq : Next q)
    (hnf : Nf (.star p q)) (hih : DepthIH A (starDepth (.star p q)))
    (hu : Step (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N))) a u)
    (hbis : Bisim u (.emb s)) :
    Teq u (.emb s) := by
  cases hu with
  | plus_right huN => exact hnN a u (.emb s) huN hbis
  | plus_left huM =>
    obtain ⟨u₀, hu₀, rfl⟩ := step_sigma_mult_iff.mp huM
    obtain ⟨qM, hqM_ms, hqM_step⟩ := htM
    have hu₀_st : Step (.emb qM) a u₀ := hqM_step (a, u₀) hu₀
    cases u₀ with
    | term =>
      obtain ⟨M₁, hpM₁, hsM₁⟩ := summation p
      obtain ⟨N₁, hqN₁, hsN₁⟩ := summation q
      have hax : Ax (.star p q) (.plus (.mult (sigma M₁) (.star p q)) (sigma N₁)) :=
        (Ax.symm (Ax.BKS1 p q)).trans (Ax.comp_plus (ax_mult_left (.star p q) hpM₁) hqN₁)
      have htail₁ : Tail p M₁ := ⟨p, .refl, fun x hx => (hsM₁ x.1 x.2).mpr hx⟩
      have hnext₁ : Next (sigma N₁) :=
        Next.of_step_iff (fun b w => (hsN₁ b w).trans step_sigma_iff.symm) hnq
      have hres := hobl M₁ N₁ ((soundness hax).symm.trans hbis) htail₁ hnext₁ hnq hnf hih
      exact hax.trans hres
    | emb p' =>
      obtain ⟨M₁, hp'M₁, hsM₁⟩ := summation p'
      have hax : Ax (.mult p' (.star p q))
          (.plus (.mult (sigma M₁) (.star p q)) (sigma ∅)) := by
        rw [sigma_empty]
        exact (ax_mult_left (.star p q) hp'M₁).trans (Ax.symm (Ax.B6 _))
      have htail₁ : Tail p M₁ :=
        ⟨p', .tail hqM_ms ⟨a, hu₀_st⟩, fun x hx => (hsM₁ x.1 x.2).mpr hx⟩
      have hnext₁ : Next (sigma (∅ : Finset (A × Value A))) := by
        rw [sigma_empty]
        exact next_zero
      have hres := hobl M₁ ∅ ((soundness hax).symm.trans hbis) htail₁ hnext₁ hnq hnf hih
      exact hax.trans hres

/-- Lemma 14 (`lem:complete_split`, Section 6): for all `p, q, r, s ∈ T`,
`obl(p, q, s)` implies `obl(p, q, r · s)`. -/
theorem complete_split (p q r s : Term A) (hobl : Obl p q s) :
    Obl p q (.mult r s) := by
  induction r generalizing p q s with
  | zero =>
    intro M N hbis _ _ _ _ _
    apply next_ax
    · intro a u hu
      obtain ⟨v, hv, _⟩ := hbis.follow_fst hu
      cases hv with
      | mult_left h => cases h
      | mult_term h => cases h
    · intro a v hv
      cases hv with
      | mult_left h => cases h
      | mult_term h => cases h
  | act b =>
    intro M N hbis htM hnN hnq hnf hih
    apply next_ax
    · intro a u hu
      obtain ⟨v, hv, hbv⟩ := hbis.follow_fst hu
      cases hv with
      | mult_left h => cases h
      | mult_term h =>
        cases h
        exact ⟨.emb s, .mult_term (.act b),
          complete_split_act_step hobl htM hnN hnq hnf hih hu hbv⟩
    · intro a v hv
      cases hv with
      | mult_left h => cases h
      | mult_term h =>
        cases h
        obtain ⟨u, hu, hbu⟩ := hbis.follow_snd (.mult_term (.act b))
        exact ⟨u, hu, complete_split_act_step hobl htM hnN hnq hnf hih hu hbu⟩
  | plus r₁ r₂ ih₁ ih₂ =>
    intro M N hbis htM hnN hnq hnf hih
    have hbis' : Bisim (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N)))
        (.emb (.plus (.mult r₁ s) (.mult r₂ s))) :=
      hbis.trans (bisim_B4 r₁ r₂ s)
    obtain ⟨M₁, M₂, N₁, N₂, hM₁, hM₂, hN₁, hN₂, hMcov, hNcov, hbis₁, hbis₂⟩ :=
      split_sum_bisim hbis'
    have hax₁ := ih₁ p q s hobl M₁ N₁ hbis₁ (htM.mono hM₁) (hnN.sigma_mono hN₁) hnq hnf hih
    have hax₂ := ih₂ p q s hobl M₂ N₂ hbis₂ (htM.mono hM₂) (hnN.sigma_mono hN₂) hnq hnf hih
    exact (ax_sum_of_split hMcov hNcov hax₁ hax₂).trans (Ax.symm (Ax.B4 r₁ r₂ s))
  | mult r₁ r₂ ih₁ ih₂ =>
    intro M N hbis htM hnN hnq hnf hih
    have hobl₂ : Obl p q (.mult r₂ s) := ih₂ p q s hobl
    have hobl₁ : Obl p q (.mult r₁ (.mult r₂ s)) := ih₁ p q (.mult r₂ s) hobl₂
    have hres := hobl₁ M N (hbis.trans (bisim_B5 r₁ r₂ s)) htM hnN hnq hnf hih
    exact hres.trans (Ax.symm (Ax.B5 r₁ r₂ s))
  | star r₁ r₂ ih₁ ih₂ =>
    intro M N hbis htM hnN hnq hnf hih
    let X : Term A := .plus (.mult (sigma M) (.star p q)) (sigma N)
    have hX_unf : Bisim (.emb X) (.emb (.plus (.mult r₁ X) (.mult r₂ s))) := by
      have h1 : Bisim (.emb (.mult (.star r₁ r₂) s))
          (.emb (.plus (.mult r₁ (.mult (.star r₁ r₂) s)) (.mult r₂ s))) :=
        soundness (ax_star_mult_unfold r₁ r₂ s)
      exact hbis.trans (h1.trans (bisim_plus (bisim_mult (.refl _) hbis.symm) (.refl _)))
    obtain ⟨M₁, M₂, N₁, N₂, hM₁, hM₂, hN₁, hN₂, hMcov, hNcov, hbis₁, hbis₂⟩ :=
      split_sum_bisim hX_unf
    have hoblX : Obl p q X := fun K L hKL htK hnL _ hnf' hih' =>
      core htK htM hnL hnN hnf' hih' hKL
    have hax₁ := ih₁ p q X hoblX M₁ N₁ hbis₁ (htM.mono hM₁) (hnN.sigma_mono hN₁) hnq hnf hih
    have hax₂ := ih₂ p q s hobl M₂ N₂ hbis₂ (htM.mono hM₂) (hnN.sigma_mono hN₂) hnq hnf hih
    have hX_eq : Ax X (.plus (.mult r₁ X) (.mult r₂ s)) :=
      ax_sum_of_split hMcov hNcov hax₁ hax₂
    exact (Ax.RSP hX_eq).trans (Ax.symm (Ax.BKS2 r₁ r₂ s))

/-- Lemma 15 (`lem:complete`, Section 6): `obl(p, q, r)` holds for all `p, q, r ∈ T`. -/
theorem complete {p q r : Term A} {M N : Finset (A × Value A)}
    (hbis : Bisim (.emb (.plus (.mult (sigma M) (.star p q)) (sigma N))) (.emb r))
    (htM : Tail p M) (hnN : Next (sigma N)) (hnq : Next q)
    (hnf : Nf (.star p q)) (hih : DepthIH A (starDepth (.star p q))) :
    Ax (.plus (.mult (sigma M) (.star p q)) (sigma N)) r := by
  suffices hobl : ∀ r : Term A, Obl p q r from
    hobl r M N hbis htM hnN hnq hnf hih
  intro r
  induction r with
  | zero =>
    intro M N hbis _ _ _ _ _
    apply next_ax
    · intro a u hu
      obtain ⟨v, hv, _⟩ := hbis.follow_fst hu
      cases hv
    · intro a v hv
      cases hv
  | act b =>
    intro M N hbis _ _ _ _ _
    apply next_ax
    · intro a u hu
      obtain ⟨v, hv, hbv⟩ := hbis.follow_fst hu
      cases hv
      have hut : u = .term := hbv.term_iff.mpr rfl
      subst hut
      exact ⟨.term, .act b, trivial⟩
    · intro a v hv
      cases hv
      obtain ⟨u, hu, hbu⟩ := hbis.follow_snd (.act b)
      have hut : u = .term := hbu.term_iff.mpr rfl
      subst hut
      exact ⟨.term, hu, trivial⟩
  | plus r₁ r₂ ih₁ ih₂ =>
    intro M N hbis htM hnN hnq hnf hih
    obtain ⟨M₁, M₂, N₁, N₂, hM₁, hM₂, hN₁, hN₂, hMcov, hNcov, hbis₁, hbis₂⟩ :=
      split_sum_bisim hbis
    have hax₁ := ih₁ M₁ N₁ hbis₁ (htM.mono hM₁) (hnN.sigma_mono hN₁) hnq hnf hih
    have hax₂ := ih₂ M₂ N₂ hbis₂ (htM.mono hM₂) (hnN.sigma_mono hN₂) hnq hnf hih
    exact ax_sum_of_split hMcov hNcov hax₁ hax₂
  | mult r₁ r₂ _ ih₂ =>
    exact complete_split p q r₁ r₂ ih₂
  | star r₁ r₂ _ ih₂ =>
    intro M N hbis htM hnN hnq hnf hih
    let X : Term A := .plus (.mult (sigma M) (.star p q)) (sigma N)
    have hX_unf : Bisim (.emb X) (.emb (.plus (.mult r₁ X) r₂)) :=
      hbis.trans <| (bisim_BKS1 r₁ r₂).symm.trans
        (bisim_plus (bisim_mult (.refl _) hbis.symm) (.refl _))
    obtain ⟨M₁, M₂, N₁, N₂, hM₁, hM₂, hN₁, hN₂, hMcov, hNcov, hbis₁, hbis₂⟩ :=
      split_sum_bisim hX_unf
    have hoblX : Obl p q X := fun K L hKL htK hnL _ hnf' hih' =>
      core htK htM hnL hnN hnf' hih' hKL
    have hax₁ := complete_split p q r₁ X hoblX M₁ N₁ hbis₁
      (htM.mono hM₁) (hnN.sigma_mono hN₁) hnq hnf hih
    have hax₂ := ih₂ M₂ N₂ hbis₂ (htM.mono hM₂) (hnN.sigma_mono hN₂) hnq hnf hih
    exact Ax.RSP (ax_sum_of_split hMcov hNcov hax₁ hax₂)

/-- Helper for `towards_split` and `towards`: proving `Next (p · r)` by structural induction
on `p` under `Nf (p · r)`, `Next r`, and `DepthIH A (starDepth (p · r))`. -/
private theorem next_mult {p r : Term A}
    (hnf : Nf (.mult p r)) (hnr : Next r)
    (hih : DepthIH A (starDepth (.mult p r))) : Next (.mult p r) := by
  induction p generalizing r with
  | zero =>
    intro a u v hu _
    cases hu with
    | mult_left h => cases h
    | mult_term h => cases h
  | act b =>
    intro a u v hu hbis
    cases hu with
    | mult_left h => cases h
    | mult_term h =>
      cases h
      obtain ⟨w, rfl⟩ := hbis.eq_emb_of_emb_left
      exact ax_of_next_bisim hnr hbis
  | plus p₁ p₂ ih₁ ih₂ =>
    have hih₁ : DepthIH A (starDepth (.mult p₁ r)) :=
      hih.mono (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    have hih₂ : DepthIH A (starDepth (.mult p₂ r)) :=
      hih.mono (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    have hn₁ := ih₁ ⟨hnf.1.1, hnf.2⟩ hnr hih₁
    have hn₂ := ih₂ ⟨hnf.1.2, hnf.2⟩ hnr hih₂
    intro a u v hu hbis
    cases hu with
    | mult_left h =>
      cases h with
      | plus_left h₁ => exact hn₁ a _ v (.mult_left h₁) hbis
      | plus_right h₂ => exact hn₂ a _ v (.mult_left h₂) hbis
    | mult_term h =>
      cases h with
      | plus_left h₁ => exact hn₁ a _ v (.mult_term h₁) hbis
      | plus_right h₂ => exact hn₂ a _ v (.mult_term h₂) hbis
  | mult p₁ p₂ ih₁ ih₂ =>
    have hih₂ : DepthIH A (starDepth (.mult p₂ r)) :=
      hih.mono (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    have hnr₂ : Next (.mult p₂ r) := ih₂ ⟨hnf.1.2, hnf.2⟩ hnr hih₂
    have hih₁ : DepthIH A (starDepth (.mult p₁ (.mult p₂ r))) := by
      apply hih.mono
      simp only [starDepth_mult]
      omega
    have hn₁ : Next (.mult p₁ (.mult p₂ r)) :=
      ih₁ ⟨hnf.1.1, ⟨hnf.1.2, hnf.2⟩⟩ hnr₂ hih₁
    intro a u v hu hbis
    cases hu with
    | mult_left h =>
      cases h with
      | @mult_left _ _ p₁' _ h₁ =>
        have hstep : Step (.emb (.mult p₁ (.mult p₂ r))) a (.emb (.mult p₁' (.mult p₂ r))) :=
          .mult_left h₁
        have hbis' : Bisim (.emb (.mult p₁' (.mult p₂ r))) v :=
          (bisim_B5 p₁' p₂ r).symm.trans hbis
        have hteq := hn₁ a _ v hstep hbis'
        exact Teq.trans (u := .emb (.mult (.mult p₁' p₂) r)) (v := .emb (.mult p₁' (.mult p₂ r)))
          (Ax.B5 p₁' p₂ r) hteq
      | mult_term h₁ =>
        exact hn₁ a _ v (.mult_term h₁) hbis
    | mult_term h => cases h
  | star p₁ p₂ _ ih₂ =>
    have hih₂ : DepthIH A (starDepth (.mult p₂ r)) := by
      apply hih.mono
      simp only [starDepth_mult, starDepth_star]
      omega
    have hnr₂ : Next (.mult p₂ r) := ih₂ ⟨hnf.1.2.1, hnf.2⟩ hnr hih₂
    have hnf_st : Nf (.star p₁ (.mult p₂ r)) := by
      have hbks : Bisim (.emb (.mult (.star p₁ p₂) r)) (.emb (.star p₁ (.mult p₂ r))) :=
        bisim_BKS2 p₁ p₂ r
      exact ⟨nfMult_right_compat hnf.1.1 hbks, ⟨hnf.1.2.1, hnf.2⟩,
        congr_right_compat hnf.1.2.2 hbks⟩
    have hih_st : DepthIH A (starDepth (.star p₁ (.mult p₂ r))) := by
      apply hih.mono
      simp only [starDepth_mult, starDepth_star]
      omega
    intro a u v hu hbis
    cases hu with
    | mult_left h =>
      cases h with
      | @star_left _ _ p₁' _ hp₁ =>
        obtain ⟨w, rfl⟩ := hbis.eq_emb_of_emb_left
        obtain ⟨M, hp'M, hsM⟩ := summation p₁'
        have hax : Ax (.mult (.mult p₁' (.star p₁ p₂)) r)
            (.plus (.mult (sigma M) (.star p₁ (.mult p₂ r))) (sigma ∅)) := by
          rw [sigma_empty]
          have h1 : Ax (.mult (.mult p₁' (.star p₁ p₂)) r)
              (.mult p₁' (.star p₁ (.mult p₂ r))) :=
            (Ax.B5 p₁' (.star p₁ p₂) r).trans (ax_mult_right p₁' (Ax.BKS2 p₁ p₂ r))
          exact h1.trans ((ax_mult_left _ hp'M).trans (Ax.symm (Ax.B6 _)))
        have htail : Tail p₁ M :=
          ⟨p₁', .tail .refl ⟨a, hp₁⟩, fun x hx => (hsM x.1 x.2).mpr hx⟩
        have hnext₀ : Next (sigma (∅ : Finset (A × Value A))) := by
          rw [sigma_empty]
          exact next_zero
        have hcomp := complete ((soundness hax).symm.trans hbis) htail hnext₀ hnr₂ hnf_st hih_st
        exact hax.trans hcomp
      | star_term hp₁ =>
        obtain ⟨w, rfl⟩ := hbis.eq_emb_of_emb_left
        obtain ⟨M, hp₁M, hsM⟩ := summation p₁
        obtain ⟨N, hp₂rN, hsN⟩ := summation (.mult p₂ r)
        have hax : Ax (.mult (.star p₁ p₂) r)
            (.plus (.mult (sigma M) (.star p₁ (.mult p₂ r))) (sigma N)) :=
          (Ax.BKS2 p₁ p₂ r).trans <|
            (Ax.symm (Ax.BKS1 p₁ (.mult p₂ r))).trans
              (Ax.comp_plus (ax_mult_left _ hp₁M) hp₂rN)
        have htail : Tail p₁ M := ⟨p₁, .refl, fun x hx => (hsM x.1 x.2).mpr hx⟩
        have hnextN : Next (sigma N) :=
          Next.of_step_iff (fun b x => (hsN b x).trans step_sigma_iff.symm) hnr₂
        have hcomp := complete ((soundness hax).symm.trans hbis) htail hnextN hnr₂ hnf_st hih_st
        exact hax.trans hcomp
      | star_right hp₂ =>
        exact hnr₂ a _ v (.mult_left hp₂) hbis
    | mult_term h =>
      cases h with
      | star_right hp₂ =>
        exact hnr₂ a _ v (.mult_term hp₂) hbis

/-- Lemma 16 (`lem:towards_split`, Section 6): if `p · r ↔_b q`, `nf(p · r)`, `next(r)`, and
the depth induction hypothesis holds at `d(p · r)`, then `p · r = q`. -/
theorem towards_split {p q r : Term A}
    (hbis : Bisim (.emb (.mult p r)) (.emb q))
    (hnf : Nf (.mult p r)) (hnr : Next r)
    (hih : DepthIH A (starDepth (.mult p r))) :
    Ax (.mult p r) q :=
  ax_of_next_bisim (next_mult hnf hnr hih) hbis

/-- Helper for `towards`: every normal form `p` is next-provable under `DepthIH A (starDepth p)`. -/
private theorem next_of_nf {p : Term A}
    (hnf : Nf p) (hih : DepthIH A (starDepth p)) : Next p := by
  induction p with
  | zero => exact next_zero
  | act b =>
    intro a u v hu hbis
    cases hu
    have hvt : v = .term := hbis.term_iff.mp rfl
    subst hvt
    trivial
  | plus p₁ p₂ ih₁ ih₂ =>
    have hn₁ := ih₁ hnf.1 (hih.mono (le_max_left _ _))
    have hn₂ := ih₂ hnf.2 (hih.mono (le_max_right _ _))
    intro a u v hu hbis
    cases hu with
    | plus_left h₁ => exact hn₁ a u v h₁ hbis
    | plus_right h₂ => exact hn₂ a u v h₂ hbis
  | mult p₁ p₂ _ ih₂ =>
    have hn₂ := ih₂ hnf.2 (hih.mono (le_max_right _ _))
    exact next_mult hnf hn₂ hih
  | star p₁ p₂ _ ih₂ =>
    have hn₂ : Next p₂ := ih₂ hnf.2.1 (hih.mono (le_max_right _ _))
    intro a u v hu hbis
    cases hu with
    | @star_left _ _ p₁' _ hp₁ =>
      obtain ⟨w, rfl⟩ := hbis.eq_emb_of_emb_left
      obtain ⟨M, hp'M, hsM⟩ := summation p₁'
      have hax : Ax (.mult p₁' (.star p₁ p₂))
          (.plus (.mult (sigma M) (.star p₁ p₂)) (sigma ∅)) := by
        rw [sigma_empty]
        exact (ax_mult_left _ hp'M).trans (Ax.symm (Ax.B6 _))
      have htail : Tail p₁ M :=
        ⟨p₁', .tail .refl ⟨a, hp₁⟩, fun x hx => (hsM x.1 x.2).mpr hx⟩
      have hnext₀ : Next (sigma (∅ : Finset (A × Value A))) := by
        rw [sigma_empty]
        exact next_zero
      have hcomp := complete ((soundness hax).symm.trans hbis) htail hnext₀ hn₂ hnf hih
      exact hax.trans hcomp
    | star_term hp₁ =>
      obtain ⟨w, rfl⟩ := hbis.eq_emb_of_emb_left
      obtain ⟨M, hp₁M, hsM⟩ := summation p₁
      obtain ⟨N, hp₂N, hsN⟩ := summation p₂
      have hax : Ax (.star p₁ p₂) (.plus (.mult (sigma M) (.star p₁ p₂)) (sigma N)) :=
        (Ax.symm (Ax.BKS1 p₁ p₂)).trans (Ax.comp_plus (ax_mult_left _ hp₁M) hp₂N)
      have htail : Tail p₁ M := ⟨p₁, .refl, fun x hx => (hsM x.1 x.2).mpr hx⟩
      have hnextN : Next (sigma N) :=
        Next.of_step_iff (fun b x => (hsN b x).trans step_sigma_iff.symm) hn₂
      have hcomp := complete ((soundness hax).symm.trans hbis) htail hnextN hn₂ hnf hih
      exact hax.trans hcomp
    | star_right hp₂ =>
      exact hn₂ a u v hp₂ hbis

/-- Lemma 17 (`lem:towards`, Section 6): if `p ↔_b q`, `nf(p)`, and the depth induction
hypothesis holds at `d(p)`, then `p = q`. -/
theorem towards {p q : Term A}
    (hbis : Bisim (.emb p) (.emb q))
    (hnf : Nf p) (hih : DepthIH A (starDepth p)) :
    Ax p q :=
  ax_of_next_bisim (next_of_nf hnf hih) hbis

/-- Main Theorem (`thm:completeness`, Sections 2 and 6): completeness of the Grabmayer–Fokkink
system of axioms for 1-free binary Kleene star expressions under bisimilarity.
For all `p, q ∈ T`, if `p ↔_b q` then `p = q`. -/
theorem completeness {p q : Term A} (hbis : Bisim (.emb p) (.emb q)) : Ax p q := by
  suffices hmain : ∀ n : ℕ, ∀ p q : Term A, starDepth p ≤ n →
      Bisim (.emb p) (.emb q) → Ax p q from
    hmain (starDepth p) p q (le_refl _) hbis
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hdp hpq
    obtain ⟨r, hpr, hnf_r, hdr⟩ := normalization p
    have hih_r : DepthIH A (starDepth r) := fun x y hdx hxy =>
      ih (starDepth x) (lt_of_lt_of_le hdx (le_trans hdr hdp)) x y (le_refl _) hxy
    have hrp : Ax r p := towards hpr.symm hnf_r hih_r
    have hrq : Ax r q := towards (hpr.symm.trans hpq) hnf_r hih_r
    exact (Ax.symm hrp).trans hrq

/-- Soundness and completeness combined: bisimilarity and axiomatic equality coincide on
`Term A`. -/
theorem bisim_iff_ax {p q : Term A} : Bisim (.emb p) (.emb q) ↔ Ax p q :=
  ⟨completeness, soundness⟩

end CompletenessHelpers

end Papers.arxiv_2111_11144

end
