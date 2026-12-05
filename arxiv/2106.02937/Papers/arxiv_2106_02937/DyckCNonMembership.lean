module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Linear One-Way Jumping Finite Automata", arXiv:2106.02937,
   https://arxiv.org/abs/2106.02937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02937.Defs
import Papers.arxiv_2106_02937.Reversal
import Papers.arxiv_2106_02937.DyckExamples
import Papers.arxiv_2106_02937.NonMembership
import Mathlib.Tactic.Linarith

/-!
# Lemma `dyckcon` (`Dc ∉ GRLOWJ`) and Incomparability of `GRLOWJ` and `GLLOWJ`

Formalizes the main Section 5 separation results of `arXiv:2106.02937`:
- **Lemma `dyckcon`** (`main.tex:286-319`): `not_isGRLOWJ_dyckC` (`Dc ∉ GRLOWJ`).
- **Section 5 Proposition** (`main.tex:323-325`): `exists_isGRLOWJ_not_isGLLOWJ`,
  `exists_isGLLOWJ_not_isGRLOWJ`, and `grlowj_gllowj_incomparable`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Early-`c` Deletion Invariant (`main.tex:295`) -/

private lemma step_last_c_or_deleted {Q : Type*} {A : GRLOWJFA Alpha3 Q}
    {c₁ c₂ : JumpConfig Alpha3 Q} (h : A.Step c₁ c₂)
    (h1 : ∃ w, c₁.left ++ c₁.right = w ++ [.c] ∧ Alpha3.c ∉ w) :
    (∃ w', c₂.left ++ c₂.right = w' ++ [.c] ∧ Alpha3.c ∉ w') ∨
    (c₂.right = [] ∧ Alpha3.c ∉ c₂.left) := by
  rcases h1 with ⟨w, hw, hcw⟩
  cases h with
  | @wrap x y p _ _ =>
    left
    exact ⟨w, by simpa using hw, hcw⟩
  | @jump t u x v p q hr _ _ =>
    by_cases hcx : Alpha3.c ∈ x
    · right
      have hcnt1 : (t ++ (u ++ x ++ v)).count .c = 1 := by
        rw [hw, List.count_append, List.count_eq_zero.mpr hcw]; simp
      have hx_pos : 1 ≤ x.count .c := List.count_pos_iff.mpr hcx
      simp only [List.count_append] at hcnt1
      have hct : t.count .c = 0 := by omega
      have hcu : u.count .c = 0 := by omega
      have hcv : v.count .c = 0 := by omega
      have hv_nil : v = [] := by
        by_contra hvne
        obtain ⟨v', d, rfl⟩ := exists_append_singleton_of_ne_nil hvne
        have heq : (t ++ u ++ x ++ v') ++ [d] = w ++ [.c] := by
          simpa [List.append_assoc] using hw
        have hd : d = .c := by simpa using List.append_inj_right' heq rfl
        have hcv' : (v' ++ [d]).count .c ≥ 1 := by simp [hd]
        omega
      refine ⟨hv_nil, ?_⟩
      intro hm
      rcases List.mem_append.mp hm with hmt | hmu
      · exact absurd (List.count_pos_iff.mpr hmt) (by omega)
      · exact absurd (List.count_pos_iff.mpr hmu) (by omega)
    · left
      have hcnt1 : (t ++ (u ++ x ++ v)).count .c = 1 := by
        rw [hw, List.count_append, List.count_eq_zero.mpr hcw]; simp
      have hcx0 : x.count .c = 0 := List.count_eq_zero.mpr hcx
      have hlast_ne : t ++ u ++ v ≠ [] := by
        intro h0
        have : (t ++ u ++ v).count .c = 0 := by rw [h0]; rfl
        simp only [List.count_append] at this hcnt1
        omega
      obtain ⟨w', d, hwd⟩ := exists_append_singleton_of_ne_nil hlast_ne
      have hd : d = .c := by
        cases hv : v with
        | nil =>
          obtain ⟨x', xd, hx'⟩ := exists_append_singleton_of_ne_nil (A.nonempty_word hr)
          have heq : (t ++ u ++ x') ++ [xd] = w ++ [.c] := by
            simpa [hv, hx', List.append_assoc] using hw
          have hxd : xd = .c := by simpa using List.append_inj_right' heq rfl
          exact (hcx (by rw [hx', hxd]; simp)).elim
        | cons _ _ =>
          obtain ⟨v', vd, hv'⟩ := exists_append_singleton_of_ne_nil (by simp [hv] : v ≠ [])
          have heq1 : (t ++ u ++ x ++ v') ++ [vd] = w ++ [.c] := by
            simpa [hv', List.append_assoc] using hw
          have hvd : vd = .c := by simpa using List.append_inj_right' heq1 rfl
          have heq2 : (t ++ u ++ v') ++ [vd] = w' ++ [d] := by
            simpa [hv', List.append_assoc] using hwd
          have hdv : vd = d := by simpa using List.append_inj_right' heq2 rfl
          exact hdv.symm.trans hvd
      refine ⟨w', by simpa [hd, List.append_assoc] using hwd, ?_⟩
      intro hcw'
      have hcnt2 : (w' ++ [Alpha3.c]).count Alpha3.c = 1 := by
        have hwd' : t ++ u ++ v = w' ++ [Alpha3.c] := by rwa [hd] at hwd
        rw [← hwd']
        simp only [List.count_append] at hcnt1 ⊢
        omega
      have hpos : 1 ≤ w'.count .c := List.count_pos_iff.mpr hcw'
      simp only [List.count_append, List.count_singleton_self] at hcnt2
      omega

private lemma no_early_c_delete {Q : Type*} {A : GRLOWJFA Alpha3 Q} (hlang : A.language = dyckC)
    {w₀ : List Alpha3} (hw₀ : ∃ u, w₀ = u ++ [.c] ∧ Alpha3.c ∉ u)
    {c₁ : JumpConfig Alpha3 Q} {qf : Q} (hqf : qf ∈ A.accept)
    (hpre : A.Steps ⟨[], A.start, w₀⟩ c₁) (hsuf : A.Steps c₁ ⟨[], qf, []⟩)
    (hc1 : c₁.left ++ c₁.right ≠ []) :
    ∃ w, c₁.left ++ c₁.right = w ++ [.c] ∧ Alpha3.c ∉ w := by
  induction hpre with
  | refl => exact hw₀
  | @tail d₁ d₂ hpre' hstep ih =>
    have hd1_ne : d₁.left ++ d₁.right ≠ [] := by
      intro h0
      have hlen := hstep.length_le
      have h0' : d₁.left.length + d₁.right.length = 0 := by simpa [List.length_append] using h0
      have hd2' : d₂.left.length + d₂.right.length = 0 := by omega
      have : d₂.left ++ d₂.right = [] := List.eq_nil_of_length_eq_zero (by simpa using hd2')
      exact hc1 this
    have hd1_inv := ih (Relation.ReflTransGen.head hstep hsuf) hd1_ne
    rcases step_last_c_or_deleted hstep hd1_inv with hkeep | ⟨hr_nil, hcl⟩
    · exact hkeep
    · exfalso
      have hl_ne : d₂.left ≠ [] := by simpa [hr_nil] using hc1
      have hwrap_suf : A.Steps ⟨[], d₂.state, d₂.left⟩ ⟨[], qf, []⟩ := by
        generalize he1 : d₂ = e₁ at hsuf
        generalize he2 : (⟨[], qf, []⟩ : JumpConfig Alpha3 Q) = e₂ at hsuf
        cases hsuf using Relation.ReflTransGen.head_induction_on with
        | refl =>
          have heq := he1.trans he2.symm
          exact (hl_ne (congr_arg JumpConfig.left heq)).elim
        | @head _ _ hs' hrest' =>
          subst he2
          cases hs' with
          | @jump t u x v p q hr' _ _ =>
            have hnil : u ++ x ++ v = [] := by
              have := congr_arg JumpConfig.right he1
              exact this.symm.trans hr_nil
            have hlen := congr_arg List.length hnil
            simp only [List.length_append, List.length_nil] at hlen
            exact (A.nonempty_word hr' (List.eq_nil_of_length_eq_zero (by omega))).elim
          | @wrap x y p _ _ =>
            have hx : d₂.left = x := congr_arg JumpConfig.left he1
            have hp : d₂.state = p := congr_arg JumpConfig.state he1
            have hy : y = [] := (congr_arg JumpConfig.right he1).symm.trans hr_nil
            simpa [hx, hp, hy] using hrest'
      rcases grl_steps_replay_nil (hpre'.tail hstep) with ⟨del, hdel, hcnt⟩
      have hc_del : Alpha3.c ∈ del := by
        rcases hw₀ with ⟨u₀, rfl, hcu₀⟩
        have h1 := hcnt Alpha3.c
        have h2 : (d₂.left ++ d₂.right).count Alpha3.c = 0 := by
          rw [hr_nil, List.append_nil]; exact List.count_eq_zero.mpr hcl
        have h3 : (u₀ ++ [Alpha3.c]).count Alpha3.c = 1 := by
          rw [List.count_append, List.count_eq_zero.mpr hcu₀]; simp
        simp only [List.nil_append] at h1
        rw [h2, h3] at h1
        exact List.count_pos_iff.mp (by omega)
      rcases List.append_of_mem hc_del with ⟨d₁', d₂', hdel_eq⟩
      have hbad : del ++ d₂.left ∈ A.language := by
        rw [GRLOWJFA.mem_language_iff]
        exact ⟨qf, hqf, (hdel.toSteps [] d₂.left).trans hwrap_suf⟩
      rw [hlang, hdel_eq] at hbad
      have hne_suf : d₂' ++ d₂.left ≠ [] := by
        intro h0
        exact hl_ne (List.append_eq_nil_iff.mp h0).2
      have hbad' : d₁' ++ [.c] ++ (d₂' ++ d₂.left) ∈ dyckC := by
        simpa [List.append_assoc] using hbad
      exact append_c_nonempty_not_mem_dyckC d₁' (d₂' ++ d₂.left) hne_suf hbad'

/-! ### Pass Decomposition for `a^A₀ b^B₀ c` -/

private lemma step_ab_c_of_no_early_c {Q : Type*} {A : GRLOWJFA Alpha3 Q}
    (hlang : A.language = dyckC) {n A₀ B₀ : ℕ} {p qf : Q} {c_next : JumpConfig Alpha3 Q}
    (hqf : qf ∈ A.accept) (hB0 : 1 ≤ B₀)
    (hpre : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
      ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩)
    (hstep : A.Step ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩ c_next)
    (hsuf : A.Steps c_next ⟨[], qf, []⟩)
    (hbig : A.maxRuleLen < A₀) :
    (∃ q r, 1 ≤ r ∧ r ≤ A₀ ∧ (p, List.replicate r Alpha3.a, q) ∈ A.rules ∧
      c_next = ⟨[], q, List.replicate (A₀ - r) .a ++ List.replicate B₀ .b ++ [.c]⟩) ∨
    (∃ q r s, 1 ≤ r ∧ r ≤ A₀ ∧ 1 ≤ s ∧ s ≤ B₀ ∧
      (p, List.replicate r Alpha3.a ++ List.replicate s Alpha3.b, q) ∈ A.rules ∧
      A.NoActiveSubword p (List.replicate (A₀ - r) Alpha3.a) ∧
      NoRightOverlap (List.replicate (A₀ - r) Alpha3.a)
        (List.replicate r Alpha3.a ++ List.replicate s Alpha3.b) ∧
      c_next = ⟨List.replicate (A₀ - r) .a, q, List.replicate (B₀ - s) .b ++ [.c]⟩) ∨
    (∃ q s, 1 ≤ s ∧ s ≤ B₀ ∧
      (p, List.replicate s Alpha3.b, q) ∈ A.rules ∧
      A.NoActiveSubword p (List.replicate A₀ Alpha3.a) ∧
      NoRightOverlap (List.replicate A₀ Alpha3.a) (List.replicate s Alpha3.b) ∧
      c_next = ⟨List.replicate A₀ .a, q, List.replicate (B₀ - s) .b ++ [.c]⟩) := by
  have hw₀ : ∃ u, List.replicate n Alpha3.a ++ List.replicate n Alpha3.b ++ [.c] = u ++ [.c] ∧
      Alpha3.c ∉ u := ⟨List.replicate n .a ++ List.replicate n .b, rfl, by simp⟩
  generalize hc₁ :
    (⟨[], p, List.replicate A₀ Alpha3.a ++ List.replicate B₀ Alpha3.b ++ [.c]⟩ :
      JumpConfig Alpha3 Q) = e₁ at hstep
  cases hstep with
  | @wrap x y p' hx _ =>
    simp only [JumpConfig.mk.injEq] at hc₁
    exact (hx hc₁.1.symm).elim
  | @jump t u x v p' q hr hsub hov =>
    simp only [JumpConfig.mk.injEq] at hc₁
    rcases hc₁ with ⟨rfl, rfl, hright⟩
    have hcx : Alpha3.c ∉ x := by
      intro hcmem
      have hxlen : x.length ≤ A.maxRuleLen := A.rule_length_le hr
      have htot : u.length + x.length + v.length = A₀ + B₀ + 1 := by
        have := congr_arg List.length hright.symm
        simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at this
        omega
      have hcne : ([] ++ u) ++ v ≠ [] := by
        intro h0
        have := congr_arg List.length h0
        simp only [List.nil_append, List.length_append, List.length_nil] at this
        omega
      have hjump' : A.Step ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩
          ⟨[] ++ u, q, v⟩ := by
        rw [hright]; exact .jump hr hsub hov
      have hinv := no_early_c_delete hlang hw₀ hqf (hpre.tail hjump') hsuf hcne
      rcases hinv with ⟨w', hw', _⟩
      have hcnt1 : (u ++ x ++ v).count .c = 1 := by
        rw [← hright]
        have ha0 : (List.replicate A₀ Alpha3.a).count .c = 0 := by simp [List.count_replicate]
        have hb0 : (List.replicate B₀ Alpha3.b).count .c = 0 := by simp [List.count_replicate]
        simp [List.count_append, ha0, hb0]
      have hcnt2 : (u ++ v).count .c ≥ 1 := by
        have : ([] ++ u ++ v).count Alpha3.c = (w' ++ [Alpha3.c]).count Alpha3.c :=
          congr_arg _ hw'
        simp only [List.nil_append, List.count_append, List.count_singleton_self] at this ⊢
        omega
      have hx1 : 1 ≤ x.count .c := List.count_pos_iff.mpr hcmem
      simp only [List.count_append] at hcnt1 hcnt2
      omega
    have hv_ne : v ≠ [] := by
      intro hv0
      obtain ⟨x', xd, hx'⟩ := exists_append_singleton_of_ne_nil (A.nonempty_word hr)
      have heq : (u ++ x') ++ [xd] = (List.replicate A₀ .a ++ List.replicate B₀ .b) ++ [.c] := by
        simpa [hv0, hx', List.append_assoc] using hright.symm
      have hxd : xd = .c := by simpa using List.append_inj_right' heq rfl
      exact hcx (by rw [hx', hxd]; simp)
    obtain ⟨v', vd, rfl⟩ := exists_append_singleton_of_ne_nil hv_ne
    have heq' : (u ++ x ++ v') ++ [vd] =
        (List.replicate A₀ .a ++ List.replicate B₀ .b) ++ [.c] := by
      simpa [List.append_assoc] using hright.symm
    have hvd : vd = .c := by simpa using List.append_inj_right' heq' rfl
    subst hvd
    have hmain : u ++ x ++ v' = List.replicate A₀ .a ++ List.replicate B₀ .b :=
      List.append_inj_left' heq' rfl
    rcases split_replicate_append (A.nonempty_word hr) hmain with
      ⟨d₀, r, hdr, hr1, rfl, rfl, rfl⟩ |
      ⟨r, s, hr1, hrA, hs1, hsB, rfl, rfl, rfl⟩ |
      ⟨d₀, s, hds, hs1, rfl, rfl, rfl⟩
    · have hd0 : d₀ = 0 := by
        have hsub' : A.NoActiveSubword p ([] ++ List.replicate d₀ .a) := by simpa using hsub
        have hov' : NoRightOverlap ([] ++ List.replicate d₀ Alpha3.a)
            (List.replicate r Alpha3.a) := by simpa using hov
        exact pure_block_zero_skip hr hsub' hov'
      subst hd0
      left
      refine ⟨q, r, hr1, by omega, hr, ?_⟩
      simp [List.append_assoc]
    · right; left
      refine ⟨q, r, s, hr1, hrA, hs1, hsB, hr, hsub, hov, ?_⟩
      simp
    · have hd0 : d₀ = 0 := pure_block_zero_skip hr hsub hov
      subst hd0
      right; right
      refine ⟨q, s, hs1, by omega, hr, by simpa using hsub, by simpa using hov, ?_⟩
      simp

private lemma pure_b_c_to_wrap {Q : Type*} {A : GRLOWJFA Alpha3 Q} (hlang : A.language = dyckC)
    {n : ℕ} {L : List Alpha3} (hL : L ≠ []) {p qf : Q} (hqf : qf ∈ A.accept) :
    ∀ B₀,
      A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
        ⟨L, p, List.replicate B₀ .b ++ [.c]⟩ →
      A.Steps ⟨L, p, List.replicate B₀ .b ++ [.c]⟩ ⟨[], qf, []⟩ →
      ∃ d q, d ≤ B₀ ∧ A.HeadSteps p (List.replicate d .b) q ∧
        A.NoActiveSubword q (List.replicate (B₀ - d) .b ++ [.c]) ∧
        A.Steps ⟨[], q, L ++ (List.replicate (B₀ - d) .b ++ [.c])⟩ ⟨[], qf, []⟩ := by
  have hw₀ : ∃ u, List.replicate n Alpha3.a ++ List.replicate n Alpha3.b ++ [.c] = u ++ [.c] ∧
      Alpha3.c ∉ u := ⟨List.replicate n .a ++ List.replicate n .b, rfl, by simp⟩
  intro B₀
  induction B₀ using Nat.strong_induction_on generalizing p with
  | _ B₀ ih =>
    intro hpre hsteps
    generalize hc₁ :
      (⟨L, p, List.replicate B₀ Alpha3.b ++ [.c]⟩ : JumpConfig Alpha3 Q) = e₁ at hsteps
    generalize hc₂ : (⟨[], qf, []⟩ : JumpConfig Alpha3 Q) = e₂ at hsteps
    cases hsteps using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have heq := hc₁.trans hc₂.symm
      simp only [JumpConfig.mk.injEq] at heq
      exact (hL heq.1).elim
    | @head _ _ hstep hrest =>
      subst hc₂
      cases hstep with
      | @wrap x y p' hx hsub =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, rfl⟩
        exact ⟨0, p, Nat.zero_le B₀, .refl p, by simpa using hsub, by simpa using hrest⟩
      | @jump t u x v p' q hr hsub hov =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, hright⟩
        have hcx : Alpha3.c ∉ x := by
          intro hcmem
          have hcne : (L ++ u) ++ v ≠ [] := by
            intro h0
            have h1 := List.append_eq_nil_iff.mp h0
            exact hL (List.append_eq_nil_iff.mp h1.1).1
          have hjump' : A.Step ⟨L, p, List.replicate B₀ .b ++ [.c]⟩ ⟨L ++ u, q, v⟩ := by
            rw [hright]; exact .jump hr hsub hov
          have hinv := no_early_c_delete hlang hw₀ hqf (hpre.tail hjump') hrest hcne
          rcases hinv with ⟨w', hw', _⟩
          have hinv0 := no_early_c_delete hlang hw₀ hqf hpre
            (Relation.ReflTransGen.head hjump' hrest)
            (by intro h0; exact hL (List.append_eq_nil_iff.mp h0).1)
          rcases hinv0 with ⟨w₀', hw₀', hcw₀'⟩
          have hcnt1 : (L ++ (u ++ x ++ v)).count .c = 1 := by
            rw [← hright]
            have : (L ++ (List.replicate B₀ Alpha3.b ++ [Alpha3.c])).count Alpha3.c =
                (w₀' ++ [Alpha3.c]).count Alpha3.c := congr_arg _ hw₀'
            simpa [List.count_append, List.count_eq_zero.mpr hcw₀'] using this
          have hcnt2 : (L ++ u ++ v).count .c ≥ 1 := by
            have : ((L ++ u) ++ v).count Alpha3.c = (w' ++ [Alpha3.c]).count Alpha3.c :=
              congr_arg _ hw'
            simp only [List.count_append, List.count_singleton_self] at this ⊢
            omega
          have hx1 : 1 ≤ x.count .c := List.count_pos_iff.mpr hcmem
          simp only [List.count_append] at hcnt1 hcnt2
          omega
        have hv_ne : v ≠ [] := by
          intro hv0
          obtain ⟨x', xd, hx'⟩ := exists_append_singleton_of_ne_nil (A.nonempty_word hr)
          have heq : (u ++ x') ++ [xd] = List.replicate B₀ .b ++ [.c] := by
            simpa [hv0, hx', List.append_assoc] using hright.symm
          have hxd : xd = .c := by simpa using List.append_inj_right' heq rfl
          exact hcx (by rw [hx', hxd]; simp)
        obtain ⟨v', vd, rfl⟩ := exists_append_singleton_of_ne_nil hv_ne
        have heq' : (u ++ x ++ v') ++ [vd] = List.replicate B₀ .b ++ [.c] := by
          simpa [List.append_assoc] using hright.symm
        have hvd : vd = .c := by simpa using List.append_inj_right' heq' rfl
        subst hvd
        have hmain : u ++ x ++ v' = List.replicate B₀ .b := List.append_inj_left' heq' rfl
        have hrep1 := eq_replicate_of_append_eq_replicate hmain
        have hrep2 := eq_replicate_of_append_eq_replicate hrep1.1
        have hd0 : u.length = 0 := by
          have hr' : (p, List.replicate x.length .b, q) ∈ A.rules := hrep2.2 ▸ hr
          have hsub' : A.NoActiveSubword p ([] ++ List.replicate u.length .b) := by
            simpa [← hrep2.1] using hsub
          have hov' : NoRightOverlap ([] ++ List.replicate u.length Alpha3.b)
              (List.replicate x.length Alpha3.b) := by
            simpa [← hrep2.1, ← hrep2.2] using hov
          exact pure_block_zero_skip hr' hsub' hov'
        have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hd0
        subst hu_nil
        have hlen : x.length + v'.length = B₀ := by
          have := congr_arg List.length hmain
          simp only [List.nil_append, List.length_append, List.length_replicate] at this
          exact this
        have hx1 : 1 ≤ x.length := List.length_pos_iff.mpr (A.nonempty_word hr)
        have hv'_eq : v' = List.replicate (B₀ - x.length) .b := by
          rw [hrep1.2]; congr 1; omega
        have hstep_eq : A.Step ⟨L, p, List.replicate B₀ .b ++ [.c]⟩
            ⟨L, q, List.replicate (B₀ - x.length) .b ++ [.c]⟩ := by
          have heq'' : (⟨L ++ [], q, v' ++ [.c]⟩ : JumpConfig Alpha3 Q) =
              ⟨L, q, List.replicate (B₀ - x.length) .b ++ [.c]⟩ := by
            simp [hv'_eq]
          rw [← heq'', hright]
          exact .jump hr hsub hov
        have hrest' : A.Steps ⟨L, q, List.replicate (B₀ - x.length) .b ++ [.c]⟩ ⟨[], qf, []⟩ := by
          simpa [hv'_eq] using hrest
        rcases ih (B₀ - x.length) (by omega) (hpre.tail hstep_eq) hrest' with
          ⟨d, q', hd, hhead, hno, hacc⟩
        refine ⟨x.length + d, q', by omega, ?_, ?_, ?_⟩
        · rw [List.replicate_add]
          exact .cons (hrep2.2 ▸ hr) hhead
        · simpa [Nat.sub_sub] using hno
        · simpa [Nat.sub_sub] using hacc

private lemma pure_a_headSteps_le {Q : Type*} [Fintype Q] {A : GRLOWJFA Alpha3 Q}
    (hlang : A.language = dyckC) {n A₀ B₀ d : ℕ} {p q qf : Q} (hqf : qf ∈ A.accept)
    (hd : d ≤ A₀)
    (hpre : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
      ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩)
    (hhead : A.HeadSteps p (List.replicate d .a) q)
    (hsuf : A.Steps ⟨[], q, List.replicate (A₀ - d) .a ++ List.replicate B₀ .b ++ [.c]⟩
      ⟨[], qf, []⟩) :
    d ≤ Fintype.card Q * A.maxRuleLen := by
  by_contra hgt
  push Not at hgt
  rcases hhead.pump_replicate hgt with ⟨Δ, hΔ, hpump⟩
  rcases grl_steps_replay_nil hpre with ⟨del, hdel, hcnt⟩
  let S := List.replicate (A₀ + Δ) Alpha3.a ++ List.replicate B₀ Alpha3.b ++ [.c]
  have h1 : A.Steps ⟨[], A.start, del ++ S⟩ ⟨[], p, S⟩ := hdel.toSteps [] S
  have h2 : A.Steps ⟨[], p, S⟩
      ⟨[], q, List.replicate (A₀ - d) .a ++ List.replicate B₀ .b ++ [.c]⟩ := by
    have ha : List.replicate (d + Δ) Alpha3.a ++ List.replicate (A₀ - d) Alpha3.a =
        List.replicate (A₀ + Δ) Alpha3.a := by
      rw [← List.replicate_add]; congr 1; omega
    have heq : S = List.replicate (d + Δ) Alpha3.a ++
        (List.replicate (A₀ - d) .a ++ List.replicate B₀ .b ++ [.c]) := by
      simp only [S, ← ha, List.append_assoc]
    rw [heq]
    exact hpump.toSteps [] _
  have hbad : del ++ S ∈ dyckC := by
    rw [← hlang, GRLOWJFA.mem_language_iff]
    exact ⟨qf, hqf, (h1.trans h2).trans hsuf⟩
  have hprops := (mem_dyckC_props hbad).1
  have hca := hcnt Alpha3.a
  have hcb := hcnt Alpha3.b
  have hba : (Alpha3.b == Alpha3.a) = false := by decide
  have hca' : (Alpha3.c == Alpha3.a) = false := by decide
  have hab : (Alpha3.a == Alpha3.b) = false := by decide
  have hcb' : (Alpha3.c == Alpha3.b) = false := by decide
  simp only [S, List.nil_append, List.count_append, List.count_replicate,
    List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
    hba, hca', hab, hcb', Bool.false_eq_true, add_zero] at hca hcb hprops
  omega

private lemma pure_b_headSteps_le {Q : Type*} [Fintype Q] {A : GRLOWJFA Alpha3 Q}
    (hlang : A.language = dyckC) {n A₀ B₀ r s d : ℕ} {p p₁ q qf : Q} (hqf : qf ∈ A.accept)
    (hrA : r ≤ A₀) (hsB : s ≤ B₀) (hd : d ≤ B₀ - s)
    (hpre : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
      ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩)
    (hrule : (p, List.replicate r Alpha3.a ++ List.replicate s Alpha3.b, p₁) ∈ A.rules)
    (hsub : A.NoActiveSubword p (List.replicate (A₀ - r) Alpha3.a))
    (hov : NoRightOverlap (List.replicate (A₀ - r) Alpha3.a)
      (List.replicate r Alpha3.a ++ List.replicate s Alpha3.b))
    (hhead : A.HeadSteps p₁ (List.replicate d .b) q)
    (hno : A.NoActiveSubword q (List.replicate (B₀ - s - d) .b ++ [.c]))
    (hLne : List.replicate (A₀ - r) Alpha3.a ≠ [])
    (hsuf : A.Steps ⟨[], q, List.replicate (A₀ - r) .a ++
      (List.replicate (B₀ - s - d) .b ++ [.c])⟩ ⟨[], qf, []⟩) :
    d ≤ Fintype.card Q * A.maxRuleLen := by
  by_contra hgt
  push Not at hgt
  rcases hhead.pump_replicate hgt with ⟨Δ, hΔ, hpump⟩
  rcases grl_steps_replay_nil hpre with ⟨del, hdel, hcnt⟩
  let S := List.replicate A₀ Alpha3.a ++ List.replicate (B₀ + Δ) Alpha3.b ++ [.c]
  have h1 : A.Steps ⟨[], A.start, del ++ S⟩ ⟨[], p, S⟩ := hdel.toSteps [] S
  have h2 : A.Step ⟨[], p, S⟩
      ⟨List.replicate (A₀ - r) .a, p₁, List.replicate (B₀ - s + Δ) .b ++ [.c]⟩ := by
    have ha : List.replicate (A₀ - r) Alpha3.a ++ List.replicate r Alpha3.a =
        List.replicate A₀ Alpha3.a := by
      rw [← List.replicate_add]; congr 1; omega
    have hb : List.replicate s Alpha3.b ++ List.replicate (B₀ - s + Δ) Alpha3.b =
        List.replicate (B₀ + Δ) Alpha3.b := by
      rw [← List.replicate_add]; congr 1; omega
    have heq : S = List.replicate (A₀ - r) Alpha3.a ++
        (List.replicate r Alpha3.a ++ List.replicate s Alpha3.b) ++
        (List.replicate (B₀ - s + Δ) Alpha3.b ++ [.c]) := by
      simp only [S, ← ha, ← hb, List.append_assoc]
    rw [heq]
    simpa only [List.nil_append] using GRLOWJFA.Step.jump (A := A) (t := [])
      (v := List.replicate (B₀ - s + Δ) .b ++ [.c]) hrule hsub hov
  have h3 : A.Steps ⟨List.replicate (A₀ - r) .a, p₁, List.replicate (B₀ - s + Δ) .b ++ [.c]⟩
      ⟨List.replicate (A₀ - r) .a, q, List.replicate (B₀ - s - d) .b ++ [.c]⟩ := by
    have heq : List.replicate (B₀ - s + Δ) Alpha3.b ++ [.c] =
        List.replicate (d + Δ) .b ++ (List.replicate (B₀ - s - d) .b ++ [.c]) := by
      rw [← List.append_assoc, ← List.replicate_add]
      congr 2; omega
    rw [heq]
    exact hpump.toSteps _ _
  have h4 : A.Step ⟨List.replicate (A₀ - r) .a, q, List.replicate (B₀ - s - d) .b ++ [.c]⟩
      ⟨[], q, List.replicate (A₀ - r) .a ++ (List.replicate (B₀ - s - d) .b ++ [.c])⟩ :=
    .wrap hLne hno
  have hbad : del ++ S ∈ dyckC := by
    rw [← hlang, GRLOWJFA.mem_language_iff]
    exact ⟨qf, hqf, ((h1.trans (Relation.ReflTransGen.head h2 h3)).tail h4).trans hsuf⟩
  have hprops := (mem_dyckC_props hbad).1
  have hca := hcnt Alpha3.a
  have hcb := hcnt Alpha3.b
  have hba : (Alpha3.b == Alpha3.a) = false := by decide
  have hca' : (Alpha3.c == Alpha3.a) = false := by decide
  have hab : (Alpha3.a == Alpha3.b) = false := by decide
  have hcb' : (Alpha3.c == Alpha3.b) = false := by decide
  simp only [S, List.nil_append, List.count_append, List.count_replicate,
    List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
    hba, hca', hab, hcb', Bool.false_eq_true, add_zero] at hca hcb hprops
  omega

private lemma pass1_decomp {Q : Type*} [Fintype Q] {A : GRLOWJFA Alpha3 Q}
    (hlang : A.language = dyckC) {n : ℕ} {qf : Q} (hqf : qf ∈ A.accept) :
    ∀ A₀ B₀ p,
      Fintype.card Q * A.maxRuleLen + A.maxRuleLen < A₀ →
      Fintype.card Q * A.maxRuleLen + A.maxRuleLen < B₀ →
      A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
        ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩ →
      A.Steps ⟨[], p, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩ ⟨[], qf, []⟩ →
      ∃ d₀ r₀ s₀ d₁ p₀ p₁ qA,
        d₀ ≤ Fintype.card Q * A.maxRuleLen ∧
        r₀ + s₀ ≤ A.maxRuleLen ∧ 1 ≤ s₀ ∧
        d₁ ≤ Fintype.card Q * A.maxRuleLen ∧
        A.HeadSteps p (List.replicate d₀ .a) p₀ ∧
        (p₀, List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b, p₁) ∈ A.rules ∧
        A.NoActiveSubword p₀ (List.replicate (A₀ - d₀ - r₀) Alpha3.a) ∧
        NoRightOverlap (List.replicate (A₀ - d₀ - r₀) Alpha3.a)
          (List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b) ∧
        A.HeadSteps p₁ (List.replicate d₁ .b) qA ∧
        A.NoActiveSubword qA (List.replicate (B₀ - s₀ - d₁) .b ++ [.c]) ∧
        A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
          ⟨[], qA, List.replicate (A₀ - d₀ - r₀) .a ++ List.replicate (B₀ - s₀ - d₁) .b ++ [.c]⟩ ∧
        A.Steps ⟨[], qA, List.replicate (A₀ - d₀ - r₀) .a ++
          List.replicate (B₀ - s₀ - d₁) .b ++ [.c]⟩ ⟨[], qf, []⟩ := by
  let M := Fintype.card Q * A.maxRuleLen
  let K := A.maxRuleLen
  suffices ∀ A₀ B₀ p (acc : ℕ),
      M + K < A₀ + acc → M + K < B₀ →
      A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
        ⟨[], p, List.replicate (A₀ + acc) .a ++ List.replicate B₀ .b ++ [.c]⟩ →
      ∀ p_cur,
        A.HeadSteps p (List.replicate acc .a) p_cur →
        A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
          ⟨[], p_cur, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩ →
        A.Steps ⟨[], p_cur, List.replicate A₀ .a ++ List.replicate B₀ .b ++ [.c]⟩
          ⟨[], qf, []⟩ →
        ∃ d₀ r₀ s₀ d₁ p₀ p₁ qA,
          d₀ ≤ M ∧ r₀ + s₀ ≤ K ∧ 1 ≤ s₀ ∧ d₁ ≤ M ∧
          A.HeadSteps p (List.replicate d₀ .a) p₀ ∧
          (p₀, List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b, p₁) ∈ A.rules ∧
          A.NoActiveSubword p₀ (List.replicate (A₀ + acc - d₀ - r₀) Alpha3.a) ∧
          NoRightOverlap (List.replicate (A₀ + acc - d₀ - r₀) Alpha3.a)
            (List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b) ∧
          A.HeadSteps p₁ (List.replicate d₁ .b) qA ∧
          A.NoActiveSubword qA (List.replicate (B₀ - s₀ - d₁) .b ++ [.c]) ∧
          A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
            ⟨[], qA, List.replicate (A₀ + acc - d₀ - r₀) .a ++
              List.replicate (B₀ - s₀ - d₁) .b ++ [.c]⟩ ∧
          A.Steps ⟨[], qA, List.replicate (A₀ + acc - d₀ - r₀) .a ++
            List.replicate (B₀ - s₀ - d₁) .b ++ [.c]⟩ ⟨[], qf, []⟩ by
    intro A₀ B₀ p hA hB hpre hsuf
    simpa [M, K] using this A₀ B₀ p 0 (by simpa [M, K] using hA) hB (by simpa using hpre)
      p (.refl p) hpre hsuf
  intro A₀
  induction A₀ using Nat.strong_induction_on with
  | _ A₀ ih =>
    intro B₀ p acc hA_tot hB hpre_orig p_cur hacc_head hpre_cur hsuf_cur
    have hacc_le : acc ≤ M :=
      pure_a_headSteps_le hlang hqf (by omega) hpre_orig hacc_head (by simpa using hsuf_cur)
    have hA₀_big : K < A₀ := by omega
    generalize hc₁ :
      (⟨[], p_cur, List.replicate A₀ Alpha3.a ++ List.replicate B₀ Alpha3.b ++ [.c]⟩ :
        JumpConfig Alpha3 Q) = e₁ at hsuf_cur
    generalize hc₂ : (⟨[], qf, []⟩ : JumpConfig Alpha3 Q) = e₂ at hsuf_cur
    cases hsuf_cur using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have heq := hc₁.trans hc₂.symm
      simp only [JumpConfig.mk.injEq] at heq
      have := congr_arg List.length heq.2.2
      simp at this
    | @head _ _ hstep hrest =>
      rw [← hc₁] at hstep
      subst hc₂
      rcases step_ab_c_of_no_early_c hlang hqf (by omega) hpre_cur hstep hrest
        hA₀_big with
        ⟨q, r, hr1, hrA, hrule, rfl⟩ |
        ⟨q, r, s, hr1, hrA, hs1, hsB, hrule, hsub, hov, rfl⟩ |
        ⟨q, s, hs1, hsB, hrule, hsub, hov, rfl⟩
      · have hhead' : A.HeadSteps p (List.replicate (acc + r) .a) q := by
          rw [List.replicate_add]
          exact hacc_head.trans (by simpa using GRLOWJFA.HeadSteps.cons hrule (.refl q))
        have hsum : (A₀ - r) + (acc + r) = A₀ + acc := by omega
        have hpre' : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
            ⟨[], q, List.replicate (A₀ - r) .a ++ List.replicate B₀ .b ++ [.c]⟩ :=
          hpre_cur.tail hstep
        simpa [hsum] using ih (A₀ - r) (by omega) B₀ p (acc + r) (by omega) hB
          (by simpa [hsum] using hpre_orig) q hhead' hpre' hrest
      · have hlen_rs : r + s ≤ K := by
          have := A.rule_length_le hrule
          simpa [List.length_append, List.length_replicate] using this
        have hLne : List.replicate (A₀ - r) Alpha3.a ≠ [] := by
          intro h0; have := congr_arg List.length h0; simp at this; omega
        rcases pure_b_c_to_wrap hlang hLne hqf (B₀ - s) (hpre_cur.tail hstep) hrest with
          ⟨d₁, qA, hd₁, hhead_b, hno_b, hrest_wrap⟩
        have hd₁_le : d₁ ≤ M :=
          pure_b_headSteps_le hlang hqf hrA hsB hd₁ hpre_cur hrule hsub hov hhead_b hno_b hLne
            hrest_wrap
        have hpre_qA : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
            ⟨[], qA, List.replicate (A₀ - r) .a ++ List.replicate (B₀ - s - d₁) .b ++ [.c]⟩ := by
          have h1 : A.Steps ⟨List.replicate (A₀ - r) .a, q, List.replicate (B₀ - s) .b ++ [.c]⟩
              ⟨List.replicate (A₀ - r) .a, qA, List.replicate (B₀ - s - d₁) .b ++ [.c]⟩ := by
            have heq : List.replicate (B₀ - s) Alpha3.b ++ [.c] =
                List.replicate d₁ .b ++ (List.replicate (B₀ - s - d₁) .b ++ [.c]) := by
              rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hd₁]
            rw [heq]
            exact hhead_b.toSteps _ _
          have h2 : A.Step ⟨List.replicate (A₀ - r) .a, qA,
                List.replicate (B₀ - s - d₁) .b ++ [.c]⟩
              ⟨[], qA, List.replicate (A₀ - r) .a ++
                (List.replicate (B₀ - s - d₁) .b ++ [.c])⟩ := .wrap hLne hno_b
          simpa [List.append_assoc] using ((hpre_cur.tail hstep).trans h1).tail h2
        have heq_A : A₀ + acc - acc - r = A₀ - r := by omega
        refine ⟨acc, r, s, d₁, p_cur, q, qA, hacc_le, hlen_rs, hs1, hd₁_le, hacc_head, hrule,
          by simpa [heq_A] using hsub, by simpa [heq_A] using hov, hhead_b, hno_b,
          by simpa [heq_A, List.append_assoc] using hpre_qA,
          by simpa [heq_A, List.append_assoc] using hrest_wrap⟩
      · have hlen_s : 0 + s ≤ K := by
          have := A.rule_length_le hrule
          simpa [List.length_replicate] using this
        have hLne : List.replicate A₀ Alpha3.a ≠ [] := by
          intro h0; have := congr_arg List.length h0; simp at this; omega
        rcases pure_b_c_to_wrap hlang hLne hqf (B₀ - s) (hpre_cur.tail hstep) hrest with
          ⟨d₁, qA, hd₁, hhead_b, hno_b, hrest_wrap⟩
        have hrule0 :
            (p_cur, List.replicate 0 Alpha3.a ++ List.replicate s Alpha3.b, q) ∈ A.rules :=
          by simpa using hrule
        have hd₁_le : d₁ ≤ M :=
          pure_b_headSteps_le hlang hqf (Nat.zero_le A₀) hsB hd₁ hpre_cur hrule0
            (by simpa using hsub) (by simpa using hov) hhead_b hno_b hLne hrest_wrap
        have hpre_qA : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
            ⟨[], qA, List.replicate A₀ .a ++ List.replicate (B₀ - s - d₁) .b ++ [.c]⟩ := by
          have h1 : A.Steps ⟨List.replicate A₀ .a, q, List.replicate (B₀ - s) .b ++ [.c]⟩
              ⟨List.replicate A₀ .a, qA, List.replicate (B₀ - s - d₁) .b ++ [.c]⟩ := by
            have heq : List.replicate (B₀ - s) Alpha3.b ++ [.c] =
                List.replicate d₁ .b ++ (List.replicate (B₀ - s - d₁) .b ++ [.c]) := by
              rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hd₁]
            rw [heq]
            exact hhead_b.toSteps _ _
          have h2 : A.Step ⟨List.replicate A₀ .a, qA, List.replicate (B₀ - s - d₁) .b ++ [.c]⟩
              ⟨[], qA, List.replicate A₀ .a ++ (List.replicate (B₀ - s - d₁) .b ++ [.c])⟩ :=
            .wrap hLne hno_b
          simpa [List.append_assoc] using ((hpre_cur.tail hstep).trans h1).tail h2
        have heq_A : A₀ + acc - acc - 0 = A₀ := by omega
        refine ⟨acc, 0, s, d₁, p_cur, q, qA, hacc_le, hlen_s, hs1, hd₁_le, hacc_head, hrule0,
          by simpa [heq_A] using hsub, by simpa [heq_A] using hov, hhead_b, hno_b,
          by simpa [heq_A, List.append_assoc] using hpre_qA,
          by simpa [heq_A, List.append_assoc] using hrest_wrap⟩

/-! ### Lemma `dyckcon` (`main.tex:286-319`) and Section 5 Proposition (`main.tex:323-325`) -/

/-- **Lemma `dyckcon` (`main.tex:286-319`)**: There does not exist any `GRLOWJFA` that accepts
the language `Dc`, where `D` is the Dyck language. -/
theorem not_isGRLOWJ_dyckC : ¬ IsGRLOWJ dyckC := by
  intro h
  rw [isGRLOWJ_iff] at h
  rcases h with ⟨Q, hfin, A, hlang⟩
  have : Fintype Q := Fintype.ofFinite Q
  let M := Fintype.card Q * A.maxRuleLen
  let K := A.maxRuleLen
  let n := 5 * (M + K + 1)
  have hmem : List.replicate n Alpha3.a ++ List.replicate n Alpha3.b ++ [.c] ∈ A.language := by
    rw [hlang]
    exact replicate_a_b_c_mem_dyckC n
  rw [GRLOWJFA.mem_language_iff] at hmem
  rcases hmem with ⟨qf, hqf, hacc⟩
  rcases pass1_decomp hlang hqf n n A.start (by omega) (by omega) .refl hacc with
    ⟨d₀, r₀, s₀, d₁, p₀, p₁, qA, hd₀, hrs₀, hs₀1, hd₁, hhead0, hrule0, hsub0, hov0,
      hhead1, hnoA, hpreA, hsufA⟩
  let A₁ := n - d₀ - r₀
  let B₁ := n - s₀ - d₁
  generalize heA1 :
    (⟨[], qA, List.replicate A₁ Alpha3.a ++ List.replicate B₁ Alpha3.b ++ [.c]⟩ :
      JumpConfig Alpha3 Q) = eA1 at hsufA
  generalize heA2 : (⟨[], qf, []⟩ : JumpConfig Alpha3 Q) = eA2 at hsufA
  cases hsufA using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have heq := heA1.trans heA2.symm
    simp only [JumpConfig.mk.injEq] at heq
    have := congr_arg List.length heq.2.2
    simp at this
  | @head _ _ hstepA hrestA =>
    rw [← heA1] at hstepA
    subst heA2
    rcases step_ab_c_of_no_early_c hlang hqf (by omega) hpreA hstepA hrestA
      (by omega) with
      ⟨qB, i₁, hi₁1, hi₁A, hruleA, hnextA⟩ |
      ⟨q₂, i₁, j₂, hi₁1, hi₁A, hj₂1, hj₂B, hruleA, hsubA, hovA, hnextA⟩ |
      ⟨q₂, s, hs1, hsB, hruleA, _, _, _⟩
    · -- Case 1: `qA` deletes pure `a^{i₁}`. Build `W₁ = a^{n - i₁} b^n c a^{i₁} ∉ Dc`.
      subst hnextA
      have hi₁_le : i₁ ≤ K := by simpa [List.length_replicate] using A.rule_length_le hruleA
      let A₂ := A₁ - i₁
      let W₁ : List Alpha3 :=
        List.replicate (n - i₁) .a ++ List.replicate n .b ++ [.c] ++ List.replicate i₁ .a
      have hW₁_acc : W₁ ∈ A.language := by
        rw [GRLOWJFA.mem_language_iff]
        have h1 : A.Steps ⟨[], A.start, W₁⟩
            ⟨[], p₀, List.replicate A₂ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
              (List.replicate (n - s₀) .b ++ [.c] ++ List.replicate i₁ .a)⟩ := by
          have ha : List.replicate d₀ Alpha3.a ++ List.replicate A₂ Alpha3.a ++
              List.replicate r₀ Alpha3.a = List.replicate (n - i₁) Alpha3.a := by
            rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
          have hb : List.replicate s₀ Alpha3.b ++ List.replicate (n - s₀) Alpha3.b =
              List.replicate n Alpha3.b := by
            rw [← List.replicate_add]; congr 1; omega
          have heq : W₁ = List.replicate d₀ .a ++
              (List.replicate A₂ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                (List.replicate (n - s₀) .b ++ [.c] ++ List.replicate i₁ .a)) := by
            simp only [W₁, ← ha, ← hb, List.append_assoc]
          rw [heq]
          exact hhead0.toSteps [] _
        have hsub0' : A.NoActiveSubword p₀ (List.replicate A₂ .a) := by
          refine hsub0.of_infix ⟨[], List.replicate i₁ .a, ?_⟩
          rw [List.nil_append, ← List.replicate_add]; congr 1; omega
        have hov0' : NoRightOverlap (List.replicate A₂ Alpha3.a)
            (List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b) := by
          refine noRightOverlap_of_suffix hov0 ⟨List.replicate i₁ .a, ?_⟩
          rw [← List.replicate_add]; congr 1; omega
        have h2 : A.Step
            ⟨[], p₀, List.replicate A₂ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
              (List.replicate (n - s₀) .b ++ [.c] ++ List.replicate i₁ .a)⟩
            ⟨List.replicate A₂ .a, p₁,
              List.replicate (n - s₀) .b ++ [.c] ++ List.replicate i₁ .a⟩ := by
          simpa only [List.nil_append] using GRLOWJFA.Step.jump (A := A) (t := [])
            (v := List.replicate (n - s₀) .b ++ [.c] ++ List.replicate i₁ .a)
            hrule0 hsub0' hov0'
        have h3 : A.Steps
            ⟨List.replicate A₂ .a, p₁,
              List.replicate (n - s₀) .b ++ [.c] ++ List.replicate i₁ .a⟩
            ⟨List.replicate A₂ .a, qA,
              List.replicate B₁ .b ++ [.c] ++ List.replicate i₁ .a⟩ := by
          have hb : List.replicate d₁ Alpha3.b ++ List.replicate B₁ Alpha3.b =
              List.replicate (n - s₀) Alpha3.b := by
            rw [← List.replicate_add]; congr 1; omega
          have heq : List.replicate (n - s₀) Alpha3.b ++ [.c] ++ List.replicate i₁ Alpha3.a =
              List.replicate d₁ .b ++
                (List.replicate B₁ .b ++ [.c] ++ List.replicate i₁ .a) := by
            simp only [← hb, List.append_assoc]
          rw [heq]
          exact hhead1.toSteps _ _
        have hov_bc_a : NoRightOverlap (List.replicate B₁ Alpha3.b ++ [.c])
            (List.replicate i₁ Alpha3.a) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₁ ≠ 0)
          rw [hk, List.replicate_succ]
          exact noRightOverlap_of_not_mem_head (by simp)
        have h4 : A.Step
            ⟨List.replicate A₂ .a, qA, List.replicate B₁ .b ++ [.c] ++ List.replicate i₁ .a⟩
            ⟨List.replicate A₂ .a ++ (List.replicate B₁ .b ++ [.c]), qB, []⟩ := by
          simpa only [List.append_nil] using
            GRLOWJFA.Step.jump (A := A) (t := List.replicate A₂ .a)
              (u := List.replicate B₁ .b ++ [.c]) (v := []) hruleA hnoA hov_bc_a
        have h5 : A.Step
            ⟨List.replicate A₂ .a ++ (List.replicate B₁ .b ++ [.c]), qB, []⟩
            ⟨[], qB, List.replicate A₂ .a ++ List.replicate B₁ .b ++ [.c]⟩ := by
          simpa [List.append_assoc] using
            GRLOWJFA.Step.wrap (A := A) (by simp) (A.noActiveSubword_nil qB)
        exact ⟨qf, hqf, (((h1.tail h2).trans h3).tail h4).tail h5 |>.trans hrestA⟩
      rw [hlang] at hW₁_acc
      have hi1_ne : List.replicate i₁ Alpha3.a ≠ [] := by
        intro h0; have := congr_arg List.length h0; simp at this; omega
      exact append_c_nonempty_not_mem_dyckC
        (List.replicate (n - i₁) .a ++ List.replicate n .b) (List.replicate i₁ .a) hi1_ne hW₁_acc
    · -- Case 2: `qA` deletes mixed `a^{i₁} b^{j₂}`. Complete Pass 2 to `q₃`.
      subst hnextA
      have hij₁ : i₁ + j₂ ≤ K := by
        simpa [List.length_append, List.length_replicate] using A.rule_length_le hruleA
      let A₂ := A₁ - i₁
      have hLA₂_ne : List.replicate A₂ Alpha3.a ≠ [] := by
        intro h0; have := congr_arg List.length h0; simp at this; omega
      rcases pure_b_c_to_wrap hlang hLA₂_ne hqf (B₁ - j₂) (hpreA.tail hstepA) hrestA with
        ⟨j₃, q₃, hj₃, hhead2, hno3, hrest3⟩
      have hj₃_le : j₃ ≤ M :=
        pure_b_headSteps_le hlang hqf hi₁A hj₂B hj₃ hpreA hruleA hsubA hovA hhead2 hno3
          hLA₂_ne hrest3
      let B₂ := B₁ - j₂ - j₃
      have hpre3 : A.Steps ⟨[], A.start, List.replicate n .a ++ List.replicate n .b ++ [.c]⟩
          ⟨[], q₃, List.replicate A₂ .a ++ List.replicate B₂ .b ++ [.c]⟩ := by
        have h1 : A.Steps ⟨List.replicate A₂ .a, q₂, List.replicate (B₁ - j₂) .b ++ [.c]⟩
            ⟨List.replicate A₂ .a, q₃, List.replicate B₂ .b ++ [.c]⟩ := by
          have heq : List.replicate (B₁ - j₂) Alpha3.b ++ [.c] =
              List.replicate j₃ .b ++ (List.replicate B₂ .b ++ [.c]) := by
            rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hj₃]
          rw [heq]
          exact hhead2.toSteps _ _
        have h2 : A.Step ⟨List.replicate A₂ .a, q₃, List.replicate B₂ .b ++ [.c]⟩
            ⟨[], q₃, List.replicate A₂ .a ++ (List.replicate B₂ .b ++ [.c])⟩ :=
          .wrap hLA₂_ne hno3
        simpa [List.append_assoc] using ((hpreA.tail hstepA).trans h1).tail h2
      have hrest3' : A.Steps ⟨[], q₃, List.replicate A₂ .a ++ List.replicate B₂ .b ++ [.c]⟩
          ⟨[], qf, []⟩ := by simpa [List.append_assoc] using hrest3
      generalize he31 :
        (⟨[], q₃, List.replicate A₂ Alpha3.a ++ List.replicate B₂ Alpha3.b ++ [.c]⟩ :
          JumpConfig Alpha3 Q) = e31 at hrest3'
      generalize he32 : (⟨[], qf, []⟩ : JumpConfig Alpha3 Q) = e32 at hrest3'
      cases hrest3' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have heq := he31.trans he32.symm
        simp only [JumpConfig.mk.injEq] at heq
        have := congr_arg List.length heq.2.2
        simp at this
      | @head _ _ hstep3 hrest3_tail =>
        rw [← he31] at hstep3
        subst he32
        rcases step_ab_c_of_no_early_c hlang hqf (by omega) hpre3 hstep3 hrest3_tail
          (by omega) with
          ⟨q₄, i₂, hi₂1, hi₂A, hrule3, hnext3⟩ |
          ⟨q₄, i₂, j₄, hi₂1, hi₂A, hj₄1, hj₄B, hrule3, hsub3, hov3, hnext3⟩ |
          ⟨q₄, s, hs1, hsB, hrule3, _, _, _⟩
        · -- Subcase 2a: `q₃` deletes pure `a^{i₂}`.
          subst hnext3
          have hi₂_le : i₂ ≤ K := by simpa [List.length_replicate] using A.rule_length_le hrule3
          let A₃ := A₂ - i₂
          let W₂a : List Alpha3 :=
            List.replicate (n - i₁ - i₂) .a ++ List.replicate (n - j₂ - j₃) .b ++
              List.replicate i₁ .a ++ List.replicate (j₂ + j₃) .b ++ [.c] ++
              List.replicate i₂ .a
          have hW₂a_acc : W₂a ∈ A.language := by
            rw [GRLOWJFA.mem_language_iff]
            have h1 : A.Steps ⟨[], A.start, W₂a⟩
                ⟨[], p₀, List.replicate A₃ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                  (List.replicate (d₁ + B₂) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a)⟩ := by
              have ha : List.replicate d₀ Alpha3.a ++ List.replicate A₃ Alpha3.a ++
                  List.replicate r₀ Alpha3.a = List.replicate (n - i₁ - i₂) Alpha3.a := by
                rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
              have hb : List.replicate s₀ Alpha3.b ++ List.replicate (d₁ + B₂) Alpha3.b =
                  List.replicate (n - j₂ - j₃) Alpha3.b := by
                rw [← List.replicate_add]; congr 1; omega
              have heq : W₂a = List.replicate d₀ .a ++
                  (List.replicate A₃ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                    (List.replicate (d₁ + B₂) .b ++ List.replicate i₁ .a ++
                      List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a)) := by
                simp only [W₂a, ← ha, ← hb, List.append_assoc]
              rw [heq]
              exact hhead0.toSteps [] _
            have hsub0' : A.NoActiveSubword p₀ (List.replicate A₃ .a) := by
              refine hsub0.of_infix ⟨[], List.replicate (i₁ + i₂) .a, ?_⟩
              rw [List.nil_append, ← List.replicate_add]; congr 1; omega
            have hov0' : NoRightOverlap (List.replicate A₃ Alpha3.a)
                (List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b) := by
              refine noRightOverlap_of_suffix hov0 ⟨List.replicate (i₁ + i₂) .a, ?_⟩
              rw [← List.replicate_add]; congr 1; omega
            have h2 : A.Step
                ⟨[], p₀, List.replicate A₃ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                  (List.replicate (d₁ + B₂) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a)⟩
                ⟨List.replicate A₃ .a, p₁,
                  List.replicate (d₁ + B₂) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a⟩ := by
              simpa only [List.nil_append] using GRLOWJFA.Step.jump (A := A) (t := [])
                (v := List.replicate (d₁ + B₂) .b ++ List.replicate i₁ .a ++
                  List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a)
                hrule0 hsub0' hov0'
            have h3 : A.Steps
                ⟨List.replicate A₃ .a, p₁,
                  List.replicate (d₁ + B₂) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a⟩
                ⟨List.replicate A₃ .a, qA,
                  List.replicate B₂ .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a⟩ := by
              have heq : List.replicate (d₁ + B₂) Alpha3.b ++ List.replicate i₁ Alpha3.a ++
                    List.replicate (j₂ + j₃) Alpha3.b ++ [.c] ++ List.replicate i₂ Alpha3.a =
                  List.replicate d₁ .b ++
                    (List.replicate B₂ .b ++ List.replicate i₁ .a ++
                      List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a) := by
                simp only [List.replicate_add, List.append_assoc]
              rw [heq]
              exact hhead1.toSteps _ _
            have hsubA_b : A.NoActiveSubword qA (List.replicate B₂ .b) := by
              refine hnoA.of_infix ⟨[], List.replicate (j₂ + j₃) .b ++ [.c], ?_⟩
              rw [List.nil_append, ← List.append_assoc, ← List.replicate_add]
              congr 2; omega
            have hovA_b : NoRightOverlap (List.replicate B₂ Alpha3.b)
                (List.replicate i₁ Alpha3.a ++ List.replicate j₂ Alpha3.b) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₁ ≠ 0)
              rw [hk, List.replicate_succ, List.cons_append]
              exact noRightOverlap_of_not_mem_head (by simp)
            have h4 : A.Step
                ⟨List.replicate A₃ .a, qA,
                  List.replicate B₂ .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++ List.replicate i₂ .a⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₂ .b, q₂,
                  List.replicate j₃ .b ++ [.c] ++ List.replicate i₂ .a⟩ := by
              have heq : List.replicate B₂ Alpha3.b ++ List.replicate i₁ Alpha3.a ++
                    List.replicate (j₂ + j₃) Alpha3.b ++ [.c] ++ List.replicate i₂ Alpha3.a =
                  List.replicate B₂ .b ++ (List.replicate i₁ .a ++ List.replicate j₂ .b) ++
                    (List.replicate j₃ .b ++ [.c] ++ List.replicate i₂ .a) := by
                simp only [List.replicate_add, List.append_assoc]
              rw [heq]
              exact .jump hruleA hsubA_b hovA_b
            have h5 : A.Steps
                ⟨List.replicate A₃ .a ++ List.replicate B₂ .b, q₂,
                  List.replicate j₃ .b ++ [.c] ++ List.replicate i₂ .a⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₂ .b, q₃,
                  [.c] ++ List.replicate i₂ .a⟩ := by
              simpa only [List.append_assoc] using hhead2.toSteps
                (List.replicate A₃ .a ++ List.replicate B₂ .b) ([.c] ++ List.replicate i₂ .a)
            have hsub3_c : A.NoActiveSubword q₃ [.c] :=
              hno3.of_infix ⟨List.replicate (B₁ - j₂ - j₃) .b, [], by simp⟩
            have hov3_c : NoRightOverlap [Alpha3.c] (List.replicate i₂ Alpha3.a) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₂ ≠ 0)
              rw [hk, List.replicate_succ]
              exact noRightOverlap_of_not_mem_head (by simp)
            have h6 : A.Step
                ⟨List.replicate A₃ .a ++ List.replicate B₂ .b, q₃,
                  [.c] ++ List.replicate i₂ .a⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₂ .b ++ [.c], q₄, []⟩ := by
              simpa only [List.append_nil] using
                GRLOWJFA.Step.jump (A := A) (t := List.replicate A₃ .a ++ List.replicate B₂ .b)
                  (u := [.c]) (v := []) hrule3 hsub3_c hov3_c
            have h7 : A.Step
                ⟨List.replicate A₃ .a ++ List.replicate B₂ .b ++ [.c], q₄, []⟩
                ⟨[], q₄, List.replicate A₃ .a ++ List.replicate B₂ .b ++ [.c]⟩ := by
              simpa using GRLOWJFA.Step.wrap (A := A) (by simp) (A.noActiveSubword_nil q₄)
            exact ⟨qf, hqf,
              ((((((h1.tail h2).trans h3).tail h4).trans h5).tail h6).tail h7).trans hrest3_tail⟩
          rw [hlang] at hW₂a_acc
          have hi2_ne : List.replicate i₂ Alpha3.a ≠ [] := by
            intro h0; have := congr_arg List.length h0; simp at this; omega
          exact append_c_nonempty_not_mem_dyckC
            (List.replicate (n - i₁ - i₂) .a ++ List.replicate (n - j₂ - j₃) .b ++
              List.replicate i₁ .a ++ List.replicate (j₂ + j₃) .b)
            (List.replicate i₂ .a) hi2_ne hW₂a_acc
        · -- Subcase 2b: `q₃` deletes mixed `a^{i₂} b^{j₄}`. Complete Pass 3 to `q₅`.
          subst hnext3
          have hij₂ : i₂ + j₄ ≤ K := by
            simpa [List.length_append, List.length_replicate] using A.rule_length_le hrule3
          let A₃ := A₂ - i₂
          have hLA₃_ne : List.replicate A₃ Alpha3.a ≠ [] := by
            intro h0; have := congr_arg List.length h0; simp at this; omega
          rcases pure_b_c_to_wrap hlang hLA₃_ne hqf (B₂ - j₄) (hpre3.tail hstep3) hrest3_tail with
            ⟨j₅, q₅, hj₅, hhead4, hno5, hrest5⟩
          have hj₅_le : j₅ ≤ M :=
            pure_b_headSteps_le hlang hqf hi₂A hj₄B hj₅ hpre3 hrule3 hsub3 hov3 hhead4 hno5
              hLA₃_ne hrest5
          let B₃ := B₂ - j₄ - j₅
          let W₂b : List Alpha3 :=
            List.replicate (n - i₁ - i₂) .a ++ List.replicate (n - j₂ - j₃ - j₄ - j₅) .b ++
              List.replicate i₁ .a ++ List.replicate (j₂ + j₃) .b ++ [.c] ++
              (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)
          have hW₂b_acc : W₂b ∈ A.language := by
            rw [GRLOWJFA.mem_language_iff]
            have h1 : A.Steps ⟨[], A.start, W₂b⟩
                ⟨[], p₀, List.replicate A₃ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                  (List.replicate (d₁ + B₃) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b))⟩ := by
              have ha : List.replicate d₀ Alpha3.a ++ List.replicate A₃ Alpha3.a ++
                  List.replicate r₀ Alpha3.a = List.replicate (n - i₁ - i₂) Alpha3.a := by
                rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
              have hb : List.replicate s₀ Alpha3.b ++ List.replicate (d₁ + B₃) Alpha3.b =
                  List.replicate (n - j₂ - j₃ - j₄ - j₅) Alpha3.b := by
                rw [← List.replicate_add]; congr 1; omega
              have heq : W₂b = List.replicate d₀ .a ++
                  (List.replicate A₃ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                    (List.replicate (d₁ + B₃) .b ++ List.replicate i₁ .a ++
                      List.replicate (j₂ + j₃) .b ++ [.c] ++
                      (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b))) := by
                simp only [W₂b, ← ha, ← hb, List.append_assoc]
              rw [heq]
              exact hhead0.toSteps [] _
            have hsub0' : A.NoActiveSubword p₀ (List.replicate A₃ .a) := by
              refine hsub0.of_infix ⟨[], List.replicate (i₁ + i₂) .a, ?_⟩
              rw [List.nil_append, ← List.replicate_add]; congr 1; omega
            have hov0' : NoRightOverlap (List.replicate A₃ Alpha3.a)
                (List.replicate r₀ Alpha3.a ++ List.replicate s₀ Alpha3.b) := by
              refine noRightOverlap_of_suffix hov0 ⟨List.replicate (i₁ + i₂) .a, ?_⟩
              rw [← List.replicate_add]; congr 1; omega
            have h2 : A.Step
                ⟨[], p₀, List.replicate A₃ .a ++ (List.replicate r₀ .a ++ List.replicate s₀ .b) ++
                  (List.replicate (d₁ + B₃) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b))⟩
                ⟨List.replicate A₃ .a, p₁,
                  List.replicate (d₁ + B₃) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩ := by
              simpa only [List.nil_append] using GRLOWJFA.Step.jump (A := A) (t := [])
                (v := List.replicate (d₁ + B₃) .b ++ List.replicate i₁ .a ++
                  List.replicate (j₂ + j₃) .b ++ [.c] ++
                  (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b))
                hrule0 hsub0' hov0'
            have h3 : A.Steps
                ⟨List.replicate A₃ .a, p₁,
                  List.replicate (d₁ + B₃) .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩
                ⟨List.replicate A₃ .a, qA,
                  List.replicate B₃ .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩ := by
              have heq : List.replicate (d₁ + B₃) Alpha3.b ++ List.replicate i₁ Alpha3.a ++
                    List.replicate (j₂ + j₃) Alpha3.b ++ [.c] ++
                    (List.replicate i₂ Alpha3.a ++ List.replicate (j₄ + j₅) Alpha3.b) =
                  List.replicate d₁ .b ++
                    (List.replicate B₃ .b ++ List.replicate i₁ .a ++
                      List.replicate (j₂ + j₃) .b ++ [.c] ++
                      (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)) := by
                simp only [List.replicate_add, List.append_assoc]
              rw [heq]
              exact hhead1.toSteps _ _
            have hsubA_b : A.NoActiveSubword qA (List.replicate B₃ .b) := by
              refine hnoA.of_infix ⟨[], List.replicate (j₂ + j₃ + j₄ + j₅) .b ++ [.c], ?_⟩
              rw [List.nil_append, ← List.append_assoc, ← List.replicate_add]
              congr 2; omega
            have hovA_b : NoRightOverlap (List.replicate B₃ Alpha3.b)
                (List.replicate i₁ Alpha3.a ++ List.replicate j₂ Alpha3.b) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₁ ≠ 0)
              rw [hk, List.replicate_succ, List.cons_append]
              exact noRightOverlap_of_not_mem_head (by simp)
            have h4 : A.Step
                ⟨List.replicate A₃ .a, qA,
                  List.replicate B₃ .b ++ List.replicate i₁ .a ++
                    List.replicate (j₂ + j₃) .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b, q₂,
                  List.replicate j₃ .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩ := by
              have heq : List.replicate B₃ Alpha3.b ++ List.replicate i₁ Alpha3.a ++
                    List.replicate (j₂ + j₃) Alpha3.b ++ [.c] ++
                    (List.replicate i₂ Alpha3.a ++ List.replicate (j₄ + j₅) Alpha3.b) =
                  List.replicate B₃ .b ++ (List.replicate i₁ .a ++ List.replicate j₂ .b) ++
                    (List.replicate j₃ .b ++ [.c] ++
                      (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)) := by
                simp only [List.replicate_add, List.append_assoc]
              rw [heq]
              exact .jump hruleA hsubA_b hovA_b
            have h5 : A.Steps
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b, q₂,
                  List.replicate j₃ .b ++ [.c] ++
                    (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b, q₃,
                  [.c] ++ (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩ := by
              simpa only [List.append_assoc] using hhead2.toSteps
                (List.replicate A₃ .a ++ List.replicate B₃ .b)
                ([.c] ++ (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b))
            have hsub3_c : A.NoActiveSubword q₃ [.c] :=
              hno3.of_infix ⟨List.replicate (B₁ - j₂ - j₃) .b, [], by simp⟩
            have hov3_c : NoRightOverlap [Alpha3.c]
                (List.replicate i₂ Alpha3.a ++ List.replicate j₄ Alpha3.b) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₂ ≠ 0)
              rw [hk, List.replicate_succ, List.cons_append]
              exact noRightOverlap_of_not_mem_head (by simp)
            have h6 : A.Step
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b, q₃,
                  [.c] ++ (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b)⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b ++ [.c], q₄,
                  List.replicate j₅ .b⟩ := by
              have heq : [.c] ++ (List.replicate i₂ Alpha3.a ++ List.replicate (j₄ + j₅) Alpha3.b) =
                  [.c] ++ (List.replicate i₂ .a ++ List.replicate j₄ .b) ++
                    List.replicate j₅ .b := by
                simp only [List.replicate_add, List.append_assoc]
              rw [heq]
              exact .jump hrule3 hsub3_c hov3_c
            have h7 : A.Steps
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b ++ [.c], q₄,
                  List.replicate j₅ .b⟩
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b ++ [.c], q₅, []⟩ := by
              simpa only [List.append_nil] using hhead4.toSteps
                (List.replicate A₃ .a ++ List.replicate B₃ .b ++ [.c]) []
            have h8 : A.Step
                ⟨List.replicate A₃ .a ++ List.replicate B₃ .b ++ [.c], q₅, []⟩
                ⟨[], q₅, List.replicate A₃ .a ++ (List.replicate B₃ .b ++ [.c])⟩ := by
              simpa [List.append_assoc] using
                GRLOWJFA.Step.wrap (A := A) (by simp) (A.noActiveSubword_nil q₅)
            exact ⟨qf, hqf,
              (((((((h1.tail h2).trans h3).tail h4).trans h5).tail h6).trans h7).tail h8).trans
                hrest5⟩
          rw [hlang] at hW₂b_acc
          have hsuf_ne : List.replicate i₂ Alpha3.a ++ List.replicate (j₄ + j₅) Alpha3.b ≠ [] := by
            intro h0
            have := congr_arg List.length h0
            simp only [List.length_append, List.length_replicate, List.length_nil] at this
            omega
          exact append_c_nonempty_not_mem_dyckC
            (List.replicate (n - i₁ - i₂) .a ++ List.replicate (n - j₂ - j₃ - j₄ - j₅) .b ++
              List.replicate i₁ .a ++ List.replicate (j₂ + j₃) .b)
            (List.replicate i₂ .a ++ List.replicate (j₄ + j₅) .b) hsuf_ne hW₂b_acc
        · -- Pure-`b` from `q₃` contradicts `NoActiveSubword q₃ (b^B₂ c)`.
          exfalso
          rw [GRLOWJFA.noActiveSubword_iff] at hno3
          apply hno3 (List.replicate s .b) (GRLOWJFA.mem_activeWords.mpr ⟨q₄, hrule3⟩)
          refine ⟨[], List.replicate (B₂ - s) .b ++ [.c], ?_⟩
          rw [List.nil_append, ← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hsB]
    · -- Pure-`b` from `qA` contradicts `NoActiveSubword qA (b^B₁ c)`.
      exfalso
      rw [GRLOWJFA.noActiveSubword_iff] at hnoA
      apply hnoA (List.replicate s .b) (GRLOWJFA.mem_activeWords.mpr ⟨q₂, hruleA⟩)
      refine ⟨[], List.replicate (B₁ - s) .b ++ [.c], ?_⟩
      rw [List.nil_append, ← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hsB]

/-- `Dc^R ∈ GRLOWJ \ GLLOWJ`, witnessing `GRLOWJ ⊈ GLLOWJ`. -/
theorem exists_isGRLOWJ_not_isGLLOWJ :
    ∃ L : Language Alpha3, IsGRLOWJ L ∧ ¬ IsGLLOWJ L := by
  refine ⟨dyckC.reverse, ?_, ?_⟩
  · exact (isGRLOWJ_iff_reverse_isGLLOWJ _).mpr (by simpa using isGLLOWJ_dyckC)
  · intro h
    exact not_isGRLOWJ_dyckC (by simpa using (isGLLOWJ_iff_reverse_isGRLOWJ _).mp h)

/-- `Dc ∈ GLLOWJ \ GRLOWJ`, witnessing `GLLOWJ ⊈ GRLOWJ`. -/
theorem exists_isGLLOWJ_not_isGRLOWJ :
    ∃ L : Language Alpha3, IsGLLOWJ L ∧ ¬ IsGRLOWJ L :=
  ⟨dyckC, isGLLOWJ_dyckC, not_isGRLOWJ_dyckC⟩

/-- **Section 5 Proposition (`main.tex:323-325`)**: The language classes `GRLOWJ` and `GLLOWJ`
are incomparable. -/
theorem grlowj_gllowj_incomparable :
    ¬ (∀ L : Language Alpha3, IsGRLOWJ L → IsGLLOWJ L) ∧
    ¬ (∀ L : Language Alpha3, IsGLLOWJ L → IsGRLOWJ L) :=
  ⟨fun h ↦ let ⟨L, h1, h2⟩ := exists_isGRLOWJ_not_isGLLOWJ; h2 (h L h1),
   fun h ↦ let ⟨L, h1, h2⟩ := exists_isGLLOWJ_not_isGRLOWJ; h2 (h L h1)⟩

end Papers.arxiv_2106_02937
