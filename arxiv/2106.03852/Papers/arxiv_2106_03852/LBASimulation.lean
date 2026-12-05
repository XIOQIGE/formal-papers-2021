module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Circular One-Way Jumping Finite Automata", arXiv:2106.03852,
   https://arxiv.org/abs/2106.03852. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03852.Defs
public import Papers.arxiv_2106_03852.ContextSensitive
import Papers.arxiv_2106_03852.Kuroda
import Papers.arxiv_2106_03852.ReversalDuality
import Papers.arxiv_2106_03852.LBASimulationCore

/-!
# LBA Simulation Soundness and `GRCOWJ / GLCOWJ ⊆ CS`

This module proves the soundness invariant for the linear bounded automaton `grcowjfaToLBA`
constructed in `Papers.arxiv_2106_03852.LBASimulationCore` and combines it with Kuroda's
theorem (`LinearBoundedAutomaton.isContextSensitive_accepts`) and reversal duality to establish
`GRCOWJ α ⊆ CS α` and `GLCOWJ α ⊆ CS α` (the inclusion direction of Proposition 6, ``,
in `arXiv:2106.03852`).

## Main results

- `isGRCOWJ_isContextSensitive`, `isGLCOWJ_isContextSensitive`: every GRCOWJ / GLCOWJ language
  over a finite alphabet is context-sensitive.
- `GRCOWJ_subset_CS`, `GLCOWJ_subset_CS`: `GRCOWJ α ⊆ CS α` and `GLCOWJ α ⊆ CS α`.
-/

public section

namespace Papers.arxiv_2106_03852

universe u v

/-! ### Soundness Invariant for `grcowjfaToLBA` -/

private inductive ValidSimConfig {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) (w : List α) :
    LBAConfig (SimState Q α (maxRuleLen A)) (SimSym α) → Prop
  | startStep (p : Q) (z : List α) (k : ℕ) :
      A.StepStar (A.start, w) (p, z) →
      ValidSimConfig A w
        ([], .startStep p, .leftM, z.map .plain ++ List.replicate k .blank ++ [.rightM])
  | checkAccept (p : Q) (z : List α) (k : ℕ) (hd : SimSym α) (rest : List (SimSym α)) :
      hd :: rest = z.map .plain ++ List.replicate k .blank ++ [.rightM] →
      A.StepStar (A.start, w) (p, z) →
      ValidSimConfig A w ([.leftM], .checkAccept p, hd, rest)
  | scan (p : Q) (u v : List α) (k : ℕ) (hd : SimSym α) (rest : List (SimSym α)) :
      hd :: rest = v.map .plain ++ List.replicate k .blank ++ [.rightM] →
      (∀ y ∈ A.activeWords p, ¬ y <:+: u) →
      A.StepStar (A.start, w) (p, u ++ v) →
      ValidSimConfig A w (.leftM :: u.map .marked,
        .scan p ⟨tailWin (maxRuleLen A) u, tailWin_length_le _ _⟩, hd, rest)
  | matchRule (p q : Q) (u x_done x_rem v : List α) (hlen : x_rem.length ≤ maxRuleLen A)
      (k : ℕ) (hd : SimSym α) (rest : List (SimSym α)) :
      hd :: rest = v.map .plain ++ List.replicate k .blank ++ [.rightM] →
      ⟨p, x_done ++ x_rem, q⟩ ∈ A.rules →
      RightNearest (A.activeWords p) u (x_done ++ x_rem) →
      A.StepStar (A.start, w) (p, u ++ x_done ++ v) →
      ValidSimConfig A w (.leftM :: u.map .marked ++ List.replicate x_done.length .blank,
        .matchRule q ⟨x_rem, hlen⟩, hd, rest)
  | sortRewindLeft (q : Q) (T : List (SimSym α)) :
      (∀ x ∈ T, IsInner x) →
      A.StepStar (A.start, w) (q, extractPlain T ++ extractMarked T) →
      ValidSimConfig A w ([], .sortRewind q, .leftM, T ++ [.rightM])
  | sortRewindInner (q : Q) (L : List (SimSym α)) (s : SimSym α) (R T : List (SimSym α)) :
      L ++ [s] ++ R = T ++ [.rightM] →
      (∀ x ∈ T, IsInner x) →
      A.StepStar (A.start, w) (q, extractPlain T ++ extractMarked T) →
      ValidSimConfig A w (.leftM :: L, .sortRewind q, s, R)
  | sortRight (q : Q) (dirty : Bool) (L : List (SimSym α)) (s : SimSym α) (R T : List (SimSym α)) :
      L ++ [s] ++ R = T ++ [.rightM] →
      (∀ x ∈ T, IsInner x) →
      (dirty = false → L = []) →
      A.StepStar (A.start, w) (q, extractPlain T ++ extractMarked T) →
      ValidSimConfig A w (.leftM :: L, .sortRight q dirty, s, R)
  | sortCmp (q : Q) (dirty : Bool) (L : List (SimSym α)) (s₁ s₂ : SimSym α)
      (R T : List (SimSym α)) :
      L ++ [s₁] ++ [s₂] ++ R = T ++ [.rightM] →
      (∀ x ∈ T, IsInner x) →
      (dirty = false → (L ++ [s₁]).Pairwise (fun x y => symPrio x ≤ symPrio y)) →
      A.StepStar (A.start, w) (q, extractPlain T ++ extractMarked T) →
      ValidSimConfig A w (.leftM :: L ++ [s₁], .sortCmp q dirty s₁, s₂, R)
  | sortPut (q : Q) (L : List (SimSym α)) (s₁ s₂ : SimSym α) (R : List (SimSym α)) :
      IsInner s₁ → IsInner s₂ →
      (∀ x ∈ L ++ [s₂, s₁] ++ R, IsInner x) →
      A.StepStar (A.start, w)
        (q, extractPlain (L ++ [s₂, s₁] ++ R) ++ extractMarked (L ++ [s₂, s₁] ++ R)) →
      ValidSimConfig A w (.leftM :: L, .sortPut q s₂, s₁, s₁ :: R ++ [.rightM])
  | unmarkLeft (q : Q) (T : List (SimSym α)) (z : List α) (k : ℕ) :
      (∀ x ∈ T, IsInner x) →
      T.map unmarkSym = z.map .plain ++ List.replicate k .blank →
      (∀ x ∈ T, ∀ a, x ≠ .marked a) →
      A.StepStar (A.start, w) (q, z) →
      ValidSimConfig A w ([], .unmark q, .leftM, T ++ [.rightM])
  | unmarkInner (q : Q) (L : List (SimSym α)) (s : SimSym α) (R T : List (SimSym α))
      (z : List α) (k : ℕ) :
      L ++ [s] ++ R = T ++ [.rightM] →
      (∀ x ∈ T, IsInner x) →
      T.map unmarkSym = z.map .plain ++ List.replicate k .blank →
      (∀ x ∈ R, ∀ a, x ≠ .marked a) →
      A.StepStar (A.start, w) (q, z) →
      ValidSimConfig A w (.leftM :: L, .unmark q, s, R)
  | acceptState (l : List (SimSym α)) (hd : SimSym α) (r : List (SimSym α)) :
      w ∈ A.accepts → ValidSimConfig A w (l, .acceptState, hd, r)

private lemma split_rightM_inner {α : Type u} {L R T : List (SimSym α)} {s : SimSym α}
    (hEq : L ++ [s] ++ R = T ++ [.rightM]) (_ : ∀ x ∈ T, IsInner x) (hs : IsInner s) :
    ∃ R', R = R' ++ [.rightM] ∧ T = L ++ [s] ++ R' := by
  cases R using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at hEq
    have hlast := List.append_inj_right' hEq rfl
    simp only [List.cons.injEq, and_true] at hlast
    exact absurd hlast (isInner_ne_markers hs).2
  | append_singleton R' b =>
    have hEq' : (L ++ [s] ++ R') ++ [b] = T ++ [.rightM] := by simpa [List.append_assoc] using hEq
    have hb : b = .rightM := (List.cons.inj (List.append_inj_right' hEq' rfl)).1
    have hT' : T = L ++ [s] ++ R' := (List.append_inj_left' hEq' rfl).symm
    exact ⟨R', by rw [hb], hT'⟩

private lemma split_rightM_eq {α : Type u} {L R T : List (SimSym α)}
    (hEq : L ++ [.rightM] ++ R = T ++ [.rightM]) (hT : ∀ x ∈ T, IsInner x) :
    L = T ∧ R = [] := by
  cases R using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at hEq
    exact ⟨List.append_inj_left' hEq rfl, rfl⟩
  | append_singleton R' b =>
    exfalso
    have hEq' : (L ++ [.rightM] ++ R') ++ [b] = T ++ [.rightM] := by
      simpa [List.append_assoc] using hEq
    have hT' : L ++ [.rightM] ++ R' = T := List.append_inj_left' hEq' rfl
    have hmem : SimSym.rightM ∈ T := by rw [← hT']; simp
    exact (isInner_ne_markers (hT _ hmem)).2 rfl

private lemma validSimConfig_step {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (A : GRCOWJFA α Q) {w : List α}
    {cfg₁ cfg₂ : LBAConfig (SimState Q α (maxRuleLen A)) (SimSym α)}
    (hv : ValidSimConfig A w cfg₁) (hst : (grcowjfaToLBA A).Step cfg₁ cfg₂) :
    ValidSimConfig A w cfg₂ := by
  classical
  have get_sr : ∀ {r}, r ∈ (grcowjfaToLBA A).rules → IsSimRule A r :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mp h
  cases hv with
  | startStep p z k hstar =>
    generalize hc : ([], SimState.startStep p, SimSym.leftM,
      z.map SimSym.plain ++ List.replicate k .blank ++ [.rightM]) = cfg₁ at hst
    cases hst with
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, ht⟩
      cases get_sr hr with
      | startMove p' =>
        simp only [SimState.startStep.injEq] at hst_eq
        subst hst_eq
        exact ValidSimConfig.checkAccept p z k b t ht.symm hstar
      | _ => simp at hst_eq
  | checkAccept p z k hd rest hdec hstar =>
    generalize hc : ([SimSym.leftM], SimState.checkAccept p, hd, rest) = cfg₁ at hst
    cases hst with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, rfl⟩
      cases get_sr hr with
      | acceptBlank p' hp =>
        simp only [SimState.checkAccept.injEq] at hst_eq; subst hst_eq
        have hz : z = [] := by
          cases z with
          | nil => rfl
          | cons _ _ => simp [hread] at hdec
        subst hz
        exact ValidSimConfig.acceptState _ _ _ ((GRCOWJFA.mem_accepts_iff A).mpr ⟨p, hp, hstar⟩)
      | acceptRight p' hp =>
        simp only [SimState.checkAccept.injEq] at hst_eq; subst hst_eq
        have hz : z = [] := by
          cases z with
          | nil => rfl
          | cons _ _ => simp [hread] at hdec
        subst hz
        exact ValidSimConfig.acceptState _ _ _ ((GRCOWJFA.mem_accepts_iff A).mpr ⟨p, hp, hstar⟩)
      | beginScan p' a =>
        simp only [SimState.checkAccept.injEq] at hst_eq; subst hst_eq
        have hstep := ValidSimConfig.scan (A := A) (w := w) p [] z k (.plain a) rest
          (by simpa [hread] using hdec)
          (fun y hy hinf => by
            obtain ⟨s, t, hst⟩ := hinf
            have hnil : s = [] ∧ y = [] ∧ t = [] := by
              have := congrArg List.length hst
              simp only [List.length_append, List.length_nil, Nat.add_eq_zero_iff,
                List.length_eq_zero_iff] at this
              exact ⟨this.1.1, this.1.2, this.2⟩
            obtain ⟨q', hq'⟩ := (GRCOWJFA.mem_activeWords_iff A).mp hy
            exact A.nonempty_word ⟨p, y, q'⟩ hq' hnil.2.1)
          (by simpa using hstar)
        simpa [tailWin_nil] using hstep
      | _ => simp at hst_eq
    | @right _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | scan p u v k hd rest hdec hno hstar =>
    generalize hc : (SimSym.leftM :: u.map .marked,
      SimState.scan p ⟨tailWin (maxRuleLen A) u, tailWin_length_le _ _⟩, hd, rest) = cfg₁ at hst
    cases hst with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, rfl⟩
      cases get_sr hr with
      | scanCommit jr hjr win a hov =>
        simp only [SimState.scan.injEq] at hst_eq
        rcases hst_eq with ⟨hp_eq, hwin_eq⟩
        subst hp_eq
        have hwin_val : win.1 = tailWin (maxRuleLen A) u := congrArg Subtype.val hwin_eq.symm
        rw [hwin_val] at hov
        have hnear : RightNearest (A.activeWords jr.left) u jr.word :=
          rightNearest_iff.mpr
            ⟨hno, noWinOverlap_iff.mp ((noWinOverlap_tailWin_iff (le_maxRuleLen A hjr)).mp hov)⟩
        have hres := ValidSimConfig.matchRule (A := A) (w := w) jr.left jr.right u [] jr.word v
          (le_maxRuleLen A hjr) k (.plain a) rest (by simpa [hread] using hdec)
          (by simpa using hjr) (by simpa using hnear) (by simpa using hstar)
        simpa using hres
      | _ => simp at hst_eq hdir
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, hbt⟩
      cases get_sr hr with
      | scanSkip p' win a hno_suf =>
        simp only [SimState.scan.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, hwin_eq⟩
        have hwin_val : win.1 = tailWin (maxRuleLen A) u := congrArg Subtype.val hwin_eq.symm
        cases v with
        | nil =>
          cases k with
          | zero => simp [hread] at hdec
          | succ _ => simp [hread, List.replicate_succ] at hdec
        | cons a' v' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, hread,
            SimSym.plain.injEq] at hdec
          rcases hdec with ⟨rfl, hrest_eq⟩
          have hno' : ∀ y ∈ A.activeWords p, ¬ y <:+: u ++ [a] := by
            intro y hy hinf
            obtain ⟨q', hq'⟩ := (GRCOWJFA.mem_activeWords_iff A).mp hy
            rcases (infix_append_singleton_iff (A.nonempty_word ⟨p, y, q'⟩ hq')).mp hinf with
              h1 | h2
            · exact hno y hy h1
            · have hsuf := (suffix_tailWin_iff (activeWords_length_le A hy)).mpr h2
              rw [← slideWin_tailWin (one_le_maxRuleLen A), ← hwin_val] at hsuf
              exact hno_suf y hy hsuf
          have hsub : (⟨slideWin (maxRuleLen A) win.1 a, slideWin_length_le _ _ _⟩ :
                {l : List α // l.length ≤ maxRuleLen A}) =
              ⟨tailWin (maxRuleLen A) (u ++ [a]), tailWin_length_le _ _⟩ :=
            Subtype.ext (by dsimp only; rw [hwin_val, slideWin_tailWin (one_le_maxRuleLen A)])
          rw [hsub]
          have hres := ValidSimConfig.scan (A := A) (w := w) p (u ++ [a]) v' k b t
            (by rw [← hbt, hrest_eq]) hno' (by simpa [List.append_assoc] using hstar)
          simpa [List.map_append, List.append_assoc] using hres
      | _ => simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | matchRule p q u x_done x_rem v hlen k hd rest hdec hmem hnear hstar =>
    generalize hc : (SimSym.leftM :: u.map .marked ++ List.replicate x_done.length .blank,
      SimState.matchRule q ⟨x_rem, hlen⟩, hd, rest) = cfg₁ at hst
    cases hst with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, rfl⟩
      cases get_sr hr with
      | matchDone q' s hs =>
        simp only [SimState.matchRule.injEq, Subtype.mk.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, hx_nil⟩
        subst hx_nil
        simp only [List.append_nil] at hmem hnear
        have hstepA : A.Step (p, u ++ x_done ++ v) (q, v ++ u) :=
          GRCOWJFA.Step.jump hmem hnear
        let T : List (SimSym α) :=
          u.map .marked ++ List.replicate x_done.length .blank ++
            v.map .plain ++ List.replicate k .blank
        have hT_in : ∀ x ∈ T, IsInner x := by
          intro x hx
          simp only [T, List.mem_append, List.mem_map, List.mem_replicate] at hx
          rcases hx with ((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩
          · exact isInner_marked _
          · exact isInner_blank
          · exact isInner_plain _
          · exact isInner_blank
        have hplT : extractPlain T = v := by
          simp [T, extractPlain_append, extractPlain_map_plain, extractPlain_map_marked,
            extractPlain_replicate_blank]
        have hmkT : extractMarked T = u := by
          simp [T, extractMarked_append, extractMarked_map_plain, extractMarked_map_marked,
            extractMarked_replicate_blank]
        have hcat : (u.map .marked ++ List.replicate x_done.length .blank) ++ [s] ++ rest =
            T ++ [.rightM] := by
          dsimp only at hread
          rw [← hread]
          simp only [List.append_assoc, List.singleton_append, hdec, T]
        exact ValidSimConfig.sortRewindInner q _ s rest T hcat hT_in
          (by rw [hplT, hmkT]; exact hstar.tail hstepA)
      | _ => simp at hst_eq hdir
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, hbt⟩
      cases get_sr hr with
      | matchCons q' a rem' hlen' =>
        simp only [SimState.matchRule.injEq, Subtype.mk.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, hx_eq⟩
        subst hx_eq
        cases v with
        | nil =>
          cases k with
          | zero => simp [hread] at hdec
          | succ _ => simp [hread, List.replicate_succ] at hdec
        | cons a' v' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, hread,
            SimSym.plain.injEq] at hdec
          rcases hdec with ⟨rfl, hrest_eq⟩
          have hcat1 : (x_done ++ [a]) ++ rem' = x_done ++ (a :: rem') := by
            simp [List.append_assoc]
          have hcat2 : u ++ (x_done ++ [a]) ++ v' = u ++ x_done ++ (a :: v') := by
            simp [List.append_assoc]
          have hres := ValidSimConfig.matchRule (A := A) (w := w) p q u (x_done ++ [a]) rem' v'
            (by simp at hlen'; omega) k b t (by rw [← hbt, hrest_eq])
            (by rw [hcat1]; exact hmem) (by rw [hcat1]; exact hnear)
            (by rw [hcat2]; exact hstar)
          simpa [List.length_append, List.replicate_succ', List.append_assoc] using hres
      | _ => simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | sortRewindLeft q T hT hstar =>
    generalize hc : ([], SimState.sortRewind q, SimSym.leftM, T ++ [.rightM]) = cfg₁ at hst
    cases hst with
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, _, ht⟩
      cases get_sr hr with
      | rewindDone q' =>
        simp only [SimState.sortRewind.injEq] at hst_eq; subst hst_eq
        exact ValidSimConfig.sortRight q false [] b t T (by simpa using ht.symm) hT
          (fun _ => rfl) hstar
      | _ => simp at hst_eq hdir
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, hread, _⟩
      cases get_sr hr with
      | rewindInner _ _ hs' =>
        dsimp only at hread
        exact absurd hread.symm (isInner_ne_markers hs').1
      | _ => simp at hst_eq hdir hread
  | sortRewindInner q L s R T hEq hT hstar =>
    generalize hc : (SimSym.leftM :: L, SimState.sortRewind q, s, R) = cfg₁ at hst
    cases hst with
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨hl_eq, hst_eq, hread, rfl⟩
      have hsr := get_sr hr
      have hq_write : r.nextState = .sortRewind q ∧ r.write = s := by
        cases hsr with
        | rewindInner q' s' _ =>
          simp only [SimState.sortRewind.injEq] at hst_eq; subst hst_eq; exact ⟨rfl, hread.symm⟩
        | rewindRight q' =>
          simp only [SimState.sortRewind.injEq] at hst_eq; subst hst_eq; exact ⟨rfl, hread.symm⟩
        | _ => simp at hst_eq hdir
      rw [hq_write.1, hq_write.2]
      cases L using List.reverseRecOn with
      | nil =>
        have hl0 : l = [] ∧ b = .leftM := by
          cases l with
          | nil => simpa using hl_eq.symm
          | cons _ _ => have := congrArg List.length hl_eq; simp at this
        rcases hl0 with ⟨rfl, rfl⟩
        have hsrT : s :: R = T ++ [.rightM] := by simpa using hEq
        rw [hsrT]
        exact ValidSimConfig.sortRewindLeft q T hT hstar
      | append_singleton L' x =>
        have hl_eq' : (SimSym.leftM :: L') ++ [x] = l ++ [b] := hl_eq
        have hl_l : l = SimSym.leftM :: L' := (List.append_inj_left' hl_eq' rfl).symm
        have hl_b : b = x := (List.cons.inj (List.append_inj_right' hl_eq' rfl)).1.symm
        subst hl_l; subst b
        exact ValidSimConfig.sortRewindInner q L' x (s :: R) T
          (by simpa [List.append_assoc] using hEq) hT hstar
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @right _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, hread, _⟩
      have hs_nl : s ≠ .leftM := by
        have hm : s ∈ T ++ [.rightM] := by rw [← hEq]; simp
        rcases List.mem_append.mp hm with h1 | h2
        · exact (isInner_ne_markers (hT s h1)).1
        · rw [List.mem_singleton.mp h2]; simp
      cases get_sr hr with
      | rewindDone _ => dsimp only at hread; exact absurd hread hs_nl
      | _ => simp at hst_eq hdir
  | sortRight q dirty L s R T hEq hT hd0 hstar =>
    generalize hc : (SimSym.leftM :: L, SimState.sortRight q dirty, s, R) = cfg₁ at hst
    cases hst with
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, ht⟩
      cases get_sr hr with
      | sortStart q' d' s' hs' =>
        simp only [SimState.sortRight.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl⟩
        subst hread
        refine ValidSimConfig.sortCmp q dirty L s b t T
          (by simpa [ht, List.append_assoc] using hEq) hT ?_ hstar
        intro hdf
        rw [hd0 hdf]
        exact List.pairwise_singleton _ _
      | _ => simp at hst_eq hdir
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨hl_eq, hst_eq, hread, rfl⟩
      cases get_sr hr with
      | sortEndEmpty q' =>
        simp only [SimState.sortRight.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl⟩
        have hL0 : L = [] := hd0 rfl
        subst hL0
        have hl0 : l = [] ∧ b = .leftM := by
          cases l with
          | nil => simpa using hl_eq.symm
          | cons _ _ => have := congrArg List.length hl_eq; simp at this
        rcases hl0 with ⟨rfl, rfl⟩
        have hT0 : T = [] ∧ R = [] := by
          dsimp only at hread
          rw [hread] at hEq
          have := split_rightM_eq hEq hT
          exact ⟨this.1.symm, this.2⟩
        rcases hT0 with ⟨rfl, rfl⟩
        exact ValidSimConfig.unmarkLeft q [] [] 0 (by simp) rfl (by simp)
          (by simpa [extractPlain_nil, extractMarked_nil] using hstar)
      | _ => simp at hst_eq hdir
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | sortCmp q dirty L s₁ s₂ R T hEq hT hpw hstar =>
    generalize hc : (SimSym.leftM :: L ++ [s₁], SimState.sortCmp q dirty s₁, s₂, R) = cfg₁ at hst
    cases hst with
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, ht⟩
      cases get_sr hr with
      | sortCmpOk q' d' s₁' s₂' hs₁' hs₂' hle =>
        simp only [SimState.sortCmp.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl, rfl⟩
        subst hread
        have hres := ValidSimConfig.sortCmp (A := A) (w := w) q dirty (L ++ [s₁]) s₂ b t T
          (by simpa [ht, List.append_assoc] using hEq) hT
          (fun hdf => pairwise_append_singleton_of_last (hpw hdf) hle) hstar
        simpa [List.append_assoc] using hres
      | _ => simp at hst_eq hdir
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨hl_eq, hst_eq, hread, rfl⟩
      have hl_eq' : (SimSym.leftM :: L) ++ [s₁] = l ++ [b] := hl_eq
      have hl_l : l = SimSym.leftM :: L := (List.append_inj_left' hl_eq' rfl).symm
      have hl_b : b = s₁ := (List.cons.inj (List.append_inj_right' hl_eq' rfl)).1.symm
      subst hl_l; subst b
      cases get_sr hr with
      | sortCmpSwap q' d' s₁' s₂' hs₁' hs₂' hgt =>
        simp only [SimState.sortCmp.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl, rfl⟩
        subst hread
        obtain ⟨R', rfl, hT_eq⟩ := split_rightM_inner
          (L := L ++ [s₁]) (s := s₂) (R := R) (T := T)
          (by simpa [List.append_assoc] using hEq) hT hs₂'
        have hT_swap : ∀ x ∈ L ++ [s₂, s₁] ++ R', IsInner x := by
          intro x hx
          have hx' : x ∈ T := by
            rw [hT_eq]
            simp only [List.mem_append, List.mem_cons] at hx ⊢
            tauto
          exact hT x hx'
        have hpl := swap_preserves_plain L R' hgt
        have hmk := swap_preserves_marked L R' hgt
        have hT_eq' : T = L ++ [s₁, s₂] ++ R' := by simpa [List.append_assoc] using hT_eq
        rw [hT_eq', ← hpl, ← hmk] at hstar
        exact ValidSimConfig.sortPut q L s₁ s₂ R' hs₁' hs₂' hT_swap hstar
      | sortCmpEndDirty q' s₁' hs₁' =>
        simp only [SimState.sortCmp.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl, rfl⟩
        dsimp only at hread
        subst hread
        exact ValidSimConfig.sortRewindInner q L s₁ (.rightM :: R) T
          (by simpa [List.append_assoc] using hEq) hT hstar
      | sortCmpEndClean q' s₁' hs₁' =>
        simp only [SimState.sortCmp.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl, rfl⟩
        have hTR : L ++ [s₁] = T ∧ R = [] :=
          split_rightM_eq (by simpa [hread, List.append_assoc] using hEq) hT
        rcases hTR with ⟨hLT, rfl⟩
        have hpwT : T.Pairwise (fun x y => symPrio x ≤ symPrio y) := hLT ▸ hpw rfl
        have hdec := pairwise_prio_decomp hT hpwT
        have hunm : T.map unmarkSym =
            (extractPlain T ++ extractMarked T).map .plain ++
              List.replicate (T.count .blank) .blank := by
          conv_lhs => rw [hdec]
          simp [List.map_append, List.map_map, List.map_replicate, Function.comp_def,
            unmarkSym_plain, unmarkSym_marked, unmarkSym_blank]
        exact ValidSimConfig.unmarkInner q L s₁ [.rightM] T
          (extractPlain T ++ extractMarked T) (T.count .blank)
          (by simp [hLT]) hT hunm (by simp) hstar
      | _ => simp at hst_eq hdir
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | sortPut q L s₁ s₂ R hs₁ hs₂ hT hstar =>
    generalize hc : (SimSym.leftM :: L, SimState.sortPut q s₂, s₁, s₁ :: R ++ [.rightM]) =
      cfg₁ at hst
    cases hst with
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, hread, ht⟩
      cases get_sr hr with
      | sortPutWrite q' s₁' s₂' _ _ =>
        simp only [SimState.sortPut.injEq] at hst_eq
        rcases hst_eq with ⟨rfl, rfl⟩
        subst hread
        simp only [List.cons_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact ValidSimConfig.sortRight q true (L ++ [s₂]) s₁ (R ++ [.rightM])
          (L ++ [s₂, s₁] ++ R) (by simp [List.append_assoc]) hT (by simp) hstar
      | _ => simp at hst_eq hdir
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | unmarkLeft q T z k hT hunm hnom hstar =>
    generalize hc : ([], SimState.unmark q, SimSym.leftM, T ++ [.rightM]) = cfg₁ at hst
    cases hst with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hst_eq, _, rfl⟩
      cases get_sr hr with
      | unmarkDone q' =>
        simp only [SimState.unmark.injEq] at hst_eq; subst hst_eq
        have hTeq : T = z.map .plain ++ List.replicate k .blank := by
          rw [← map_unmarkSym_eq_self hnom, hunm]
        rw [hTeq]
        exact ValidSimConfig.startStep q z k hstar
      | _ => simp at hst_eq hdir
    | @right _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
    | @left _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, hread, _⟩
      cases get_sr hr with
      | unmarkStep _ _ hs' =>
        dsimp only at hread
        exact absurd hread.symm (isInner_ne_markers hs').1
      | _ => simp at hst_eq hdir
  | unmarkInner q L s R T z k hEq hT hunm hnom hstar =>
    generalize hc : (SimSym.leftM :: L, SimState.unmark q, s, R) = cfg₁ at hst
    cases hst with
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨hl_eq, hst_eq, hread, rfl⟩
      cases get_sr hr with
      | unmarkStep q' s' hs' =>
        simp only [SimState.unmark.injEq] at hst_eq
        subst hst_eq; subst hread
        obtain ⟨R', rfl, hT_eq⟩ := split_rightM_inner hEq hT hs'
        let T' := L ++ [unmarkSym s] ++ R'
        have hT'_in : ∀ x ∈ T', IsInner x := by
          intro x hx
          simp only [T', List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact hT x (by rw [hT_eq]; simp [hx])
          · exact isInner_unmarkSym hs'
          · exact hT x (by rw [hT_eq]; simp [hx])
        have hunm' : T'.map unmarkSym = z.map .plain ++ List.replicate k .blank := by
          rw [← hunm, hT_eq]
          simp [T', List.map_append, unmarkSym_idem]
        have hnom' : ∀ x ∈ unmarkSym s :: (R' ++ [.rightM]), ∀ a, x ≠ .marked a := by
          intro x hx a
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact unmarkSym_ne_marked s a
          · exact hnom x hx' a
        cases L using List.reverseRecOn with
        | nil =>
          have hl0 : l = [] ∧ b = .leftM := by
            cases l with
            | nil => simpa using hl_eq.symm
            | cons _ _ => have := congrArg List.length hl_eq; simp at this
          rcases hl0 with ⟨rfl, rfl⟩
          have hT'eq : unmarkSym s :: (R' ++ [.rightM]) = T' ++ [.rightM] := by simp [T']
          rw [hT'eq]
          exact ValidSimConfig.unmarkLeft q T' z k hT'_in hunm'
            (fun x hx a => hnom' x (by rw [hT'eq]; exact List.mem_append_left _ hx) a) hstar
        | append_singleton L' y =>
          have hl_eq' : (SimSym.leftM :: L') ++ [y] = l ++ [b] := hl_eq
          have hl_l : l = SimSym.leftM :: L' := (List.append_inj_left' hl_eq' rfl).symm
          have hl_b : b = y := (List.cons.inj (List.append_inj_right' hl_eq' rfl)).1.symm
          subst hl_l; subst b
          exact ValidSimConfig.unmarkInner q L' y (unmarkSym s :: (R' ++ [.rightM])) T' z k
            (by simp [T', List.append_assoc]) hT'_in hunm' hnom' hstar
      | _ => simp at hst_eq hdir
    | @stay _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, hread, _⟩
      have hs_nl : s ≠ .leftM := by
        have hm : s ∈ T ++ [.rightM] := by rw [← hEq]; simp
        rcases List.mem_append.mp hm with h1 | h2
        · exact (isInner_ne_markers (hT s h1)).1
        · rw [List.mem_singleton.mp h2]; simp
      cases get_sr hr with
      | unmarkDone _ => dsimp only at hread; exact absurd hread hs_nl
      | _ => simp at hst_eq hdir
    | @right _ _ _ r hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq hdir
  | acceptState l hd r hacc =>
    generalize hc : (l, SimState.acceptState, hd, r) = cfg₁ at hst
    cases hst with
    | @stay _ _ rl hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq
    | @right _ _ _ rl hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq
    | @left _ _ _ rl hr hdir =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨_, hst_eq, _, _⟩
      cases get_sr hr <;> simp at hst_eq

private lemma grcowjfaToLBA_accepts {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] (A : GRCOWJFA α Q) :
    (grcowjfaToLBA A).accepts = A.accepts := by
  classical
  have hrule : ∀ {r}, IsSimRule A r → r ∈ (grcowjfaToLBA A).rules :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mpr h
  ext w
  rw [LinearBoundedAutomaton.mem_accepts_iff]
  constructor
  · rintro ⟨l, qf, hd, r, hqf, hstar⟩
    have hvalid : ∀ {c₁ c₂}, (grcowjfaToLBA A).StepStar c₁ c₂ →
        ValidSimConfig A w c₁ → ValidSimConfig A w c₂ := by
      intro c₁ c₂ h
      induction h with
      | refl => exact id
      | tail _ hst ih => intro hv; exact validSimConfig_step A (ih hv) hst
    have hv0 : ValidSimConfig A w ((grcowjfaToLBA A).initConfig w) := by
      rw [grcowjfaToLBA_initConfig]
      simpa using ValidSimConfig.startStep (A := A) (w := w) A.start w 0 Relation.ReflTransGen.refl
    have hv := hvalid hstar hv0
    rw [grcowjfaToLBA_accept, Set.mem_singleton_iff] at hqf
    subst hqf
    cases hv with
    | acceptState _ _ _ hacc => exact hacc
  · intro hw
    obtain ⟨qf, hqf, hstar⟩ := (GRCOWJFA.mem_accepts_iff A).mp hw
    have hrun : ∀ {c₁ c₂}, A.StepStar c₁ c₂ → ∀ k,
        ∃ k', (grcowjfaToLBA A).StepStar
          ([], .startStep c₁.1, .leftM, c₁.2.map .plain ++ List.replicate k .blank ++ [.rightM])
          ([], .startStep c₂.1, .leftM, c₂.2.map .plain ++ List.replicate k' .blank ++ [.rightM]) :=
      by
        intro c₁ c₂ h
        induction h with
        | refl => intro k; exact ⟨k, Relation.ReflTransGen.refl⟩
        | tail _ hst ih =>
          intro k
          obtain ⟨k₁, h1⟩ := ih k
          obtain ⟨k₂, h2⟩ := sim_grcowjfa_step A k₁ hst
          exact ⟨k₂, h1.trans h2⟩
    obtain ⟨k', hsim⟩ := hrun hstar 0
    simp only [List.replicate_zero, List.append_nil, List.map_nil, List.nil_append] at hsim
    cases k' with
    | zero =>
      have h1 : (grcowjfaToLBA A).Step ([], .startStep qf, .leftM, [.rightM])
          ([.leftM], .checkAccept qf, .rightM, []) := by
        simpa using LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A) (l := [])
          (b := .rightM) (t := []) (hrule (.startMove qf)) rfl
      have h2 : (grcowjfaToLBA A).Step ([.leftM], .checkAccept qf, .rightM, [])
          ([.leftM], .acceptState, .rightM, []) :=
        LinearBoundedAutomaton.Step.stay (hrule (.acceptRight qf hqf)) rfl
      refine ⟨[.leftM], .acceptState, .rightM, [], by rw [grcowjfaToLBA_accept]; rfl, ?_⟩
      rw [grcowjfaToLBA_initConfig]
      exact hsim.trans (Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2))
    | succ k'' =>
      have h1 : (grcowjfaToLBA A).Step
          ([], .startStep qf, .leftM, .blank :: (List.replicate k'' .blank ++ [.rightM]))
          ([.leftM], .checkAccept qf, .blank, List.replicate k'' .blank ++ [.rightM]) := by
        simpa using LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A) (l := [])
          (b := .blank) (t := List.replicate k'' .blank ++ [.rightM]) (hrule (.startMove qf)) rfl
      have h2 : (grcowjfaToLBA A).Step
          ([.leftM], .checkAccept qf, .blank, List.replicate k'' .blank ++ [.rightM])
          ([.leftM], .acceptState, .blank, List.replicate k'' .blank ++ [.rightM]) :=
        LinearBoundedAutomaton.Step.stay (hrule (.acceptBlank qf hqf)) rfl
      refine ⟨[.leftM], .acceptState, .blank, List.replicate k'' .blank ++ [.rightM],
        by rw [grcowjfaToLBA_accept]; rfl, ?_⟩
      rw [grcowjfaToLBA_initConfig]
      have hsim' : (grcowjfaToLBA A).StepStar
          ([], .startStep A.start, .leftM, w.map .plain ++ [.rightM])
          ([], .startStep qf, .leftM,
            .blank :: (List.replicate k'' .blank ++ [.rightM])) := by
        simpa [List.replicate_succ] using hsim
      exact hsim'.trans (Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2))

/-! ### Main Inclusions (`GRCOWJ ⊆ CS` and `GLCOWJ ⊆ CS`) -/

/-- Every GRCOWJ language over a finite alphabet is context-sensitive. -/
theorem isGRCOWJ_isContextSensitive {α : Type u} [Finite α] {L : Language α}
    (h : IsGRCOWJ L) : IsContextSensitive L := by
  classical
  let : Fintype α := Fintype.ofFinite α
  obtain ⟨Q, _, A, rfl⟩ := isGRCOWJ_iff.mp h
  rw [← grcowjfaToLBA_accepts A]
  exact (grcowjfaToLBA A).isContextSensitive_accepts

/-- Every GLCOWJ language over a finite alphabet is context-sensitive. -/
theorem isGLCOWJ_isContextSensitive {α : Type u} [Finite α] {L : Language α}
    (h : IsGLCOWJ L) : IsContextSensitive L := by
  rw [← isContextSensitive_reverse_iff]
  exact isGRCOWJ_isContextSensitive (isGRCOWJ_reverse_iff.mpr h)

/-- `GRCOWJ ⊆ CS` over any finite alphabet
(inclusion direction of Proposition 6, ``). -/
theorem GRCOWJ_subset_CS {α : Type u} [Finite α] : GRCOWJ α ⊆ CS α :=
  fun _ h => mem_CS.mpr (isGRCOWJ_isContextSensitive (mem_GRCOWJ.mp h))

/-- `GLCOWJ ⊆ CS` over any finite alphabet
(inclusion direction of Proposition 6, ``). -/
theorem GLCOWJ_subset_CS {α : Type u} [Finite α] : GLCOWJ α ⊆ CS α :=
  fun _ h => mem_CS.mpr (isGLCOWJ_isContextSensitive (mem_GLCOWJ.mp h))

end Papers.arxiv_2106_03852
