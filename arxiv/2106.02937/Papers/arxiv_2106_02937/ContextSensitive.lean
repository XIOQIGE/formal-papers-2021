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
public import Papers.arxiv_2106_02937.LBA
public import Papers.arxiv_2106_02937.ContextSensitiveDefs
import Papers.arxiv_2106_02937.LBASimulation
import Papers.arxiv_2106_02937.DyckExamples
import Papers.arxiv_2106_02937.DyckCNonMembership
import Papers.arxiv_2106_02937.Reversal
import Mathlib.Tactic.Linarith

/-!
# Kuroda's Theorem (`LBA ⊆ CS`) and Proposition `csgrl` (Section 6)

Completes Kuroda's 2-track noncontracting grammar simulation (`IsLBAAccepted.isContextSensitive`)
and establishes **Proposition `csgrl`** (`main.tex:353-384`):
- `IsGRLOWJ.isContextSensitive` and `IsGLLOWJ.isContextSensitive`.
- `grlowj_ssubset_cs` (`GRLOWJ ⊂ CS`) and `gllowj_ssubset_cs` (`GLLOWJ ⊂ CS`).
- `grlowj_ssubset_lba` and `gllowj_ssubset_lba`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### List Splicing Helpers -/

private lemma kurodaEncodeConfig_getElem' {α Q Γ : Type} (w : List α) (t : List Γ)
    (ht : t.length = w.length) (q : Q) (pos i : ℕ)
    (hi : i < (kurodaEncodeConfig w t ht q pos).length) :
    (kurodaEncodeConfig w t ht q pos)[i]'hi =
      .nonterminal (.cell (w[i]'(kurodaEncodeConfig_length w t ht q pos ▸ hi))
        (t[i]'(by rw [ht, ← kurodaEncodeConfig_length w t ht q pos]; exact hi))
        (decide (i = 0)) (decide (i + 1 = w.length))
        (if pos = 0 then (if i = 0 then some (q, .onLeftEnd) else none)
         else if pos ≤ w.length then (if i + 1 = pos then some (q, .onCell) else none)
         else (if i + 1 = w.length then some (q, .onRightEnd) else none))) :=
  kurodaEncodeConfig_getElem w t ht q pos i (kurodaEncodeConfig_length w t ht q pos ▸ hi)

private lemma eq_take_singleton_drop {α : Type*} {u v : List α} {k : ℕ} {x : α}
    (hk : k < u.length) (hlen : u.length = v.length)
    (h_eq : v[k]'(hlen ▸ hk) = x)
    (h_ne : ∀ i (hi : i < u.length), i ≠ k → u[i]'hi = v[i]'(hlen ▸ hi)) :
    u.take k ++ [x] ++ u.drop (k + 1) = v := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
      exact h_ne i (by omega) (by omega)
    · by_cases hieq : i = k
      · subst i
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by rw [List.length_take]; omega)]
        simp [min_eq_left (le_of_lt hk), h_eq]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        have hidx : k + 1 + (i - (u.take k ++ [x]).length) = i := by simp; omega
        exact Eq.trans (by congr 1) (h_ne i (by omega) hieq)

private lemma eq_take_pair_drop {α : Type*} {u v : List α} {k : ℕ} {x y : α}
    (hk : k + 1 < u.length) (hlen : u.length = v.length)
    (h_eq1 : v[k]'(by omega) = x)
    (h_eq2 : v[k + 1]'(by omega) = y)
    (h_ne : ∀ i (hi : i < u.length), i ≠ k → i ≠ k + 1 → u[i]'hi = v[i]'(hlen ▸ hi)) :
    u.take k ++ [x, y] ++ u.drop (k + 2) = v := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
      exact h_ne i (by omega) (by omega) (by omega)
    · by_cases hieq : i = k
      · subst i
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by rw [List.length_take]; omega)]
        simp [min_eq_left (by omega : k ≤ u.length), h_eq1]
      · by_cases hieq1 : i = k + 1
        · subst i
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by rw [List.length_take]; omega)]
          simp [min_eq_left (by omega : k ≤ u.length), h_eq2]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          have hidx : k + 2 + (i - (u.take k ++ [x, y]).length) = i := by simp; omega
          exact Eq.trans (by congr 1) (h_ne i (by omega) hieq hieq1)

/-! ### Completeness of the Kuroda 2-Track Grammar -/

private lemma kuroda_produces_of_rule {α Q Γ : Type} {M : LinearBoundedAutomaton α Q Γ}
    {r : ContextSensitiveRule α (KurodaNT α Q Γ)} (hr : KurodaRule M r)
    (p q : List (Symbol α (KurodaNT α Q Γ))) :
    KurodaProduces M (p ++ r.lhs ++ q) (p ++ r.rhs ++ q) :=
  CSGRulesProduces.of_mem hr p q

private lemma kuroda_generate_initial {α Q Γ : Type} (M : LinearBoundedAutomaton α Q Γ)
    (w : List α) (hw : 1 ≤ w.length) :
    KurodaDerives M [.nonterminal .start]
      (kurodaEncodeConfig w (w.map M.embed) (List.length_map _) M.start 0) := by
  cases w with
  | nil => simp at hw
  | cons a₀ ws =>
    cases ws with
    | nil =>
      have hp := kuroda_produces_of_rule (M := M) (KurodaRule.startOne a₀) [] []
      have henc : kurodaEncodeConfig [a₀] ([a₀].map M.embed) (List.length_map _) M.start 0 =
          [.nonterminal (.cell a₀ (M.embed a₀) true true (some (M.start, .onLeftEnd)))] := by
        apply List.ext_getElem
        · simp [kurodaEncodeConfig_length]
        · intro i hi1 hi2
          cases i with
          | zero => simp [kurodaEncodeConfig_getElem']
          | succ _ => simp at hi2
      rw [henc]
      exact Relation.ReflTransGen.single (by simpa using hp)
    | cons a₁ ws' =>
      have hgen : ∀ as : List α,
          KurodaDerives M [.nonterminal .start]
            (.nonterminal (.initCell a₀ true) ::
              as.map (fun a ↦ .nonterminal (.initCell a false)) ++ [.nonterminal .gen]) := by
        intro as
        induction as using List.reverseRecOn with
        | nil =>
          exact Relation.ReflTransGen.single
            (by simpa using kuroda_produces_of_rule (M := M) (KurodaRule.startMany a₀) [] [])
        | append_singleton as' a ih =>
          have hp := kuroda_produces_of_rule (M := M) (KurodaRule.genMore a)
            (.nonterminal (.initCell a₀ true) ::
              as'.map (fun x ↦ .nonterminal (.initCell x false))) []
          exact ih.tail (by simpa [List.map_append, List.append_assoc] using hp)
      obtain ⟨mid, last, hml⟩ : ∃ mid last, a₁ :: ws' = mid ++ [last] := by
        rcases List.eq_nil_or_concat (a₁ :: ws') with h | ⟨m, l, h⟩
        · cases h
        · exact ⟨m, l, by simpa [List.concat_eq_append] using h⟩
      have h1 := hgen mid
      have hstop : KurodaProduces M
          (.nonterminal (.initCell a₀ true) ::
            mid.map (fun a ↦ .nonterminal (.initCell a false)) ++ [.nonterminal .gen])
          (.nonterminal (.initCell a₀ true) ::
            mid.map (fun a ↦ .nonterminal (.initCell a false)) ++
            [.nonterminal (.backCell last (decide (([] : List α) = [])))]) := by
        simpa using kuroda_produces_of_rule (M := M) (KurodaRule.genStop last)
          (.nonterminal (.initCell a₀ true) ::
            mid.map (fun a ↦ .nonterminal (.initCell a false))) []
      have hback : ∀ (as : List α) (b : α) (cs : List α),
          KurodaDerives M
            (.nonterminal (.initCell a₀ true) ::
              as.map (fun a ↦ .nonterminal (.initCell a false)) ++
              [.nonterminal (.backCell b (decide (cs = [])))] ++
              List.ofFn (fun i : Fin cs.length ↦
                .nonterminal (.cell cs[i] (M.embed cs[i]) false
                  (decide (i.val + 1 = cs.length)) none)))
            (kurodaEncodeConfig (a₀ :: as ++ b :: cs) ((a₀ :: as ++ b :: cs).map M.embed)
              (List.length_map _) M.start 0) := by
        intro as
        induction as using List.reverseRecOn with
        | nil =>
          intro b cs
          have hp := kuroda_produces_of_rule (M := M)
            (KurodaRule.backStart a₀ b (decide (cs = [])))
            [] (List.ofFn (fun i : Fin cs.length ↦
              .nonterminal (.cell cs[i] (M.embed cs[i]) false
                (decide (i.val + 1 = cs.length)) none)))
          have henc : kurodaEncodeConfig (a₀ :: [] ++ b :: cs)
                ((a₀ :: [] ++ b :: cs).map M.embed) (List.length_map _) M.start 0 =
              [.nonterminal (.cell a₀ (M.embed a₀) true false (some (M.start, .onLeftEnd))),
               .nonterminal (.cell b (M.embed b) false (decide (cs = [])) none)] ++
              List.ofFn (fun i : Fin cs.length ↦
                .nonterminal (.cell cs[i] (M.embed cs[i]) false
                  (decide (i.val + 1 = cs.length)) none)) := by
            apply List.ext_getElem
            · simp [kurodaEncodeConfig_length]
            · intro i hi1 hi2
              rw [kurodaEncodeConfig_getElem']
              cases i with
              | zero => simp
              | succ i' =>
                cases i' with
                | zero => simp
                | succ i'' => simp
          rw [henc]
          exact Relation.ReflTransGen.single (by simpa using hp)
        | append_singleton as' a ih =>
          intro b cs
          have hp := kuroda_produces_of_rule (M := M)
            (KurodaRule.backMid a b (decide (cs = [])))
            (.nonterminal (.initCell a₀ true) ::
              as'.map (fun x ↦ .nonterminal (.initCell x false)))
            (List.ofFn (fun i : Fin cs.length ↦
              .nonterminal (.cell cs[i] (M.embed cs[i]) false
                (decide (i.val + 1 = cs.length)) none)))
          have hstep : KurodaProduces M
              (.nonterminal (.initCell a₀ true) ::
                (as' ++ [a]).map (fun x ↦ .nonterminal (.initCell x false)) ++
                [.nonterminal (.backCell b (decide (cs = [])))] ++
                List.ofFn (fun i : Fin cs.length ↦
                  .nonterminal (.cell cs[i] (M.embed cs[i]) false
                    (decide (i.val + 1 = cs.length)) none)))
              (.nonterminal (.initCell a₀ true) ::
                as'.map (fun x ↦ .nonterminal (.initCell x false)) ++
                [.nonterminal (.backCell a (decide (b :: cs = [])))] ++
                List.ofFn (fun i : Fin (b :: cs).length ↦
                  .nonterminal (.cell (b :: cs)[i] (M.embed (b :: cs)[i]) false
                    (decide (i.val + 1 = (b :: cs).length)) none))) := by
            have hlhs : ((.nonterminal (.initCell a₀ true) ::
                as'.map (fun x ↦ .nonterminal (.initCell x false))) ++
                [.nonterminal (.initCell a false),
                 .nonterminal (.backCell b (decide (cs = [])))] ++
                List.ofFn (fun i : Fin cs.length ↦
                  .nonterminal (.cell cs[i] (M.embed cs[i]) false
                    (decide (i.val + 1 = cs.length)) none)) :
                List (Symbol α (KurodaNT α Q Γ))) =
                .nonterminal (.initCell a₀ true) ::
                  (as' ++ [a]).map (fun x ↦ .nonterminal (.initCell x false)) ++
                  [.nonterminal (.backCell b (decide (cs = [])))] ++
                  List.ofFn (fun i : Fin cs.length ↦
                    .nonterminal (.cell cs[i] (M.embed cs[i]) false
                      (decide (i.val + 1 = cs.length)) none)) := by
              simp [List.map_append, List.append_assoc]
            have hrhs : ((.nonterminal (.initCell a₀ true) ::
                as'.map (fun x ↦ .nonterminal (.initCell x false))) ++
                [.nonterminal (.backCell a false),
                 .nonterminal (.cell b (M.embed b) false (decide (cs = [])) none)] ++
                List.ofFn (fun i : Fin cs.length ↦
                  .nonterminal (.cell cs[i] (M.embed cs[i]) false
                    (decide (i.val + 1 = cs.length)) none)) :
                List (Symbol α (KurodaNT α Q Γ))) =
                .nonterminal (.initCell a₀ true) ::
                  as'.map (fun x ↦ .nonterminal (.initCell x false)) ++
                  [.nonterminal (.backCell a (decide (b :: cs = [])))] ++
                  List.ofFn (fun i : Fin (b :: cs).length ↦
                    .nonterminal (.cell (b :: cs)[i] (M.embed (b :: cs)[i]) false
                      (decide (i.val + 1 = (b :: cs).length)) none)) := by
              have hofFn : (.nonterminal (.cell b (M.embed b) false (decide (cs = [])) none) ::
                  List.ofFn (fun i : Fin cs.length ↦
                    .nonterminal (.cell cs[i] (M.embed cs[i]) false
                      (decide (i.val + 1 = cs.length)) none)) :
                  List (Symbol α (KurodaNT α Q Γ))) =
                  List.ofFn (fun i : Fin (b :: cs).length ↦
                    .nonterminal (.cell (b :: cs)[i] (M.embed (b :: cs)[i]) false
                      (decide (i.val + 1 = (b :: cs).length)) none)) := by
                rw [List.ofFn_succ]
                have hcs : decide (cs = []) = decide (1 = cs.length + 1) := by cases cs <;> simp
                simp [hcs]
              simp only [List.append_assoc, List.cons_append, List.nil_append, decide_false,
                reduceCtorEq, ← hofFn]
            rwa [hlhs, hrhs] at hp
          have h2 := ih a (b :: cs)
          have hcons : a₀ :: (as' ++ [a]) ++ b :: cs = a₀ :: as' ++ a :: b :: cs := by
            simp [List.append_assoc]
          rw [hcons]
          exact Relation.ReflTransGen.head hstep h2
      have hfin := (h1.tail hstop).trans
        (by simpa only [List.ofFn_zero, List.append_nil] using hback mid last [])
      have heqw : a₀ :: mid ++ [last] = a₀ :: a₁ :: ws' := by
        simp [List.cons_append, hml]
      simpa only [heqw] using hfin

private lemma kuroda_simulate_step {α Q Γ : Type} (M : LinearBoundedAutomaton α Q Γ)
    (w : List α) (hw : 1 ≤ w.length)
    {t₁ t₂ : List Γ} (ht₁ : t₁.length = w.length) (ht₂ : t₂.length = w.length)
    {p q : Q} {pos₁ pos₂ : ℕ}
    (hmid : ∀ g ∈ t₁, g ≠ M.leftEnd ∧ g ≠ M.rightEnd)
    (hstep : M.Step ⟨p, M.leftEnd :: t₁ ++ [M.rightEnd], pos₁⟩
      ⟨q, M.leftEnd :: t₂ ++ [M.rightEnd], pos₂⟩) :
    KurodaProduces M (kurodaEncodeConfig w t₁ ht₁ p pos₁) (kurodaEncodeConfig w t₂ ht₂ q pos₂) := by
  generalize hc₁ : (⟨p, M.leftEnd :: t₁ ++ [M.rightEnd], pos₁⟩ : LBAConfig Γ Q) = e₁ at hstep
  generalize hc₂ : (⟨q, M.leftEnd :: t₂ ++ [M.rightEnd], pos₂⟩ : LBAConfig Γ Q) = e₂ at hstep
  cases hstep with
  | @move p' q' tape' pos' g' dir hpos hrule hleft hright =>
    simp only [LBAConfig.mk.injEq] at hc₁ hc₂
    rcases hc₁ with ⟨rfl, rfl, rfl⟩
    rcases hc₂ with ⟨rfl, htape2, hpos2⟩
    have hpos_le : pos₁ ≤ w.length + 1 := by simp [ht₁] at hpos; omega
    by_cases hp0 : pos₁ = 0
    · subst hp0
      have hg' : g' = M.leftEnd ∧ dir ≠ .left := M.leftEnd_preserved _ _ _ _ hrule
      have ht2_eq : t₂ = t₁ := by
        simp only [hg'.1, List.cons_append, List.set_cons_zero, List.cons.injEq,
          true_and] at htape2
        exact List.append_inj_left' htape2 rfl
      subst t₂
      cases dir with
      | left => exact (hg'.2 rfl).elim
      | stay =>
        simp only [TapeDir.movePos_stay] at hpos2
        subst pos₂
        let u := kurodaEncodeConfig w t₁ ht₁ p 0
        have hu_len : u.length = w.length := kurodaEncodeConfig_length ..
        have hpr := kuroda_produces_of_rule (M := M)
          (KurodaRule.stepLeftEndStay (w[0]'hw) (t₁[0]'(by omega)) (decide (1 = w.length)) p q
            (by simpa [hg'.1] using hrule))
          (u.take 0) (u.drop 1)
        have hL : u.take 0 ++ [.nonterminal (.cell (w[0]'hw) (t₁[0]'(by omega)) true
            (decide (1 = w.length)) (some (p, .onLeftEnd)))] ++ u.drop 1 = u :=
          eq_take_singleton_drop (by omega) rfl (by simp [u, kurodaEncodeConfig_getElem'])
            (fun _ _ _ ↦ rfl)
        have hR : u.take 0 ++ [.nonterminal (.cell (w[0]'hw) (t₁[0]'(by omega)) true
            (decide (1 = w.length)) (some (q, .onLeftEnd)))] ++ u.drop 1 =
            kurodaEncodeConfig w t₁ ht₁ q 0 :=
          eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
            (by simp [kurodaEncodeConfig_getElem'])
            (fun i hi hne ↦ by simp [u, kurodaEncodeConfig_getElem', hne])
        rwa [hL, hR] at hpr
      | right =>
        simp only [TapeDir.movePos_right] at hpos2
        subst pos₂
        let u := kurodaEncodeConfig w t₁ ht₁ p 0
        have hu_len : u.length = w.length := kurodaEncodeConfig_length ..
        have hpr := kuroda_produces_of_rule (M := M)
          (KurodaRule.stepLeftEndRight (w[0]'hw) (t₁[0]'(by omega)) (decide (1 = w.length)) p q
            (by simpa [hg'.1] using hrule))
          (u.take 0) (u.drop 1)
        have hL : u.take 0 ++ [.nonterminal (.cell (w[0]'hw) (t₁[0]'(by omega)) true
            (decide (1 = w.length)) (some (p, .onLeftEnd)))] ++ u.drop 1 = u :=
          eq_take_singleton_drop (by omega) rfl (by simp [u, kurodaEncodeConfig_getElem'])
            (fun _ _ _ ↦ rfl)
        have hR : u.take 0 ++ [.nonterminal (.cell (w[0]'hw) (t₁[0]'(by omega)) true
            (decide (1 = w.length)) (some (q, .onCell)))] ++ u.drop 1 =
            kurodaEncodeConfig w t₁ ht₁ q 1 :=
          eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
            (by simp [kurodaEncodeConfig_getElem', hw])
            (fun i hi hne ↦ by simp [u, kurodaEncodeConfig_getElem', hw, hne])
        rwa [hL, hR] at hpr
    · by_cases hpend : pos₁ = w.length + 1
      · subst hpend
        have hgetR : (M.leftEnd :: t₁ ++ [M.rightEnd])[w.length + 1]'hpos = M.rightEnd := by
          simp [ht₁]
        rw [hgetR] at hrule
        have hg' : g' = M.rightEnd ∧ dir ≠ .right := M.rightEnd_preserved _ _ _ _ hrule
        have ht2_eq : t₂ = t₁ := by
          have hsetR : (M.leftEnd :: t₁ ++ [M.rightEnd]).set (w.length + 1) M.rightEnd =
              M.leftEnd :: t₁ ++ [M.rightEnd] := by
            simp [ht₁]
          rw [hg'.1, hsetR] at htape2
          injection htape2 with _ htape2'
          exact List.append_inj_left' htape2' rfl
        subst t₂
        let k := w.length - 1
        have hk : k < w.length := by omega
        have hk1 : k + 1 = w.length := by omega
        let u := kurodaEncodeConfig w t₁ ht₁ p (w.length + 1)
        have hu_len : u.length = w.length := kurodaEncodeConfig_length ..
        cases dir with
        | right => exact (hg'.2 rfl).elim
        | stay =>
          simp only [TapeDir.movePos_stay] at hpos2
          subst pos₂
          have hpr := kuroda_produces_of_rule (M := M)
            (KurodaRule.stepRightEndStay (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0)) p q
              (by simpa [hg'.1] using hrule))
            (u.take k) (u.drop (k + 1))
          have hL : u.take k ++ [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0))
              true (some (p, .onRightEnd)))] ++ u.drop (k + 1) = u :=
            eq_take_singleton_drop (by omega) rfl (by simp [u, kurodaEncodeConfig_getElem', hk1])
              (fun _ _ _ ↦ rfl)
          have hR : u.take k ++ [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0))
              true (some (q, .onRightEnd)))] ++ u.drop (k + 1) =
              kurodaEncodeConfig w t₁ ht₁ q (w.length + 1) :=
            eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
              (by simp [kurodaEncodeConfig_getElem', hk1])
              (fun i hi hne ↦ by
                simp [u, kurodaEncodeConfig_getElem', show i + 1 ≠ w.length by omega])
          rwa [hL, hR] at hpr
        | left =>
          simp only [TapeDir.movePos_left, Nat.add_sub_cancel] at hpos2
          subst pos₂
          have hpr := kuroda_produces_of_rule (M := M)
            (KurodaRule.stepRightEndLeft (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0)) p q
              (by simpa [hg'.1] using hrule))
            (u.take k) (u.drop (k + 1))
          have hL : u.take k ++ [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0))
              true (some (p, .onRightEnd)))] ++ u.drop (k + 1) = u :=
            eq_take_singleton_drop (by omega) rfl (by simp [u, kurodaEncodeConfig_getElem', hk1])
              (fun _ _ _ ↦ rfl)
          have hR : u.take k ++ [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0))
              true (some (q, .onCell)))] ++ u.drop (k + 1) =
              kurodaEncodeConfig w t₁ ht₁ q w.length :=
            eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
              (by simp [kurodaEncodeConfig_getElem', hk1, show w.length ≠ 0 by omega])
              (fun i hi hne ↦ by
                simp [u, kurodaEncodeConfig_getElem', show w.length ≠ 0 by omega,
                  show i + 1 ≠ w.length by omega])
          rwa [hL, hR] at hpr
      · let k := pos₁ - 1
        have hk : k < w.length := by omega
        have hpos_eq : pos₁ = k + 1 := by omega
        have hgetM : (M.leftEnd :: t₁ ++ [M.rightEnd])[pos₁]'hpos = t₁[k]'(by omega) := by
          simp [hpos_eq, List.getElem_append_left (by omega : k < t₁.length)]
        rw [hgetM] at hrule
        have hne_end := hmid (t₁[k]'(by omega)) (List.getElem_mem (by omega))
        have ht2_eq : t₂ = t₁.set k g' := by
          have hsetM : (M.leftEnd :: t₁ ++ [M.rightEnd]).set pos₁ g' =
              M.leftEnd :: t₁.set k g' ++ [M.rightEnd] := by
            simp [hpos_eq, show k < t₁.length by omega]
          rw [hsetM] at htape2
          injection htape2 with _ htape2'
          exact List.append_inj_left' htape2' rfl
        subst t₂
        let u := kurodaEncodeConfig w t₁ ht₁ p pos₁
        have hu_len : u.length = w.length := kurodaEncodeConfig_length ..
        cases dir with
        | stay =>
          simp only [TapeDir.movePos_stay] at hpos2
          subst pos₂
          have hpr := kuroda_produces_of_rule (M := M)
            (KurodaRule.stepCellStay (w[k]'hk) (t₁[k]'(by omega)) g' (decide (k = 0))
              (decide (k + 1 = w.length)) p q hne_end.1 hne_end.2 hrule)
            (u.take k) (u.drop (k + 1))
          have hL : u.take k ++ [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0))
              (decide (k + 1 = w.length)) (some (p, .onCell)))] ++ u.drop (k + 1) = u :=
            eq_take_singleton_drop (by omega) rfl
              (by simp [u, kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega])
              (fun _ _ _ ↦ rfl)
          have hR : u.take k ++ [.nonterminal (.cell (w[k]'hk) g' (decide (k = 0))
              (decide (k + 1 = w.length)) (some (q, .onCell)))] ++ u.drop (k + 1) =
              kurodaEncodeConfig w (t₁.set k g') ht₂ q pos₁ :=
            eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
              (by simp [kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega])
              (fun i hi hne ↦ by
                simp [u, kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega,
                  hne, List.getElem_set_ne (by omega : k ≠ i)])
          rwa [hL, hR] at hpr
        | left =>
          simp only [TapeDir.movePos_left] at hpos2
          subst pos₂
          by_cases hk0 : k = 0
          · have hpos1 : pos₁ = 1 := by omega
            subst hpos1
            have hpr := kuroda_produces_of_rule (M := M)
              (KurodaRule.stepCellToLeftEnd (w[0]'hw) (t₁[0]'(by omega)) g'
                (decide (1 = w.length)) p q (by simpa [hk0] using hne_end.1)
                (by simpa [hk0] using hne_end.2) (by simpa [hk0] using hrule))
              (u.take 0) (u.drop 1)
            have hL : u.take 0 ++ [.nonterminal (.cell (w[0]'hw) (t₁[0]'(by omega)) true
                (decide (1 = w.length)) (some (p, .onCell)))] ++ u.drop 1 = u :=
              eq_take_singleton_drop (by omega) rfl (by simp [u, kurodaEncodeConfig_getElem', hw])
                (fun _ _ _ ↦ rfl)
            have hR : u.take 0 ++ [.nonterminal (.cell (w[0]'hw) g' true
                (decide (1 = w.length)) (some (q, .onLeftEnd)))] ++ u.drop 1 =
                kurodaEncodeConfig w (t₁.set 0 g') ht₂ q 0 :=
              eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
                (by simp [kurodaEncodeConfig_getElem'])
                (fun i hi hne ↦ by
                  simp [u, kurodaEncodeConfig_getElem', hw, hne,
                    List.getElem_set_ne (by omega : 0 ≠ i)])
            rwa [hL, hR] at hpr
          · let j := k - 1
            have hj : j < w.length := by omega
            have hjk : j + 1 = k := by omega
            have hpos_m : pos₁ - 1 = j + 1 := by omega
            have hpr := kuroda_produces_of_rule (M := M)
              (KurodaRule.stepCellLeft (w[j]'hj) (w[k]'hk) (t₁[j]'(by omega)) (t₁[k]'(by omega)) g'
                (decide (j = 0)) (decide (k + 1 = w.length)) p q hne_end.1 hne_end.2 hrule)
              (u.take j) (u.drop (j + 2))
            have hL : u.take j ++
                [.nonterminal (.cell (w[j]'hj) (t₁[j]'(by omega)) (decide (j = 0)) false none),
                 .nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) false
                   (decide (k + 1 = w.length)) (some (p, .onCell)))] ++ u.drop (j + 2) = u :=
              eq_take_pair_drop (by omega) rfl
                (by simp [u, kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega,
                  show j + 1 ≠ w.length by omega, show j ≠ k by omega])
                (by simp [u, kurodaEncodeConfig_getElem', hjk, hpos_eq,
                  show k + 1 ≤ w.length by omega, hk0])
                (fun _ _ _ _ ↦ rfl)
            have hR : u.take j ++
                [.nonterminal (.cell (w[j]'hj) (t₁[j]'(by omega)) (decide (j = 0)) false
                   (some (q, .onCell))),
                 .nonterminal (.cell (w[k]'hk) g' false (decide (k + 1 = w.length)) none)] ++
                u.drop (j + 2) = kurodaEncodeConfig w (t₁.set k g') ht₂ q (pos₁ - 1) :=
              eq_take_pair_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
                (by simp [kurodaEncodeConfig_getElem', hpos_m, show j + 1 ≤ w.length by omega,
                  show j + 1 ≠ w.length by omega, List.getElem_set_ne (by omega : k ≠ j)])
                (by simp [kurodaEncodeConfig_getElem', hjk, hpos_eq,
                  show k ≤ w.length by omega, hk0])
                (fun i hi hnej hnek ↦ by
                  simp [u, kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega,
                    show k ≤ w.length by omega, hk0, show i ≠ k by omega,
                    show i + 1 ≠ k by omega, List.getElem_set_ne (by omega : k ≠ i)])
            rwa [hL, hR] at hpr
        | right =>
          simp only [TapeDir.movePos_right] at hpos2
          subst pos₂
          by_cases hkend : k + 1 = w.length
          · have hpos_p : pos₁ + 1 = w.length + 1 := by omega
            have hw_ne : w ≠ [] := by intro h; simp [h] at hw
            have hpr := kuroda_produces_of_rule (M := M)
              (KurodaRule.stepCellToRightEnd (w[k]'hk) (t₁[k]'(by omega)) g' (decide (k = 0)) p q
                hne_end.1 hne_end.2 hrule)
              (u.take k) (u.drop (k + 1))
            have hL : u.take k ++ [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0))
                true (some (p, .onCell)))] ++ u.drop (k + 1) = u :=
              eq_take_singleton_drop (by omega) rfl
                (by simp [u, kurodaEncodeConfig_getElem', hpos_eq, hkend, hw_ne])
                (fun _ _ _ ↦ rfl)
            have hR : u.take k ++ [.nonterminal (.cell (w[k]'hk) g' (decide (k = 0)) true
                (some (q, .onRightEnd)))] ++ u.drop (k + 1) =
                kurodaEncodeConfig w (t₁.set k g') ht₂ q (pos₁ + 1) :=
              eq_take_singleton_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
                (by simp [kurodaEncodeConfig_getElem', hpos_p, hkend])
                (fun i hi hne ↦ by
                  simp [u, kurodaEncodeConfig_getElem', hpos_eq, hkend, hw_ne,
                    show i + 1 ≠ w.length by omega, List.getElem_set_ne (by omega : k ≠ i)])
            rwa [hL, hR] at hpr
          · have hk1 : k + 1 < w.length := by omega
            have hpos_p : pos₁ + 1 = k + 2 := by omega
            have hpr := kuroda_produces_of_rule (M := M)
              (KurodaRule.stepCellRight (w[k]'hk) (w[k + 1]'hk1) (t₁[k]'(by omega))
                g' (t₁[k + 1]'(by omega)) (decide (k = 0)) (decide (k + 2 = w.length))
                p q hne_end.1 hne_end.2 hrule)
              (u.take k) (u.drop (k + 2))
            have hL : u.take k ++
                [.nonterminal (.cell (w[k]'hk) (t₁[k]'(by omega)) (decide (k = 0)) false
                   (some (p, .onCell))),
                 .nonterminal (.cell (w[k + 1]'hk1) (t₁[k + 1]'(by omega)) false
                   (decide (k + 2 = w.length)) none)] ++ u.drop (k + 2) = u :=
              eq_take_pair_drop (by omega) rfl
                (by simp [u, kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega,
                  hkend])
                (by simp [u, kurodaEncodeConfig_getElem', hpos_eq, show k + 1 ≤ w.length by omega])
                (fun _ _ _ _ ↦ rfl)
            have hR : u.take k ++
                [.nonterminal (.cell (w[k]'hk) g' (decide (k = 0)) false none),
                 .nonterminal (.cell (w[k + 1]'hk1) (t₁[k + 1]'(by omega)) false
                   (decide (k + 2 = w.length)) (some (q, .onCell)))] ++ u.drop (k + 2) =
                kurodaEncodeConfig w (t₁.set k g') ht₂ q (pos₁ + 1) :=
              eq_take_pair_drop (by omega) (by simp [hu_len, kurodaEncodeConfig_length])
                (by simp [kurodaEncodeConfig_getElem', hpos_p, show k + 2 ≤ w.length by omega,
                  hkend])
                (by simp [kurodaEncodeConfig_getElem', hpos_p, show k + 2 ≤ w.length by omega,
                  List.getElem_set_ne (by omega : k ≠ k + 1)])
                (fun i hi hnek hnek1 ↦ by
                  simp [u, kurodaEncodeConfig_getElem', hpos_eq,
                    show k + 1 ≤ w.length by omega, show k + 2 ≤ w.length by omega,
                    hnek, hnek1, List.getElem_set_ne (by omega : k ≠ i)])
            rwa [hL, hR] at hpr

private lemma kuroda_cleanup {α Q Γ : Type} (M : LinearBoundedAutomaton α Q Γ)
    (w : List α) (hw : 1 ≤ w.length) (t : List Γ) (ht : t.length = w.length)
    (qf : Q) (hqf : qf ∈ M.accept) (pos : ℕ) (hpos : pos ≤ w.length + 1) :
    KurodaDerives M (kurodaEncodeConfig w t ht qf pos) (w.map .terminal) := by
  let idx := if pos = 0 then 0 else if pos ≤ w.length then pos - 1 else w.length - 1
  have hidx : idx < w.length := by dsimp [idx]; split_ifs <;> omega
  let loc : KurodaHeadLoc :=
    if pos = 0 then .onLeftEnd else if pos ≤ w.length then .onCell else .onRightEnd
  let mkMid (l r : ℕ) : List (Symbol α (KurodaNT α Q Γ)) :=
    List.ofFn fun i : Fin w.length ↦
      if l ≤ i.val ∧ i.val ≤ r then .terminal w[i]
      else .nonterminal (.cell w[i] (t[i.val]'(by omega)) (decide (i.val = 0))
        (decide (i.val + 1 = w.length)) none)
  have hstep1 : KurodaProduces M (kurodaEncodeConfig w t ht qf pos) (mkMid idx idx) := by
    let u := kurodaEncodeConfig w t ht qf pos
    have hu_len : u.length = w.length := kurodaEncodeConfig_length ..
    have hpr := kuroda_produces_of_rule (M := M)
      (KurodaRule.acceptTrigger (w[idx]'hidx) (t[idx]'(by omega)) (decide (idx = 0))
        (decide (idx + 1 = w.length)) qf loc hqf)
      (u.take idx) (u.drop (idx + 1))
    have hL : u.take idx ++
        [.nonterminal (.cell (w[idx]'hidx) (t[idx]'(by omega)) (decide (idx = 0))
          (decide (idx + 1 = w.length)) (some (qf, loc)))] ++ u.drop (idx + 1) = u :=
      eq_take_singleton_drop (by omega) rfl
        (by
          simp only [u, kurodaEncodeConfig_getElem']
          by_cases hp0 : pos = 0
          · simp [idx, loc, hp0]
          · by_cases hple : pos ≤ w.length
            · have : pos - 1 + 1 = pos := by omega
              simp [idx, loc, hp0, hple, this]
            · have : w.length - 1 + 1 = w.length := by omega
              simp [idx, loc, hp0, hple, this])
        (fun _ _ _ ↦ rfl)
    have hR : u.take idx ++ [.terminal (w[idx]'hidx)] ++ u.drop (idx + 1) = mkMid idx idx :=
      eq_take_singleton_drop (by omega) (by simp [hu_len, mkMid])
        (by simp [mkMid])
        (fun i hi hne ↦ by
          have hnot : ¬ (idx ≤ i ∧ i ≤ idx) := by omega
          simp only [u, kurodaEncodeConfig_getElem', mkMid, List.getElem_ofFn, hnot, ↓reduceIte]
          by_cases hp0 : pos = 0
          · have hi0 : i ≠ 0 := by simpa [idx, hp0] using hne
            simp [hp0, hi0]
          · by_cases hple : pos ≤ w.length
            · have hip : i + 1 ≠ pos := by simp [idx, hp0, hple] at hne; omega
              simp [hp0, hple, hip]
            · have hiw : i + 1 ≠ w.length := by simp [idx, hp0, hple] at hne; omega
              simp [hp0, hple, hiw])
    rwa [hL, hR] at hpr
  have hright : ∀ d r, w.length - 1 - r = d → idx ≤ r → r < w.length →
      KurodaDerives M (mkMid idx r) (mkMid idx (w.length - 1)) := by
    intro d
    induction d with
    | zero =>
      intro r hd _ _
      have hr : r = w.length - 1 := by omega
      rw [hr]
    | succ d ih =>
      intro r hd hr1 hr2
      have hr1_lt : r + 1 < w.length := by omega
      have hpr := kuroda_produces_of_rule (M := M)
        (KurodaRule.cleanRight (w[r]'hr2) (w[r + 1]'hr1_lt) (t[r + 1]'(by omega))
          (decide (r + 1 = 0)) (decide (r + 2 = w.length)))
        ((mkMid idx r).take r) ((mkMid idx r).drop (r + 2))
      have hL : (mkMid idx r).take r ++
          [.terminal (w[r]'hr2), .nonterminal (.cell (w[r + 1]'hr1_lt) (t[r + 1]'(by omega))
            (decide (r + 1 = 0)) (decide (r + 2 = w.length)) none)] ++
          (mkMid idx r).drop (r + 2) = mkMid idx r :=
        eq_take_pair_drop (by simp [mkMid]; omega) rfl
          (by simp [mkMid, hr1]) (by simp [mkMid]) (fun _ _ _ _ ↦ rfl)
      have hR : (mkMid idx r).take r ++
          [.terminal (w[r]'hr2), .terminal (w[r + 1]'hr1_lt)] ++
          (mkMid idx r).drop (r + 2) = mkMid idx (r + 1) :=
        eq_take_pair_drop (by simp [mkMid]; omega) (by simp [mkMid])
          (by simp [mkMid, hr1, show r ≤ r + 1 by omega])
          (by simp [mkMid, show idx ≤ r + 1 by omega])
          (fun i hi hner hner1 ↦ by
            simp only [mkMid, List.getElem_ofFn]
            have heq : (idx ≤ i ∧ i ≤ r) ↔ (idx ≤ i ∧ i ≤ r + 1) := by omega
            simp only [heq])
      exact Relation.ReflTransGen.head (hL ▸ hR ▸ hpr) (ih (r + 1) (by omega) (by omega) hr1_lt)
  have hleft : ∀ l, l < w.length →
      KurodaDerives M (mkMid l (w.length - 1)) (mkMid 0 (w.length - 1)) := by
    intro l
    induction l with
    | zero => intro _; exact .refl
    | succ l ih =>
      intro hl
      have hl0 : l < w.length := by omega
      have hpr := kuroda_produces_of_rule (M := M)
        (KurodaRule.cleanLeft (w[l]'hl0) (w[l + 1]'hl) (t[l]'(by omega))
          (decide (l = 0)) (decide (l + 1 = w.length)))
        ((mkMid (l + 1) (w.length - 1)).take l)
        ((mkMid (l + 1) (w.length - 1)).drop (l + 2))
      have hL : (mkMid (l + 1) (w.length - 1)).take l ++
          [.nonterminal (.cell (w[l]'hl0) (t[l]'(by omega)) (decide (l = 0))
            (decide (l + 1 = w.length)) none), .terminal (w[l + 1]'hl)] ++
          (mkMid (l + 1) (w.length - 1)).drop (l + 2) = mkMid (l + 1) (w.length - 1) :=
        eq_take_pair_drop (by simp [mkMid]; omega) rfl
          (by simp [mkMid]) (by simp [mkMid, show l + 1 ≤ w.length - 1 by omega])
          (fun _ _ _ _ ↦ rfl)
      have hR : (mkMid (l + 1) (w.length - 1)).take l ++
          [.terminal (w[l]'hl0), .terminal (w[l + 1]'hl)] ++
          (mkMid (l + 1) (w.length - 1)).drop (l + 2) = mkMid l (w.length - 1) :=
        eq_take_pair_drop (by simp [mkMid]; omega) (by simp [mkMid])
          (by simp [mkMid, show l ≤ w.length - 1 by omega])
          (by simp [mkMid, show l ≤ l + 1 by omega, show l + 1 ≤ w.length - 1 by omega])
          (fun i hi hnel hnel1 ↦ by
            simp only [mkMid, List.getElem_ofFn]
            have heq : (l + 1 ≤ i ∧ i ≤ w.length - 1) ↔ (l ≤ i ∧ i ≤ w.length - 1) := by omega
            simp only [heq])
      exact Relation.ReflTransGen.head (hL ▸ hR ▸ hpr) (ih hl0)
  have hfin : mkMid 0 (w.length - 1) = w.map .terminal := by
    apply List.ext_getElem
    · simp [mkMid]
    · intro i hi1 hi2
      simp only [mkMid, List.getElem_ofFn, List.getElem_map]
      have hcond : 0 ≤ i ∧ i ≤ w.length - 1 := ⟨Nat.zero_le i, by simp at hi2; omega⟩
      simp only [hcond, and_self, ↓reduceIte, Fin.getElem_fin]
  rw [← hfin]
  exact Relation.ReflTransGen.head hstep1
    ((hright (w.length - 1 - idx) idx rfl le_rfl hidx).trans (hleft idx hidx))

private lemma kuroda_complete {α Q Γ : Type} (M : LinearBoundedAutomaton α Q Γ)
    (w : List α) (hw_len : 1 ≤ w.length) (hw : w ∈ M.language) :
    KurodaDerives M [.nonterminal .start] (w.map .terminal) := by
  rw [LinearBoundedAutomaton.mem_language_iff] at hw
  rcases hw with ⟨qf, hqf, tape_end, pos_end, hsteps⟩
  have hinv : ∀ {c : LBAConfig Γ Q},
      M.Steps ⟨M.start, M.initialTape w, 0⟩ c →
      ∃ (t : List Γ) (ht : t.length = w.length),
        c.tape = M.leftEnd :: t ++ [M.rightEnd] ∧
        c.pos ≤ w.length + 1 ∧
        (∀ g ∈ t, g ≠ M.leftEnd ∧ g ≠ M.rightEnd) ∧
        KurodaDerives M [.nonterminal .start] (kurodaEncodeConfig w t ht c.state c.pos) := by
    intro c hc
    induction hc with
    | refl =>
      refine ⟨w.map M.embed, List.length_map _, rfl, by simp, ?_,
        kuroda_generate_initial M w hw_len⟩
      intro g hg
      rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
      exact ⟨(M.leftEnd_ne_embed x).symm, (M.rightEnd_ne_embed x).symm⟩
    | @tail d₂ d₃ hpre hstep ih =>
      rcases ih with ⟨t₁, ht₁, htape₁, hpos₁, hmid₁, hder₁⟩
      have hlen₂ : 2 ≤ d₂.tape.length := by rw [htape₁]; simp [ht₁]
      have hL₂ : d₂.tape[0]'(by omega) = M.leftEnd := by simp [htape₁]
      have hR₂ : d₂.tape[d₂.tape.length - 1]'(by omega) = M.rightEnd := by
        simp [htape₁, ht₁]
      have hmid₂ : ∀ i (hi : i < d₂.tape.length), 0 < i → i + 1 < d₂.tape.length →
          d₂.tape[i]'hi ≠ M.leftEnd ∧ d₂.tape[i]'hi ≠ M.rightEnd := by
        intro i hi hi0 hiR
        have hi' : i - 1 < t₁.length := by simp [htape₁] at hi hiR; omega
        have hget : d₂.tape[i]'hi = t₁[i - 1]'hi' := by
          have hget' : d₂.tape[i]'hi = (M.leftEnd :: t₁ ++ [M.rightEnd])[i]'(htape₁ ▸ hi) := by
            simp [htape₁]
          rw [hget']
          cases i with
          | zero => omega
          | succ i' => simp [List.getElem_append_left (by omega : i' < t₁.length)]
        rw [hget]
        exact hmid₁ _ (List.getElem_mem hi')
      have ⟨hL₃, hR₃, hmid₃⟩ := hstep.endmarkers_inv hlen₂ hL₂ hR₂ hmid₂
      have hlen₃ : d₃.tape.length = w.length + 2 := by
        rw [hstep.tape_length_eq, htape₁]; simp [ht₁]
      let t₂ := (d₃.tape.drop 1).take w.length
      have ht₂ : t₂.length = w.length := by simp [t₂, hlen₃]
      have htape₂ : d₃.tape = M.leftEnd :: t₂ ++ [M.rightEnd] := by
        apply List.ext_getElem
        · simp [t₂, hlen₃]
        · intro i hi1 hi2
          cases i with
          | zero => simpa using hL₃
          | succ i' =>
            by_cases hlt : i' < w.length
            · rw [List.getElem_append_left (by simp [ht₂]; omega), List.getElem_cons_succ]
              simp [t₂]
            · have hieq : i' = w.length := by omega
              subst hieq
              have : d₃.tape[w.length + 1]'hi1 = d₃.tape[d₃.tape.length - 1]'(by omega) := by
                congr 1; omega
              rw [this, hR₃]
              simp [t₂]
      have hmid_t2 : ∀ g ∈ t₂, g ≠ M.leftEnd ∧ g ≠ M.rightEnd := by
        intro g hg
        rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
        have hj' : j + 1 < d₃.tape.length := by omega
        have hget : t₂[j]'hj = d₃.tape[j + 1]'hj' := by simp [t₂]
        rw [hget]
        exact hmid₃ (j + 1) hj' (by omega) (by omega)
      have hpos₃ : d₃.pos ≤ w.length + 1 := by have := hstep.pos_lt; omega
      have hstep' : M.Step ⟨d₂.state, M.leftEnd :: t₁ ++ [M.rightEnd], d₂.pos⟩
          ⟨d₃.state, M.leftEnd :: t₂ ++ [M.rightEnd], d₃.pos⟩ := by
        cases d₂; cases d₃; simp only at htape₁ htape₂; rwa [← htape₁, ← htape₂]
      exact ⟨t₂, ht₂, htape₂, hpos₃, hmid_t2,
        hder₁.tail (kuroda_simulate_step M w hw_len ht₁ ht₂ hmid₁ hstep')⟩
  rcases hinv hsteps with ⟨t_end, ht_end, _, hpos_end, _, hder_end⟩
  exact hder_end.trans (kuroda_cleanup M w hw_len t_end ht_end qf hqf pos_end hpos_end)

/-- **Kuroda's inclusion (`LBA ⊆ CS`)**: Every language over a finite alphabet accepted by a
linear bounded automaton is context-sensitive. -/
theorem IsLBAAccepted.isContextSensitive {α : Type} [Finite α] {L : Language α}
    (h : IsLBAAccepted L) : IsContextSensitive L := by
  rw [isLBAAccepted_iff] at h
  rcases h with ⟨Q, Γ, hQ, hΓ, M, rfl⟩
  have : Finite Q := hQ
  have : Finite Γ := hΓ
  exact isContextSensitive_of_kuroda M (kuroda_complete M)

/-- Every `GRLOWJ` language over a finite alphabet is context-sensitive (`main.tex:381`). -/
theorem IsGRLOWJ.isContextSensitive {α : Type} [Finite α] {L : Language α} (h : IsGRLOWJ L) :
    IsContextSensitive L :=
  h.isLBAAccepted.isContextSensitive

/-- Every `GLLOWJ` language over a finite alphabet is context-sensitive (`main.tex:381`). -/
theorem IsGLLOWJ.isContextSensitive {α : Type} [Finite α] {L : Language α} (h : IsGLLOWJ L) :
    IsContextSensitive L :=
  h.isLBAAccepted.isContextSensitive

/-! ### Proposition `csgrl` (`main.tex:353-384`): `GRLOWJ ⊂ CS` and `GLLOWJ ⊂ CS` -/

/-- **Proposition `csgrl` (`main.tex:353-384`)**: `GRLOWJ` is a proper subset of `CS`. -/
theorem grlowj_ssubset_cs :
    (∀ {α : Type} [Finite α] (L : Language α), IsGRLOWJ L → IsContextSensitive L) ∧
    ∃ L : Language Alpha3, IsContextSensitive L ∧ ¬ IsGRLOWJ L :=
  ⟨fun _ h ↦ h.isContextSensitive, dyckC, isGLLOWJ_dyckC.isContextSensitive, not_isGRLOWJ_dyckC⟩

/-- Left counterpart of Proposition `csgrl` (`main.tex:381`): `GLLOWJ` is a proper subset of
`CS`. -/
theorem gllowj_ssubset_cs :
    (∀ {α : Type} [Finite α] (L : Language α), IsGLLOWJ L → IsContextSensitive L) ∧
    ∃ L : Language Alpha3, IsContextSensitive L ∧ ¬ IsGLLOWJ L := by
  rcases exists_isGRLOWJ_not_isGLLOWJ with ⟨L, hgrl, hngll⟩
  exact ⟨fun _ h ↦ h.isContextSensitive, L, hgrl.isContextSensitive, hngll⟩

/-- LBA formulation of Proposition `csgrl`: `GRLOWJ` is a proper subset of `IsLBAAccepted`. -/
theorem grlowj_ssubset_lba :
    (∀ {α : Type} [Finite α] (L : Language α), IsGRLOWJ L → IsLBAAccepted L) ∧
    ∃ L : Language Alpha3, IsLBAAccepted L ∧ ¬ IsGRLOWJ L :=
  ⟨fun _ h ↦ h.isLBAAccepted, dyckC, isGLLOWJ_dyckC.isLBAAccepted, not_isGRLOWJ_dyckC⟩

/-- Left LBA formulation of Proposition `csgrl`: `GLLOWJ` is a proper subset of
`IsLBAAccepted`. -/
theorem gllowj_ssubset_lba :
    (∀ {α : Type} [Finite α] (L : Language α), IsGLLOWJ L → IsLBAAccepted L) ∧
    ∃ L : Language Alpha3, IsLBAAccepted L ∧ ¬ IsGLLOWJ L := by
  rcases exists_isGRLOWJ_not_isGLLOWJ with ⟨L, hgrl, hngll⟩
  exact ⟨fun _ h ↦ h.isLBAAccepted, L, hgrl.isLBAAccepted, hngll⟩

end Papers.arxiv_2106_02937
