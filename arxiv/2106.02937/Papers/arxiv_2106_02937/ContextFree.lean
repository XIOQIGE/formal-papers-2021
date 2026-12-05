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
public import Papers.arxiv_2106_02937.Examples
public import Mathlib.Computability.DFA
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Papers.arxiv_2106_02937.Reversal
import Papers.arxiv_2106_02937.DyckExamples
import Papers.arxiv_2106_02937.OwjComparison
import Papers.arxiv_2106_02937.NonMembership
import Papers.arxiv_2106_02937.DyckCNonMembership
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Regular and Context-Free Hierarchy Comparisons (Section 6)

Formalizes the regular and context-free language comparisons of Section 6 (`main.tex:327-351`)
and Figure `chlang` (`main.tex:386-447`) of `arXiv:2106.02937`:
- **Lemma `regrowj`** (`main.tex:332-334`): `reg_ssubset_rowj` (`REG ⊂ ROWJ`) and
  `reg_ssubset_lowj` (`REG ⊂ LOWJ`).
- **Proposition `reggrl`** (`main.tex:341-343`): `reg_ssubset_grlowj` (`REG ⊂ GRLOWJ`) and
  `reg_ssubset_gllowj` (`REG ⊂ GLLOWJ`).
- **Context-Free Pumping Lemma**: `contextFree_pumping_lemma` for arbitrary
  `Mathlib.Computability.ContextFreeGrammar`, yielding `not_isContextFree_equalABC`.
- **Lemma `cfrowj`** (`main.tex:337-339`): `cf_rowj_incomparable` (`CF` and `ROWJ` are
  incomparable) and `cf_lowj_incomparable`.
- **Proposition `cfgrl`** (`main.tex:345-351`): `cf_grlowj_incomparable` and
  `cf_gllowj_incomparable`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### `REG ⊂ ROWJ`, `REG ⊂ LOWJ`, `REG ⊂ GRLOWJ`, `REG ⊂ GLLOWJ` -/

/-- Convert any `DFA` into an equivalent `ROWJFA` whose transition relation is total on `Σ`,
forcing every jumping step to skip `x = []`. -/
def dfaToROWJFA {α σ : Type*} (M : DFA α σ) : ROWJFA α σ where
  start := M.start
  accept := M.accept
  rules := {r | r.2.2 = M.step r.1 r.2.1}
  det := by
    intro p sym q₁ q₂ h₁ h₂
    exact h₁.trans h₂.symm

lemma dfaToROWJFA_language {α σ : Type*} (M : DFA α σ) :
    (dfaToROWJFA M).language = M.accepts := by
  have hact : ∀ p : σ, (dfaToROWJFA M).activeAlphabet p = Set.univ := by
    intro p
    ext sym
    rw [ROWJFA.mem_activeAlphabet]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨M.step p sym, rfl⟩⟩
  have hsteps : ∀ w : List α, ∀ p q : σ,
      (dfaToROWJFA M).Steps (p, w) (q, []) ↔ M.evalFrom p w = q := by
    intro w
    induction w with
    | nil =>
      intro p q
      rw [ROWJFA.steps_nil_iff, DFA.evalFrom_nil]
      simp [eq_comm]
    | cons sym ws ih =>
      intro p q
      constructor
      · intro h
        cases h using Relation.ReflTransGen.head_induction_on with
        | @head _ _ hstep hrest =>
          generalize hc₁ : (p, sym :: ws) = e₁ at hstep
          cases hstep with
          | @jump p' q' sym' x y hr hx =>
            simp only [Prod.mk.injEq] at hc₁
            rcases hc₁ with ⟨rfl, heq⟩
            have hx_nil : x = [] := by
              cases x with
              | nil => rfl
              | cons d ds =>
                have hd := hx d (by simp)
                rw [hact] at hd
                exact (hd trivial).elim
            subst hx_nil
            simp only [List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            have hq' : q' = M.step p sym := hr
            subst hq'
            rw [DFA.evalFrom_cons]
            exact (ih (M.step p sym) q).mp (by simpa using hrest)
      · intro hev
        rw [DFA.evalFrom_cons] at hev
        have hstep : (dfaToROWJFA M).Step (p, sym :: ws) (M.step p sym, ws) := by
          have h := ROWJFA.Step.jump (A := dfaToROWJFA M) (p := p) (a := sym) (q := M.step p sym)
            (x := []) (y := ws) rfl (by simp)
          simpa using h
        exact Relation.ReflTransGen.head hstep ((ih (M.step p sym) q).mpr hev)
  ext w
  rw [ROWJFA.mem_language_iff, DFA.mem_accepts]
  change (∃ qf ∈ M.accept, (dfaToROWJFA M).Steps (M.start, w) (qf, [])) ↔
    M.evalFrom M.start w ∈ M.accept
  constructor
  · rintro ⟨qf, hqf, hs⟩
    rwa [(hsteps w M.start qf).mp hs]
  · intro hacc
    exact ⟨M.evalFrom M.start w, hacc, (hsteps w M.start _).mpr rfl⟩

/-- Every regular language is accepted by a `ROWJFA`. -/
theorem isROWJ_of_isRegular {α : Type*} {L : Language α} (h : L.IsRegular) :
    IsROWJ L := by
  rw [Language.isRegular_iff] at h
  rcases h with ⟨σ, hfin, M, rfl⟩
  rw [isROWJ_iff]
  exact ⟨σ, Finite.of_fintype σ, dfaToROWJFA M, dfaToROWJFA_language M⟩

/-- Powerset reversal DFA on `σ → Bool`, witnessing closure of `Language.IsRegular` under reversal
in any universe. -/
private noncomputable def dfaReversePowerset {α σ : Type*} (M : DFA α σ) : DFA α (σ → Bool) where
  step f sym q := f (M.step q sym)
  start q := @decide (q ∈ M.accept) (Classical.propDecidable _)
  accept := {f | f M.start = true}

private lemma evalFrom_dfaReversePowerset {α σ : Type*} (M : DFA α σ) :
    ∀ (w : List α) (f : σ → Bool) (q : σ),
      (dfaReversePowerset M).evalFrom f w q = f (M.evalFrom q w.reverse) := by
  intro w
  induction w with
  | nil => intro f q; simp
  | cons sym ws ih =>
    intro f q
    rw [DFA.evalFrom_cons, ih, List.reverse_cons, DFA.evalFrom_append_singleton]
    rfl

private lemma accepts_dfaReversePowerset {α σ : Type*} (M : DFA α σ) :
    (dfaReversePowerset M).accepts = M.accepts.reverse := by
  ext w
  rw [DFA.mem_accepts, Language.mem_reverse, DFA.mem_accepts]
  change (dfaReversePowerset M).evalFrom (dfaReversePowerset M).start w M.start = true ↔ _
  rw [evalFrom_dfaReversePowerset]
  simp [dfaReversePowerset, DFA.eval]

private lemma isRegular_reverse {α : Type*} {L : Language α} (h : L.IsRegular) :
    L.reverse.IsRegular := by
  rw [Language.isRegular_iff.{_, 0}] at h ⊢
  rcases h with ⟨σ, hfin, M, rfl⟩
  classical
  exact ⟨σ → Bool, inferInstance, dfaReversePowerset M, accepts_dfaReversePowerset M⟩

/-- Every regular language is accepted by a `LOWJFA`. -/
theorem isLOWJ_of_isRegular {α : Type*} {L : Language α} (h : L.IsRegular) :
    IsLOWJ L := by
  have hrowj : IsROWJ L.reverse := isROWJ_of_isRegular (isRegular_reverse h)
  have hlowj : IsLOWJ L.reverse.reverse := (isROWJ_iff_reverse_isLOWJ L.reverse).mp hrowj
  simpa using hlowj

/-- Every regular language over a finite alphabet belongs to `GRLOWJ`. -/
theorem isGRLOWJ_of_isRegular {α : Type*} [Finite α] {L : Language α} (h : L.IsRegular) :
    IsGRLOWJ L :=
  (isROWJ_of_isRegular h).isGRLOWJ

/-- Every regular language over a finite alphabet belongs to `GLLOWJ`. -/
theorem isGLLOWJ_of_isRegular {α : Type*} [Finite α] {L : Language α} (h : L.IsRegular) :
    IsGLLOWJ L :=
  (isLOWJ_of_isRegular h).isGLLOWJ

/-- The Section 2 example language `{aw | |w|_a = |w|_b}` is not regular. -/
theorem not_isRegular_rowjfaExample1 : ¬ rowjfaExample1.language.IsRegular := by
  intro hreg
  rw [Language.isRegular_iff.{_, 0}] at hreg
  rcases hreg with ⟨σ, hfin, M, hM⟩
  let N := Fintype.card σ
  let x : List Alpha2 := .a :: (List.replicate N .a ++ List.replicate N .b)
  have hx_mem : x ∈ M.accepts := by
    rw [hM, rowjfaExample1_language]
    refine ⟨List.replicate N .a ++ List.replicate N .b, rfl, ?_⟩
    have h1 : (List.replicate N Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    have h2 : (List.replicate N Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    simp [List.count_append, h1, h2]
  have hx_len : Fintype.card σ ≤ x.length := by
    simp only [x, List.length_cons, List.length_append, List.length_replicate, N]
    omega
  rcases M.pumping_lemma hx_mem hx_len with ⟨u, v, w, heq, huv_len, hv_ne, hpump⟩
  have huv_a : ∀ d ∈ u ++ v, d = .a := by
    intro d hd
    have hsub : u ++ v = x.take (u.length + v.length) := by
      have ht := congr_arg (List.take (u.length + v.length)) heq
      rw [← List.length_append, List.take_left, List.length_append] at ht
      exact ht.symm
    rw [hsub] at hd
    have hpref : x.take (u.length + v.length) = List.replicate (u.length + v.length) .a := by
      have hx' : x = List.replicate (N + 1) .a ++ List.replicate N .b := by
        simp [x, List.replicate_succ]
      rw [hx', List.take_append_of_le_length (by simp [N]; omega), List.take_replicate,
        min_eq_left (by omega)]
    rw [hpref] at hd
    exact List.eq_of_mem_replicate hd
  have hv_a : v.count .a = v.length := by
    have hv_rep : v = List.replicate v.length .a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ huv_a d (List.mem_append_right u hd)⟩
    rw [hv_rep]; simp
  have hv_b : v.count .b = 0 := by
    rw [List.count_eq_zero]
    intro hbv
    exact absurd (huv_a .b (List.mem_append_right u hbv)) (by decide)
  have h2_mem : u ++ (v ++ v) ++ w ∈ ({u} * KStar.kstar {v} * {w} : Language Alpha2) := by
    rw [Language.mem_mul]
    refine ⟨u ++ (v ++ v), ?_, w, rfl, rfl⟩
    rw [Language.mem_mul]
    refine ⟨u, rfl, v ++ v, ?_, rfl⟩
    rw [Language.mem_kstar]
    refine ⟨[v, v], by simp, ?_⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> rfl
  have h2_acc : u ++ (v ++ v) ++ w ∈ rowjfaExample1.language := by
    rw [← hM]; exact hpump h2_mem
  rw [rowjfaExample1_language] at h2_acc
  rcases h2_acc with ⟨t, ht, h2_eq⟩
  have hca_x : x.count .a = N + 1 := by
    have h2 : (List.replicate N Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    simp [x, List.count_append, h2]
  have hcb_x : x.count .b = N := by
    have h1 : (List.replicate N Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    simp [x, List.count_append, h1]
  have hca_2 : (u ++ (v ++ v) ++ w).count .a = x.count .a + v.count .a := by
    rw [heq]; simp only [List.count_append]; omega
  have hcb_2 : (u ++ (v ++ v) ++ w).count .b = x.count .b + v.count .b := by
    rw [heq]; simp only [List.count_append]; omega
  have hca_t : (u ++ (v ++ v) ++ w).count .a = t.count .a + 1 := by
    rw [ht]; simp
  have hcb_t : (u ++ (v ++ v) ++ w).count .b = t.count .b := by
    rw [ht]; simp
  have hv_pos : 1 ≤ v.length := List.length_pos_iff.mpr hv_ne
  omega

/-- **Lemma `regrowj` (`main.tex:332-334`)**: `REG` is a proper subset of `ROWJ`. -/
theorem reg_ssubset_rowj :
    (∀ {α : Type} (L : Language α), L.IsRegular → IsROWJ L) ∧
    ∃ L : Language Alpha2, IsROWJ L ∧ ¬ L.IsRegular :=
  ⟨fun _ h ↦ isROWJ_of_isRegular h, rowjfaExample1.language,
    isROWJ_iff.mpr ⟨Fin 4, inferInstance, rowjfaExample1, rfl⟩,
    not_isRegular_rowjfaExample1⟩

/-- Left counterpart of Lemma `regrowj` (Figure `chlang`): `REG` is a proper subset of `LOWJ`. -/
theorem reg_ssubset_lowj :
    (∀ {α : Type} (L : Language α), L.IsRegular → IsLOWJ L) ∧
    ∃ L : Language Alpha2, IsLOWJ L ∧ ¬ L.IsRegular := by
  refine ⟨fun _ h ↦ isLOWJ_of_isRegular h, rowjfaExample1.language.reverse, ?_, ?_⟩
  · exact (isROWJ_iff_reverse_isLOWJ _).mp (by
      simpa using isROWJ_iff.mpr ⟨Fin 4, inferInstance, rowjfaExample1, rfl⟩)
  · intro hreg
    exact not_isRegular_rowjfaExample1 (by simpa using isRegular_reverse hreg)

/-- **Proposition `reggrl` (`main.tex:341-343`)**: `REG` is a proper subset of `GRLOWJ`. -/
theorem reg_ssubset_grlowj :
    (∀ {α : Type} [Finite α] (L : Language α), L.IsRegular → IsGRLOWJ L) ∧
    ∃ L : Language Alpha2, IsGRLOWJ L ∧ ¬ L.IsRegular :=
  ⟨fun _ h ↦ isGRLOWJ_of_isRegular h, rowjfaExample1.language,
    (isROWJ_iff.mpr ⟨Fin 4, inferInstance, rowjfaExample1, rfl⟩).isGRLOWJ,
    not_isRegular_rowjfaExample1⟩

/-- Left counterpart of Proposition `reggrl` (`main.tex:329`): `REG` is a proper subset of
`GLLOWJ`. -/
theorem reg_ssubset_gllowj :
    (∀ {α : Type} [Finite α] (L : Language α), L.IsRegular → IsGLLOWJ L) ∧
    ∃ L : Language Alpha2, IsGLLOWJ L ∧ ¬ L.IsRegular := by
  rcases reg_ssubset_lowj.2 with ⟨L, hL, hnr⟩
  exact ⟨fun _ h ↦ isGLLOWJ_of_isRegular h, L, hL.isGLLOWJ, hnr⟩

/-! ### General Context-Free Pumping Lemma via Minimal Parse Trees -/

/-- Parse tree for a `Mathlib.Computability.ContextFreeGrammar`. -/
private inductive ParseTree {T : Type} (g : ContextFreeGrammar T) : Symbol T g.NT → Type
  | leaf (t : T) : ParseTree g (.terminal t)
  | node {A : g.NT} {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules)
      (ch : ∀ i : Fin rhs.length, ParseTree g rhs[i]) :
      ParseTree g (.nonterminal A)

private def ParseTree.yield {T : Type} {g : ContextFreeGrammar T} :
    {s : Symbol T g.NT} → ParseTree g s → List T
  | _, .leaf t => [t]
  | _, .node _ ch => (List.ofFn fun i ↦ (ch i).yield).flatten

private def ParseTree.size {T : Type} {g : ContextFreeGrammar T} :
    {s : Symbol T g.NT} → ParseTree g s → ℕ
  | _, .leaf _ => 1
  | _, .node _ ch => 1 + ∑ i, (ch i).size

private def ParseTree.height {T : Type} {g : ContextFreeGrammar T} :
    {s : Symbol T g.NT} → ParseTree g s → ℕ
  | _, .leaf _ => 0
  | _, .node _ ch => 1 + Finset.univ.sup (fun i ↦ (ch i).height)

private lemma derives_of_forest {T : Type} {g : ContextFreeGrammar T} :
    ∀ (u : List (Symbol T g.NT)) (ts : ∀ i : Fin u.length, ParseTree g u[i]),
      (∀ i, g.Derives [u[i]] ((ts i).yield.map .terminal)) →
      g.Derives u (((List.ofFn fun i ↦ (ts i).yield).flatten).map .terminal) := by
  intro u
  induction u with
  | nil =>
    intro ts _
    simp only [List.length_nil, List.ofFn_zero, List.flatten_nil, List.map_nil]
    exact .refl _
  | cons s us ih =>
    intro ts hts
    have h1 := hts 0
    have h2 := ih (fun i ↦ ts i.succ) (fun i ↦ hts i.succ)
    have hcomb := h1.append h2
    simpa [List.ofFn_succ, List.map_append] using hcomb

private lemma ParseTree.derives {T : Type} {g : ContextFreeGrammar T} :
    ∀ {s : Symbol T g.NT} (t : ParseTree g s), g.Derives [s] (t.yield.map .terminal)
  | _, .leaf t => .refl _
  | _, .node hr ch => by
    have hstep : g.Produces [.nonterminal _] _ :=
      ⟨⟨_, _⟩, hr, ContextFreeRule.Rewrites.input_output⟩
    exact hstep.trans_derives (derives_of_forest _ ch (fun i ↦ (ch i).derives))

private lemma exists_forest_of_derives {T : Type} {g : ContextFreeGrammar T}
    {u : List (Symbol T g.NT)} {w : List T} (h : g.Derives u (w.map .terminal)) :
    ∃ ts : ∀ i : Fin u.length, ParseTree g u[i],
      (List.ofFn fun i ↦ (ts i).yield).flatten = w := by
  generalize hv : w.map Symbol.terminal = v at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    subst hv
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi : i.val < w.length := by simpa using i.isLt
      have heq : (w.map Symbol.terminal)[i] = .terminal (w[i.val]'hi) := List.getElem_map _
      exact heq ▸ ParseTree.leaf (w[i.val]'hi)
    · have hfn : (List.ofFn fun i : Fin (w.map Symbol.terminal).length ↦
          (show ParseTree g (w.map Symbol.terminal)[i] from
            (List.getElem_map _ : (w.map Symbol.terminal)[i] =
              Symbol.terminal (w[i.val]'(by simpa using i.isLt))) ▸
            ParseTree.leaf (w[i.val]'(by simpa using i.isLt))).yield) =
          w.map (fun t ↦ [t]) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_ofFn, List.getElem_map]
          have hcast : ∀ {s₁ s₂ : Symbol T g.NT} (he : s₁ = s₂) (t : ParseTree g s₂),
              (he ▸ t : ParseTree g s₁).yield = t.yield := by
            rintro s₁ _ rfl t; rfl
          exact hcast (List.getElem_map _) (ParseTree.leaf _)
      rw [hfn]
      have hflat_single : ∀ l : List T, (l.map (fun t ↦ [t])).flatten = l := by
        intro l
        induction l with
        | nil => rfl
        | cons t ts ihw => simp [ihw]
      exact hflat_single w
  | @head u₁ u₂ hprod _ ih =>
    rcases ih with ⟨ts₂, hflat₂⟩
    rcases hprod with ⟨r, hr, hrew⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    -- Build the `node` for `r` from the middle slice of `ts₂`.
    have hr_eq : (⟨r.input, r.output⟩ : ContextFreeRule T g.NT) = r := by cases r; rfl
    let ch : ∀ i : Fin r.output.length, ParseTree g r.output[i] := fun i ↦
      have hi : p.length + i.val < (p ++ r.output ++ q).length := by simp; omega
      have hget : (p ++ r.output ++ q)[p.length + i.val]'hi = r.output[i] := by
        simp [List.append_assoc, List.getElem_append_right (Nat.le_add_right p.length i.val),
          List.getElem_append_left i.isLt]
      hget ▸ ts₂ ⟨p.length + i.val, hi⟩
    let t_node : ParseTree g (Symbol.nonterminal r.input) := ParseTree.node (hr_eq ▸ hr) ch
    let ts₁ : ∀ i : Fin (p ++ [Symbol.nonterminal r.input] ++ q).length,
        ParseTree g (p ++ [Symbol.nonterminal r.input] ++ q)[i] := fun i ↦
      if h1 : i.val < p.length then
        have hget : (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]'i.isLt =
            (p ++ r.output ++ q)[i.val]'(by simp; omega) := by
          have h1' : i.val < (p ++ [Symbol.nonterminal r.input]).length := by simp; omega
          have h1'' : i.val < (p ++ r.output).length := by simp; omega
          rw [List.getElem_append_left h1', List.getElem_append_left h1,
            List.getElem_append_left h1'', List.getElem_append_left h1]
        hget.symm ▸ ts₂ ⟨i.val, by simp; omega⟩
      else if h2 : i.val = p.length then
        have hget : (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]'i.isLt =
            Symbol.nonterminal r.input := by
          have : i.val = p.length := h2
          simp [List.append_assoc, this]
        hget.symm ▸ t_node
      else
        have hge : p.length + 1 ≤ i.val := by omega
        have hj : i.val - p.length - 1 < q.length := by
          have := i.isLt; simp at this; omega
        have hi₂ : p.length + r.output.length + (i.val - p.length - 1) <
            (p ++ r.output ++ q).length := by simp; omega
        have hget : (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]'i.isLt =
            (p ++ r.output ++ q)[p.length + r.output.length + (i.val - p.length - 1)]'hi₂ := by
          have hL : (p ++ [Symbol.nonterminal r.input] ++ q)[i.val]'i.isLt =
              q[i.val - p.length - 1]'hj := by
            have hlen1 : (p ++ [Symbol.nonterminal r.input]).length ≤ i.val := by simp; omega
            rw [List.getElem_append_right hlen1]
            congr 1; simp; omega
          have hR : (p ++ r.output ++ q)[p.length + r.output.length + (i.val - p.length - 1)]'hi₂ =
              q[i.val - p.length - 1]'hj := by
            have hlen : (p ++ r.output).length ≤ p.length + r.output.length +
                (i.val - p.length - 1) := by simp
            rw [List.getElem_append_right hlen]
            congr 1; simp
          exact hL.trans hR.symm
        hget.symm ▸ ts₂ ⟨p.length + r.output.length + (i.val - p.length - 1), hi₂⟩
    refine ⟨ts₁, ?_⟩
    have hcast : ∀ {s₁ s₂ : Symbol T g.NT} (he : s₁ = s₂) (t : ParseTree g s₁),
        (he ▸ t : ParseTree g s₂).yield = t.yield := by
      rintro s₁ _ rfl t; rfl
    -- Split both `List.ofFn` lists into `p`, middle, `q` segments.
    let f₂ : Fin (p ++ r.output ++ q).length → List T := fun i ↦ (ts₂ i).yield
    let f₁ : Fin (p ++ [Symbol.nonterminal r.input] ++ q).length → List T := fun i ↦ (ts₁ i).yield
    have hL₂ : List.ofFn f₂ =
        List.ofFn (fun i : Fin p.length ↦ f₂ ⟨i.val, by simp; omega⟩) ++
        List.ofFn (fun i : Fin r.output.length ↦ f₂ ⟨p.length + i.val, by simp; omega⟩) ++
        List.ofFn (fun i : Fin q.length ↦
          f₂ ⟨p.length + r.output.length + i.val, by simp; omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        by_cases hkr : k < p.length + r.output.length
        · rw [List.getElem_append_left (by simp [hkr])]
          by_cases hkp : k < p.length
          · rw [List.getElem_append_left (by simp [hkp])]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn]
            congr 1; apply Fin.ext; dsimp; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]
          congr 1; apply Fin.ext; dsimp; omega
    have hL₁ : List.ofFn f₁ =
        List.ofFn (fun i : Fin p.length ↦ f₂ ⟨i.val, by simp; omega⟩) ++
        [t_node.yield] ++
        List.ofFn (fun i : Fin q.length ↦
          f₂ ⟨p.length + r.output.length + i.val, by simp; omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        by_cases hkp1 : k < p.length + 1
        · rw [List.getElem_append_left (by simp; omega)]
          by_cases hkp : k < p.length
          · rw [List.getElem_append_left (by simp [hkp])]
            simp only [f₁, ts₁, hkp, ↓reduceDIte, List.getElem_ofFn, f₂]
            exact hcast _ _
          · have hkeq : k = p.length := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [f₁, ts₁, hkeq, lt_irrefl, ↓reduceDIte, List.length_ofFn, Nat.sub_self,
              List.getElem_cons_zero]
            exact hcast _ _
        · have hkp : ¬ k < p.length := by omega
          have hkeq : k ≠ p.length := by omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [f₁, ts₁, hkp, hkeq, ↓reduceDIte, List.length_append,
            List.length_ofFn, List.length_singleton, List.getElem_ofFn, f₂]
          exact hcast _ _
    have hmid : t_node.yield =
        (List.ofFn fun i : Fin r.output.length ↦
          f₂ ⟨p.length + i.val, by simp; omega⟩).flatten := by
      change (List.ofFn fun i : Fin r.output.length ↦ (ch i).yield).flatten = _
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, ch, f₂]
        exact hcast _ _
    calc
      (List.ofFn f₁).flatten
          = (List.ofFn (fun i : Fin p.length ↦ f₂ ⟨i.val, by simp; omega⟩)).flatten ++
            t_node.yield ++
            (List.ofFn (fun i : Fin q.length ↦
              f₂ ⟨p.length + r.output.length + i.val, by simp; omega⟩)).flatten := by
        rw [hL₁]; simp
      _ = (List.ofFn f₂).flatten := by rw [hL₂, hmid]; simp
      _ = w := hflat₂

private lemma exists_parseTree_of_mem_language {T : Type} {g : ContextFreeGrammar T} {w : List T}
    (hw : w ∈ g.language) :
    ∃ t : ParseTree g (.nonterminal g.initial), t.yield = w := by
  rw [ContextFreeGrammar.mem_language_iff] at hw
  rcases exists_forest_of_derives hw with ⟨ts, hflat⟩
  refine ⟨ts ⟨0, by simp⟩, ?_⟩
  simpa [List.ofFn_succ] using hflat

private lemma ParseTree.yield_length_le_pow {T : Type} {g : ContextFreeGrammar T} :
    ∀ {s : Symbol T g.NT} (t : ParseTree g s),
      t.yield.length ≤ (max 2 (g.rules.sup (fun r ↦ r.output.length))) ^ t.height
  | _, .leaf t => by simp [ParseTree.yield, ParseTree.height]
  | _, .node (A := A) (rhs := rhs) hr ch => by
    let b := max 2 (g.rules.sup (fun r ↦ r.output.length))
    let H := Finset.univ.sup (fun i : Fin rhs.length ↦ (ch i).height)
    have hlen_rhs : rhs.length ≤ b :=
      le_trans (Finset.le_sup (f := fun r : ContextFreeRule T g.NT ↦ r.output.length) hr)
        (le_max_right 2 _)
    have hflat_len : ((List.ofFn fun i : Fin rhs.length ↦ (ch i).yield).flatten).length =
        ∑ i : Fin rhs.length, (ch i).yield.length := by
      have hsum_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ), (List.ofFn f).sum = ∑ i : Fin n, f i := by
        intro n
        induction n with
        | zero => intro f; simp
        | succ n ihn => intro f; simp [List.ofFn_succ, Fin.sum_univ_succ, ihn]
      rw [List.length_flatten, List.map_ofFn]
      exact hsum_ofFn _
    have hsum_le : ∑ i : Fin rhs.length, (ch i).yield.length ≤ rhs.length * b ^ H := by
      calc
        ∑ i : Fin rhs.length, (ch i).yield.length
            ≤ ∑ i : Fin rhs.length, b ^ (ch i).height :=
          Finset.sum_le_sum (fun i _ ↦ (ch i).yield_length_le_pow)
        _ ≤ ∑ _i : Fin rhs.length, b ^ H := by
          refine Finset.sum_le_sum (fun i _ ↦ Nat.pow_le_pow_right (by omega) ?_)
          exact Finset.le_sup (f := fun j : Fin rhs.length ↦ (ch j).height) (Finset.mem_univ i)
        _ = rhs.length * b ^ H := by simp
    change ((List.ofFn fun i : Fin rhs.length ↦ (ch i).yield).flatten).length ≤ b ^ (1 + H)
    rw [hflat_len, Nat.add_comm, pow_succ']
    exact le_trans hsum_le (Nat.mul_le_mul_right _ hlen_rhs)

/-- One-hole context in a parse tree with hole symbol `hole` and root symbol `root`. -/
private inductive ParseCtx {T : Type} (g : ContextFreeGrammar T) (hole : Symbol T g.NT) :
    Symbol T g.NT → Type
  | empty : ParseCtx g hole hole
  | step {A : g.NT} {rhs : List (Symbol T g.NT)} (hr : ⟨A, rhs⟩ ∈ g.rules)
      (idx : Fin rhs.length)
      (sibs : ∀ i : Fin rhs.length, i ≠ idx → ParseTree g rhs[i])
      (inner : ParseCtx g hole rhs[idx]) :
      ParseCtx g hole (.nonterminal A)

private def ParseCtx.plug {T : Type} {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
    {root : Symbol T g.NT} → ParseCtx g hole root → ParseTree g hole → ParseTree g root
  | _, .empty, t => t
  | _, .step hr idx sibs inner, t =>
    .node hr (fun i ↦ if h : i = idx then h ▸ inner.plug t else sibs i h)

private def ParseCtx.leftYield {T : Type} {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
    {root : Symbol T g.NT} → ParseCtx g hole root → List T
  | _, .empty => []
  | _, .step _ idx sibs inner =>
    (List.ofFn fun i : Fin idx.val ↦
      (sibs ⟨i.val, lt_trans i.isLt idx.isLt⟩
        (by intro h; have hval := congr_arg Fin.val h; dsimp at hval;
            have := i.isLt; omega)).yield).flatten
      ++ inner.leftYield

private def ParseCtx.rightYield {T : Type} {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
    {root : Symbol T g.NT} → ParseCtx g hole root → List T
  | _, .empty => []
  | _, .step (rhs := rhs) _ idx sibs inner =>
    inner.rightYield ++
    (List.ofFn fun i : Fin (rhs.length - idx.val - 1) ↦
      (sibs ⟨idx.val + 1 + i.val, by have := i.isLt; have := idx.isLt; omega⟩
        (by intro h; have hval := congr_arg Fin.val h; dsimp at hval; omega)).yield).flatten

private def ParseCtx.ctxSize {T : Type} {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
    {root : Symbol T g.NT} → ParseCtx g hole root → ℕ
  | _, .empty => 0
  | _, .step (rhs := rhs) _ idx sibs inner =>
    1 + (∑ i : Fin rhs.length, if h : i = idx then 0 else (sibs i h).size) + inner.ctxSize

private def ParseCtx.comp {T : Type} {g : ContextFreeGrammar T} {s₁ s₂ : Symbol T g.NT} :
    {s₃ : Symbol T g.NT} → ParseCtx g s₂ s₃ → ParseCtx g s₁ s₂ → ParseCtx g s₁ s₃
  | _, .empty, C₂ => C₂
  | _, .step hr idx sibs inner, C₂ => .step hr idx sibs (inner.comp C₂)

private lemma ParseCtx.plug_comp {T : Type} {g : ContextFreeGrammar T} {s₁ s₂ s₃ : Symbol T g.NT}
    (C₁ : ParseCtx g s₂ s₃) (C₂ : ParseCtx g s₁ s₂) (t : ParseTree g s₁) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | empty => rfl
  | step hr idx sibs inner ih =>
    simp only [ParseCtx.comp, ParseCtx.plug]
    congr 1
    funext i
    split_ifs with h
    · subst h; exact ih
    · rfl

private lemma ParseCtx.plug_yield {T : Type} {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
    ∀ {root : Symbol T g.NT} (C : ParseCtx g hole root) (t : ParseTree g hole),
      (C.plug t).yield = C.leftYield ++ t.yield ++ C.rightYield
  | _, .empty, t => by simp [ParseCtx.plug, ParseCtx.leftYield, ParseCtx.rightYield]
  | _, .step (rhs := rhs) hr idx sibs inner, t => by
    have ih := inner.plug_yield t
    change (List.ofFn fun i : Fin rhs.length ↦
        (if h : i = idx then h ▸ inner.plug t else sibs i h).yield).flatten = _
    let f : Fin rhs.length → List T := fun i ↦
      (if h : i = idx then h ▸ inner.plug t else sibs i h).yield
    have hsplit : List.ofFn f =
        List.ofFn (fun i : Fin idx.val ↦ f ⟨i.val, lt_trans i.isLt idx.isLt⟩) ++
        [f idx] ++
        List.ofFn (fun i : Fin (rhs.length - idx.val - 1) ↦
          f ⟨idx.val + 1 + i.val, by have := i.isLt; have := idx.isLt; omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        by_cases h1 : k < idx.val + 1
        · rw [List.getElem_append_left (by simp; omega)]
          by_cases h2 : k < idx.val
          · rw [List.getElem_append_left (by simp [h2])]
            simp
          · have heq : k = idx.val := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, heq, Nat.sub_self, List.getElem_cons_zero]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_ofFn, List.length_singleton, List.getElem_ofFn]
          congr 1; apply Fin.ext; dsimp; omega
    have hf_idx : f idx = (inner.plug t).yield := by simp [f]
    have hf_left : (fun i : Fin idx.val ↦ f ⟨i.val, lt_trans i.isLt idx.isLt⟩) =
        (fun i : Fin idx.val ↦
          (sibs ⟨i.val, lt_trans i.isLt idx.isLt⟩
            (by intro h; have hval := congr_arg Fin.val h; dsimp at hval; have := i.isLt;
                omega)).yield) := by
      funext i
      have hne : (⟨i.val, lt_trans i.isLt idx.isLt⟩ : Fin rhs.length) ≠ idx := by
        intro h; have hval := congr_arg Fin.val h; dsimp at hval; have := i.isLt; omega
      simp [f, hne]
    have hf_right : (fun i : Fin (rhs.length - idx.val - 1) ↦
          f ⟨idx.val + 1 + i.val, by have := i.isLt; have := idx.isLt; omega⟩) =
        (fun i : Fin (rhs.length - idx.val - 1) ↦
          (sibs ⟨idx.val + 1 + i.val, by have := i.isLt; have := idx.isLt; omega⟩
            (by intro h; have hval := congr_arg Fin.val h; dsimp at hval; omega)).yield) := by
      funext i
      have hne : (⟨idx.val + 1 + i.val, by have := i.isLt; have := idx.isLt; omega⟩ :
          Fin rhs.length) ≠ idx := by
        intro h; have hval := congr_arg Fin.val h; dsimp at hval; omega
      simp [f, hne]
    rw [show (List.ofFn fun i : Fin rhs.length ↦
        (if h : i = idx then h ▸ inner.plug t else sibs i h).yield) = List.ofFn f from rfl,
      hsplit, List.flatten_append, List.flatten_append, List.flatten_singleton,
      hf_idx, hf_left, hf_right, ih]
    simp [ParseCtx.leftYield, ParseCtx.rightYield, List.append_assoc]

private lemma ParseCtx.plug_size {T : Type} {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
    ∀ {root : Symbol T g.NT} (C : ParseCtx g hole root) (t : ParseTree g hole),
      (C.plug t).size = C.ctxSize + t.size
  | _, .empty, t => by simp [ParseCtx.plug, ParseCtx.ctxSize]
  | _, .step (rhs := rhs) hr idx sibs inner, t => by
    have ih := inner.plug_size t
    change 1 + (∑ i : Fin rhs.length,
        (if h : i = idx then h ▸ inner.plug t else sibs i h).size) =
      1 + (∑ i : Fin rhs.length, if h : i = idx then 0 else (sibs i h).size) +
        inner.ctxSize + t.size
    have hsum : (∑ i : Fin rhs.length,
          (if h : i = idx then h ▸ inner.plug t else sibs i h).size) =
        (∑ i : Fin rhs.length, if h : i = idx then 0 else (sibs i h).size) +
          (inner.plug t).size := by
      have h1 : ∀ i : Fin rhs.length,
          (if h : i = idx then h ▸ inner.plug t else sibs i h).size =
            (if h : i = idx then 0 else (sibs i h).size) +
              (if i = idx then (inner.plug t).size else 0) := by
        intro i
        by_cases h : i = idx
        · subst h; simp
        · simp [h]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, ih]
    omega

private lemma ParseCtx.ctxSize_pos_of_step {T : Type} {g : ContextFreeGrammar T}
    {hole : Symbol T g.NT} {A : g.NT} {rhs : List (Symbol T g.NT)}
    (hr : ⟨A, rhs⟩ ∈ g.rules) (idx : Fin rhs.length)
    (sibs : ∀ i : Fin rhs.length, i ≠ idx → ParseTree g rhs[i])
    (inner : ParseCtx g hole rhs[idx]) :
    0 < (ParseCtx.step hr idx sibs inner).ctxSize := by
  simp only [ParseCtx.ctxSize]; omega

private lemma ParseCtx.ctxSize_comp {T : Type} {g : ContextFreeGrammar T}
    {s₁ s₂ s₃ : Symbol T g.NT} (C₁ : ParseCtx g s₂ s₃) (C₂ : ParseCtx g s₁ s₂) :
    (C₁.comp C₂).ctxSize = C₁.ctxSize + C₂.ctxSize := by
  induction C₁ with
  | empty => simp [ParseCtx.comp, ParseCtx.ctxSize]
  | step hr idx sibs inner ih =>
    simp only [ParseCtx.comp, ParseCtx.ctxSize, ih]
    omega

private def ParseCtx.iterate {T : Type} {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    (C : ParseCtx g s s) : ℕ → ParseCtx g s s
  | 0 => .empty
  | k + 1 => C.comp (C.iterate k)

private lemma flatten_replicate_succ_right {α : Type*} (k : ℕ) (w : List α) :
    (List.replicate k w).flatten ++ w = (List.replicate (k + 1) w).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]

private lemma ParseCtx.iterate_plug_yield {T : Type} {g : ContextFreeGrammar T}
    {s : Symbol T g.NT} (C : ParseCtx g s s) (t : ParseTree g s) (k : ℕ) :
    ((C.iterate k).plug t).yield =
      (List.replicate k C.leftYield).flatten ++ t.yield ++
        (List.replicate k C.rightYield).flatten := by
  induction k with
  | zero => simp [ParseCtx.iterate, ParseCtx.plug]
  | succ k ih =>
    rw [ParseCtx.iterate, ParseCtx.plug_comp, ParseCtx.plug_yield, ih]
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    congr 2
    rw [flatten_replicate_succ_right, List.replicate_succ, List.flatten_cons]

/-- Given a parse tree of height at least `h ≥ 1`, extract a subtree of exact height `h`. -/
private lemma extract_exact_height {T : Type} {g : ContextFreeGrammar T} (h : ℕ) (hh1 : 1 ≤ h) :
    ∀ {s : Symbol T g.NT} (t : ParseTree g s), h ≤ t.height →
      ∃ (s₀ : Symbol T g.NT) (C : ParseCtx g s₀ s) (t₀ : ParseTree g s₀),
        C.plug t₀ = t ∧ t₀.height = h := by
  intro s t ht
  induction t with
  | leaf a =>
    have hh : h = 0 := by simpa [ParseTree.height] using ht
    omega
  | @node A rhs hr ch ih =>
    by_cases heq : 1 + Finset.univ.sup (fun i ↦ (ch i).height) = h
    · exact ⟨.nonterminal A, .empty, .node hr ch, rfl, heq⟩
    · have hgt : h ≤ Finset.univ.sup (fun i ↦ (ch i).height) := by
        change h ≤ 1 + Finset.univ.sup (fun i ↦ (ch i).height) at ht
        omega
      have hne : (Finset.univ : Finset (Fin rhs.length)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : Finset.univ.sup (fun i : Fin rhs.length ↦ (ch i).height) = 0 := by
          rw [hempty]; rfl
        rw [h0] at hgt
        omega
      rcases Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin rhs.length ↦ (ch i).height) with
        ⟨idx, _, hmax⟩
      have hidx : h ≤ (ch idx).height := by omega
      rcases ih idx hidx with ⟨s₀, C', t₀, hplug, ht₀⟩
      refine ⟨s₀, .step hr idx (fun i _ ↦ ch i) C', t₀, ?_, ht₀⟩
      simp only [ParseCtx.plug]
      congr 1
      funext i
      split_ifs with hi
      · subst hi; exact hplug
      · rfl

/-- Extract a descending chain of `k + 1` nonterminal nodes along a path of height `≥ k + 1`. -/
private lemma extract_nonterminal_chain {T : Type} {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    ∀ k : ℕ, ∀ {s : Symbol T g.NT} (t : ParseTree g s), k + 1 ≤ t.height →
      ∃ (nts : Fin (k + 1) → g.NT)
        (pref : ∀ i : Fin (k + 1), ParseCtx g (.nonterminal (nts i)) s)
        (sub : ∀ i : Fin (k + 1), ParseTree g (.nonterminal (nts i))),
        (∀ i, nts i ∈ g.rules.image (·.input)) ∧
        (∀ i, (pref i).plug (sub i) = t) ∧
        (∀ i j : Fin (k + 1), i.val < j.val →
          ∃ Cmid : ParseCtx g (.nonterminal (nts j)) (.nonterminal (nts i)),
            0 < Cmid.ctxSize ∧ Cmid.plug (sub j) = sub i ∧
            (pref i).comp Cmid = pref j) := by
  intro k
  induction k with
  | zero =>
    intro s t ht
    cases t with
    | leaf _ => simp [ParseTree.height] at ht
    | @node A rhs hr ch =>
      refine ⟨fun _ ↦ A, fun _ ↦ .empty, fun _ ↦ .node hr ch, ?_, ?_, ?_⟩
      · intro i
        exact Finset.mem_image.mpr ⟨⟨A, rhs⟩, hr, rfl⟩
      · intro i; rfl
      · intro i j hij
        have := i.isLt; have := j.isLt; omega
  | succ k ih =>
    intro s t ht
    cases t with
    | leaf _ => simp [ParseTree.height] at ht
    | @node A rhs hr ch =>
      have hsup : k + 1 ≤ Finset.univ.sup (fun i ↦ (ch i).height) := by
        change k + 1 + 1 ≤ 1 + Finset.univ.sup (fun i ↦ (ch i).height) at ht
        omega
      have hne : (Finset.univ : Finset (Fin rhs.length)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : Finset.univ.sup (fun i : Fin rhs.length ↦ (ch i).height) = 0 := by
          rw [hempty]; rfl
        omega
      rcases Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin rhs.length ↦ (ch i).height) with
        ⟨idx, _, hmax⟩
      rcases ih (ch idx) (by omega) with ⟨nts', pref', sub', hmem', hplug', hstep'⟩
      let nts : Fin (k + 2) → g.NT := Fin.cons A nts'
      let stepCtx : ∀ j : Fin (k + 1), ParseCtx g (.nonterminal (nts' j)) (.nonterminal A) :=
        fun j ↦ .step hr idx (fun i _ ↦ ch i) (pref' j)
      let pref : ∀ i : Fin (k + 2), ParseCtx g (.nonterminal (nts i)) (.nonterminal A) :=
        Fin.cases .empty stepCtx
      let sub : ∀ i : Fin (k + 2), ParseTree g (.nonterminal (nts i)) :=
        Fin.cases (.node hr ch) sub'
      refine ⟨nts, pref, sub, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact Finset.mem_image.mpr ⟨⟨A, rhs⟩, hr, rfl⟩
        | succ j => exact hmem' j
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          change (ParseCtx.step hr idx (fun i _ ↦ ch i) (pref' j)).plug (sub' j) = .node hr ch
          simp only [ParseCtx.plug]
          congr 1
          funext m
          split_ifs with hm
          · subst hm; exact hplug' j
          · rfl
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' =>
            refine ⟨stepCtx j', ParseCtx.ctxSize_pos_of_step hr idx _ _, ?_, rfl⟩
            change (ParseCtx.step hr idx (fun i _ ↦ ch i) (pref' j')).plug (sub' j') = .node hr ch
            simp only [ParseCtx.plug]
            congr 1
            funext m
            split_ifs with hm
            · subst hm; exact hplug' j'
            · rfl
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' =>
            have hlt' : i'.val < j'.val := by simpa using hij
            rcases hstep' i' j' hlt' with ⟨Cmid, hpos, hpl, hcomp⟩
            refine ⟨Cmid, hpos, hpl, ?_⟩
            change (ParseCtx.step hr idx (fun i _ ↦ ch i) (pref' i')).comp Cmid =
              ParseCtx.step hr idx (fun i _ ↦ ch i) (pref' j')
            simp only [ParseCtx.comp, hcomp]

/-- **Pumping Lemma for Context-Free Languages** for any `ContextFreeGrammar`. -/
theorem contextFree_pumping_lemma {T : Type} {L : Language T} (hL : L.IsContextFree) :
    ∃ p ≥ 1, ∀ w ∈ L, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        (v ++ x ++ y).length ≤ p ∧
        v ++ y ≠ [] ∧
        ∀ k : ℕ,
          u ++ (List.replicate k v).flatten ++ x ++ (List.replicate k y).flatten ++ z ∈ L := by
  classical
  rcases hL with ⟨g, rfl⟩
  let b := max 2 (g.rules.sup (fun r ↦ r.output.length))
  let N := (g.rules.image (·.input)).card
  let p := b ^ (N + 1) + 1
  have hb2 : 2 ≤ b := le_max_left 2 _
  refine ⟨p, by omega, fun w hw hlen ↦ ?_⟩
  -- Pick a parse tree for `w` of minimum size.
  have hex : ∃ n : ℕ, ∃ t : ParseTree g (.nonterminal g.initial), t.yield = w ∧ t.size = n := by
    rcases exists_parseTree_of_mem_language hw with ⟨t, ht⟩
    exact ⟨t.size, t, ht, rfl⟩
  let n_min := Nat.find hex
  rcases Nat.find_spec hex with ⟨t, ht_yield, ht_size⟩
  have hmin : ∀ t' : ParseTree g (.nonterminal g.initial), t'.yield = w → t.size ≤ t'.size := by
    intro t' ht'
    rw [ht_size]
    exact Nat.find_min' hex ⟨t', ht', rfl⟩
  have hheight : N + 1 ≤ t.height := by
    by_contra hlt
    push Not at hlt
    have h1 : w.length ≤ b ^ t.height := by simpa [ht_yield, b] using t.yield_length_le_pow
    have h2 : b ^ t.height ≤ b ^ (N + 1) := Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
    change b ^ (N + 1) + 1 ≤ w.length at hlen
    omega
  -- Extract a subtree `t₀` of exact height `N + 1`.
  rcases extract_exact_height (N + 1) (Nat.succ_pos _) t hheight with ⟨s₀, C₀, t₀, hC₀_plug, ht₀_h⟩
  -- Along `t₀` (height `N + 1`), extract `N + 1` nonterminals all in `g.rules.image (·.input)`.
  rcases extract_nonterminal_chain N t₀ (le_of_eq ht₀_h.symm) with
    ⟨nts, pref, sub, hnts_mem, hpref_plug, hchain⟩
  let f : Fin (N + 1) → {A // A ∈ g.rules.image (·.input)} := fun i ↦ ⟨nts i, hnts_mem i⟩
  have hcard : Fintype.card {A // A ∈ g.rules.image (·.input)} < Fintype.card (Fin (N + 1)) := by
    simp [N]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i₁, i₂, hne, hfeq⟩
  have hnts_eq : nts i₁ = nts i₂ := congr_arg Subtype.val hfeq
  have hex_ij : ∃ i j : Fin (N + 1), i.val < j.val ∧ nts i = nts j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact ⟨i₁, i₂, h1, hnts_eq⟩
    · exact ⟨i₂, i₁, h2, hnts_eq.symm⟩
  rcases hex_ij with ⟨i, j, hij, hAeq⟩
  rcases hchain i j hij with ⟨Cmid_raw, hpos_raw, hplug_mid_raw, hcomp_raw⟩
  -- Transport `Cmid_raw` and `sub j` along `hAeq : nts i = nts j`.
  have htransport :
      ∀ {A B : g.NT} (hAB : A = B)
        (Craw : ParseCtx g (.nonterminal B) (.nonterminal A))
        (sB : ParseTree g (.nonterminal B))
        (sA : ParseTree g (.nonterminal A)),
        0 < Craw.ctxSize → Craw.plug sB = sA →
        ∃ (Cmid : ParseCtx g (.nonterminal A) (.nonterminal A))
          (tin : ParseTree g (.nonterminal A)),
          0 < Cmid.ctxSize ∧ Cmid.plug tin = sA := by
    rintro A _ rfl Craw sB sA hpos hpl
    exact ⟨Craw, sB, hpos, hpl⟩
  rcases htransport hAeq Cmid_raw (sub j) (sub i) hpos_raw hplug_mid_raw with
    ⟨Cmid, tin, hpos, hplug_mid⟩
  let Cout : ParseCtx g (.nonterminal (nts i)) (.nonterminal g.initial) := C₀.comp (pref i)
  have ht_decomp : Cout.plug (Cmid.plug tin) = t := by
    rw [hplug_mid, ParseCtx.plug_comp, hpref_plug i, hC₀_plug]
  let u := Cout.leftYield
  let v := Cmid.leftYield
  let x := tin.yield
  let y := Cmid.rightYield
  let z := Cout.rightYield
  refine ⟨u, v, x, y, z, ?_, ?_, ?_, ?_⟩
  · have hy1 := Cout.plug_yield (Cmid.plug tin)
    have hy2 := Cmid.plug_yield tin
    rw [ht_decomp, ht_yield, hy2] at hy1
    simpa [u, v, x, y, z, List.append_assoc] using hy1
  · have hsub_len : (v ++ x ++ y).length ≤ t₀.yield.length := by
      have hy0 := (pref i).plug_yield (sub i)
      rw [hpref_plug i] at hy0
      have hy2 := Cmid.plug_yield tin
      rw [hplug_mid] at hy2
      have h1 := congr_arg List.length hy0
      have h2 := congr_arg List.length hy2
      simp only [List.length_append] at h1 h2
      change (Cmid.leftYield ++ tin.yield ++ Cmid.rightYield).length ≤ t₀.yield.length
      simp only [List.length_append]; omega
    have ht₀_le : t₀.yield.length ≤ b ^ (N + 1) := by
      simpa [ht₀_h, b] using t₀.yield_length_le_pow
    change (v ++ x ++ y).length ≤ b ^ (N + 1) + 1
    omega
  · intro hvy_nil
    have hv_nil : v = [] := (List.append_eq_nil_iff.mp hvy_nil).1
    have hy_nil : y = [] := (List.append_eq_nil_iff.mp hvy_nil).2
    let t_small : ParseTree g (.nonterminal g.initial) := Cout.plug tin
    have hsmall_yield : t_small.yield = w := by
      have h1 : t_small.yield = u ++ x ++ z := Cout.plug_yield tin
      have h2 := Cout.plug_yield (Cmid.plug tin)
      have h3 := Cmid.plug_yield tin
      rw [ht_decomp, ht_yield, h3] at h2
      rw [h1]
      simpa [u, v, x, y, z, hv_nil, hy_nil] using h2.symm
    have hle := hmin t_small hsmall_yield
    have hs1 : t_small.size = Cout.ctxSize + tin.size := Cout.plug_size tin
    have hs2 : t.size = Cout.ctxSize + Cmid.ctxSize + tin.size := by
      rw [← ht_decomp, Cout.plug_size, Cmid.plug_size]; omega
    omega
  · intro k
    let tk : ParseTree g (.nonterminal g.initial) := Cout.plug ((Cmid.iterate k).plug tin)
    have htk_yield : tk.yield =
        u ++ (List.replicate k v).flatten ++ x ++ (List.replicate k y).flatten ++ z := by
      rw [Cout.plug_yield, Cmid.iterate_plug_yield]
      simp [u, v, x, y, z, List.append_assoc]
    rw [ContextFreeGrammar.mem_language_iff, ← htk_yield]
    exact tk.derives

/-- The language `equalABC = {w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}` is not context-free. -/
theorem not_isContextFree_equalABC : ¬ equalABC.IsContextFree := by
  intro hcf
  rcases contextFree_pumping_lemma hcf with ⟨p, hp1, hpump⟩
  let w : List Alpha3 := List.replicate p .a ++ List.replicate p .b ++ List.replicate p .c
  have hw_mem : w ∈ equalABC := by
    rw [mem_equalABC_iff]
    simp [w, List.count_append, List.count_replicate]
  have hw_len : p ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate]; omega
  rcases hpump w hw_mem hw_len with ⟨u, v, x, y, z, hsplit, hvxy_len, hvy_ne, hk⟩
  -- `v ++ x ++ y` has length `≤ p`, so it cannot contain both `.a` and `.c`.
  have hnot_both : Alpha3.a ∉ v ++ x ++ y ∨ Alpha3.c ∉ v ++ x ++ y := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨ha_mem, hc_mem⟩
    rcases List.mem_iff_getElem.mp ha_mem with ⟨i, hi, hget_a⟩
    rcases List.mem_iff_getElem.mp hc_mem with ⟨j, hj, hget_c⟩
    have hidx_mid : ∀ {idx : ℕ} (hidx : idx < (v ++ x ++ y).length),
        w[u.length + idx]'(by rw [hsplit]; simp only [List.length_append] at hidx ⊢; omega) =
          (v ++ x ++ y)[idx]'hidx := by
      intro idx hidx
      have hw_eq : w = (u ++ (v ++ x ++ y)) ++ z := by simpa [List.append_assoc] using hsplit
      have h1 : ((u ++ (v ++ x ++ y)) ++ z)[u.length + idx]'(by
          simp only [List.length_append] at hidx ⊢; omega) = (v ++ x ++ y)[idx]'hidx := by
        rw [List.getElem_append_left (by simp only [List.length_append] at hidx ⊢; omega),
          List.getElem_append_right (Nat.le_add_right u.length idx)]
        congr 1; exact Nat.add_sub_cancel_left u.length idx
      have h2 : w[u.length + idx]'(by
          rw [hsplit]; simp only [List.length_append] at hidx ⊢; omega) =
          ((u ++ (v ++ x ++ y)) ++ z)[u.length + idx]'(by
            simp only [List.length_append] at hidx ⊢; omega) := by congr 1
      exact h2.trans h1
    have hidx_a : w[u.length + i]'(by
        rw [hsplit]; simp only [List.length_append] at hi ⊢; omega) = .a :=
      (hidx_mid hi).trans hget_a
    have hidx_c : w[u.length + j]'(by
        rw [hsplit]; simp only [List.length_append] at hj ⊢; omega) = .c :=
      (hidx_mid hj).trans hget_c
    have hlt_a : u.length + i < p := by
      by_contra hge
      push Not at hge
      by_cases hlt2 : u.length + i < p + p
      · have : w[u.length + i]'(by rw [hsplit]; simp only [List.length_append] at hi ⊢; omega) =
            .b := by
          have hab :
              u.length + i < (List.replicate p Alpha3.a ++ List.replicate p Alpha3.b).length := by
            simp only [List.length_append, List.length_replicate]; omega
          have ha : (List.replicate p Alpha3.a).length ≤ u.length + i := by
            simp only [List.length_replicate]; exact hge
          dsimp only [w]
          rw [List.getElem_append_left hab, List.getElem_append_right ha, List.getElem_replicate]
        exact absurd (this.symm.trans hidx_a) (by decide)
      · have : w[u.length + i]'(by rw [hsplit]; simp only [List.length_append] at hi ⊢; omega) =
            .c := by
          have hab : (List.replicate p Alpha3.a ++ List.replicate p Alpha3.b).length ≤
              u.length + i := by
            simp only [List.length_append, List.length_replicate]; omega
          dsimp only [w]
          rw [List.getElem_append_right hab, List.getElem_replicate]
        exact absurd (this.symm.trans hidx_a) (by decide)
    have hge_c : p + p ≤ u.length + j := by
      by_contra hlt2
      push Not at hlt2
      by_cases hlt1 : u.length + j < p
      · have : w[u.length + j]'(by rw [hsplit]; simp only [List.length_append] at hj ⊢; omega) =
            .a := by
          have hab :
              u.length + j < (List.replicate p Alpha3.a ++ List.replicate p Alpha3.b).length := by
            simp only [List.length_append, List.length_replicate]; omega
          have ha : u.length + j < (List.replicate p Alpha3.a).length := by
            simp only [List.length_replicate]; exact hlt1
          dsimp only [w]
          rw [List.getElem_append_left hab, List.getElem_append_left ha, List.getElem_replicate]
        exact absurd (this.symm.trans hidx_c) (by decide)
      · have : w[u.length + j]'(by rw [hsplit]; simp only [List.length_append] at hj ⊢; omega) =
            .b := by
          have hab :
              u.length + j < (List.replicate p Alpha3.a ++ List.replicate p Alpha3.b).length := by
            simp only [List.length_append, List.length_replicate]; omega
          have ha : (List.replicate p Alpha3.a).length ≤ u.length + j := by
            simp only [List.length_replicate]; omega
          dsimp only [w]
          rw [List.getElem_append_left hab, List.getElem_append_right ha, List.getElem_replicate]
        exact absurd (this.symm.trans hidx_c) (by decide)
    omega
  -- Pump with `k = 2`.
  have hk2 := hk 2
  rw [mem_equalABC_iff] at hk2 hw_mem
  have hcnt_eq : ∀ sym : Alpha3,
      (u ++ (List.replicate 2 v).flatten ++ x ++ (List.replicate 2 y).flatten ++ z).count sym =
        w.count sym + (v ++ y).count sym := by
    intro sym
    rw [hsplit]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.count_append]
    omega
  have ha_eq : (v ++ y).count .a = (v ++ y).count .b := by
    have h1 := hcnt_eq .a; have h2 := hcnt_eq .b; omega
  have hb_eq : (v ++ y).count .b = (v ++ y).count .c := by
    have h1 := hcnt_eq .b; have h2 := hcnt_eq .c; omega
  have hvy_zero : (v ++ y).count .a = 0 ∧ (v ++ y).count .b = 0 ∧ (v ++ y).count .c = 0 := by
    rcases hnot_both with hna | hnc
    · have ha0 : (v ++ y).count .a = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rcases List.mem_append.mp hm with hv | hy
        · exact hna (List.mem_append_left _ (List.mem_append_left _ hv))
        · exact hna (List.mem_append_right _ hy)
      omega
    · have hc0 : (v ++ y).count .c = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rcases List.mem_append.mp hm with hv | hy
        · exact hnc (List.mem_append_left _ (List.mem_append_left _ hv))
        · exact hnc (List.mem_append_right _ hy)
      omega
  cases hvy : v ++ y with
  | nil => exact hvy_ne hvy
  | cons d ds =>
    cases d with
    | a => have := hvy_zero.1; rw [hvy] at this; simp at this
    | b => have := hvy_zero.2.1; rw [hvy] at this; simp at this
    | c => have := hvy_zero.2.2; rw [hvy] at this; simp at this

/-! ### Context-Freeness of `D` and `Dc` -/

/-- Standard 2-rule context-free grammar for the Dyck language `D`: `S → ε | a S b S`. -/
private abbrev dyckCFG : ContextFreeGrammar Alpha2 where
  NT := Unit
  initial := ()
  rules := {⟨(), []⟩, ⟨(), [.terminal .a, .nonterminal (), .terminal .b, .nonterminal ()]⟩}

private lemma append_dyck_wrap {w₁ w₂ : List Alpha2} (h₁ : w₁ ∈ dyckLang) (h₂ : w₂ ∈ dyckLang) :
    .a :: w₁ ++ .b :: w₂ ∈ dyckLang := by
  rw [mem_dyckLang_iff] at h₁ h₂ ⊢
  have hba : (Alpha2.a == Alpha2.b) = false := by decide
  have hab : (Alpha2.b == Alpha2.a) = false := by decide
  constructor
  · simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte, hba, hab,
      Bool.false_eq_true, add_zero, h₁.1, h₂.1]
    omega
  · intro u hu
    rcases hu with ⟨r, hr⟩
    cases u with
    | nil => simp
    | cons d ds =>
      simp only [List.cons_append, List.cons.injEq] at hr
      rcases hr with ⟨rfl, hr'⟩
      by_cases hlen : ds.length ≤ w₁.length
      · have hpref : ds <+: w₁ := by
          have ht := congr_arg (List.take ds.length) hr'
          rw [List.take_left, List.take_append_of_le_length hlen] at ht
          exact ht ▸ List.take_prefix ds.length w₁
        have h1 := h₁.2 ds hpref
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hba, Bool.false_eq_true,
          add_zero]
        omega
      · have hge : w₁.length + 1 ≤ ds.length := by omega
        have hds : ds = w₁ ++ .b :: w₂.take (ds.length - w₁.length - 1) := by
          have ht := congr_arg (List.take ds.length) hr'
          rw [List.take_left, List.take_append, List.take_of_length_le (by omega)] at ht
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ds.length - w₁.length ≠ 0)
          rw [hk, List.take_succ_cons] at ht
          have hk' : k = ds.length - w₁.length - 1 := by omega
          rwa [hk'] at ht
        have h2 := h₂.2 (w₂.take (ds.length - w₁.length - 1)) (List.take_prefix _ w₂)
        rw [hds]
        simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte,
          hba, hab, Bool.false_eq_true, add_zero]
        omega

private lemma dyckLang_split_nonempty {w : List Alpha2} (hw : w ∈ dyckLang) (hne : w ≠ []) :
    ∃ w₁ w₂ : List Alpha2, w₁ ∈ dyckLang ∧ w₂ ∈ dyckLang ∧ w = .a :: w₁ ++ .b :: w₂ := by
  classical
  rw [mem_dyckLang_iff] at hw
  have hP : ∃ k, 1 ≤ k ∧ k ≤ w.length ∧ (w.take k).count .a = (w.take k).count .b :=
    ⟨w.length, List.length_pos_iff.mpr hne, le_rfl, by simpa using hw.1⟩
  let k := Nat.find hP
  have hk_spec := Nat.find_spec hP
  have hk1 : 1 ≤ k := hk_spec.1
  have hkw : k ≤ w.length := hk_spec.2.1
  have hk_eq : (w.take k).count .a = (w.take k).count .b := hk_spec.2.2
  have hhead : w[0]'(by omega) = .a := by
    cases w with
    | nil => exact (hne rfl).elim
    | cons d ds =>
      cases d with
      | a => rfl
      | b =>
        have h1 := hw.2 [.b] ⟨ds, rfl⟩
        simp at h1
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq1 : k = 1 := by omega
    rw [hk_eq1] at hk_eq
    cases w with
    | nil => exact (hne rfl).elim
    | cons d ds =>
      have hd : d = .a := hhead
      subst hd
      simp at hk_eq
  have hlast : w[k - 1]'(by omega) = .b := by
    have htake : w.take k = w.take (k - 1) ++ [w[k - 1]'(by omega)] := by
      have h1 : (k - 1) + 1 = k := by omega
      conv_lhs => rw [← h1, List.take_succ_eq_append_getElem (by omega)]
    have hprev_lt : (w.take (k - 1)).count .b < (w.take (k - 1)).count .a := by
      have hle := hw.2 (w.take (k - 1)) (List.take_prefix _ w)
      have hne_eq : (w.take (k - 1)).count .a ≠ (w.take (k - 1)).count .b := by
        intro heq
        have hmin := Nat.find_min hP (by omega : k - 1 < k)
        exact hmin ⟨by omega, by omega, heq⟩
      omega
    cases hd : w[k - 1]'(by omega) with
    | b => rfl
    | a =>
      rw [htake, hd] at hk_eq
      simp [List.count_append] at hk_eq
      omega
  let w₁ := (w.drop 1).take (k - 2)
  let w₂ := w.drop k
  have hdecomp : w = .a :: w₁ ++ .b :: w₂ := by
    have h1 : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    have h2 : w.take k = w.take (k - 1) ++ [.b] := by
      have hkm : (k - 1) + 1 = k := by omega
      conv_lhs => rw [← hkm, List.take_succ_eq_append_getElem (by omega)]
      rw [hlast]
    have h3 : w.take (k - 1) = .a :: w₁ := by
      cases w with
      | nil => exact (hne rfl).elim
      | cons d ds =>
        have hd : d = .a := hhead
        subst hd
        have hkm : k - 1 = (k - 2) + 1 := by omega
        simp [w₁, hkm, List.take_succ_cons]
    rw [h1, h2, h3]
    simp [w₂, List.append_assoc]
  have hba : (Alpha2.a == Alpha2.b) = false := by decide
  have hab : (Alpha2.b == Alpha2.a) = false := by decide
  have hw1_dyck : w₁ ∈ dyckLang := by
    rw [mem_dyckLang_iff]
    have htk : w.take k = .a :: w₁ ++ [.b] := by
      have h1 : (w.take k).length = k := List.length_take_of_le hkw
      have h2 := congr_arg (List.take k) hdecomp
      have hlen1 : (Alpha2.a :: w₁ ++ [Alpha2.b]).length = k := by
        simp only [w₁, List.length_append, List.length_cons, List.length_take, List.length_drop,
          List.length_nil]
        omega
      rw [show Alpha2.a :: w₁ ++ Alpha2.b :: w₂ = (Alpha2.a :: w₁ ++ [Alpha2.b]) ++ w₂ by
          simp [List.append_assoc],
        ← hlen1, List.take_left, hlen1] at h2
      exact h2
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [htk] at hk_eq
      simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte,
        hba, hab, Bool.false_eq_true, add_zero] at hk_eq
      omega
    · by_cases hu_all : u.length = w₁.length
      · have hu_eq : u = w₁ := by
          rcases hu with ⟨r, hr⟩
          have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by
            have := congr_arg List.length hr; simp at this; omega)
          simpa [hr0] using hr
        rw [hu_eq]
        rw [htk] at hk_eq
        simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hba, hab, Bool.false_eq_true, add_zero] at hk_eq
        omega
      · have hult : u.length < w₁.length := by
          rcases hu with ⟨r, hr⟩
          have := congr_arg List.length hr; simp at this; omega
        have hpref_w : .a :: u = w.take (u.length + 1) := by
          rcases hu with ⟨r, hr⟩
          have heq : w = (.a :: u) ++ (r ++ .b :: w₂) := by
            rw [hdecomp, ← hr]; simp [List.append_assoc]
          have ht := congr_arg (List.take (u.length + 1)) heq
          have hlen_au : (.a :: u).length = u.length + 1 := rfl
          rw [← hlen_au, List.take_left] at ht
          exact ht.symm
        have hlt_k : u.length + 1 < k := by
          have : w₁.length = k - 2 := by
            simp only [w₁, List.length_take, List.length_drop]; omega
          omega
        have hle := hw.2 (w.take (u.length + 1)) (List.take_prefix _ w)
        have hne_eq : (w.take (u.length + 1)).count .a ≠ (w.take (u.length + 1)).count .b := by
          intro heq
          exact Nat.find_min hP hlt_k ⟨by omega, by omega, heq⟩
        rw [← hpref_w] at hle hne_eq
        simp at hle hne_eq
        omega
  have hw2_dyck : w₂ ∈ dyckLang := by
    rw [mem_dyckLang_iff]
    have h1 : w = w.take k ++ w₂ := (List.take_append_drop k w).symm
    refine ⟨?_, fun u hu ↦ ?_⟩
    · have ha := congr_arg (List.count Alpha2.a) h1
      have hb := congr_arg (List.count Alpha2.b) h1
      simp only [List.count_append] at ha hb
      omega
    · have hpref : w.take k ++ u <+: w := by
        rcases hu with ⟨r, hr⟩
        exact ⟨r, by rw [List.append_assoc, hr, ← h1]⟩
      have hle := hw.2 (w.take k ++ u) hpref
      simp only [List.count_append] at hle
      omega
  exact ⟨w₁, w₂, hw1_dyck, hw2_dyck, hdecomp⟩

private lemma dyckCFG_language : dyckCFG.language = dyckLang := by
  ext w
  constructor
  · intro hw
    rcases exists_parseTree_of_mem_language hw with ⟨t, rfl⟩
    suffices ∀ {s : Symbol Alpha2 dyckCFG.NT} (t : ParseTree dyckCFG s),
        ∀ (hnt : s = .nonterminal ()), t.yield ∈ dyckLang from this t rfl
    intro s t
    induction t with
    | leaf _ => intro h; cases h
    | @node A rhs hr ch ih =>
      intro _
      simp only [dyckCFG, Finset.mem_insert, Finset.mem_singleton,
        ContextFreeRule.mk.injEq] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simpa [ParseTree.yield] using nil_mem_dyckLang
      · have h1 := ih 1 rfl
        have h3 := ih 3 rfl
        have h0 : (ch 0).yield = [.a] := by cases ch 0; rfl
        have h2 : (ch 2).yield = [.b] := by cases ch 2; rfl
        have hy : (ParseTree.node hr ch).yield = .a :: (ch 1).yield ++ .b :: (ch 3).yield := by
          simp [ParseTree.yield, List.ofFn_succ, h0, h2]
        rw [hy]
        exact append_dyck_wrap h1 h3
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff]
    suffices ∀ n (w : List Alpha2), w.length = n → w ∈ dyckLang →
        dyckCFG.Derives [.nonterminal ()] (w.map .terminal) from this w.length w rfl hw
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hlen hw
      cases w with
      | nil =>
        have hp : dyckCFG.Produces [.nonterminal ()] [] :=
          ⟨⟨(), []⟩, by simp [dyckCFG], ContextFreeRule.Rewrites.input_output⟩
        exact hp.single
      | cons d ds =>
        rcases dyckLang_split_nonempty hw (by simp) with ⟨w₁, w₂, hw₁, hw₂, heq⟩
        have hlen1 : w₁.length < n := by
          have := congr_arg List.length heq
          simp only [List.length_cons, List.length_append] at this hlen
          omega
        have hlen2 : w₂.length < n := by
          have := congr_arg List.length heq
          simp only [List.length_cons, List.length_append] at this hlen
          omega
        have hd1 := ih w₁.length hlen1 w₁ rfl hw₁
        have hd2 := ih w₂.length hlen2 w₂ rfl hw₂
        have hp : dyckCFG.Produces [.nonterminal ()]
            [.terminal .a, .nonterminal (), .terminal .b, .nonterminal ()] :=
          ⟨⟨(), [.terminal .a, .nonterminal (), .terminal .b, .nonterminal ()]⟩,
            by simp [dyckCFG], ContextFreeRule.Rewrites.input_output⟩
        have hstep : dyckCFG.Derives
            [.terminal .a, .nonterminal (), .terminal .b, .nonterminal ()]
            ((.a :: w₁ ++ .b :: w₂).map .terminal) := by
          have h1 : dyckCFG.Derives [.terminal .a] [.terminal .a] := .refl _
          have h2 : dyckCFG.Derives [.terminal .b] [.terminal .b] := .refl _
          have hcomb := (h1.append hd1).append (h2.append hd2)
          simpa [List.map_append, List.append_assoc] using hcomb
        rw [heq]
        exact hp.trans_derives hstep

/-- The Dyck language `D` is context-free. -/
theorem isContextFree_dyckLang : dyckLang.IsContextFree :=
  ⟨dyckCFG, dyckCFG_language⟩

/-- Context-free grammar for `Dc`: `S₀ → S₁ c`, `S₁ → ε | a S₁ b S₁`. -/
private abbrev dyckCCFG : ContextFreeGrammar Alpha3 where
  NT := Fin 2
  initial := 0
  rules := {
    ⟨0, [.nonterminal 1, .terminal .c]⟩,
    ⟨1, []⟩,
    ⟨1, [.terminal .a, .nonterminal 1, .terminal .b, .nonterminal 1]⟩
  }

/-- `Dc` is context-free (`main.tex:349`). -/
theorem isContextFree_dyckC : dyckC.IsContextFree := by
  refine ⟨dyckCCFG, ?_⟩
  have h1_iff : ∀ u : List Alpha3,
      dyckCCFG.Derives [.nonterminal 1] (u.map .terminal) ↔ u ∈ dyckLang3 := by
    intro u
    constructor
    · intro h
      rcases exists_forest_of_derives h with ⟨ts, hflat⟩
      have ht_y : (ts ⟨0, by simp⟩).yield = u := by simpa [List.ofFn_succ] using hflat
      rw [← ht_y]
      suffices ∀ {s : Symbol Alpha3 dyckCCFG.NT} (t : ParseTree dyckCCFG s),
          s = .nonterminal 1 → t.yield ∈ dyckLang3 from this (ts ⟨0, by simp⟩) rfl
      intro s t
      induction t with
      | leaf _ => intro hs; cases hs
      | @node A rhs hr ch ih =>
        intro hs
        have hA : A = 1 := by cases hs; rfl
        subst hA
        simp only [dyckCCFG, Finset.mem_insert, Finset.mem_singleton,
          ContextFreeRule.mk.injEq] at hr
        rcases hr with ⟨h01, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact absurd h01 (by decide)
        · rw [mem_dyckLang3_iff]
          exact ⟨[], nil_mem_dyckLang, by simp [ParseTree.yield]⟩
        · have h1 := ih 1 rfl
          have h3 := ih 3 rfl
          rw [mem_dyckLang3_iff] at h1 h3 ⊢
          rcases h1 with ⟨w₁, hw₁, hm1⟩
          rcases h3 with ⟨w₂, hw₂, hm2⟩
          have h0 : (ch 0).yield = [.a] := by cases ch 0; rfl
          have h2 : (ch 2).yield = [.b] := by cases ch 2; rfl
          have hto_a : Alpha2.toAlpha3 .a = .a := rfl
          have hto_b : Alpha2.toAlpha3 .b = .b := rfl
          refine ⟨.a :: w₁ ++ .b :: w₂, append_dyck_wrap hw₁ hw₂, ?_⟩
          simp [ParseTree.yield, List.ofFn_succ, h0, h2, hm1, hm2, hto_a, hto_b]
    · intro hu
      rw [mem_dyckLang3_iff] at hu
      rcases hu with ⟨w, hw, rfl⟩
      suffices ∀ n (w : List Alpha2), w.length = n → w ∈ dyckLang →
          dyckCCFG.Derives [.nonterminal 1] ((w.map Alpha2.toAlpha3).map .terminal) from
        this w.length w rfl hw
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hlen hw
        cases w with
        | nil =>
          have hp : dyckCCFG.Produces [.nonterminal 1] [] :=
            ⟨⟨1, []⟩, by simp [dyckCCFG], ContextFreeRule.Rewrites.input_output⟩
          exact hp.single
        | cons d ds =>
          rcases dyckLang_split_nonempty hw (by simp) with ⟨w₁, w₂, hw₁, hw₂, heq⟩
          have hlen1 : w₁.length < n := by
            have := congr_arg List.length heq
            simp only [List.length_cons, List.length_append] at this hlen
            omega
          have hlen2 : w₂.length < n := by
            have := congr_arg List.length heq
            simp only [List.length_cons, List.length_append] at this hlen
            omega
          have hd1 := ih w₁.length hlen1 w₁ rfl hw₁
          have hd2 := ih w₂.length hlen2 w₂ rfl hw₂
          have hp : dyckCCFG.Produces [.nonterminal 1]
              [.terminal .a, .nonterminal 1, .terminal .b, .nonterminal 1] :=
            ⟨⟨1, [.terminal .a, .nonterminal 1, .terminal .b, .nonterminal 1]⟩,
              by simp [dyckCCFG], ContextFreeRule.Rewrites.input_output⟩
          have hcomb := ((ContextFreeGrammar.Derives.refl [.terminal .a]).append hd1).append
            ((ContextFreeGrammar.Derives.refl [.terminal .b]).append hd2)
          have hto_a : Alpha2.toAlpha3 .a = .a := rfl
          have hto_b : Alpha2.toAlpha3 .b = .b := rfl
          rw [heq]
          exact hp.trans_derives
            (by simpa [hto_a, hto_b, List.map_append, List.append_assoc] using hcomb)
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_dyckC_iff]
  change dyckCCFG.Derives [.nonterminal 0] (w.map .terminal) ↔ _
  rw [ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (heq | ⟨r, hr, hin, hder⟩)
    · cases w with
      | nil => simp at heq
      | cons d ds => simp at heq
    · simp only [dyckCCFG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · rw [show ([.nonterminal 1, .terminal .c] : List (Symbol Alpha3 (Fin 2))) =
            [.nonterminal 1] ++ [.terminal .c] from rfl,
          ContextFreeGrammar.derives_append_iff] at hder
        rcases hder with ⟨x, y, hx, hy, hxy⟩
        have hy' : y = [.terminal .c] := by
          have := (ContextFreeGrammar.derives_map_terminal_iff (g := dyckCCFG) (w := [.c])).mp
            (by simpa using hy)
          simpa using this
        subst hy'
        cases hw_rev : w with
        | nil => rw [hw_rev] at hxy; simp at hxy
        | cons _ _ =>
          obtain ⟨u, d, hu⟩ := exists_append_singleton_of_ne_nil (by simp [hw_rev] : w ≠ [])
          rw [hu, List.map_append, List.map_singleton] at hxy
          have hpair := List.append_inj_right' hxy rfl
          have hd : d = .c := by simpa using hpair
          have hx_eq : x = u.map .terminal := (List.append_inj_left' hxy rfl).symm
          subst hd hx_eq
          have hu3 : u ∈ dyckLang3 := (h1_iff u).mp hx
          rw [mem_dyckLang3_iff] at hu3
          rcases hu3 with ⟨v, hv, rfl⟩
          exact ⟨v, hv, by rwa [← hw_rev]⟩
      · exact absurd hin (by decide)
      · exact absurd hin (by decide)
  · rintro ⟨u, hu, rfl⟩
    right
    refine ⟨⟨0, [.nonterminal 1, .terminal .c]⟩, by simp [dyckCCFG], rfl, ?_⟩
    have h1 := (h1_iff (u.map Alpha2.toAlpha3)).mpr (mem_dyckLang3_iff.mpr ⟨u, hu, rfl⟩)
    have h2 : dyckCCFG.Derives [.terminal .c] [.terminal .c] := .refl _
    simpa [List.map_append] using h1.append h2

/-! ### Lemma `cfrowj` (`main.tex:337-339`) and Proposition `cfgrl` (`main.tex:345-351`) -/

/-- **Lemma `cfrowj` (`main.tex:337-339`)**: The language classes `CF` and `ROWJ` are
incomparable. -/
theorem cf_rowj_incomparable :
    (∃ L : Language Alpha2, L.IsContextFree ∧ ¬ IsROWJ L) ∧
    (∃ L : Language Alpha3, IsROWJ L ∧ ¬ L.IsContextFree) := by
  refine ⟨⟨dyckLang.reverse, isContextFree_dyckLang.reverse, ?_⟩,
    ⟨equalABC, isROWJ_equalABC, not_isContextFree_equalABC⟩⟩
  intro hrowj
  exact not_isLOWJ_dyckLang (by simpa using (isROWJ_iff_reverse_isLOWJ _).mp hrowj)

/-- Left counterpart of Lemma `cfrowj` (Figure `chlang`): `CF` and `LOWJ` are incomparable. -/
theorem cf_lowj_incomparable :
    (∃ L : Language Alpha2, L.IsContextFree ∧ ¬ IsLOWJ L) ∧
    (∃ L : Language Alpha3, IsLOWJ L ∧ ¬ L.IsContextFree) := by
  refine ⟨⟨dyckLang, isContextFree_dyckLang, not_isLOWJ_dyckLang⟩,
    ⟨equalABC.reverse, (isROWJ_iff_reverse_isLOWJ _).mp (by simpa using isROWJ_equalABC), ?_⟩⟩
  intro hcf
  exact not_isContextFree_equalABC (by simpa using hcf.reverse)

/-- **Proposition `cfgrl` (`main.tex:345-351`)**: The language classes `CF` and `GRLOWJ` are
incomparable. -/
theorem cf_grlowj_incomparable :
    (∃ L : Language Alpha3, L.IsContextFree ∧ ¬ IsGRLOWJ L) ∧
    (∃ L : Language Alpha3, IsGRLOWJ L ∧ ¬ L.IsContextFree) :=
  ⟨⟨dyckC, isContextFree_dyckC, not_isGRLOWJ_dyckC⟩,
   ⟨equalABC, isROWJ_equalABC.isGRLOWJ, not_isContextFree_equalABC⟩⟩

/-- Left counterpart of Proposition `cfgrl` (`main.tex:329`): `CF` and `GLLOWJ` are
incomparable. -/
theorem cf_gllowj_incomparable :
    (∃ L : Language Alpha3, L.IsContextFree ∧ ¬ IsGLLOWJ L) ∧
    (∃ L : Language Alpha3, IsGLLOWJ L ∧ ¬ L.IsContextFree) := by
  refine ⟨⟨dyckC.reverse, isContextFree_dyckC.reverse, ?_⟩,
    ⟨equalABC.reverse, ((isROWJ_iff_reverse_isLOWJ _).mp (by simpa using isROWJ_equalABC)).isGLLOWJ,
      ?_⟩⟩
  · intro h
    exact not_isGRLOWJ_dyckC (by simpa using (isGLLOWJ_iff_reverse_isGRLOWJ _).mp h)
  · intro hcf
    exact not_isContextFree_equalABC (by simpa using hcf.reverse)

end Papers.arxiv_2106_02937
