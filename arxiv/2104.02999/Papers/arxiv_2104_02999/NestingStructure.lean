module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Amram, Amir Rubin, Gera Weiss, "A Cycle
   Joining Construction of the Prefer-Max De Bruijn Sequence", arXiv:2104.02999 (v1),
   https://arxiv.org/abs/2104.02999. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02999.InfiniteCycleJoining

/-!
# Nesting Structure of the Cycle-Joining Construction

This module formalizes Section 3.3 (``) of Amram, Rubin, and Weiss
(`arXiv:2104.02999v1`), establishing the parenthesis property of cycles in `D(n, k)`, the
embedding hierarchy (`IsCycleEmbedded`, `IsImmediatelyEmbedded`, `IsTEmbedded`), and the key-word
and suffix characterizations for adjacent and embedded cycles.

## Main declarations

- `Papers.arxiv_2104_02999.parenthesis_property`:
  Corollary (``): for `m < r`, either `last(C_m) < first(C_r)` or
  `first(C_m) < first(C_r) ≤ last(C_r) < last(C_m)`.
- `Papers.arxiv_2104_02999.IsCycleEmbedded`,
  `Papers.arxiv_2104_02999.IsImmediatelyEmbedded`,
  `Papers.arxiv_2104_02999.IsTEmbedded`:
  cycle embedding, immediate embedding, and `t`-embedding relations.
- `Papers.arxiv_2104_02999.keyAt_of_listSucc_last_first`:
  Lemma (``): if `first(C_r)` immediately follows `last(C_m)`
  and `key_m = 0^l (σ + 1) w`, then `σ + 2 < k` and `key_r = 0^l (σ + 2) w`.
- `Papers.arxiv_2104_02999.keyAt_and_suffix_of_immediatelyEmbedded`:
  Lemma (``): key-word and post-`last(C_r)` suffix forms when `C_r` is
  immediately embedded in `C_m`.
- `Papers.arxiv_2104_02999.keyAt_of_isTEmbedded`:
  Corollary (``): if `C_r` is `t`-embedded in `C_m`, then
  `key_m` replaces the minimal `t`-nonzero prefix of `key_r` with zeros.

## Source correspondence

Corresponds to Section 3.3 (``, ``,
``, ``,
``) of `Cycle-joining.tex`
(`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Cycle Endpoints, Stage Nesting, and Predecessor Injectivity -/

section StageAndCycleOrder

private lemma keyAt_ne_allZero_of_pos {n k r : ℕ} [NeZero k] (hr0 : 0 < r)
    (hr : r < keyWordCount n k) : keyAt n k r hr ≠ allZeroVertex (Fin k) n := by
  intro heq
  have h0 : keyAt n k r hr = keyAt n k 0 (keyWordCount_pos n k NeZero.one_le) := by
    rw [keyAt_zero_allZeroVertex]; exact heq
  have hidx := (keyAt_eq_iff hr (keyWordCount_pos n k NeZero.one_le)).mp h0
  omega

private lemma ne_allZero_of_val_eq_zero_succ {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w) :
    u ≠ allZeroVertex (Fin k) n := by
  intro h0
  have hmem : (⟨σ.1 + 1, hσ⟩ : Fin k) ∈ u.val := by simp [hu]
  rw [h0, val_allZeroVertex] at hmem
  have hval := congrArg Fin.val (List.eq_of_mem_replicate hmem)
  simp at hval

/-- `first(C_m)` belongs to `C_m`. -/
lemma firstOfKey_mem_cycleAt {n k m : ℕ} [NeZero k] (hn : 1 ≤ n) (hm : m < keyWordCount n k) :
    firstOfKey (keyAt n k m hm) ∈ cycleAt n k m hm := by
  rw [cycleAt_def, mem_cycleOfKey_iff hn]
  exact isRotation_firstOfKey _

/-- `last(C_m)` belongs to `C_m`. -/
lemma lastOfKey_mem_cycleAt {n k m : ℕ} [NeZero k] (hn : 1 ≤ n) (hm : m < keyWordCount n k) :
    lastOfKey (keyAt n k m hm) ∈ cycleAt n k m hm := by
  rw [cycleAt_def, mem_cycleOfKey_iff hn]
  exact isRotation_lastOfKey _

private lemma cycleAt_head_eq_firstOfKey {n k m : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hm : m < keyWordCount n k) (hne : cycleAt n k m hm ≠ []) :
    (cycleAt n k m hm).head hne = firstOfKey (keyAt n k m hm) := by
  have hopt : (cycleAt n k m hm).head? = some (firstOfKey (keyAt n k m hm)) := by
    rw [cycleAt_def]; exact head?_cycleOfKey hn _
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hopt
  exact hopt

private lemma cycleAt_getLast_eq_lastOfKey {n k m : ℕ} [NeZero k]
    (hm : m < keyWordCount n k) (hne : cycleAt n k m hm ≠ []) :
    (cycleAt n k m hm).getLast hne = lastOfKey (keyAt n k m hm) := by
  have hne' : cycleOfKey (keyAt n k m hm) ≠ [] := by
    rw [← cycleAt_def]
    exact hne
  simpa only [cycleAt_def] using getLast_cycleOfKey (keyAt n k m hm) hne'

/-- Intra-cycle weak precedence `listLe` in `C_m` persists in every later stage `D_s` (`m ≤ s`). -/
lemma listLe_cycleJoiningStage_of_listLe_cycleAt {n k s m : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hm : m < keyWordCount n k) (hms : m ≤ s) (hs : s < keyWordCount n k)
    {u v : DeBruijnVertex (Fin k) n} (huv : listLe (cycleAt n k m hm) u v) :
    listLe (cycleJoiningStage n k hn NeZero.one_le s hs) u v := by
  rcases huv with hlt | rfl
  · refine Or.inl ?_
    rcases m with _ | m'
    · rcases hlt with ⟨i, j, hi, hj, _⟩
      rw [cycleAt_def, keyAt_zero_allZeroVertex, cycleOfKey_allZeroVertex k n hn,
        List.length_singleton] at hi hj
      omega
    · have hnd_m' := cycleJoiningStage_nodup n k hn NeZero.one_le m' (Nat.lt_of_succ_lt hm)
      have hpred := predOfKey_mem_cycleJoiningStage n k hn m' hm
      rw [cycleJoiningStage_def] at hnd_m' hpred ⊢
      refine listLt_cycleJoiningAux_mono (m' + 1) s hms ?_
      rw [cycleJoiningAux_succ_of_lt hm]
      obtain ⟨p, t, hsplit⟩ := List.append_of_mem hpred
      rw [insertAfter_eq_of_eq_append hnd_m' hsplit]
      rcases hlt with ⟨i, j, hi, hj, rfl, rfl, hij⟩
      refine ⟨p.length + 1 + i, p.length + 1 + j, by simp; omega, by simp; omega, ?_, ?_,
        by omega⟩
      · rw [List.getElem_append_right (by omega)]
        simp only [show p.length + 1 + i - p.length = i + 1 by omega, List.getElem_cons_succ]
        exact List.getElem_append_left hi
      · rw [List.getElem_append_right (by omega)]
        simp only [show p.length + 1 + j - p.length = j + 1 by omega, List.getElem_cons_succ]
        exact List.getElem_append_left hj
  · exact Or.inr rfl

/-- Within cycle `C_m`, `first(C_m)` weakly precedes every element `u ∈ C_m`. -/
lemma listLe_cycleAt_firstOfKey {n k m : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hm : m < keyWordCount n k) {u : DeBruijnVertex (Fin k) n} (hu : u ∈ cycleAt n k m hm) :
    listLe (cycleAt n k m hm) (firstOfKey (keyAt n k m hm)) u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hne : cycleAt n k m hm ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h0 : (cycleAt n k m hm)[0]'(by omega) = firstOfKey (keyAt n k m hm) := by
    rw [← List.head_eq_getElem hne]; exact cycleAt_head_eq_firstOfKey hn hm hne
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact Or.inr h0.symm
  · exact Or.inl ⟨0, i, by omega, hi, h0, rfl, hipos⟩

/-- Within cycle `C_m`, every element `u ∈ C_m` weakly precedes `last(C_m)`. -/
lemma listLe_cycleAt_lastOfKey {n k m : ℕ} [NeZero k]
    (hm : m < keyWordCount n k) {u : DeBruijnVertex (Fin k) n} (hu : u ∈ cycleAt n k m hm) :
    listLe (cycleAt n k m hm) u (lastOfKey (keyAt n k m hm)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hne : cycleAt n k m hm ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : (cycleAt n k m hm)[(cycleAt n k m hm).length - 1]'(by omega) =
      lastOfKey (keyAt n k m hm) := by
    rw [← List.getLast_eq_getElem hne]; exact cycleAt_getLast_eq_lastOfKey hm hne
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
  · exact Or.inr (by rw [← hlast]; congr 1)
  · exact Or.inl ⟨i, (cycleAt n k m hm).length - 1, hi, by omega, rfl, hlast, hlt⟩

/-- In `D(n, k)`, `first(C_m)` weakly precedes every element `u ∈ C_m`. -/
lemma listLe_cycleJoiningSeq_firstOfKey {n k m : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hm : m < keyWordCount n k) {u : DeBruijnVertex (Fin k) n} (hu : u ∈ cycleAt n k m hm) :
    listLe (cycleJoiningSeq n k hn NeZero.one_le) (firstOfKey (keyAt n k m hm)) u := by
  rw [cycleJoiningSeq_def]
  exact listLe_cycleJoiningStage_of_listLe_cycleAt hn hm (Nat.le_sub_one_of_lt hm)
    (Nat.sub_lt (keyWordCount_pos n k NeZero.one_le) Nat.one_pos)
    (listLe_cycleAt_firstOfKey hn hm hu)

/-- In `D(n, k)`, every element `u ∈ C_m` weakly precedes `last(C_m)`. -/
lemma listLe_cycleJoiningSeq_lastOfKey {n k m : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hm : m < keyWordCount n k) {u : DeBruijnVertex (Fin k) n} (hu : u ∈ cycleAt n k m hm) :
    listLe (cycleJoiningSeq n k hn NeZero.one_le) u (lastOfKey (keyAt n k m hm)) := by
  rw [cycleJoiningSeq_def]
  exact listLe_cycleJoiningStage_of_listLe_cycleAt hn hm (Nat.le_sub_one_of_lt hm)
    (Nat.sub_lt (keyWordCount_pos n k NeZero.one_le) Nat.one_pos)
    (listLe_cycleAt_lastOfKey hm hu)

/-- For every cycle `C_m`, `first(C_m) ≤ last(C_m)` in `D(n, k)`. -/
lemma firstOfKey_le_lastOfKey {n k m : ℕ} [NeZero k] (hn : 1 ≤ n) (hm : m < keyWordCount n k) :
    listLe (cycleJoiningSeq n k hn NeZero.one_le)
      (firstOfKey (keyAt n k m hm)) (lastOfKey (keyAt n k m hm)) :=
  listLe_cycleJoiningSeq_firstOfKey hn hm (lastOfKey_mem_cycleAt hn hm)

private lemma not_lt_of_eq_append_replicate_zero {k : ℕ} [NeZero k]
    {w₁ w₂ : List (Fin k)} {l₁ l₂ : ℕ} (hlt : l₁ < l₂)
    (heq : w₁ ++ List.replicate l₁ 0 = w₂ ++ List.replicate l₂ 0)
    (hw₁ : w₁ = [] ∨ ∃ h : w₁ ≠ [], w₁.getLast h ≠ 0) : False := by
  have hrep : List.replicate l₂ (0 : Fin k) =
      List.replicate (l₂ - l₁) 0 ++ List.replicate l₁ 0 := by
    rw [← List.replicate_add, Nat.sub_add_cancel hlt.le]
  rw [hrep, ← List.append_assoc] at heq
  have h1 := List.append_cancel_right heq
  have hne1 : w₁ ≠ [] := by
    intro h0
    have hlen := congrArg List.length h1
    simp only [h0, List.length_nil, List.length_append, List.length_replicate] at hlen
    omega
  have hnz := hw₁.resolve_left hne1
  have hrep_ne : List.replicate (l₂ - l₁) (0 : Fin k) ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_replicate, List.length_nil] at hlen
    omega
  have hgl : w₁.getLast hne1 = (List.replicate (l₂ - l₁) (0 : Fin k)).getLast hrep_ne := by
    simp_rw [h1]
    exact List.getLast_append_of_ne_nil _ hrep_ne
  exact hnz.2 (hgl.trans (List.eq_of_mem_replicate (List.getLast_mem hrep_ne)))

private lemma eq_append_replicate_zero_of_getLast_ne_zero {k : ℕ} [NeZero k]
    {w₁ w₂ : List (Fin k)} {l₁ l₂ : ℕ}
    (heq : w₁ ++ List.replicate l₁ 0 = w₂ ++ List.replicate l₂ 0)
    (hw₁ : w₁ = [] ∨ ∃ h : w₁ ≠ [], w₁.getLast h ≠ 0)
    (hw₂ : w₂ = [] ∨ ∃ h : w₂ ≠ [], w₂.getLast h ≠ 0) :
    w₁ = w₂ ∧ l₁ = l₂ := by
  have hl : l₁ = l₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_eq_append_replicate_zero hlt heq hw₁
    · exact not_lt_of_eq_append_replicate_zero hgt heq.symm hw₂
  subst hl
  exact ⟨List.append_cancel_right heq, rfl⟩

private lemma tail_eq_or_getLast_ne_zero_of_keyWord {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hu_key : IsKeyWord u) (hu_ne : u ≠ allZeroVertex (Fin k) n)
    {a : Fin k} {w : List (Fin k)} (hu_eq : u.val = List.replicate l 0 ++ a :: w) :
    w = [] ∨ ∃ h : w ≠ [], w.getLast h ≠ 0 := by
  by_cases hw : w = []
  · exact Or.inl hw
  · refine Or.inr ⟨hw, ?_⟩
    have hune : u.val ≠ [] := fun h0 ↦ by simp [h0] at hu_eq
    have hnz := getLast_ne_zero_of_isKeyWord hu_key hu_ne hune
    have hgl : u.val.getLast hune = w.getLast hw := by
      have hassoc : u.val = (List.replicate l 0 ++ [a]) ++ w := by
        rw [hu_eq, List.append_assoc, List.singleton_append]
      simp_rw [hassoc]
      exact List.getLast_append_of_ne_nil _ hw
    rwa [← hgl]

private lemma predOfKey_inj_on_keyWord {n k : ℕ} [NeZero k]
    {u₁ u₂ : DeBruijnVertex (Fin k) n} (hk₁ : IsKeyWord u₁) (hk₂ : IsKeyWord u₂)
    (hne₁ : u₁ ≠ allZeroVertex (Fin k) n) (hne₂ : u₂ ≠ allZeroVertex (Fin k) n)
    (hpred : predOfKey u₁ = predOfKey u₂) : u₁ = u₂ := by
  obtain ⟨σ₁, hσ₁, w₁, _, hu₁⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hne₁
  obtain ⟨σ₂, hσ₂, w₂, _, hu₂⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hne₂
  have hp₁ := predOfKey_eq_of_eq_replicate_zero_cons hu₁
  have hp₂ := predOfKey_eq_of_eq_replicate_zero_cons hu₂
  have hval := congrArg DeBruijnVertex.val hpred
  rw [hp₁, hp₂, List.cons_append, List.cons_append, List.cons.injEq] at hval
  have hσ_eq : σ₁ = σ₂ := hval.1
  have htail := eq_append_replicate_zero_of_getLast_ne_zero hval.2
    (tail_eq_or_getLast_ne_zero_of_keyWord hk₁ hne₁ hu₁)
    (tail_eq_or_getLast_ne_zero_of_keyWord hk₂ hne₂ hu₂)
  ext1
  rw [hu₁, hu₂, htail.1, htail.2]
  simp [hσ_eq]

/-- For every nonzero key-word index `0 < r < c(n, k)`, `first(C_r)` immediately follows
`predOfKey key_r` in `D(n, k)`. -/
theorem listSucc_cycleJoiningSeq_predOfKey_firstOfKey (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {r : ℕ} (hr0 : 0 < r) (hr : r < keyWordCount n k) :
    listSucc (cycleJoiningSeq n k hn NeZero.one_le)
      (predOfKey (keyAt n k r hr)) (firstOfKey (keyAt n k r hr)) := by
  have hk : 1 ≤ k := NeZero.one_le
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  have hr'_lt : r' < keyWordCount n k := Nat.lt_of_succ_lt hr
  have hstage : ∀ s (hs : s < keyWordCount n k), r' + 1 ≤ s →
      listSucc (cycleJoiningStage n k hn hk s hs)
        (predOfKey (keyAt n k (r' + 1) hr)) (firstOfKey (keyAt n k (r' + 1) hr)) := by
    intro s hs hrs
    induction s with
    | zero => omega
    | succ s ih =>
      rcases eq_or_lt_of_le hrs with heq | hlt
      · obtain rfl : s = r' := by omega
        have hnd := cycleJoiningStage_nodup n k hn hk s hr'_lt
        have hmem := predOfKey_mem_cycleJoiningStage n k hn s hr
        have hne : cycleAt n k (s + 1) hr ≠ [] := by
          rw [cycleAt_def]; exact cycleOfKey_ne_nil hn _
        rw [cycleJoiningStage_def] at hnd hmem ⊢
        rw [cycleJoiningAux_succ_of_lt hr]
        simpa [cycleAt_head_eq_firstOfKey hn hr hne] using
          listSucc_insertAfter_self hnd hmem hne
      · have hs_lt : s < keyWordCount n k := Nat.lt_of_succ_lt hs
        have hprev := ih hs_lt (Nat.lt_succ_iff.mp hlt)
        have hnd := cycleJoiningStage_nodup n k hn hk s hs_lt
        have hne_pred : predOfKey (keyAt n k (r' + 1) hr) ≠
            predOfKey (keyAt n k (s + 1) hs) := by
          intro heq
          have hkey_eq := predOfKey_inj_on_keyWord
            (isKeyWord_keyAt n k (r' + 1) hr) (isKeyWord_keyAt n k (s + 1) hs)
            (keyAt_ne_allZero_of_pos (Nat.succ_pos r') hr)
            (keyAt_ne_allZero_of_pos (Nat.succ_pos s) hs) heq
          have hidx := (keyAt_eq_iff hr hs).mp hkey_eq
          omega
        rw [cycleJoiningStage_def] at hnd hprev ⊢
        rw [cycleJoiningAux_succ_of_lt hs]
        exact listSucc_insertAfter_of_ne hnd hprev hne_pred
  rw [cycleJoiningSeq_def]
  exact hstage (keyWordCount n k - 1)
    (Nat.sub_lt (keyWordCount_pos n k hk) Nat.one_pos) (Nat.le_sub_one_of_lt hr)

/-- No element `v` of an earlier cycle `C_p` (`p < m`) can lie between `first(C_m)` and
`last(C_m)` in `D(n, k)`. -/
lemma lt_first_or_last_lt_of_lt (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {p m : ℕ} (hpm : p < m) (hp : p < keyWordCount n k) (hm : m < keyWordCount n k)
    {v : DeBruijnVertex (Fin k) n} (hv : v ∈ cycleAt n k p hp) :
    listLt (cycleJoiningSeq n k hn NeZero.one_le) v (firstOfKey (keyAt n k m hm)) ∨
      listLt (cycleJoiningSeq n k hn NeZero.one_le) (lastOfKey (keyAt n k m hm)) v := by
  have hk : 1 ≤ k := NeZero.one_le
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm'_lt : m' < keyWordCount n k := Nat.lt_of_succ_lt hm
  have hnd := cycleJoiningStage_nodup n k hn hk m' hm'_lt
  have hpred_mem := predOfKey_mem_cycleJoiningStage n k hn m' hm
  have hv_mem : v ∈ cycleJoiningStage n k hn hk m' hm'_lt :=
    (mem_cycleJoiningStage_iff n k hn m' hm'_lt v).mpr ⟨p, Nat.lt_succ_iff.mp hpm, hp, hv⟩
  have hfirst_mem : firstOfKey (keyAt n k (m' + 1) hm) ∈ cycleAt n k (m' + 1) hm :=
    firstOfKey_mem_cycleAt hn hm
  have hlast_mem : lastOfKey (keyAt n k (m' + 1) hm) ∈ cycleAt n k (m' + 1) hm :=
    lastOfKey_mem_cycleAt hn hm
  rw [cycleJoiningStage_def] at hnd hpred_mem hv_mem
  rcases listLt_trichotomy hv_mem hpred_mem with hlt | heq | hgt
  · refine Or.inl (listLt_cycleJoiningSeq_of_stage hn hk hm ?_)
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hm]
    exact listLt_insertAfter_left_of_mem hnd hpred_mem (Or.inl hlt) hfirst_mem
  · refine Or.inl (listLt_cycleJoiningSeq_of_stage hn hk hm ?_)
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hm]
    exact listLt_insertAfter_left_of_mem hnd hpred_mem (Or.inr heq) hfirst_mem
  · refine Or.inr (listLt_cycleJoiningSeq_of_stage hn hk hm ?_)
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hm]
    exact listLt_insertAfter_right_of_mem hnd hgt hlast_mem

end StageAndCycleOrder

/-! ### Parenthesis Property and Embedding Hierarchy -/

section ParenthesisAndEmbeddings

/-- The parenthesis property: for `m < r < c(n, k)`, either `C_r` lies wholly after `C_m`
(`last(C_m) < first(C_r)`), or `C_r` is embedded inside `C_m`
(`first(C_m) < first(C_r) ≤ last(C_r) < last(C_m)`). -/
theorem parenthesis_property (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {m r : ℕ} (hmr : m < r) (hm : m < keyWordCount n k) (hr : r < keyWordCount n k) :
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    listLt (cycleJoiningSeq n k hn hk)
        (lastOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) ∨
      (listLt (cycleJoiningSeq n k hn hk)
          (firstOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) ∧
        listLe (cycleJoiningSeq n k hn hk)
          (firstOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k r hr)) ∧
        listLt (cycleJoiningSeq n k hn hk)
          (lastOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k m hm))) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hr'_lt : r' < keyWordCount n k := Nat.lt_of_succ_lt hr
  have hnd := cycleJoiningStage_nodup n k hn hk r' hr'_lt
  have hpred_mem := predOfKey_mem_cycleJoiningStage n k hn r' hr
  have hlast_mem : lastOfKey (keyAt n k m hm) ∈ cycleJoiningStage n k hn hk r' hr'_lt :=
    (mem_cycleJoiningStage_iff n k hn r' hr'_lt _).mpr
      ⟨m, Nat.lt_succ_iff.mp hmr, hm, lastOfKey_mem_cycleAt hn hm⟩
  rw [cycleJoiningStage_def] at hnd hpred_mem hlast_mem
  rcases listLt_trichotomy hlast_mem hpred_mem with hlt | heq | hgt
  · refine Or.inl (listLt_cycleJoiningSeq_of_stage hn hk hr ?_)
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hr]
    exact listLt_insertAfter_left_of_mem hnd hpred_mem (Or.inl hlt) (firstOfKey_mem_cycleAt hn hr)
  · refine Or.inl (listLt_cycleJoiningSeq_of_stage hn hk hr ?_)
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hr]
    exact listLt_insertAfter_left_of_mem hnd hpred_mem (Or.inr heq) (firstOfKey_mem_cycleAt hn hr)
  · refine Or.inr ⟨firstOfKey_strictMono n k hn hk hmr hm hr,
      firstOfKey_le_lastOfKey hn hr, listLt_cycleJoiningSeq_of_stage hn hk hr ?_⟩
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hr]
    exact listLt_insertAfter_right_of_mem hnd hgt (lastOfKey_mem_cycleAt hn hr)

/-- Cycle `C_r` is embedded in cycle `C_m` when
`first(C_m) < first(C_r) ≤ last(C_r) < last(C_m)` in `D(n, k)`. -/
def IsCycleEmbedded (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (r m : ℕ)
    (hr : r < keyWordCount n k) (hm : m < keyWordCount n k) : Prop :=
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  listLt (cycleJoiningSeq n k hn hk)
      (firstOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) ∧
    listLe (cycleJoiningSeq n k hn hk)
      (firstOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k r hr)) ∧
    listLt (cycleJoiningSeq n k hn hk)
      (lastOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k m hm))

lemma isCycleEmbedded_def (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (r m : ℕ)
    (hr : r < keyWordCount n k) (hm : m < keyWordCount n k) :
    IsCycleEmbedded n k hn hk r m hr hm =
      (have : NeZero k := ⟨Nat.ne_of_gt hk⟩
      listLt (cycleJoiningSeq n k hn hk)
          (firstOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) ∧
        listLe (cycleJoiningSeq n k hn hk)
          (firstOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k r hr)) ∧
        listLt (cycleJoiningSeq n k hn hk)
          (lastOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k m hm))) :=
  rfl

lemma isCycleEmbedded_iff {n k : ℕ} [NeZero k] {hn : 1 ≤ n} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k} :
    IsCycleEmbedded n k hn NeZero.one_le r m hr hm ↔
      listLt (cycleJoiningSeq n k hn NeZero.one_le)
          (firstOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) ∧
        listLe (cycleJoiningSeq n k hn NeZero.one_le)
          (firstOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k r hr)) ∧
        listLt (cycleJoiningSeq n k hn NeZero.one_le)
          (lastOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k m hm)) :=
  Iff.rfl

/-- Cycle `C_r` is immediately embedded in `C_m` when `C_r` is embedded in `C_m` and no cycle
`C_l` sits strictly between them. -/
def IsImmediatelyEmbedded (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (r m : ℕ)
    (hr : r < keyWordCount n k) (hm : m < keyWordCount n k) : Prop :=
  IsCycleEmbedded n k hn hk r m hr hm ∧
    ¬ ∃ (l : ℕ) (hl : l < keyWordCount n k),
      IsCycleEmbedded n k hn hk r l hr hl ∧ IsCycleEmbedded n k hn hk l m hl hm

lemma isImmediatelyEmbedded_def (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (r m : ℕ)
    (hr : r < keyWordCount n k) (hm : m < keyWordCount n k) :
    IsImmediatelyEmbedded n k hn hk r m hr hm =
      (IsCycleEmbedded n k hn hk r m hr hm ∧
        ¬ ∃ (l : ℕ) (hl : l < keyWordCount n k),
          IsCycleEmbedded n k hn hk r l hr hl ∧ IsCycleEmbedded n k hn hk l m hl hm) :=
  rfl

@[simp]
lemma isImmediatelyEmbedded_iff {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k} :
    IsImmediatelyEmbedded n k hn hk r m hr hm ↔
      IsCycleEmbedded n k hn hk r m hr hm ∧
        ¬ ∃ (l : ℕ) (hl : l < keyWordCount n k),
          IsCycleEmbedded n k hn hk r l hr hl ∧ IsCycleEmbedded n k hn hk l m hl hm :=
  Iff.rfl

/-- Inductive `t`-embedding relation (`t ≥ 1`): `1`-embedded means immediately embedded, and
`(t + 1)`-embedded means `t`-embedded in some cycle immediately embedded in `C_m`. -/
def IsTEmbedded (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (t r m : ℕ) → r < keyWordCount n k → m < keyWordCount n k → Prop
  | 0, _, _, _, _ => False
  | 1, r, m, hr, hm => IsImmediatelyEmbedded n k hn hk r m hr hm
  | t + 2, r, m, hr, hm =>
    ∃ (l : ℕ) (hl : l < keyWordCount n k),
      IsTEmbedded n k hn hk (t + 1) r l hr hl ∧ IsImmediatelyEmbedded n k hn hk l m hl hm

@[simp]
lemma isTEmbedded_zero_iff {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k} :
    IsTEmbedded n k hn hk 0 r m hr hm ↔ False :=
  Iff.rfl

@[simp]
lemma isTEmbedded_one_iff {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k} :
    IsTEmbedded n k hn hk 1 r m hr hm ↔ IsImmediatelyEmbedded n k hn hk r m hr hm :=
  Iff.rfl

lemma isTEmbedded_succ_iff {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {t r m : ℕ} (ht : 1 ≤ t)
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k} :
    IsTEmbedded n k hn hk (t + 1) r m hr hm ↔
      ∃ (l : ℕ) (hl : l < keyWordCount n k),
        IsTEmbedded n k hn hk t r l hr hl ∧ IsImmediatelyEmbedded n k hn hk l m hl hm := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rfl

/-- Dichotomy form of the parenthesis property: for `m < r`, either `C_r` lies wholly after `C_m`
or `C_r` is embedded in `C_m`. -/
lemma parenthesis_property_or_embedded (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {m r : ℕ} (hmr : m < r) (hm : m < keyWordCount n k) (hr : r < keyWordCount n k) :
    listLt (cycleJoiningSeq n k hn NeZero.one_le)
        (lastOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) ∨
      IsCycleEmbedded n k hn NeZero.one_le r m hr hm :=
  parenthesis_property n k hn NeZero.one_le hmr hm hr

/-- If `C_r` is embedded in `C_m`, then `m < r`. -/
lemma IsCycleEmbedded.lt {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsCycleEmbedded n k hn hk r m hr hm) : m < r := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  rw [isCycleEmbedded_iff] at h
  rcases lt_trichotomy m r with hlt | rfl | hgt
  · exact hlt
  · exact absurd h.1 (listLt.irrefl hnd _)
  · exfalso
    have h1 := firstOfKey_strictMono n k hn hk hgt hr hm
    exact h1.asymm hnd h.1

/-- Cycle embedding is irreflexive. -/
lemma IsCycleEmbedded.irrefl {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {m : ℕ}
    {hm : m < keyWordCount n k} : ¬ IsCycleEmbedded n k hn hk m m hm hm :=
  fun h ↦ lt_irrefl m h.lt

/-- Cycle embedding is asymmetric. -/
lemma IsCycleEmbedded.asymm {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsCycleEmbedded n k hn hk r m hr hm) : ¬ IsCycleEmbedded n k hn hk m r hm hr :=
  fun h' ↦ lt_asymm h.lt h'.lt

/-- Cycle embedding is transitive. -/
lemma IsCycleEmbedded.trans {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r l m : ℕ}
    {hr : r < keyWordCount n k} {hl : l < keyWordCount n k} {hm : m < keyWordCount n k}
    (h₁ : IsCycleEmbedded n k hn hk r l hr hl) (h₂ : IsCycleEmbedded n k hn hk l m hl hm) :
    IsCycleEmbedded n k hn hk r m hr hm := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  rw [isCycleEmbedded_iff] at h₁ h₂ ⊢
  exact ⟨h₂.1.trans hnd h₁.1, h₁.2.1, h₁.2.2.trans hnd h₂.2.2⟩

/-- Every immediate embedding is a cycle embedding. -/
lemma IsImmediatelyEmbedded.isCycleEmbedded {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsImmediatelyEmbedded n k hn hk r m hr hm) :
    IsCycleEmbedded n k hn hk r m hr hm :=
  (isImmediatelyEmbedded_iff.mp h).1

/-- If `C_r` is immediately embedded in `C_m`, then `m < r`. -/
lemma IsImmediatelyEmbedded.lt {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsImmediatelyEmbedded n k hn hk r m hr hm) : m < r :=
  h.isCycleEmbedded.lt

private lemma not_lt_of_both_immediatelyEmbedded {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {r m₁ m₂ : ℕ} {hr : r < keyWordCount n k} {hm₁ : m₁ < keyWordCount n k}
    {hm₂ : m₂ < keyWordCount n k} (hlt : m₁ < m₂)
    (h₁ : IsImmediatelyEmbedded n k hn hk r m₁ hr hm₁)
    (h₂ : IsImmediatelyEmbedded n k hn hk r m₂ hr hm₂) : False := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  rcases parenthesis_property_or_embedded n k hn hlt hm₁ hm₂ with hdisj | hemb
  · have h1 := h₁.isCycleEmbedded
    have h2 := h₂.isCycleEmbedded
    rw [isCycleEmbedded_iff] at h1 h2
    exact (h1.2.2.trans hnd (hdisj.trans hnd
      (listLt_of_listLt_of_listLe hnd h2.1 h2.2.1))).irrefl hnd _
  · exact (isImmediatelyEmbedded_iff.mp h₁).2 ⟨m₂, hm₂, h₂.isCycleEmbedded, hemb⟩

/-- Every cycle has at most one immediate parent cycle. -/
lemma IsImmediatelyEmbedded.unique_right {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {r m₁ m₂ : ℕ}
    {hr : r < keyWordCount n k} {hm₁ : m₁ < keyWordCount n k} {hm₂ : m₂ < keyWordCount n k}
    (h₁ : IsImmediatelyEmbedded n k hn hk r m₁ hr hm₁)
    (h₂ : IsImmediatelyEmbedded n k hn hk r m₂ hr hm₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact False.elim (not_lt_of_both_immediatelyEmbedded hn hk hlt h₁ h₂)
  · rfl
  · exact False.elim (not_lt_of_both_immediatelyEmbedded hn hk hgt h₂ h₁)

/-- If `C_r` is `t`-embedded in `C_m`, then `1 ≤ t`. -/
lemma IsTEmbedded.pos {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {t r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsTEmbedded n k hn hk t r m hr hm) : 1 ≤ t := by
  rcases t with _ | t'
  · exact False.elim h
  · exact Nat.succ_pos t'

/-- Every `t`-embedding implies cycle embedding. -/
lemma IsTEmbedded.isCycleEmbedded {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {t r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsTEmbedded n k hn hk t r m hr hm) :
    IsCycleEmbedded n k hn hk r m hr hm := by
  induction t generalizing r m with
  | zero => exact False.elim h
  | succ t ih =>
    rcases t with _ | t'
    · exact ((isTEmbedded_one_iff.mp h).isCycleEmbedded)
    · obtain ⟨l, hl, h₁, h₂⟩ := (isTEmbedded_succ_iff (Nat.succ_pos t')).mp h
      exact (ih h₁).trans h₂.isCycleEmbedded

/-- If `C_r` is `t`-embedded in `C_m`, then `m < r`. -/
lemma IsTEmbedded.lt {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {t r m : ℕ}
    {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsTEmbedded n k hn hk t r m hr hm) : m < r :=
  h.isCycleEmbedded.lt

/-- Composing a `t₁`-embedding and a `t₂`-embedding yields a `(t₁ + t₂)`-embedding. -/
lemma IsTEmbedded.trans {n k : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {t₁ t₂ r l m : ℕ}
    {hr : r < keyWordCount n k} {hl : l < keyWordCount n k} {hm : m < keyWordCount n k}
    (h₁ : IsTEmbedded n k hn hk t₁ r l hr hl) (h₂ : IsTEmbedded n k hn hk t₂ l m hl hm) :
    IsTEmbedded n k hn hk (t₁ + t₂) r m hr hm := by
  induction t₂ generalizing l m with
  | zero => exact False.elim h₂
  | succ t₂ ih =>
    rcases t₂ with _ | t₂'
    · rw [isTEmbedded_one_iff] at h₂
      exact (isTEmbedded_succ_iff h₁.pos).mpr ⟨l, hl, h₁, h₂⟩
    · obtain ⟨u, hu, h₂₁, h₂₂⟩ := (isTEmbedded_succ_iff (Nat.succ_pos t₂')).mp h₂
      have ht_pos : 1 ≤ t₁ + (t₂' + 1) := by omega
      rw [show t₁ + (t₂' + 1 + 1) = (t₁ + (t₂' + 1)) + 1 by omega]
      exact (isTEmbedded_succ_iff ht_pos).mpr ⟨u, hu, ih h₁ h₂₁, h₂₂⟩

/-- If `first(C_r)` (`0 < r`) is preceded by a non-terminal vertex of `C_m`, then `C_r` is
immediately embedded in `C_m`. -/
lemma isImmediatelyEmbedded_of_predOfKey_mem (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {r m : ℕ} (hr0 : 0 < r) (hr : r < keyWordCount n k) (hm : m < keyWordCount n k)
    (hmem : predOfKey (keyAt n k r hr) ∈ cycleAt n k m hm)
    (hne_last : predOfKey (keyAt n k r hr) ≠ lastOfKey (keyAt n k m hm)) :
    IsImmediatelyEmbedded n k hn NeZero.one_le r m hr hm := by
  have hk : 1 ≤ k := NeZero.one_le
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  have hsucc := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hr0 hr
  have hlt_last : listLt (cycleJoiningSeq n k hn hk)
      (predOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k m hm)) :=
    (listLe_cycleJoiningSeq_lastOfKey hn hm hmem).resolve_right hne_last
  have hfirst_le_last : listLe (cycleJoiningSeq n k hn hk)
      (firstOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k m hm)) :=
    hsucc.no_between hnd hlt_last
  have hfirst_le_pred : listLe (cycleJoiningSeq n k hn hk)
      (firstOfKey (keyAt n k m hm)) (predOfKey (keyAt n k r hr)) :=
    listLe_cycleJoiningSeq_firstOfKey hn hm hmem
  have hmr : m < r := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hrm
    · exact (listLt_of_listLe_of_listLt hnd hfirst_le_pred hsucc.listLt).irrefl hnd _
    · rcases parenthesis_property_or_embedded n k hn hrm hr hm with hdisj | hemb
      · have h1 := listLt_of_listLe_of_listLt hnd (firstOfKey_le_lastOfKey hn hr) hdisj
        exact (h1.trans hnd (listLt_of_listLe_of_listLt hnd hfirst_le_pred
          hsucc.listLt)).irrefl hnd _
      · rw [isCycleEmbedded_iff] at hemb
        exact (hemb.1.trans hnd (listLt_of_listLe_of_listLt hnd hfirst_le_pred
          hsucc.listLt)).irrefl hnd _
  have hemb_rm : IsCycleEmbedded n k hn hk r m hr hm := by
    rcases parenthesis_property_or_embedded n k hn hmr hm hr with hdisj | hemb
    · exact absurd (listLt_of_listLt_of_listLe hnd hdisj hfirst_le_last) (listLt.irrefl hnd _)
    · exact hemb
  refine isImmediatelyEmbedded_iff.mpr ⟨hemb_rm, ?_⟩
  rintro ⟨l, hl, hrl, hlm⟩
  have hml : m < l := hlm.lt
  rw [isCycleEmbedded_iff] at hrl hlm
  rcases lt_first_or_last_lt_of_lt n k hn hml hm hl hmem with hlt_fl | hgt_ll
  · exact (listLt_of_listLe_of_listLt hnd (hsucc.no_between hnd hlt_fl) hrl.1).irrefl hnd _
  · exact (hgt_ll.trans hnd (hsucc.listLt.trans hnd
      (listLt_of_listLe_of_listLt hnd hrl.2.1 hrl.2.2))).irrefl hnd _

/-- If `first(C_r)` (`0 < r`) is not immediately preceded by `last(C_m)` for any cycle `C_m`,
then `C_r` is immediately embedded in the cycle containing its predecessor. -/
lemma exists_isImmediatelyEmbedded_of_predOfKey_ne_last (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {r : ℕ} (hr0 : 0 < r) (hr : r < keyWordCount n k)
    (hnot_last : ∀ (m : ℕ) (hm : m < keyWordCount n k),
      predOfKey (keyAt n k r hr) ≠ lastOfKey (keyAt n k m hm)) :
    ∃ (m : ℕ) (hm : m < keyWordCount n k),
      IsImmediatelyEmbedded n k hn NeZero.one_le r m hr hm := by
  obtain ⟨m, ⟨hm, hmem⟩, _⟩ := existsUnique_cycleAt_mem hn (predOfKey (keyAt n k r hr))
  exact ⟨m, hm, isImmediatelyEmbedded_of_predOfKey_mem n k hn hr0 hr hm hmem (hnot_last m hm)⟩

/-- If `last(C_r)` is immediately followed by `v ∈ C_m` with `v ≠ first(C_m)`, then `C_r` is
immediately embedded in `C_m`. -/
lemma isImmediatelyEmbedded_of_listSucc_last (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {r m : ℕ} (hr : r < keyWordCount n k) (hm : m < keyWordCount n k)
    {v : DeBruijnVertex (Fin k) n} (hsucc : listSucc (cycleJoiningSeq n k hn NeZero.one_le)
      (lastOfKey (keyAt n k r hr)) v)
    (hmem : v ∈ cycleAt n k m hm) (hne_first : v ≠ firstOfKey (keyAt n k m hm)) :
    IsImmediatelyEmbedded n k hn NeZero.one_le r m hr hm := by
  have hk : 1 ≤ k := NeZero.one_le
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  have hfirst_lt : listLt (cycleJoiningSeq n k hn hk) (firstOfKey (keyAt n k m hm)) v :=
    ((listLe_cycleJoiningSeq_firstOfKey hn hm hmem).resolve_right hne_first.symm)
  have hv_le_last : listLe (cycleJoiningSeq n k hn hk) v (lastOfKey (keyAt n k m hm)) :=
    listLe_cycleJoiningSeq_lastOfKey hn hm hmem
  have hmr : m < r := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hrm
    · exact (listLt_of_listLe_of_listLt hnd hv_le_last hsucc.listLt).irrefl hnd _
    · rcases parenthesis_property_or_embedded n k hn hrm hr hm with hdisj | hemb
      · exact (listLt_of_listLt_of_listLe hnd hfirst_lt (hsucc.no_between hnd hdisj)).irrefl hnd _
      · rw [isCycleEmbedded_iff] at hemb
        exact (listLt_of_listLe_of_listLt hnd hv_le_last
          (hemb.2.2.trans hnd hsucc.listLt)).irrefl hnd _
  have hemb_rm : IsCycleEmbedded n k hn hk r m hr hm := by
    rcases parenthesis_property_or_embedded n k hn hmr hm hr with hdisj | hemb
    · exfalso
      have hlt_ll := hdisj.trans hnd
        (listLt_of_listLe_of_listLt hnd (firstOfKey_le_lastOfKey hn hr) hsucc.listLt)
      exact (listLt_of_listLe_of_listLt hnd hv_le_last hlt_ll).irrefl hnd _
    · exact hemb
  refine isImmediatelyEmbedded_iff.mpr ⟨hemb_rm, ?_⟩
  rintro ⟨l, hl, hrl, hlm⟩
  have hml : m < l := hlm.lt
  rw [isCycleEmbedded_iff] at hrl hlm
  rcases lt_first_or_last_lt_of_lt n k hn hml hm hl hmem with hlt_fl | hgt_ll
  · exact ((listLt_of_listLt_of_listLe hnd hrl.1 hrl.2.1).trans hnd
      (hsucc.listLt.trans hnd hlt_fl)).irrefl hnd _
  · exact (listLt_of_listLe_of_listLt hnd (hsucc.no_between hnd hrl.2.2) hgt_ll).irrefl hnd _

/-- Finite-chain decomposition: every embedded cycle factors through an immediate parent cycle. -/
lemma exists_isImmediatelyEmbedded_of_isCycleEmbedded (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {r m : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (h : IsCycleEmbedded n k hn hk r m hr hm) :
    IsImmediatelyEmbedded n k hn hk r m hr hm ∨
      ∃ (l : ℕ) (hl : l < keyWordCount n k),
        IsCycleEmbedded n k hn hk r l hr hl ∧ IsImmediatelyEmbedded n k hn hk l m hl hm := by
  by_cases himm_rm : IsImmediatelyEmbedded n k hn hk r m hr hm
  · exact Or.inl himm_rm
  · rw [isImmediatelyEmbedded_iff] at himm_rm
    push Not at himm_rm
    obtain ⟨l, hl, hrl, hlm⟩ := himm_rm h
    refine Or.inr ?_
    have haux : ∀ (d : ℕ) (l : ℕ) (hl : l < keyWordCount n k),
        l - m = d → IsCycleEmbedded n k hn hk r l hr hl →
        IsCycleEmbedded n k hn hk l m hl hm →
        ∃ (p : ℕ) (hp : p < keyWordCount n k),
          IsCycleEmbedded n k hn hk r p hr hp ∧ IsImmediatelyEmbedded n k hn hk p m hp hm := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro l hl hd hrl hlm
        by_cases himm : IsImmediatelyEmbedded n k hn hk l m hl hm
        · exact ⟨l, hl, hrl, himm⟩
        · rw [isImmediatelyEmbedded_iff] at himm
          push Not at himm
          obtain ⟨p, hp, hlp, hpm⟩ := himm hlm
          have hlt_lp : p < l := hlp.lt
          have hlt_pm : m < p := hpm.lt
          exact ih (p - m) (by omega) p hp rfl (hrl.trans hlp) hpm
    exact haux (l - m) l hl rfl hrl hlm

/-- Every cycle embedding `IsCycleEmbedded` is equivalent to `IsTEmbedded` for some `t ≥ 1`. -/
theorem isCycleEmbedded_iff_exists_isTEmbedded (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {r m : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k} :
    IsCycleEmbedded n k hn hk r m hr hm ↔
      ∃ t : ℕ, 1 ≤ t ∧ IsTEmbedded n k hn hk t r m hr hm := by
  constructor
  · intro h
    have hind : ∀ d (a b : ℕ) (ha : a < keyWordCount n k) (hb : b < keyWordCount n k),
        a - b = d → IsCycleEmbedded n k hn hk a b ha hb →
        ∃ t : ℕ, 1 ≤ t ∧ IsTEmbedded n k hn hk t a b ha hb := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a b ha hb hd hab
        rcases exists_isImmediatelyEmbedded_of_isCycleEmbedded n k hn hk hab with himm |
            ⟨l, hl, hal, hlb⟩
        · exact ⟨1, le_rfl, isTEmbedded_one_iff.mpr himm⟩
        · have hla : l < a := hal.lt
          have hbl : b < l := hlb.lt
          obtain ⟨t, ht, htal⟩ := ih (a - l) (by omega) a l ha hl rfl hal
          exact ⟨t + 1, by omega, (isTEmbedded_succ_iff ht).mpr ⟨l, hl, htal, hlb⟩⟩
    exact hind (r - m) r m hr hm rfl h
  · rintro ⟨t, _, h⟩
    exact h.isCycleEmbedded

end ParenthesisAndEmbeddings

/-! ### Key-Word and Suffix Relations for Adjacent and Embedded Cycles -/

section KeyWordNesting

private lemma lt_of_listSucc_last_first (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {m r : ℕ} {hm : m < keyWordCount n k} {hr : r < keyWordCount n k}
    (hsucc : listSucc (cycleJoiningSeq n k hn hk)
      (lastOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr))) : m < r := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  by_contra hle
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hrm
  · exact (listLt_of_listLe_of_listLt hnd (firstOfKey_le_lastOfKey hn hr)
      hsucc.listLt).irrefl hnd _
  · have hlt_fr_fm := firstOfKey_strictMono n k hn hk hrm hr hm
    have hlt_fm_fr := listLt_of_listLe_of_listLt hnd (firstOfKey_le_lastOfKey hn hm) hsucc.listLt
    exact (hlt_fr_fm.trans hnd hlt_fm_fr).irrefl hnd _

/-- If `key_m = 0^l (σ + 1) w` and `first(C_r)` immediately follows `last(C_m)` in `D(n, k)`,
then `σ + 2 < k` and `key_r = 0^l (σ + 2) w`. -/
theorem keyAt_of_listSucc_last_first (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {m r l : ℕ} {hm : m < keyWordCount n k} {hr : r < keyWordCount n k}
    {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (hkm : (keyAt n k m hm).val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w)
    (hsucc : listSucc (cycleJoiningSeq n k hn NeZero.one_le)
      (lastOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr))) :
    ∃ hσ2 : σ.1 + 2 < k,
      (keyAt n k r hr).val = List.replicate l 0 ++ ⟨σ.1 + 2, hσ2⟩ :: w := by
  have hk : 1 ≤ k := NeZero.one_le
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  have hmr : m < r := lt_of_listSucc_last_first n k hn hk hsucc
  have hkm_ne : keyAt n k m hm ≠ allZeroVertex (Fin k) n := ne_allZero_of_val_eq_zero_succ hkm
  have hkr_ne : keyAt n k r hr ≠ allZeroVertex (Fin k) n :=
    keyAt_ne_allZero_of_pos (by omega : 0 < r) hr
  have hsucc_pred := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn (by omega : 0 < r) hr
  have hpred_eq : predOfKey (keyAt n k r hr) = lastOfKey (keyAt n k m hm) :=
    listSucc.unique_left hnd hsucc_pred hsucc
  obtain ⟨τ, hτ, w', _, hkr_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkr_ne
  have hval_eq := congrArg DeBruijnVertex.val hpred_eq
  rw [predOfKey_eq_of_eq_replicate_zero_cons hkr_eq,
    lastOfKey_eq_of_eq_replicate_zero_cons hkm,
    List.cons_append, List.cons_append, List.cons.injEq] at hval_eq
  have hτ_eq : τ = ⟨σ.1 + 1, hσ⟩ := hval_eq.1
  have hσ2 : σ.1 + 2 < k := by
    have h1 := congrArg Fin.val hτ_eq
    simp only at h1
    omega
  refine ⟨hσ2, ?_⟩
  have htail := eq_append_replicate_zero_of_getLast_ne_zero hval_eq.2
    (tail_eq_or_getLast_ne_zero_of_keyWord (isKeyWord_keyAt n k r hr) hkr_ne hkr_eq)
    (tail_eq_or_getLast_ne_zero_of_keyWord (isKeyWord_keyAt n k m hm) hkm_ne hkm)
  have hτ_succ : (⟨τ.1 + 1, hτ⟩ : Fin k) = ⟨σ.1 + 2, hσ2⟩ := by
    ext
    have h1 := congrArg Fin.val hτ_eq
    simp only at h1 ⊢
    omega
  rw [hkr_eq, htail.1, htail.2, hτ_succ]

private lemma keyAt_pred_of_listSucc_last_first (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {m r i : ℕ} (hm0 : 0 < m) {hm : m < keyWordCount n k} {hr : r < keyWordCount n k}
    {σ : Fin k} {hσ : σ.1 + 1 < k} {u : List (Fin k)}
    (hkr : (keyAt n k r hr).val = List.replicate i 0 ++ ⟨σ.1 + 1, hσ⟩ :: u)
    (hsucc : listSucc (cycleJoiningSeq n k hn hk)
      (lastOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr))) :
    ∃ (τ : Fin k) (hτ : τ.1 + 1 < k),
      τ.1 + 1 = σ.1 ∧ (keyAt n k m hm).val = List.replicate i 0 ++ ⟨τ.1 + 1, hτ⟩ :: u := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  have hmr : m < r := lt_of_listSucc_last_first n k hn hk hsucc
  have hkm_ne : keyAt n k m hm ≠ allZeroVertex (Fin k) n := keyAt_ne_allZero_of_pos hm0 hm
  have hkr_ne : keyAt n k r hr ≠ allZeroVertex (Fin k) n := ne_allZero_of_val_eq_zero_succ hkr
  have hsucc_pred := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn (by omega : 0 < r) hr
  have hpred_eq : predOfKey (keyAt n k r hr) = lastOfKey (keyAt n k m hm) :=
    listSucc.unique_left hnd hsucc_pred hsucc
  obtain ⟨τ, hτ, w', _, hkm_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkm_ne
  have hval_eq := congrArg DeBruijnVertex.val hpred_eq
  rw [predOfKey_eq_of_eq_replicate_zero_cons hkr,
    lastOfKey_eq_of_eq_replicate_zero_cons hkm_eq,
    List.cons_append, List.cons_append, List.cons.injEq] at hval_eq
  have htail := eq_append_replicate_zero_of_getLast_ne_zero hval_eq.2
    (tail_eq_or_getLast_ne_zero_of_keyWord (isKeyWord_keyAt n k r hr) hkr_ne hkr)
    (tail_eq_or_getLast_ne_zero_of_keyWord (isKeyWord_keyAt n k m hm) hkm_ne hkm_eq)
  have hσ_val : τ.1 + 1 = σ.1 := by
    have h1 := congrArg Fin.val hval_eq.1
    exact h1.symm
  exact ⟨τ, hτ, hσ_val, by rw [hkm_eq, ← htail.1, ← htail.2]⟩

private lemma firstOfKey_ne_lastOfKey_of_lt {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    {p r : ℕ} (hpr : p < r) (hp : p < keyWordCount n k) (hr : r < keyWordCount n k) :
    firstOfKey (keyAt n k r hr) ≠ lastOfKey (keyAt n k p hp) := by
  intro heq
  have h1 : firstOfKey (keyAt n k r hr) ∈ cycleAt n k r hr := firstOfKey_mem_cycleAt hn hr
  have h2 : lastOfKey (keyAt n k p hp) ∈ cycleAt n k p hp := lastOfKey_mem_cycleAt hn hp
  rw [heq, mem_cycleAt_iff_keyOfVertex hn _ r hr] at h1
  rw [mem_cycleAt_iff_keyOfVertex hn _ p hp] at h2
  have hidx := (keyAt_eq_iff hr hp).mp (h1.symm.trans h2)
  omega

private lemma immediatelyEmbedded_chain_pred (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {m i j : ℕ} (hm : m < keyWordCount n k) {w : List (Fin k)} :
    ∀ r (hr : r < keyWordCount n k) (σ : Fin k) (hσ : σ.1 + 1 < k),
      IsImmediatelyEmbedded n k hn hk r m hr hm →
      (keyAt n k r hr).val = List.replicate i 0 ++ ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ w) →
      ∃ (i₀ : ℕ) (hi₀ : i₀ < keyWordCount n k) (τ : Fin k) (hτ : τ.1 + 1 < k),
        i₀ ≤ r ∧
        (keyAt n k i₀ hi₀).val =
          List.replicate i 0 ++ ⟨τ.1 + 1, hτ⟩ :: (List.replicate j 0 ++ w) ∧
        predOfKey (keyAt n k i₀ hi₀) ∈ cycleAt n k m hm ∧
        IsImmediatelyEmbedded n k hn hk i₀ m hi₀ hm := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr σ hσ himm hkr
    have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
    have hmr : m < r := himm.lt
    have hr0 : 0 < r := by omega
    have hsucc := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hr0 hr
    set predR := predOfKey (keyAt n k r hr)
    obtain ⟨p, ⟨hp, hpred_mem⟩, _⟩ := existsUnique_cycleAt_mem hn predR
    have hpr : p < r := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
      have hmem_stage := predOfKey_mem_cycleJoiningStage n k hn r' hr
      rw [mem_cycleJoiningStage_iff] at hmem_stage
      obtain ⟨p', hp'r, hp', hmem'⟩ := hmem_stage
      have hp_eq : p = p' := by
        rw [mem_cycleAt_iff_keyOfVertex hn predR p hp] at hpred_mem
        rw [mem_cycleAt_iff_keyOfVertex hn predR p' hp'] at hmem'
        exact (keyAt_eq_iff hp hp').mp (hpred_mem.symm.trans hmem')
      omega
    have hemb_rm := himm.isCycleEmbedded
    rw [isCycleEmbedded_iff] at hemb_rm
    have hfirst_le_pred : listLe (cycleJoiningSeq n k hn hk)
        (firstOfKey (keyAt n k m hm)) predR := by
      rcases listLt_trichotomy ((cycleJoiningSeq_isDeBruijnSeq n k hn hk).2.1 _)
          ((cycleJoiningSeq_isDeBruijnSeq n k hn hk).2.1 _) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exfalso
        exact ((listLt_of_listLe_of_listLt hnd (hsucc.no_between hnd hgt)
          hemb_rm.1)).irrefl hnd _
    have hpred_lt_last : listLt (cycleJoiningSeq n k hn hk)
        predR (lastOfKey (keyAt n k m hm)) :=
      hsucc.listLt.trans hnd (listLt_of_listLe_of_listLt hnd hemb_rm.2.1 hemb_rm.2.2)
    by_cases hpm : p = m
    · subst hpm
      exact ⟨r, hr, σ, hσ, le_rfl, hkr, hpred_mem, himm⟩
    · have hmp : m < p := by
        by_contra hle
        have hlt_pm : p < m := lt_of_le_of_ne (Nat.le_of_not_lt hle) hpm
        rcases lt_first_or_last_lt_of_lt n k hn hlt_pm hp hm hpred_mem with h1 | h2
        · exact (listLt_of_listLe_of_listLt hnd hfirst_le_pred h1).irrefl hnd _
        · exact (hpred_lt_last.trans hnd h2).irrefl hnd _
      have hemb_pm : IsCycleEmbedded n k hn hk p m hp hm := by
        rcases parenthesis_property_or_embedded n k hn hmp hm hp with hdisj | hemb
        · exfalso
          have h1 := listLt_of_listLt_of_listLe hnd hdisj
            (listLe_cycleJoiningSeq_firstOfKey hn hp hpred_mem)
          exact (hpred_lt_last.trans hnd h1).irrefl hnd _
        · exact hemb
      have hpred_eq_last : predR = lastOfKey (keyAt n k p hp) := by
        by_contra hne
        have hlt_lp := (listLe_cycleJoiningSeq_lastOfKey hn hp hpred_mem).resolve_right hne
        have hfr_lt_lp := (hsucc.no_between hnd hlt_lp).resolve_right
          (firstOfKey_ne_lastOfKey_of_lt hn hpr hp hr)
        have hemb_rp : IsCycleEmbedded n k hn hk r p hr hp :=
          isCycleEmbedded_iff.mpr ⟨firstOfKey_strictMono n k hn hk hpr hp hr,
            firstOfKey_le_lastOfKey hn hr,
            (parenthesis_property_or_embedded n k hn hpr hp hr).resolve_left (fun hdisj ↦
              (hdisj.trans hnd hfr_lt_lp).irrefl hnd _) |>.2.2⟩
        exact (isImmediatelyEmbedded_iff.mp himm).2 ⟨p, hp, hemb_rp, hemb_pm⟩
      have himm_pm : IsImmediatelyEmbedded n k hn hk p m hp hm := by
        refine isImmediatelyEmbedded_iff.mpr ⟨hemb_pm, ?_⟩
        rintro ⟨l, hl, hpl, hlm⟩
        have hlp_emb := hpl
        rw [isCycleEmbedded_iff] at hlp_emb
        have hlr_lt : l < r := lt_trans hpl.lt hpr
        have hfr_le_ll : listLe (cycleJoiningSeq n k hn hk)
            (firstOfKey (keyAt n k r hr)) (lastOfKey (keyAt n k l hl)) := by
          rw [← hpred_eq_last] at hlp_emb
          exact hsucc.no_between hnd hlp_emb.2.2
        have hfr_lt_ll := hfr_le_ll.resolve_right
          (firstOfKey_ne_lastOfKey_of_lt hn hlr_lt hl hr)
        have hemb_rl : IsCycleEmbedded n k hn hk r l hr hl :=
          (parenthesis_property_or_embedded n k hn hlr_lt hl hr).resolve_left (fun hdisj ↦
            (hdisj.trans hnd hfr_lt_ll).irrefl hnd _)
        exact (isImmediatelyEmbedded_iff.mp himm).2 ⟨l, hl, hemb_rl, hlm⟩
      have hsucc_pr : listSucc (cycleJoiningSeq n k hn hk)
          (lastOfKey (keyAt n k p hp)) (firstOfKey (keyAt n k r hr)) := by
        rw [← hpred_eq_last]; exact hsucc
      obtain ⟨τp, hτp, _, hkp_eq⟩ :=
        keyAt_pred_of_listSucc_last_first n k hn hk (by omega : 0 < p) hkr hsucc_pr
      obtain ⟨i₀, hi₀, τ, hτ, hi₀_le, hki₀, hmem₀, himm₀⟩ :=
        ih p hpr hp τp hτp himm_pm hkp_eq
      exact ⟨i₀, hi₀, τ, hτ, le_trans hi₀_le hpr.le, hki₀, hmem₀, himm₀⟩

private lemma immediatelyEmbedded_chain_pred_zero (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {r m i j : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (himm : IsImmediatelyEmbedded n k hn hk r m hr hm)
    (hkr : (keyAt n k r hr).val =
      List.replicate i 0 ++ ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ w)) :
    ∃ (i₀ : ℕ) (hi₀ : i₀ < keyWordCount n k) (h01 : (0 : Fin k).1 + 1 < k),
      i₀ ≤ r ∧
      (keyAt n k i₀ hi₀).val =
        List.replicate i 0 ++ ⟨(0 : Fin k).1 + 1, h01⟩ :: (List.replicate j 0 ++ w) ∧
      predOfKey (keyAt n k i₀ hi₀) ∈ cycleAt n k m hm ∧
      IsImmediatelyEmbedded n k hn hk i₀ m hi₀ hm ∧
      (keyAt n k m hm).val = List.replicate (i + 1 + j) 0 ++ w := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  obtain ⟨i₀, hi₀, τ, hτ, hi₀_le, hki₀, hmem₀, himm₀⟩ :=
    immediatelyEmbedded_chain_pred n k hn hk hm r hr σ hσ himm hkr
  set v := predOfKey (keyAt n k i₀ hi₀)
  have hi₀_pos : 0 < i₀ := by have := himm₀.lt; omega
  have hsucc₀ := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hi₀_pos hi₀
  have hlen_dec : (List.replicate i (0 : Fin k) ++ τ :: (List.replicate j 0 ++ w)).length = n := by
    have hlen := congrArg List.length hki₀
    rw [(keyAt n k i₀ hi₀).length_val] at hlen
    simpa only [List.length_append, List.length_replicate, List.length_cons] using hlen.symm
  let u₀ : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate i 0 ++ τ :: (List.replicate j 0 ++ w)) hlen_dec
  have hu₀_key : IsKeyWord u₀ := by
    have hlen_r :
        (List.replicate i (0 : Fin k) ++
          (⟨τ.1 + 1, hτ⟩ : Fin k) :: (List.replicate j 0 ++ w)).length = n := by
      simpa using hlen_dec
    have hkey_mk : IsKeyWord (DeBruijnVertex.mk
        (List.replicate i 0 ++ (⟨τ.1 + 1, hτ⟩ : Fin k) :: (List.replicate j 0 ++ w)) hlen_r) :=
      (DeBruijnVertex.ext hki₀.symm : DeBruijnVertex.mk _ hlen_r = keyAt n k i₀ hi₀) ▸
        isKeyWord_keyAt n k i₀ hi₀
    exact isKeyWord_decrease_by_one i τ hτ (List.replicate j 0 ++ w) hlen_r hkey_mk
  have hu₀_rot : IsRotation u₀ v := (predOfKey_isRotation_decrease hki₀).2
  have hkm_eq_u₀ : keyAt n k m hm = u₀ := by
    have hv_rot : IsRotation (keyAt n k m hm) v :=
      (cycleAt_def n k m hm ▸ mem_cycleOfKey_iff hn).mp hmem₀
    exact eq_of_isKeyWord_of_isRotation (isKeyWord_keyAt n k m hm) hu₀_key
      (isRotation_trans hv_rot (isRotation_symm hu₀_rot))
  have hτ_zero : τ = 0 := by
    by_contra hne0
    have hτ_pos : 0 < τ.1 := Nat.pos_of_ne_zero (fun h ↦ hne0 (Fin.ext h))
    let τ' : Fin k := ⟨τ.1 - 1, by omega⟩
    have hτ' : τ'.1 + 1 < k := by change τ.1 - 1 + 1 < k; omega
    have hτ_eq : (⟨τ'.1 + 1, hτ'⟩ : Fin k) = τ := Fin.ext (by change τ.1 - 1 + 1 = τ.1; omega)
    have hkm_val : (keyAt n k m hm).val =
        List.replicate i 0 ++ ⟨τ'.1 + 1, hτ'⟩ :: (List.replicate j 0 ++ w) := by
      rw [hkm_eq_u₀, DeBruijnVertex.val_mk, hτ_eq]
    have hv_last : v = lastOfKey (keyAt n k m hm) := by
      ext1
      rw [predOfKey_eq_of_eq_replicate_zero_cons hki₀,
        lastOfKey_eq_of_eq_replicate_zero_cons hkm_val, hτ_eq]
    have hemb₀ := himm₀.isCycleEmbedded
    rw [isCycleEmbedded_iff] at hemb₀
    have hv_lt_last : listLt (cycleJoiningSeq n k hn hk) v (lastOfKey (keyAt n k m hm)) :=
      hsucc₀.listLt.trans hnd (listLt_of_listLe_of_listLt hnd hemb₀.2.1 hemb₀.2.2)
    exact (hv_last ▸ hv_lt_last).irrefl hnd _
  subst hτ_zero
  have hkm_val : (keyAt n k m hm).val = List.replicate (i + 1 + j) 0 ++ w := by
    rw [hkm_eq_u₀, DeBruijnVertex.val_mk, ← List.cons_append, ← List.replicate_succ,
      ← List.append_assoc, ← List.replicate_add, show i + (j + 1) = i + 1 + j by omega]
  exact ⟨i₀, hi₀, hτ, hi₀_le, hki₀, hmem₀, himm₀, hkm_val⟩

private lemma rotateVertex_eq_cycleOfKey_getElem {k n : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n)
    (s : ℕ) (hs : s ≤ leadingZeros u) :
    ∃ (idx : ℕ) (hidx : idx < (cycleOfKey u).length),
      idx = rotPeriod u - 1 - (leadingZeros u - s) ∧
      (cycleOfKey u)[idx]'hidx = rotateVertex u s := by
  set l' := leadingZeros u
  set d := rotPeriod u
  have hl'_lt_d : l' < d := leadingZeros_lt_rotPeriod hne
  set idx := d - 1 - (l' - s)
  have hidx_lt : idx < d := by omega
  refine ⟨idx, by simpa [length_cycleOfKey] using hidx_lt, rfl, ?_⟩
  simp only [cycleOfKey_def, List.getElem_map, List.getElem_range]
  have hfirst : firstOfKey u = rotateVertex u (l' + 1) := by
    rw [firstOfKey_def, ite_eq_right (fun h ↦ absurd h hne)]
  rw [hfirst, rotateVertex_add]
  have hmod : (l' + 1 + idx) % d = s % d := by
    have hsum : l' + 1 + idx = d + s := by omega
    rw [hsum, Nat.add_mod_left]
  rw [← rotateVertex_mod_rotPeriod u (l' + 1 + idx), hmod, rotateVertex_mod_rotPeriod]

/-- If `C_r` is immediately embedded in `C_m` and `key_r = 0^i (σ + 1) 0^j w` where `w` does not
start with `0`, then `key_m = 0^{i + 1 + j} w`, and every `u ∈ C_m` after `last(C_r)` has the form
`0^{j_2} w 0^{i + 1 + j_1}` with `j_1 + j_2 = j`. -/
theorem keyAt_and_suffix_of_immediatelyEmbedded (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {r m i j : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    {σ : Fin k} {hσ : σ.1 + 1 < k} {w : List (Fin k)}
    (himm : IsImmediatelyEmbedded n k hn NeZero.one_le r m hr hm)
    (hkr : (keyAt n k r hr).val = List.replicate i 0 ++ ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ w))
    (hw : w = [] ∨ ∃ h : w ≠ [], w.head h ≠ 0) :
    (keyAt n k m hm).val = List.replicate (i + 1 + j) 0 ++ w ∧
      ∀ u : DeBruijnVertex (Fin k) n,
        u ∈ cycleAt n k m hm →
        listLt (cycleJoiningSeq n k hn NeZero.one_le) (lastOfKey (keyAt n k r hr)) u →
        ∃ j₁ j₂ : ℕ, j₁ + j₂ = j ∧
          u.val = List.replicate j₂ 0 ++ w ++ List.replicate (i + 1 + j₁) 0 := by
  have hk : 1 ≤ k := NeZero.one_le
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  obtain ⟨i₀, hi₀, h01, hi₀_le, hki₀, hmem₀, himm₀, hkm_val⟩ :=
    immediatelyEmbedded_chain_pred_zero n k hn hk himm hkr
  refine ⟨hkm_val, ?_⟩
  intro u hu hlt_last_u
  set v := predOfKey (keyAt n k i₀ hi₀)
  have hi₀_pos : 0 < i₀ := by have := himm₀.lt; omega
  have hsucc₀ := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hi₀_pos hi₀
  have hm_pos : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    have hemb := himm.isCycleEmbedded
    rw [isCycleEmbedded_iff, keyAt_zero_allZeroVertex, firstOfKey_allZeroVertex,
      lastOfKey_allZeroVertex] at hemb
    exact (hemb.1.trans hnd (listLt_of_listLe_of_listLt hnd hemb.2.1 hemb.2.2)).irrefl hnd _
  have hkm_ne : keyAt n k m hm ≠ allZeroVertex (Fin k) n := keyAt_ne_allZero_of_pos hm_pos hm
  have hw_ne : w ≠ [] := by
    intro hw0
    subst hw0
    apply hkm_ne
    ext1
    rw [hkm_val, List.append_nil, val_allZeroVertex]
    have hlen := congrArg List.length hkm_val
    rw [(keyAt n k m hm).length_val, List.length_append, List.length_replicate,
      List.length_nil] at hlen
    rw [show i + 1 + j = n by omega]
  have hw_head_ne : w.head hw_ne ≠ 0 := by
    rcases hw with h0 | ⟨_, hne⟩
    · exact absurd h0 hw_ne
    · exact hne
  have hl_m : leadingZeros (keyAt n k m hm) = i + 1 + j := by
    rw [leadingZeros_eq_takeWhile, hkm_val]
    have h1 : (List.replicate (i + 1 + j) (0 : Fin k) ++ w).takeWhile (· == 0) =
        List.replicate (i + 1 + j) (0 : Fin k) := by
      rcases w with _ | ⟨a, rest⟩
      · exact absurd rfl hw_ne
      · have ha : (a == (0 : Fin k)) = false := by
          simp only [List.head_cons] at hw_head_ne
          simp [hw_head_ne]
        induction i + 1 + j with
        | zero => simp [ha]
        | succ t ih_t => simp [List.replicate_succ, ih_t]
    rw [h1, List.length_replicate]
  have hv_rot : v = rotateVertex (keyAt n k m hm) i := by
    ext1
    rw [predOfKey_eq_of_eq_replicate_zero_cons hki₀, val_rotateVertex, hkm_val]
    have hrep_split : List.replicate (i + 1 + j) (0 : Fin k) =
        List.replicate i 0 ++ List.replicate (j + 1) 0 := by
      rw [← List.replicate_add, show i + (j + 1) = i + 1 + j by omega]
    rw [hrep_split, List.append_assoc]
    have hrot := List.rotate_append_length_eq (List.replicate i (0 : Fin k))
      (List.replicate (j + 1) 0 ++ w)
    simp only [List.length_replicate] at hrot
    rw [hrot, List.replicate_succ, List.cons_append, List.append_assoc, List.cons_append]
    simp [List.append_assoc]
  obtain ⟨idx_v, hidx_v, hidx_v_eq, hget_v⟩ :=
    rotateVertex_eq_cycleOfKey_getElem hkm_ne i (by rw [hl_m]; omega)
  have hcyc_eq : cycleAt n k m hm = cycleOfKey (keyAt n k m hm) := cycleAt_def n k m hm
  have hidx_v' : idx_v < (cycleAt n k m hm).length := by rwa [hcyc_eq]
  have hget_v' : (cycleAt n k m hm)[idx_v]'hidx_v' = rotateVertex (keyAt n k m hm) i := by
    simp only [cycleAt_def]; exact hget_v
  obtain ⟨idx_u, hidx_u, hget_u⟩ := List.getElem_of_mem hu
  have hlt_vu : listLt (cycleJoiningSeq n k hn hk) v u := by
    have hfi_le_fr : listLe (cycleJoiningSeq n k hn hk)
        (firstOfKey (keyAt n k i₀ hi₀)) (firstOfKey (keyAt n k r hr)) := by
      rcases eq_or_lt_of_le hi₀_le with rfl | hlt_ir
      · exact Or.inr rfl
      · exact Or.inl (firstOfKey_strictMono n k hn hk hlt_ir hi₀ hr)
    exact hsucc₀.listLt.trans hnd (listLt_of_listLe_of_listLt hnd
      (hfi_le_fr.trans hnd (firstOfKey_le_lastOfKey hn hr)) hlt_last_u)
  have hidx_lt : idx_v < idx_u := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt_uv
    · have huv_eq : u = v := by rw [← hget_u, hv_rot, ← hget_v']; congr 1
      exact (huv_eq ▸ hlt_vu).irrefl hnd _
    · have hcyc_lt : listLt (cycleAt n k m hm) u v :=
        ⟨idx_u, idx_v, hidx_u, hidx_v', hget_u, hget_v'.trans hv_rot.symm, hlt_uv⟩
      exact ((listLt_cycleAt_of_listLt hn hm hcyc_lt).trans hnd hlt_vu).irrefl hnd _
  set d := rotPeriod (keyAt n k m hm)
  have hd_len : (cycleAt n k m hm).length = d := by rw [hcyc_eq, length_cycleOfKey]
  have hl_m_lt_d : i + 1 + j < d := hl_m ▸ leadingZeros_lt_rotPeriod hkm_ne
  have hidx_v_val : idx_v = d - 1 - (j + 1) := by rw [hidx_v_eq, hl_m]; congr 2; omega
  set j₂ := d - 1 - idx_u
  set j₁ := j - j₂
  refine ⟨j₁, j₂, Nat.sub_add_cancel (by omega), ?_⟩
  have hget_u' : (cycleOfKey (keyAt n k m hm))[idx_u]'(by rwa [← hcyc_eq]) = u := hget_u
  simp only [cycleOfKey_def, List.getElem_map, List.getElem_range] at hget_u'
  have hfirst_m : firstOfKey (keyAt n k m hm) = rotateVertex (keyAt n k m hm) (i + 1 + j + 1) := by
    rw [firstOfKey_def, ite_eq_right (fun h ↦ absurd h hkm_ne), hl_m]
  rw [hfirst_m, rotateVertex_add] at hget_u'
  have hsum_idx : i + 1 + j + 1 + idx_u = d + (i + 1 + j₁) := by omega
  have hu_rot : u = rotateVertex (keyAt n k m hm) (i + 1 + j₁) := by
    rw [← hget_u', hsum_idx, ← rotateVertex_add, rotateVertex_rotPeriod]
  rw [hu_rot, val_rotateVertex, hkm_val]
  have hrep_split : List.replicate (i + 1 + j) (0 : Fin k) =
      List.replicate (i + 1 + j₁) 0 ++ List.replicate j₂ 0 := by
    rw [← List.replicate_add, show i + 1 + j₁ + j₂ = i + 1 + j by omega]
  rw [hrep_split, List.append_assoc]
  have hrot := List.rotate_append_length_eq (List.replicate (i + 1 + j₁) (0 : Fin k))
    (List.replicate j₂ 0 ++ w)
  simp only [List.length_replicate] at hrot
  rw [hrot, List.append_assoc]

private lemma eq_replicate_zero_append_not_head_zero {k : ℕ} [NeZero k] (xs : List (Fin k)) :
    ∃ (j : ℕ) (w : List (Fin k)),
      xs = List.replicate j 0 ++ w ∧ (w = [] ∨ ∃ h : w ≠ [], w.head h ≠ 0) := by
  induction xs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      obtain ⟨j, w, ht, hw⟩ := ih
      exact ⟨j + 1, w, by rw [ht, List.replicate_succ, List.cons_append], hw⟩
    · exact ⟨0, a :: t, rfl, Or.inr ⟨List.cons_ne_nil a t, by simp [ha]⟩⟩

private lemma exists_minimal_countP_prefix {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (c : ℕ), c ≤ xs.countP p →
      ∃ u₁ u₂ : List α, xs = u₁ ++ u₂ ∧ u₁.countP p = c ∧
        (∀ q : List α, q <+: u₁ → q.countP p = c → q = u₁)
  | xs, 0, _ => ⟨[], xs, rfl, rfl, fun q hq _ ↦ List.prefix_nil.mp hq⟩
  | [], c + 1, hle => by simp at hle
  | a :: xs, c + 1, hle => by
    by_cases hpa : p a = true
    · have hle' : c ≤ xs.countP p := by
        simp only [List.countP_cons, hpa, ↓reduceIte] at hle
        omega
      obtain ⟨u₁, u₂, heq, hcnt, hmin⟩ := exists_minimal_countP_prefix p xs c hle'
      refine ⟨a :: u₁, u₂, by rw [heq, List.cons_append], ?_, fun q hq hqc ↦ ?_⟩
      · simp [hpa, hcnt]
      · rcases q with _ | ⟨b, q'⟩
        · simp at hqc
        · obtain ⟨rfl, hq'⟩ := List.cons_prefix_cons.mp hq
          simp only [List.countP_cons, hpa, ↓reduceIte] at hqc
          congr 1
          exact hmin q' hq' (by omega)
    · have hpa_f : p a = false := Bool.eq_false_iff.mpr hpa
      have hle' : c + 1 ≤ xs.countP p := by
        simp only [List.countP_cons, hpa_f, Bool.false_eq_true, ↓reduceIte] at hle
        omega
      obtain ⟨u₁, u₂, heq, hcnt, hmin⟩ := exists_minimal_countP_prefix p xs (c + 1) hle'
      refine ⟨a :: u₁, u₂, by rw [heq, List.cons_append], ?_, fun q hq hqc ↦ ?_⟩
      · simp [hpa_f, hcnt]
      · rcases q with _ | ⟨b, q'⟩
        · simp at hqc
        · obtain ⟨rfl, hq'⟩ := List.cons_prefix_cons.mp hq
          simp only [List.countP_cons, hpa_f, Bool.false_eq_true, ↓reduceIte] at hqc
          congr 1
          exact hmin q' hq' (by omega)

private lemma keyAt_of_isOneEmbedded (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {r m : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (himm : IsImmediatelyEmbedded n k hn hk r m hr hm)
    {u v : List (Fin k)} (hkr : (keyAt n k r hr).val = u ++ v)
    (hu_cnt : u.countP (fun a ↦ decide (a ≠ 0)) = 1)
    (hu_min : ∀ p, p <+: u → p.countP (fun a ↦ decide (a ≠ 0)) = 1 → p = u) :
    (keyAt n k m hm).val = List.replicate u.length 0 ++ v := by
  have hu_ne : u ≠ [] := by
    intro h0
    simp [h0] at hu_cnt
  have hu_last : u.getLast hu_ne ≠ 0 := by
    intro h0
    have hdrop := hu_min u.dropLast (List.dropLast_prefix u) (by
      have hsplit := (List.dropLast_append_getLast hu_ne).symm
      have hcnt := congrArg (List.countP (fun a : Fin k ↦ decide (a ≠ 0))) hsplit
      have h0_cnt : ([u.getLast hu_ne]).countP (fun a : Fin k ↦ decide (a ≠ 0)) = 0 := by
        simp [h0]
      rw [List.countP_append, h0_cnt, Nat.add_zero] at hcnt
      exact hcnt.symm.trans hu_cnt)
    have hlen := congrArg List.length hdrop
    rw [List.length_dropLast] at hlen
    have hpos := List.length_pos_of_ne_nil hu_ne
    omega
  have hdrop_rep : u.dropLast = List.replicate (u.length - 1) 0 := by
    have hsplit := (List.dropLast_append_getLast hu_ne).symm
    have hcnt := congrArg (List.countP (fun a : Fin k ↦ decide (a ≠ 0))) hsplit
    have h1_cnt : ([u.getLast hu_ne]).countP (fun a : Fin k ↦ decide (a ≠ 0)) = 1 := by
      simp [hu_last]
    rw [List.countP_append, h1_cnt, hu_cnt] at hcnt
    have hzero : u.dropLast.countP (fun a : Fin k ↦ decide (a ≠ 0)) = 0 := by omega
    refine List.eq_replicate_iff.mpr ⟨List.length_dropLast, fun a ha ↦ ?_⟩
    by_contra ha0
    have hpos : 0 < u.dropLast.countP (fun a ↦ decide (a ≠ 0)) :=
      List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true ha0⟩
    omega
  have hu_last_pos : 0 < (u.getLast hu_ne).1 :=
    Nat.pos_of_ne_zero (fun h ↦ hu_last (Fin.ext h))
  let σ : Fin k := ⟨(u.getLast hu_ne).1 - 1, by omega⟩
  have hσ : σ.1 + 1 < k := by change (u.getLast hu_ne).1 - 1 + 1 < k; omega
  have hlast_eq : (⟨σ.1 + 1, hσ⟩ : Fin k) = u.getLast hu_ne :=
    Fin.ext (by change (u.getLast hu_ne).1 - 1 + 1 = (u.getLast hu_ne).1; omega)
  have hu_eq : u = List.replicate (u.length - 1) 0 ++ [⟨σ.1 + 1, hσ⟩] := by
    conv_lhs => rw [← List.dropLast_append_getLast hu_ne, hdrop_rep, ← hlast_eq]
  obtain ⟨j, w, hv_eq, hw⟩ := eq_replicate_zero_append_not_head_zero v
  have hkr' : (keyAt n k r hr).val =
      List.replicate (u.length - 1) 0 ++ ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ w) := by
    conv_lhs => rw [hkr, hu_eq, hv_eq, List.append_assoc, List.singleton_append]
  have hres := (keyAt_and_suffix_of_immediatelyEmbedded n k hn himm hkr' hw).1
  have hlen_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  rw [hres, show u.length - 1 + 1 + j = u.length + j by omega, List.replicate_add,
    List.append_assoc, ← hv_eq]

/-- If `C_r` is `t`-embedded in `C_m` and `key_r = u ++ v` where `u` is the minimal prefix of
`key_r` containing `t` nonzero symbols, then `key_m = 0^{|u|} ++ v`. -/
theorem keyAt_of_isTEmbedded (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {t r m : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (htemb : IsTEmbedded n k hn NeZero.one_le t r m hr hm)
    {u v : List (Fin k)} (hkr : (keyAt n k r hr).val = u ++ v)
    (hu_cnt : u.countP (fun a ↦ decide (a ≠ 0)) = t)
    (hu_min : ∀ p, p <+: u → p.countP (fun a ↦ decide (a ≠ 0)) = t → p = u) :
    (keyAt n k m hm).val = List.replicate u.length 0 ++ v := by
  have hk : 1 ≤ k := NeZero.one_le
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htemb.pos)
  induction s generalizing r m u v with
  | zero =>
    rw [isTEmbedded_one_iff] at htemb
    exact keyAt_of_isOneEmbedded n k hn hk htemb hkr hu_cnt hu_min
  | succ s ih =>
    obtain ⟨l, hl, htl, hlm⟩ := (isTEmbedded_succ_iff (Nat.succ_pos s)).mp htemb
    let p : Fin k → Bool := fun a ↦ decide (a ≠ 0)
    obtain ⟨u₁, u₂, hu_eq, hu₁_cnt, hu₁_min⟩ :=
      exists_minimal_countP_prefix p u (s + 1) (by rw [hu_cnt]; omega)
    have hkl : (keyAt n k l hl).val = List.replicate u₁.length 0 ++ (u₂ ++ v) :=
      ih (by rw [hkr, hu_eq, List.append_assoc]) htl hu₁_cnt hu₁_min
    have hu₂_cnt : u₂.countP p = 1 := by
      have h1 := congrArg (List.countP p) hu_eq
      rw [hu_cnt, List.countP_append, hu₁_cnt] at h1
      omega
    have hu₂_min : ∀ q, q <+: u₂ → q.countP p = 1 → q = u₂ := by
      intro q hq hq_cnt
      have hpref : u₁ ++ q <+: u := by
        rcases hq with ⟨rest, rfl⟩
        exact ⟨rest, by rw [hu_eq, List.append_assoc]⟩
      have hcnt_q : (u₁ ++ q).countP p = s + 2 := by
        rw [List.countP_append, hu₁_cnt, hq_cnt]
      have heq := hu_min (u₁ ++ q) hpref hcnt_q
      rw [hu_eq] at heq
      exact List.append_cancel_left heq
    let u' := List.replicate u₁.length (0 : Fin k) ++ u₂
    have hrep_cnt : (List.replicate u₁.length (0 : Fin k)).countP p = 0 := by simp [p]
    have hu'_cnt : u'.countP p = 1 := by
      rw [show u' = List.replicate u₁.length (0 : Fin k) ++ u₂ from rfl,
        List.countP_append, hrep_cnt, Nat.zero_add, hu₂_cnt]
    have hu'_min : ∀ q, q <+: u' → q.countP p = 1 → q = u' := by
      intro q hq hq_cnt
      rcases hq with ⟨rest, hrest⟩
      by_cases hlen : q.length ≤ u₁.length
      · have hq_take : q = (List.replicate u₁.length (0 : Fin k)).take q.length := by
          have h1 := congrArg (List.take q.length) hrest
          rw [List.take_left, List.take_append_of_le_length (by simpa using hlen)] at h1
          exact h1
        have hq_rep : q = List.replicate q.length (0 : Fin k) :=
          hq_take.trans (by rw [List.take_replicate, Nat.min_eq_left hlen])
        have hcnt0 : q.countP p = 0 := by rw [hq_rep]; simp [p]
        omega
      · have hlen' : u₁.length ≤ q.length := by omega
        have hq_take : q.take u₁.length = List.replicate u₁.length (0 : Fin k) := by
          have h1 := congrArg (List.take u₁.length) hrest
          rw [List.take_append_of_le_length hlen', List.take_left' (by simp)] at h1
          exact h1
        have hq_drop : q.drop u₁.length <+: u₂ := by
          refine ⟨rest, ?_⟩
          have h1 := congrArg (List.drop u₁.length) hrest
          rw [List.drop_append_of_le_length hlen', List.drop_left' (by simp)] at h1
          exact h1
        have hq_split := (List.take_append_drop u₁.length q).symm
        rw [hq_take] at hq_split
        have hq_drop_cnt : (q.drop u₁.length).countP p = 1 := by
          have h1 := congrArg (List.countP p) hq_split
          rw [hq_cnt, List.countP_append, hrep_cnt, Nat.zero_add] at h1
          exact h1.symm
        have hq_drop_eq := hu₂_min (q.drop u₁.length) hq_drop hq_drop_cnt
        rw [hq_split, hq_drop_eq]
    have hkm_res := keyAt_of_isOneEmbedded n k hn hk hlm
      (by simpa [u', List.append_assoc] using hkl) hu'_cnt hu'_min
    have hu'_len : u'.length = u.length := by
      simp only [u', List.length_append, List.length_replicate, hu_eq]
    rwa [hu'_len] at hkm_res

private lemma count_zero_add_countP_ne_zero {k : ℕ} [NeZero k] (xs : List (Fin k)) :
    xs.count 0 + xs.countP (fun a ↦ decide (a ≠ 0)) = xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      have h0 : decide ((0 : Fin k) ≠ 0) = false := by simp
      rw [List.count_cons_self, List.countP_cons, h0]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons]
      omega
    · have h0 : (a == (0 : Fin k)) = false := beq_false_of_ne ha
      have h1 : decide (a ≠ 0) = true := decide_eq_true ha
      rw [List.count_cons, h0, List.countP_cons, h1]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons]
      omega

private lemma count_zero_keyAt_of_immediatelyEmbedded (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {r m : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (himm : IsImmediatelyEmbedded n k hn hk r m hr hm) :
    1 < (keyAt n k r hr).val.countP (fun a ↦ decide (a ≠ 0)) ∧
      (keyAt n k m hm).val.count 0 = (keyAt n k r hr).val.count 0 + 1 := by
  have hm_pos : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
    have hemb := himm.isCycleEmbedded
    rw [isCycleEmbedded_iff, keyAt_zero_allZeroVertex, firstOfKey_allZeroVertex,
      lastOfKey_allZeroVertex] at hemb
    exact (hemb.1.trans hnd (listLt_of_listLe_of_listLt hnd hemb.2.1 hemb.2.2)).irrefl hnd _
  have hkr_ne : keyAt n k r hr ≠ allZeroVertex (Fin k) n :=
    keyAt_ne_allZero_of_pos (by have := himm.lt; omega) hr
  have hkm_ne : keyAt n k m hm ≠ allZeroVertex (Fin k) n := keyAt_ne_allZero_of_pos hm_pos hm
  obtain ⟨σ, hσ, tail, _, hkr_rep⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkr_ne
  obtain ⟨j, w, htail, hw⟩ := eq_replicate_zero_append_not_head_zero tail
  set i := leadingZeros (keyAt n k r hr)
  have hkr' : (keyAt n k r hr).val =
      List.replicate i 0 ++ ⟨σ.1 + 1, hσ⟩ :: (List.replicate j 0 ++ w) := by
    rwa [htail] at hkr_rep
  have hkm_val := (keyAt_and_suffix_of_immediatelyEmbedded n k hn himm hkr' hw).1
  have hw_ne : w ≠ [] := by
    intro hw0
    subst hw0
    apply hkm_ne
    ext1
    rw [hkm_val, List.append_nil, val_allZeroVertex]
    have hlen := congrArg List.length hkm_val
    rw [(keyAt n k m hm).length_val, List.length_append, List.length_replicate,
      List.length_nil] at hlen
    rw [show i + 1 + j = n by omega]
  rcases w with _ | ⟨a, rest⟩
  · exact absurd rfl hw_ne
  · have ha : a ≠ 0 := by
      rcases hw with h0 | ⟨_, hne⟩
      · exact absurd h0 hw_ne
      · simpa using hne
    have hσ_ne : (⟨σ.1 + 1, hσ⟩ : Fin k) ≠ 0 := fun h ↦ by
      have h1 := congrArg Fin.val h
      simp at h1
    have hnz_gt : 1 < (keyAt n k r hr).val.countP (fun x ↦ decide (x ≠ 0)) := by
      rw [hkr']
      simp only [List.countP_append, List.countP_cons, List.countP_replicate,
        decide_eq_true hσ_ne, decide_eq_true ha, ↓reduceIte]
      omega
    have hcnt0 : (keyAt n k m hm).val.count 0 = (keyAt n k r hr).val.count 0 + 1 := by
      have h0_σ : (⟨σ.1 + 1, hσ⟩ == (0 : Fin k)) = false := beq_false_of_ne hσ_ne
      rw [hkm_val, hkr']
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        List.count_cons, h0_σ, Bool.false_eq_true]
      omega
    exact ⟨hnz_gt, hcnt0⟩

/-- If `C_r` is `t`-embedded in `C_m`, then `key_r` has strictly more than `t` nonzero entries
and `key_m` contains `t` more zeros than `key_r`. -/
lemma count_zero_keyAt_of_isTEmbedded (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    {t r m : ℕ} {hr : r < keyWordCount n k} {hm : m < keyWordCount n k}
    (htemb : IsTEmbedded n k hn NeZero.one_le t r m hr hm) :
    t < (keyAt n k r hr).val.countP (fun a ↦ decide (a ≠ 0)) ∧
      (keyAt n k m hm).val.count 0 = (keyAt n k r hr).val.count 0 + t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htemb.pos)
  induction s generalizing r m with
  | zero =>
    rw [isTEmbedded_one_iff] at htemb
    exact count_zero_keyAt_of_immediatelyEmbedded n k hn NeZero.one_le htemb
  | succ s ih =>
    obtain ⟨l, hl, htl, hlm⟩ := (isTEmbedded_succ_iff (Nat.succ_pos s)).mp htemb
    have h1 := ih htl
    have hbase := count_zero_keyAt_of_immediatelyEmbedded n k hn NeZero.one_le hlm
    have hsum_r := count_zero_add_countP_ne_zero (keyAt n k r hr).val
    have hsum_l := count_zero_add_countP_ne_zero (keyAt n k l hl).val
    rw [(keyAt n k r hr).length_val] at hsum_r
    rw [(keyAt n k l hl).length_val] at hsum_l
    omega

end KeyWordNesting

end Papers.arxiv_2104_02999
