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

public import Papers.arxiv_2104_02999.CycleJoining

/-!
# Cycle Progression and the Infinite Cycle-Joining Sequence

This module formalizes Section 3.2 (``) of Amram, Rubin, and Weiss
(`arXiv:2104.02999v1`), proving the cycle-ordering lemmas (``,
``), the progression property `first(C_m) < first(C_r)` for `m < r`
(``), prefix stability of `D(n, k)` into `D(n, k + 1)`, and the
resulting infinite `n`-De Bruijn sequence `D(n)` over `ℕ` (``).

## Main declarations

- `Papers.arxiv_2104_02999.listLt_cycleJoiningStage_mono`,
  `Papers.arxiv_2104_02999.listLt_cycleJoiningSeq_of_stage`,
  `Papers.arxiv_2104_02999.listLt_cycleAt_of_listLt`:
  monotonicity of precedence across cycle-joining stages and preservation of intra-cycle order.
- `Papers.arxiv_2104_02999.listLt_suffix_zeros`:
  Lemma (``): `0^p σ w 0^{l - p} < σ w 0^l` for `0 < p ≤ l`.
- `Papers.arxiv_2104_02999.cycleAt_lt_of_suffix_eq`:
  Lemma (``): all elements of `C_r` (`key_r = z σ w`, `z ≠ 0^l`)
  precede `σ w 0^l` in `D(n, k)`.
- `Papers.arxiv_2104_02999.firstOfKey_strictMono`:
  Proposition (``): `first(C_m) < first(C_r)` whenever `m < r`.
- `Papers.arxiv_2104_02999.map_castSuccVertex_cycleJoiningSeq_prefix`,
  `Papers.arxiv_2104_02999.infCycleJoining`,
  `Papers.arxiv_2104_02999.infCycleJoining_isInfDeBruijnSeq`:
  alphabet prefix stability and Theorem (``).

## Source correspondence

Corresponds to Section 3.2 (``, ``,
``, ``, ``)
of `Cycle-joining.tex` (`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Stage Monotonicity and Intra-Cycle Order -/

section StageOrder

lemma sublist_cycleJoiningAux_of_le {n k : ℕ} [NeZero k] (m₁ m₂ : ℕ)
    (hle : m₁ ≤ m₂) (hm₂ : m₂ < keyWordCount n k) :
    List.Sublist (cycleJoiningAux n k m₁) (cycleJoiningAux n k m₂) := by
  induction hle with
  | refl => exact List.Sublist.refl _
  | @step m₂ hle' ih =>
    have hlt : m₂ + 1 < keyWordCount n k := hm₂
    rw [cycleJoiningAux_succ_of_lt hlt]
    exact (ih (Nat.lt_of_succ_lt hlt)).trans (sublist_insertAfter _ _ _)

lemma listLt_cycleJoiningStage_mono {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₁ : m₁ < keyWordCount n k) (hm₂ : m₂ < keyWordCount n k)
    {u v : DeBruijnVertex (Fin k) n} (h : listLt (cycleJoiningStage n k hn hk m₁ hm₁) u v) :
    listLt (cycleJoiningStage n k hn hk m₂ hm₂) u v := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [cycleJoiningStage_def] at h ⊢
  exact listLt_cycleJoiningAux_mono m₁ m₂ hle h

lemma listLt_cycleJoiningSeq_of_stage {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : m < keyWordCount n k) {u v : DeBruijnVertex (Fin k) n}
    (h : listLt (cycleJoiningStage n k hn hk m hm) u v) :
    listLt (cycleJoiningSeq n k hn hk) u v :=
  listLt_cycleJoiningStage_mono hn hk (Nat.le_sub_one_of_lt hm) hm
    (Nat.sub_lt (keyWordCount_pos n k hk) Nat.one_pos) h

private lemma listLt_insertAfter_right_right {α : Type*} [DecidableEq α] {L C : List α} {x u v : α}
    (hnd : L.Nodup) (hx : x ∈ L) (huv : listLt C u v) :
    listLt (insertAfter L x C) u v := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  rw [insertAfter_eq_of_eq_append hnd rfl]
  rcases huv with ⟨i, j, hi, hj, rfl, rfl, hij⟩
  have hpi : p.length + 1 + i < (p ++ x :: (C ++ s)).length := by simp; omega
  have hpj : p.length + 1 + j < (p ++ x :: (C ++ s)).length := by simp; omega
  refine ⟨p.length + 1 + i, p.length + 1 + j, hpi, hpj, ?_, ?_, by omega⟩
  · rw [List.getElem_append_right (by omega)]
    have hidx : p.length + 1 + i - p.length = i + 1 := by omega
    simp only [hidx, List.getElem_cons_succ]
    exact List.getElem_append_left hi
  · rw [List.getElem_append_right (by omega)]
    have hidx : p.length + 1 + j - p.length = j + 1 := by omega
    simp only [hidx, List.getElem_cons_succ]
    exact List.getElem_append_left hj

lemma listLt_cycleAt_of_listLt {n k m : ℕ} [NeZero k] (hn : 1 ≤ n) (hm : m < keyWordCount n k)
    {u v : DeBruijnVertex (Fin k) n} (huv : listLt (cycleAt n k m hm) u v) :
    listLt (cycleJoiningSeq n k hn NeZero.one_le) u v := by
  have hk : 1 ≤ k := NeZero.one_le
  rcases m with _ | m'
  · rcases huv with ⟨i, j, hi, hj, _⟩
    rw [cycleAt_def, keyAt_zero_allZeroVertex, cycleOfKey_allZeroVertex k n hn,
      List.length_singleton] at hi hj
    omega
  · have hm' : m' < keyWordCount n k := Nat.lt_of_succ_lt hm
    have hnd_m' := cycleJoiningStage_nodup n k hn hk m' hm'
    have hpred_mem := predOfKey_mem_cycleJoiningStage n k hn m' hm
    rw [cycleJoiningStage_def] at hnd_m' hpred_mem
    refine listLt_cycleJoiningSeq_of_stage hn hk hm ?_
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hm]
    exact listLt_insertAfter_right_right hnd_m' hpred_mem huv

end StageOrder

/-! ### Cycle-Ordering Lemmas and Progression Property -/

section CycleOrdering

private lemma leadingZeros_le_of_eq_replicate_append {k n l : ℕ} [NeZero k]
    {u : DeBruijnVertex (Fin k) n} {w : List (Fin k)}
    (hu : u.val = List.replicate l 0 ++ w) : l ≤ leadingZeros u := by
  by_cases h0 : u = allZeroVertex (Fin k) n
  · subst h0
    rw [leadingZeros_allZeroVertex]
    have hlen := congrArg List.length hu
    simp only [val_allZeroVertex, List.length_replicate, List.length_append] at hlen
    omega
  · obtain ⟨σ, hσ, w', _, hu'⟩ := exists_eq_replicate_zero_cons_of_ne_allZero h0
    by_contra hlt
    have hlt' : leadingZeros u < l := by omega
    have hget1 : u.val[leadingZeros u]'(by rw [u.length_val]; omega) = 0 := by
      have hlen1 : leadingZeros u < (List.replicate l (0 : Fin k)).length := by
        simpa using hlt'
      have h1 : (List.replicate l (0 : Fin k) ++ w)[leadingZeros u]'(by simp; omega) = 0 := by
        rw [List.getElem_append_left hlen1, List.getElem_replicate]
      simpa only [hu] using h1
    have hget2 : u.val[leadingZeros u]'(by rw [u.length_val]; omega) = ⟨σ.1 + 1, hσ⟩ := by
      have h1 : (List.replicate (leadingZeros u) (0 : Fin k) ++
          ⟨σ.1 + 1, hσ⟩ :: w')[leadingZeros u]'(by simp) = ⟨σ.1 + 1, hσ⟩ := by
        rw [List.getElem_append_right (by simp)]
        simp
      simpa only [hu'] using h1
    have hcontr := congrArg Fin.val (hget1.symm.trans hget2)
    simp at hcontr

private lemma rotateVertex_eq_cycleOfKey_getElem {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    {u : DeBruijnVertex (Fin k) n} (hne : u ≠ allZeroVertex (Fin k) n)
    (s : ℕ) (hs : s ≤ leadingZeros u) :
    ∃ (idx : ℕ) (hidx : idx < (cycleOfKey u).length),
      idx = rotPeriod u - 1 - (leadingZeros u - s) ∧
      (cycleOfKey u)[idx]'hidx = rotateVertex u s := by
  obtain ⟨τ, hτ, w', hl'_lt, hu'⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hne
  set l' := leadingZeros u
  set d := rotPeriod u
  have hd_pos : 0 < d := rotPeriod_pos hn u
  have hl'_lt_d : l' < d := leadingZeros_lt_rotPeriod hne
  have hd_dvd : d ∣ n := rotPeriod_dvd_length hn u
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
  have hn_eq : n = l' + 1 + w'.length := by
    have hlen := congrArg List.length hu'
    simp only [u.length_val, List.length_append, List.length_replicate,
      List.length_cons] at hlen
    omega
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

/-- For any nonzero key-word `0^l σ w ≠ 0^n` and `0 < p ≤ l`, `0^p σ w 0^{l - p}` precedes
`σ w 0^l` in `D(n, k)`. -/
theorem listLt_suffix_zeros (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    (m : ℕ) (hm : m < keyWordCount n k) (l p : ℕ) (hp0 : 0 < p) (hpl : p ≤ l)
    (σ : Fin k) (w : List (Fin k))
    (hkey : (keyAt n k m hm).val = List.replicate l 0 ++ σ :: w)
    (hne : keyAt n k m hm ≠ allZeroVertex (Fin k) n)
    (h1 : (List.replicate p (0 : Fin k) ++ σ :: w ++ List.replicate (l - p) 0).length = n)
    (h2 : (σ :: w ++ List.replicate l (0 : Fin k)).length = n) :
    listLt (cycleJoiningSeq n k hn NeZero.one_le)
      (DeBruijnVertex.mk (List.replicate p 0 ++ σ :: w ++ List.replicate (l - p) 0) h1)
      (DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) h2) := by
  have hk : 1 ≤ k := NeZero.one_le
  set keyM := keyAt n k m hm
  have hl_le : l ≤ leadingZeros keyM := leadingZeros_le_of_eq_replicate_append hkey
  obtain ⟨idx₁, hidx₁, hidx₁_eq, hget₁⟩ :=
    rotateVertex_eq_cycleOfKey_getElem hn hne (l - p) (by omega)
  obtain ⟨idx₂, hidx₂, hidx₂_eq, hget₂⟩ :=
    rotateVertex_eq_cycleOfKey_getElem hn hne l hl_le
  have hidx_lt : idx₁ < idx₂ := by
    have hl'_lt_d : leadingZeros keyM < rotPeriod keyM := leadingZeros_lt_rotPeriod hne
    omega
  have hv₁ : rotateVertex keyM (l - p) =
      DeBruijnVertex.mk (List.replicate p 0 ++ σ :: w ++ List.replicate (l - p) 0) h1 := by
    ext1
    have hsplit : List.replicate l (0 : Fin k) =
        List.replicate (l - p) 0 ++ List.replicate p 0 := by
      rw [← List.replicate_add, Nat.sub_add_cancel hpl]
    rw [val_rotateVertex, DeBruijnVertex.val_mk, hkey, hsplit, List.append_assoc]
    have hrot := List.rotate_append_length_eq (List.replicate (l - p) (0 : Fin k))
      (List.replicate p 0 ++ σ :: w)
    simp only [List.length_replicate] at hrot
    exact hrot
  have hv₂ : rotateVertex keyM l =
      DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) h2 := by
    ext1
    rw [val_rotateVertex, DeBruijnVertex.val_mk, hkey]
    have hrot := List.rotate_append_length_eq (List.replicate l (0 : Fin k)) (σ :: w)
    simp only [List.length_replicate] at hrot
    rw [hrot, List.cons_append]
  have hcyc : listLt (cycleAt n k m hm)
      (DeBruijnVertex.mk (List.replicate p 0 ++ σ :: w ++ List.replicate (l - p) 0) h1)
      (DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) h2) := by
    rw [cycleAt_def]
    exact ⟨idx₁, idx₂, hidx₁, hidx₂, hget₁.trans hv₁, hget₂.trans hv₂, hidx_lt⟩
  exact listLt_cycleAt_of_listLt hn hm hcyc

private def evalBaseK (k : ℕ) (xs : List (Fin k)) : ℕ :=
  xs.foldl (fun acc a ↦ acc * k + a.1) 0

private lemma evalBaseK_cons (k : ℕ) (a : Fin k) (xs : List (Fin k)) :
    evalBaseK k (a :: xs) = a.1 * k ^ xs.length + evalBaseK k xs := by
  have hgen : ∀ (init : ℕ) (ys : List (Fin k)),
      ys.foldl (fun acc x ↦ acc * k + x.1) init =
        init * k ^ ys.length + ys.foldl (fun acc x ↦ acc * k + x.1) 0 := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (init * k + y.1), ih (0 * k + y.1), Nat.zero_mul, Nat.zero_add,
        Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]
  simpa [evalBaseK] using hgen a.1 xs

private lemma evalBaseK_lt_pow (k : ℕ) (xs : List (Fin k)) : evalBaseK k xs < k ^ xs.length := by
  induction xs with
  | nil => simp [evalBaseK]
  | cons a xs ih =>
    rw [evalBaseK_cons, List.length_cons, Nat.pow_succ']
    have ha : a.1 + 1 ≤ k := a.2
    have hmul : (a.1 + 1) * k ^ xs.length ≤ k * k ^ xs.length := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private lemma evalBaseK_lt_of_lex {k : ℕ} :
    ∀ {xs ys : List (Fin k)}, xs.length = ys.length → List.Lex (· < ·) xs ys →
      evalBaseK k xs < evalBaseK k ys
  | [], [], _, h => by cases h
  | a :: xs, b :: ys, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [evalBaseK_cons, evalBaseK_cons, hlen]
    cases h with
    | rel hab =>
      have h1 : evalBaseK k xs < k ^ ys.length := hlen ▸ evalBaseK_lt_pow k xs
      have ha1 : a.1 + 1 ≤ b.1 := hab
      have hmul : (a.1 + 1) * k ^ ys.length ≤ b.1 * k ^ ys.length := Nat.mul_le_mul_right _ ha1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    | cons hrest =>
      exact Nat.add_lt_add_left (evalBaseK_lt_of_lex hlen hrest) _

private lemma exists_split_first_nonzero {k : ℕ} [NeZero k] :
    ∀ (z : List (Fin k)), z ≠ List.replicate z.length 0 →
      ∃ (t : ℕ) (τ : Fin k) (hτ : τ.1 + 1 < k) (y : List (Fin k)),
        z = List.replicate t 0 ++ ⟨τ.1 + 1, hτ⟩ :: y
  | [], hne => absurd rfl hne
  | a :: tail, hne => by
    by_cases ha : a = 0
    · subst ha
      have htail : tail ≠ List.replicate tail.length 0 := fun h ↦
        hne (by rw [h]; simp only [List.length_cons, List.length_replicate, List.replicate_succ])
      obtain ⟨t, τ, hτ, y, heq⟩ := exists_split_first_nonzero tail htail
      exact ⟨t + 1, τ, hτ, y, by rw [heq, List.replicate_succ, List.cons_append]⟩
    · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha (Fin.ext h))
      let τ : Fin k := ⟨a.1 - 1, by omega⟩
      have hτ : τ.1 + 1 < k := by change a.1 - 1 + 1 < k; omega
      have ha_eq : (⟨τ.1 + 1, hτ⟩ : Fin k) = a := Fin.ext (by change a.1 - 1 + 1 = a.1; omega)
      exact ⟨0, τ, hτ, tail, by simp [ha_eq]⟩

private lemma ne_allZero_of_suffix_and_keyWord {n k l : ℕ} [NeZero k]
    {km kr : DeBruijnVertex (Fin k) n} (hkr : IsKeyWord kr) (σ : Fin k) (w z : List (Fin k))
    (hkm_eq : km.val = List.replicate l 0 ++ σ :: w)
    (hkr_eq : kr.val = z ++ σ :: w) (hz_ne : z ≠ List.replicate z.length 0) :
    km ≠ allZeroVertex (Fin k) n := by
  intro hkm0
  have hkm_rep : List.replicate l (0 : Fin k) ++ σ :: w = List.replicate n 0 := by
    simpa [val_allZeroVertex] using hkm_eq.symm.trans (congrArg DeBruijnVertex.val hkm0)
  have hkr_ne : kr ≠ allZeroVertex (Fin k) n := by
    intro hkr0
    have hkr_rep : z ++ σ :: w = List.replicate n 0 := by
      simpa [val_allZeroVertex] using hkr_eq.symm.trans (congrArg DeBruijnVertex.val hkr0)
    apply hz_ne
    refine List.eq_replicate_iff.mpr ⟨rfl, fun a ha ↦ ?_⟩
    exact List.eq_of_mem_replicate (hkr_rep ▸ List.mem_append_left _ ha)
  have hne_nil : kr.val ≠ [] := fun h0 ↦ by simp [h0] at hkr_eq
  have hlast_nz := getLast_ne_zero_of_isKeyWord hkr hkr_ne hne_nil
  have hsw_ne : (σ :: w) ≠ [] := List.cons_ne_nil σ w
  have hlast_kr : kr.val.getLast hne_nil = (σ :: w).getLast hsw_ne := by
    simp_rw [hkr_eq]
    exact List.getLast_append_of_ne_nil _ hsw_ne
  have hmem_km : (σ :: w).getLast hsw_ne ∈ List.replicate n (0 : Fin k) := by
    rw [← hkm_rep]
    exact List.mem_append_right _ (List.getLast_mem hsw_ne)
  exact hlast_nz (hlast_kr.trans (List.eq_of_mem_replicate hmem_km))

private lemma keyAt_lt_of_prefix_zero_lt {n k l m r : ℕ} [NeZero k]
    (hm : m < keyWordCount n k) (hr : r < keyWordCount n k)
    (σ : Fin k) (w z : List (Fin k))
    (hkm : (keyAt n k m hm).val = List.replicate l 0 ++ σ :: w)
    (hkr : (keyAt n k r hr).val = z ++ σ :: w)
    (hz_len : z.length = l) (hz_ne : z ≠ List.replicate l 0) :
    m < r := by
  have hlt_z : colexLT (List.replicate l (0 : Fin k)) z := by
    simpa [val_allZeroVertex] using
      allZeroVertex_vertexColexLT (k := k) (n := l) (v := DeBruijnVertex.mk z hz_len)
        (fun h ↦ hz_ne (congrArg DeBruijnVertex.val h))
  obtain ⟨y₁, y₂, a, b, x, hy₁, hy₂, hab⟩ :=
    (colexLT_iff_exists_of_length_eq (by simp [hz_len])).mp hlt_z
  have hlt_v : vertexColexLT (keyAt n k m hm) (keyAt n k r hr) := by
    rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq
      (by rw [(keyAt n k m hm).length_val, (keyAt n k r hr).length_val])]
    exact ⟨y₁, y₂, a, b, x ++ σ :: w,
      by simp [hkm, hy₁, List.append_assoc], by simp [hkr, hy₂, List.append_assoc], hab⟩
  exact (vertexColexLT_keyAt_iff hm hr).mp hlt_v

private lemma lex_lt_of_getElem {α : Type*} [LT α] :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (∃ i : ℕ, ∃ hi₁ : i < l₁.length, ∃ hi₂ : i < l₂.length,
        (∀ j : ℕ, ∀ hj : j < i, l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) ∧
        l₁[i]'hi₁ < l₂[i]'hi₂) →
      List.Lex (· < ·) l₁ l₂
  | [], [], _, ⟨_, hi₁, _⟩ => by simp at hi₁
  | a :: s₁, b :: s₂, hlen, ⟨i, hi₁, hi₂, heq, hlt⟩ => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases i with _ | i'
    · exact List.Lex.rel hlt
    · have ha : a = b := heq 0 (Nat.zero_lt_succ i')
      subst ha
      exact List.Lex.cons (lex_lt_of_getElem hlen ⟨i', Nat.lt_of_succ_lt_succ hi₁,
        Nat.lt_of_succ_lt_succ hi₂, fun j hj ↦ heq (j + 1) (Nat.succ_lt_succ hj), hlt⟩)

private lemma lex_asymm {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₁ → False
  | _, _, .rel hab, .rel hba => lt_asymm hab hba
  | _, _, .rel hab, .cons _ => lt_irrefl _ hab
  | _, _, .cons _, .rel hba => lt_irrefl _ hba
  | _, _, .cons h1', .cons h2' => lex_asymm h1' h2'

private lemma cycleAt_lt_of_suffix_eq_aux (n k : ℕ) [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∀ (N : ℕ) (m r : ℕ) (hm : m < keyWordCount n k) (hr : r < keyWordCount n k)
      (l : ℕ) (σ : Fin k) (w z : List (Fin k)),
      (keyAt n k m hm).val = List.replicate l 0 ++ σ :: w →
      (keyAt n k r hr).val = z ++ σ :: w →
      z.length = l →
      z ≠ List.replicate l 0 →
      evalBaseK k z = N →
      ∀ u : DeBruijnVertex (Fin k) n, u ∈ cycleAt n k r hr →
        ∀ (ht : (σ :: w ++ List.replicate l (0 : Fin k)).length = n),
        listLt (cycleJoiningSeq n k hn hk) u
          (DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) ht) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m r hm hr l σ w z hkm hkr hz_len hz_ne rfl u hu ht
    have hkm_ne : keyAt n k m hm ≠ allZeroVertex (Fin k) n :=
      ne_allZero_of_suffix_and_keyWord (isKeyWord_keyAt n k r hr) σ w z hkm hkr
        (hz_len ▸ hz_ne)
    have hmr : m < r := keyAt_lt_of_prefix_zero_lt hm hr σ w z hkm hkr hz_len hz_ne
    obtain ⟨t, τ, hτ, y, rfl⟩ := exists_split_first_nonzero z (hz_len ▸ hz_ne)
    have hty_len : t + 1 + y.length = l := by
      have hlen := hz_len
      simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
      omega
    have hkr_split : (keyAt n k r hr).val =
        List.replicate t 0 ++ ⟨τ.1 + 1, hτ⟩ :: (y ++ σ :: w) := by
      simpa [List.append_assoc, List.cons_append] using hkr
    set predR := predOfKey (keyAt n k r hr)
    set target := DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) ht
    have hpred_lt_target : listLt (cycleJoiningSeq n k hn hk) predR target := by
      let z' : List (Fin k) := List.replicate t 0 ++ τ :: y
      have hz'_len : z'.length = l := by
        simp only [z', List.length_append, List.length_replicate, List.length_cons]
        omega
      have hkey'_len : (z' ++ σ :: w).length = n := by
        have hlen := ht
        simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
        simp only [z', List.length_append, List.length_replicate, List.length_cons]
        omega
      let key' : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk (z' ++ σ :: w) hkey'_len
      have hkey'_isKey : IsKeyWord key' := by
        have hlen_r : (List.replicate t (0 : Fin k) ++ ⟨τ.1 + 1, hτ⟩ :: (y ++ σ :: w)).length =
            n := by
          simpa [z', List.append_assoc, List.cons_append] using hkey'_len
        have hkey_r_mk : IsKeyWord (DeBruijnVertex.mk
            (List.replicate t (0 : Fin k) ++ ⟨τ.1 + 1, hτ⟩ :: (y ++ σ :: w)) hlen_r) :=
          (DeBruijnVertex.ext hkr_split.symm : DeBruijnVertex.mk _ hlen_r = keyAt n k r hr) ▸
            isKeyWord_keyAt n k r hr
        have hdec := isKeyWord_decrease_by_one t τ hτ (y ++ σ :: w) hlen_r hkey_r_mk
        have hkey'_eq : DeBruijnVertex.mk
            (List.replicate t (0 : Fin k) ++ τ :: (y ++ σ :: w))
            (by simpa [z', List.append_assoc, List.cons_append] using hkey'_len) = key' := by
          ext1; simp [key', z', List.append_assoc]
        exact hkey'_eq ▸ hdec
      obtain ⟨r', hr', hr'_eq⟩ := List.getElem_of_mem (mem_keyWordList_iff.mpr hkey'_isKey)
      have hr'_val : (keyAt n k r' hr').val = z' ++ σ :: w :=
        congrArg DeBruijnVertex.val hr'_eq
      by_cases hz'_zero : z' = List.replicate l 0
      · have hp_pos : 0 < l - t := by omega
        have hp_le : l - t ≤ l := Nat.sub_le l t
        have hpred_val : predR.val =
            List.replicate (l - t) 0 ++ σ :: w ++ List.replicate t 0 := by
          rw [predOfKey_eq_of_eq_replicate_zero_cons hkr_split]
          have hrep_z' : List.replicate t (0 : Fin k) ++ τ :: y = List.replicate l 0 := hz'_zero
          have hty_rep : τ :: y = List.replicate (l - t) 0 := by
            have hdrop := congrArg (List.drop t) hrep_z'
            simpa [List.drop_left, List.drop_replicate] using hdrop
          have htail_y : y = List.replicate (l - t - 1) 0 := by
            have h1 := congrArg List.tail hty_rep
            simpa [List.replicate_succ] using h1
          have hτ0 : τ = 0 := by
            have h1 := congrArg List.head? hty_rep
            rcases hlt_eq : l - t with _ | d
            · omega
            · simp only [hlt_eq, List.replicate_succ, List.head?_cons, Option.some.injEq] at h1
              exact h1
          rw [hτ0, htail_y]
          have hrep_sum : (0 : Fin k) :: List.replicate (l - t - 1) 0 =
              List.replicate (l - t) 0 := by
            conv_rhs => rw [show l - t = (l - t - 1) + 1 by omega, List.replicate_succ]
          simp only [← List.cons_append, hrep_sum]
        have hlen_pred_eq :
            (List.replicate (l - t) (0 : Fin k) ++ σ :: w ++
              List.replicate (l - (l - t)) 0).length = n := by
          have hlen := ht
          simp only [List.length_append, List.length_replicate, List.length_cons] at hlen ⊢
          omega
        have hlt_aux := listLt_suffix_zeros n k hn m hm l (l - t) hp_pos hp_le σ w hkm hkm_ne
          hlen_pred_eq ht
        have hpred_mk : DeBruijnVertex.mk
            (List.replicate (l - t) 0 ++ σ :: w ++ List.replicate (l - (l - t)) 0)
            hlen_pred_eq = predR := by
          ext1
          rw [DeBruijnVertex.val_mk, hpred_val, show l - (l - t) = t by omega]
        exact hpred_mk ▸ hlt_aux
      · have hlex : List.Lex (· < ·) z' (List.replicate t 0 ++ ⟨τ.1 + 1, hτ⟩ :: y) := by
          refine lex_lt_of_getElem (by simp [z'])
            ⟨t, by simp [z'], by simp, fun j hj ↦ ?_, ?_⟩
          · simp only [z']
            rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hj),
              List.getElem_append_left (by simp only [List.length_replicate]; exact hj)]
          · simp only [z']
            rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
            simp [Fin.lt_def]
        have heval_lt :
            evalBaseK k z' < evalBaseK k (List.replicate t 0 ++ ⟨τ.1 + 1, hτ⟩ :: y) :=
          evalBaseK_lt_of_lex (by simp [z']) hlex
        have hpred_mem_r' : predR ∈ cycleAt n k r' hr' := by
          rw [mem_cycleAt_iff_keyOfVertex hn predR r' hr']
          have hrot := (predOfKey_isRotation_decrease hkr_split).2
          have hlen_mk : (List.replicate t (0 : Fin k) ++ τ :: (y ++ σ :: w)).length = n := by
            simpa [z', List.append_assoc, List.cons_append] using hkey'_len
          have hkey_mk_eq : DeBruijnVertex.mk
              (List.replicate t (0 : Fin k) ++ τ :: (y ++ σ :: w)) hlen_mk =
              keyAt n k r' hr' := by
            ext1; rw [hr'_val]; simp [z', List.append_assoc]
          exact keyOfVertex_eq_of_isKeyWord_of_isRotation hk
            (hkey_mk_eq ▸ isKeyWord_keyAt n k r' hr') (hkey_mk_eq ▸ isRotation_symm hrot)
        exact ih (evalBaseK k z') heval_lt m r' hm hr' l σ w z' hkm hr'_val hz'_len hz'_zero
          rfl predR hpred_mem_r' ht
    obtain ⟨r₁, hr₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    subst hr₁
    have hr₁_lt : r₁ < keyWordCount n k := Nat.lt_of_succ_lt hr
    have hmr₁ : m ≤ r₁ := Nat.le_of_lt_succ hmr
    have hnd_r₁ := cycleJoiningStage_nodup n k hn hk r₁ hr₁_lt
    have htarget_mem_r₁ : target ∈ cycleJoiningStage n k hn hk r₁ hr₁_lt := by
      refine (mem_cycleJoiningStage_iff n k hn r₁ hr₁_lt target).mpr ⟨m, hmr₁, hm, ?_⟩
      rw [cycleAt_def, mem_cycleOfKey_iff hn]
      refine isRotation_iff_exists_append.mpr ⟨List.replicate l 0, σ :: w, hkm, ?_⟩
      simp [target, List.cons_append]
    have hpred_mem_r₁ : predR ∈ cycleJoiningStage n k hn hk r₁ hr₁_lt :=
      predOfKey_mem_cycleJoiningStage n k hn r₁ hr
    have hsub_r₁ : List.Sublist (cycleJoiningStage n k hn hk r₁ hr₁_lt)
        (cycleJoiningSeq n k hn hk) := by
      rw [cycleJoiningSeq_def, cycleJoiningStage_def, cycleJoiningStage_def]
      exact sublist_cycleJoiningAux_of_le r₁ (keyWordCount n k - 1) (by omega)
        (Nat.sub_lt (keyWordCount_pos n k hk) Nat.one_pos)
    have hlt_r₁ : listLt (cycleJoiningStage n k hn hk r₁ hr₁_lt) predR target :=
      listLt_of_sublist hsub_r₁ (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
        hpred_mem_r₁ htarget_mem_r₁ hpred_lt_target
    refine listLt_cycleJoiningSeq_of_stage hn hk hr ?_
    rw [cycleJoiningStage_def] at hnd_r₁ hlt_r₁ ⊢
    rw [cycleJoiningAux_succ_of_lt hr]
    exact listLt_insertAfter_right_of_mem hnd_r₁ hlt_r₁ hu

/-- If `key_m = 0^l σ w` and `key_r = z σ w` with `|z| = l` and `z ≠ 0^l`, then every element
`u ∈ C_r` precedes `σ w 0^l` in `D(n, k)`. -/
theorem cycleAt_lt_of_suffix_eq (n k : ℕ) [NeZero k] (hn : 1 ≤ n)
    (m r : ℕ) (hm : m < keyWordCount n k) (hr : r < keyWordCount n k)
    (l : ℕ) (σ : Fin k) (w z : List (Fin k))
    (hkm : (keyAt n k m hm).val = List.replicate l 0 ++ σ :: w)
    (hkr : (keyAt n k r hr).val = z ++ σ :: w)
    (hz_len : z.length = l) (hz_ne : z ≠ List.replicate l 0)
    (u : DeBruijnVertex (Fin k) n) (hu : u ∈ cycleAt n k r hr)
    (ht : (σ :: w ++ List.replicate l (0 : Fin k)).length = n) :
    listLt (cycleJoiningSeq n k hn NeZero.one_le) u
      (DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) ht) :=
  cycleAt_lt_of_suffix_eq_aux n k hn NeZero.one_le (evalBaseK k z) m r hm hr l σ w z hkm hkr hz_len
    hz_ne rfl u hu ht

private lemma lex_append_left_iff {α : Type*} [LT α] [Std.Irrefl (· < · : α → α → Prop)] :
    ∀ (p s₁ s₂ : List α), List.Lex (· < ·) (p ++ s₁) (p ++ s₂) ↔ List.Lex (· < ·) s₁ s₂
  | [], _, _ => Iff.rfl
  | _ :: p, s₁, s₂ =>
    ⟨fun h ↦ match h with
      | .rel hlt => absurd hlt (irrefl _)
      | .cons hrest => (lex_append_left_iff p s₁ s₂).mp hrest,
     List.Lex.cons ∘ (lex_append_left_iff p s₁ s₂).mpr⟩

private lemma lex_append_of_length_eq {α : Type*} [LT α] :
    ∀ {p₁ p₂ s₁ s₂ : List α}, p₁.length = p₂.length →
      List.Lex (· < ·) p₁ p₂ → List.Lex (· < ·) (p₁ ++ s₁) (p₂ ++ s₂)
  | [], [], _, _, _, h => by cases h
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: p₁, _ :: p₂, s₁, s₂, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    cases h with
    | rel hab => exact List.Lex.rel hab
    | cons hrest => exact List.Lex.cons (lex_append_of_length_eq hlen hrest)

private lemma lex_cons_iff {α : Type*} [LT α] {x y : α} {xs ys : List α} :
    List.Lex (· < ·) (x :: xs) (y :: ys) ↔ x < y ∨ (x = y ∧ List.Lex (· < ·) xs ys) :=
  ⟨fun h ↦ match h with
    | .rel hxy => Or.inl hxy
    | .cons hrest => Or.inr ⟨rfl, hrest⟩,
   fun h ↦ match h with
    | .inl hxy => List.Lex.rel hxy
    | .inr ⟨rfl, hrest⟩ => List.Lex.cons hrest⟩

private lemma not_lex_replicate_zero {k : ℕ} [NeZero k] :
    ∀ (l : ℕ) (xs : List (Fin k)), xs.length = l → ¬ List.Lex (· < ·) xs (List.replicate l 0)
  | 0, [], _, h => by cases h
  | l + 1, [], hlen, _ => by simp at hlen
  | 0, _ :: _, hlen, _ => by simp at hlen
  | l + 1, x :: xs, hlen, h => by
    rw [List.replicate_succ, lex_cons_iff] at h
    rcases h with hlt | ⟨_, hrest⟩
    · exact Nat.not_lt_zero x.1 hlt
    · exact not_lex_replicate_zero l xs (by simpa using hlen) hrest

private lemma between_colexLT_replicate_zero_cons {k l : ℕ} [NeZero k] {σ : Fin k}
    (hσ : σ.1 + 1 < k) {w v : List (Fin k)}
    (hv_len : v.length = (List.replicate l (0 : Fin k) ++ σ :: w).length)
    (h1 : colexLT (List.replicate l (0 : Fin k) ++ σ :: w) v)
    (h2 : colexLT v (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w)) :
    ∃ z : List (Fin k), z.length = l ∧ z ≠ List.replicate l 0 ∧ v = z ++ σ :: w := by
  have hv_split : v.length = l + 1 + w.length := by
    have hlen := hv_len
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
    omega
  set z := v.take l
  set a := v[l]'(by omega)
  set w' := v.drop (l + 1)
  have hz_len : z.length = l := List.length_take_of_le (by omega)
  have hw'_len : w'.length = w.length := by simp only [w', List.length_drop, hv_split]; omega
  have hv_eq : v = z ++ a :: w' := by
    have h := (List.take_append_drop l v).symm
    have hdrop : v.drop l = a :: w' := List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at h
    exact h
  have hr1 : List.Lex (· < ·) (w.reverse ++ σ :: List.replicate l 0)
      (w'.reverse ++ a :: z.reverse) := by
    rw [colexLT_iff] at h1
    simpa [hv_eq, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc] using h1
  have hr2 : List.Lex (· < ·) (w'.reverse ++ a :: z.reverse)
      (w.reverse ++ ⟨σ.1 + 1, hσ⟩ :: List.replicate l 0) := by
    rw [colexLT_iff] at h2
    simpa [hv_eq, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc] using h2
  have hw_rev_len : w.reverse.length = w'.reverse.length := by simp [hw'_len]
  have hw_eq : w' = w := by
    suffices hrev : w'.reverse = w.reverse from List.reverse_injective hrev
    by_contra hne
    rcases lt_trichotomy w'.reverse w.reverse with hlt | heq | hgt
    · have hlex_gt : List.Lex (· < ·) (w'.reverse ++ a :: z.reverse)
          (w.reverse ++ σ :: List.replicate l 0) :=
        lex_append_of_length_eq hw_rev_len.symm ((List.lt_iff_lex_lt _ _).mp hlt)
      exact lex_asymm hr1 hlex_gt
    · exact hne heq
    · have hlex_lt : List.Lex (· < ·) (w.reverse ++ ⟨σ.1 + 1, hσ⟩ :: List.replicate l 0)
          (w'.reverse ++ a :: z.reverse) :=
        lex_append_of_length_eq hw_rev_len ((List.lt_iff_lex_lt _ _).mp hgt)
      exact lex_asymm hr2 hlex_lt
  subst hw_eq
  rw [lex_append_left_iff, lex_cons_iff] at hr1 hr2
  have ha_lt : a < ⟨σ.1 + 1, hσ⟩ := by
    rcases hr2 with hlt2 | ⟨_, hrest2⟩
    · exact hlt2
    · exact absurd hrest2 (not_lex_replicate_zero l z.reverse (by simp [hz_len]))
  have ha_eq : a = σ := by
    rcases hr1 with hlt1 | ⟨heq1, _⟩
    · have h1' : σ.1 < a.1 := hlt1
      have h2' : a.1 < σ.1 + 1 := ha_lt
      omega
    · exact heq1.symm
  have hz_lex : List.Lex (· < ·) (List.replicate l (0 : Fin k)) z.reverse := by
    rcases hr1 with hlt1 | ⟨_, hrest1⟩
    · have h1' : σ.1 < a.1 := hlt1
      have h2' : a.1 < σ.1 + 1 := ha_lt
      omega
    · exact hrest1
  have hz_ne : z ≠ List.replicate l 0 := by
    intro hz_eq
    rw [hz_eq, List.reverse_replicate] at hz_lex
    exact lex_asymm hz_lex hz_lex
  have hv_eq' : v = z ++ σ :: w' := by simpa [ha_eq] using hv_eq
  exact ⟨z, hz_len, hz_ne, hv_eq'⟩

private lemma firstOfKey_strictMono_succ (n k m : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : m < keyWordCount n k) (hm1 : m + 1 < keyWordCount n k) :
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    listLt (cycleJoiningSeq n k hn hk)
      (firstOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k (m + 1) hm1)) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  set keyM1 := keyAt n k (m + 1) hm1
  have hkeyM1_ne : keyM1 ≠ allZeroVertex (Fin k) n := fun heq ↦ by
    have h0 : keyAt n k (m + 1) hm1 = keyAt n k 0 (keyWordCount_pos n k hk) := by
      rw [keyAt_zero_allZeroVertex]; exact heq
    have hidx := (keyAt_eq_iff hm1 (keyWordCount_pos n k hk)).mp h0
    omega
  obtain ⟨σ, hσ, w, _, hkeyM1_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkeyM1_ne
  set l := leadingZeros keyM1
  have hlen_dec : (List.replicate l (0 : Fin k) ++ σ :: w).length = n := by
    have hlen := congrArg List.length hkeyM1_eq
    simp only [keyM1.length_val, List.length_append, List.length_replicate,
      List.length_cons] at hlen ⊢
    omega
  let keyDec : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (List.replicate l 0 ++ σ :: w) hlen_dec
  have hkeyDec_isKey : IsKeyWord keyDec := by
    have hlen_r : (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w).length = n := by
      simpa using hlen_dec
    have hkey_mk : IsKeyWord (DeBruijnVertex.mk
        (List.replicate l (0 : Fin k) ++ ⟨σ.1 + 1, hσ⟩ :: w) hlen_r) :=
      (DeBruijnVertex.ext hkeyM1_eq.symm : DeBruijnVertex.mk _ hlen_r = keyM1) ▸
        isKeyWord_keyAt n k (m + 1) hm1
    exact isKeyWord_decrease_by_one l σ hσ w hlen_r hkey_mk
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (mem_keyWordList_iff.mpr hkeyDec_isKey)
  have hi' : i < keyWordCount n k := hi
  have hi_eq' : keyAt n k i hi' = keyDec := hi_eq
  have hdec_lt_m1 : vertexColexLT (keyAt n k i hi') keyM1 := by
    rw [hi_eq', vertexColexLT_iff, colexLT_iff_exists_of_length_eq
      (by rw [keyDec.length_val, keyM1.length_val])]
    exact ⟨List.replicate l 0, List.replicate l 0, σ, ⟨σ.1 + 1, hσ⟩, w,
      rfl, hkeyM1_eq, Fin.lt_def.mpr (Nat.lt_succ_self σ.1)⟩
  have hi_le_m : i ≤ m := Nat.lt_succ_iff.mp ((vertexColexLT_keyAt_iff hi' hm1).mp hdec_lt_m1)
  have htarget_len : (σ :: w ++ List.replicate l (0 : Fin k)).length = n := by
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen_dec ⊢
    omega
  let target : DeBruijnVertex (Fin k) n :=
    DeBruijnVertex.mk (σ :: w ++ List.replicate l 0) htarget_len
  have hpred_eq : predOfKey keyM1 = target := by
    ext1
    exact predOfKey_eq_of_eq_replicate_zero_cons hkeyM1_eq
  have hcyc_ne : cycleAt n k (m + 1) hm1 ≠ [] := cycleOfKey_ne_nil hn keyM1
  have hhead_cyc : (cycleAt n k (m + 1) hm1).head hcyc_ne = firstOfKey keyM1 := by
    have hopt : (cycleAt n k (m + 1) hm1).head? = some (firstOfKey keyM1) :=
      head?_cycleOfKey hn keyM1
    rw [List.head?_eq_some_head hcyc_ne, Option.some.injEq] at hopt
    exact hopt
  have htarget_lt_first1 : listLt (cycleJoiningSeq n k hn hk) target (firstOfKey keyM1) := by
    refine listLt_cycleJoiningSeq_of_stage hn hk hm1 ?_
    rw [cycleJoiningStage_def, cycleJoiningAux_succ_of_lt hm1, hpred_eq, ← hhead_cyc]
    have hnd_m := cycleJoiningStage_nodup n k hn hk m hm
    have hpred_mem := predOfKey_mem_cycleJoiningStage n k hn m hm1
    rw [cycleJoiningStage_def, hpred_eq] at hpred_mem
    exact listSucc_insertAfter_self hnd_m hpred_mem hcyc_ne |>.listLt
  have hfirstM_le_target :
      listLe (cycleJoiningSeq n k hn hk) (firstOfKey (keyAt n k m hm)) target := by
    rcases eq_or_lt_of_le hi_le_m with rfl | him
    · have hkeyM_val : (keyAt n k i hi').val = List.replicate l 0 ++ σ :: w := by
        rw [hi_eq']; rfl
      by_cases h0 : keyAt n k i hi' = allZeroVertex (Fin k) n
      · have hfirst_eq : firstOfKey (keyAt n k i hi') = target := by
          rw [h0, firstOfKey_allZeroVertex]
          ext1
          have hrep_eq : List.replicate l (0 : Fin k) ++ σ :: w = List.replicate n 0 := by
            simpa [val_allZeroVertex] using hkeyM_val.symm.trans (congrArg DeBruijnVertex.val h0)
          have hσ0 : σ = 0 := by
            have hget := congrArg (fun xs : List (Fin k) ↦ xs[l]?) hrep_eq
            have hln : l < n := by
              have := congrArg List.length hrep_eq
              simp only [List.length_append, List.length_replicate, List.length_cons] at this
              omega
            simpa [hln] using hget
          have hw_rep : w = List.replicate (n - l - 1) 0 := by
            have hdrop := congrArg (List.drop (l + 1)) hrep_eq
            have h1 : (List.replicate l (0 : Fin k) ++ σ :: w).drop (l + 1) = w := by
              have hassoc : List.replicate l (0 : Fin k) ++ σ :: w =
                  (List.replicate l (0 : Fin k) ++ [σ]) ++ w := by simp [List.append_assoc]
              rw [hassoc, List.drop_left' (by simp)]
            rw [h1, List.drop_replicate] at hdrop
            exact hdrop
          rw [DeBruijnVertex.val_mk, hσ0, hw_rep, val_allZeroVertex]
          have hsum : 1 + (n - l - 1 + l) = n := by
            have := congrArg List.length hrep_eq
            simp only [List.length_append, List.length_replicate, List.length_cons] at this
            omega
          rw [← List.singleton_append, ← List.replicate_one, List.append_assoc,
            ← List.replicate_add, ← List.replicate_add, hsum]
        exact Or.inr hfirst_eq
      · have hl_le : l ≤ leadingZeros (keyAt n k i hi') :=
          leadingZeros_le_of_eq_replicate_append hkeyM_val
        have htarget_rot : rotateVertex (keyAt n k i hi') l = target := by
          ext1
          rw [val_rotateVertex, DeBruijnVertex.val_mk, hkeyM_val]
          have hrot := List.rotate_append_length_eq (List.replicate l (0 : Fin k)) (σ :: w)
          simp only [List.length_replicate] at hrot
          rw [hrot, List.cons_append]
        obtain ⟨idx, hidx, _, hget⟩ :=
          rotateVertex_eq_cycleOfKey_getElem hn h0 l hl_le
        have hcyc_pos : 0 < (cycleOfKey (keyAt n k i hi')).length :=
          by simpa [length_cycleOfKey] using rotPeriod_pos hn (keyAt n k i hi')
        have hcyc_ne : cycleOfKey (keyAt n k i hi') ≠ [] :=
          cycleOfKey_ne_nil hn (keyAt n k i hi')
        have hget0 : (cycleOfKey (keyAt n k i hi'))[0]'hcyc_pos =
            firstOfKey (keyAt n k i hi') := by
          have hopt := head?_cycleOfKey hn (keyAt n k i hi')
          rw [List.head?_eq_some_head hcyc_ne, Option.some.injEq] at hopt
          simpa [List.head_eq_getElem_zero] using hopt
        rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
        · exact Or.inr (hget0.symm.trans (hget.trans htarget_rot))
        · refine Or.inl (listLt_cycleAt_of_listLt hn hi' ?_)
          rw [cycleAt_def]
          exact ⟨0, idx, hcyc_pos, hidx, hget0, hget.trans htarget_rot, hidx_pos⟩
    · have hkeyI_val : (keyAt n k i hi').val = List.replicate l 0 ++ σ :: w := by
        rw [hi_eq']; rfl
      have hlt_im : vertexColexLT (keyAt n k i hi') (keyAt n k m hm) :=
        keyAt_strictMono_colex hi' hm him
      have hlt_mm1 : vertexColexLT (keyAt n k m hm) keyM1 :=
        keyAt_strictMono_colex hm hm1 (Nat.lt_succ_self m)
      rw [vertexColexLT_iff, hkeyI_val] at hlt_im
      rw [vertexColexLT_iff, hkeyM1_eq] at hlt_mm1
      obtain ⟨z, hz_len, hz_ne, hkm_val⟩ := between_colexLT_replicate_zero_cons hσ
        (by rw [(keyAt n k m hm).length_val, hlen_dec]) hlt_im hlt_mm1
      have hfirst_mem : firstOfKey (keyAt n k m hm) ∈ cycleAt n k m hm := by
        rw [cycleAt_def, mem_cycleOfKey_iff hn]
        exact isRotation_firstOfKey _
      exact Or.inl (cycleAt_lt_of_suffix_eq n k hn i m hi' hm l σ w z hkeyI_val hkm_val
        hz_len hz_ne (firstOfKey (keyAt n k m hm)) hfirst_mem htarget_len)
  exact listLt_of_listLe_of_listLt (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
    hfirstM_le_target htarget_lt_first1

/-- Progression property: if `m < r < c(n, k)`, then `first(C_m)` precedes `first(C_r)` in
`D(n, k)`. -/
theorem firstOfKey_strictMono (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {m r : ℕ} (hmr : m < r) (hm : m < keyWordCount n k) (hr : r < keyWordCount n k) :
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    listLt (cycleJoiningSeq n k hn hk)
      (firstOfKey (keyAt n k m hm)) (firstOfKey (keyAt n k r hr)) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = m + (d + 1) := ⟨r - m - 1, by omega⟩
  induction d with
  | zero => exact firstOfKey_strictMono_succ n k m hn hk hm hr
  | succ d ih =>
    have hr' : m + (d + 1) < keyWordCount n k := by omega
    have hlt1 := ih (by omega) hr'
    have hlt2 : listLt (cycleJoiningSeq n k hn hk)
        (firstOfKey (keyAt n k (m + (d + 1)) hr'))
        (firstOfKey (keyAt n k (m + (d + 1 + 1)) hr)) :=
      firstOfKey_strictMono_succ n k (m + (d + 1)) hn hk hr' hr
    exact hlt1.trans (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1 hlt2

end CycleOrdering

/-! ### Prefix Stability Across Alphabets and the Infinite De Bruijn Sequence -/

section InfiniteSequence

private lemma insertAfter_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (L : List α) (x : α) (C : List α) :
    (insertAfter L x C).map f = insertAfter (L.map f) (f x) (C.map f) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [insertAfter_cons, List.map_cons, insertAfter_cons]
    by_cases hax : a = x
    · subst hax; simp [List.map_append]
    · have hfax : f a ≠ f x := fun h ↦ hax (hf h)
      simp [hax, hfax, ih]

private lemma leadingZeros_castSuccVertex {k n : ℕ} [NeZero k]
    (u : DeBruijnVertex (Fin k) n) :
    leadingZeros (castSuccVertex u) = leadingZeros u := by
  rw [leadingZeros_eq_takeWhile, leadingZeros_eq_takeWhile, val_castSuccVertex]
  induction u.val with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · have hca : Fin.castSucc a ≠ 0 := fun h ↦ ha (Fin.ext (by simpa using congrArg Fin.val h))
      simp [ha, hca]

private lemma firstOfKey_castSuccVertex {k n : ℕ} [NeZero k]
    (u : DeBruijnVertex (Fin k) n) :
    firstOfKey (castSuccVertex u) = castSuccVertex (firstOfKey u) := by
  rw [firstOfKey_def, firstOfKey_def]
  by_cases h0 : u = allZeroVertex (Fin k) n
  · subst h0; simp
  · have hc0 : castSuccVertex u ≠ allZeroVertex (Fin (k + 1)) n := by
      rw [← castSuccVertex_allZeroVertex]
      exact fun h ↦ h0 (castSuccVertex_injective h)
    rw [ite_eq_right (fun h ↦ absurd h h0), ite_eq_right (fun h ↦ absurd h hc0),
      leadingZeros_castSuccVertex, rotateVertex_castSuccVertex]

private lemma lastOfKey_castSuccVertex {k n : ℕ} [NeZero k]
    (u : DeBruijnVertex (Fin k) n) :
    lastOfKey (castSuccVertex u) = castSuccVertex (lastOfKey u) := by
  rw [lastOfKey_def, lastOfKey_def]
  by_cases h0 : u = allZeroVertex (Fin k) n
  · subst h0; simp
  · have hc0 : castSuccVertex u ≠ allZeroVertex (Fin (k + 1)) n := by
      rw [← castSuccVertex_allZeroVertex]
      exact fun h ↦ h0 (castSuccVertex_injective h)
    rw [ite_eq_right (fun h ↦ absurd h h0), ite_eq_right (fun h ↦ absurd h hc0),
      leadingZeros_castSuccVertex, rotateVertex_castSuccVertex]

private lemma rotPeriod_castSuccVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    rotPeriod (castSuccVertex u) = rotPeriod u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hd_pos : 0 < rotPeriod u := rotPeriod_pos hn u
    have h1 : rotPeriod (castSuccVertex u) ∣ rotPeriod u := by
      refine rotPeriod_dvd hn ?_
      rw [rotateVertex_castSuccVertex, rotateVertex_rotPeriod]
    have h2 : rotPeriod u ∣ rotPeriod (castSuccVertex u) := by
      refine rotPeriod_dvd hn (castSuccVertex_injective ?_)
      rw [← rotateVertex_castSuccVertex, rotateVertex_rotPeriod]
    exact Nat.dvd_antisymm h1 h2

private lemma cycleOfKey_castSuccVertex {k n : ℕ} [NeZero k]
    (u : DeBruijnVertex (Fin k) n) :
    cycleOfKey (castSuccVertex u) = (cycleOfKey u).map castSuccVertex := by
  simp only [cycleOfKey_def, rotPeriod_castSuccVertex, firstOfKey_castSuccVertex,
    List.map_map, Function.comp_def, rotateVertex_castSuccVertex]

private lemma predOfKey_castSuccVertex {k n : ℕ} [NeZero k]
    (u : DeBruijnVertex (Fin k) n) :
    predOfKey (castSuccVertex u) = castSuccVertex (predOfKey u) := by
  rw [predOfKey_def, predOfKey_def]
  by_cases h0 : u = allZeroVertex (Fin k) n
  · subst h0; simp
  · have hc0 : castSuccVertex u ≠ allZeroVertex (Fin (k + 1)) n := by
      rw [← castSuccVertex_allZeroVertex]
      exact fun h ↦ h0 (castSuccVertex_injective h)
    rw [ite_eq_right (fun h ↦ absurd h h0), ite_eq_right (fun h ↦ absurd h hc0)]
    ext1
    simp only [val_castSuccVertex, DeBruijnVertex.val_mk, lastOfKey_castSuccVertex]
    have hgen : ∀ (idx : ℕ) (xs : List (Fin k)),
        (xs.map Fin.castSucc).mapIdx (fun i a ↦
          if i + idx = 0 then ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ else a) =
        (xs.mapIdx (fun i a ↦
          if i + idx = 0 then ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1 1) a.2⟩ else a)).map
          Fin.castSucc := by
      intro idx xs
      induction xs generalizing idx with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.mapIdx_cons]
        congr 1
        · split_ifs
          · ext; simp
          · rfl
        · simpa only [Nat.add_right_comm, Nat.add_assoc] using ih (idx + 1)
    simpa using hgen 0 (lastOfKey u).val

private lemma keyAt_castSuccVertex {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : m < keyWordCount n k) :
    keyAt n (k + 1) m (lt_trans hm (keyWordCount_lt_succ n k hn)) =
      castSuccVertex (keyAt n k m hm) := by
  obtain ⟨tail, hpref⟩ := keyWordList_succ_prefix n k hn hk
  have hm' : m < ((keyWordList n k).map castSuccVertex).length := by
    simpa [keyWordCount_def] using hm
  have h1 := List.getElem_append_left hm'
    (h' := by rw [List.length_append]; exact Nat.lt_of_lt_of_le hm' (Nat.le_add_right _ _))
    (bs := tail)
  simp only [hpref] at h1
  rw [keyAt_def, keyAt_def]
  exact h1.trans (List.getElem_map castSuccVertex)

private lemma cycleAt_castSuccVertex {n k m : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hm : m < keyWordCount n k) :
    cycleAt n (k + 1) m (lt_trans hm (keyWordCount_lt_succ n k hn)) =
      (cycleAt n k m hm).map castSuccVertex := by
  rw [cycleAt_def, cycleAt_def, keyAt_castSuccVertex hn NeZero.one_le hm, cycleOfKey_castSuccVertex]

private lemma cycleJoiningAux_castSuccVertex (n k : ℕ) [NeZero k] (hn : 1 ≤ n) :
    ∀ m ≤ keyWordCount n k - 1,
      cycleJoiningAux n (k + 1) m = (cycleJoiningAux n k m).map castSuccVertex
  | 0, _ => by simp [cycleJoiningAux]
  | m + 1, hm => by
    have hm_lt : m + 1 < keyWordCount n k := by
      have hpos := keyWordCount_pos n k NeZero.one_le
      omega
    have hm1_lt : m + 1 < keyWordCount n (k + 1) := lt_trans hm_lt (keyWordCount_lt_succ n k hn)
    rw [cycleJoiningAux_succ_of_lt hm1_lt, cycleJoiningAux_succ_of_lt hm_lt,
      cycleJoiningAux_castSuccVertex n k hn m (Nat.le_of_succ_le hm),
      keyAt_castSuccVertex hn NeZero.one_le hm_lt, predOfKey_castSuccVertex,
      cycleAt_castSuccVertex hn hm_lt]
    exact (insertAfter_map castSuccVertex castSuccVertex_injective _ _ _).symm

/-- Alphabet-extension prefix property: `D(n, k)` embeds as a prefix of `D(n, k + 1)` via
`castSuccVertex` for every `1 ≤ n` and `1 ≤ k`. -/
theorem map_castSuccVertex_cycleJoiningSeq_prefix (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (cycleJoiningSeq n k hn hk).map castSuccVertex <+:
      cycleJoiningSeq n (k + 1) hn (Nat.le_succ_of_le hk) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  set m₀ := keyWordCount n k - 1
  have heq_m₀ : cycleJoiningAux n (k + 1) m₀ =
      (cycleJoiningSeq n k hn hk).map castSuccVertex := by
    rw [cycleJoiningSeq_def, cycleJoiningStage_def]
    exact cycleJoiningAux_castSuccVertex n k hn m₀ le_rfl
  have hm₀_succ : m₀ + 1 = keyWordCount n k :=
    Nat.sub_add_cancel (keyWordCount_pos n k hk)
  have hlt_c : keyWordCount n k < keyWordCount n (k + 1) := keyWordCount_lt_succ n k hn
  have hlt_c' : m₀ + 1 < keyWordCount n (k + 1) := hm₀_succ ▸ hlt_c
  have hkey_boundary : keyAt n (k + 1) (m₀ + 1) hlt_c' =
      DeBruijnVertex.mk (List.replicate (n - 1) 0 ++ [Fin.last k])
        (by simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil]; exact Nat.sub_add_cancel hn) := by
    have h1 := keyAt_succ_boundary n k hn
    simp only [← hm₀_succ] at h1
    exact h1
  have hnext_eq : cycleJoiningAux n (k + 1) (keyWordCount n k) =
      (cycleJoiningSeq n k hn hk).map castSuccVertex ++
        cycleAt n (k + 1) (keyWordCount n k) hlt_c := by
    conv_lhs => rw [← hm₀_succ, cycleJoiningAux_succ_of_lt hlt_c']
    set kpred : Fin (k + 1) := ⟨k - 1, by omega⟩
    have hkpred_succ : kpred.1 + 1 < k + 1 := by simp only [kpred]; omega
    have hval_key : (keyAt n (k + 1) (m₀ + 1) hlt_c').val =
        List.replicate (n - 1) 0 ++ ⟨kpred.1 + 1, hkpred_succ⟩ :: [] := by
      rw [hkey_boundary, DeBruijnVertex.val_mk]
      congr 1
      simp only [List.cons.injEq, and_true]
      ext
      simp only [Fin.val_last, kpred]
      omega
    have hpred_eq : predOfKey (keyAt n (k + 1) (m₀ + 1) hlt_c') =
        castSuccVertex (DeBruijnVertex.mk
          (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩) (by simp; omega)) := by
      ext1
      rw [predOfKey_eq_of_eq_replicate_zero_cons hval_key, val_castSuccVertex,
        DeBruijnVertex.val_mk, List.map_cons, List.map_replicate]
      congr 1
    have hlast_eq : (cycleJoiningSeq n k hn hk).map castSuccVertex ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      rw [List.length_map, (cycleJoiningSeq_isDeBruijnSeq n k hn hk).length_eq,
        List.length_nil] at hlen
      exact Nat.ne_of_gt (Nat.pow_pos hk) hlen
    have hnd_seq : ((cycleJoiningSeq n k hn hk).map castSuccVertex).Nodup :=
      (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1.map castSuccVertex_injective
    have hne_seq : cycleJoiningSeq n k hn hk ≠ [] := fun h0 ↦ by
      rw [h0, List.map_nil] at hlast_eq
      exact hlast_eq rfl
    have hgetLast_map : ((cycleJoiningSeq n k hn hk).map castSuccVertex).getLast hlast_eq =
        predOfKey (keyAt n (k + 1) (m₀ + 1) hlt_c') := by
      rw [List.getLast_map, cycleJoiningSeq_getLast n k hn hk hne_seq, ← hpred_eq]
    have hsplit_last := (List.dropLast_append_getLast hlast_eq).symm
    rw [heq_m₀, insertAfter_eq_of_eq_append hnd_seq
      (by rw [hgetLast_map] at hsplit_last; exact hsplit_last)]
    have hcyc_eq : cycleAt n (k + 1) (m₀ + 1) hlt_c' =
        cycleAt n (k + 1) (keyWordCount n k) hlt_c := by
      congr 1
    rw [hcyc_eq]
    conv_rhs => rw [hsplit_last, hgetLast_map]
    simp [List.append_assoc]
  have hall_after : ∀ r (hr : r < keyWordCount n (k + 1)), keyWordCount n k ≤ r →
      (cycleJoiningSeq n k hn hk).map castSuccVertex <+: cycleJoiningAux n (k + 1) r := by
    intro r hr hkr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hkr with heq | hlt
      · rw [← heq, hnext_eq]
        exact ⟨_, rfl⟩
      · have hr_lt : r < keyWordCount n (k + 1) := Nat.lt_of_succ_lt hr
        have hkr_le : keyWordCount n k ≤ r := Nat.lt_succ_iff.mp hlt
        obtain ⟨tail, hpref⟩ := ih hr_lt hkr_le
        rw [cycleJoiningAux_succ_of_lt hr, ← hpref]
        set keyR1 := keyAt n (k + 1) (r + 1) hr
        set predR1 := predOfKey keyR1
        have hpred_not_mem : predR1 ∉ (cycleJoiningSeq n k hn hk).map castSuccVertex := by
          intro hmem
          obtain ⟨u, _, hu_eq⟩ := List.mem_map.mp hmem
          have hlast_not_pred : Fin.last k ∉ predR1.val := by
            rw [← hu_eq, val_castSuccVertex]
            intro hmem_map
            obtain ⟨a, _, ha_eq⟩ := List.mem_map.mp hmem_map
            have hval_eq := congrArg Fin.val ha_eq
            simp only [Fin.val_castSucc, Fin.val_last] at hval_eq
            omega
          have hlast_in_key : Fin.last k ∈ keyR1.val := by
            by_contra hnot
            have hlt_k : ∀ a ∈ keyR1.val, a.1 < k := fun a ha ↦ by
              have hne_k : a.1 ≠ k := fun heq_k ↦ hnot ((Fin.ext heq_k : a = Fin.last k) ▸ ha)
              omega
            let v : DeBruijnVertex (Fin k) n :=
              DeBruijnVertex.mk (keyR1.val.pmap (fun a (ha : a.1 < k) ↦ ⟨a.1, ha⟩) hlt_k)
                (by simp)
            have hv_cast : castSuccVertex v = keyR1 := by
              ext1
              refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
              simp [v]
            have hv_key : IsKeyWord v :=
              isKeyWord_castSuccVertex_iff.mp (hv_cast ▸ isKeyWord_keyAt n (k + 1) (r + 1) hr)
            have hv_mem : keyR1 ∈ (keyWordList n k).map castSuccVertex :=
              List.mem_map.mpr ⟨v, mem_keyWordList_iff.mpr hv_key, hv_cast⟩
            obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hv_mem
            obtain ⟨tail_k, hpref_k⟩ := keyWordList_succ_prefix n k hn hk
            have hi_len : i < (keyWordList n (k + 1)).length := by
              rw [← hpref_k, List.length_append]
              exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
            have hget_k : (keyWordList n (k + 1))[i]'hi_len = keyR1 := by
              have h1 := List.getElem_append_left hi (h' := by rw [hpref_k]; exact hi_len)
                (bs := tail_k)
              simp only [hpref_k] at h1
              exact h1.trans hi_eq
            have hir_eq : i = r + 1 :=
              (List.Nodup.getElem_inj_iff (keyWordList_nodup n (k + 1))).mp hget_k
            have hi_cnt : i < keyWordCount n k := by simpa [keyWordCount_def] using hi
            omega
          have hkeyR1_ne : keyR1 ≠ allZeroVertex (Fin (k + 1)) n := fun h0 ↦ by
            have hmem0 := h0 ▸ hlast_in_key
            rw [val_allZeroVertex] at hmem0
            have h0_eq : (0 : Fin (k + 1)) = Fin.last k := (List.mem_replicate.mp hmem0).2.symm
            have hval0 := congrArg Fin.val h0_eq
            simp only [Fin.val_zero, Fin.val_last] at hval0
            omega
          obtain ⟨σ, hσ, w, _, hkeyR1_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkeyR1_ne
          set l := leadingZeros keyR1
          have hw_ne : w ≠ [] := by
            rintro rfl
            have hlen_key := congrArg List.length hkeyR1_eq
            rw [keyR1.length_val, List.length_append, List.length_replicate,
              List.length_singleton] at hlen_key
            have hl_eq : l = n - 1 := by omega
            have hσ_last : (⟨σ.1 + 1, hσ⟩ : Fin (k + 1)) = Fin.last k := by
              rw [hkeyR1_eq, List.mem_append, List.mem_replicate,
                List.mem_singleton] at hlast_in_key
              rcases hlast_in_key with ⟨_, h0_last⟩ | h_last
              · have hval0 := congrArg Fin.val h0_last
                simp only [Fin.val_last, Fin.val_zero] at hval0
                omega
              · exact h_last.symm
            have hkey_eq_bnd : keyR1 = keyAt n (k + 1) (keyWordCount n k) hlt_c := by
              ext1
              rw [keyAt_succ_boundary n k hn, DeBruijnVertex.val_mk, hkeyR1_eq, hl_eq, hσ_last]
            have hr_eq := (keyAt_eq_iff hr hlt_c).mp hkey_eq_bnd
            omega
          have hlast_in_w : Fin.last k ∈ w := by
            by_contra hnot_w
            have hσ_last : (⟨σ.1 + 1, hσ⟩ : Fin (k + 1)) = Fin.last k := by
              rw [hkeyR1_eq, List.mem_append, List.mem_replicate, List.mem_cons] at hlast_in_key
              rcases hlast_in_key with ⟨_, h0_last⟩ | h_last | h_in_w
              · have hval0 := congrArg Fin.val h0_last
                simp only [Fin.val_last, Fin.val_zero] at hval0
                omega
              · exact h_last.symm
              · exact absurd h_in_w hnot_w
            have hw_last_lt : w.getLast hw_ne < Fin.last k := by
              have hmem_last : w.getLast hw_ne ∈ w := List.getLast_mem hw_ne
              have hne_last : w.getLast hw_ne ≠ Fin.last k := fun h ↦ hnot_w (h ▸ hmem_last)
              rw [Fin.lt_def, Fin.val_last]
              have hlt_k1 := (w.getLast hw_ne).2
              have hne_val : (w.getLast hw_ne).1 ≠ k := fun h ↦ hne_last (Fin.ext h)
              omega
            let v' : DeBruijnVertex (Fin (k + 1)) n := rotateVertex keyR1 (l + 1)
            have hv'_val : v'.val = (w ++ List.replicate l 0) ++ [Fin.last k] := by
              simp only [v', val_rotateVertex, hkeyR1_eq, hσ_last]
              have hassoc : List.replicate l (0 : Fin (k + 1)) ++ Fin.last k :: w =
                  (List.replicate l 0 ++ [Fin.last k]) ++ w := by
                simp [List.append_assoc]
              have hrot := List.rotate_append_length_eq
                (List.replicate l (0 : Fin (k + 1)) ++ [Fin.last k]) w
              simp only [List.length_append, List.length_replicate, List.length_singleton] at hrot
              rw [hassoc, hrot, List.append_assoc]
            have hkeyR1_split : keyR1.val =
                (List.replicate l 0 ++ [Fin.last k] ++ w.dropLast) ++ [w.getLast hw_ne] := by
              rw [hkeyR1_eq, hσ_last]
              conv_lhs => rw [← List.dropLast_append_getLast hw_ne]
              simp [List.append_assoc]
            have hlt_v' : vertexColexLT keyR1 v' := by
              rw [vertexColexLT_iff, colexLT_iff_exists_of_length_eq
                (by rw [keyR1.length_val, v'.length_val])]
              exact ⟨List.replicate l 0 ++ [Fin.last k] ++ w.dropLast,
                w ++ List.replicate l 0, w.getLast hw_ne, Fin.last k, [],
                by simpa using hkeyR1_split, by simpa using hv'_val, hw_last_lt⟩
            exact (not_vertexColexLT_iff_le.mpr
              (isKeyWord_keyAt n (k + 1) (r + 1) hr (l + 1))) hlt_v'
          have hpred_val : predR1.val = σ :: w ++ List.replicate l 0 :=
            predOfKey_eq_of_eq_replicate_zero_cons hkeyR1_eq
          have hlast_in_pred : Fin.last k ∈ predR1.val := by
            rw [hpred_val, List.mem_append, List.mem_cons]
            exact Or.inl (Or.inr hlast_in_w)
          exact hlast_not_pred hlast_in_pred
        have hcons_ins : ∀ (L₁ L₂ : List (DeBruijnVertex (Fin (k + 1)) n))
            (x : DeBruijnVertex (Fin (k + 1)) n) (C : List (DeBruijnVertex (Fin (k + 1)) n)),
            x ∉ L₁ → insertAfter (L₁ ++ L₂) x C = L₁ ++ insertAfter L₂ x C := by
          intro L₁ L₂ x C hx
          induction L₁ with
          | nil => rfl
          | cons a t ih_L =>
            simp only [List.mem_cons, not_or] at hx
            rw [List.cons_append, insertAfter_cons, ite_eq_right (fun h ↦ absurd h.symm hx.1),
              ih_L hx.2, List.cons_append]
        rw [hcons_ins _ _ _ _ hpred_not_mem]
        exact ⟨_, rfl⟩
  rw [cycleJoiningSeq_def, cycleJoiningStage_def]
  exact hall_after (keyWordCount n (k + 1) - 1)
    (Nat.sub_lt (keyWordCount_pos n (k + 1) (Nat.le_succ_of_le hk)) Nat.one_pos)
    (Nat.le_sub_one_of_lt hlt_c)

@[simp]
lemma liftVertex_castSuccVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) :
    liftVertex (castSuccVertex u) = liftVertex u := by
  ext1
  simp [List.map_map, Function.comp_def]

lemma map_liftVertex_cycleJoiningSeq_prefix (n : ℕ) (hn : 1 ≤ n) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂), k₁ ≤ k₂ →
      (cycleJoiningSeq n k₁ hn hk₁).map liftVertex <+:
        (cycleJoiningSeq n k₂ hn hk₂).map liftVertex
  | k₁, k₂, hk₁, hk₂, hle => by
    induction hle with
    | refl => exact ⟨[], List.append_nil _⟩
    | @step k₂ hk₁₂ ih =>
      have hk₂' : 1 ≤ k₂ := le_trans hk₁ hk₁₂
      refine (ih hk₂').trans ?_
      obtain ⟨tail, hpref⟩ := map_castSuccVertex_cycleJoiningSeq_prefix n k₂ hn hk₂'
      have hmap : ((cycleJoiningSeq n k₂ hn hk₂').map castSuccVertex).map liftVertex =
          (cycleJoiningSeq n k₂ hn hk₂').map liftVertex := by
        simp [List.map_map, Function.comp_def]
      refine ⟨tail.map liftVertex, ?_⟩
      calc (cycleJoiningSeq n k₂ hn hk₂').map liftVertex ++ tail.map liftVertex
          = ((cycleJoiningSeq n k₂ hn hk₂').map castSuccVertex).map liftVertex ++
              tail.map liftVertex := by rw [hmap]
        _ = ((cycleJoiningSeq n k₂ hn hk₂').map castSuccVertex ++ tail).map liftVertex :=
              List.map_append.symm
        _ = (cycleJoiningSeq n (k₂ + 1) hn hk₂).map liftVertex := by rw [hpref]

/-- Infinite cycle-joining `n`-De Bruijn sequence `D(n) = ⋃_{k=1}^∞ D(n, k)` over `ℕ` (`1 ≤ n`). -/
def infCycleJoining (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : DeBruijnVertex ℕ n :=
  liftVertex ((cycleJoiningSeq n (i + 1) hn (Nat.succ_pos i))[i]'(by
    rw [(cycleJoiningSeq_isDeBruijnSeq n (i + 1) hn (Nat.succ_pos i)).length_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (Nat.le_self_pow (by omega) (i + 1))))

lemma infCycleJoining_eq_liftVertex (n k i : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : i < (cycleJoiningSeq n k hn hk).length) :
    infCycleJoining n hn i = liftVertex ((cycleJoiningSeq n k hn hk)[i]'hi) := by
  set m := max k (i + 1)
  have hm_k : k ≤ m := le_max_left k (i + 1)
  have hm_i : i + 1 ≤ m := le_max_right k (i + 1)
  have hm_pos : 1 ≤ m := le_trans (Nat.succ_pos i) hm_i
  have hpref_k := map_liftVertex_cycleJoiningSeq_prefix n hn hk hm_pos hm_k
  have hpref_i := map_liftVertex_cycleJoiningSeq_prefix n hn (Nat.succ_pos i) hm_pos hm_i
  have hi_map_k : i < ((cycleJoiningSeq n k hn hk).map liftVertex).length := by simpa using hi
  have hi_len_i : i < (cycleJoiningSeq n (i + 1) hn (Nat.succ_pos i)).length := by
    rw [(cycleJoiningSeq_isDeBruijnSeq n (i + 1) hn (Nat.succ_pos i)).length_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_self_pow (by omega) (i + 1))
  have hi_map_i : i < ((cycleJoiningSeq n (i + 1) hn (Nat.succ_pos i)).map liftVertex).length := by
    simpa using hi_len_i
  have h1 := hpref_k.getElem hi_map_k
  have h2 := hpref_i.getElem hi_map_i
  simp only [List.getElem_map] at h1 h2
  exact h2.trans h1.symm

lemma map_liftVertex_cycleJoiningSeq_eq_ofFn (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (cycleJoiningSeq n k hn hk).map liftVertex =
      List.ofFn (fun i : Fin (k ^ n) ↦ infCycleJoining n hn i.1) := by
  have hlen : (cycleJoiningSeq n k hn hk).length = k ^ n :=
    (cycleJoiningSeq_isDeBruijnSeq n k hn hk).length_eq
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  rw [List.length_ofFn] at hi₂
  rw [List.getElem_map, List.getElem_ofFn, infCycleJoining_eq_liftVertex n k i hn hk (by omega)]

private lemma mem_le_foldr_max : ∀ (xs : List ℕ) {a : ℕ}, a ∈ xs → a ≤ xs.foldr max 0
  | [], _, ha => by simp at ha
  | x :: xs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact le_max_left _ _
    · exact le_trans (mem_le_foldr_max xs ha') (le_max_right _ _)

/-- `D(n) = ⋃_{k=1}^∞ D(n, k)` is an infinite `n`-De Bruijn sequence over `ℕ` for every
`1 ≤ n`. -/
theorem infCycleJoining_isInfDeBruijnSeq (n : ℕ) (hn : 1 ≤ n) :
    IsInfDeBruijnSeq n (infCycleJoining n hn) := by
  refine ⟨⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩, fun i ↦ ?_⟩
  · set k := max i j + 1
    have hk : 1 ≤ k := Nat.succ_pos _
    have hi : i < (cycleJoiningSeq n k hn hk).length := by
      rw [(cycleJoiningSeq_isDeBruijnSeq n k hn hk).length_eq]
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) k)
    have hj : j < (cycleJoiningSeq n k hn hk).length := by
      rw [(cycleJoiningSeq_isDeBruijnSeq n k hn hk).length_eq]
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) k)
    rw [infCycleJoining_eq_liftVertex n k i hn hk hi,
      infCycleJoining_eq_liftVertex n k j hn hk hj] at hij
    exact (List.Nodup.getElem_inj_iff (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1).mp
      (liftVertex_injective hij)
  · set k := v.val.foldr max 0 + 1
    have hk : 1 ≤ k := Nat.succ_pos _
    have hlt_k : ∀ a ∈ v.val, a < k := fun a ha ↦ Nat.lt_succ_of_le (mem_le_foldr_max v.val ha)
    let u : DeBruijnVertex (Fin k) n :=
      DeBruijnVertex.mk (v.val.pmap (fun a (ha : a < k) ↦ ⟨a, ha⟩) hlt_k)
        (by simp [v.length_val])
    have huv : liftVertex u = v := by
      ext1
      refine List.ext_getElem (by simp [u, v.length_val]) fun i hi₁ hi₂ ↦ ?_
      simp [u]
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ((cycleJoiningSeq_isDeBruijnSeq n k hn hk).2.1 u)
    refine ⟨i, ?_⟩
    rw [infCycleJoining_eq_liftVertex n k i hn hk hi, hi_eq, huv]
  · set k := i + 2
    have hk : 1 ≤ k := by omega
    have hi1 : i + 1 < (cycleJoiningSeq n k hn hk).length := by
      rw [(cycleJoiningSeq_isDeBruijnSeq n k hn hk).length_eq]
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) k)
    rw [infCycleJoining_eq_liftVertex n k i hn hk (Nat.lt_of_succ_lt hi1),
      infCycleJoining_eq_liftVertex n k (i + 1) hn hk hi1, deBruijnAdj_liftVertex]
    exact (List.isChain_iff_getElem.mp (cycleJoiningSeq_isDeBruijnSeq n k hn hk).2.2.1) i hi1

end InfiniteSequence

end Papers.arxiv_2104_02999
