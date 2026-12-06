module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.OneToBinaryGadget

import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Reduction `MP_⋆(H_2) ≤_P MP_∅^{\tilde{σ}}(H_3)` and Proposition 5.9

This module proves the main theorem `prop_twotoincomplete` (Proposition 5.9 /
`prop:twotoincomplete`, `mpartition_arxiv.tex:779-826`) of Barsukov and Kanté (`arXiv:2107.13809`):
for every Bulín-style tuple-substitution gadget scheme `S : BulinGadgetScheme` satisfying
Conditions 1--5 (`mpartition_arxiv.tex:758-773`) and every nontrivial ternary `⋆`-structure `H_3`
(`IsNontrivialTarget H_3`, Observation 2.8), `MP_⋆^{\tilde{σ}}(H_3)` reduces in polynomial time to
`MP_⋆(S.toGraph H_3)` and `MP_⋆(S.toGraph H_3)` reduces in polynomial time to
`MP_∅^{\tilde{σ}}(H_3)`.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

section Reachability

/-- One transitive expansion step of a subset `cur ⊆ {0, ..., n - 1}` along `step`. -/
@[expose] def reachStep (n : ℕ) (step : ℕ → ℕ → Bool) (cur : List ℕ) : List ℕ :=
  (List.range n).filter fun v ↦ cur.any (· == v) || cur.any (fun u ↦ step u v)

/-- Sorted list of all `v < n` reachable from `src < n` in at most `k` steps of `step`. -/
@[expose] def reachIter (n : ℕ) (step : ℕ → ℕ → Bool) (src : ℕ) : ℕ → List ℕ
  | 0 => (List.range n).filter (· == src)
  | k + 1 => reachStep n step (reachIter n step src k)
theorem reachStep_eq (n : ℕ) (step : ℕ → ℕ → Bool) (cur : List ℕ) :
    reachStep n step cur =
      (List.range n).filter fun v ↦ cur.any (· == v) || cur.any (fun u ↦ step u v) := rfl
theorem reachIter_zero (n : ℕ) (step : ℕ → ℕ → Bool) (src : ℕ) :
    reachIter n step src 0 = (List.range n).filter (· == src) := rfl
theorem reachIter_succ (n : ℕ) (step : ℕ → ℕ → Bool) (src k : ℕ) :
    reachIter n step src (k + 1) = reachStep n step (reachIter n step src k) := rfl

/-- Sorted equivalence/reachability class of `src` in `{0, ..., n - 1}` under `step`. -/
@[expose] def reachClass (n : ℕ) (step : ℕ → ℕ → Bool) (src : ℕ) : List ℕ :=
  reachIter n step src n

private theorem mem_reachIter_lt {n : ℕ} {step : ℕ → ℕ → Bool} {src k v : ℕ}
    (hv : v ∈ reachIter n step src k) : v < n := by
  cases k <;> exact List.mem_range.mp (List.mem_filter.mp hv).1

private theorem mem_reachIter_mono {n : ℕ} {step : ℕ → ℕ → Bool} {src : ℕ} {k₁ k₂ v : ℕ}
    (hk : k₁ ≤ k₂) (hv : v ∈ reachIter n step src k₁) : v ∈ reachIter n step src k₂ := by
  induction hk with
  | refl => exact hv
  | @step m _ ih =>
    simp only [reachIter, reachStep, List.mem_filter, List.mem_range, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq]
    exact ⟨mem_reachIter_lt ih, Or.inl ⟨v, ih, rfl⟩⟩

private theorem mem_reachIter_sound {n : ℕ} {step : ℕ → ℕ → Bool} {src k v : ℕ}
    (hv : v ∈ reachIter n step src k) :
    src < n ∧ v < n ∧
      Relation.ReflTransGen (fun a b ↦ a < n ∧ b < n ∧ step a b = true) src v := by
  induction k generalizing v with
  | zero =>
    simp only [reachIter, List.mem_filter, List.mem_range, beq_iff_eq] at hv
    rcases hv with ⟨hvn, rfl⟩
    exact ⟨hvn, hvn, .refl⟩
  | succ k ih =>
    simp only [reachIter, reachStep, List.mem_filter, List.mem_range, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨hvn, ⟨u, hu, rfl⟩ | ⟨u, hu, hst⟩⟩
    · exact ih hu
    · obtain ⟨hsn, hun, hrt⟩ := ih hu
      exact ⟨hsn, hvn, hrt.tail ⟨hun, hvn, hst⟩⟩
theorem nodup_chain_of_rtg {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, (a :: l).Nodup ∧ List.IsChain R (a :: l) ∧ (a :: l).getLast (by simp) = b := by
  classical
  induction h with
  | refl => exact ⟨[], by simp, List.isChain_singleton a, rfl⟩
  | @tail u v _ huv ih =>
    obtain ⟨l, hnd, hch, hlast⟩ := ih
    by_cases hmem : v ∈ a :: l
    · -- Truncate `a :: l` at the occurrence of `v`.
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        exact ⟨[], by simp, List.isChain_singleton a, heq.1⟩
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hnd' : (a :: (xs ++ [v])).Nodup := by
          have : (a :: (xs ++ v :: l₂)).Nodup := hnd
          rw [show a :: (xs ++ v :: l₂) = (a :: (xs ++ [v])) ++ l₂ by simp] at this
          exact this.sublist (List.sublist_append_left _ _)
        have hch' : List.IsChain R (a :: (xs ++ [v])) := by
          have : List.IsChain R ((a :: (xs ++ [v])) ++ l₂) := by simpa using hch
          exact (List.isChain_append.mp this).1
        exact ⟨xs ++ [v], hnd', hch', by simp⟩
    · refine ⟨l ++ [v], ?_, ?_, by simp⟩
      · rw [show a :: (l ++ [v]) = (a :: l) ++ [v] by rfl, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun x hx y hy hxy ↦ by
          rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hmem hx⟩
      · rw [show a :: (l ++ [v]) = (a :: l) ++ [v] by rfl, List.isChain_append]
        refine ⟨hch, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [List.getLast?_eq_some_getLast (by simp), Option.mem_def, Option.some.injEq] at hx
        rw [← hx, ← hy, hlast]; exact huv
theorem mem_reachClass_iff {n : ℕ} {step : ℕ → ℕ → Bool} {src v : ℕ} :
    v ∈ reachClass n step src ↔
      src < n ∧ v < n ∧
        Relation.ReflTransGen (fun a b ↦ a < n ∧ b < n ∧ step a b = true) src v := by
  refine ⟨fun h ↦ mem_reachIter_sound h, fun ⟨hsn, hvn, hrt⟩ ↦ ?_⟩
  obtain ⟨l, hnd, hch, hlast⟩ := nodup_chain_of_rtg hrt
  have hsub : ∀ x ∈ src :: l, x ∈ List.range n := by
    intro x hx
    rw [List.mem_range]
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact hsn
    · have hall : ∀ (c : ℕ) (cs : List ℕ),
          List.IsChain (fun a b ↦ a < n ∧ b < n ∧ step a b = true) (c :: cs) →
          ∀ y ∈ cs, y < n := by
        intro c cs hc
        induction cs generalizing c with
        | nil => intro y hy; cases hy
        | cons d ds ih =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hys
          · exact (List.IsChain.rel hc).2.1
          · exact ih d (List.IsChain.tail hc) y hys
      exact hall src l hch x hxl
  have hlen : l.length ≤ n := by
    have hcard : (src :: l).toFinset.card ≤ (List.range n).toFinset.card :=
      Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
      List.length_cons, List.length_range] at hcard
    omega
  have hin : (src :: l).getLast (by simp) ∈ reachIter n step src l.length := by
    suffices ∀ (m : List ℕ),
        List.IsChain (fun a b ↦ a < n ∧ b < n ∧ step a b = true) (src :: m) →
        (src :: m).getLast (by simp) ∈ reachIter n step src m.length from this l hch
    intro m
    induction m using List.reverseRecOn with
    | nil => intro _; simp [reachIter, hsn]
    | append_singleton ms z ih =>
      intro hcm
      have hprefix : List.IsChain (fun a b ↦ a < n ∧ b < n ∧ step a b = true) (src :: ms) := by
        rw [show src :: (ms ++ [z]) = (src :: ms) ++ [z] by rfl, List.isChain_append] at hcm
        exact hcm.1
      have hprev := ih hprefix
      have hrel : (fun a b ↦ a < n ∧ b < n ∧ step a b = true)
          ((src :: ms).getLast (by simp)) z := by
        rw [show src :: (ms ++ [z]) = (src :: ms) ++ [z] by rfl, List.isChain_append] at hcm
        exact hcm.2.2 _ (List.getLast?_eq_some_getLast (by simp)) z rfl
      simp only [List.length_append, List.length_singleton, reachIter, reachStep, List.mem_filter,
        List.mem_range, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      have hlast_eq : (src :: (ms ++ [z])).getLast (by simp) = z := by simp
      rw [hlast_eq]
      exact ⟨hrel.2.1, Or.inr ⟨_, hprev, hrel.2.2⟩⟩
  rw [hlast] at hin
  exact mem_reachIter_mono hlen hin
theorem reachClass_eq_of_symm {n : ℕ} {step : ℕ → ℕ → Bool}
    (hsym : ∀ a b, step a b = step b a) {u v : ℕ}
    (hv : v ∈ reachClass n step u) :
    reachClass n step u = reachClass n step v := by
  obtain ⟨hun, hvn, huv⟩ := mem_reachClass_iff.mp hv
  have hvu : Relation.ReflTransGen (fun a b ↦ a < n ∧ b < n ∧ step a b = true) v u := by
    clear hv hvn
    induction huv with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      exact Relation.ReflTransGen.trans (.single ⟨hab.2.1, hab.1, hsym a b ▸ hab.2.2⟩) ih
  have hiff : ∀ w, w ∈ reachClass n step u ↔ w ∈ reachClass n step v := fun w ↦ by
    simp only [mem_reachClass_iff]
    exact ⟨fun ⟨_, hwn, huw⟩ ↦ ⟨hvn, hwn, hvu.trans huw⟩,
      fun ⟨_, hwn, hvw⟩ ↦ ⟨hun, hwn, huv.trans hvw⟩⟩
  have hsub1 : (reachClass n step u).Sublist (List.range n) := by
    dsimp [reachClass]; cases n <;> exact List.filter_sublist
  have hsub2 : (reachClass n step v).Sublist (List.range n) := by
    dsimp [reachClass]; cases n <;> exact List.filter_sublist
  have hpw1 := List.Pairwise.sublist hsub1 List.pairwise_lt_range
  have hpw2 := List.Pairwise.sublist hsub2 List.pairwise_lt_range
  exact ((List.perm_ext_iff_of_nodup (List.nodup_range.sublist hsub1)
      (List.nodup_range.sublist hsub2)).mpr hiff).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (hpw1.imp le_of_lt) (hpw2.imp le_of_lt)
theorem headD_reachClass_mem {n : ℕ} {step : ℕ → ℕ → Bool} {u : ℕ} (hu : u < n) :
    (reachClass n step u).headD u ∈ reachClass n step u := by
  have hmem : u ∈ reachClass n step u := mem_reachClass_iff.mpr ⟨hu, hu, .refl⟩
  cases hc : reachClass n step u with
  | nil => rw [hc] at hmem; cases hmem
  | cons a as => simp
theorem headD_reachClass_eq_iff {n : ℕ} {step : ℕ → ℕ → Bool}
    (hsym : ∀ a b, step a b = step b a) {u v : ℕ} (hu : u < n) (hv : v < n) :
    (reachClass n step u).headD u = (reachClass n step v).headD v ↔
      v ∈ reachClass n step u := by
  constructor
  · intro heq
    have hm1 := headD_reachClass_mem (step := step) hu
    have hm2 := headD_reachClass_mem (step := step) hv
    rw [← heq] at hm2
    have hcl1 := reachClass_eq_of_symm hsym hm1
    have hcl2 := reachClass_eq_of_symm hsym hm2
    rw [hcl1.trans hcl2.symm]
    exact mem_reachClass_iff.mpr ⟨hv, hv, .refl⟩
  · intro hvu
    have hcl := reachClass_eq_of_symm hsym hvu
    have hmu : u ∈ reachClass n step u := mem_reachClass_iff.mpr ⟨hu, hu, .refl⟩
    cases hc : reachClass n step u with
    | nil => rw [hc] at hmu; cases hmu
    | cons a as => rw [← hcl, hc]; rfl

theorem headD_reachClass_idem {n : ℕ} {step : ℕ → ℕ → Bool}
    (hsym : ∀ a b, step a b = step b a) {u : ℕ} (hu : u < n) :
    let r := (reachClass n step u).headD u
    r < n ∧ (reachClass n step r).headD r = r := by
  dsimp only
  have hm := headD_reachClass_mem (step := step) hu
  have hrn : (reachClass n step u).headD u < n := (mem_reachClass_iff.mp hm).2.1
  refine ⟨hrn, ?_⟩
  rw [← reachClass_eq_of_symm hsym hm]
  cases hc : reachClass n step u with
  | nil => rw [hc] at hm; cases hm
  | cons a as => rfl

/-- Polynomial-time computability of `reachClass (n x) (step x) (src x)` via `List.foldl` of
`reachStep` over `List.range (n x)`. -/
private theorem computableInPolyTime_reachClass {γ : Type} {encG : γ ↪ List Bool}
    {n src : γ → ℕ} {step : γ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n encG encUnary)
    (hsrc : ComputableInPolyTime src encG encUnary)
    (hstep : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ step p.1.1 p.1.2 p.2)
      (encPair (encPair encG encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ reachClass (n x) (step x) (src x)) encG (encList encUnary) := by
  have heq : ∀ x, reachClass (n x) (step x) (src x) =
      (List.range (n x)).foldl (fun cur _ ↦ reachStep (n x) (step x) cur)
        ((List.range (n x)).filter (· == src x)) := fun x ↦ by
    have haux : ∀ k, (List.range k).foldl (fun cur _ ↦ reachStep (n x) (step x) cur)
        ((List.range (n x)).filter (· == src x)) = reachIter (n x) (step x) (src x) k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl
    exact (haux (n x)).symm
  have hinit : ComputableInPolyTime (fun x ↦ (List.range (n x)).filter (· == src x))
      encG (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encG encUnary)
    exact ComputableInPolyTime.unary_beq hp.snd' (hsrc.comp hp.fst')
  have hbody : ComputableInPolyTime
      (fun q : (γ × List ℕ) × ℕ ↦ reachStep (n q.1.1) (step q.1.1) q.1.2)
      (encPair (encPair encG (encList encUnary)) encUnary) (encList encUnary) := by
    let Q := (γ × List ℕ) × ℕ
    let encQ : Q ↪ List Bool := encPair (encPair encG (encList encUnary)) encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (hn.comp hq.fst'.fst')) ?_
    let R := Q × ℕ
    let encR : R ↪ List Bool := encPair encQ encUnary
    have hr := ComputableInPolyTime.id' (encIn := encR)
    have hcur : ComputableInPolyTime (fun r : R ↦ r.1.1.2) encR (encList encUnary) :=
      hr.fst'.fst'.snd'
    have hany1 : ComputableInPolyTime (fun r : R ↦ r.1.1.2.any (· == r.2)) encR encBool := by
      refine ComputableInPolyTime.anyWithInput hcur ?_
      have hs := ComputableInPolyTime.id' (encIn := encPair encR encUnary)
      exact ComputableInPolyTime.unary_beq hs.snd' hs.fst'.snd'
    have hany2 : ComputableInPolyTime
        (fun r : R ↦ r.1.1.2.any fun u ↦ step r.1.1.1 u r.2) encR encBool := by
      refine ComputableInPolyTime.anyWithInput hcur ?_
      have hs := ComputableInPolyTime.id' (encIn := encPair encR encUnary)
      exact hstep.comp ((hs.fst'.fst'.fst'.fst'.prod hs.snd').prod hs.fst'.snd')
    exact ptOr hany1 hany2
  have hfold : ComputableInPolyTime
      (fun x ↦ (List.range (n x)).foldl (fun cur _ ↦ reachStep (n x) (step x) cur)
        ((List.range (n x)).filter (· == src x)))
      encG (encList encUnary) :=
    ComputableInPolyTime.foldlWith ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hn) hinit hbody
      (B := fun x ↦ (encList encUnary (List.range (n x))).length)
      (ComputableInPolyTime.range.comp hn).polyBounded_length
      (fun x i hi ↦ by
        have hsub :
            (((List.range (n x)).take i).foldl (fun cur _ ↦ reachStep (n x) (step x) cur)
              ((List.range (n x)).filter (· == src x))).Sublist (List.range (n x)) := by
          induction i with
          | zero => exact List.filter_sublist
          | succ j _ =>
            have hj : j < (List.range (n x)).length := Nat.lt_of_succ_le hi
            rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact List.filter_sublist
        have hsub_len : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ →
            (encList encUnary l₁).length ≤ (encList encUnary l₂).length := by
          intro l₁ l₂ hs
          induction hs with
          | slnil => exact le_rfl
          | cons _ _ ih => simp only [encList_cons, List.length_append]; omega
          | cons_cons _ _ ih => simp only [encList_cons, List.length_append]; omega
        exact hsub_len hsub)
  exact hfold.of_enc_eq fun x ↦ by rw [heq]

end Reachability

namespace BulinGadgetScheme

/-- Split-leaf component `⋆`-graph `Â_rep` associated to an internal vertex `rep ∈ A \ A_3`:
vertices `0 .. |leaves| - 1` are split port leaves `(b, c)` (`b ∈ A_3, c ∈ [rep]_eq`, non-zero edge
between `b` and `c`) with base-to-base edges `S.baseEdge`, and vertices `|leaves| .. |leaves| +
|cls| - 1` are the internal vertices `c ∈ [rep]_eq` with induced edges from `A`. -/
@[expose] def rawSplitComp (S : BulinGadgetScheme) (raw : ℕ × List (List PosetStar))
    (mb : List Bool) (rep : ℕ) :
    List (ℕ × ℕ) × List ℕ × FinRelStruct FinSignature.dirGraphSig PosetStar :=
  let n := raw.1
  let isB (u : ℕ) : Bool := mb.getD u false
  let ev (u v : ℕ) : PosetStar := rawLookup .zero 0 2 raw [u, v]
  let intSt (u v : ℕ) : Bool := !isB u && !isB v && ((ev u v != .zero) || (ev v u != .zero))
  let cls : List ℕ := reachClass n intSt rep
  let leaves : List (ℕ × ℕ) := cls.flatMap fun c ↦
    ((List.range n).filter fun b ↦ isB b && ((ev b c != .zero) || (ev c b != .zero))).map
      fun b ↦ (b, c)
  let mL := leaves.length
  let mC := cls.length
  let B : FinRelStruct FinSignature.dirGraphSig PosetStar :=
    { numVerts := mL + mC
      struct :=
        { interp := fun _ u ↦
            let x := (u 0).1
            let y := (u 1).1
            if x < mL then
              if y < mL then S.baseEdge
              else
                let lc := leaves.getD x (0, 0)
                let cy := cls.getD (y - mL) 0
                if lc.2 == cy then ev lc.1 cy else .zero
            else
              let cx := cls.getD (x - mL) 0
              if y < mL then
                let lc := leaves.getD y (0, 0)
                if lc.2 == cx then ev cx lc.1 else .zero
              else
                let cy := cls.getD (y - mL) 0
                ev cx cy } }
  (leaves, cls, B)

theorem rawSplitComp_numVerts (S : BulinGadgetScheme) (raw : ℕ × List (List PosetStar))
    (mb : List Bool) (rep : ℕ) :
    (S.rawSplitComp raw mb rep).2.2.numVerts =
      (S.rawSplitComp raw mb rep).1.length + (S.rawSplitComp raw mb rep).2.1.length := rfl

theorem rawSplitComp_snd_fst (S : BulinGadgetScheme) (raw : ℕ × List (List PosetStar))
    (mb : List Bool) (rep : ℕ) :
    (S.rawSplitComp raw mb rep).2.1 =
      reachClass raw.1
        (fun u v ↦ !mb.getD u false && !mb.getD v false &&
          ((rawLookup .zero 0 2 raw [u, v] != .zero) ||
           (rawLookup .zero 0 2 raw [v, u] != .zero))) rep := rfl

theorem rawSplitComp_fst (S : BulinGadgetScheme) (raw : ℕ × List (List PosetStar))
    (mb : List Bool) (rep : ℕ) :
    (S.rawSplitComp raw mb rep).1 =
      (S.rawSplitComp raw mb rep).2.1.flatMap fun c ↦
        ((List.range raw.1).filter fun b ↦ mb.getD b false &&
          ((rawLookup .zero 0 2 raw [b, c] != .zero) ||
           (rawLookup .zero 0 2 raw [c, b] != .zero))).map fun b ↦ (b, c) := rfl

theorem rawSplitComp_interp (S : BulinGadgetScheme) (raw : ℕ × List (List PosetStar))
    (mb : List Bool) (rep : ℕ) (r : Fin 1)
    (u : Fin 2 → Fin (S.rawSplitComp raw mb rep).2.2.numVerts) :
    (S.rawSplitComp raw mb rep).2.2.struct.interp r u =
      let sc := S.rawSplitComp raw mb rep
      let mL := sc.1.length
      if (u 0).1 < mL then
        if (u 1).1 < mL then S.baseEdge
        else
          let lc := sc.1.getD (u 0).1 (0, 0)
          let cy := sc.2.1.getD ((u 1).1 - mL) 0
          if lc.2 == cy then rawLookup .zero 0 2 raw [lc.1, cy] else .zero
      else
        let cx := sc.2.1.getD ((u 0).1 - mL) 0
        if (u 1).1 < mL then
          let lc := sc.1.getD (u 1).1 (0, 0)
          if lc.2 == cx then rawLookup .zero 0 2 raw [cx, lc.1] else .zero
        else
          let cy := sc.2.1.getD ((u 1).1 - mL) 0
          rawLookup .zero 0 2 raw [cx, cy] := rfl

/-- Port-pinning self-reduction graph `pinPort S v B u p` testing whether there exists a
homomorphism `h : B → T^v` sending base vertex `u < mL` to port `p ∈ {0, 1, 2}`. -/
@[expose] def pinPort (S : BulinGadgetScheme) (v : PosetStar)
    (B : FinRelStruct FinSignature.dirGraphSig PosetStar) (mL u : ℕ) (p : Fin 3) :
    FinRelStruct FinSignature.dirGraphSig PosetStar where
  numVerts := B.numVerts + (3 + S.numInt)
  struct :=
    { interp := fun _ t ↦
        let x := (t 0).1
        let y := (t 1).1
        if hx : x < B.numVerts then
          if hy : y < B.numVerts then B.struct.interp 0 ![⟨x, hx⟩, ⟨y, hy⟩]
          else
            let w := y - B.numVerts
            if hw3 : w < 3 then (if x < mL then S.baseEdge else .zero)
            else
              let j : Fin S.numInt := ⟨w - 3, by have := (t 1).2; dsimp [w, y] at *; omega⟩
              if x == u && S.portOf j == some p then S.portToInt v j else .zero
        else
          let wx := x - B.numVerts
          if hy : y < B.numVerts then
            if hwx3 : wx < 3 then (if y < mL then S.baseEdge else .zero)
            else
              let j : Fin S.numInt := ⟨wx - 3, by have := (t 0).2; dsimp [wx, x] at *; omega⟩
              if y == u && S.portOf j == some p then S.intToPort v j else .zero
          else
            let wy := y - B.numVerts
            (S.gadgetGraph v).struct.interp 0
              ![⟨wx, by have := (t 0).2; dsimp [wx, x]; omega⟩,
                ⟨wy, by have := (t 1).2; dsimp [wy, y]; omega⟩] }

theorem pinPort_mem_iff (S : BulinGadgetScheme) (v : PosetStar)
    (B : FinRelStruct FinSignature.dirGraphSig PosetStar) (mL : ℕ)
    (hB_base : ∀ x : Fin B.numVerts, x.1 < mL → B.struct.interp 0 ![x, x] = S.baseEdge)
    (hB_int : ∀ x : Fin B.numVerts, ¬ x.1 < mL → B.struct.interp 0 ![x, x] = .zero)
    {u : Fin B.numVerts} (hu : u.1 < mL) (p : Fin 3) :
    pinPort S v B mL u.1 p ∈ MPStarGraph (S.gadgetGraph v) ↔
      ∃ h : B.struct.Hom (S.gadgetGraph v).struct,
        h u = ⟨p.1, by simp only [BulinData.gadgetGraph_numVerts]; omega⟩ := by
  have hle_zero : ∀ {a : PosetStar}, a ≤ .zero → a = .zero := fun {a} ha ↦ by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hport_iff : ∀ (h : B.struct.Hom (S.gadgetGraph v).struct) (x : Fin B.numVerts),
      (h x).1 < 3 ↔ x.1 < mL := by
    intro h x
    have hrel := h.map_rel 0 ![x, x]
    have hco : h ∘ ![x, x] = ![h x, h x] := by funext s; fin_cases s <;> rfl
    rw [hco] at hrel
    constructor
    · intro hlt
      by_contra hge
      rw [hB_int x hge, S.gadgetGraph_interp_port_port v 0 hlt hlt] at hrel
      exact S.baseEdge_incomp_zero.2 hrel
    · intro hlt
      by_contra hge
      rw [hB_base x hlt, S.gadgetGraph_interp_int_int v 0 hge hge, S.intEdge_self] at hrel
      exact S.baseEdge_incomp_zero.1 hrel
  constructor
  · rintro ⟨H⟩
    let h : B.struct.Hom (S.gadgetGraph v).struct :=
      { toFun := fun x ↦ H ⟨x.1, by dsimp [pinPort]; omega⟩
        map_rel' := fun r t ↦ by
          obtain rfl : r = 0 := Fin.eq_zero r
          have hle := H.map_rel 0 ![⟨(t 0).1, by dsimp [pinPort]; omega⟩,
            ⟨(t 1).1, by dsimp [pinPort]; omega⟩]
          have ht : ![t 0, t 1] = t := by funext s; fin_cases s <;> rfl
          dsimp [pinPort] at hle
          simp only [(t 0).2, (t 1).2, ↓reduceDIte, ht] at hle
          convert hle using 2
          congr 1; funext s; fin_cases s <;> rfl }
    let e : (S.gadgetGraph v).struct.Hom (S.gadgetGraph v).struct :=
      { toFun := fun w ↦ H ⟨B.numVerts + w.1, by
          have hw : w.1 < 3 + S.numInt := w.2; dsimp [pinPort]; omega⟩
        map_rel' := fun r t ↦ by
          obtain rfl : r = 0 := Fin.eq_zero r
          have ht0 : (t 0).1 < 3 + S.numInt := (t 0).2
          have ht1 : (t 1).1 < 3 + S.numInt := (t 1).2
          have hle := H.map_rel 0 ![⟨B.numVerts + (t 0).1, by dsimp [pinPort]; omega⟩,
            ⟨B.numVerts + (t 1).1, by dsimp [pinPort]; omega⟩]
          have ht : ![t 0, t 1] = t := by funext s; fin_cases s <;> rfl
          have hn0 : ¬ B.numVerts + (t 0).1 < B.numVerts := by omega
          have hn1 : ¬ B.numVerts + (t 1).1 < B.numVerts := by omega
          dsimp [pinPort] at hle
          simp only [hn0, hn1, ↓reduceDIte] at hle
          convert hle using 1
          · congr 1; funext s; fin_cases s <;>
              exact Fin.ext (Nat.add_sub_cancel_left B.numVerts _).symm
          · congr 1; funext s; fin_cases s <;> rfl }
    refine ⟨h, ?_⟩
    have hhu : (h u).1 < 3 := (hport_iff h u).mpr hu
    obtain ⟨j, hjp, hnz⟩ := S.gadget_hasPort v p
    let wj : Fin (S.gadgetGraph v).numVerts :=
      ⟨3 + j.1, by simp only [BulinData.gadgetGraph_numVerts]; omega⟩
    have hnwj : ¬ wj.1 < 3 := by dsimp [wj]; omega
    have hej_int : ¬ (e wj).1 < 3 := by
      intro hlt
      have hrel := e.map_rel 0 ![wj, wj]
      have hco : e ∘ ![wj, wj] = ![e wj, e wj] := by funext s; fin_cases s <;> rfl
      rw [hco, S.gadgetGraph_interp_int_int v 0 hnwj hnwj, S.intEdge_self,
        S.gadgetGraph_interp_port_port v 0 hlt hlt] at hrel
      exact S.baseEdge_incomp_zero.2 hrel
    let j' : Fin S.numInt := ⟨(e wj).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hej_int)
      (e wj).2⟩
    let wp : Fin (S.gadgetGraph v).numVerts :=
      ⟨p.1, by simp only [BulinData.gadgetGraph_numVerts]; omega⟩
    have hep : e wp = wp := Fin.ext (S.gadget_hom_fixes_ports e p)
    have hwp3 : wp.1 < 3 := p.2
    have hwj_sub : (⟨wj.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnwj) wj.2⟩ :
        Fin S.numInt) = j := Fin.ext (by dsimp [wj]; omega)
    have hj'_p : S.portOf j' = some p := by
      rcases hnz with h1 | h2
      · have hle := e.map_rel 0 ![wj, wp]
        have hco : e ∘ ![wj, wp] = ![e wj, wp] := by
          funext s; fin_cases s
          · rfl
          · exact hep
        rw [hco, S.gadgetGraph_interp_int_port v 0 hnwj hwp3,
          S.gadgetGraph_interp_int_port v 0 hej_int hwp3, hwj_sub, ite_eq_left hjp] at hle
        split_ifs at hle with hq
        · exact hq
        · exact absurd (hle_zero hle) h1
      · have hle := e.map_rel 0 ![wp, wj]
        have hco : e ∘ ![wp, wj] = ![wp, e wj] := by
          funext s; fin_cases s
          · exact hep
          · rfl
        rw [hco, S.gadgetGraph_interp_port_int v 0 hwp3 hnwj,
          S.gadgetGraph_interp_port_int v 0 hwp3 hej_int, hwj_sub, ite_eq_left hjp] at hle
        split_ifs at hle with hq
        · exact hq
        · exact absurd (hle_zero hle) h2
    have hj'_u : S.portOf j' = some ⟨(h u).1, hhu⟩ := by
      let vu : Fin (pinPort S v B mL u.1 p).numVerts := ⟨u.1, by dsimp [pinPort]; omega⟩
      let vj : Fin (pinPort S v B mL u.1 p).numVerts :=
        ⟨B.numVerts + (3 + j.1), by dsimp [pinPort]; omega⟩
      have hnb : ¬ B.numVerts + (3 + j.1) < B.numVerts := by omega
      have hn3 : ¬ 3 + j.1 < 3 := by omega
      rcases hnz with h1 | h2
      · have hle := H.map_rel 0 ![vj, vu]
        have hco : H ∘ ![vj, vu] = ![e wj, h u] := by funext s; fin_cases s <;> rfl
        rw [hco, S.gadgetGraph_interp_int_port v 0 hej_int hhu] at hle
        dsimp [pinPort, vu, vj] at hle
        simp only [hnb, u.2, hn3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, beq_self_eq_true,
          hjp, Bool.and_self, ↓reduceIte] at hle
        split_ifs at hle with hq
        · exact hq
        · exact absurd (hle_zero hle) h1
      · have hle := H.map_rel 0 ![vu, vj]
        have hco : H ∘ ![vu, vj] = ![h u, e wj] := by funext s; fin_cases s <;> rfl
        rw [hco, S.gadgetGraph_interp_port_int v 0 hhu hej_int] at hle
        dsimp [pinPort, vu, vj] at hle
        simp only [hnb, u.2, hn3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, beq_self_eq_true,
          hjp, Bool.and_self, ↓reduceIte] at hle
        split_ifs at hle with hq
        · exact hq
        · exact absurd (hle_zero hle) h2
    have heq : (h u).1 = p.1 := congrArg Fin.val (Option.some.inj (hj'_u.symm.trans hj'_p))
    exact Fin.ext (by dsimp only; exact heq)
  · rintro ⟨h, hhu⟩
    have hz_bound : ∀ z : Fin (pinPort S v B mL u.1 p).numVerts, ¬ z.1 < B.numVerts →
        z.1 - B.numVerts < (S.gadgetGraph v).numVerts := fun z hz ↦ by
      have := z.2; rw [BulinData.gadgetGraph_numVerts]; dsimp [pinPort] at this; omega
    let F (z : Fin (pinPort S v B mL u.1 p).numVerts) : Fin (S.gadgetGraph v).numVerts :=
      if hz : z.1 < B.numVerts then h ⟨z.1, hz⟩ else ⟨z.1 - B.numVerts, hz_bound z hz⟩
    refine ⟨{ toFun := F, map_rel' := fun r t ↦ ?_ }⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    have hco : F ∘ t = ![F (t 0), F (t 1)] := by funext s; fin_cases s <;> rfl
    have hpp := S.toBulinData.gadgetGraph_interp_port_port v 0 (x := F (t 0)) (y := F (t 1))
    have hpi := S.toBulinData.gadgetGraph_interp_port_int v 0 (x := F (t 0)) (y := F (t 1))
    have hip := S.toBulinData.gadgetGraph_interp_int_port v 0 (x := F (t 0)) (y := F (t 1))
    have hii := S.toBulinData.gadgetGraph_interp_int_int v 0 (x := F (t 0)) (y := F (t 1))
    rw [hco]
    dsimp only [pinPort]
    by_cases hx : (t 0).1 < B.numVerts
    · rw [dite_eq_left hx]
      by_cases hy : (t 1).1 < B.numVerts
      · rw [dite_eq_left hy]
        have hle := h.map_rel 0 ![⟨(t 0).1, hx⟩, ⟨(t 1).1, hy⟩]
        have hco' : ![F (t 0), F (t 1)] = h ∘ ![⟨(t 0).1, hx⟩, ⟨(t 1).1, hy⟩] := by
          funext s; fin_cases s <;> simp [F, hx, hy]
        rwa [hco']
      · rw [dite_eq_right hy]
        by_cases hw3 : (t 1).1 - B.numVerts < 3
        · rw [dite_eq_left hw3]
          have hpy : (F (t 1)).1 < 3 := by dsimp [F]; rw [dite_eq_right hy]; exact hw3
          by_cases hxm : (t 0).1 < mL
          · have hpx : (F (t 0)).1 < 3 := by
              dsimp [F]; rw [dite_eq_left hx]; exact (hport_iff h _).mpr hxm
            rw [ite_eq_left hxm, hpp hpx hpy]
          · have hpx : ¬ (F (t 0)).1 < 3 := by
              dsimp [F]; rw [dite_eq_left hx]; exact fun hl ↦ hxm ((hport_iff h _).mp hl)
            rw [ite_eq_right hxm, hip hpx hpy]
            split_ifs
            · exact S.zero_le_intToPort _ _
            · exact le_rfl
        · rw [dite_eq_right hw3]
          have hpy : ¬ (F (t 1)).1 < 3 := by dsimp [F]; rw [dite_eq_right hy]; exact hw3
          split_ifs with hxu
          · simp only [Bool.and_eq_true_iff, beq_iff_eq] at hxu
            have hux : (⟨(t 0).1, hx⟩ : Fin B.numVerts) = u := Fin.ext hxu.1
            have hFx : (F (t 0)).1 = p.1 := by
              dsimp [F]; rw [dite_eq_left hx, hux]; exact congrArg Fin.val hhu
            have hpx : (F (t 0)).1 < 3 := by rw [hFx]; exact p.2
            rw [hpi hpx hpy]
            have hpo : S.portOf ⟨(F (t 1)).1 - 3,
                Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hpy) (F (t 1)).2⟩ =
                some ⟨(F (t 0)).1, hpx⟩ := by
              convert hxu.2 using 2
              · exact Fin.ext (by dsimp [F]; simp [hy])
              · exact Fin.ext hFx
            rw [ite_eq_left hpo]
            exact le_of_eq (congrArg (S.portToInt v) (Fin.ext (by dsimp [F]; simp [hy])))
          · by_cases hpx : (F (t 0)).1 < 3
            · rw [hpi hpx hpy]
              split_ifs
              · exact S.zero_le_portToInt _ _
              · exact le_rfl
            · rw [hii hpx hpy]; exact S.zero_le_intEdge _ _ _
    · rw [dite_eq_right hx]
      by_cases hy : (t 1).1 < B.numVerts
      · rw [dite_eq_left hy]
        by_cases hw3 : (t 0).1 - B.numVerts < 3
        · rw [dite_eq_left hw3]
          have hpx : (F (t 0)).1 < 3 := by dsimp [F]; rw [dite_eq_right hx]; exact hw3
          by_cases hym : (t 1).1 < mL
          · have hpy : (F (t 1)).1 < 3 := by
              dsimp [F]; rw [dite_eq_left hy]; exact (hport_iff h _).mpr hym
            rw [ite_eq_left hym, hpp hpx hpy]
          · have hpy : ¬ (F (t 1)).1 < 3 := by
              dsimp [F]; rw [dite_eq_left hy]; exact fun hl ↦ hym ((hport_iff h _).mp hl)
            rw [ite_eq_right hym, hpi hpx hpy]
            split_ifs
            · exact S.zero_le_portToInt _ _
            · exact le_rfl
        · rw [dite_eq_right hw3]
          have hpx : ¬ (F (t 0)).1 < 3 := by dsimp [F]; rw [dite_eq_right hx]; exact hw3
          split_ifs with hyu
          · simp only [Bool.and_eq_true_iff, beq_iff_eq] at hyu
            have huy : (⟨(t 1).1, hy⟩ : Fin B.numVerts) = u := Fin.ext hyu.1
            have hFy : (F (t 1)).1 = p.1 := by
              dsimp [F]; rw [dite_eq_left hy, huy]; exact congrArg Fin.val hhu
            have hpy : (F (t 1)).1 < 3 := by rw [hFy]; exact p.2
            rw [hip hpx hpy]
            have hpo : S.portOf ⟨(F (t 0)).1 - 3,
                Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hpx) (F (t 0)).2⟩ =
                some ⟨(F (t 1)).1, hpy⟩ := by
              convert hyu.2 using 2
              · exact Fin.ext (by dsimp [F]; simp [hx])
              · exact Fin.ext hFy
            rw [ite_eq_left hpo]
            exact le_of_eq (congrArg (S.intToPort v) (Fin.ext (by dsimp [F]; simp [hx])))
          · by_cases hpy : (F (t 1)).1 < 3
            · rw [hip hpx hpy]
              split_ifs
              · exact S.zero_le_intToPort _ _
              · exact le_rfl
            · rw [hii hpx hpy]; exact S.zero_le_intEdge _ _ _
      · rw [dite_eq_right hy]
        exact le_of_eq (congrArg ((S.gadgetGraph v).struct.interp 0)
          (by funext s; fin_cases s <;> simp [F, hx, hy]))

/-- Classify the set `{v ∈ PosetStar | dec v B = true}` into:
* `0`: reject (`!dec .star B`)
* `1`: `∅`-labelled (`dec .zero B && dec .one B`)
* `2`: `.zero`-labelled (`dec .zero B && !dec .one B`)
* `3`: `.one`-labelled (`!dec .zero B && dec .one B`)
* `4`: `.star`-labelled (`!dec .zero B && !dec .one B && dec .star B`). -/
@[expose] def labelCode (dec0 dec1 decS : Bool) : ℕ :=
  if !decS then 0
  else if dec0 && dec1 then 1
  else if dec0 then 2
  else if dec1 then 3
  else 4

theorem labelCode_eq (dec0 dec1 decS : Bool) : labelCode dec0 dec1 decS =
    if !decS then 0 else if dec0 && dec1 then 1 else if dec0 then 2 else if dec1 then 3 else 4 :=
  rfl
/-- Map label code `c ∈ {0, 1, 2, 3, 4}` to its diagonal tag in `PosetStar`. -/
@[expose] def codeToTag : ℕ → PosetStar | 3 => .one | 4 => .star | _ => .zero
@[simp] theorem codeToTag_zero : codeToTag 0 = .zero := rfl
@[simp] theorem codeToTag_one : codeToTag 1 = .zero := rfl
@[simp] theorem codeToTag_two : codeToTag 2 = .zero := rfl
@[simp] theorem codeToTag_three : codeToTag 3 = .one := rfl
@[simp] theorem codeToTag_four : codeToTag 4 = .star := rfl
theorem codeToTag_of_ge_five {n : ℕ} (h : 5 ≤ n) : codeToTag n = .zero := by
  rcases n with _ | _ | _ | _ | _ | n <;> first | omega | rfl
/-- Map label code `c ∈ {0, 1, 2, 3, 4}` to its optional `PosetStar` value (`none` for `∅`). -/
@[expose] def codeToOptStar : ℕ → Option PosetStar
  | 2 => some .zero | 3 => some .one | 4 => some .star | _ => none
@[simp] theorem codeToOptStar_zero : codeToOptStar 0 = none := rfl
@[simp] theorem codeToOptStar_one : codeToOptStar 1 = none := rfl
@[simp] theorem codeToOptStar_two : codeToOptStar 2 = some .zero := rfl
@[simp] theorem codeToOptStar_three : codeToOptStar 3 = some .one := rfl
@[simp] theorem codeToOptStar_four : codeToOptStar 4 = some .star := rfl
theorem codeToOptStar_of_ge_five {n : ℕ} (h : 5 ≤ n) : codeToOptStar n = none := by
  rcases n with _ | _ | _ | _ | _ | n <;> first | omega | rfl

/-- Full polynomial-time reduction `A ↦ A_3` from `MP_⋆(S.toGraph H_3)` to
`MP_∅^{\tilde{σ}}(H_3)` (`mpartition_arxiv.tex:787-825`), parameterized by the three polynomial-time
deciders `dec : PosetStar → FinRelStruct dirGraphSig PosetStar → Bool` of `MP_⋆(T^v)`. -/
@[expose] def reduceRaw (S : BulinGadgetScheme)
    (dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool)
    (raw : ℕ × List (List PosetStar)) (mb : List Bool) :
    FinRelStruct ternarySig PosetEmpty :=
  let n := raw.1
  let isB (u : ℕ) : Bool := mb.getD u false
  let ev (u v : ℕ) : PosetStar := rawLookup .zero 0 2 raw [u, v]
  let baseOk : Bool := (List.range n).all fun u ↦
    if isB u then
      (List.range n).all fun v ↦ if isB v then decide (ev u v ≤ S.baseEdge) else true
    else ev u u == .zero
  let intSt (u v : ℕ) : Bool := !isB u && !isB v && ((ev u v != .zero) || (ev v u != .zero))
  let intRep (a : ℕ) : ℕ := (reachClass n intSt a).headD a
  let intReps : List ℕ := (List.range n).filter fun a ↦ !isB a && (intRep a == a)
  let codeOf (rep : ℕ) : ℕ :=
    let B := (S.rawSplitComp raw mb rep).2.2
    labelCode (dec .zero B) (dec .one B) (dec .star B)
  let allOk : Bool := baseOk && intReps.all fun rep ↦ decide (0 < codeOf rep)
  if !allOk then allStarOne ternarySig PosetEmpty
  else
    let leafPort (rep i : ℕ) : Fin 3 :=
      let sc := S.rawSplitComp raw mb rep
      let v := codeToTag (codeOf rep)
      (([0, 1, 2] : List (Fin 3)).filter fun p ↦
        dec v (pinPort S v sc.2.2 sc.1.length i p)).headD 0
    let mapSt (b₁ b₂ : ℕ) : Bool :=
      isB b₁ && isB b₂ && intReps.any fun rep ↦
        let lv := (S.rawSplitComp raw mb rep).1
        (List.range lv.length).any fun i₁ ↦
          (List.range lv.length).any fun i₂ ↦
            ((lv.getD i₁ (0, 0)).1 == b₁) && ((lv.getD i₂ (0, 0)).1 == b₂) &&
              (leafPort rep i₁ == leafPort rep i₂)
    let mapRep (b : ℕ) : ℕ := (reachClass n mapSt b).headD b
    let baseReps : List ℕ := (List.range n).filter fun b ↦ isB b && (mapRep b == b)
    let mB := baseReps.length
    let classIdx (b : ℕ) : ℕ :=
      ((List.range mB).filter fun k ↦ baseReps.getD k 0 == mapRep b).headD 0
    let portVert (r : ℕ) (p : Fin 3) : ℕ :=
      let rep := intReps.getD r 0
      let lv := (S.rawSplitComp raw mb rep).1
      let hits := (List.range lv.length).filter fun i ↦ leafPort rep i == p
      match hits with
      | i :: _ => classIdx (lv.getD i (0, 0)).1
      | [] => mB + 3 * r + p.1
    let N := mB + 3 * intReps.length
    { numVerts := N
      struct :=
        { interp := fun _ t ↦
            (List.range intReps.length).foldl (fun acc r ↦
              match codeToOptStar (codeOf (intReps.getD r 0)) with
              | some v =>
                if (portVert r 0 == (t 0).1) && (portVert r 1 == (t 1).1) &&
                    (portVert r 2 == (t 2).1) then
                  acc ⊔ posetStarEmbedEmpty v
                else acc
              | none => acc) .empty } }

/-- Multi-tape polynomial-time computability of `A ↦ S.reduceRaw dec (toRaw A) (S.markBase A)`. -/
theorem computableInPolyTime_reduce (S : BulinGadgetScheme)
    (dec : PosetStar → FinRelStruct FinSignature.dirGraphSig PosetStar → Bool)
    (hdec : ∀ v, ComputableInPolyTime (dec v) (encStar FinSignature.dirGraphSig) encBool) :
    ComputableInPolyTime (fun A ↦ S.reduceRaw dec (toRaw A) (S.markBase A))
      (encStar FinSignature.dirGraphSig) (encEmpty ternarySig) := by
  let X := (ℕ × List (List PosetStar)) × List Bool
  let encX : X ↪ List Bool := encPair (encRaw encPosetStar) (encList encBool)
  have htoX : ComputableInPolyTime (fun A ↦ (toRaw A, S.markBase A))
      (encStar FinSignature.dirGraphSig) encX :=
    (ComputableInPolyTime.of_eq (encIn := encStar FinSignature.dirGraphSig)
      (encOut := encRaw encPosetStar) fun _ ↦ rfl).prod S.cond3_ptime
  suffices hX : ComputableInPolyTime (fun x : X ↦ toRaw (S.reduceRaw dec x.1 x.2))
      encX (encRaw encPosetEmpty) by
    exact computableInPolyTime_toStruct_of_raw (hX.comp htoX) fun _ ↦ rfl
  have hx := ComputableInPolyTime.id' (encIn := encX)
  have hn : ComputableInPolyTime (fun x : X ↦ x.1.1) encX encUnary := hx.fst'.fst'
  have hisB : ∀ {γ : Type} {encG : γ ↪ List Bool} {fx : γ → X} {fu : γ → ℕ},
      ComputableInPolyTime fx encG encX → ComputableInPolyTime fu encG encUnary →
      ComputableInPolyTime (fun z ↦ (fx z).2.getD (fu z) false) encG encBool :=
    fun hfx hfu ↦ ComputableInPolyTime.listGetDWithInput hfx.snd' hfu false
  have hev : ∀ {γ : Type} {encG : γ ↪ List Bool} {fx : γ → X} {fu fv : γ → ℕ},
      ComputableInPolyTime fx encG encX → ComputableInPolyTime fu encG encUnary →
      ComputableInPolyTime fv encG encUnary →
      ComputableInPolyTime (fun z ↦ rawLookup .zero 0 2 (fx z).1 [fu z, fv z])
        encG encPosetStar := fun hfx hfu hfv ↦
    computableInPolyTime_rawLookup PosetStar.zero 0 2 hfx.fst'
      (ComputableInPolyTime.cons' hfu
        (ComputableInPolyTime.cons' hfv (ComputableInPolyTime.const [])))
  have hneZ : ComputableInPolyTime (fun v : PosetStar ↦ v != .zero) encPosetStar encBool :=
    ComputableInPolyTime.of_finite _
  have heqZ : ComputableInPolyTime (fun v : PosetStar ↦ v == .zero) encPosetStar encBool :=
    ComputableInPolyTime.of_finite _
  have hleB : ComputableInPolyTime (fun v : PosetStar ↦ decide (v ≤ S.baseEdge))
      encPosetStar encBool := ComputableInPolyTime.of_finite _
  let intSt (x : X) (u v : ℕ) : Bool :=
    !x.2.getD u false && !x.2.getD v false &&
      ((rawLookup .zero 0 2 x.1 [u, v] != .zero) || (rawLookup .zero 0 2 x.1 [v, u] != .zero))
  have hintSt : ∀ {γ : Type} {encG : γ ↪ List Bool} {fx : γ → X},
      ComputableInPolyTime fx encG encX →
      ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ intSt (fx p.1.1) p.1.2 p.2)
        (encPair (encPair encG encUnary) encUnary) encBool := by
    intro γ encG fx hfx
    have hp := ComputableInPolyTime.id' (encIn := encPair (encPair encG encUnary) encUnary)
    have hfx' := hfx.comp hp.fst'.fst'
    exact ptAnd
      (ptAnd
        (ptNot (hisB hfx' hp.fst'.snd'))
        (ptNot (hisB hfx' hp.snd')))
      (ptOr
        (hneZ.comp (hev hfx' hp.fst'.snd' hp.snd'))
        (hneZ.comp (hev hfx' hp.snd' hp.fst'.snd')))
  -- `cls (x, rep)` and `leaves (x, rep)` and `splitComp (x, rep)` in polynomial time.
  let XR := X × ℕ
  let encXR : XR ↪ List Bool := encPair encX encUnary
  have hxr := ComputableInPolyTime.id' (encIn := encXR)
  have hcls : ComputableInPolyTime (fun p : XR ↦ reachClass p.1.1.1 (intSt p.1) p.2)
      encXR (encList encUnary) :=
    computableInPolyTime_reachClass (hn.comp hxr.fst') hxr.snd' (hintSt hxr.fst')
  have hleaves : ComputableInPolyTime (fun p : XR ↦ (S.rawSplitComp p.1.1 p.1.2 p.2).1)
      encXR (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput hcls ?_
    have hc := ComputableInPolyTime.id' (encIn := encPair encXR encUnary)
    have hfilt : ComputableInPolyTime (fun q : XR × ℕ ↦
        (List.range q.1.1.1.1).filter fun b ↦
          q.1.1.2.getD b false &&
            ((rawLookup .zero 0 2 q.1.1.1 [b, q.2] != .zero) ||
             (rawLookup .zero 0 2 q.1.1.1 [q.2, b] != .zero)))
        (encPair encXR encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (hn.comp hc.fst'.fst')) ?_
      have hb := ComputableInPolyTime.id' (encIn := encPair (encPair encXR encUnary) encUnary)
      have hfx := hb.fst'.fst'.fst'
      exact ptAnd (hisB hfx hb.snd')
        (ptOr
          (hneZ.comp (hev hfx hb.snd' hb.fst'.snd'))
          (hneZ.comp (hev hfx hb.fst'.snd' hb.snd')))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hb := ComputableInPolyTime.id' (encIn := encPair (encPair encXR encUnary) encUnary)
    exact hb.snd'.prod hb.fst'.snd'
  have hsplitB : ComputableInPolyTime (fun p : XR ↦ (S.rawSplitComp p.1.1 p.1.2 p.2).2.2)
      encXR (encStar FinSignature.dirGraphSig) := by
    have hmL : ComputableInPolyTime (fun p : XR ↦ (S.rawSplitComp p.1.1 p.1.2 p.2).1.length)
        encXR encUnary := (ComputableInPolyTime.length_list _).comp hleaves
    have hmC : ComputableInPolyTime (fun p : XR ↦ (reachClass p.1.1.1 (intSt p.1) p.2).length)
        encXR encUnary := (ComputableInPolyTime.length_list _).comp hcls
    have hnB : ComputableInPolyTime
        (fun p : XR ↦ (S.rawSplitComp p.1.1 p.1.2 p.2).1.length +
          (reachClass p.1.1.1 (intSt p.1) p.2).length) encXR encUnary :=
      ComputableInPolyTime.unary_add.comp (hmL.prod hmC)
    let evalB (_ : Fin 1) (p : XR) (xs : List ℕ) : PosetStar :=
      let lv := (S.rawSplitComp p.1.1 p.1.2 p.2).1
      let cl := reachClass p.1.1.1 (intSt p.1) p.2
      let mL := lv.length
      let a := xs.getD 0 0
      let b := xs.getD 1 0
      if a < mL then
        if b < mL then S.baseEdge
        else
          let lc := lv.getD a (0, 0)
          let cy := cl.getD (b - mL) 0
          if lc.2 == cy then rawLookup .zero 0 2 p.1.1 [lc.1, cy] else .zero
      else
        let cx := cl.getD (a - mL) 0
        if b < mL then
          let lc := lv.getD b (0, 0)
          if lc.2 == cx then rawLookup .zero 0 2 p.1.1 [cx, lc.1] else .zero
        else
          let cy := cl.getD (b - mL) 0
          rawLookup .zero 0 2 p.1.1 [cx, cy]
    refine computableInPolyTime_toStruct_of_raw
      (computableInPolyTime_rawBuildStruct FinSignature.dirGraphSig hnB (eval := evalB) fun _ ↦ ?_)
      fun p ↦ toRaw_eq_rawBuildStruct (fun p : XR ↦ (S.rawSplitComp p.1.1 p.1.2 p.2).2.2)
        (fun p : XR ↦ (S.rawSplitComp p.1.1 p.1.2 p.2).1.length +
          (reachClass p.1.1.1 (intSt p.1) p.2).length)
        (fun r p xs ↦ evalB r p xs) (fun _ ↦ rfl) (fun p r (u : Fin _ → Fin _) ↦ ?_) p
    · have hz := ComputableInPolyTime.id' (encIn := encPair encXR (encList encUnary))
      have ha := ComputableInPolyTime.listGetDWithInput hz.snd' (ComputableInPolyTime.const 0) 0
      have hb := ComputableInPolyTime.listGetDWithInput hz.snd' (ComputableInPolyTime.const 1) 0
      have hmLz := hmL.comp hz.fst'
      have hlvz := hleaves.comp hz.fst'
      have hclz := hcls.comp hz.fst'
      have hlca := ComputableInPolyTime.listGetDWithInput hlvz ha (0, 0)
      have hlcb := ComputableInPolyTime.listGetDWithInput hlvz hb (0, 0)
      have hsuba : ComputableInPolyTime (fun z : XR × List ℕ ↦
          z.2.getD 0 0 - (S.rawSplitComp z.1.1.1 z.1.1.2 z.1.2).1.length)
          (encPair encXR (encList encUnary)) encUnary :=
        ComputableInPolyTime.unary_sub.comp (ha.prod hmLz)
      have hsubb : ComputableInPolyTime (fun z : XR × List ℕ ↦
          z.2.getD 1 0 - (S.rawSplitComp z.1.1.1 z.1.1.2 z.1.2).1.length)
          (encPair encXR (encList encUnary)) encUnary :=
        ComputableInPolyTime.unary_sub.comp (hb.prod hmLz)
      have hcx := ComputableInPolyTime.listGetDWithInput hclz hsuba 0
      have hcy := ComputableInPolyTime.listGetDWithInput hclz hsubb 0
      have hfx := hz.fst'.fst'
      exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' ha hmLz)
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hb hmLz)
          (ComputableInPolyTime.const S.baseEdge)
          (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hlca.snd' hcy)
            (hev hfx hlca.fst' hcy) (ComputableInPolyTime.const .zero)))
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hb hmLz)
          (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hlcb.snd' hcx)
            (hev hfx hcx hlcb.fst') (ComputableInPolyTime.const .zero))
          (hev hfx hcx hcy))).of_enc_eq fun z ↦ by
        apply congrArg encPosetStar; simp [evalB]
    · obtain rfl : r = 0 := Fin.eq_zero r
      have h0 : (tupleToList u).getD 0 0 = (u 0).1 := getD_tupleToList u 0 0
      have h1 : (tupleToList u).getD 1 0 = (u 1).1 := getD_tupleToList u 1 0
      dsimp only [evalB]
      rw [h0, h1]; rfl
  have hcode : ComputableInPolyTime (fun p : XR ↦
      let B := (S.rawSplitComp p.1.1 p.1.2 p.2).2.2
      labelCode (dec .zero B) (dec .one B) (dec .star B)) encXR encUnary := by
    have hd0 := (hdec .zero).comp hsplitB
    have hd1 := (hdec .one).comp hsplitB
    have hdS := (hdec .star).comp hsplitB
    exact ComputableInPolyTime.ite (ptNot hdS) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.ite (ptAnd hd0 hd1) (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.ite hd0 (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.ite hd1 (ComputableInPolyTime.const 3)
            (ComputableInPolyTime.const 4))))
  -- `pinPort S v (splitComp p) mL i port` in polynomial time for fixed `v` and `port`.
  have hpin : ∀ (v : PosetStar) (port : Fin 3),
      ComputableInPolyTime (fun q : XR × ℕ ↦
        let sc := S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2
        pinPort S v sc.2.2 sc.1.length q.2 port)
        (encPair encXR encUnary) (encStar FinSignature.dirGraphSig) := by
    intro v port
    let Q := XR × ℕ
    let encQ : Q ↪ List Bool := encPair encXR encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hBraw : ComputableInPolyTime
        (fun q : Q ↦ toRaw (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).2.2)
        encQ (encRaw encPosetStar) :=
      (ComputableInPolyTime.of_eq (encIn := encStar FinSignature.dirGraphSig)
        (encOut := encRaw encPosetStar) fun _ ↦ rfl).comp (hsplitB.comp hq.fst')
    have hmLq : ComputableInPolyTime
        (fun q : Q ↦ (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).1.length) encQ encUnary :=
      (ComputableInPolyTime.length_list _).comp (hleaves.comp hq.fst')
    have hnP : ComputableInPolyTime
        (fun q : Q ↦ (toRaw (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).2.2).1 + (3 + S.numInt))
        encQ encUnary :=
      ComputableInPolyTime.unary_add.comp (hBraw.fst'.prod (ComputableInPolyTime.const _))
    let gEdge (wx wy : ℕ) : PosetStar :=
      if h : wx < 3 + S.numInt ∧ wy < 3 + S.numInt then
        (S.gadgetGraph v).struct.interp 0 ![⟨wx, h.1⟩, ⟨wy, h.2⟩]
      else .zero
    let jPort (tbl : PosetStar → Fin S.numInt → PosetStar) (w : ℕ) : PosetStar :=
      if h : w - 3 < S.numInt then
        let j : Fin S.numInt := ⟨w - 3, h⟩
        if S.portOf j == some port then tbl v j else .zero
      else .zero
    let evalP (_ : Fin 1) (q : Q) (xs : List ℕ) : PosetStar :=
      let br := toRaw (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).2.2
      let nB := br.1
      let mL := (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).1.length
      let a := xs.getD 0 0
      let b := xs.getD 1 0
      if a < nB then
        if b < nB then rawLookup .zero 0 2 br [a, b]
        else
          let w := b - nB
          if w < 3 then (if a < mL then S.baseEdge else .zero)
          else if a == q.2 then jPort S.portToInt w else .zero
      else
        let wx := a - nB
        if b < nB then
          if wx < 3 then (if b < mL then S.baseEdge else .zero)
          else if b == q.2 then jPort S.intToPort wx else .zero
        else gEdge wx (b - nB)
    refine computableInPolyTime_toStruct_of_raw
      (computableInPolyTime_rawBuildStruct FinSignature.dirGraphSig hnP (eval := evalP) fun _ ↦ ?_)
      fun q ↦ toRaw_eq_rawBuildStruct
        (fun q : Q ↦ let sc := S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2
          pinPort S v sc.2.2 sc.1.length q.2 port)
        (fun q : Q ↦ (toRaw (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).2.2).1 + (3 + S.numInt))
        (fun r q xs ↦ evalP r q xs) (fun _ ↦ rfl) (fun q r (u : Fin _ → Fin _) ↦ ?_) q
    · have hz := ComputableInPolyTime.id' (encIn := encPair encQ (encList encUnary))
      have hbr := hBraw.comp hz.fst'
      have hnBz := hbr.fst'
      have hmLz := hmLq.comp hz.fst'
      have huz := hz.fst'.snd'
      have ha := ComputableInPolyTime.listGetDWithInput hz.snd' (ComputableInPolyTime.const 0) 0
      have hb := ComputableInPolyTime.listGetDWithInput hz.snd' (ComputableInPolyTime.const 1) 0
      let fwx (z : Q × List ℕ) : ℕ :=
        z.2.getD 0 0 - (toRaw (S.rawSplitComp z.1.1.1.1 z.1.1.1.2 z.1.1.2).2.2).1
      let fwy (z : Q × List ℕ) : ℕ :=
        z.2.getD 1 0 - (toRaw (S.rawSplitComp z.1.1.1.1 z.1.1.1.2 z.1.1.2).2.2).1
      have hwx : ComputableInPolyTime fwx (encPair encQ (encList encUnary)) encUnary :=
        ComputableInPolyTime.unary_sub.comp (ha.prod hnBz)
      have hwy : ComputableInPolyTime fwy (encPair encQ (encList encUnary)) encUnary :=
        ComputableInPolyTime.unary_sub.comp (hb.prod hnBz)
      have hjPT : ∀ (tbl : PosetStar → Fin S.numInt → PosetStar) {fw : Q × List ℕ → ℕ},
          ComputableInPolyTime fw (encPair encQ (encList encUnary)) encUnary →
          ComputableInPolyTime (fun z ↦ jPort tbl (fw z))
            (encPair encQ (encList encUnary)) encPosetStar := by
        intro tbl fw hfw
        have hfl := ComputableInPolyTime.mapFilterConst (encB := encPosetStar)
          (List.range (3 + S.numInt))
          (fun k _ ↦ ComputableInPolyTime.unary_beq hfw (ComputableInPolyTime.const k))
          (fun k _ ↦ ComputableInPolyTime.const (encOut := encPosetStar) (jPort tbl k))
        refine ((ComputableInPolyTime.headD (encA := encPosetStar) PosetStar.zero).comp
          hfl).of_enc_eq fun z ↦ ?_
        by_cases hk : fw z < 3 + S.numInt
        · have hmem : fw z ∈ (List.range (3 + S.numInt)).filter (fun k ↦ fw z == k) := by
            simp [hk]
          cases hf : (List.range (3 + S.numInt)).filter (fun k ↦ fw z == k) with
          | nil => rw [hf] at hmem; cases hmem
          | cons c cs =>
            have hmc : c ∈ (List.range (3 + S.numInt)).filter (fun k ↦ fw z == k) :=
              hf.symm ▸ List.mem_cons_self
            have hc : fw z = c := beq_iff_eq.mp (List.mem_filter.mp hmc).2
            apply congrArg encPosetStar
            change jPort tbl (fw z) =
              (((List.range (3 + S.numInt)).filter (fun k ↦ fw z == k)).map (jPort tbl)).headD .zero
            rw [hf, hc]; rfl
        · have hf : (List.range (3 + S.numInt)).filter (fun k ↦ fw z == k) = [] :=
            List.filter_eq_nil_iff.mpr fun k hk' ↦ by
              have := List.mem_range.mp hk'; simp [beq_iff_eq]; omega
          have hge : ¬ fw z - 3 < S.numInt := by omega
          apply congrArg encPosetStar
          simp [hf, jPort, hge]
      have hgPT : ComputableInPolyTime (fun z ↦ gEdge (fwx z) (fwy z))
          (encPair encQ (encList encUnary)) encPosetStar := by
        let gPairs := (List.range (3 + S.numInt)).flatMap fun k₁ ↦
          (List.range (3 + S.numInt)).map fun k₂ ↦ (k₁, k₂)
        have hfl := ComputableInPolyTime.mapFilterConst (encB := encPosetStar) gPairs
          (fun pr _ ↦ ptAnd
            (ComputableInPolyTime.unary_beq hwx (ComputableInPolyTime.const pr.1))
            (ComputableInPolyTime.unary_beq hwy (ComputableInPolyTime.const pr.2)))
          (fun pr _ ↦ ComputableInPolyTime.const (encOut := encPosetStar) (gEdge pr.1 pr.2))
        refine ((ComputableInPolyTime.headD (encA := encPosetStar) PosetStar.zero).comp
          hfl).of_enc_eq fun z ↦ ?_
        by_cases hk : fwx z < 3 + S.numInt ∧ fwy z < 3 + S.numInt
        · have hmem : (fwx z, fwy z) ∈ gPairs.filter
              (fun pr ↦ (fwx z == pr.1) && (fwy z == pr.2)) := by simp [gPairs, hk.1, hk.2]
          cases hf : gPairs.filter (fun pr ↦ (fwx z == pr.1) && (fwy z == pr.2)) with
          | nil => rw [hf] at hmem; cases hmem
          | cons c cs =>
            have hmc : c ∈ gPairs.filter (fun pr ↦ (fwx z == pr.1) && (fwy z == pr.2)) :=
              hf.symm ▸ List.mem_cons_self
            have hc := (List.mem_filter.mp hmc).2
            simp only [Bool.and_eq_true_iff, beq_iff_eq] at hc
            apply congrArg encPosetStar
            change gEdge (fwx z) (fwy z) =
              ((gPairs.filter (fun pr ↦ (fwx z == pr.1) && (fwy z == pr.2))).map
                fun pr ↦ gEdge pr.1 pr.2).headD .zero
            rw [hf, hc.1, hc.2]; rfl
        · have hf : gPairs.filter (fun pr ↦ (fwx z == pr.1) && (fwy z == pr.2)) = [] :=
            List.filter_eq_nil_iff.mpr fun pr hpr ↦ by
              simp only [gPairs, List.mem_flatMap, List.mem_range, List.mem_map] at hpr
              rcases hpr with ⟨k₁, hk₁, k₂, hk₂, rfl⟩
              simp only [Bool.and_eq_true_iff, beq_iff_eq]; omega
          apply congrArg encPosetStar
          change gEdge (fwx z) (fwy z) =
            ((gPairs.filter (fun pr ↦ (fwx z == pr.1) && (fwy z == pr.2))).map
              fun pr ↦ gEdge pr.1 pr.2).headD .zero
          rw [hf]; simp [gEdge, hk]
      have hlkB := computableInPolyTime_rawLookup PosetStar.zero 0 2 hbr
        (ComputableInPolyTime.cons' ha
          (ComputableInPolyTime.cons' hb (ComputableInPolyTime.const [])))
      exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' ha hnBz)
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hb hnBz) hlkB
          (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hwy
              (ComputableInPolyTime.const 3))
            (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' ha hmLz)
              (ComputableInPolyTime.const S.baseEdge) (ComputableInPolyTime.const .zero))
            (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq ha huz)
              (hjPT S.portToInt hwy) (ComputableInPolyTime.const .zero))))
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hb hnBz)
          (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hwx
              (ComputableInPolyTime.const 3))
            (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hb hmLz)
              (ComputableInPolyTime.const S.baseEdge) (ComputableInPolyTime.const .zero))
            (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hb huz)
              (hjPT S.intToPort hwx) (ComputableInPolyTime.const .zero)))
          hgPT)).of_enc_eq fun z ↦ by
        apply congrArg encPosetStar; simp [evalP, fwx, fwy]
    · obtain rfl : r = 0 := Fin.eq_zero r
      let B := (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).2.2
      have ha : (tupleToList u).getD 0 0 = (u 0).1 := getD_tupleToList u 0 0
      have hb : (tupleToList u).getD 1 0 = (u 1).1 := getD_tupleToList u 1 0
      have hnB : (toRaw B).1 = B.numVerts := rfl
      dsimp only [evalP]
      rw [ha, hb]
      simp only [toRaw_fst]
      change (if (u 0).1 < B.numVerts then
          if (u 1).1 < B.numVerts then rawLookup .zero 0 2 (toRaw B) [(u 0).1, (u 1).1]
          else if (u 1).1 - B.numVerts < 3 then
            if (u 0).1 < (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).1.length then S.baseEdge else .zero
          else if ((u 0).1 == q.2) = true then jPort S.portToInt ((u 1).1 - B.numVerts) else .zero
        else if (u 1).1 < B.numVerts then
          if (u 0).1 - B.numVerts < 3 then
            if (u 1).1 < (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).1.length then S.baseEdge else .zero
          else if ((u 1).1 == q.2) = true then jPort S.intToPort ((u 0).1 - B.numVerts) else .zero
        else gEdge ((u 0).1 - B.numVerts) ((u 1).1 - B.numVerts)) =
        (pinPort S v B (S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2).1.length q.2 port).struct.interp 0 u
      dsimp only [pinPort]
      by_cases hx : (u 0).1 < B.numVerts
      · rw [ite_eq_left hx, dite_eq_left hx]
        by_cases hy : (u 1).1 < B.numVerts
        · rw [ite_eq_left hy, dite_eq_left hy]
          exact rawLookup_toRaw .zero B 0 ![⟨(u 0).1, hx⟩, ⟨(u 1).1, hy⟩]
        · rw [ite_eq_right hy, dite_eq_right hy]
          by_cases hw3 : (u 1).1 - B.numVerts < 3
          · rw [ite_eq_left hw3, dite_eq_left hw3]
          · rw [ite_eq_right hw3, dite_eq_right hw3]
            have hjlt : (u 1).1 - B.numVerts - 3 < S.numInt := by
              have h2 : (u 1).1 < B.numVerts + (3 + S.numInt) := (u 1).2; omega
            dsimp only [jPort]; rw [dite_eq_left hjlt]
            cases ((u 0).1 == q.2) <;> rfl
      · rw [ite_eq_right hx, dite_eq_right hx]
        by_cases hy : (u 1).1 < B.numVerts
        · rw [ite_eq_left hy, dite_eq_left hy]
          by_cases hw3 : (u 0).1 - B.numVerts < 3
          · rw [ite_eq_left hw3, dite_eq_left hw3]
          · rw [ite_eq_right hw3, dite_eq_right hw3]
            have hjlt : (u 0).1 - B.numVerts - 3 < S.numInt := by
              have h2 : (u 0).1 < B.numVerts + (3 + S.numInt) := (u 0).2; omega
            dsimp only [jPort]; rw [dite_eq_left hjlt]
            cases ((u 1).1 == q.2) <;> rfl
        · rw [ite_eq_right hy, dite_eq_right hy]
          have hlt : (u 0).1 - B.numVerts < 3 + S.numInt ∧
              (u 1).1 - B.numVerts < 3 + S.numInt := by
            have h0 : (u 0).1 < B.numVerts + (3 + S.numInt) := (u 0).2
            have h1 : (u 1).1 < B.numVerts + (3 + S.numInt) := (u 1).2; omega
          dsimp only [gEdge]; rw [dite_eq_left hlt]
  -- `leafPortVal (q : XR × ℕ) : ℕ` in `{0, 1, 2}` in polynomial time.
  let leafPortFn (q : XR × ℕ) : Fin 3 :=
    let sc := S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2
    let c := labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2)
    let v := codeToTag c
    (([0, 1, 2] : List (Fin 3)).filter fun p ↦
      dec v (pinPort S v sc.2.2 sc.1.length q.2 p)).headD 0
  have hleafPort : ComputableInPolyTime (fun q : XR × ℕ ↦ (leafPortFn q).1)
      (encPair encXR encUnary) encUnary := by
    have hq := ComputableInPolyTime.id' (encIn := encPair encXR encUnary)
    have hcq := hcode.comp hq.fst'
    have hdecPin : ∀ (port : Fin 3), ComputableInPolyTime (fun q : XR × ℕ ↦
        let sc := S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2
        let v := codeToTag (labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2))
        dec v (pinPort S v sc.2.2 sc.1.length q.2 port))
        (encPair encXR encUnary) encBool := fun port ↦
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hcq (ComputableInPolyTime.const 3))
        ((hdec .one).comp (hpin .one port))
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hcq
            (ComputableInPolyTime.const 4))
          ((hdec .star).comp (hpin .star port))
          ((hdec .zero).comp (hpin .zero port)))).of_enc_eq fun q ↦ by
        apply congrArg encBool
        let sc := S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2
        change dec (codeToTag (labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2)))
            (pinPort S (codeToTag (labelCode (dec .zero sc.2.2) (dec .one sc.2.2)
              (dec .star sc.2.2))) sc.2.2 sc.1.length q.2 port) =
          if (labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2) == 3) = true then
            dec .one (pinPort S .one sc.2.2 sc.1.length q.2 port)
          else if (labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2) == 4) = true
            then dec .star (pinPort S .star sc.2.2 sc.1.length q.2 port)
          else dec .zero (pinPort S .zero sc.2.2 sc.1.length q.2 port)
        generalize labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2) = c
        by_cases h3 : c = 3
        · subst h3; rfl
        · by_cases h4 : c = 4
          · subst h4; rfl
          · have htag : codeToTag c = .zero := by
              rcases c with _ | _ | _ | _ | _ | c <;> simp_all [codeToTag]
            rw [beq_false_of_ne h3, beq_false_of_ne h4, htag]; rfl
    exact (ComputableInPolyTime.ite (hdecPin 0) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.ite (hdecPin 1) (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.ite (hdecPin 2) (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.const 0)))).of_enc_eq fun q ↦ by
      apply congrArg encUnary
      let f (p : Fin 3) : Bool :=
        let sc := S.rawSplitComp q.1.1.1 q.1.1.2 q.1.2
        let v := codeToTag (labelCode (dec .zero sc.2.2) (dec .one sc.2.2) (dec .star sc.2.2))
        dec v (pinPort S v sc.2.2 sc.1.length q.2 p)
      change ((([0, 1, 2] : List (Fin 3)).filter f).headD 0).1 =
        (if f 0 = true then 0 else if f 1 = true then 1 else if f 2 = true then 2 else 0)
      cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
        simp only [List.filter_cons, List.filter_nil, h0, h1, h2, ↓reduceIte, Bool.false_eq_true,
          List.headD_cons, List.headD_nil] <;> rfl
  -- `intReps x`, `allOk x`, `baseReps x`, and raw ternary builder in polynomial time.
  have hintReps : ComputableInPolyTime (fun x : X ↦
      (List.range x.1.1).filter fun a ↦
        !x.2.getD a false && ((reachClass x.1.1 (intSt x) a).headD a == a))
      encX (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.id' (encIn := encXR)
    have hhd : ComputableInPolyTime
        (fun p : XR ↦ (reachClass p.1.1.1 (intSt p.1) p.2).headD p.2) encXR encUnary :=
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list _).comp hcls)
          (ComputableInPolyTime.const 0))
        hp.snd' ((ComputableInPolyTime.headD (encA := encUnary) 0).comp hcls)).of_enc_eq fun p ↦ by
        cases hc : reachClass p.1.1.1 (intSt p.1) p.2 <;> simp [hc]
    exact ptAnd (ptNot (hisB hp.fst' hp.snd'))
      (ComputableInPolyTime.unary_beq hhd hp.snd')
  have hbaseOk : ComputableInPolyTime (fun x : X ↦
      (List.range x.1.1).all fun u ↦
        if x.2.getD u false then
          (List.range x.1.1).all fun v ↦
            if x.2.getD v false then decide (rawLookup .zero 0 2 x.1 [u, v] ≤ S.baseEdge)
            else true
        else rawLookup .zero 0 2 x.1 [u, u] == .zero) encX encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hu := ComputableInPolyTime.id' (encIn := encXR)
    have hinner : ComputableInPolyTime (fun p : XR ↦
        (List.range p.1.1.1).all fun v ↦
          if p.1.2.getD v false then decide (rawLookup .zero 0 2 p.1.1 [p.2, v] ≤ S.baseEdge)
          else true) encXR encBool := by
      refine ComputableInPolyTime.allWithInput
          (ComputableInPolyTime.range.comp (hn.comp hu.fst')) ?_
      have hv := ComputableInPolyTime.id' (encIn := encPair encXR encUnary)
      exact ComputableInPolyTime.ite (hisB hv.fst'.fst' hv.snd')
        (hleB.comp (hev hv.fst'.fst' hv.fst'.snd' hv.snd'))
        (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.ite (hisB hu.fst' hu.snd') hinner
      (heqZ.comp (hev hu.fst' hu.snd' hu.snd'))
  have hallOk : ComputableInPolyTime (fun x : X ↦
      ((List.range x.1.1).all fun u ↦
        if x.2.getD u false then
          (List.range x.1.1).all fun v ↦
            if x.2.getD v false then decide (rawLookup .zero 0 2 x.1 [u, v] ≤ S.baseEdge)
            else true
        else rawLookup .zero 0 2 x.1 [u, u] == .zero) &&
      ((List.range x.1.1).filter fun a ↦
        !x.2.getD a false && ((reachClass x.1.1 (intSt x) a).headD a == a)).all fun rep ↦
        let B := (S.rawSplitComp x.1 x.2 rep).2.2
        decide (0 < labelCode (dec .zero B) (dec .one B) (dec .star B))) encX encBool :=
    ptAnd hbaseOk
      (ComputableInPolyTime.allWithInput hintReps
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hcode))
  let mapSt (x : X) (b₁ b₂ : ℕ) : Bool :=
    x.2.getD b₁ false && x.2.getD b₂ false &&
      ((List.range x.1.1).filter fun a ↦
        !x.2.getD a false && ((reachClass x.1.1 (intSt x) a).headD a == a)).any fun rep ↦
        let lv := (S.rawSplitComp x.1 x.2 rep).1
        (List.range lv.length).any fun i₁ ↦
          (List.range lv.length).any fun i₂ ↦
            ((lv.getD i₁ (0, 0)).1 == b₁) && ((lv.getD i₂ (0, 0)).1 == b₂) &&
              (leafPortFn ((x, rep), i₁) == leafPortFn ((x, rep), i₂))
  have hmapSt : ComputableInPolyTime (fun p : (X × ℕ) × ℕ ↦ mapSt p.1.1 p.1.2 p.2)
      (encPair (encPair encX encUnary) encUnary) encBool := by
    let P := (X × ℕ) × ℕ
    let encP : P ↪ List Bool := encPair (encPair encX encUnary) encUnary
    have hp := ComputableInPolyTime.id' (encIn := encP)
    refine ptAnd
      (ptAnd (hisB hp.fst'.fst' hp.fst'.snd') (hisB hp.fst'.fst' hp.snd')) ?_
    refine ComputableInPolyTime.anyWithInput (hintReps.comp hp.fst'.fst') ?_
    have hr := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
    have hxr_r : ComputableInPolyTime (fun q : P × ℕ ↦ (q.1.1.1, q.2))
        (encPair encP encUnary) encXR := hr.fst'.fst'.fst'.prod hr.snd'
    have hlv_r := hleaves.comp hxr_r
    have hrlv := ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp hlv_r)
    refine ComputableInPolyTime.anyWithInput hrlv ?_
    have hi1 := ComputableInPolyTime.id' (encIn := encPair (encPair encP encUnary) encUnary)
    refine ComputableInPolyTime.anyWithInput (hrlv.comp hi1.fst') ?_
    have hi2 := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair encP encUnary) encUnary) encUnary)
    have hlv2 := hlv_r.comp hi2.fst'.fst'
    have hxr2 := hxr_r.comp hi2.fst'.fst'
    have hp2 := hi2.fst'.fst'.fst'
    have hg1 := ComputableInPolyTime.listGetDWithInput hlv2 hi2.fst'.snd' (0, 0)
    have hg2 := ComputableInPolyTime.listGetDWithInput hlv2 hi2.snd' (0, 0)
    have hlp1 := hleafPort.comp (hxr2.prod hi2.fst'.snd')
    have hlp2 := hleafPort.comp (hxr2.prod hi2.snd')
    have hlp_eq : ComputableInPolyTime
        (fun z : ((P × ℕ) × ℕ) × ℕ ↦
          leafPortFn ((z.1.1.1.1.1, z.1.1.2), z.1.2) == leafPortFn ((z.1.1.1.1.1, z.1.1.2), z.2))
        (encPair (encPair (encPair encP encUnary) encUnary) encUnary) encBool :=
      (ComputableInPolyTime.unary_beq hlp1 hlp2).of_enc_eq fun z ↦ by
        apply congrArg encBool; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
    exact ptAnd
      (ptAnd
        (ComputableInPolyTime.unary_beq hg1.fst' hp2.fst'.snd')
        (ComputableInPolyTime.unary_beq hg2.fst' hp2.snd'))
      hlp_eq
  have hmapCls : ComputableInPolyTime (fun p : XR ↦ reachClass p.1.1.1 (mapSt p.1) p.2)
      encXR (encList encUnary) :=
    computableInPolyTime_reachClass (step := fun p : XR ↦ mapSt p.1) (hn.comp hxr.fst') hxr.snd'
      (hmapSt.comp ((ComputableInPolyTime.id'
        (encIn := encPair (encPair encXR encUnary) encUnary)).fst'.fst'.fst'.prod
          (ComputableInPolyTime.id'
            (encIn := encPair (encPair encXR encUnary) encUnary)).fst'.snd' |>.prod
          (ComputableInPolyTime.id' (encIn := encPair (encPair encXR encUnary) encUnary)).snd'))
  have hmapRep : ComputableInPolyTime
      (fun p : XR ↦ (reachClass p.1.1.1 (mapSt p.1) p.2).headD p.2) encXR encUnary :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list _).comp hmapCls)
        (ComputableInPolyTime.const 0))
      hxr.snd' ((ComputableInPolyTime.headD (encA :=
        encUnary) 0).comp hmapCls)).of_enc_eq fun p ↦ by
      cases hc : reachClass p.1.1.1 (mapSt p.1) p.2 <;> simp [hc]
  have hbaseReps : ComputableInPolyTime (fun x : X ↦
      (List.range x.1.1).filter fun b ↦
        x.2.getD b false && ((reachClass x.1.1 (mapSt x) b).headD b == b))
      encX (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn)
      (ptAnd (hisB hxr.fst' hxr.snd')
        (ComputableInPolyTime.unary_beq hmapRep hxr.snd'))
  have hmB : ComputableInPolyTime (fun x : X ↦
      ((List.range x.1.1).filter fun b ↦
        x.2.getD b false && ((reachClass x.1.1 (mapSt x) b).headD b == b)).length)
      encX encUnary := (ComputableInPolyTime.length_list _).comp hbaseReps
  have hN : ComputableInPolyTime (fun x : X ↦
      ((List.range x.1.1).filter fun b ↦
        x.2.getD b false && ((reachClass x.1.1 (mapSt x) b).headD b == b)).length +
      3 * ((List.range x.1.1).filter fun a ↦
        !x.2.getD a false && ((reachClass x.1.1 (intSt x) a).headD a == a)).length)
      encX encUnary :=
    ComputableInPolyTime.unary_add.comp (hmB.prod
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 3).prod ((ComputableInPolyTime.length_list _).comp hintReps))))
  -- `portVert ((x, r), p)` in polynomial time for each fixed `p : Fin 3`.
  have hportV : ∀ p : Fin 3, ComputableInPolyTime (fun q : XR ↦
      let ir := (List.range q.1.1.1).filter fun a ↦
        !q.1.2.getD a false && ((reachClass q.1.1.1 (intSt q.1) a).headD a == a)
      let br := (List.range q.1.1.1).filter fun b ↦
        q.1.2.getD b false && ((reachClass q.1.1.1 (mapSt q.1) b).headD b == b)
      let rep := ir.getD q.2 0
      let lv := (S.rawSplitComp q.1.1 q.1.2 rep).1
      let hits := (List.range lv.length).filter fun i ↦ leafPortFn ((q.1, rep), i) == p
      match hits with
      | i :: _ =>
        let mr := (reachClass q.1.1.1 (mapSt q.1) (lv.getD i (0, 0)).1).headD (lv.getD i (0, 0)).1
        ((List.range br.length).filter fun k ↦ br.getD k 0 == mr).headD 0
      | [] => br.length + 3 * q.2 + p.1) encXR encUnary := by
    intro p
    let frep (q : XR) : ℕ :=
      ((List.range q.1.1.1).filter fun a ↦
        !q.1.2.getD a false && ((reachClass q.1.1.1 (intSt q.1) a).headD a == a)).getD q.2 0
    have hrep : ComputableInPolyTime frep encXR encUnary :=
      ComputableInPolyTime.listGetDWithInput (hintReps.comp hxr.fst') hxr.snd' 0
    have hxr' := hxr.fst'.prod hrep
    have hlv := hleaves.comp hxr'
    let fhits (q : XR) : List ℕ :=
      let lv := (S.rawSplitComp q.1.1 q.1.2 (frep q)).1
      (List.range lv.length).filter fun i ↦ leafPortFn ((q.1, frep q), i) == p
    have hhits : ComputableInPolyTime fhits encXR (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp hlv)) ?_
      have hi := ComputableInPolyTime.id' (encIn := encPair encXR encUnary)
      exact (ComputableInPolyTime.unary_beq
        (hleafPort.comp ((hxr'.comp hi.fst').prod hi.snd'))
        (ComputableInPolyTime.const p.1)).of_enc_eq fun z ↦ by
        apply congrArg encBool; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
    let fb0 (q : XR) : ℕ := ((S.rawSplitComp q.1.1 q.1.2 (frep q)).1.getD ((fhits q).headD 0)
      (0, 0)).1
    have hi0 := (ComputableInPolyTime.headD (encA := encUnary) 0).comp hhits
    have hb0 : ComputableInPolyTime fb0 encXR encUnary :=
      (ComputableInPolyTime.listGetDWithInput hlv hi0 (0, 0)).fst'
    have hmr := hmapRep.comp (hxr.fst'.prod hb0)
    let fbr (q : XR) : List ℕ :=
      (List.range q.1.1.1).filter fun b ↦
        q.1.2.getD b false && ((reachClass q.1.1.1 (mapSt q.1) b).headD b == b)
    have hbr : ComputableInPolyTime fbr encXR (encList encUnary) := hbaseReps.comp hxr.fst'
    have hmBq : ComputableInPolyTime (fun q : XR ↦ (fbr q).length) encXR encUnary :=
      hmB.comp hxr.fst'
    have hcidx : ComputableInPolyTime (fun q : XR ↦
        ((List.range (fbr q).length).filter fun k ↦ (fbr q).getD k 0 ==
          (reachClass q.1.1.1 (mapSt q.1) (fb0 q)).headD (fb0 q)).headD 0) encXR encUnary := by
      refine (ComputableInPolyTime.headD (encA := encUnary) 0).comp
        (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hmBq) ?_)
      have hk := ComputableInPolyTime.id' (encIn := encPair encXR encUnary)
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput (hbr.comp hk.fst') hk.snd' 0)
        (hmr.comp hk.fst')
    have hdummy : ComputableInPolyTime (fun q : XR ↦ (fbr q).length + 3 * q.2 + p.1)
        encXR encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (hmBq.prod
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod
            hxr.snd')))).prod
          (ComputableInPolyTime.const p.1))
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list _).comp hhits)
        (ComputableInPolyTime.const 0)) hdummy hcidx).of_enc_eq fun q ↦ by
      apply congrArg encUnary
      change (match fhits q with
        | i :: _ =>
          let b0 := ((S.rawSplitComp q.1.1 q.1.2 (frep q)).1.getD i (0, 0)).1
          let mr := (reachClass q.1.1.1 (mapSt q.1) b0).headD b0
          ((List.range (fbr q).length).filter fun k ↦ (fbr q).getD k 0 == mr).headD 0
        | [] => (fbr q).length + 3 * q.2 + p.1) =
        if ((fhits q).length == 0) = true then (fbr q).length + 3 * q.2 + p.1
        else ((List.range (fbr q).length).filter fun k ↦ (fbr q).getD k 0 ==
          (reachClass q.1.1.1 (mapSt q.1) (fb0 q)).headD (fb0 q)).headD 0
      dsimp only [fb0]
      cases hh : fhits q <;> rfl
  let evalOk (_ : Fin 1) (x : X) (xs : List ℕ) : PosetEmpty :=
    let ir := (List.range x.1.1).filter fun a ↦
      !x.2.getD a false && ((reachClass x.1.1 (intSt x) a).headD a == a)
    let br := (List.range x.1.1).filter fun b ↦
      x.2.getD b false && ((reachClass x.1.1 (mapSt x) b).headD b == b)
    let pv (r : ℕ) (p : Fin 3) : ℕ :=
      let rep := ir.getD r 0
      let lv := (S.rawSplitComp x.1 x.2 rep).1
      let hits := (List.range lv.length).filter fun i ↦ leafPortFn ((x, rep), i) == p
      match hits with
      | i :: _ =>
        let mr := (reachClass x.1.1 (mapSt x) (lv.getD i (0, 0)).1).headD (lv.getD i (0, 0)).1
        ((List.range br.length).filter fun k ↦ br.getD k 0 == mr).headD 0
      | [] => br.length + 3 * r + p.1
    (List.range ir.length).foldl (fun acc r ↦
      let rep := ir.getD r 0
      let B := (S.rawSplitComp x.1 x.2 rep).2.2
      match codeToOptStar (labelCode (dec .zero B) (dec .one B) (dec .star B)) with
      | some v =>
        if (pv r 0 == xs.getD 0 0) && (pv r 1 == xs.getD 1 0) && (pv r 2 == xs.getD 2 0) then
          acc ⊔ posetStarEmbedEmpty v
        else acc
      | none => acc) .empty
  have hbuildOk := computableInPolyTime_rawBuildStruct ternarySig (eval := evalOk) hN fun _ ↦ by
    let Z := X × List ℕ
    let encZ : Z ↪ List Bool := encPair encX (encList encUnary)
    have hz := ComputableInPolyTime.id' (encIn := encZ)
    have hrangeR := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list _).comp (hintReps.comp hz.fst'))
    refine ComputableInPolyTime.foldlWith (encA := encUnary) ComputableInPolyTime.id' hrangeR
      (ComputableInPolyTime.const (encOut := encPosetEmpty) PosetEmpty.empty) ?_
      (B := fun _ ↦ 2) (.const 2) (fun _ _ _ ↦ by
        generalize List.foldl _ _ _ = b; cases b <;> decide)
    let W := (Z × PosetEmpty) × ℕ
    let encW : W ↪ List Bool := encPair (encPair encZ encPosetEmpty) encUnary
    have hw := ComputableInPolyTime.id' (encIn := encW)
    have hxw := hw.fst'.fst'.fst'
    have hxsw := hw.fst'.fst'.snd'
    have hacc := hw.fst'.snd'
    have hrw := hw.snd'
    have hxrw := hxw.prod hrw
    have hrepw := ComputableInPolyTime.listGetDWithInput (hintReps.comp hxw) hrw 0
    have hcw := hcode.comp (hxw.prod hrepw)
    have hmatch :=
      ptAnd
        (ptAnd
          (ComputableInPolyTime.unary_beq ((hportV 0).comp hxrw)
            (ComputableInPolyTime.listGetDWithInput hxsw (ComputableInPolyTime.const 0) 0))
          (ComputableInPolyTime.unary_beq ((hportV 1).comp hxrw)
            (ComputableInPolyTime.listGetDWithInput hxsw (ComputableInPolyTime.const 1) 0)))
        (ComputableInPolyTime.unary_beq ((hportV 2).comp hxrw)
          (ComputableInPolyTime.listGetDWithInput hxsw (ComputableInPolyTime.const 2) 0))
    have hsup (v : PosetEmpty) : ComputableInPolyTime (fun w : W ↦ w.1.2 ⊔ v) encW encPosetEmpty :=
      (ComputableInPolyTime.of_finite (fun a : PosetEmpty ↦ a ⊔ v)).comp hacc
    exact (ComputableInPolyTime.ite (ptNot hmatch) hacc
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hcw (ComputableInPolyTime.const 2))
        (hsup .zero)
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hcw
            (ComputableInPolyTime.const 3))
          (hsup .one)
          (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hcw
              (ComputableInPolyTime.const 4))
            (hsup .star) hacc)))).of_enc_eq fun w ↦ by
      apply congrArg encPosetEmpty
      let ir := (List.range w.1.1.1.1.1).filter fun a ↦
        !w.1.1.1.2.getD a false && ((reachClass w.1.1.1.1.1 (intSt w.1.1.1) a).headD a == a)
      let B := (S.rawSplitComp w.1.1.1.1 w.1.1.1.2 (ir.getD w.2 0)).2.2
      have hbody (c : ℕ) (m : Bool) (acc : PosetEmpty) :
          (match codeToOptStar c with
            | some v => if m = true then acc ⊔ posetStarEmbedEmpty v else acc
            | none => acc) =
          (if (!m) = true then acc
            else if (c == 2) = true then acc ⊔ .zero
            else if (c == 3) = true then acc ⊔ .one
            else if (c == 4) = true then acc ⊔ .star else acc) := by
        cases m <;> (rcases c with _ | _ | _ | _ | _ | c <;> rfl)
      exact hbody (labelCode (dec .zero B) (dec .one B) (dec .star B)) _ w.1.2
  exact (ComputableInPolyTime.ite (ptNot hallOk)
    (ComputableInPolyTime.const (toRaw (allStarOne ternarySig PosetEmpty)))
    hbuildOk).of_enc_eq fun x ↦ by
    apply congrArg (encRaw encPosetEmpty)
    let reduceOk (y : X) : FinRelStruct ternarySig PosetEmpty :=
      let ir := (List.range y.1.1).filter fun a ↦
        !y.2.getD a false && ((reachClass y.1.1 (intSt y) a).headD a == a)
      let br := (List.range y.1.1).filter fun b ↦
        y.2.getD b false && ((reachClass y.1.1 (mapSt y) b).headD b == b)
      { numVerts := br.length + 3 * ir.length
        struct := { interp := fun i t ↦ evalOk i y (tupleToList t) } }
    have hrawOk : toRaw (reduceOk x) = rawBuildStruct ternarySig _ evalOk x :=
      toRaw_eq_rawBuildStruct reduceOk _ evalOk (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) x
    have hsame : S.reduceRaw dec x.1 x.2 =
        if !(let baseOk := (List.range x.1.1).all fun u ↦
              if x.2.getD u false then (List.range x.1.1).all fun v ↦
                if x.2.getD v false then decide (rawLookup .zero 0 2 x.1 [u, v] ≤ S.baseEdge)
                else true
              else rawLookup .zero 0 2 x.1 [u, u] == .zero
            baseOk && ((List.range x.1.1).filter fun a ↦
              !x.2.getD a false && ((reachClass x.1.1 (intSt x) a).headD a == a)).all fun rep ↦
              let B := (S.rawSplitComp x.1 x.2 rep).2.2
              decide (0 < labelCode (dec .zero B) (dec .one B) (dec .star B))) then
          allStarOne ternarySig PosetEmpty
        else reduceOk x := by
      dsimp only [reduceRaw, reduceOk, evalOk, intSt, mapSt, leafPortFn]
      split_ifs with hbad
      · rfl
      · refine congrArg (FinRelStruct.mk _) (congrArg _ (funext fun r ↦ funext fun t ↦ ?_))
        rw [show (tupleToList t).getD 0 0 = (t 0).1 from getD_tupleToList t 0 0,
          show (tupleToList t).getD 1 0 = (t 1).1 from getD_tupleToList t 1 0,
          show (tupleToList t).getD 2 0 = (t 2).1 from getD_tupleToList t 2 0]
    rw [hsame]; split_ifs <;> [rfl; exact hrawOk]
end BulinGadgetScheme
end Papers.arxiv_2107_13809
