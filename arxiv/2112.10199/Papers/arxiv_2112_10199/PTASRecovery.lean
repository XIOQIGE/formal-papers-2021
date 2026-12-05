module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.PTASConfigs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part 3): Allocation Recovery and Successive Approximation Error

Formalizes Lemma 4 (`lem:constructing-alloc`, `main.tex:273`) and Lemma 5 (`lem:succesive-error`,
`main.tex:282`) for `arXiv:2112.10199`.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma 4 (`lem:constructing-alloc`, `main.tex:273`): Extending a Subset to a Target Config -/

/-- Greedily add small goods from `avail` to `B` until `Vr(B(w')) > (target - 1) * δ w'`, counting
exact operations. -/
noncomputable def addSmallGoods {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (threshold : ℝ) :
    Finset (Fin m) → ℝ → List (Fin m) → StepM (Finset (Fin m))
  | B, _, [] => StepM.tick 1 B
  | B, curSum, j :: rest =>
    if threshold < curSum then
      StepM.tick 1 B
    else
      let r := addSmallGoods lam u threshold (insert j B) (curSum + roundVal lam (u j)) rest
      ⟨r.val, r.steps + 2⟩

/-- Specification of `addSmallGoods`. -/
private theorem addSmallGoods_spec {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (threshold dw : ℝ)
    (hstep : ∀ j, 0 ≤ roundVal lam (u j)) :
    ∀ (avail : List (Fin m)) (B : Finset (Fin m)) (curSum : ℝ),
      avail.Nodup →
      (∀ j ∈ avail, j ∉ B) →
      (∀ j ∈ avail, roundVal lam (u j) ≤ dw) →
      curSum = setRoundedVal lam u B →
      let res := addSmallGoods lam u threshold B curSum avail
      B ⊆ res.val ∧
      res.val ⊆ B ∪ avail.toFinset ∧
      res.steps ≤ 2 * avail.length + 1 ∧
      (threshold < curSum → res.val = B) ∧
      (curSum ≤ threshold → threshold < setRoundedVal lam u (B ∪ avail.toFinset) →
        threshold < setRoundedVal lam u res.val ∧
        setRoundedVal lam u res.val ≤ threshold + dw)
  | [], B, curSum, _, _, _, hcur => by
    simp only [addSmallGoods, StepM.tick_val, StepM.tick_steps, List.toFinset_nil,
      Finset.union_empty, List.length_nil]
    refine ⟨Finset.Subset.rfl, Finset.Subset.rfl, by omega, fun _ => trivial, fun hle hlt => ?_⟩
    linarith
  | j :: rest, B, curSum, hnd, hdisj, hbd, hcur => by
    obtain ⟨hj_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hj_not_B : j ∉ B := hdisj j List.mem_cons_self
    by_cases hgt : threshold < curSum
    · simp only [addSmallGoods, ite_eq_left hgt, StepM.tick_val, StepM.tick_steps,
        List.length_cons]
      exact ⟨Finset.Subset.rfl, Finset.subset_union_left, by omega, fun _ => trivial,
        fun hle _ => absurd hgt (not_lt.mpr hle)⟩
    · simp only [addSmallGoods, ite_eq_right hgt, List.length_cons]
      have hcur' : curSum + roundVal lam (u j) = setRoundedVal lam u (insert j B) := by
        rw [hcur, setRoundedVal_insert _ _ hj_not_B, add_comm]
      have hdisj' : ∀ x ∈ rest, x ∉ insert j B := fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hxB
        · exact hj_not_rest hx
        · exact hdisj x (List.mem_cons_of_mem j hx) hxB
      have hbd' : ∀ x ∈ rest, roundVal lam (u x) ≤ dw :=
        fun x hx => hbd x (List.mem_cons_of_mem j hx)
      have ih := addSmallGoods_spec lam u threshold dw hstep rest (insert j B)
        (curSum + roundVal lam (u j)) hnd_rest hdisj' hbd' hcur'
      obtain ⟨hsub1, hsub2, hsteps, hif_gt, hif_le⟩ := ih
      have hunion_eq : insert j B ∪ rest.toFinset = B ∪ (j :: rest).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      refine ⟨(Finset.subset_insert j B).trans hsub1, hunion_eq ▸ hsub2, by omega,
        fun h => absurd h hgt, fun hle htot => ?_⟩
      by_cases hgt' : threshold < curSum + roundVal lam (u j)
      · rw [hif_gt hgt', ← hcur']
        exact ⟨hgt', by linarith [hbd j List.mem_cons_self]⟩
      · exact hif_le (not_lt.mp hgt') (hunion_eq.symm ▸ htot)

/-- **Algorithm for Lemma 4** (`lem:constructing-alloc`, `main.tex:273-278`):
Given `A ⊆ M` represented by `c`, target scale `w' = some t' ≥ c.scale`, and a principal
configuration `c' = (some t', m')` with `s(c, w').counts ≤ m'`, constructs `B ⊇ A` represented
by `c'` in `O(λ^2 * m)` steps. -/
noncomputable def extendSubset {m : ℕ} (s : ℕ) (u : Fin m → ℝ) (A : Finset (Fin m))
    (c : Config (2 ^ s)) (c' : Config (2 ^ s)) : StepM (Finset (Fin m)) :=
  match c'.scale with
  | none => StepM.tick 1 A
  | some t' =>
    let lam := 2 ^ s
    let c'' := scaleConfig s c (some t')
    -- Step 1: for each large bucket `idx > 0`, add `c'.counts idx - c''.counts idx` goods.
    let largeStep := StepM.foldlM (fun (B : Finset (Fin m)) (idx : Fin (configDim lam)) =>
      if 0 < idx.val then
        let need := c'.counts idx - c''.counts idx
        let avail := (List.finRange m).filter fun j =>
          decide (j ∈ bucketGoods lam u t' idx (goodsLeScale u t') ∧ j ∉ B)
        let picked := avail.take need
        ⟨B ∪ picked.toFinset, m + 2⟩
      else
        StepM.tick 1 B
    ) A (List.finRange (configDim lam))
    -- Step 2: greedily add small goods until `Vr(B(t')) > (c'.counts 0 - 1) * δ * 2^t'`.
    let dw' := (lam : ℝ)⁻¹ * (2 : ℝ) ^ t'
    let threshold := ((c'.counts ⟨0, Nat.succ_pos _⟩ : ℝ) - 1) * dw'
    let smallAvail := (List.finRange m).filter fun j =>
      decide (j ∈ smallGoods lam u t' (goodsLeScale u t') ∧ j ∉ largeStep.val)
    let curSmall := setRoundedVal lam u (smallGoods lam u t' largeStep.val)
    let smallStep := addSmallGoods lam u threshold (smallGoods lam u t' largeStep.val)
      curSmall smallAvail
    ⟨largeStep.val ∪ smallStep.val, largeStep.steps + smallStep.steps + 2 * m + 2⟩

/-- **Lemma 4** (`lem:constructing-alloc`, `main.tex:273`): `extendSubset` produces `B ⊇ A`
represented by `c'` in `O(λ^2 * m)` elementary operations. -/
theorem extendSubset_spec {m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    {A : Finset (Fin m)} {c c' : Config (2 ^ s)}
    (hrep : Represents (2 ^ s) u c A)
    (hw : c.scale ≤ c'.scale)
    (hprin : IsPrincipalConfig (2 ^ s) u c')
    (hle : (scaleConfig s c c'.scale).countsLe c') :
    let res := extendSubset s u A c c'
    A ⊆ res.val ∧ Represents (2 ^ s) u c' res.val ∧
      res.steps ≤ (configDim (2 ^ s) + 5) * (m + 3) + 3 := by
  classical
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  cases hsc' : c'.scale with
  | none =>
    have hsc : c.scale = none := by rw [hsc'] at hw; cases h : c.scale <;> simp_all
    obtain ⟨rfl, _⟩ := (represents_none_iff hsc).mp hrep
    obtain ⟨C, hC⟩ := hprin
    have hC0 : C = ∅ := by
      by_contra hne
      obtain ⟨t, ht, _, _⟩ := principalScale_spec hu (Finset.nonempty_iff_ne_empty.mpr hne)
      have : c'.scale = some t := by rw [hC, principalConfig_scale, ht]
      rw [hsc'] at this; cases this
    have hc'_eq : c' = ⟨none, fun _ => 0⟩ := by rw [hC, hC0, principalConfig_empty]
    unfold extendSubset; rw [hsc']
    refine ⟨Finset.Subset.rfl, ?_, by simp⟩
    rw [hc'_eq]; exact (represents_none_iff rfl).mpr ⟨rfl, fun _ => rfl⟩
  | some t' =>
    have hrep'' : Represents (2 ^ s) u (scaleConfig s c (some t')) A :=
      represents_scaleConfig hs hu hrep (hsc' ▸ hw)
    have hscale'' : (scaleConfig s c (some t')).scale = some t' :=
      scaleConfig_scale s (hsc' ▸ hw)
    obtain ⟨hbddA, hbucketsA, hsmallA⟩ := (represents_some_iff hscale'').mp hrep''
    -- Since `c'` is principal, `c' = principalConfig (2^s) u C` for some `C ⊆ goodsLeScale u t'`.
    obtain ⟨C, hC⟩ := hprin
    have hC_ne : C.Nonempty := by
      by_contra hne
      have hC0 : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have : c'.scale = none := by rw [hC, hC0, principalConfig_empty]
      rw [hsc'] at this; cases this
    obtain ⟨tC, htC, hbddC, _⟩ := principalScale_spec hu hC_ne
    have htC_eq : tC = t' := by
      have : c'.scale = some tC := by rw [hC, principalConfig_scale, htC]
      rw [hsc'] at this; exact Option.some.inj this.symm
    subst htC_eq
    have hc'_eq : c' = upperConfigAt (2 ^ s) u tC C := by
      rw [hC, principalConfig_eq_upperConfigAt _ htC]
    have hC_sub : C ⊆ goodsLeScale u tC := fun j hj => mem_goodsLeScale_iff.mpr (hbddC j hj)
    -- Analyze Step 1 (`largeStep`) by induction on the list of indices.
    let stepFn : Finset (Fin m) → Fin (configDim (2 ^ s)) → StepM (Finset (Fin m)) := fun B idx =>
      if 0 < idx.val then
        let need := c'.counts idx - (scaleConfig s c (some tC)).counts idx
        let avail := (List.finRange m).filter fun j =>
          decide (j ∈ bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC) ∧ j ∉ B)
        ⟨B ∪ (avail.take need).toFinset, m + 2⟩
      else
        StepM.tick 1 B
    -- Disjointness between buckets and small goods.
    have hbucket_gt : ∀ idx : Fin (configDim (2 ^ s)), 0 < idx.val →
        ∀ j ∈ bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC),
          (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ tC) < u j := by
      intro idx hidx j hj
      have hreq := (mem_bucketGoods_iff.mp hj).2
      by_contra hle_u; push Not at hle_u
      have hr_le := roundVal_le_delta_zpow hs (hu j).le hle_u
      rw [hreq] at hr_le
      have hgrid_pos : (0 : ℝ) < ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ tC := by positivity
      have hrhs : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ tC =
          ((2 ^ s : ℕ) : ℝ) * (((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ tC) := by
        field_simp [Nat.cast_ne_zero.mpr hlam.ne']
      rw [hrhs] at hr_le
      have hlt : ((2 ^ s : ℕ) : ℝ) < ((2 ^ s + idx.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ^ s < 2 ^ s + idx.val)
      linarith [mul_lt_mul_of_pos_right hlt hgrid_pos]
    have hbucket_disj : ∀ i₁ i₂ : Fin (configDim (2 ^ s)), i₁ ≠ i₂ →
        Disjoint (bucketGoods (2 ^ s) u tC i₁ (goodsLeScale u tC))
          (bucketGoods (2 ^ s) u tC i₂ (goodsLeScale u tC)) := by
      intro i₁ i₂ hne
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
      have h1 := (mem_bucketGoods_iff.mp hj₁).2
      have h2 := (mem_bucketGoods_iff.mp hj₂).2
      have hgrid_pos : (0 : ℝ) < ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ tC := by positivity
      have heq := Nat.cast_inj.mp (mul_right_cancel₀ hgrid_pos.ne' (h1.symm.trans h2))
      exact hne (Fin.ext (by omega))
    -- Invariant of `foldlM stepFn A ls`.
    have hlarge_inv : ∀ (ls : List (Fin (configDim (2 ^ s)))), ls.Nodup →
        let L := (StepM.foldlM stepFn A ls).val
        A ⊆ L ∧
        (∀ j ∈ L, u j ≤ (2 : ℝ) ^ tC) ∧
        smallGoods (2 ^ s) u tC L = smallGoods (2 ^ s) u tC A ∧
        (∀ idx : Fin (configDim (2 ^ s)), 0 < idx.val →
          (idx ∈ ls → (bucketGoods (2 ^ s) u tC idx L).card = c'.counts idx) ∧
          (idx ∉ ls → bucketGoods (2 ^ s) u tC idx L = bucketGoods (2 ^ s) u tC idx A)) := by
      intro ls hnd
      rw [StepM.foldlM_val]
      induction ls using List.reverseRecOn with
      | nil =>
        refine ⟨Finset.Subset.rfl, hbddA, rfl, fun idx _ => ⟨fun h => absurd h List.not_mem_nil,
          fun _ => rfl⟩⟩
      | append_singleton ls idx ih =>
        have hnd_ls : ls.Nodup := (List.nodup_append.mp hnd).1
        have hidx_not_ls : idx ∉ ls := fun hmem =>
          (List.nodup_append.mp hnd).2.2 idx hmem idx List.mem_cons_self rfl
        obtain ⟨hsub, hbddL, hsmallL, hbuckL⟩ := ih hnd_ls
        set L := ls.foldl (fun b a => (stepFn b a).val) A
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hpos : 0 < idx.val
        · simp only [stepFn, ite_eq_left hpos]
          set need := c'.counts idx - (scaleConfig s c (some tC)).counts idx
          set avail := (List.finRange m).filter fun j =>
            decide (j ∈ bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC) ∧ j ∉ L)
          set picked := avail.take need
          have hpicked_sub : ∀ j ∈ picked,
              j ∈ bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC) ∧ j ∉ L := fun j hj => by
            have := List.mem_of_mem_take hj
            simp only [avail, List.mem_filter, decide_eq_true_eq] at this
            exact this.2
          have hpicked_nd : picked.Nodup :=
            ((List.nodup_finRange m).filter _).take
          have hL_buck : bucketGoods (2 ^ s) u tC idx L = bucketGoods (2 ^ s) u tC idx A :=
            (hbuckL idx hpos).2 hidx_not_ls
          have havail_card : need ≤ avail.length := by
            have hA_sub : bucketGoods (2 ^ s) u tC idx L ⊆
                bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC) := fun j hj =>
              mem_bucketGoods_iff.mpr
                ⟨mem_goodsLeScale_iff.mpr (hbddL j (mem_bucketGoods_iff.mp hj).1),
                  (mem_bucketGoods_iff.mp hj).2⟩
            have hC_buck_le :
                c'.counts idx ≤ (bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC)).card := by
              rw [hc'_eq, upperConfigAt_counts_pos _ _ _ _ hpos]
              refine Finset.card_le_card fun j hj => mem_bucketGoods_iff.mpr
                ⟨hC_sub (mem_bucketGoods_iff.mp hj).1, (mem_bucketGoods_iff.mp hj).2⟩
            have havail_eq : avail.toFinset =
                bucketGoods (2 ^ s) u tC idx (goodsLeScale u tC) \
                  bucketGoods (2 ^ s) u tC idx L := by
              ext j
              simp only [avail, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_sdiff]
              constructor
              · rintro ⟨hjb, hjn⟩
                exact ⟨hjb, fun hjL => hjn (mem_bucketGoods_iff.mp hjL).1⟩
              · rintro ⟨hjb, hjn⟩
                exact ⟨hjb, fun hjL => hjn
                  (mem_bucketGoods_iff.mpr ⟨hjL, (mem_bucketGoods_iff.mp hjb).2⟩)⟩
            have hlen_eq : avail.length = avail.toFinset.card :=
              (List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)).symm
            rw [hlen_eq, havail_eq, Finset.card_sdiff_of_subset hA_sub, hL_buck,
              ← hbucketsA idx hpos]
            omega
          have hpicked_card : picked.toFinset.card = need := by
            rw [List.toFinset_card_of_nodup hpicked_nd, List.length_take,
              Nat.min_eq_left havail_card]
          have hdisj_picked : Disjoint L picked.toFinset :=
            Finset.disjoint_right.mpr fun j hj => (hpicked_sub j (List.mem_toFinset.mp hj)).2
          refine ⟨hsub.trans Finset.subset_union_left, ?_, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_union.mp hj with hjL | hjP
            · exact hbddL j hjL
            · exact mem_goodsLeScale_iff.mp
                (mem_bucketGoods_iff.mp (hpicked_sub j (List.mem_toFinset.mp hjP)).1).1
          · rw [← hsmallL]
            ext j
            rw [mem_smallGoods_iff, mem_smallGoods_iff, Finset.mem_union]
            constructor
            · rintro ⟨hjL | hjP, hle_u⟩
              · exact ⟨hjL, hle_u⟩
              · exact absurd hle_u (not_le.mpr
                  (hbucket_gt idx hpos j (hpicked_sub j (List.mem_toFinset.mp hjP)).1))
            · rintro ⟨hjL, hle_u⟩; exact ⟨Or.inl hjL, hle_u⟩
          · intro idx' hpos'
            by_cases heq : idx' = idx
            · subst heq
              refine ⟨fun _ => ?_, fun h => absurd (List.mem_append_right _ List.mem_cons_self) h⟩
              have hbu_eq : bucketGoods (2 ^ s) u tC idx' (L ∪ picked.toFinset) =
                  bucketGoods (2 ^ s) u tC idx' L ∪ picked.toFinset := by
                ext j
                rw [mem_bucketGoods_iff, Finset.mem_union, Finset.mem_union, mem_bucketGoods_iff]
                constructor
                · rintro ⟨hjL | hjP, hreq⟩
                  · exact Or.inl ⟨hjL, hreq⟩
                  · exact Or.inr hjP
                · rintro (⟨hjL, hreq⟩ | hjP)
                  · exact ⟨Or.inl hjL, hreq⟩
                  · exact ⟨Or.inr hjP,
                      (mem_bucketGoods_iff.mp (hpicked_sub j (List.mem_toFinset.mp hjP)).1).2⟩
              have hdisj_b : Disjoint (bucketGoods (2 ^ s) u tC idx' L) picked.toFinset :=
                hdisj_picked.mono_left (bucketGoods_subset _ _ _ _ _)
              rw [hbu_eq, Finset.card_union_of_disjoint hdisj_b,
                hL_buck, ← hbucketsA idx' hpos', hpicked_card]
              have hle_i : (scaleConfig s c (some tC)).counts idx' ≤ c'.counts idx' := by
                have := hle idx'; rwa [hsc'] at this
              omega
            · have hbu_eq : bucketGoods (2 ^ s) u tC idx' (L ∪ picked.toFinset) =
                  bucketGoods (2 ^ s) u tC idx' L := by
                ext j
                rw [mem_bucketGoods_iff, mem_bucketGoods_iff, Finset.mem_union]
                constructor
                · rintro ⟨hjL | hjP, hreq⟩
                  · exact ⟨hjL, hreq⟩
                  · exfalso
                    have h1 := (hpicked_sub j (List.mem_toFinset.mp hjP)).1
                    have h2 : j ∈ bucketGoods (2 ^ s) u tC idx' (goodsLeScale u tC) :=
                      mem_bucketGoods_iff.mpr ⟨(mem_bucketGoods_iff.mp h1).1, hreq⟩
                    exact Finset.disjoint_left.mp (hbucket_disj idx' idx heq) h2 h1
                · rintro ⟨hjL, hreq⟩; exact ⟨Or.inl hjL, hreq⟩
              rw [hbu_eq]
              simp only [List.mem_append, List.mem_singleton, heq, or_false]
              exact hbuckL idx' hpos'
        · simp only [stepFn, ite_eq_right hpos, StepM.tick_val]
          refine ⟨hsub, hbddL, hsmallL, fun idx' hpos' => ?_⟩
          have hne : idx' ≠ idx := fun h => by subst h; omega
          simp only [List.mem_append, List.mem_singleton, hne, or_false]
          exact hbuckL idx' hpos'
    obtain ⟨hA_L, hbddL, hsmallL, hbuckL⟩ :=
      hlarge_inv (List.finRange (configDim (2 ^ s))) (List.nodup_finRange _)
    set L := (StepM.foldlM stepFn A (List.finRange (configDim (2 ^ s)))).val
    set dw' := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ tC
    have hdw'_pos : 0 < dw' := by positivity
    set threshold := ((c'.counts ⟨0, Nat.succ_pos _⟩ : ℝ) - 1) * dw'
    set smallAvail := (List.finRange m).filter fun j =>
      decide (j ∈ smallGoods (2 ^ s) u tC (goodsLeScale u tC) ∧ j ∉ L)
    set curSmall := setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC L)
    set smallStep := addSmallGoods (2 ^ s) u threshold
      (smallGoods (2 ^ s) u tC L) curSmall smallAvail
    have hsmall_spec := addSmallGoods_spec (2 ^ s) u threshold dw'
      (fun j => (hu j).le.trans (le_roundVal hlam (hu j).le))
      smallAvail (smallGoods (2 ^ s) u tC L) curSmall
      ((List.nodup_finRange m).filter _)
      (fun j hj => by
        simp only [smallAvail, List.mem_filter, decide_eq_true_eq] at hj
        intro hmem; exact hj.2.2 (mem_smallGoods_iff.mp hmem).1)
      (fun j hj => by
        simp only [smallAvail, List.mem_filter, decide_eq_true_eq] at hj
        exact roundVal_le_delta_zpow hs (hu j).le (mem_smallGoods_iff.mp hj.2.1).2)
      rfl
    obtain ⟨hS_sub1, hS_sub2, hS_steps, hS_gt, hS_le⟩ := hsmall_spec
    -- Show `smallGoods (L ∪ smallStep.val) = smallStep.val` and large buckets are unchanged!
    have hsmallStep_small : ∀ j ∈ smallStep.val, u j ≤ dw' := fun j hj => by
      rcases Finset.mem_union.mp (hS_sub2 hj) with hj1 | hj2
      · exact (mem_smallGoods_iff.mp hj1).2
      · simp only [smallAvail, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj2
        exact (mem_smallGoods_iff.mp hj2.2.1).2
    have hsmallStep_bdd : ∀ j ∈ smallStep.val, u j ≤ (2 : ℝ) ^ tC := fun j hj => by
      rcases Finset.mem_union.mp (hS_sub2 hj) with hj1 | hj2
      · exact hbddL j (mem_smallGoods_iff.mp hj1).1
      · simp only [smallAvail, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj2
        exact mem_goodsLeScale_iff.mp (mem_smallGoods_iff.mp hj2.2.1).1
    have hsmall_B : smallGoods (2 ^ s) u tC (L ∪ smallStep.val) = smallStep.val := by
      ext j
      rw [mem_smallGoods_iff, Finset.mem_union]
      constructor
      · rintro ⟨hjL | hjS, hle_u⟩
        · exact hS_sub1 (mem_smallGoods_iff.mpr ⟨hjL, hle_u⟩)
        · exact hjS
      · intro hjS; exact ⟨Or.inr hjS, hsmallStep_small j hjS⟩
    have hbucket_B : ∀ idx : Fin (configDim (2 ^ s)), 0 < idx.val →
        bucketGoods (2 ^ s) u tC idx (L ∪ smallStep.val) = bucketGoods (2 ^ s) u tC idx L := by
      intro idx hidx
      ext j
      rw [mem_bucketGoods_iff, mem_bucketGoods_iff, Finset.mem_union]
      constructor
      · rintro ⟨hjL | hjS, hreq⟩
        · exact ⟨hjL, hreq⟩
        · exfalso
          have hr_le := roundVal_le_delta_zpow hs (hu j).le (hsmallStep_small j hjS)
          rw [hreq] at hr_le
          have hgrid_pos : (0 : ℝ) < ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ tC := by positivity
          have hrhs : dw' = ((2 ^ s : ℕ) : ℝ) * (((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ tC) := by
            simp only [dw']; field_simp [Nat.cast_ne_zero.mpr hlam.ne']
          change ((2 ^ s + idx.val : ℕ) : ℝ) * _ ≤ dw' at hr_le
          rw [hrhs] at hr_le
          have hlt : ((2 ^ s : ℕ) : ℝ) < ((2 ^ s + idx.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ^ s < 2 ^ s + idx.val)
          linarith [mul_lt_mul_of_pos_right hlt hgrid_pos]
      · rintro ⟨hjL, hreq⟩; exact ⟨Or.inl hjL, hreq⟩
    -- Prove `|Vr(smallStep.val) - c'.counts 0 * dw'| < dw'`.
    have hsmall_err : |setRoundedVal (2 ^ s) u smallStep.val -
        (c'.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * dw'| < dw' := by
      by_cases hgt : threshold < curSmall
      · rw [hS_gt hgt]
        have hcur_eq : curSmall = setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC A) := by
          simp only [curSmall, hsmallL]
        have hle0 : (scaleConfig s c (some tC)).counts ⟨0, Nat.succ_pos _⟩ ≤
            c'.counts ⟨0, Nat.succ_pos _⟩ := by
          have := hle ⟨0, Nat.succ_pos _⟩; rwa [hsc'] at this
        have hle0R : ((scaleConfig s c (some tC)).counts ⟨0, Nat.succ_pos _⟩ : ℝ) ≤
            (c'.counts ⟨0, Nat.succ_pos _⟩ : ℝ) := Nat.cast_le.mpr hle0
        have hupper := (abs_lt.mp hsmallA).2
        rw [abs_lt]
        constructor
        · simp only [threshold] at hgt; change _ < curSmall - _; linarith
        · change curSmall - _ < _; rw [hcur_eq]
          nlinarith
      · have hle_cur : curSmall ≤ threshold := not_lt.mp hgt
        -- Total available small goods contains `smallGoods (2^s) u tC C`, whose `Vr > threshold`.
        have hall_eq : smallGoods (2 ^ s) u tC L ∪ smallAvail.toFinset =
            smallGoods (2 ^ s) u tC (goodsLeScale u tC) := by
          ext j
          simp only [Finset.mem_union, smallAvail, List.mem_toFinset, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro (hjL | ⟨hjM, _⟩)
            · exact mem_smallGoods_iff.mpr
                ⟨mem_goodsLeScale_iff.mpr (hbddL j (mem_smallGoods_iff.mp hjL).1),
                  (mem_smallGoods_iff.mp hjL).2⟩
            · exact hjM
          · intro hjM
            by_cases hjL : j ∈ L
            · exact Or.inl (mem_smallGoods_iff.mpr ⟨hjL, (mem_smallGoods_iff.mp hjM).2⟩)
            · exact Or.inr ⟨hjM, hjL⟩
        have hC_small_sub :
            smallGoods (2 ^ s) u tC C ⊆ smallGoods (2 ^ s) u tC (goodsLeScale u tC) :=
          fun _ hj => mem_smallGoods_iff.mpr
            ⟨hC_sub (mem_smallGoods_iff.mp hj).1, (mem_smallGoods_iff.mp hj).2⟩
        have htot_gt : threshold <
            setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC L ∪ smallAvail.toFinset) := by
          rw [hall_eq]
          have hC_le : setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC C) ≤
              setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC (goodsLeScale u tC)) :=
            setRoundedVal_mono hlam (fun j => (hu j).le) hC_small_sub
          have hC_gt : threshold < setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC C) := by
            have hc0_eq : c'.counts ⟨0, Nat.succ_pos _⟩ =
                ⌈setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC C) / dw'⌉₊ := by
              rw [hc'_eq, upperConfigAt_counts_zero]
            have hc0_pos : 0 < c'.counts ⟨0, Nat.succ_pos _⟩ := by
              by_contra h0; push Not at h0
              have hc0_zero : c'.counts ⟨0, Nat.succ_pos _⟩ = 0 := by omega
              have hcur0 : 0 ≤ curSmall := Finset.sum_nonneg fun j _ =>
                (hu j).le.trans (le_roundVal hlam (hu j).le)
              simp only [threshold, hc0_zero, Nat.cast_zero, zero_sub] at hle_cur
              nlinarith
            have h1 : ((c'.counts ⟨0, Nat.succ_pos _⟩ - 1 : ℕ) : ℝ) <
                setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tC C) / dw' := by
              by_contra hle_div; push Not at hle_div
              have := Nat.ceil_le.mpr hle_div
              rw [← hc0_eq] at this; omega
            have h2 := mul_lt_mul_of_pos_right h1 hdw'_pos
            rw [div_mul_cancel₀ _ hdw'_pos.ne', Nat.cast_sub hc0_pos, Nat.cast_one] at h2
            exact h2
          exact lt_of_lt_of_le hC_gt hC_le
        obtain ⟨hB_gt, hB_le⟩ := hS_le hle_cur htot_gt
        rw [abs_lt]
        simp only [threshold] at hB_gt hB_le
        constructor <;> linarith
    -- Step count bound.
    have hstep_large : (StepM.foldlM stepFn A (List.finRange (configDim (2 ^ s)))).steps ≤
        configDim (2 ^ s) * (m + 3) + 1 := by
      have h := StepM.foldlM_steps_le stepFn (m + 2) (fun B idx => by
        dsimp only [stepFn]; split_ifs <;> simp) A (List.finRange (configDim (2 ^ s)))
      simpa only [List.length_finRange] using h
    have hsmallAvail_len : smallAvail.length ≤ m :=
      (List.length_filter_le _ _).trans (by simp)
    unfold extendSubset
    rw [hsc']
    dsimp only
    refine ⟨hA_L.trans Finset.subset_union_left, ?_, ?_⟩
    · rw [represents_some_iff hsc']
      refine ⟨fun j hj => (Finset.mem_union.mp hj).elim (hbddL j) (hsmallStep_bdd j),
        fun idx hidx => ?_, ?_⟩
      · rw [hbucket_B idx hidx, (hbuckL idx hidx).1 (List.mem_finRange idx)]
      · rw [hsmall_B]; exact hsmall_err
    · change (StepM.foldlM stepFn A (List.finRange (configDim (2 ^ s)))).steps +
          smallStep.steps + 2 * m + 2 ≤ _
      have hS_steps' : smallStep.steps ≤ 2 * smallAvail.length + 1 := hS_steps
      have : (configDim (2 ^ s) + 5) * (m + 3) + 3 =
          configDim (2 ^ s) * (m + 3) + 5 * m + 18 := by ring
      omega

/-! ### Lemma 5 (`lem:succesive-error`, `main.tex:282`): Successive Approximation Error -/

/-- **Lemma 5** (`lem:succesive-error`, `main.tex:282`): For `A ⊂ B ⊆ M` represented by
`(w, m)` and `(w, m')` respectively (with `λ = 2^s`, `s ≥ 1` and `u_j > 0`),
`V(B \ A) - 2δw < V(w, m' - m) < (1 + δ) V(B \ A) + 2δw`. -/
theorem successive_error_bounds {m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    {A B : Finset (Fin m)} (hAB : A ⊂ B) {w : Option ℤ}
    {m₁ m₂ : Fin (configDim (2 ^ s)) → ℕ}
    (hrepA : Represents (2 ^ s) u ⟨w, m₁⟩ A)
    (hrepB : Represents (2 ^ s) u ⟨w, m₂⟩ B) :
    setVal u (B \ A) - 2 * ((2 ^ s : ℕ) : ℝ)⁻¹ * scaleVal w <
      configDiffValue (2 ^ s) w m₁ m₂ ∧
    configDiffValue (2 ^ s) w m₁ m₂ <
      (1 + ((2 ^ s : ℕ) : ℝ)⁻¹) * setVal u (B \ A) + 2 * ((2 ^ s : ℕ) : ℝ)⁻¹ * scaleVal w := by
  classical
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  cases w with
  | none =>
    obtain ⟨hB0, _⟩ := (represents_none_iff rfl).mp hrepB
    exfalso; subst hB0; exact Finset.not_ssubset_empty A hAB
  | some t =>
    obtain ⟨hbddA, hbuckA, hsmallA⟩ := (represents_some_iff rfl).mp hrepA
    obtain ⟨hbddB, hbuckB, hsmallB⟩ := (represents_some_iff rfl).mp hrepB
    have hdiff_ne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hAB.2
    -- Step 1: `V(B \ A) ≤ Vr(B \ A) < (1 + δ) V(B \ A)`.
    have herr1_lo : setVal u (B \ A) ≤ setRoundedVal (2 ^ s) u (B \ A) :=
      setVal_le_setRoundedVal hlam (fun j => (hu j).le) (B \ A)
    have herr1_hi :
        setRoundedVal (2 ^ s) u (B \ A) < (1 + ((2 ^ s : ℕ) : ℝ)⁻¹) * setVal u (B \ A) :=
      setRoundedVal_lt_mul_setVal hlam hu hdiff_ne
    -- Step 2: express `Vr(X) - Vr(X(w))` in terms of bucket counts for any represented `X`.
    set grid := ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ t
    have hgrid_pos : 0 < grid := by positivity
    set dw := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t
    have hfilter_erase :
        (Finset.univ : Finset (Fin (configDim (2 ^ s)))).filter (fun idx => 0 < idx.val) =
          Finset.univ.erase (⟨0, configDim_pos (2 ^ s)⟩ : Fin (configDim (2 ^ s))) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h h0 => by rw [h0] at h; exact lt_irrefl 0 h,
        fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))⟩
    have hlarge_sum : ∀ (X : Finset (Fin m)) (cnt : Fin (configDim (2 ^ s)) → ℕ),
        (∀ j ∈ X, u j ≤ (2 : ℝ) ^ t) →
        (∀ idx : Fin (configDim (2 ^ s)), 0 < idx.val →
          cnt idx = (bucketGoods (2 ^ s) u t idx X).card) →
        setRoundedVal (2 ^ s) u (X \ smallGoods (2 ^ s) u t X) =
          ∑ idx ∈ (Finset.univ : Finset (Fin (configDim (2 ^ s)))).filter
            (fun idx => 0 < idx.val),
            (cnt idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid := by
      intro X cnt hbddX hbuckX
      let posIdx := (Finset.univ : Finset (Fin (configDim (2 ^ s)))).filter
        fun idx => 0 < idx.val
      have hpart : X \ smallGoods (2 ^ s) u t X =
          posIdx.biUnion fun idx => bucketGoods (2 ^ s) u t idx X := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, posIdx, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hjX, hjn⟩
          have hgt : dw < u j := by
            by_contra hle; push Not at hle
            exact hjn (mem_smallGoods_iff.mpr ⟨hjX, hle⟩)
          obtain ⟨i, hi_gt, hi_le, hreq⟩ := roundVal_eq_grid_of_bounds hs hgt (hbddX j hjX)
          have hdim : i - 2 ^ s < configDim (2 ^ s) := by
            rw [lt_configDim_iff]
            have : i ≤ 2 ^ s * 2 ^ s := by simpa [sq] using hi_le
            omega
          let idx : Fin (configDim (2 ^ s)) := ⟨i - 2 ^ s, hdim⟩
          refine ⟨idx, by simp [idx]; omega, mem_bucketGoods_iff.mpr ⟨hjX, ?_⟩⟩
          have hadd : 2 ^ s + idx.val = i := by simp [idx]; omega
          rw [hadd, hreq]; ring
        · rintro ⟨idx, hpos, hjb⟩
          obtain ⟨hjX, hreq⟩ := mem_bucketGoods_iff.mp hjb
          refine ⟨hjX, fun hjs => ?_⟩
          have hr_le := roundVal_le_delta_zpow hs (hu j).le (mem_smallGoods_iff.mp hjs).2
          rw [hreq] at hr_le
          have hdw_grid : dw = ((2 ^ s : ℕ) : ℝ) * grid := by
            simp only [dw, grid]; field_simp [Nat.cast_ne_zero.mpr hlam.ne']
          change ((2 ^ s + idx.val : ℕ) : ℝ) * grid ≤ dw at hr_le
          rw [hdw_grid] at hr_le
          have hlt : ((2 ^ s : ℕ) : ℝ) < ((2 ^ s + idx.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ^ s < 2 ^ s + idx.val)
          linarith [mul_lt_mul_of_pos_right hlt hgrid_pos]
      have hdisj : Set.PairwiseDisjoint (posIdx : Set (Fin (configDim (2 ^ s))))
          (fun idx => bucketGoods (2 ^ s) u t idx X) := by
        intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
        have h1 := (mem_bucketGoods_iff.mp hj₁).2
        have h2 := (mem_bucketGoods_iff.mp hj₂).2
        have heq := Nat.cast_inj.mp (mul_right_cancel₀ hgrid_pos.ne' (h1.symm.trans h2))
        exact hne (Fin.ext (by omega))
      rw [hpart, setRoundedVal_biUnion _ _ hdisj]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hpos : 0 < idx.val := (Finset.mem_filter.mp hidx).2
      rw [setRoundedVal_bucketGoods, ← hbuckX idx hpos]
    have hVr_split : ∀ X : Finset (Fin m),
        setRoundedVal (2 ^ s) u X =
          setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t X) +
          setRoundedVal (2 ^ s) u (X \ smallGoods (2 ^ s) u t X) := fun X =>
      (setRoundedVal_add_sdiff _ _ (smallGoods_subset _ _ _ X)).symm
    have hVr_diff : setRoundedVal (2 ^ s) u (B \ A) =
        setRoundedVal (2 ^ s) u B - setRoundedVal (2 ^ s) u A := by
      have := setRoundedVal_add_sdiff (2 ^ s) u hAB.1
      linarith
    have herr2 :
        |setRoundedVal (2 ^ s) u (B \ A) - configDiffValue (2 ^ s) (some t) m₁ m₂| < 2 * dw := by
      rw [configDiffValue_some_split hlam t m₁ m₂, ← hfilter_erase]
      have hdiff_sum :
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
            ((m₂ idx : ℝ) - (m₁ idx : ℝ)) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid =
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
            (m₂ idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid) -
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
            (m₁ idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun idx _ => by ring
      rw [hVr_diff, hVr_split B, hVr_split A, hlarge_sum B m₂ hbddB hbuckB,
        hlarge_sum A m₁ hbddA hbuckA, show (((2 ^ s : ℕ) : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ t) = grid from rfl,
        hdiff_sum]
      have hcancel :
          (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t B) +
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
              (m₂ idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid) -
          (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) +
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
              (m₁ idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid) -
          (((m₂ ⟨0, configDim_pos (2 ^ s)⟩ : ℝ) - (m₁ ⟨0, configDim_pos (2 ^ s)⟩ : ℝ)) * dw +
            ((∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
              (m₂ idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid) -
            (∑ idx ∈ Finset.univ.filter (fun idx : Fin (configDim (2 ^ s)) => 0 < idx.val),
              (m₁ idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid))) =
          (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t B) -
            (m₂ ⟨0, Nat.succ_pos _⟩ : ℝ) * dw) -
          (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) -
            (m₁ ⟨0, Nat.succ_pos _⟩ : ℝ) * dw) := by
        ring
      rw [show ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t = dw from rfl, hcancel]
      calc |(setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t B) -
                (m₂ ⟨0, Nat.succ_pos _⟩ : ℝ) * dw) -
              (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) -
                (m₁ ⟨0, Nat.succ_pos _⟩ : ℝ) * dw)|
          ≤ |setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t B) -
                (m₂ ⟨0, Nat.succ_pos _⟩ : ℝ) * dw| +
            |setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) -
                (m₁ ⟨0, Nat.succ_pos _⟩ : ℝ) * dw| :=
              abs_sub _ _
        _ < dw + dw := add_lt_add hsmallB hsmallA
        _ = 2 * dw := by ring
    have hdw_eq : 2 * (((2 ^ s : ℕ) : ℝ)⁻¹) * scaleVal (some t) = 2 * dw := by
      rw [scaleVal_some]; simp only [dw]; ring
    rw [hdw_eq]
    have habs := abs_lt.mp herr2
    constructor <;> linarith

end Papers.arxiv_2112_10199
