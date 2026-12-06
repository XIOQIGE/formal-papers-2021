module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.BipartiteHardnessEquiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Reduction and W[1]-Hardness on Bipartite Graphs (Theorems 4–5)

This module proves polynomial-time computability of the Section 5 reduction `mrssToBHS` and
deduces **Theorem 4** and **Theorem 5** (`main.tex:1272–1478`):

* `mrssToBHS`: full polynomial-time FPT-reduction `MRSSInstance → BipartiteHarmlessSetInstance`.
* `BipartiteHarmlessSet_wHard` (**Theorem 4**, `main.tex:1272`):
  `WHard 1 encBipartiteHarmlessSetInstance (fun x => deletionToHeightThreeTreesNum
    x.val.toSimpleGraph) BipartiteHarmlessSet`.
* **Theorem 5** (`main.tex:1465–1478`): `W[1]`-hardness of `BipartiteHarmlessSet` parameterized by
  `feedbackVertexNum.toNat`, `pathwidth`, `treedepth`, `deletionToPathwidthThreeNum`, and
  `deletionToTreedepthThreeNum`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section PolyTimeAndHardness

/-- Boolean check that all vectors in `x.vecs` have length `x.target.length`. -/
@[expose] def mrssValidDimsBool (x : MRSSInstance) : Bool :=
  x.vecs.all fun s => decide (s.length = x.target.length)

/-- Boolean check that `x.target[i] ≤ mrssColSum x.vecs i` for all `i < x.target.length`. -/
@[expose] def mrssValidColSumsBool (x : MRSSInstance) : Bool :=
  (List.range x.target.length).all fun i => decide (x.target.getD i 0 ≤ mrssColSum x.vecs i)

/-- Raw `HarmlessSetInstance` produced by the Section 5 reduction from `MRSS`. -/
@[expose] def mrssToBHSRaw (x : MRSSInstance) : HarmlessSetInstance :=
  if !mrssValidDimsBool x then bhsNoRaw
  else if !mrssValidColSumsBool x then bhsNoRaw
  else
    let t' := mrssNormTarget x
    let vecs' := mrssNormVecs x
    if decide (t'.length = 0) then bhsYesRaw
    else mrssToBHSMainRaw t'.length (min x.k' vecs'.length) (mrssMaxEntry vecs') vecs' t'

private lemma mrssNormVecs_bound (x : MRSSInstance) :
    ∀ s < (mrssNormVecs x).length, ∀ i < (mrssNormTarget x).length,
      ((mrssNormVecs x).getD s []).getD i 0 ≤ mrssMaxEntry (mrssNormVecs x) := by
  intro s hs i hi
  have hlen : ((mrssNormVecs x).getD s []).length = (mrssNormTarget x).length := by
    simp only [mrssNormVecs_def, List.length_map] at hs
    simp [mrssNormVecs_def, mrssNormTarget_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs]
  exact getD_le_mrssMaxEntry hs (by rwa [hlen])

lemma mrssToBHSRaw_isBipartite (x : MRSSInstance) : (mrssToBHSRaw x).toSimpleGraph.IsBipartite := by
  by_cases h1 : (!mrssValidDimsBool x) = true
  · have heq : mrssToBHSRaw x = bhsNoRaw := by
      unfold mrssToBHSRaw; simp only [h1, ↓reduceIte]
    rw [heq]; exact k2_bipartite_and_forest.1
  · by_cases h2 : (!mrssValidColSumsBool x) = true
    · have heq : mrssToBHSRaw x = bhsNoRaw := by
        unfold mrssToBHSRaw; simp only [eq_false h1, h2, ↓reduceIte]
      rw [heq]; exact k2_bipartite_and_forest.1
    · by_cases h3 : decide ((mrssNormTarget x).length = 0) = true
      · have heq : mrssToBHSRaw x = bhsYesRaw := by
          unfold mrssToBHSRaw; simp only [eq_false h1, eq_false h2, h3, ↓reduceIte]
        rw [heq]; exact k2_bipartite_and_forest.1
      · have heq : mrssToBHSRaw x =
            mrssToBHSMainRaw (mrssNormTarget x).length
              (min x.k' (mrssNormVecs x).length)
              (mrssMaxEntry (mrssNormVecs x)) (mrssNormVecs x) (mrssNormTarget x) := by
          unfold mrssToBHSRaw; simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]
        rw [heq]; exact mrssToBHSMainRaw_isBipartite (mrssNormVecs_bound x)

/-- Full FPT-reduction `mrssToBHS : MRSSInstance → BipartiteHarmlessSetInstance`. -/
@[expose] def mrssToBHS (x : MRSSInstance) : BipartiteHarmlessSetInstance :=
  ⟨mrssToBHSRaw x, mrssToBHSRaw_isBipartite x⟩

lemma mrssToBHS_mem_iff (x : MRSSInstance) :
    x ∈ MRSS ↔ mrssToBHS x ∈ BipartiteHarmlessSet := by
  change x ∈ MRSS ↔ mrssToBHSRaw x ∈ HarmlessSet
  unfold mrssToBHSRaw
  by_cases hdim : mrssValidDimsBool x = true
  · have hunif : ∀ s ∈ x.vecs, s.length = x.target.length := by
      simpa [mrssValidDimsBool, List.all_eq_true, decide_eq_true_eq] using hdim
    simp only [hdim, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hcol : mrssValidColSumsBool x = true
    · have hcol' : ∀ i < x.target.length, x.target.getD i 0 ≤ mrssColSum x.vecs i := by
        simpa [mrssValidColSumsBool, List.all_eq_true, decide_eq_true_eq, List.mem_range] using hcol
      simp only [hcol, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [mrss_norm_iff hunif]
      let x' : MRSSInstance := ⟨min x.k' x.vecs.length, mrssNormTarget x, mrssNormVecs x⟩
      have hvecs_len : x'.vecs.length = x.vecs.length := by simp [x', mrssNormVecs_def]
      by_cases ht0 : (mrssNormTarget x).length = 0
      · simp only [ht0, decide_true, ↓reduceIte]
        have hb : bhsYesRaw ∈ HarmlessSet := bhsYesInstance_mem
        rw [iff_true_right hb]
        refine ⟨fun s hs => ?_, ⟨∅, Nat.zero_le _, fun c hc => ?_⟩⟩
        · simp only [mrssNormVecs_def, List.mem_map] at hs
          obtain ⟨_, _, rfl⟩ := hs
          simp [mrssNormTarget_def]
        · dsimp only [x'] at hc; omega
      · have hdec : decide ((mrssNormTarget x).length = 0) = false := decide_eq_false ht0
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        have hk0 : 1 ≤ x'.target.length := Nat.pos_of_ne_zero ht0
        have hpos_mem : 0 < (mrssPosCols x).length := by
          have : (mrssPosCols x).length = x'.target.length := by simp [x', mrssNormTarget_def]
          omega
        have hc0_mem : (mrssPosCols x).getD 0 0 ∈ mrssPosCols x := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_mem,
            Option.getD_some, List.getElem_mem]
        have hc0_spec := hc0_mem
        simp only [mrssPosCols_def, List.mem_filter, List.mem_range, decide_eq_true_eq] at hc0_spec
        have hn : 1 ≤ x'.vecs.length := by
          by_contra hlt
          have h0 : x.vecs = [] := List.length_eq_zero_iff.mp (by rw [← hvecs_len]; omega)
          have hsum0 : mrssColSum x.vecs ((mrssPosCols x).getD 0 0) = 0 := by
            simp [mrssColSum_def, h0]
          simp only [mrssPosCols_def] at hsum0
          have hcle := hcol' _ hc0_spec.1
          have hpos0 := hc0_spec.2
          omega
        have hk''_eq : min x.k' (mrssNormVecs x).length = min x'.k' x'.vecs.length := by
          dsimp only [x']; rw [hvecs_len]; omega
        have hM : 1 ≤ mrssMaxEntry (mrssNormVecs x) := one_le_mrssMaxEntry _
        have hunif' : ∀ s ∈ x'.vecs, s.length = x'.target.length := by
          intro s hs
          simp only [x', mrssNormVecs_def, List.mem_map] at hs
          obtain ⟨_, _, rfl⟩ := hs
          simp [x', mrssNormTarget_def]
        have htg_pos : ∀ i < x'.target.length, 1 ≤ x'.target.getD i 0 := by
          intro i hi
          have hi' : i < (mrssPosCols x).length := by simpa [x', mrssNormTarget_def] using hi
          have hmem : (mrssPosCols x).getD i 0 ∈ mrssPosCols x := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
              Option.getD_some, List.getElem_mem]
          have hmem' := hmem
          simp only [mrssPosCols_def, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem'
          have hget_t : x'.target.getD i 0 = x.target.getD ((mrssPosCols x).getD i 0) 0 := by
            simp [x', mrssNormTarget_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          rw [hget_t]
          exact Nat.succ_le_of_lt hmem'.2
        have htg_le : ∀ i < x'.target.length, x'.target.getD i 0 ≤ mrssColSum x'.vecs i := by
          intro i hi
          have hi' : i < (mrssPosCols x).length := by simpa [x', mrssNormTarget_def] using hi
          have hmem : (mrssPosCols x).getD i 0 ∈ mrssPosCols x := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
              Option.getD_some, List.getElem_mem]
          have hmem' := hmem
          simp only [mrssPosCols_def, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem'
          have hget_t : x'.target.getD i 0 = x.target.getD ((mrssPosCols x).getD i 0) 0 := by
            simp [x', mrssNormTarget_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          have hsum_eq : mrssColSum x'.vecs i = mrssColSum x.vecs ((mrssPosCols x).getD i 0) := by
            rw [mrssColSum_def, mrssColSum_def]
            dsimp only [x']; rw [mrssNormVecs_def]; dsimp only
            rw [List.map_map]
            congr 1
            refine List.map_congr_left fun s _ => ?_
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          rw [hget_t, hsum_eq]
          exact hcol' _ hmem'.1
        rw [mrssToBHSMainRaw_mem_iff hk0 hn hk''_eq hM (mrssNormVecs_bound x)
          hunif' htg_pos htg_le]
    · have hcol_f : (!mrssValidColSumsBool x) = true := by
        cases hc : mrssValidColSumsBool x <;> simp_all
      simp only [hcol_f, ↓reduceIte]
      have hnb : bhsNoRaw ∉ HarmlessSet := bhsNoInstance_not_mem
      rw [iff_false_right hnb]
      rintro ⟨_, I, _, hcov⟩
      simp only [mrssValidColSumsBool, List.all_eq_true,
        List.mem_range, decide_eq_true_eq, not_forall, not_le] at hcol
      obtain ⟨c, hc, hlt⟩ := hcol
      have hcov_c := hcov c hc
      have hsum_le : ∑ i ∈ I, (x.vecs.getD i.val []).getD c 0 ≤ mrssColSum x.vecs c := by
        rw [mrssColSum_eq_sum]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)
      omega
  · have hdim_f : (!mrssValidDimsBool x) = true := by
      cases hd : mrssValidDimsBool x <;> simp_all
    simp only [hdim_f, ↓reduceIte]
    have hnb : bhsNoRaw ∉ HarmlessSet := bhsNoInstance_not_mem
    rw [iff_false_right hnb]
    rintro ⟨hunif, _⟩
    simp only [mrssValidDimsBool, List.all_eq_true,
      decide_eq_true_eq, not_forall] at hdim
    obtain ⟨s, hs, hne⟩ := hdim
    exact hne (hunif s hs)

lemma mrssToBHS_param_le (x : MRSSInstance) :
    deletionToHeightThreeTreesNum (mrssToBHS x).val.toSimpleGraph ≤
      (x.target.length + x.k') + 9 := by
  change deletionToHeightThreeTreesNum (mrssToBHSRaw x).toSimpleGraph ≤ (x.target.length + x.k') + 9
  by_cases h1 : (!mrssValidDimsBool x) = true
  · have heq : mrssToBHSRaw x = bhsNoRaw := by
      unfold mrssToBHSRaw; simp only [h1, ↓reduceIte]
    rw [heq]
    change deletionToHeightThreeTreesNum ({ vertices := [0, 1], edges := [(0, 1)] } :
      Cslib.Complexity.Graph).induced ≤ x.target.length + x.k' + 9
    rw [k2_bipartite_and_forest.2]
    exact Nat.zero_le _
  · by_cases h2 : (!mrssValidColSumsBool x) = true
    · have heq : mrssToBHSRaw x = bhsNoRaw := by
        unfold mrssToBHSRaw; simp only [eq_false h1, h2, ↓reduceIte]
      rw [heq]
      change deletionToHeightThreeTreesNum ({ vertices := [0, 1], edges := [(0, 1)] } :
        Cslib.Complexity.Graph).induced ≤ x.target.length + x.k' + 9
      rw [k2_bipartite_and_forest.2]
      exact Nat.zero_le _
    · by_cases h3 : decide ((mrssNormTarget x).length = 0) = true
      · have heq : mrssToBHSRaw x = bhsYesRaw := by
          unfold mrssToBHSRaw; simp only [eq_false h1, eq_false h2, h3, ↓reduceIte]
        rw [heq]
        change deletionToHeightThreeTreesNum ({ vertices := [0, 1], edges := [(0, 1)] } :
          Cslib.Complexity.Graph).induced ≤ x.target.length + x.k' + 9
        rw [k2_bipartite_and_forest.2]
        exact Nat.zero_le _
      · have heq : mrssToBHSRaw x =
            mrssToBHSMainRaw (mrssNormTarget x).length
              (min x.k' (mrssNormVecs x).length)
              (mrssMaxEntry (mrssNormVecs x)) (mrssNormVecs x) (mrssNormTarget x) := by
          unfold mrssToBHSRaw; simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]
        rw [heq]
        have hk0 : 1 ≤ (mrssNormTarget x).length := by
          simp only [decide_eq_true_eq] at h3; omega
        have hdel := mrssToBHSMainRaw_del_le (k'' := min x.k' (mrssNormVecs x).length)
          (vecs := mrssNormVecs x) (target := mrssNormTarget x) hk0
          (one_le_mrssMaxEntry (mrssNormVecs x))
        have hlen : (mrssNormTarget x).length ≤ x.target.length := by
          rw [mrssNormTarget_def, mrssPosCols_def]; dsimp only
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans_eq (List.length_range)
        omega

private lemma mrssColSum_eq_flatMap_length (vecs : List (List ℕ)) (i : ℕ) :
    mrssColSum vecs i = (vecs.flatMap fun s => List.range (s.getD i 0)).length := by
  rw [mrssColSum_def]
  rw [List.length_flatMap]
  simp

private lemma mrssMaxEntry_eq_filter_length (vecs : List (List ℕ)) :
    let tot := (vecs.flatMap fun s => s.flatMap List.range).length + 2
    mrssMaxEntry vecs =
      ((List.range tot).filter fun m =>
        decide (m = 0) || vecs.any fun s => s.any fun y => decide (m < y)).length := by
  intro tot
  let M := mrssMaxEntry vecs
  have h1M : 1 ≤ M := one_le_mrssMaxEntry vecs
  have hmem_M : ∀ m, m < M ↔ m = 0 ∨ ∃ s ∈ vecs, ∃ y ∈ s, m < y := by
    suffices hgen : ∀ (xss : List (List ℕ)) (a m : ℕ),
        m < xss.foldl (fun acc s => s.foldl max acc) a ↔
          m < a ∨ ∃ s ∈ xss, ∃ y ∈ s, m < y by
      intro m
      simpa [M, mrssMaxEntry_def, Nat.lt_one_iff] using hgen vecs 1 m
    intro xss
    induction xss with
    | nil => intro a m; simp
    | cons x rest ih =>
      intro a m
      simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp, ih]
      suffices hx : ∀ (xs : List ℕ) (b : ℕ),
          m < xs.foldl max b ↔ m < b ∨ ∃ y ∈ xs, m < y by
        rw [hx x a, or_assoc]
      intro xs
      induction xs with
      | nil => intro b; simp
      | cons z zs ihz =>
        intro b
        simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp, ihz, lt_max_iff]
        tauto
  have hM_lt : M < tot := by
    have hgen : ∀ (xss : List (List ℕ)) (a : ℕ),
        xss.foldl (fun acc s => s.foldl max acc) a ≤
          a + (xss.flatMap fun s => s.flatMap List.range).length := by
      intro xss
      induction xss with
      | nil => intro a; simp
      | cons x rest ih =>
        intro a
        simp only [List.foldl_cons, List.flatMap_cons, List.length_append]
        have hx : ∀ (xs : List ℕ) (b : ℕ),
            xs.foldl max b ≤ b + (xs.flatMap List.range).length := by
          intro xs
          induction xs with
          | nil => intro b; simp
          | cons z zs ihz =>
            intro b
            simp only [List.foldl_cons, List.flatMap_cons, List.length_append, List.length_range]
            have := ihz (max b z)
            omega
        have h1 := ih (x.foldl max a)
        have h2 := hx x a
        omega
    have := hgen vecs 1
    dsimp only [M, tot]; rw [mrssMaxEntry_def]
    omega
  symm
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hset : ((List.range tot).filter fun m =>
      decide (m = 0) || vecs.any fun s => s.any fun y => decide (m < y)).toFinset =
      (List.range M).toFinset := by
    ext m
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
      List.any_eq_true, decide_eq_true_eq]
    rw [← hmem_M]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.trans hM_lt, h⟩⟩
  rw [hset, List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private lemma list_unary_to_nat_polyTime :
    ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) := by
  simpa only [Function.comp_def, List.map_id'] using
    mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true)
      (id' (encIn := encList encUnary))

private lemma list_pair_unary_to_nat_polyTime :
    ComputableInPolyTime (fun l : List (ℕ × ℕ) => l)
      (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
  have hp : ComputableInPolyTime (fun q : Bool × (ℕ × ℕ) => (q.2.1, q.2.2))
      (encPair encBool (encPair encUnary encUnary)) (encPair encNat encNat) :=
    (unary_to_binary.comp ((fst encUnary encUnary).comp
      (snd encBool (encPair encUnary encUnary)))).prod
      (unary_to_binary.comp ((snd encUnary encUnary).comp
        (snd encBool (encPair encUnary encUnary))))
  simpa only [Prod.mk.eta, List.map_id'] using
    mapWith hp (const true) (id' (encIn := encList (encPair encUnary encUnary)))

private lemma poly_append {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f g : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA))
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encA) :=
  (listAppend encA).comp (hf.prod hg)

private lemma poly_list4 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB)
    (h₄ : ComputableInPolyTime f₄ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x, f₄ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod
    ((cons encB).comp (h₃.prod ((cons encB).comp (h₄.prod (const []))))))))

private lemma computableInPolyTime_mrssColSum {γ : Type} {encG : γ ↪ List Bool}
    {v : γ → List (List ℕ)} {i : γ → ℕ}
    (hv : ComputableInPolyTime v encG (encList (encList encUnary)))
    (hi : ComputableInPolyTime i encG encUnary) :
    ComputableInPolyTime (fun x => mrssColSum (v x) (i x)) encG encUnary := by
  have heq : (fun x => mrssColSum (v x) (i x)) = fun x =>
      ((v x).flatMap fun s => List.range (s.getD (i x) 0)).length :=
    funext fun x => mrssColSum_eq_flatMap_length (v x) (i x)
  rw [heq]
  exact (length_list encUnary).comp
    (flatMapWithInput hv
      (range.comp (listGetDWithInput (snd _ _) (hi.comp (fst _ _)) 0)))

private lemma computableInPolyTime_mrssMaxEntry :
    ComputableInPolyTime mrssMaxEntry (encList (encList encUnary)) encUnary := by
  have heq : mrssMaxEntry = fun vecs =>
      ((List.range ((vecs.flatMap fun s => s.flatMap List.range).length + 2)).filter fun m =>
        decide (m = 0) || vecs.any fun s => s.any fun y => decide (m < y)).length :=
    funext mrssMaxEntry_eq_filter_length
  rw [heq]
  have htot : ComputableInPolyTime
      (fun vecs : List (List ℕ) => (vecs.flatMap fun s => s.flatMap List.range).length + 2)
      (encList (encList encUnary)) encUnary :=
    unary_add' ((length_list encUnary).comp
      (flatMapWithInput id' (flatMapWithInput (snd _ _) (range.comp (snd _ _))))) (const 2)
  refine (length_list encUnary).comp (filterWithInput (range.comp htot) ?_)
  have hm := snd (encList (encList encUnary)) encUnary
  have hvecs := fst (encList (encList encUnary)) encUnary
  have hm0 : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => decide (p.2 = 0))
      (encPair (encList (encList encUnary)) encUnary) encBool :=
    (unary_beq hm (const 0)).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hany : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => p.1.any fun s => s.any fun y => decide (p.2 < y))
      (encPair (encList (encList encUnary)) encUnary) encBool := by
    refine anyWithInput hvecs ?_
    refine anyWithInput (snd _ _) ?_
    exact unary_lt' (hm.comp ((fst _ _).comp (fst _ _))) (snd _ _)
  exact bool_or.comp (hm0.prod hany)

private lemma computableInPolyTime_mrssPosCols :
    ComputableInPolyTime mrssPosCols encMRSSInstance (encList encUnary) := by
  rw [mrssPosCols_def]
  have ht := encMRSSInstance_target_polyTime (id' (encIn := encMRSSInstance))
  refine filterWithInput (range.comp ((length_list encUnary).comp ht)) ?_
  exact unary_lt' (const 0) (listGetDWithInput (ht.comp (fst _ _)) (snd _ _) 0)

private lemma computableInPolyTime_mrssNormTarget :
    ComputableInPolyTime mrssNormTarget encMRSSInstance (encList encUnary) := by
  rw [mrssNormTarget_def]
  have ht := encMRSSInstance_target_polyTime (id' (encIn := encMRSSInstance))
  exact mapWithInput computableInPolyTime_mrssPosCols
    (listGetDWithInput (ht.comp (fst _ _)) (snd _ _) 0)

private lemma computableInPolyTime_mrssNormVecs :
    ComputableInPolyTime mrssNormVecs encMRSSInstance (encList (encList encUnary)) := by
  rw [mrssNormVecs_def]
  have hvecs := encMRSSInstance_vecs_polyTime (id' (encIn := encMRSSInstance))
  refine mapWithInput hvecs ?_
  refine mapWithInput (computableInPolyTime_mrssPosCols.comp (fst _ _)) ?_
  exact listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) 0

private lemma computableInPolyTime_mrssToBHSMainRaw :
    ComputableInPolyTime (fun x : MRSSInstance =>
        let t' := mrssNormTarget x
        let vecs' := mrssNormVecs x
        mrssToBHSMainRaw t'.length (min x.k' vecs'.length) (mrssMaxEntry vecs') vecs' t')
      encMRSSInstance encHarmlessSetInstance := by
  have hx : ComputableInPolyTime (fun x : MRSSInstance => x) encMRSSInstance encMRSSInstance := id'
  have hk' := encMRSSInstance_k'_polyTime hx
  have ht' := computableInPolyTime_mrssNormTarget
  have hvecs' := computableInPolyTime_mrssNormVecs
  have hk0 := (length_list encUnary).comp ht'
  have hn := (length_list (encList encUnary)).comp hvecs'
  have hk'' := unary_min.comp (hk'.prod hn)
  have hM := computableInPolyTime_mrssMaxEntry.comp hvecs'
  let encP := encMRSSInstance
  have hnumVerts : ComputableInPolyTime (fun x => bhsNumVerts (mrssNormTarget x).length
      (mrssNormVecs x).length (mrssMaxEntry (mrssNormVecs x))) encP encUnary := by
    simp only [bhsNumVerts_def]
    exact unary_add' (unary_add' (const 12) hk0)
      (unary_mul' hn (unary_add' (unary_mul' (const 2) hM) (const 1)))
  have hverts := list_unary_to_nat_polyTime.comp (range.comp hnumVerts)
  have hidxA : ∀ {γ : Type} {encG : γ ↪ List Bool} {k0v Mv sv jv : γ → ℕ},
      ComputableInPolyTime k0v encG encUnary → ComputableInPolyTime Mv encG encUnary →
      ComputableInPolyTime sv encG encUnary → ComputableInPolyTime jv encG encUnary →
      ComputableInPolyTime (fun z => bhsIdxA (k0v z) (Mv z) (sv z) (jv z)) encG encUnary := by
    intro γ encG k0v Mv sv jv hk0v hMv hsv hjv
    simp only [bhsIdxA_def]
    exact unary_add' (unary_add' (unary_add' (const 12) hk0v)
      (unary_mul' hsv (unary_add' (unary_mul' (const 2) hMv) (const 1)))) hjv
  have hidxB : ∀ {γ : Type} {encG : γ ↪ List Bool} {k0v Mv sv jv : γ → ℕ},
      ComputableInPolyTime k0v encG encUnary → ComputableInPolyTime Mv encG encUnary →
      ComputableInPolyTime sv encG encUnary → ComputableInPolyTime jv encG encUnary →
      ComputableInPolyTime (fun z => bhsIdxB (k0v z) (Mv z) (sv z) (jv z)) encG encUnary := by
    intro γ encG k0v Mv sv jv hk0v hMv hsv hjv
    simp only [bhsIdxB_def]
    exact unary_add' (unary_add' (unary_add' (unary_add' (const 12) hk0v)
      (unary_mul' hsv (unary_add' (unary_mul' (const 2) hMv) (const 1)))) hMv) hjv
  have hidxC : ∀ {γ : Type} {encG : γ ↪ List Bool} {k0v Mv sv : γ → ℕ},
      ComputableInPolyTime k0v encG encUnary → ComputableInPolyTime Mv encG encUnary →
      ComputableInPolyTime sv encG encUnary →
      ComputableInPolyTime (fun z => bhsIdxC (k0v z) (Mv z) (sv z)) encG encUnary := by
    intro γ encG k0v Mv sv hk0v hMv hsv
    simp only [bhsIdxC_def]
    exact unary_add' (unary_add' (unary_add' (const 12) hk0v)
      (unary_mul' hsv (unary_add' (unary_mul' (const 2) hMv) (const 1))))
      (unary_mul' (const 2) hMv)
  have hedges_u : ComputableInPolyTime (fun x => bhsEdges (mrssNormTarget x).length
      (mrssMaxEntry (mrssNormVecs x)) (mrssNormVecs x))
      encP (encList (encPair encUnary encUnary)) := by
    simp only [bhsEdges_def]
    have hcyc : ComputableInPolyTime (fun _ : MRSSInstance =>
        [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4),
         (8, 9), (9, 10), (10, 11), (11, 8)])
        encP (encList (encPair encUnary encUnary)) := const _
    have hcEdges : ComputableInPolyTime (fun x : MRSSInstance =>
        (List.range (mrssNormVecs x).length).map fun s =>
          (8, bhsIdxC (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s))
        encP (encList (encPair encUnary encUnary)) :=
      mapWithInput (range.comp hn)
        ((const 8).prod (hidxC (hk0.comp (fst _ _)) (hM.comp (fst _ _)) (snd _ _)))
    have habEdges : ComputableInPolyTime (fun x : MRSSInstance =>
        (List.range (mrssNormVecs x).length).flatMap fun s =>
          (List.range (mrssMaxEntry (mrssNormVecs x))).flatMap fun j =>
            [(0, bhsIdxA (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s j),
             (4, bhsIdxB (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s j),
             (bhsIdxA (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s j,
              bhsIdxB (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s j),
             (bhsIdxB (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s j,
              bhsIdxC (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s)])
        encP (encList (encPair encUnary encUnary)) := by
      refine flatMapWithInput (range.comp hn) ?_
      refine flatMapWithInput (range.comp (hM.comp (fst _ _))) ?_
      have hq := fst (encPair encP encUnary) encUnary
      have hx2 := (fst encP encUnary).comp hq
      have hs2 := (snd encP encUnary).comp hq
      have hj2 := snd (encPair encP encUnary) encUnary
      have hA := hidxA (hk0.comp hx2) (hM.comp hx2) hs2 hj2
      have hB := hidxB (hk0.comp hx2) (hM.comp hx2) hs2 hj2
      have hC := hidxC (hk0.comp hx2) (hM.comp hx2) hs2
      exact poly_list4 ((const 0).prod hA) ((const 4).prod hB) (hA.prod hB) (hB.prod hC)
    have huEdges : ComputableInPolyTime (fun x : MRSSInstance =>
        (List.range (mrssNormTarget x).length).flatMap fun i =>
          (List.range (mrssNormVecs x).length).flatMap fun s =>
            (List.range (((mrssNormVecs x).getD s []).getD i 0)).map fun j =>
              (bhsIdxU i,
               bhsIdxA (mrssNormTarget x).length (mrssMaxEntry (mrssNormVecs x)) s j))
        encP (encList (encPair encUnary encUnary)) := by
      refine flatMapWithInput (range.comp hk0) ?_
      refine flatMapWithInput (range.comp (hn.comp (fst _ _))) ?_
      have hq1 := fst (encPair encP encUnary) encUnary
      have hx1 := (fst encP encUnary).comp hq1
      have hi1 := (snd encP encUnary).comp hq1
      have hs1 := snd (encPair encP encUnary) encUnary
      have hcnt := listGetDWithInput (listGetDWithInput (hvecs'.comp hx1) hs1 []) hi1 0
      refine mapWithInput (range.comp hcnt) ?_
      have hq2 := fst (encPair (encPair encP encUnary) encUnary) encUnary
      have hx2 := hx1.comp hq2
      have hi2 := hi1.comp hq2
      have hs2 := hs1.comp hq2
      have hj2 := snd (encPair (encPair encP encUnary) encUnary) encUnary
      have hidxU : ComputableInPolyTime
          (fun z : ((MRSSInstance × ℕ) × ℕ) × ℕ => bhsIdxU z.1.1.2)
          (encPair (encPair (encPair encP encUnary) encUnary) encUnary) encUnary := by
        simp only [bhsIdxU_def]; exact unary_add' (const 12) hi2
      exact hidxU.prod (hidxA (hk0.comp hx2) (hM.comp hx2) hs2 hj2)
    exact poly_append (poly_append (poly_append hcyc hcEdges) habEdges) huEdges
  have hedges := list_pair_unary_to_nat_polyTime.comp hedges_u
  have hthrs_u : ComputableInPolyTime (fun x => bhsThresholds (mrssNormTarget x).length
      (min x.k' (mrssNormVecs x).length) (mrssMaxEntry (mrssNormVecs x))
      (mrssNormVecs x) (mrssNormTarget x)) encP (encList encUnary) := by
    simp only [bhsThresholds_def]
    have hcycT : ComputableInPolyTime (fun x : MRSSInstance =>
        [((mrssNormVecs x).length - min x.k' (mrssNormVecs x).length) *
            mrssMaxEntry (mrssNormVecs x) + 1, 1, 1, 1,
          (mrssNormVecs x).length * mrssMaxEntry (mrssNormVecs x) + 2, 1, 1, 1,
          min x.k' (mrssNormVecs x).length + 1, 1, 1, 1]) encP (encList encUnary) := by
      have ha0 := unary_add' (unary_mul' (unary_sub' hn hk'') hM) (const 1)
      have ha4 := unary_add' (unary_mul' hn hM) (const 2)
      have ha8 := unary_add' hk'' (const 1)
      exact poly_append (poly_list4 ha0 (const 1) (const 1) (const 1))
        (poly_append (poly_list4 ha4 (const 1) (const 1) (const 1))
          (poly_list4 ha8 (const 1) (const 1) (const 1)))
    have huT : ComputableInPolyTime (fun x : MRSSInstance =>
        (List.range (mrssNormTarget x).length).map fun i =>
          mrssColSum (mrssNormVecs x) i - (mrssNormTarget x).getD i 0 + 1)
        encP (encList encUnary) := by
      refine mapWithInput (range.comp hk0) ?_
      have hx1 := fst encP encUnary
      have hi1 := snd encP encUnary
      exact unary_add' (unary_sub' (computableInPolyTime_mrssColSum (hvecs'.comp hx1) hi1)
        (listGetDWithInput (ht'.comp hx1) hi1 0)) (const 1)
    have htreeT : ComputableInPolyTime (fun x : MRSSInstance =>
        (List.range (mrssNormVecs x).length).flatMap fun s =>
          ((List.range (mrssMaxEntry (mrssNormVecs x))).map fun j =>
            2 + ((List.range (mrssNormTarget x).length).filter fun i =>
              decide (j < ((mrssNormVecs x).getD s []).getD i 0)).length) ++
          (List.range (mrssMaxEntry (mrssNormVecs x))).map (fun _ => 2) ++
          [mrssMaxEntry (mrssNormVecs x) + 1]) encP (encList encUnary) := by
      refine flatMapWithInput (range.comp hn) ?_
      have hx1 := fst encP encUnary
      have hs1 := snd encP encUnary
      have haT : ComputableInPolyTime (fun p : MRSSInstance × ℕ =>
          (List.range (mrssMaxEntry (mrssNormVecs p.1))).map fun j =>
            2 + ((List.range (mrssNormTarget p.1).length).filter fun i =>
              decide (j < ((mrssNormVecs p.1).getD p.2 []).getD i 0)).length)
          (encPair encP encUnary) (encList encUnary) := by
        refine mapWithInput (range.comp (hM.comp hx1)) ?_
        have hq := fst (encPair encP encUnary) encUnary
        have hx2 := hx1.comp hq
        have hs2 := hs1.comp hq
        have hj2 := snd (encPair encP encUnary) encUnary
        have hfilt : ComputableInPolyTime (fun z : (MRSSInstance × ℕ) × ℕ =>
            (List.range (mrssNormTarget z.1.1).length).filter fun i =>
              decide (z.2 < ((mrssNormVecs z.1.1).getD z.1.2 []).getD i 0))
            (encPair (encPair encP encUnary) encUnary) (encList encUnary) := by
          refine filterWithInput (range.comp (hk0.comp hx2)) ?_
          have hq3 := fst (encPair (encPair encP encUnary) encUnary) encUnary
          have hi3 := snd (encPair (encPair encP encUnary) encUnary) encUnary
          exact unary_lt' (hj2.comp hq3)
            (listGetDWithInput (listGetDWithInput (hvecs'.comp (hx2.comp hq3)) (hs2.comp hq3)
              []) hi3 0)
        exact unary_add' (const 2) ((length_list encUnary).comp hfilt)
      have hbT : ComputableInPolyTime (fun p : MRSSInstance × ℕ =>
          (List.range (mrssMaxEntry (mrssNormVecs p.1))).map (fun _ => 2))
          (encPair encP encUnary) (encList encUnary) :=
        mapWithInput (range.comp (hM.comp hx1)) (const 2)
      have hcT : ComputableInPolyTime (fun p : MRSSInstance × ℕ =>
          [mrssMaxEntry (mrssNormVecs p.1) + 1])
          (encPair encP encUnary) (encList encUnary) :=
        (cons encUnary).comp ((unary_add' (hM.comp hx1) (const 1)).prod (const []))
      exact poly_append (poly_append haT hbT) hcT
    exact poly_append (poly_append hcycT huT) htreeT
  have hthrs := list_unary_to_nat_polyTime.comp hthrs_u
  have hr : ComputableInPolyTime (fun x =>
      (mrssNormVecs x).length * mrssMaxEntry (mrssNormVecs x) + (mrssNormTarget x).length +
        ((mrssNormVecs x).length - min x.k' (mrssNormVecs x).length) *
          mrssMaxEntry (mrssNormVecs x) +
        min x.k' (mrssNormVecs x).length) encP encUnary :=
    unary_add' (unary_add' (unary_add' (unary_mul' hn hM) hk0)
      (unary_mul' (unary_sub' hn hk'') hM)) hk''
  simp only [mrssToBHSMainRaw_def]
  exact encHarmlessSetInstance_mk_polyTime (encGraph_mk_polyTime hverts hedges) hthrs
    (unary_to_binary.comp hr)

theorem computableInPolyTime_mrssToBHS :
    ComputableInPolyTime mrssToBHS encMRSSInstance encBipartiteHarmlessSetInstance := by
  have hdim : ComputableInPolyTime mrssValidDimsBool encMRSSInstance encBool := by
    unfold mrssValidDimsBool
    have hvecs := encMRSSInstance_vecs_polyTime (id' (encIn := encMRSSInstance))
    have ht := encMRSSInstance_target_polyTime (id' (encIn := encMRSSInstance))
    refine allWithInput hvecs ?_
    exact (unary_beq ((length_list encUnary).comp (snd _ _))
      ((length_list encUnary).comp (ht.comp (fst _ _)))).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hcol : ComputableInPolyTime mrssValidColSumsBool encMRSSInstance encBool := by
    unfold mrssValidColSumsBool
    have ht := encMRSSInstance_target_polyTime (id' (encIn := encMRSSInstance))
    have hvecs := encMRSSInstance_vecs_polyTime (id' (encIn := encMRSSInstance))
    refine allWithInput (range.comp ((length_list encUnary).comp ht)) ?_
    have hx1 := fst encMRSSInstance encUnary
    have hi1 := snd encMRSSInstance encUnary
    exact unary_le' (listGetDWithInput (ht.comp hx1) hi1 0)
      (computableInPolyTime_mrssColSum (hvecs.comp hx1) hi1)
  have ht0 : ComputableInPolyTime (fun x => decide ((mrssNormTarget x).length = 0))
      encMRSSInstance encBool :=
    (unary_beq ((length_list encUnary).comp computableInPolyTime_mrssNormTarget)
      (const 0)).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hraw : ComputableInPolyTime mrssToBHSRaw encMRSSInstance encHarmlessSetInstance := by
    unfold mrssToBHSRaw
    exact ite' (bool_not.comp hdim) (const bhsNoRaw)
      (ite' (bool_not.comp hcol) (const bhsNoRaw)
        (ite' ht0 (const bhsYesRaw) computableInPolyTime_mrssToBHSMainRaw))
  rcases hraw with ⟨tm, hrun, hbound⟩
  exact ⟨tm, hrun, hbound⟩

/-- **Theorem 4** (`main.tex:1272`): **Harmless Set** restricted to bipartite graphs is `W[1]`-hard
parameterized by the vertex deletion number to forests of height at most `3`. -/
theorem BipartiteHarmlessSet_wHard :
    WHard 1 encBipartiteHarmlessSetInstance
      (fun x => deletionToHeightThreeTreesNum x.val.toSimpleGraph) BipartiteHarmlessSet := by
  refine MRSS_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime computableInPolyTime_mrssToBHS
    (h := fun k => k + 9) mrssToBHS_param_le mrssToBHS_mem_iff

/-- **Theorem 5** (`main.tex:1465–1478`), part 1: `W[1]`-hardness parameterized by the feedback
vertex set number on bipartite graphs. -/
theorem BipartiteHarmlessSet_wHard_feedbackVertexNum :
    WHard 1 encBipartiteHarmlessSetInstance
      (fun x => x.val.toSimpleGraph.feedbackVertexNum.toNat) BipartiteHarmlessSet := by
  refine BipartiteHarmlessSet_wHard.trans ?_
  refine FPTReducible.of_computableInPolyTime
    (id' (encIn := encBipartiteHarmlessSetInstance)) (h := id) (fun x => ?_) (fun _ => Iff.rfl)
  exact ENat.toNat_le_of_le_natCast (feedbackVertexNum_le_deletionToHeightThreeTreesNum _)

/-- **Theorem 5** (`main.tex:1465–1478`), part 2: `W[1]`-hardness parameterized by pathwidth on
bipartite graphs. -/
theorem BipartiteHarmlessSet_wHard_pathwidth :
    WHard 1 encBipartiteHarmlessSetInstance
      (fun x => x.val.toSimpleGraph.pathwidth) BipartiteHarmlessSet := by
  refine BipartiteHarmlessSet_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime
    (id' (encIn := encBipartiteHarmlessSetInstance)) (h := fun k => k + 3)
    (fun x => pathwidth_le_deletionToHeightThreeTreesNum_add_three _) (fun _ => Iff.rfl)

/-- **Theorem 5** (`main.tex:1465–1478`), part 3: `W[1]`-hardness parameterized by treedepth on
bipartite graphs. -/
theorem BipartiteHarmlessSet_wHard_treedepth :
    WHard 1 encBipartiteHarmlessSetInstance
      (fun x => treedepth x.val.toSimpleGraph) BipartiteHarmlessSet := by
  refine BipartiteHarmlessSet_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime
    (id' (encIn := encBipartiteHarmlessSetInstance)) (h := fun k => k + 3)
    (fun x => treedepth_le_deletionToHeightThreeTreesNum_add_three _) (fun _ => Iff.rfl)

/-- **Theorem 5** (`main.tex:1465–1478`), part 4: `W[1]`-hardness parameterized by deletion distance
to pathwidth-at-most-3 graphs on bipartite graphs. -/
theorem BipartiteHarmlessSet_wHard_deletionToPathwidthThreeNum :
    WHard 1 encBipartiteHarmlessSetInstance
      (fun x => deletionToPathwidthThreeNum x.val.toSimpleGraph) BipartiteHarmlessSet := by
  refine BipartiteHarmlessSet_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime
    (id' (encIn := encBipartiteHarmlessSetInstance)) (h := id)
    (fun x => deletionToPathwidthThreeNum_le_heightThree _) (fun _ => Iff.rfl)

/-- **Theorem 5** (`main.tex:1465–1478`), part 5: `W[1]`-hardness parameterized by deletion distance
to treedepth-at-most-3 graphs on bipartite graphs. -/
theorem BipartiteHarmlessSet_wHard_deletionToTreedepthThreeNum :
    WHard 1 encBipartiteHarmlessSetInstance
      (fun x => deletionToTreedepthThreeNum x.val.toSimpleGraph) BipartiteHarmlessSet := by
  refine BipartiteHarmlessSet_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime
    (id' (encIn := encBipartiteHarmlessSetInstance)) (h := id)
    (fun x => deletionToTreedepthThreeNum_le_heightThree _) (fun _ => Iff.rfl)

/-- Non-vacuity witness for `BipartiteHarmlessSet`: `bhsYesInstance` is YES and `bhsNoInstance`
is NO. -/
theorem bipartiteHarmlessSet_nonvacuity_witness :
    bhsYesInstance ∈ BipartiteHarmlessSet ∧ bhsNoInstance ∉ BipartiteHarmlessSet :=
  ⟨bhsYesInstance_mem, bhsNoInstance_not_mem⟩

end PolyTimeAndHardness

end Papers.arxiv_2111_06267
