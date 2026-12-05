module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14260.AbstFormCoding
public import Papers.arxiv_2104_14260.SigmaCompleteness

/-!
# Well-Formed Term/Formula Coding and Σ-Status (`MakeFormIn`, `IsTermIn`, `IsFormIn`)

Formalizes the semantic and first-order coding predicates for formula construction (`MakeFormIn`,
`makeFormForm`), well-formed locally closed terms (`IsTermIn`, `isTermForm`), and well-formed
locally closed formulas (`IsFormIn`, `isFormForm`), together with closure constructors, standard
model characterizations (`isTermIn_hfSet_iff`, `isFormIn_hfSet_iff`), totality of de Bruijn
abstraction (`exists_abstTermIn_of_isTermIn`, `exists_abstFormIn_of_isFormIn`), and $\Sigma$-status
for all syntactic coding formulas (`abstTermForm`, `abstFormForm`, `makeFormForm`, `isTermForm`,
`isFormForm`).

## Main declarations

* `Papers.arxiv_2104_14260.MakeFormIn`, `Papers.arxiv_2104_14260.makeFormForm`:
  single-step formula construction (`MakeForm` / `MakeFormP`).
* `Papers.arxiv_2104_14260.IsTermIn`, `Papers.arxiv_2104_14260.isTermForm`,
  `Papers.arxiv_2104_14260.isTermIn_quotTerm`, `Papers.arxiv_2104_14260.isTermIn_hfSet_iff`,
  `Papers.arxiv_2104_14260.exists_abstTermIn_of_isTermIn`:
  well-formed term codes and abstraction totality.
* `Papers.arxiv_2104_14260.IsFormIn`, `Papers.arxiv_2104_14260.isFormForm`,
  `Papers.arxiv_2104_14260.isFormIn_quotFm`, `Papers.arxiv_2104_14260.isFormIn_hfSet_iff`,
  `Papers.arxiv_2104_14260.exists_abstFormIn_of_isFormIn`:
  well-formed formula codes and abstraction totality.
* `Papers.arxiv_2104_14260.isSigma_abstTermForm`,
  `Papers.arxiv_2104_14260.isSigma_abstFormForm`,
  `Papers.arxiv_2104_14260.isSigma_makeFormForm`,
  `Papers.arxiv_2104_14260.isSigma_isTermForm`,
  `Papers.arxiv_2104_14260.isSigma_isFormForm`:
  $\Sigma$-formula status of the syntactic coding predicates.

## Source correspondence

* `logic-paper.tex`: Section 4 (``,
  lines 445–474) and Section 6 (``, lines 621–665).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal Congruence, Fixed Binder, and Sequence Concatenation Helpers -/

section InternalHelpers

private lemma ex_congr_fresh {x y : HFName} {A B : HFFormula} (z : HFName)
    (hzA : z ∉ A.supp) (hzB : z ∉ B.supp) (h : A.subst x (.var z) = B.subst y (.var z)) :
    HFFormula.ex x A = HFFormula.ex y B := by
  rw [HFFormula.ex_eq_ex_of_notMem hzA, h, ← HFFormula.ex_eq_ex_of_notMem hzB]

private lemma ex_ex_congr_fresh {x₁ x₂ y₁ y₂ : HFName} {A B : HFFormula} (z₁ z₂ : HFName)
    (hx₁₂ : x₁ ≠ x₂) (hy₁₂ : y₁ ≠ y₂)
    (hz₁A : z₁ ∉ (HFFormula.ex x₂ A).supp) (hz₁B : z₁ ∉ (HFFormula.ex y₂ B).supp)
    (hz₂A : z₂ ∉ A.supp) (hz₂B : z₂ ∉ B.supp)
    (hx₂z₁ : x₂ ≠ z₁) (hy₂z₁ : y₂ ≠ z₁) (hz₁₂ : z₁ ≠ z₂)
    (h : (A.subst x₁ (.var z₁)).subst x₂ (.var z₂) =
      (B.subst y₁ (.var z₁)).subst y₂ (.var z₂)) :
    HFFormula.ex x₁ (.ex x₂ A) = HFFormula.ex y₁ (.ex y₂ B) := by
  refine ex_congr_fresh z₁ hz₁A hz₁B ?_
  rw [HFFormula.subst_ex_of_fresh hx₁₂ (by simp [hx₂z₁]),
    HFFormula.subst_ex_of_fresh hy₁₂ (by simp [hy₂z₁])]
  refine ex_congr_fresh z₂ ?_ ?_ h
  · intro hm; exact (HFFormula.supp_subst_subset A x₁ (.var z₁) hm |> Finset.mem_union.1).elim
      (fun hd ↦ hz₂A (Finset.mem_sdiff.1 hd).1)
      (fun hv ↦ hz₁₂ (Finset.mem_singleton.1 (by simpa using hv)).symm)
  · intro hm; exact (HFFormula.supp_subst_subset B y₁ (.var z₁) hm |> Finset.mem_union.1).elim
      (fun hd ↦ hz₂B (Finset.mem_sdiff.1 hd).1)
      (fun hv ↦ hz₁₂ (Finset.mem_singleton.1 (by simpa using hv)).symm)

private def fixedBndSet : Finset HFName :=
  ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat

private lemma mem_fixedBndSet (n : ℕ) (hn : n < 8) : HFName.ofNat n ∈ fixedBndSet := by
  simp only [fixedBndSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨n, by omega, rfl⟩

private lemma mem_succIn_zero_eq {M : Type*} [HFStructure M] [IsHFModel M] {m : M}
    (hm : HFStructure.mem m (succIn HFStructure.zero)) : m = HFStructure.zero :=
  (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id

private lemma seq_of_ordAddIn_cases {M : Type*} [HFStructure M] [IsHFModel M]
    {n₁ n₂ sum m : M} (hadd : OrdAddIn M n₁ n₂ sum) (hm : HFStructure.mem m sum) :
    HFStructure.mem m n₁ ∨ ∃ j : M, HFStructure.mem j n₂ ∧ OrdAddIn M n₁ j m := by
  have hdef : IsDefinablePred M (fun b ↦ ∀ s : M, OrdAddIn M n₁ b s →
      HFStructure.mem m s →
        HFStructure.mem m n₁ ∨ ∃ j : M, HFStructure.mem j b ∧ OrdAddIn M n₁ j m) := by
    let e : HFName → M := fun k ↦ if k.idx = 1 then n₁ else m
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.all (.ofNat 3) (.imp (ordAddForm (fv 1) (fv 0) (fv 3))
      (.imp (.mem (fv 2) (fv 3)) (.disj (.mem (fv 2) (fv 1))
        (.ex2 (.ofNat 4) (fv 0) (ordAddForm (fv 1) (fv 4) (fv 2)))))),
      .ofNat 0, e, fun _ ↦ by simp [e, fv]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih s hs hms ↦ ?_)
    hadd.isOrdIn_right sum hadd hm
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl ((hs.unique (ordAddIn_zero hadd.isOrdIn_left)) ▸ hms)
  · obtain ⟨sk, hsk⟩ := exists_ordAddIn hadd.isOrdIn_left hk
    obtain rfl : s = succIn sk := hs.unique hsk.succ_right
    rcases mem_succIn_iff.1 hms with hmsk | rfl
    · exact (ih k (mem_succIn_iff.2 (Or.inr rfl)) sk hsk hmsk).imp id
        fun ⟨j, hj, hjd⟩ ↦ ⟨j, mem_succIn_iff.2 (Or.inl hj), hjd⟩
    · exact Or.inr ⟨k, mem_succIn_iff.2 (Or.inr rfl), hsk⟩

private lemma exists_seq_concat {M : Type*} [HFStructure M] [IsHFModel M]
    {seq₁ n₁ seq₂ n₂ : M} (hs₁ : IsSeqIn M seq₁ n₁) (hs₂ : IsSeqIn M seq₂ n₂) :
    ∃ seq sum : M, OrdAddIn M n₁ n₂ sum ∧ IsSeqIn M seq sum ∧
      (∀ m : M, HFStructure.mem m n₁ → ∀ v : M,
        (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn m v) seq₁)) ∧
      (∀ j : M, HFStructure.mem j n₂ → ∀ m v : M, OrdAddIn M n₁ j m →
        (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn j v) seq₂)) := by
  have hs₁d := (isSeqIn_def M seq₁ n₁).1 hs₁
  have hs₂d := (isSeqIn_def M seq₂ n₂).1 hs₂
  have hdef : IsDefinablePred M (fun b ↦ subsetIn M b n₂ →
      ∃ seq sum : M, OrdAddIn M n₁ b sum ∧ IsSeqIn M seq sum ∧
        (∀ m : M, HFStructure.mem m n₁ → ∀ v : M,
          (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn m v) seq₁)) ∧
        (∀ j : M, HFStructure.mem j b → ∀ m v : M, OrdAddIn M n₁ j m →
          (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn j v) seq₂))) := by
    let e : HFName → M := fun k ↦ match k.idx with | 1 => n₁ | 2 => n₂ | 3 => seq₁ | _ => seq₂
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.subset (fv 0) (fv 2)) (.ex (.ofNat 5) (.ex (.ofNat 6)
      (.conj (ordAddForm (fv 1) (fv 0) (fv 6)) (.conj (isSeqForm (fv 5) (fv 6))
        (.conj (.all2 (.ofNat 7) (fv 1) (.all (.ofNat 8)
            (.iff (.mem ((fv 7).pair (fv 8)) (fv 5)) (.mem ((fv 7).pair (fv 8)) (fv 3)))))
          (.all2 (.ofNat 7) (fv 0) (.all2 (.ofNat 9) (fv 6) (.all (.ofNat 8)
            (.imp (ordAddForm (fv 1) (fv 7) (fv 9))
              (.iff (.mem ((fv 9).pair (fv 8)) (fv 5))
                (.mem ((fv 7).pair (fv 8)) (fv 4)))))))))))),
      .ofNat 0, e, fun b ↦ by
        simp only [HFFormula.evalIn_imp, HFFormula.evalIn_subset, ← subsetIn_def,
          HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_ordAddForm, evalIn_isSeqForm,
          HFFormula.evalIn_all2, HFFormula.evalIn_all, HFFormula.evalIn_iff,
          HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var, fv,
          Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte, e,
          HFName.idx_ofNat]
        exact imp_congr_right fun _ ↦ exists_congr fun seq ↦ exists_congr fun sum ↦
          and_congr_right fun hsum ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            forall_congr' fun j ↦ imp_congr_right fun hj ↦
              ⟨fun h m _ v hadd ↦ h m v hadd,
               fun h m v hadd ↦ h m (hsum.lt_right hadd hj) v hadd⟩⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih hb_sub ↦ ?_)
    hs₂d.1 (subsetIn_refl n₂)
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨k, hk, rfl⟩
  · exact ⟨seq₁, n₁, ordAddIn_zero hs₁d.1, hs₁, fun _ _ _ ↦ Iff.rfl,
      fun j hj _ _ _ ↦ False.elim (not_mem_zero j hj)⟩
  · have hk_sub : subsetIn M k n₂ :=
      subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1 (subsetIn_refl n₂)
    have hk_n₂ : HFStructure.mem k n₂ :=
      ((subsetIn_def M _ _).1 hb_sub) k (mem_succIn_iff.2 (Or.inr rfl))
    obtain ⟨seq_k, sum_k, hsum_k, hs_k, hleft_k, hright_k⟩ :=
      ih k (mem_succIn_iff.2 (Or.inr rfl)) hk_sub
    obtain ⟨vk, hvk⟩ := hs₂d.2.2.1 k hk_n₂
    refine ⟨HFStructure.eats seq_k (pairIn sum_k vk), succIn sum_k, hsum_k.succ_right,
      hs_k.snoc vk, fun m hm v ↦ ?_, fun j hj m v hadd ↦ ?_⟩
    · have hne : m ≠ sum_k := fun heq ↦ by
        have hle : subsetIn M n₁ sum_k := by
          rcases hk.eq_zero_or_exists_succIn with rfl | ⟨j0, hj0, rfl⟩
          · rw [hsum_k.unique (ordAddIn_zero hs₁d.1)]; exact subsetIn_refl n₁
          · have hz0 : HFStructure.mem HFStructure.zero (succIn j0) :=
              ((isOrdIn_zero.subsetIn_iff_mem_or_eq hj0.succIn).1 (zero_subsetIn _)).resolve_right
                (succIn_ne_zero j0).symm
            exact (isTransIn_def M _).1 ((isOrdIn_def M _).1 hsum_k.isOrdIn_sum).1 _
              (hsum_k.lt_right (ordAddIn_zero hs₁d.1) hz0)
        exact not_mem_self sum_k ((subsetIn_def M _ _).1 hle sum_k (heq ▸ hm))
      rw [mem_eats_iff, pairIn_inj, hleft_k m hm v]
      exact ⟨fun h ↦ h.resolve_right fun h' ↦ hne h'.1, Or.inl⟩
    · rcases mem_succIn_iff.1 hj with hjk | rfl
      · have hlt : HFStructure.mem m sum_k := hsum_k.lt_right hadd hjk
        have hne : m ≠ sum_k := fun heq ↦ not_mem_self m (heq ▸ hlt)
        rw [mem_eats_iff, pairIn_inj, hright_k j hjk m v hadd]
        exact ⟨fun h ↦ h.resolve_right fun h' ↦ hne h'.1, Or.inl⟩
      · obtain rfl : m = sum_k := hadd.unique hsum_k
        rw [mem_eats_iff, pairIn_inj]
        exact ⟨fun h ↦ h.elim (fun hseq ↦ False.elim (hs_k.not_mem_pairIn_self hseq))
            (fun ⟨_, rfl⟩ ↦ hvk),
          fun h ↦ Or.inr ⟨rfl, hs₂.unique_val h hvk⟩⟩

private lemma exists_seq_join {M : Type*} [HFStructure M] [IsHFModel M]
    {k₁ s₁ k₂ s₂ : M} (hs₁ : IsSeqIn M s₁ (succIn k₁)) (hs₂ : IsSeqIn M s₂ (succIn k₂))
    (val : M) :
    ∃ sum s m₂ : M, IsSeqIn M s (succIn sum) ∧
      HFStructure.mem k₁ sum ∧ HFStructure.mem m₂ sum ∧
      HFStructure.mem (pairIn sum val) s ∧
      (∀ v : M, HFStructure.mem (pairIn k₁ v) s₁ → HFStructure.mem (pairIn k₁ v) s) ∧
      (∀ v : M, HFStructure.mem (pairIn k₂ v) s₂ → HFStructure.mem (pairIn m₂ v) s) ∧
      (∀ m : M, HFStructure.mem m sum →
        (HFStructure.mem m (succIn k₁) ∧
          (∀ v : M, HFStructure.mem (pairIn m v) s → HFStructure.mem (pairIn m v) s₁) ∧
          (∀ v : M, HFStructure.mem (pairIn m v) s₁ → HFStructure.mem (pairIn m v) s) ∧
          ∀ p w : M, HFStructure.mem p m → HFStructure.mem (pairIn p w) s₁ →
            HFStructure.mem (pairIn p w) s) ∨
        (∃ j : M, HFStructure.mem j (succIn k₂) ∧
          (∀ v : M, HFStructure.mem (pairIn m v) s → HFStructure.mem (pairIn j v) s₂) ∧
          (∀ v : M, HFStructure.mem (pairIn j v) s₂ → HFStructure.mem (pairIn m v) s) ∧
          ∀ p w : M, HFStructure.mem p j → HFStructure.mem (pairIn p w) s₂ →
            ∃ q : M, HFStructure.mem q m ∧ HFStructure.mem (pairIn q w) s)) := by
  obtain ⟨s₁₂, sum, hadd, hs₁₂, hleft, hright⟩ := exists_seq_concat hs₁ hs₂
  have hs₁d := (isSeqIn_def M s₁ (succIn k₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn k₂)).1 hs₂
  have hk₂_ord : IsOrdIn M k₂ := hs₂d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨m₂, hm₂_add⟩ := exists_ordAddIn hs₁d.1 hk₂_ord
  have hm₂_mem : HFStructure.mem m₂ sum := hadd.lt_right hm₂_add (mem_succIn_iff.2 (Or.inr rfl))
  have hm₁_mem : HFStructure.mem k₁ (succIn k₁) := mem_succIn_iff.2 (Or.inr rfl)
  have hk₁_sum : HFStructure.mem k₁ sum := by
    have hz0 : HFStructure.mem HFStructure.zero (succIn k₂) :=
      ((isOrdIn_zero.subsetIn_iff_mem_or_eq hs₂d.1).1 (zero_subsetIn _)).resolve_right
        (succIn_ne_zero k₂).symm
    have hsuc : HFStructure.mem (succIn k₁) sum := hadd.lt_right (ordAddIn_zero hs₁d.1) hz0
    exact (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hadd.isOrdIn_sum).1 (succIn k₁) hsuc)
      k₁ hm₁_mem
  refine ⟨sum, HFStructure.eats s₁₂ (pairIn sum val), m₂, hs₁₂.snoc _, hk₁_sum, hm₂_mem,
    mem_eats_self _ _,
    fun v hv ↦ mem_eats_of_mem _ ((hleft k₁ hm₁_mem v).2 hv),
    fun v hv ↦ mem_eats_of_mem _ ((hright k₂ (mem_succIn_iff.2 (Or.inr rfl)) m₂ v hm₂_add).2 hv),
    fun m hmsum ↦ ?_⟩
  have hne_sum : m ≠ sum := fun heq ↦ not_mem_self sum (heq ▸ hmsum)
  rcases seq_of_ordAddIn_cases hadd hmsum with hm₁ | ⟨j, hj, hjm⟩
  · refine Or.inl ⟨hm₁,
      fun v hv ↦ (hleft m hm₁ v).1
        ((mem_eats_iff.1 hv).resolve_right fun h ↦ hne_sum (pairIn_inj.1 h).1),
      fun v hv ↦ mem_eats_of_mem _ ((hleft m hm₁ v).2 hv),
      fun p w hp hw ↦ ?_⟩
    have hps := (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p hp
    exact mem_eats_of_mem _ ((hleft p hps w).2 hw)
  · refine Or.inr ⟨j, hj,
      fun v hv ↦ (hright j hj m v hjm).1
        ((mem_eats_iff.1 hv).resolve_right fun h ↦ hne_sum (pairIn_inj.1 h).1),
      fun v hv ↦ mem_eats_of_mem _ ((hright j hj m v hjm).2 hv),
      fun p w hp hw ↦ ?_⟩
    have hps := (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p hp
    obtain ⟨q, hq_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hps)
    exact ⟨q, hjm.lt_right hq_add hp, mem_eats_of_mem _ ((hright p hps q w hq_add).2 hw)⟩

private def seqForm (t : HFTerm) (step : HFName → HFName → HFFormula) : HFFormula :=
  let av := t.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
    (.conj (.mem ((HFTerm.var vk).pair t) (.var vs)) (step vk vs))))

private lemma seqForm_eq_of_fresh {t : HFTerm} {step : HFName → HFName → HFFormula}
    (hsupp : ∀ {vk vs : HFName}, vk ∉ fixedBndSet → vs ∉ fixedBndSet →
      (step vk vs).supp = {vk, vs})
    (hsubst : ∀ {vk vs i z : HFName}, i ∉ fixedBndSet → z ∉ fixedBndSet →
      (step vk vs).subst i (.var z) = step (if i = vk then z else vk) (if i = vs then z else vs))
    {vk vs : HFName} (hvkt : vk ∉ t.supp) (hvst : vs ∉ t.supp)
    (hvkf : vk ∉ fixedBndSet) (hvsf : vs ∉ fixedBndSet) (hne : vk ≠ vs) :
    seqForm t step = .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
      (.conj (.mem ((HFTerm.var vk).pair t) (.var vs)) (step vk vs)))) := by
  let av₀ := t.supp ∪ fixedBndSet
  let vk₀ := HFName.freshN av₀ 1; let vs₀ := HFName.freshN av₀ 2
  have hk₀ : vk₀ ∉ t.supp ∧ vk₀ ∉ fixedBndSet :=
    by simpa [vk₀, av₀] using HFName.freshN_notMem av₀ 1
  have hs₀ : vs₀ ∉ t.supp ∧ vs₀ ∉ fixedBndSet :=
    by simpa [vs₀, av₀] using HFName.freshN_notMem av₀ 2
  have hne₀ : vk₀ ≠ vs₀ := (HFName.freshN_injective av₀).ne (by decide)
  let av := av₀ ∪ {vk₀, vs₀, vk, vs}
  let z₁ := HFName.freshN av 1; let z₂ := HFName.freshN av 2
  have hz₁ : z₁ ∉ av := HFName.freshN_notMem av 1
  have hz₂ : z₂ ∉ av := HFName.freshN_notMem av 2
  have hz₁₂ : z₁ ≠ z₂ := (HFName.freshN_injective av).ne (by decide)
  simp only [av, av₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁ hz₂
  change HFFormula.ex vk₀ (.ex vs₀ (.conj (isSeqForm (.var vs₀) (HFTerm.var vk₀).succ)
    (.conj (.mem ((HFTerm.var vk₀).pair t) (.var vs₀)) (step vk₀ vs₀)))) =
    HFFormula.ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
      (.conj (.mem ((HFTerm.var vk).pair t) (.var vs)) (step vk vs))))
  have hnot₂ : ∀ {a b c : HFName},
      a ∉ t.supp → a ≠ b → a ≠ c → b ∉ fixedBndSet → c ∉ fixedBndSet →
      a ∉ (HFFormula.conj (isSeqForm (.var c) (HFTerm.var b).succ)
        (.conj (.mem ((HFTerm.var b).pair t) (.var c)) (step b c))).supp := by
    intro a b c hat hab hac hb hc hmem
    simp only [HFFormula.supp_conj, supp_isSeqForm, HFTerm.supp_var, HFTerm.supp_succ,
      HFFormula.supp_mem, HFTerm.supp_pair, hsupp hb hc,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  refine ex_ex_congr_fresh z₁ z₂ hne₀ hne ?_ ?_
    (hnot₂ hz₂.1.1 hz₂.2.1 hz₂.2.2.1 hk₀.2 hs₀.2)
    (hnot₂ hz₂.1.1 hz₂.2.2.2.1 hz₂.2.2.2.2 hvkf hvsf)
    (Ne.symm hz₁.2.2.1) (Ne.symm hz₁.2.2.2.2) hz₁₂ ?_
  · rw [HFFormula.supp_ex, Finset.mem_sdiff]; rintro ⟨hm, _⟩
    exact hnot₂ hz₁.1.1 hz₁.2.1 hz₁.2.2.1 hk₀.2 hs₀.2 hm
  · rw [HFFormula.supp_ex, Finset.mem_sdiff]; rintro ⟨hm, _⟩
    exact hnot₂ hz₁.1.1 hz₁.2.2.2.1 hz₁.2.2.2.2 hvkf hvsf hm
  · simp only [HFFormula.subst_conj, subst_isSeqForm, HFFormula.subst_mem, HFTerm.subst_pair,
      HFTerm.subst_succ, HFTerm.subst_var_self,
      HFTerm.subst_var_of_ne (Ne.symm hne₀), HFTerm.subst_var_of_ne (Ne.symm hne),
      HFTerm.subst_eq_self_of_notMem_supp hk₀.1, HFTerm.subst_eq_self_of_notMem_supp hs₀.1,
      HFTerm.subst_eq_self_of_notMem_supp hvkt, HFTerm.subst_eq_self_of_notMem_supp hvst,
      hsubst hk₀.2 hz₁.1.2, hsubst hvkf hz₁.1.2, ↓reduceIte, hne₀, hne]
    rw [HFTerm.subst_var_of_ne hz₁.2.2.1, HFTerm.subst_var_of_ne hz₁.2.2.2.2,
      hsubst hs₀.2 hz₂.1.2, hsubst hvsf hz₂.1.2]
    simp [Ne.symm hz₁.2.2.1, Ne.symm hz₁.2.2.2.2]

private lemma supp_seqForm (t : HFTerm) {step : HFName → HFName → HFFormula}
    (hsupp : ∀ {vk vs : HFName}, vk ∉ fixedBndSet → vs ∉ fixedBndSet →
      (step vk vs).supp = {vk, vs})
    (hsubst : ∀ {vk vs i z : HFName}, i ∉ fixedBndSet → z ∉ fixedBndSet →
      (step vk vs).subst i (.var z) = step (if i = vk then z else vk) (if i = vs then z else vs)) :
    (seqForm t step).supp = t.supp := by
  let av := t.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hk : vk ∉ t.supp ∧ vk ∉ fixedBndSet := by simpa [vk, av] using HFName.freshN_notMem av 1
  have hs : vs ∉ t.supp ∧ vs ∉ fixedBndSet := by simpa [vs, av] using HFName.freshN_notMem av 2
  have hne : vk ≠ vs := (HFName.freshN_injective av).ne (by decide)
  rw [seqForm_eq_of_fresh hsupp hsubst hk.1 hs.1 hk.2 hs.2 hne]
  ext a
  simp only [HFFormula.supp_ex, HFFormula.supp_conj, supp_isSeqForm, HFTerm.supp_var,
    HFTerm.supp_succ, HFFormula.supp_mem, HFTerm.supp_pair, hsupp hk.2 hs.2,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have h1 : a ∈ t.supp → a ≠ vk := fun h heq ↦ hk.1 (heq ▸ h)
  have h2 : a ∈ t.supp → a ≠ vs := fun h heq ↦ hs.1 (heq ▸ h)
  tauto

private lemma subst_seqForm (t : HFTerm) {step : HFName → HFName → HFFormula}
    (hsupp : ∀ {vk vs : HFName}, vk ∉ fixedBndSet → vs ∉ fixedBndSet →
      (step vk vs).supp = {vk, vs})
    (hsubst : ∀ {vk vs i z : HFName}, i ∉ fixedBndSet → z ∉ fixedBndSet →
      (step vk vs).subst i (.var z) = step (if i = vk then z else vk) (if i = vs then z else vs))
    (i : HFName) (x : HFTerm) :
    (seqForm t step).subst i x = seqForm (t.subst i x) step := by
  let av := t.supp ∪ (t.subst i x).supp ∪ {i} ∪ x.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hvk : vk ∉ av := HFName.freshN_notMem av 1
  have hvs : vs ∉ av := HFName.freshN_notMem av 2
  have hne : vk ≠ vs := (HFName.freshN_injective av).ne (by decide)
  simp only [av, Finset.mem_union, Finset.mem_singleton, not_or] at hvk hvs
  rw [seqForm_eq_of_fresh hsupp hsubst hvk.1.1.1.1 hvs.1.1.1.1 hvk.2 hvs.2 hne,
    seqForm_eq_of_fresh hsupp hsubst hvk.1.1.1.2 hvs.1.1.1.2 hvk.2 hvs.2 hne,
    HFFormula.subst_ex_of_fresh (Ne.symm hvk.1.1.2) hvk.1.2,
    HFFormula.subst_ex_of_fresh (Ne.symm hvs.1.1.2) hvs.1.2]
  have hstep : (step vk vs).subst i x = step vk vs := HFFormula.subst_eq_self_of_notMem_supp
    (by simp [hsupp hvk.2 hvs.2, Ne.symm hvk.1.1.2, Ne.symm hvs.1.1.2]) x
  simp [hvk.1.1.2, hvs.1.1.2, hstep]

private lemma evalIn_seqForm {M : Type*} [HFStructure M] [IsHFModel M] (e : HFName → M)
    (t : HFTerm) {step : HFName → HFName → HFFormula}
    (hsupp : ∀ {vk vs : HFName}, vk ∉ fixedBndSet → vs ∉ fixedBndSet →
      (step vk vs).supp = {vk, vs})
    (hsubst : ∀ {vk vs i z : HFName}, i ∉ fixedBndSet → z ∉ fixedBndSet →
      (step vk vs).subst i (.var z) = step (if i = vk then z else vk) (if i = vs then z else vs))
    {P : M → M → M → M → Prop}
    (heval : ∀ {vk vs : HFName}, vk ∉ fixedBndSet → vs ∉ fixedBndSet → vk ≠ vs → ∀ k s : M,
      (step vk vs).evalIn M (Function.update (Function.update e vk k) vs s) ↔
        ∀ m : M, HFStructure.mem m (succIn k) →
          ∃ y : M, HFStructure.mem (pairIn m y) s ∧ P k s m y) :
    (seqForm t step).evalIn M e ↔
      ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k (t.evalIn M e)) s ∧
        ∀ m y : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m y) s → P k s m y := by
  let av := t.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hvk : vk ∉ t.supp ∧ vk ∉ fixedBndSet := by simpa [vk, av] using HFName.freshN_notMem av 1
  have hvs : vs ∉ t.supp ∧ vs ∉ fixedBndSet := by simpa [vs, av] using HFName.freshN_notMem av 2
  have hne : vk ≠ vs := (HFName.freshN_injective av).ne (by decide)
  rw [seqForm_eq_of_fresh hsupp hsubst hvk.1 hvs.1 hvk.2 hvs.2 hne, HFFormula.evalIn_ex]
  refine exists_congr fun k ↦ ?_
  rw [HFFormula.evalIn_ex]
  refine exists_congr fun s ↦ ?_
  rw [HFFormula.evalIn_conj, HFFormula.evalIn_conj, evalIn_isSeqForm, heval hvk.2 hvs.2 hne k s]
  have ht_eq : t.evalIn M (Function.update (Function.update e vk k) vs s) = t.evalIn M e :=
    HFTerm.evalIn_congr M fun a ha ↦ by
      rw [Function.update_of_ne (fun h : a = vs ↦ hvs.1 (h ▸ ha)),
        Function.update_of_ne (fun h : a = vk ↦ hvk.1 (h ▸ ha))]
  simp only [HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn,
    HFTerm.evalIn_var, Function.update_of_ne hne, Function.update_self, ht_eq]
  refine and_congr_right fun hs ↦ and_congr_right fun _ ↦ ⟨fun h m y hm hy ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨y', hy', hstep⟩ := h m hm; exact (hs.unique_val hy hy') ▸ hstep
  · obtain ⟨y, hy⟩ := ((isSeqIn_def M s (succIn k)).1 hs).2.2.1 m hm
    exact ⟨y, hy, h m y hm hy⟩

end InternalHelpers

/-! ### Part 1: Single-Step Formula Construction (`MakeFormIn`, `makeFormForm`) -/

/-- Semantic single-step formula constructor `MakeFormIn M y u w` (`MakeForm` in
`logic-paper.tex` lines 446–449): `y` is built as `qDisjIn u w`, `qNegIn u`, or `qExIn u'`
where `u'` abstracts some free variable code `v` at index `0` in `u`. -/
def MakeFormIn (M : Type*) [HFStructure M] (y u w : M) : Prop :=
  y = qDisjIn u w ∨ y = qNegIn u ∨ ∃ v u' : M, AbstFormIn M v HFStructure.zero u u' ∧ y = qExIn u'

theorem makeFormIn_def (M : Type*) [HFStructure M] (y u w : M) :
    MakeFormIn M y u w ↔
      y = qDisjIn u w ∨ y = qNegIn u ∨
        ∃ v u' : M, AbstFormIn M v HFStructure.zero u u' ∧ y = qExIn u' := Iff.rfl

/-- First-order Σ-formula expressing `MakeFormIn` on `(ty, tu, tw)` (`MakeFormP` in
`logic-paper.tex` lines 464–469). -/
def makeFormForm (ty tu tw : HFTerm) : HFFormula :=
  let av := ty.supp ∪ tu.supp ∪ tw.supp
  let vv := HFName.freshN av 1
  let vu' := HFName.freshN av 2
  .disj (.eq ty (qDisj tu tw))
    (.disj (.eq ty (qNeg tu))
      (.ex vv (.ex vu' (.conj (abstFormForm (.var vv) .zero tu (.var vu'))
        (.eq ty (qEx (.var vu')))))))

theorem makeFormForm_def (ty tu tw : HFTerm) :
    makeFormForm ty tu tw =
      let av := ty.supp ∪ tu.supp ∪ tw.supp
      let vv := HFName.freshN av 1
      let vu' := HFName.freshN av 2
      .disj (.eq ty (qDisj tu tw))
        (.disj (.eq ty (qNeg tu))
          (.ex vv (.ex vu' (.conj (abstFormForm (.var vv) .zero tu (.var vu'))
            (.eq ty (qEx (.var vu'))))))) := by rfl

private lemma makeFormForm_ex_eq_of_fresh {ty tu : HFTerm} {vv vu' vv' vu'' : HFName}
    (h1 : vv ∉ ty.supp) (h2 : vv ∉ tu.supp) (h3 : vu' ∉ ty.supp) (h4 : vu' ∉ tu.supp)
    (h5 : vv' ∉ ty.supp) (h6 : vv' ∉ tu.supp) (h7 : vu'' ∉ ty.supp) (h8 : vu'' ∉ tu.supp)
    (hne : vv ≠ vu') (hne' : vv' ≠ vu'') :
    HFFormula.ex vv (.ex vu' (.conj (abstFormForm (.var vv) .zero tu (.var vu'))
        (.eq ty (qEx (.var vu'))))) =
      HFFormula.ex vv' (.ex vu'' (.conj (abstFormForm (.var vv') .zero tu (.var vu''))
        (.eq ty (qEx (.var vu''))))) := by
  let av := ty.supp ∪ tu.supp ∪ {vv, vu', vv', vu''}
  let z₁ := HFName.freshN av 1; let z₂ := HFName.freshN av 2
  have hz₁ : z₁ ∉ av := HFName.freshN_notMem av 1
  have hz₂ : z₂ ∉ av := HFName.freshN_notMem av 2
  have hz₁₂ : z₁ ≠ z₂ := (HFName.freshN_injective av).ne (by decide)
  simp only [av, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁ hz₂
  refine ex_ex_congr_fresh z₁ z₂ hne hne' ?_ ?_ ?_ ?_ (Ne.symm hz₁.2.2.1)
    (Ne.symm hz₁.2.2.2.2) hz₁₂ ?_
  · simp [hz₁.1.1, hz₁.1.2, hz₁.2.1, hz₁.2.2.1]
  · simp [hz₁.1.1, hz₁.1.2, hz₁.2.2.2.1, hz₁.2.2.2.2]
  · simp [hz₂.1.1, hz₂.1.2, hz₂.2.1, hz₂.2.2.1]
  · simp [hz₂.1.1, hz₂.1.2, hz₂.2.2.2.1, hz₂.2.2.2.2]
  · simp [hne, hne', HFTerm.subst_eq_self_of_notMem_supp, h1, h2, h3, h4, h5, h6, h7, h8,
      hz₁.2.2.1, hz₁.2.2.2.2]

@[simp, grind =] theorem supp_makeFormForm (ty tu tw : HFTerm) :
    (makeFormForm ty tu tw).supp = ty.supp ∪ tu.supp ∪ tw.supp := by
  let av := ty.supp ∪ tu.supp ∪ tw.supp
  let vv := HFName.freshN av 1; let vu' := HFName.freshN av 2
  have hvv : vv ∉ av := HFName.freshN_notMem av 1
  have hvu' : vu' ∉ av := HFName.freshN_notMem av 2
  have hne : vv ≠ vu' := (HFName.freshN_injective av).ne (by decide)
  simp only [av, Finset.mem_union, not_or] at hvv hvu'
  rw [makeFormForm_def]; ext a
  simp only [HFFormula.supp_disj, HFFormula.supp_eq, supp_qDisj, supp_qNeg, HFFormula.supp_ex,
    HFFormula.supp_conj, supp_abstFormForm, HFTerm.supp_var, HFTerm.supp_zero, supp_qEx,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨fun h ↦ by tauto, fun h ↦ by rcases h with (h | h) | h <;> tauto⟩

@[simp, grind =] theorem subst_makeFormForm (ty tu tw : HFTerm) (i : HFName) (x : HFTerm) :
    (makeFormForm ty tu tw).subst i x =
      makeFormForm (ty.subst i x) (tu.subst i x) (tw.subst i x) := by
  let av₀ := ty.supp ∪ tu.supp ∪ tw.supp
  let av₁ := (ty.subst i x).supp ∪ (tu.subst i x).supp ∪ (tw.subst i x).supp
  let av := av₀ ∪ av₁ ∪ {i} ∪ x.supp
  let vv₀ := HFName.freshN av₀ 1; let vu₀ := HFName.freshN av₀ 2
  let vv₁ := HFName.freshN av₁ 1; let vu₁ := HFName.freshN av₁ 2
  let vv := HFName.freshN av 1; let vu' := HFName.freshN av 2
  have hvv₀ : vv₀ ∉ av₀ := HFName.freshN_notMem av₀ 1
  have hvu₀ : vu₀ ∉ av₀ := HFName.freshN_notMem av₀ 2
  have hvv₁ : vv₁ ∉ av₁ := HFName.freshN_notMem av₁ 1
  have hvu₁ : vu₁ ∉ av₁ := HFName.freshN_notMem av₁ 2
  have hvv : vv ∉ av := HFName.freshN_notMem av 1
  have hvu' : vu' ∉ av := HFName.freshN_notMem av 2
  simp only [av₀, av₁, Finset.mem_union, not_or] at hvv₀ hvu₀ hvv₁ hvu₁
  simp only [av, av₀, av₁, Finset.mem_union, Finset.mem_singleton, not_or] at hvv hvu'
  rw [makeFormForm_def, makeFormForm_def]
  have hex₀ := makeFormForm_ex_eq_of_fresh hvv₀.1.1 hvv₀.1.2 hvu₀.1.1 hvu₀.1.2
    hvv.1.1.1.1.1 hvv.1.1.1.1.2 hvu'.1.1.1.1.1 hvu'.1.1.1.1.2
    ((HFName.freshN_injective av₀).ne (by decide)) ((HFName.freshN_injective av).ne (by decide))
  have hex₁ := makeFormForm_ex_eq_of_fresh hvv₁.1.1 hvv₁.1.2 hvu₁.1.1 hvu₁.1.2
    hvv.1.1.2.1.1 hvv.1.1.2.1.2 hvu'.1.1.2.1.1 hvu'.1.1.2.1.2
    ((HFName.freshN_injective av₁).ne (by decide)) ((HFName.freshN_injective av).ne (by decide))
  dsimp only
  rw [hex₀, hex₁, HFFormula.subst_disj, HFFormula.subst_disj, HFFormula.subst_eq,
    HFFormula.subst_eq, subst_qDisj, subst_qNeg,
    HFFormula.subst_ex_of_fresh (Ne.symm hvv.1.2) hvv.2,
    HFFormula.subst_ex_of_fresh (Ne.symm hvu'.1.2) hvu'.2,
    HFFormula.subst_conj, subst_abstFormForm, HFFormula.subst_eq, subst_qEx,
    HFTerm.subst_zero, HFTerm.subst_var_of_ne hvv.1.2, HFTerm.subst_var_of_ne hvu'.1.2]

@[simp, grind =] theorem evalIn_makeFormForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (ty tu tw : HFTerm) :
    (makeFormForm ty tu tw).evalIn M e ↔
      MakeFormIn M (ty.evalIn M e) (tu.evalIn M e) (tw.evalIn M e) := by
  let av := ty.supp ∪ tu.supp ∪ tw.supp
  let vv := HFName.freshN av 1; let vu' := HFName.freshN av 2
  have hvv : vv ∉ av := HFName.freshN_notMem av 1
  have hvu' : vu' ∉ av := HFName.freshN_notMem av 2
  have hne : vv ≠ vu' := (HFName.freshN_injective av).ne (by decide)
  simp only [av, Finset.mem_union, not_or] at hvv hvu'
  rw [makeFormForm_def, makeFormIn_def]
  simp only [HFFormula.evalIn_disj, HFFormula.evalIn_eq, evalIn_qDisj, evalIn_qNeg,
    HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_abstFormForm, evalIn_qEx,
    HFTerm.evalIn_zero, HFTerm.evalIn_var, Function.update_self]
  refine or_congr_right (or_congr_right (exists_congr fun v ↦ exists_congr fun u' ↦ ?_))
  have htu : tu.evalIn M (Function.update (Function.update e vv v) vu' u') = tu.evalIn M e :=
    HFTerm.evalIn_congr M fun k hk ↦ by
      rw [Function.update_of_ne (fun h : k = vu' ↦ hvu'.1.2 (h ▸ hk)),
        Function.update_of_ne (fun h : k = vv ↦ hvv.1.2 (h ▸ hk))]
  have hty : ty.evalIn M (Function.update (Function.update e vv v) vu' u') = ty.evalIn M e :=
    HFTerm.evalIn_congr M fun k hk ↦ by
      rw [Function.update_of_ne (fun h : k = vu' ↦ hvu'.1.1 (h ▸ hk)),
        Function.update_of_ne (fun h : k = vv ↦ hvv.1.1 (h ▸ hk))]
  change AbstFormIn M (Function.update (Function.update e vv v) vu' u' vv) _ _ _ ∧ _ ↔ _
  rw [Function.update_of_ne hne, Function.update_self, htu, hty]

/-! ### Part 2: Well-Formed Term Codes (`IsTermIn`, `isTermForm`) -/

/-- `x` is the code of a well-formed (locally closed) term in `M` when it is built from `0`,
variable codes (`IsVarCodeIn`), and `qEatsIn` via a finite internal sequence. -/
def IsTermIn (M : Type*) [HFStructure M] (x : M) : Prop :=
  ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k x) s ∧
    ∀ m u : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m u) s →
      u = HFStructure.zero ∨ IsVarCodeIn M u ∨
        ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
          HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
          u = qEatsIn u₁ u₂

theorem isTermIn_def (M : Type*) [HFStructure M] (x : M) :
    IsTermIn M x ↔
      ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k x) s ∧
        ∀ m u : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m u) s →
          u = HFStructure.zero ∨ IsVarCodeIn M u ∨
            ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
              HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
              u = qEatsIn u₁ u₂ := Iff.rfl

private def termStepForm (vk vs : HFName) : HFFormula :=
  let vm := HFName.ofNat 0; let vu := HFName.ofNat 1
  let vm₁ := HFName.ofNat 2; let vm₂ := HFName.ofNat 3
  let vu₁ := HFName.ofNat 4; let vu₂ := HFName.ofNat 5
  .all2 vm (HFTerm.var vk).succ (.ex vu (.conj
    (.mem ((HFTerm.var vm).pair (.var vu)) (.var vs))
    (.disj (.eq (.var vu) .zero)
      (.disj (isVarCodeForm (.var vu))
        (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm) (.ex vu₁ (.ex vu₂
          (.conj (.mem ((HFTerm.var vm₁).pair (.var vu₁)) (.var vs))
            (.conj (.mem ((HFTerm.var vm₂).pair (.var vu₂)) (.var vs))
              (.eq (.var vu) (qEats (.var vu₁) (.var vu₂)))))))))))))

private lemma supp_termStepForm {vk vs : HFName}
    (hvk : vk ∉ fixedBndSet) (hvs : vs ∉ fixedBndSet) :
    (termStepForm vk vs).supp = {vk, vs} := by
  have hb : ∀ n < 8, vk ≠ HFName.ofNat n ∧ vs ≠ HFName.ofNat n := fun n hn ↦
    ⟨fun h ↦ hvk (h ▸ mem_fixedBndSet n hn), fun h ↦ hvs (h ▸ mem_fixedBndSet n hn)⟩
  ext a; simp [termStepForm]; grind

private lemma subst_termStepForm {vk vs i z : HFName}
    (hi : i ∉ fixedBndSet) (hz : z ∉ fixedBndSet) :
    (termStepForm vk vs).subst i (.var z) =
      termStepForm (if i = vk then z else vk) (if i = vs then z else vs) := by
  have h1 (n) (hn : n < 6 := by omega) : i ≠ HFName.ofNat n :=
    fun h ↦ hi (h ▸ mem_fixedBndSet n (by omega))
  have h2 (n) (hn : n < 6 := by omega) : HFName.ofNat n ∉ (HFTerm.var z).supp := fun h ↦
    hz ((by simpa using h : HFName.ofNat n = z) ▸ mem_fixedBndSet n (by omega))
  have h3 (n) (hn : n < 6 := by omega) : HFName.ofNat n ≠ i := (h1 n hn).symm
  simp only [termStepForm,
    HFFormula.subst_all2_of_fresh (h1 0) (h2 0), HFFormula.subst_ex_of_fresh (h1 1) (h2 1),
    HFFormula.subst_ex2_of_fresh (h1 2) (h2 2), HFFormula.subst_ex2_of_fresh (h1 3) (h2 3),
    HFFormula.subst_ex_of_fresh (h1 4) (h2 4), HFFormula.subst_ex_of_fresh (h1 5) (h2 5),
    HFFormula.subst_conj, HFFormula.subst_disj, HFFormula.subst_mem, HFFormula.subst_eq,
    subst_isVarCodeForm, HFTerm.subst_succ, HFTerm.subst_pair, HFTerm.subst_zero, subst_qEats,
    HFTerm.subst_var_of_ne (h3 0), HFTerm.subst_var_of_ne (h3 1),
    HFTerm.subst_var_of_ne (h3 2), HFTerm.subst_var_of_ne (h3 3),
    HFTerm.subst_var_of_ne (h3 4), HFTerm.subst_var_of_ne (h3 5), HFTerm.subst_var]
  by_cases ha : i = vk <;> by_cases hb : i = vs <;> [subst ha hb; subst ha; subst hb; skip] <;>
    simp [*]

/-- Concrete Σ-formula expressing `IsTermIn` on `t`. -/
def isTermForm (t : HFTerm) : HFFormula := seqForm t termStepForm

theorem isTermForm_def (t : HFTerm) :
    isTermForm t =
      let av := t.supp ∪ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat
      let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
      .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
        (.conj (.mem ((HFTerm.var vk).pair t) (.var vs))
          (.all2 (.ofNat 0) (HFTerm.var vk).succ (.ex (.ofNat 1) (.conj
            (.mem ((HFTerm.var (.ofNat 0)).pair (.var (.ofNat 1))) (.var vs))
            (.disj (.eq (.var (.ofNat 1)) .zero)
              (.disj (isVarCodeForm (.var (.ofNat 1)))
                (.ex2 (.ofNat 2) (.var (.ofNat 0)) (.ex2 (.ofNat 3) (.var (.ofNat 0))
                  (.ex (.ofNat 4) (.ex (.ofNat 5)
                    (.conj (.mem ((HFTerm.var (.ofNat 2)).pair (.var (.ofNat 4))) (.var vs))
                      (.conj (.mem ((HFTerm.var (.ofNat 3)).pair (.var (.ofNat 5))) (.var vs))
                        (.eq (.var (.ofNat 1))
                          (qEats (.var (.ofNat 4)) (.var (.ofNat 5)))))))))))))))))) := by
  rfl

@[simp, grind =] theorem supp_isTermForm (t : HFTerm) : (isTermForm t).supp = t.supp :=
  supp_seqForm t supp_termStepForm subst_termStepForm

@[simp, grind =] theorem subst_isTermForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isTermForm t).subst i x = isTermForm (t.subst i x) :=
  subst_seqForm t supp_termStepForm subst_termStepForm i x

private lemma evalIn_termStepForm {M : Type*} [HFStructure M] (e : HFName → M) {vk vs : HFName}
    (hvk : vk ∉ fixedBndSet) (hvs : vs ∉ fixedBndSet) (hne : vk ≠ vs) (k s : M) :
    (termStepForm vk vs).evalIn M (Function.update (Function.update e vk k) vs s) ↔
      ∀ m : M, HFStructure.mem m (succIn k) →
        ∃ u : M, HFStructure.mem (pairIn m u) s ∧
          (u = HFStructure.zero ∨ IsVarCodeIn M u ∨
            ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
              HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
              u = qEatsIn u₁ u₂) := by
  have hvk_ne : vk ≠ .ofNat 0 := fun h ↦ hvk (h ▸ mem_fixedBndSet 0 (by omega))
  have hvs_ne (n) (hn : n < 6 := by omega) : vs ≠ HFName.ofNat n :=
    fun h ↦ hvs (h ▸ mem_fixedBndSet n (by omega))
  let env0 := Function.update (Function.update e vk k) vs s
  rw [termStepForm, HFFormula.evalIn_all2_of_notMem_supp M env0 (by simp [hvk_ne.symm])]
  simp only [env0, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_of_ne hne, Function.update_self]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_disj,
    HFFormula.evalIn_mem, HFFormula.evalIn_eq, evalIn_isVarCodeForm, HFTerm.evalIn_pair,
    HFTerm.evalIn_zero]
  refine exists_congr fun u ↦ ?_
  have hvu_m : HFName.ofNat 2 ∉ (HFTerm.var (.ofNat 0)).supp := by simp
  have hvu_m2 : HFName.ofNat 3 ∉ (HFTerm.var (.ofNat 0)).supp := by simp
  have h01 : HFName.ofNat 0 ≠ .ofNat 1 := by simp
  rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu_m]
  simp only [HFTerm.evalIn_var, Function.update_self, Function.update_of_ne h01,
    Function.update_of_ne (hvs_ne 1), Function.update_of_ne (hvs_ne 0)]
  refine and_congr_right' (or_congr_right (or_congr_right ?_))
  constructor
  · rintro ⟨m₁, hm₁, hrest⟩
    rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu_m2] at hrest
    obtain ⟨m₂, hm₂, u₁, u₂, hbody⟩ := by simpa [HFFormula.evalIn_ex] using hrest
    have hbody' : HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
        u = qEatsIn u₁ u₂ := by
      simpa [env0, hvs_ne 5, hvs_ne 4, hvs_ne 3, hvs_ne 2, hvs_ne 1, hvs_ne 0] using hbody
    exact ⟨m₁, m₂, u₁, u₂, hm₁, by simpa using hm₂, hbody'.1, hbody'.2.1, hbody'.2.2⟩
  · rintro ⟨m₁, m₂, u₁, u₂, hm₁, hm₂, h1, h2, h3⟩
    refine ⟨m₁, hm₁, ?_⟩; rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu_m2]
    refine ⟨m₂, by simpa using hm₂, ?_⟩; simp only [HFFormula.evalIn_ex]
    exact ⟨u₁, u₂, by simp [hvs_ne 5, hvs_ne 4, hvs_ne 3, hvs_ne 2, hvs_ne 1, hvs_ne 0,
      h1, h2, h3]⟩

@[simp, grind =] theorem evalIn_isTermForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t : HFTerm) :
    (isTermForm t).evalIn M e ↔ IsTermIn M (t.evalIn M e) := by
  rw [isTermForm, isTermIn_def]
  exact evalIn_seqForm e t supp_termStepForm subst_termStepForm (fun hvk hvs hne k s ↦
    evalIn_termStepForm e hvk hvs hne k s)

/-- Every constant-term code satisfies `IsTermIn`. -/
theorem IsConstTermIn.isTermIn {M : Type*} [HFStructure M] {x : M} (hx : IsConstTermIn M x) :
    IsTermIn M x := by
  rw [isConstTermIn_def] at hx
  obtain ⟨k, s, hs, hmem, hstep⟩ := hx
  exact ⟨k, s, hs, hmem, fun m u hm hu ↦ (hstep m u hm hu).imp_right Or.inr⟩

section TermInModel
variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- The zero code satisfies `IsTermIn`. -/
@[simp] theorem isTermIn_zero : IsTermIn M HFStructure.zero :=
  ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero HFStructure.zero),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _,
    mem_singletonIn_iff.2 rfl, fun m u _ hu ↦ Or.inl (pairIn_inj.1 (mem_singletonIn_iff.1 hu)).2⟩

/-- Every variable code satisfies `IsTermIn`. -/
theorem IsVarCodeIn.isTermIn {v : M} (hv : IsVarCodeIn M v) : IsTermIn M v :=
  ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero v),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _,
    mem_singletonIn_iff.2 rfl,
    fun m u _ hu ↦ Or.inr (Or.inl ((pairIn_inj.1 (mem_singletonIn_iff.1 hu)).2 ▸ hv))⟩

/-- `IsTermIn` is closed under `qEatsIn`. -/
theorem IsTermIn.qEatsIn {t₁ t₂ : M} (h₁ : IsTermIn M t₁) (h₂ : IsTermIn M t₂) :
    IsTermIn M (Papers.arxiv_2104_14260.qEatsIn t₁ t₂) := by
  obtain ⟨k₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨k₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  obtain ⟨sum, s, m₂, hs, hk₁_sum, hm₂_sum, hval, hmap₁, hmap₂, hcases⟩ :=
    exists_seq_join hs₁ hs₂ (Papers.arxiv_2104_14260.qEatsIn t₁ t₂)
  refine ⟨sum, s, hs, hval, fun m u hm hu ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | rfl
  · rcases hcases m hmsum with ⟨hm₁, hfrom, _, hsub⟩ | ⟨j, hj, hfrom, _, hsub⟩
    · exact (hstep₁ m u hm₁ (hfrom u hu)).imp id (Or.imp id fun
        ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, hsp₁, hsp₂, heq⟩ ↦
          ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, hsub p₁ a₁ hp₁ hsp₁, hsub p₂ a₂ hp₂ hsp₂, heq⟩)
    · exact (hstep₂ j u hj (hfrom u hu)).imp id (Or.imp id fun
        ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, hsp₁, hsp₂, heq⟩ ↦ by
          obtain ⟨q₁, hq₁, hsq₁⟩ := hsub p₁ a₁ hp₁ hsp₁
          obtain ⟨q₂, hq₂, hsq₂⟩ := hsub p₂ a₂ hp₂ hsp₂
          exact ⟨q₁, q₂, a₁, a₂, hq₁, hq₂, hsq₁, hsq₂, heq⟩)
  · obtain rfl : u = Papers.arxiv_2104_14260.qEatsIn t₁ t₂ := hs.unique_val hu hval
    exact Or.inr (Or.inr ⟨k₁, m₂, t₁, t₂, hk₁_sum, hm₂_sum, hmap₁ t₁ hmem₁, hmap₂ t₂ hmem₂, rfl⟩)

/-- The evaluated Gödel code `⌜t⌝` of every `t : HFTerm` satisfies `IsTermIn`. -/
theorem isTermIn_quotTerm (e : HFName → M) (t : HFTerm) :
    IsTermIn M ((quotTerm t).evalIn M e) := by
  induction t with
  | zero => simp [isTermIn_zero]
  | var i => exact (isVarCodeIn_evalIn_quotTerm_var e i).isTermIn
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [quotTerm_eats, evalIn_qEats]
    exact ih₁.qEatsIn ih₂

/-- In the standard model `HFSet`, `IsTermIn HFSet x` holds iff `x` is the Gödel code of some
`t : HFTerm`. -/
theorem isTermIn_hfSet_iff {x : HFSet} :
    IsTermIn HFSet x ↔ ∃ t : HFTerm, x = (quotTerm t).evalIn HFSet defaultEnv := by
  refine ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ isTermIn_quotTerm defaultEnv t⟩
  obtain ⟨k, s, hs, hmem, hstep⟩ := hx
  have hsd := (isSeqIn_def HFSet s (succIn k)).1 hs
  have htr : ∀ {a b : HFSet}, a ∈ succIn k → b ∈ a → b ∈ succIn k := fun ha hb ↦
    (subsetIn_def HFSet _ _).1 ((isTransIn_def HFSet _).1 ((isOrdIn_def HFSet _).1 hsd.1).1 _ ha)
      _ hb
  have hind : ∀ m : HFSet, m ∈ succIn k → ∀ u : HFSet, pairIn m u ∈ s →
      ∃ t : HFTerm, u = (quotTerm t).evalIn HFSet defaultEnv := by
    intro m
    induction m using HFSet.mem_induction with
    | h m ih =>
    intro hm u hu
    rcases hstep m u hm hu with rfl | hvc | ⟨m₁, m₂, u₁, u₂, hm₁, hm₂, hu₁, hu₂, rfl⟩
    · exact ⟨.zero, by simp⟩
    · rw [isVarCodeIn_def] at hvc
      obtain ⟨j, hj, rfl⟩ := hvc
      obtain ⟨n, rfl⟩ := HFSet.isOrd_iff_exists_ofNat.1 ((isOrdIn_hfSet j).1 hj)
      refine ⟨.var (HFName.ofNat n), ?_⟩
      simp only [quotTerm_var, HFTerm.evalIn_ofNat, HFName.idx_ofNat, ofNatIn_succ,
        succIn_hfSet, ofNatIn_hfSet]
    · obtain ⟨t₁, rfl⟩ := ih m₁ hm₁ (htr hm hm₁) u₁ hu₁
      obtain ⟨t₂, rfl⟩ := ih m₂ hm₂ (htr hm hm₂) u₂ hu₂
      exact ⟨.eats t₁ t₂, by simp⟩
  exact hind k (by rw [← hfStructure_mem_hfSet]; exact mem_succIn_iff.2 (Or.inr rfl)) x hmem

private lemma abstTermIn_singleton {v k t t' : M}
    (h : (t = HFStructure.zero ∧ t' = HFStructure.zero) ∨
      (IsVarCodeIn M t ∧ t = v ∧ t' = qBVarIn k) ∨ (IsVarCodeIn M t ∧ t ≠ v ∧ t' = t) ∨
      (∃ j : M, IsOrdIn M j ∧ t = qBVarIn j ∧ t' = qBVarIn j)) :
    AbstTermIn M v k t t' := by
  rw [abstTermIn_def]
  refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero (pairIn t t')),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun _ hm ↦ ?_⟩
  obtain rfl := mem_succIn_zero_eq hm
  exact ⟨t, t', mem_singletonIn_iff.2 rfl, h.elim Or.inl fun h ↦
    Or.inr (h.elim Or.inl fun h ↦ Or.inr (h.elim Or.inl fun h ↦ Or.inr (Or.inl h)))⟩

/-- `AbstTermIn` base case at `0`. -/
theorem AbstTermIn.zero (v k : M) : AbstTermIn M v k HFStructure.zero HFStructure.zero :=
  abstTermIn_singleton (Or.inl ⟨rfl, rfl⟩)

/-- `AbstTermIn` base case when abstracting variable code `v` over `v`. -/
theorem AbstTermIn.var_eq {v : M} (hv : IsVarCodeIn M v) (k : M) :
    AbstTermIn M v k v (qBVarIn k) :=
  abstTermIn_singleton (Or.inr (Or.inl ⟨hv, rfl, rfl⟩))

/-- `AbstTermIn` base case when abstracting variable code `v` over distinct variable code `u`. -/
theorem AbstTermIn.var_ne {v u : M} (hu : IsVarCodeIn M u) (hne : u ≠ v) (k : M) :
    AbstTermIn M v k u u :=
  abstTermIn_singleton (Or.inr (Or.inr (Or.inl ⟨hu, hne, rfl⟩)))

/-- `AbstTermIn` base case on a bound variable `qBVarIn j` where `IsOrdIn M j`. -/
theorem AbstTermIn.qBVarIn (v k : M) {j : M} (hj : IsOrdIn M j) :
    AbstTermIn M v k (Papers.arxiv_2104_14260.qBVarIn j)
      (Papers.arxiv_2104_14260.qBVarIn j) :=
  abstTermIn_singleton (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)))

/-- `AbstTermIn` congruence rule under `qEatsIn`. -/
theorem AbstTermIn.qEatsIn {v k t₁ t₁' t₂ t₂' : M}
    (h₁ : AbstTermIn M v k t₁ t₁') (h₂ : AbstTermIn M v k t₂ t₂') :
    AbstTermIn M v k (Papers.arxiv_2104_14260.qEatsIn t₁ t₂)
      (Papers.arxiv_2104_14260.qEatsIn t₁' t₂') := by
  rw [abstTermIn_def] at h₁ h₂ ⊢
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  obtain ⟨sum, s, m₂, hs, hn₁_sum, hm₂_sum, hval, hmap₁, hmap₂, hcases⟩ :=
    exists_seq_join hs₁ hs₂ (pairIn (Papers.arxiv_2104_14260.qEatsIn t₁ t₂)
      (Papers.arxiv_2104_14260.qEatsIn t₁' t₂'))
  refine ⟨sum, s, hs, hval, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | rfl
  · rcases hcases m hmsum with ⟨hm₁, _, hto, hsub⟩ | ⟨j, hj, _, hto, hsub⟩
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₁ m hm₁
      refine ⟨u, u', hto _ hpu, hcase.imp id (Or.imp id (Or.imp id (Or.imp id fun
        ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, heq₁, heq₂⟩ ↦
          ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsub p₁ _ hp₁ hsp₁, hsub p₂ _ hp₂ hsp₂,
            heq₁, heq₂⟩)))⟩
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₂ j hj
      refine ⟨u, u', hto _ hpu, hcase.imp id (Or.imp id (Or.imp id (Or.imp id fun
        ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, heq₁, heq₂⟩ ↦ by
          obtain ⟨q₁, hq₁, hsq₁⟩ := hsub p₁ _ hp₁ hsp₁
          obtain ⟨q₂, hq₂, hsq₂⟩ := hsub p₂ _ hp₂ hsp₂
          exact ⟨q₁, q₂, a₁, a₂, a₁', a₂', hq₁, hq₂, hsq₁, hsq₂, heq₁, heq₂⟩)))⟩
  · exact ⟨_, _, hval, Or.inr (Or.inr (Or.inr (Or.inr ⟨n₁, m₂, t₁, t₂, t₁', t₂',
      hn₁_sum, hm₂_sum, hmap₁ _ hmem₁, hmap₂ _ hmem₂, rfl, rfl⟩)))⟩

/-- Every well-formed term code `x` (`IsTermIn M x`) has a de Bruijn abstraction under any
variable code `v` at any internal code `k`. -/
theorem exists_abstTermIn_of_isTermIn {x : M} (hx : IsTermIn M x) (v k : M) :
    ∃ x' : M, AbstTermIn M v k x x' := by
  obtain ⟨k₀, s, hs, hmem, hstep⟩ := hx
  have hsd := (isSeqIn_def M s (succIn k₀)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn k₀) →
      HFStructure.mem b a → HFStructure.mem b (succIn k₀) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k₀) →
      ∀ u : M, HFStructure.mem (pairIn m u) s → ∃ u' : M, AbstTermIn M v k u u') := by
    let e : HFName → M := fun a ↦
      match a.idx with | 1 => succIn k₀ | 2 => s | 3 => v | _ => k
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 5)
      (.imp (.mem ((fv 0).pair (fv 5)) (fv 2))
        (.ex (.ofNat 6) (abstTermForm (fv 3) (fv 4) (fv 5) (fv 6))))),
      .ofNat 0, e, fun _ ↦ by
        simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all,
          HFFormula.evalIn_ex, evalIn_abstTermForm, HFTerm.evalIn_pair, HFTerm.evalIn_var,
          fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm u hu ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) x hmem
  rcases hstep m u hm hu with rfl | hv | ⟨m₁, m₂, u₁, u₂, hm₁, hm₂, hu₁, hu₂, rfl⟩
  · exact ⟨HFStructure.zero, AbstTermIn.zero v k⟩
  · by_cases huv : u = v
    · subst huv; exact ⟨qBVarIn k, AbstTermIn.var_eq hv k⟩
    · exact ⟨u, AbstTermIn.var_ne hv huv k⟩
  · obtain ⟨u₁', hu₁'⟩ := ih m₁ hm₁ (hs_sub hm hm₁) u₁ hu₁
    obtain ⟨u₂', hu₂'⟩ := ih m₂ hm₂ (hs_sub hm hm₂) u₂ hu₂
    exact ⟨qEatsIn u₁' u₂', hu₁'.qEatsIn hu₂'⟩

end TermInModel

/-! ### Part 3: Well-Formed Formula Codes (`IsFormIn`, `isFormForm`) -/

/-- `x` is the code of a well-formed (locally closed) formula in `M` when it is built from atomic
`qMemIn`/`qEqIn` codes over `IsTermIn` terms via `MakeFormIn` along a finite internal sequence. -/
def IsFormIn (M : Type*) [HFStructure M] (x : M) : Prop :=
  ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k x) s ∧
    ∀ m y : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m y) s →
      (∃ t₁ t₂ : M, IsTermIn M t₁ ∧ IsTermIn M t₂ ∧
        (y = qMemIn t₁ t₂ ∨ y = qEqIn t₁ t₂)) ∨
      ∃ m₁ m₂ u w : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
        HFStructure.mem (pairIn m₁ u) s ∧ HFStructure.mem (pairIn m₂ w) s ∧ MakeFormIn M y u w

theorem isFormIn_def (M : Type*) [HFStructure M] (x : M) :
    IsFormIn M x ↔
      ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k x) s ∧
        ∀ m y : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m y) s →
          (∃ t₁ t₂ : M, IsTermIn M t₁ ∧ IsTermIn M t₂ ∧
            (y = qMemIn t₁ t₂ ∨ y = qEqIn t₁ t₂)) ∨
          ∃ m₁ m₂ u w : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
            HFStructure.mem (pairIn m₁ u) s ∧ HFStructure.mem (pairIn m₂ w) s ∧
            MakeFormIn M y u w := Iff.rfl

private def formStepForm (vk vs : HFName) : HFFormula :=
  let vm := HFName.ofNat 0; let vy := HFName.ofNat 1
  let vt₁ := HFName.ofNat 2; let vt₂ := HFName.ofNat 3
  let vm₁ := HFName.ofNat 4; let vm₂ := HFName.ofNat 5
  let vu := HFName.ofNat 6; let vw := HFName.ofNat 7
  .all2 vm (HFTerm.var vk).succ (.ex vy (.conj
    (.mem ((HFTerm.var vm).pair (.var vy)) (.var vs))
    (.disj
      (.ex vt₁ (.ex vt₂ (.conj (isTermForm (.var vt₁)) (.conj (isTermForm (.var vt₂))
        (.disj (.eq (.var vy) (qMem (.var vt₁) (.var vt₂)))
          (.eq (.var vy) (qEq (.var vt₁) (.var vt₂))))))))
      (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm) (.ex vu (.ex vw
        (.conj (.mem ((HFTerm.var vm₁).pair (.var vu)) (.var vs))
          (.conj (.mem ((HFTerm.var vm₂).pair (.var vw)) (.var vs))
            (makeFormForm (.var vy) (.var vu) (.var vw)))))))))))

private lemma supp_formStepForm {vk vs : HFName}
    (hvk : vk ∉ fixedBndSet) (hvs : vs ∉ fixedBndSet) :
    (formStepForm vk vs).supp = {vk, vs} := by
  have hb : ∀ n < 8, vk ≠ HFName.ofNat n ∧ vs ≠ HFName.ofNat n := fun n hn ↦
    ⟨fun h ↦ hvk (h ▸ mem_fixedBndSet n hn), fun h ↦ hvs (h ▸ mem_fixedBndSet n hn)⟩
  ext a; simp [formStepForm]; grind

private lemma subst_formStepForm {vk vs i z : HFName}
    (hi : i ∉ fixedBndSet) (hz : z ∉ fixedBndSet) :
    (formStepForm vk vs).subst i (.var z) =
      formStepForm (if i = vk then z else vk) (if i = vs then z else vs) := by
  have h1 (n) (hn : n < 8 := by omega) : i ≠ HFName.ofNat n :=
    fun h ↦ hi (h ▸ mem_fixedBndSet n hn)
  have h2 (n) (hn : n < 8 := by omega) : HFName.ofNat n ∉ (HFTerm.var z).supp := fun h ↦
    hz ((by simpa using h : HFName.ofNat n = z) ▸ mem_fixedBndSet n hn)
  have h3 (n) (hn : n < 8 := by omega) : HFName.ofNat n ≠ i := (h1 n hn).symm
  simp only [formStepForm,
    HFFormula.subst_all2_of_fresh (h1 0) (h2 0), HFFormula.subst_ex_of_fresh (h1 1) (h2 1),
    HFFormula.subst_ex_of_fresh (h1 2) (h2 2), HFFormula.subst_ex_of_fresh (h1 3) (h2 3),
    HFFormula.subst_ex2_of_fresh (h1 4) (h2 4), HFFormula.subst_ex2_of_fresh (h1 5) (h2 5),
    HFFormula.subst_ex_of_fresh (h1 6) (h2 6), HFFormula.subst_ex_of_fresh (h1 7) (h2 7),
    HFFormula.subst_conj, HFFormula.subst_disj, HFFormula.subst_mem, HFFormula.subst_eq,
    subst_isTermForm, subst_qMem, subst_qEq, subst_makeFormForm, HFTerm.subst_succ,
    HFTerm.subst_pair, HFTerm.subst_var_of_ne (h3 0), HFTerm.subst_var_of_ne (h3 1),
    HFTerm.subst_var_of_ne (h3 2), HFTerm.subst_var_of_ne (h3 3),
    HFTerm.subst_var_of_ne (h3 4), HFTerm.subst_var_of_ne (h3 5),
    HFTerm.subst_var_of_ne (h3 6), HFTerm.subst_var_of_ne (h3 7), HFTerm.subst_var]
  by_cases ha : i = vk <;> by_cases hb : i = vs <;> [subst ha hb; subst ha; subst hb; skip] <;>
    simp [*]

/-- Concrete Σ-formula expressing `IsFormIn` on `t` (`FormP` in `logic-paper.tex`). -/
def isFormForm (t : HFTerm) : HFFormula := seqForm t formStepForm

theorem isFormForm_def (t : HFTerm) :
    isFormForm t =
      let av := t.supp ∪ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat
      let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
      .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
        (.conj (.mem ((HFTerm.var vk).pair t) (.var vs))
          (.all2 (.ofNat 0) (HFTerm.var vk).succ (.ex (.ofNat 1) (.conj
            (.mem ((HFTerm.var (.ofNat 0)).pair (.var (.ofNat 1))) (.var vs))
            (.disj
              (.ex (.ofNat 2) (.ex (.ofNat 3) (.conj (isTermForm (.var (.ofNat 2)))
                (.conj (isTermForm (.var (.ofNat 3)))
                  (.disj (.eq (.var (.ofNat 1)) (qMem (.var (.ofNat 2)) (.var (.ofNat 3))))
                    (.eq (.var (.ofNat 1)) (qEq (.var (.ofNat 2)) (.var (.ofNat 3)))))))))
              (.ex2 (.ofNat 4) (.var (.ofNat 0)) (.ex2 (.ofNat 5) (.var (.ofNat 0))
                (.ex (.ofNat 6) (.ex (.ofNat 7)
                  (.conj (.mem ((HFTerm.var (.ofNat 4)).pair (.var (.ofNat 6))) (.var vs))
                    (.conj (.mem ((HFTerm.var (.ofNat 5)).pair (.var (.ofNat 7))) (.var vs))
                      (makeFormForm (.var (.ofNat 1))
                        (.var (.ofNat 6)) (.var (.ofNat 7)))))))))))))))) := by rfl

@[simp, grind =] theorem supp_isFormForm (t : HFTerm) : (isFormForm t).supp = t.supp :=
  supp_seqForm t supp_formStepForm subst_formStepForm

@[simp, grind =] theorem subst_isFormForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isFormForm t).subst i x = isFormForm (t.subst i x) :=
  subst_seqForm t supp_formStepForm subst_formStepForm i x

private lemma evalIn_formStepForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) {vk vs : HFName}
    (hvk : vk ∉ fixedBndSet) (hvs : vs ∉ fixedBndSet) (hne : vk ≠ vs) (k s : M) :
    (formStepForm vk vs).evalIn M (Function.update (Function.update e vk k) vs s) ↔
      ∀ m : M, HFStructure.mem m (succIn k) →
        ∃ y : M, HFStructure.mem (pairIn m y) s ∧
          ((∃ t₁ t₂ : M, IsTermIn M t₁ ∧ IsTermIn M t₂ ∧
              (y = qMemIn t₁ t₂ ∨ y = qEqIn t₁ t₂)) ∨
            ∃ m₁ m₂ u w : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
              HFStructure.mem (pairIn m₁ u) s ∧ HFStructure.mem (pairIn m₂ w) s ∧
              MakeFormIn M y u w) := by
  have hvk_ne : vk ≠ .ofNat 0 := fun h ↦ hvk (h ▸ mem_fixedBndSet 0 (by omega))
  have hvs_ne (n) (hn : n < 8 := by omega) : vs ≠ HFName.ofNat n :=
    fun h ↦ hvs (h ▸ mem_fixedBndSet n hn)
  let env0 := Function.update (Function.update e vk k) vs s
  rw [formStepForm, HFFormula.evalIn_all2_of_notMem_supp M env0 (by simp [hvk_ne.symm])]
  simp only [env0, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_of_ne hne, Function.update_self]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  have h01 : HFName.ofNat 0 ≠ .ofNat 1 := by simp
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_disj,
    HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var, Function.update_self,
    Function.update_of_ne h01, Function.update_of_ne (hvs_ne 1), Function.update_of_ne (hvs_ne 0)]
  refine exists_congr fun y ↦ and_congr_right' (or_congr ?_ ?_)
  · simp [evalIn_isTermForm, evalIn_qMem, evalIn_qEq]
  · have hvu₁ : HFName.ofNat 4 ∉ (HFTerm.var (.ofNat 0)).supp := by simp
    have hvu₂ : HFName.ofNat 5 ∉ (HFTerm.var (.ofNat 0)).supp := by simp
    rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu₁]
    simp only [HFTerm.evalIn_var, Function.update_of_ne h01, Function.update_self]
    constructor
    · rintro ⟨m₁, hm₁, hrest⟩
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu₂] at hrest
      obtain ⟨m₂, hm₂, u, w, hbody⟩ := by simpa [HFFormula.evalIn_ex] using hrest
      have hbody' : HFStructure.mem (pairIn m₁ u) s ∧ HFStructure.mem (pairIn m₂ w) s ∧
          MakeFormIn M y u w := by
        simpa [env0, hvs_ne 7, hvs_ne 6, hvs_ne 5, hvs_ne 4, hvs_ne 1, hvs_ne 0] using hbody
      exact ⟨m₁, m₂, u, w, hm₁, by simpa using hm₂, hbody'.1, hbody'.2.1, hbody'.2.2⟩
    · rintro ⟨m₁, m₂, u, w, hm₁, hm₂, h1, h2, h3⟩
      refine ⟨m₁, hm₁, ?_⟩; rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu₂]
      refine ⟨m₂, by simpa using hm₂, ?_⟩; simp only [HFFormula.evalIn_ex]
      exact ⟨u, w, by simp [hvs_ne 7, hvs_ne 6, hvs_ne 5, hvs_ne 4, hvs_ne 1, hvs_ne 0,
        h1, h2, h3]⟩

@[simp, grind =] theorem evalIn_isFormForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t : HFTerm) :
    (isFormForm t).evalIn M e ↔ IsFormIn M (t.evalIn M e) := by
  rw [isFormForm, isFormIn_def]
  exact evalIn_seqForm e t supp_formStepForm subst_formStepForm (fun hvk hvs hne k s ↦
    evalIn_formStepForm e hvk hvs hne k s)

section FormInModel
variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- `IsFormIn` contains coded atomic membership formulas over `IsTermIn` terms. -/
theorem IsFormIn.qMem {t₁ t₂ : M} (h₁ : IsTermIn M t₁) (h₂ : IsTermIn M t₂) :
    IsFormIn M (qMemIn t₁ t₂) :=
  ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero (qMemIn t₁ t₂)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _,
    mem_singletonIn_iff.2 rfl, fun m y _ hy ↦
      Or.inl ⟨t₁, t₂, h₁, h₂, Or.inl (pairIn_inj.1 (mem_singletonIn_iff.1 hy)).2⟩⟩

/-- `IsFormIn` contains coded atomic equality formulas over `IsTermIn` terms. -/
theorem IsFormIn.qEq {t₁ t₂ : M} (h₁ : IsTermIn M t₁) (h₂ : IsTermIn M t₂) :
    IsFormIn M (qEqIn t₁ t₂) :=
  ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero (qEqIn t₁ t₂)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _,
    mem_singletonIn_iff.2 rfl, fun m y _ hy ↦
      Or.inl ⟨t₁, t₂, h₁, h₂, Or.inr (pairIn_inj.1 (mem_singletonIn_iff.1 hy)).2⟩⟩

/-- `IsFormIn` is closed under any single `MakeFormIn` construction step. -/
theorem IsFormIn.of_makeFormIn {u w y : M} (hu : IsFormIn M u) (hw : IsFormIn M w)
    (hy : MakeFormIn M y u w) : IsFormIn M y := by
  obtain ⟨k₁, s₁, hs₁, hmem₁, hstep₁⟩ := hu
  obtain ⟨k₂, s₂, hs₂, hmem₂, hstep₂⟩ := hw
  obtain ⟨sum, s, m₂, hs, hk₁_sum, hm₂_sum, hval, hmap₁, hmap₂, hcases⟩ :=
    exists_seq_join hs₁ hs₂ y
  refine ⟨sum, s, hs, hval, fun m v hm hv ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | rfl
  · rcases hcases m hmsum with ⟨hm₁, hfrom, _, hsub⟩ | ⟨j, hj, hfrom, _, hsub⟩
    · exact (hstep₁ m v hm₁ (hfrom v hv)).imp id fun ⟨p₁, p₂, a, b, hp₁, hp₂, hsa, hsb, hmk⟩ ↦
        ⟨p₁, p₂, a, b, hp₁, hp₂, hsub p₁ a hp₁ hsa, hsub p₂ b hp₂ hsb, hmk⟩
    · rcases hstep₂ j v hj (hfrom v hv) with hatom | ⟨p₁, p₂, a, b, hp₁, hp₂, hsa, hsb, hmk⟩
      · exact Or.inl hatom
      · obtain ⟨q₁, hq₁, hsq₁⟩ := hsub p₁ a hp₁ hsa
        obtain ⟨q₂, hq₂, hsq₂⟩ := hsub p₂ b hp₂ hsb
        exact Or.inr ⟨q₁, q₂, a, b, hq₁, hq₂, hsq₁, hsq₂, hmk⟩
  · obtain rfl : v = y := hs.unique_val hv hval
    exact Or.inr ⟨k₁, m₂, u, w, hk₁_sum, hm₂_sum, hmap₁ u hmem₁, hmap₂ w hmem₂, hy⟩

/-- `IsFormIn` is closed under coded disjunction `qDisjIn`. -/
theorem IsFormIn.qDisj {u w : M} (hu : IsFormIn M u) (hw : IsFormIn M w) :
    IsFormIn M (qDisjIn u w) := hu.of_makeFormIn hw (Or.inl rfl)

/-- `IsFormIn` is closed under coded negation `qNegIn`. -/
theorem IsFormIn.qNeg {u : M} (hu : IsFormIn M u) : IsFormIn M (qNegIn u) :=
  hu.of_makeFormIn hu (Or.inr (Or.inl rfl))

/-- `IsFormIn` is closed under coded existential quantification `qExIn` via `AbstFormIn`. -/
theorem IsFormIn.qEx {u u' : M} (hu : IsFormIn M u) (v : M)
    (hab : AbstFormIn M v HFStructure.zero u u') : IsFormIn M (qExIn u') :=
  hu.of_makeFormIn hu (Or.inr (Or.inr ⟨v, u', hab, rfl⟩))

/-- `qTruIn M` satisfies `IsFormIn`. -/
theorem IsFormIn.qTru : IsFormIn M (qTruIn M) := by
  rw [qTruIn_def]; exact IsFormIn.qEq isTermIn_zero isTermIn_zero

/-- `qFlsIn M` satisfies `IsFormIn`. -/
theorem IsFormIn.qFls : IsFormIn M (qFlsIn M) := by
  rw [qFlsIn_def]; exact IsFormIn.qTru.qNeg

/-- `IsFormIn` is closed under coded implication `qImpIn`. -/
theorem IsFormIn.qImp {u w : M} (hu : IsFormIn M u) (hw : IsFormIn M w) :
    IsFormIn M (qImpIn u w) := by
  rw [qImpIn_def]; exact hu.qNeg.qDisj hw

/-- `IsFormIn` is closed under coded conjunction `qConjIn`. -/
theorem IsFormIn.qConj {u w : M} (hu : IsFormIn M u) (hw : IsFormIn M w) :
    IsFormIn M (qConjIn u w) := by
  rw [qConjIn_def]; exact (hu.qNeg.qDisj hw.qNeg).qNeg

/-- `IsFormIn` is closed under coded biconditional `qIffIn`. -/
theorem IsFormIn.qIff {u w : M} (hu : IsFormIn M u) (hw : IsFormIn M w) :
    IsFormIn M (qIffIn u w) := by
  rw [qIffIn_def]; exact (hu.qImp hw).qConj (hw.qImp hu)

private lemma abstFormIn_singleton {v k x y : M} (hk : IsOrdIn M k)
    (h : (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v k t₁ t₁' ∧ AbstTermIn M v k t₂ t₂' ∧
          x = qMemIn t₁ t₂ ∧ y = qMemIn t₁' t₂') ∨
        (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v k t₁ t₁' ∧ AbstTermIn M v k t₂ t₂' ∧
          x = qEqIn t₁ t₂ ∧ y = qEqIn t₁' t₂')) :
    AbstFormIn M v k x y := by
  rw [abstFormIn_def]
  refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero (tuple3In k x y)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun _ hm ↦ ?_⟩
  obtain rfl := mem_succIn_zero_eq hm
  exact ⟨k, x, y, mem_singletonIn_iff.2 rfl, hk, h.elim Or.inl (Or.inr ∘ Or.inl)⟩

/-- `AbstFormIn` base case on coded membership `qMemIn`. -/
theorem AbstFormIn.qMem {v k t₁ t₁' t₂ t₂' : M} (hk : IsOrdIn M k)
    (h₁ : AbstTermIn M v k t₁ t₁') (h₂ : AbstTermIn M v k t₂ t₂') :
    AbstFormIn M v k (qMemIn t₁ t₂) (qMemIn t₁' t₂') :=
  abstFormIn_singleton hk (Or.inl ⟨t₁, t₂, t₁', t₂', h₁, h₂, rfl, rfl⟩)

/-- `AbstFormIn` base case on coded equality `qEqIn`. -/
theorem AbstFormIn.qEq {v k t₁ t₁' t₂ t₂' : M} (hk : IsOrdIn M k)
    (h₁ : AbstTermIn M v k t₁ t₁') (h₂ : AbstTermIn M v k t₂ t₂') :
    AbstFormIn M v k (qEqIn t₁ t₂) (qEqIn t₁' t₂') :=
  abstFormIn_singleton hk (Or.inr ⟨t₁, t₂, t₁', t₂', h₁, h₂, rfl, rfl⟩)

omit [IsHFModel M] in
private lemma abstFormStep_lift {v j u u' m₀ s₀ m s : M}
    (hsub : ∀ {p w : M}, HFStructure.mem p m₀ → HFStructure.mem (pairIn p w) s₀ →
      ∃ q : M, HFStructure.mem q m ∧ HFStructure.mem (pairIn q w) s)
    (hcase :
      (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
          u = qMemIn t₁ t₂ ∧ u' = qMemIn t₁' t₂') ∨
       (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
          u = qEqIn t₁ t₂ ∧ u' = qEqIn t₁' t₂') ∨
       (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m₀ ∧ HFStructure.mem m₂ m₀ ∧
          HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s₀ ∧
          HFStructure.mem (pairIn m₂ (tuple3In j u₂ u₂')) s₀ ∧
          u = qDisjIn u₁ u₂ ∧ u' = qDisjIn u₁' u₂') ∨
       (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m₀ ∧
          HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s₀ ∧
          u = qNegIn u₁ ∧ u' = qNegIn u₁') ∨
       (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m₀ ∧
          HFStructure.mem (pairIn m₁ (tuple3In (succIn j) u₁ u₁')) s₀ ∧
          u = qExIn u₁ ∧ u' = qExIn u₁')) :
    (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
        u = qMemIn t₁ t₂ ∧ u' = qMemIn t₁' t₂') ∨
     (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
        u = qEqIn t₁ t₂ ∧ u' = qEqIn t₁' t₂') ∨
     (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
        HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s ∧
        HFStructure.mem (pairIn m₂ (tuple3In j u₂ u₂')) s ∧
        u = qDisjIn u₁ u₂ ∧ u' = qDisjIn u₁' u₂') ∨
     (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
        HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s ∧
        u = qNegIn u₁ ∧ u' = qNegIn u₁') ∨
     (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
        HFStructure.mem (pairIn m₁ (tuple3In (succIn j) u₁ u₁')) s ∧
        u = qExIn u₁ ∧ u' = qExIn u₁') := by
  rcases hcase with h1 | h2 | ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hs₁, hs₂, rfl, rfl⟩ |
    ⟨p₁, a₁, a₁', hp₁, hs₁, rfl, rfl⟩ | ⟨p₁, a₁, a₁', hp₁, hs₁, rfl, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨q₁, hq₁, hsq₁⟩ := hsub hp₁ hs₁
    obtain ⟨q₂, hq₂, hsq₂⟩ := hsub hp₂ hs₂
    exact Or.inr (Or.inr (Or.inl ⟨q₁, q₂, a₁, a₂, a₁', a₂', hq₁, hq₂, hsq₁, hsq₂, rfl, rfl⟩))
  · obtain ⟨q₁, hq₁, hsq₁⟩ := hsub hp₁ hs₁
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q₁, a₁, a₁', hq₁, hsq₁, rfl, rfl⟩)))
  · obtain ⟨q₁, hq₁, hsq₁⟩ := hsub hp₁ hs₁
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, a₁, a₁', hq₁, hsq₁, rfl, rfl⟩)))

/-- `AbstFormIn` congruence rule under coded disjunction `qDisjIn`. -/
theorem AbstFormIn.qDisj {v k u₁ u₁' u₂ u₂' : M}
    (h₁ : AbstFormIn M v k u₁ u₁') (h₂ : AbstFormIn M v k u₂ u₂') :
    AbstFormIn M v k (qDisjIn u₁ u₂) (qDisjIn u₁' u₂') := by
  rw [abstFormIn_def] at h₁ h₂ ⊢
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  have hk_ord : IsOrdIn M k := by
    obtain ⟨j, a, a', hpa, hj, _⟩ := hstep₁ n₁ (mem_succIn_iff.2 (Or.inr rfl))
    obtain ⟨rfl, _, _⟩ := tuple3In_inj.1 (hs₁.unique_val hmem₁ hpa); exact hj
  obtain ⟨sum, s, m₂, hs, hn₁_sum, hm₂_sum, hval, hmap₁, hmap₂, hcases⟩ :=
    exists_seq_join hs₁ hs₂ (tuple3In k (qDisjIn u₁ u₂) (qDisjIn u₁' u₂'))
  refine ⟨sum, s, hs, hval, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | rfl
  · rcases hcases m hmsum with ⟨hm₁, _, hto, hsub⟩ | ⟨jj, hjj, _, hto, hsub⟩
    · obtain ⟨j, a, a', hpa, hj, hcase⟩ := hstep₁ m hm₁
      exact ⟨j, a, a', hto _ hpa, hj,
        abstFormStep_lift (fun {p w} hp hw ↦ ⟨p, hp, hsub p w hp hw⟩) hcase⟩
    · obtain ⟨j, a, a', hpa, hj, hcase⟩ := hstep₂ jj hjj
      exact ⟨j, a, a', hto _ hpa, hj, abstFormStep_lift (fun {p w} hp hw ↦ hsub p w hp hw) hcase⟩
  · exact ⟨k, qDisjIn u₁ u₂, qDisjIn u₁' u₂', hval, hk_ord,
      Or.inr (Or.inr (Or.inl ⟨n₁, m₂, u₁, u₂, u₁', u₂',
        hn₁_sum, hm₂_sum, hmap₁ _ hmem₁, hmap₂ _ hmem₂, rfl, rfl⟩))⟩

/-- `AbstFormIn` congruence rule under coded negation `qNegIn`. -/
theorem AbstFormIn.qNeg {v k u u' : M} (h : AbstFormIn M v k u u') :
    AbstFormIn M v k (qNegIn u) (qNegIn u') := by
  rw [abstFormIn_def] at h ⊢
  obtain ⟨n, s, hs, hmem, hstep⟩ := h
  have hk_ord : IsOrdIn M k := by
    obtain ⟨j, a, a', hpa, hj, _⟩ := hstep n (mem_succIn_iff.2 (Or.inr rfl))
    obtain ⟨rfl, _, _⟩ := tuple3In_inj.1 (hs.unique_val hmem hpa); exact hj
  refine ⟨succIn n, HFStructure.eats s (pairIn (succIn n) (tuple3In k (qNegIn u) (qNegIn u'))),
    hs.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmn | rfl
  · obtain ⟨j, a, a', hpa, hj, hcase⟩ := hstep m hmn
    exact ⟨j, a, a', mem_eats_of_mem _ hpa, hj,
      abstFormStep_lift (fun {p w} hp hw ↦ ⟨p, hp, mem_eats_of_mem _ hw⟩) hcase⟩
  · exact ⟨k, qNegIn u, qNegIn u', mem_eats_self _ _, hk_ord,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨n, u, u', mem_succIn_iff.2 (Or.inr rfl),
        mem_eats_of_mem _ hmem, rfl, rfl⟩)))⟩

/-- `AbstFormIn` congruence rule under coded existential quantification `qExIn`. -/
theorem AbstFormIn.qEx {v k u u' : M} (hk : IsOrdIn M k)
    (h : AbstFormIn M v (succIn k) u u') :
    AbstFormIn M v k (qExIn u) (qExIn u') := by
  rw [abstFormIn_def] at h ⊢
  obtain ⟨n, s, hs, hmem, hstep⟩ := h
  refine ⟨succIn n, HFStructure.eats s (pairIn (succIn n) (tuple3In k (qExIn u) (qExIn u'))),
    hs.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmn | rfl
  · obtain ⟨j, a, a', hpa, hj, hcase⟩ := hstep m hmn
    exact ⟨j, a, a', mem_eats_of_mem _ hpa, hj,
      abstFormStep_lift (fun {p w} hp hw ↦ ⟨p, hp, mem_eats_of_mem _ hw⟩) hcase⟩
  · exact ⟨k, qExIn u, qExIn u', mem_eats_self _ _, hk,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨n, u, u', mem_succIn_iff.2 (Or.inr rfl),
        mem_eats_of_mem _ hmem, rfl, rfl⟩)))⟩

/-- `IsFormIn` is closed under coded universal quantification `qAllIn` via `AbstFormIn`. -/
theorem IsFormIn.qAll {u u' : M} (hu : IsFormIn M u) (v : M)
    (hab : AbstFormIn M v HFStructure.zero u u') : IsFormIn M (qAllIn u') := by
  rw [qAllIn_def]; exact (hu.qNeg.qEx v hab.qNeg).qNeg

/-- The evaluated Gödel code `⌜A⌝` of every `A : HFFormula` satisfies `IsFormIn`. -/
theorem isFormIn_quotFm (e : HFName → M) (A : HFFormula) :
    IsFormIn M ((quotFm A).evalIn M e) := by
  induction A using HFFormula.induction_on_fresh ∅ with
  | hmem t₁ t₂ =>
    rw [quotFm_mem, evalIn_qMem]
    exact IsFormIn.qMem (isTermIn_quotTerm e t₁) (isTermIn_quotTerm e t₂)
  | heq t₁ t₂ =>
    rw [quotFm_eq, evalIn_qEq]
    exact IsFormIn.qEq (isTermIn_quotTerm e t₁) (isTermIn_quotTerm e t₂)
  | hdisj _ _ ihA ihB => rw [quotFm_disj, evalIn_qDisj]; exact ihA.qDisj ihB
  | hneg _ ihA => rw [quotFm_neg, evalIn_qNeg]; exact ihA.qNeg
  | hex i A _ ihA =>
    rw [quotFm_ex, evalIn_qEx]
    exact ihA.qEx ((quotTerm (.var i)).evalIn M e)
      (by simpa [quotFm_def, vquotFm_def] using abstFormIn_dbFormula e A.toDB i 0)

/-- In the standard model `HFSet`, `IsFormIn HFSet x` holds iff `x` is the Gödel code of some
`A : HFFormula`. -/
theorem isFormIn_hfSet_iff {x : HFSet} :
    IsFormIn HFSet x ↔ ∃ A : HFFormula, x = (quotFm A).evalIn HFSet defaultEnv := by
  refine ⟨fun hx ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ isFormIn_quotFm defaultEnv A⟩
  obtain ⟨k, s, hs, hmem, hstep⟩ := hx
  have hsd := (isSeqIn_def HFSet s (succIn k)).1 hs
  have htr : ∀ {a b : HFSet}, a ∈ succIn k → b ∈ a → b ∈ succIn k := fun ha hb ↦
    (subsetIn_def HFSet _ _).1 ((isTransIn_def HFSet _).1 ((isOrdIn_def HFSet _).1 hsd.1).1 _ ha)
      _ hb
  have hind : ∀ m : HFSet, m ∈ succIn k → ∀ y : HFSet, pairIn m y ∈ s →
      ∃ A : HFFormula, y = (quotFm A).evalIn HFSet defaultEnv := by
    intro m
    induction m using HFSet.mem_induction with
    | h m ih =>
    intro hm y hy
    rcases hstep m y hm hy with
      ⟨t₁, t₂, ht₁, ht₂, rfl | rfl⟩ | ⟨m₁, m₂, u, w, hm₁, hm₂, hu, hw, hmk⟩
    · obtain ⟨T₁, rfl⟩ := isTermIn_hfSet_iff.1 ht₁
      obtain ⟨T₂, rfl⟩ := isTermIn_hfSet_iff.1 ht₂
      exact ⟨.mem T₁ T₂, by simp [quotFm_mem, evalIn_qMem]⟩
    · obtain ⟨T₁, rfl⟩ := isTermIn_hfSet_iff.1 ht₁
      obtain ⟨T₂, rfl⟩ := isTermIn_hfSet_iff.1 ht₂
      exact ⟨.eq T₁ T₂, by simp [quotFm_eq, evalIn_qEq]⟩
    · obtain ⟨A, rfl⟩ := ih m₁ hm₁ (htr hm hm₁) u hu
      obtain ⟨B, rfl⟩ := ih m₂ hm₂ (htr hm hm₂) w hw
      rw [makeFormIn_def] at hmk
      rcases hmk with rfl | rfl | ⟨v, u', hab, rfl⟩
      · exact ⟨A.disj B, by simp [quotFm_disj, evalIn_qDisj]⟩
      · exact ⟨A.neg, by simp [quotFm_neg, evalIn_qNeg]⟩
      · by_cases hv : IsVarCodeIn HFSet v
        · rw [isVarCodeIn_def] at hv
          obtain ⟨j, hj, rfl⟩ := hv
          obtain ⟨n, rfl⟩ := HFSet.isOrd_iff_exists_ofNat.1 ((isOrdIn_hfSet j).1 hj)
          have hdb := abstFormIn_dbFormula defaultEnv A.toDB (.ofNat n) 0
          have hv_eq : succIn (HFSet.ofNat n) =
              (quotTerm (.var (HFName.ofNat n))).evalIn HFSet defaultEnv := by
            simp only [quotTerm_var, HFTerm.evalIn_ofNat, HFName.idx_ofNat, ofNatIn_succ,
              succIn_hfSet, ofNatIn_hfSet]
          rw [← hv_eq, ofNatIn_zero, ← vquotFm_def, ← quotFm_def] at hdb
          obtain rfl := hab.unique hdb
          exact ⟨.ex (.ofNat n) A, by simp [quotFm_ex, evalIn_qEx]⟩
        · have hnid := abstFormIn_not_isVarCodeIn defaultEnv hv A.toDB 0
          rw [ofNatIn_zero, ← vquotFm_def, ← quotFm_def] at hnid
          obtain rfl := hab.unique hnid
          let i := HFName.fresh A.supp
          have hfix := (abstFormIn_notMem_supp_iff defaultEnv i A).1 (HFName.fresh_notMem A.supp)
          have hdb := abstFormIn_dbFormula defaultEnv A.toDB i 0
          rw [← vquotFm_def, ← quotFm_def] at hdb
          have hq : (quotFm A).evalIn HFSet defaultEnv =
              (vquotDBFormula ∅ (A.toDB.abst i 0)).evalIn HFSet defaultEnv := hfix.unique hdb
          exact ⟨.ex i A, by simp [quotFm_ex, evalIn_qEx, hq]⟩
  exact hind k (by rw [← hfStructure_mem_hfSet]; exact mem_succIn_iff.2 (Or.inr rfl)) x hmem

private lemma hasTermAbst_of_abstTermIn {v₀ k₀ t t' : M}
    (ht : AbstTermIn M v₀ k₀ t t') (hk₀ : IsOrdIn M k₀) :
    ∀ v k : M, IsOrdIn M k → ∃ t'' : M, AbstTermIn M v k t' t'' := by
  rw [abstTermIn_def] at ht
  obtain ⟨n, s, hs, hmem, hstep⟩ := ht
  have hsd := (isSeqIn_def M s (succIn n)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn n) →
      HFStructure.mem b a → HFStructure.mem b (succIn n) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn n) →
      ∀ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s →
        ∀ v k : M, IsOrdIn M k → ∃ u'' : M, AbstTermIn M v k u' u'') := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn n else s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3) (.all (.ofNat 4)
      (.imp (.mem ((fv 0).pair ((fv 3).pair (fv 4))) (fv 2)) (.all (.ofNat 5) (.all (.ofNat 6)
        (.imp (isOrdForm (fv 6)) (.ex (.ofNat 7) (abstTermForm (fv 5) (fv 6) (fv 4) (fv 7))))))))),
      .ofNat 0, e, fun _ ↦ by simp [fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm u u' hu v k hk ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) t t' hmem
  obtain ⟨ua, ua', hpa, hcase⟩ := hstep m hm
  obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs.unique_val hu hpa)
  rcases hcase with ⟨_, h0⟩ | ⟨_, _, hbv⟩ | ⟨hva, _, heq_u⟩ | ⟨j, hj, _, hbv⟩ |
    ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, _, heq_eats⟩
  · rw [h0]; exact ⟨HFStructure.zero, AbstTermIn.zero v k⟩
  · rw [hbv]; exact ⟨qBVarIn k₀, AbstTermIn.qBVarIn v k hk₀⟩
  · rw [heq_u]
    by_cases hEq : u = v
    · subst hEq; exact ⟨qBVarIn k, AbstTermIn.var_eq hva k⟩
    · exact ⟨u, AbstTermIn.var_ne hva hEq k⟩
  · rw [hbv]; exact ⟨qBVarIn j, AbstTermIn.qBVarIn v k hj⟩
  · rw [heq_eats]
    obtain ⟨b₁, hb₁⟩ := ih p₁ hp₁ (hs_sub hm hp₁) a₁ a₁' hsp₁ v k hk
    obtain ⟨b₂, hb₂⟩ := ih p₂ hp₂ (hs_sub hm hp₂) a₂ a₂' hsp₂ v k hk
    exact ⟨qEatsIn b₁ b₂, hb₁.qEatsIn hb₂⟩

private lemma hasFormAbst_of_abstFormIn {v₀ k₀ x y : M}
    (hx : AbstFormIn M v₀ k₀ x y) :
    ∀ v k : M, IsOrdIn M k → ∃ y' : M, AbstFormIn M v k y y' := by
  rw [abstFormIn_def] at hx
  obtain ⟨n, s, hs, hmem, hstep⟩ := hx
  have hsd := (isSeqIn_def M s (succIn n)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn n) →
      HFStructure.mem b a → HFStructure.mem b (succIn n) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn n) →
      ∀ j u u' : M, HFStructure.mem (pairIn m (tuple3In j u u')) s →
        ∀ v k : M, IsOrdIn M k → ∃ u'' : M, AbstFormIn M v k u' u'') := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn n else s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3)
      (.all (.ofNat 4) (.all (.ofNat 5)
        (.imp (.mem ((fv 0).pair ((fv 3).tuple3 (fv 4) (fv 5))) (fv 2)) (.all (.ofNat 6)
          (.all (.ofNat 7) (.imp (isOrdForm (fv 7))
            (.ex (.ofNat 8) (abstFormForm (fv 6) (fv 7) (fv 5) (fv 8)))))))))),
      .ofNat 0, e, fun _ ↦ by simp [fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm j u u' hu v k hk ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) k₀ x y hmem
  obtain ⟨ja, ua, ua', hpa, hj, hcase⟩ := hstep m hm
  obtain ⟨rfl, rfl, rfl⟩ := tuple3In_inj.1 (hs.unique_val hu hpa)
  rcases hcase with
    ⟨t₁, t₂, t₁', t₂', ht₁, ht₂, _, rfl⟩ |
    ⟨t₁, t₂, t₁', t₂', ht₁, ht₂, _, rfl⟩ |
    ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, _, rfl⟩ |
    ⟨p₁, a₁, a₁', hp₁, hsp₁, _, rfl⟩ |
    ⟨p₁, a₁, a₁', hp₁, hsp₁, _, rfl⟩
  · obtain ⟨b₁, hb₁⟩ := hasTermAbst_of_abstTermIn ht₁ hj v k hk
    obtain ⟨b₂, hb₂⟩ := hasTermAbst_of_abstTermIn ht₂ hj v k hk
    exact ⟨qMemIn b₁ b₂, AbstFormIn.qMem hk hb₁ hb₂⟩
  · obtain ⟨b₁, hb₁⟩ := hasTermAbst_of_abstTermIn ht₁ hj v k hk
    obtain ⟨b₂, hb₂⟩ := hasTermAbst_of_abstTermIn ht₂ hj v k hk
    exact ⟨qEqIn b₁ b₂, AbstFormIn.qEq hk hb₁ hb₂⟩
  · obtain ⟨b₁, hb₁⟩ := ih p₁ hp₁ (hs_sub hm hp₁) j a₁ a₁' hsp₁ v k hk
    obtain ⟨b₂, hb₂⟩ := ih p₂ hp₂ (hs_sub hm hp₂) j a₂ a₂' hsp₂ v k hk
    exact ⟨qDisjIn b₁ b₂, hb₁.qDisj hb₂⟩
  · obtain ⟨b₁, hb₁⟩ := ih p₁ hp₁ (hs_sub hm hp₁) j a₁ a₁' hsp₁ v k hk
    exact ⟨qNegIn b₁, hb₁.qNeg⟩
  · obtain ⟨b₁, hb₁⟩ := ih p₁ hp₁ (hs_sub hm hp₁) (succIn j) a₁ a₁' hsp₁ v (succIn k) hk.succIn
    exact ⟨qExIn b₁, hb₁.qEx hk⟩

/-- Every well-formed formula code `x` (`IsFormIn M x`) has a de Bruijn abstraction under any
variable code `v` at any internal ordinal depth `k`. -/
theorem exists_abstFormIn_of_isFormIn {x : M} (hx : IsFormIn M x) (v k : M) (hk : IsOrdIn M k) :
    ∃ y : M, AbstFormIn M v k x y := by
  obtain ⟨k₀, s, hs, hmem, hstep⟩ := hx
  have hsd := (isSeqIn_def M s (succIn k₀)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn k₀) →
      HFStructure.mem b a → HFStructure.mem b (succIn k₀) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k₀) →
      ∀ u : M, HFStructure.mem (pairIn m u) s →
        ∀ v k : M, IsOrdIn M k → ∃ y : M, AbstFormIn M v k u y) := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k₀ else s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3)
      (.imp (.mem ((fv 0).pair (fv 3)) (fv 2)) (.all (.ofNat 4) (.all (.ofNat 5)
        (.imp (isOrdForm (fv 5)) (.ex (.ofNat 6) (abstFormForm (fv 4) (fv 5) (fv 3) (fv 6)))))))),
      .ofNat 0, e, fun _ ↦ by simp [fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm u hu v' k' hk' ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) x hmem v k hk
  rcases hstep m u hm hu with
    ⟨t₁, t₂, ht₁, ht₂, rfl | rfl⟩ | ⟨m₁, m₂, a, b, hm₁, hm₂, ha, hb, hmk⟩
  · obtain ⟨t₁', ht₁'⟩ := exists_abstTermIn_of_isTermIn ht₁ v' k'
    obtain ⟨t₂', ht₂'⟩ := exists_abstTermIn_of_isTermIn ht₂ v' k'
    exact ⟨qMemIn t₁' t₂', AbstFormIn.qMem hk' ht₁' ht₂'⟩
  · obtain ⟨t₁', ht₁'⟩ := exists_abstTermIn_of_isTermIn ht₁ v' k'
    obtain ⟨t₂', ht₂'⟩ := exists_abstTermIn_of_isTermIn ht₂ v' k'
    exact ⟨qEqIn t₁' t₂', AbstFormIn.qEq hk' ht₁' ht₂'⟩
  · rw [makeFormIn_def] at hmk
    rcases hmk with rfl | rfl | ⟨v₀, u', hab, rfl⟩
    · obtain ⟨a', ha'⟩ := ih m₁ hm₁ (hs_sub hm hm₁) a ha v' k' hk'
      obtain ⟨b', hb'⟩ := ih m₂ hm₂ (hs_sub hm hm₂) b hb v' k' hk'
      exact ⟨qDisjIn a' b', ha'.qDisj hb'⟩
    · obtain ⟨a', ha'⟩ := ih m₁ hm₁ (hs_sub hm hm₁) a ha v' k' hk'
      exact ⟨qNegIn a', ha'.qNeg⟩
    · obtain ⟨u'', hu''⟩ := hasFormAbst_of_abstFormIn hab v' (succIn k') hk'.succIn
      exact ⟨qExIn u'', hu''.qEx hk'⟩

end FormInModel

/-! ### Part 4: `IsSigma` Status of Syntactic Coding Formulas -/

private lemma isSigma_seqForm {extraAxiom : HFFormula} {t : HFTerm}
    {step : HFName → HFName → HFFormula}
    (hstep : ∀ vk vs : HFName, vk ∉ fixedBndSet → IsSigma extraAxiom (step vk vs)) :
    IsSigma extraAxiom (seqForm t step) := by
  let av := t.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hvk : vk ∉ fixedBndSet := fun h ↦ HFName.freshN_notMem av 1 (Finset.mem_union_right _ h)
  exact IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj
    ((isSigma_mem extraAxiom _ _).conj (hstep vk vs hvk))))

private lemma all2_of_fresh_zero {vk : HFName} (hvk : vk ∉ fixedBndSet) :
    HFName.ofNat 0 ∉ (HFTerm.var vk).succ.supp := by
  simp only [HFTerm.supp_succ, HFTerm.supp_var, Finset.mem_singleton]
  exact fun h ↦ hvk (h ▸ mem_fixedBndSet 0 (by omega))

private lemma all2_fresh3_fresh1 (av : Finset HFName) :
    HFName.freshN av 3 ∉ (HFTerm.var (HFName.freshN av 1)).succ.supp := by
  simp only [HFTerm.supp_succ, HFTerm.supp_var, Finset.mem_singleton]
  exact (HFName.freshN_injective av).ne (by decide)

/-- `abstTermForm tv tk tt tt'` is a $\Sigma$-formula. -/
theorem isSigma_abstTermForm (extraAxiom : HFFormula) (tv tk tt tt' : HFTerm) :
    IsSigma extraAxiom (abstTermForm tv tk tt tt') := by
  let av := tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp
  rw [abstTermForm_def]
  refine IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm _ _ _).conj
    ((isSigma_mem _ _ _).conj (IsSigma.all2 (all2_fresh3_fresh1 av) ?_))))
  repeat' first
    | exact isSigma_isVarCodeForm _ _ | exact isSigma_isOrdForm _ _
    | exact isSigma_mem _ _ _ | exact isSigma_neg_eq _ _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.disj ?_ ?_
    | refine IsSigma.ex2 _ _ ?_ | refine IsSigma.ex _ ?_

/-- `abstFormForm tv tk tx ty` is a $\Sigma$-formula. -/
theorem isSigma_abstFormForm (extraAxiom : HFFormula) (tv tk tx ty : HFTerm) :
    IsSigma extraAxiom (abstFormForm tv tk tx ty) := by
  let av := tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp
  rw [abstFormForm_def]
  refine IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm _ _ _).conj
    ((isSigma_mem _ _ _).conj (IsSigma.all2 (all2_fresh3_fresh1 av) ?_))))
  repeat' first
    | exact isSigma_abstTermForm _ _ _ _ _ | exact isSigma_isOrdForm _ _
    | exact isSigma_mem _ _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.disj ?_ ?_
    | refine IsSigma.ex2 _ _ ?_ | refine IsSigma.ex _ ?_

/-- `makeFormForm ty tu tw` is a $\Sigma$-formula. -/
theorem isSigma_makeFormForm (extraAxiom : HFFormula) (ty tu tw : HFTerm) :
    IsSigma extraAxiom (makeFormForm ty tu tw) := by
  rw [makeFormForm_def]
  exact (isSigma_eq _ _ _).disj ((isSigma_eq _ _ _).disj
    (IsSigma.ex _ (IsSigma.ex _ ((isSigma_abstFormForm _ _ _ _ _).conj (isSigma_eq _ _ _)))))

/-- `isTermForm t` is a $\Sigma$-formula. -/
theorem isSigma_isTermForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isTermForm t) := by
  refine isSigma_seqForm fun _ _ hvk ↦ IsSigma.all2 (all2_of_fresh_zero hvk) ?_
  repeat' first
    | exact isSigma_isVarCodeForm _ _ | exact isSigma_mem _ _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.disj ?_ ?_
    | refine IsSigma.ex2 _ _ ?_ | refine IsSigma.ex _ ?_

/-- `isFormForm t` is a $\Sigma$-formula. -/
theorem isSigma_isFormForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isFormForm t) := by
  refine isSigma_seqForm fun _ _ hvk ↦ IsSigma.all2 (all2_of_fresh_zero hvk) ?_
  repeat' first
    | exact isSigma_isTermForm _ _ | exact isSigma_makeFormForm _ _ _ _
    | exact isSigma_mem _ _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.disj ?_ ?_
    | refine IsSigma.ex2 _ _ ?_ | refine IsSigma.ex _ ?_

end Papers.arxiv_2104_14260
