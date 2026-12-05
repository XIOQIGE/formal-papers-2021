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

public import Papers.arxiv_2104_14260.QuotationRel
public import Papers.arxiv_2104_14260.ProofPredicate

/-!
# Coded $\Sigma$-Completeness (`eqn:star`), `vquotFm` Soundness, and Simultaneous Induction

Formalizes Paulson's Sections 6–7 (`logic-paper.tex` lines 572–576 and 698–750) under standard
Lean axioms:
1. Commutativity of internal ordinal addition (`OrdAddIn.comm`).
2. `IsConstTermIn` stability under `AbstTermIn` and `SubstTermIn`, well-formedness and coded
   abstraction/substitution for pseudo-coded formulas `vquotFm V A`, and model-universal
   pseudo-coding soundness (`PfIn.vquotFm_of_hfthm`).
3. Internal coded disjunction introduction (`PfIn.disj_inl`, `PfIn.disj_inr`) and the five
   coded set-theoretic equivalences (`PfIn.mem_zero_iff_fls`, `PfIn.mem_eats_iff_or_eq`,
   `PfIn.zero_subset_iff_tru`, `PfIn.eats_subset_iff_and`, `PfIn.eq_iff_subset_and_subset`).
4. Paulson's simultaneous `k₁ + k₂` ordinal induction on `QRSeqIn` traces proving `eqn_star_in`,
   `eqn_star_subset`, and `eqn_star_eq` (`logic-paper.tex` lines 700–737).
5. Bounded quantifier (`all2`) induction via definable ordinal induction on `QRSeqIn` length,
   structural `sigma_completeness_vquot` over `IsStrictSigma`, and the internal
   $\Sigma$-completeness theorem `sigma_completeness` (`⊢ α → Pf(⌜α⌝)` for every
   $\Sigma$-sentence `α`).

## Main declarations

* `Papers.arxiv_2104_14260.OrdAddIn.comm`: commutativity of internal ordinal addition.
* `Papers.arxiv_2104_14260.PfIn.vquotFm_of_hfthm`: soundness of `HFThm extraAxiom ∅` into
  `PfIn` on pseudo-coded formulas `vquotFm V A` with `IsConstTermIn` parameter values.
* `Papers.arxiv_2104_14260.PfIn.mem_zero_iff_fls`,
  `Papers.arxiv_2104_14260.PfIn.mem_eats_iff_or_eq`,
  `Papers.arxiv_2104_14260.PfIn.zero_subset_iff_tru`,
  `Papers.arxiv_2104_14260.PfIn.eats_subset_iff_and`,
  `Papers.arxiv_2104_14260.PfIn.eq_iff_subset_and_subset`:
  coded set-theoretic equivalences inside `PfIn`.
* `Papers.arxiv_2104_14260.eqn_star_in`, `Papers.arxiv_2104_14260.eqn_star_subset`,
  `Papers.arxiv_2104_14260.eqn_star_eq`,
  `Papers.arxiv_2104_14260.eqn_star_in_hfthm`,
  `Papers.arxiv_2104_14260.eqn_star_subset_hfthm`,
  `Papers.arxiv_2104_14260.eqn_star_eq_hfthm`,
  `Papers.arxiv_2104_14260.eqn_star_in_and_subset_hfthm`:
  internal completeness of `∈`, `⊆`, `=` on `QRIn` and exact `HFThm` turnstiles.
* `Papers.arxiv_2104_14260.sigma_completeness_vquot`,
  `Papers.arxiv_2104_14260.sigma_completeness`,
  `Papers.arxiv_2104_14260.sigma_completeness_imp`,
  `Papers.arxiv_2104_14260.sigma_completeness_tru`:
  Paulson's `eqn:star` internal $\Sigma$-completeness theorem.

## Source correspondence

* `logic-paper.tex`:
  - Section 6 (``, lines 572–576 `eqn:star`, 597–624, 655–665):
    `PfIn.vquotFm_of_hfthm`, `sigma_completeness`.
  - Section 7 (``, lines 698–750, `eqn:star-in`, `eqn:star-eq`):
    coded set equivalences, `k₁ + k₂` induction (`eqn_star_in`, `eqn_star_subset`, `eqn_star_eq`,
    and `HFThm` forms `eqn_star_*_hfthm`), and the bounded quantifier `all2` step of
    `sigma_completeness_vquot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Commutativity of Internal Ordinal Addition (`OrdAddIn.comm`) -/

section OrdAddComm

variable {M : Type*} [HFStructure M] [IsHFModel M]

private abbrev fv (n : ℕ) : HFTerm := .var (HFName.ofNat n)

/-- Left zero law for internal ordinal addition: `0 + b = b`. -/
theorem zero_ordAddIn {b : M} (hb : IsOrdIn M b) : OrdAddIn M HFStructure.zero b b := by
  have hdef : IsDefinablePred M (fun x ↦ OrdAddIn M HFStructure.zero x x) :=
    (isDefinablePred_def M _).2
      ⟨ordAddForm .zero (fv 0) (fv 0), .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by
        simp [fv]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun x hx ih ↦ ?_) hb
  rcases hx.eq_zero_or_exists_succIn with rfl | ⟨j, _, rfl⟩
  · exact ordAddIn_zero isOrdIn_zero
  · exact (ih j (mem_succIn_iff.2 (Or.inr rfl))).succ_right

/-- Left successor law for internal ordinal addition: `succIn a + b = succIn (a + b)`. -/
theorem succ_ordAddIn {a b s : M} (h : OrdAddIn M a b s) :
    OrdAddIn M (succIn a) b (succIn s) := by
  have hdef : IsDefinablePred M
      (fun x ↦ ∀ t : M, OrdAddIn M a x t → OrdAddIn M (succIn a) x (succIn t)) :=
    (isDefinablePred_def M _).2
      ⟨.all (.ofNat 2) (.imp (ordAddForm (fv 1) (fv 0) (fv 2))
        (ordAddForm (fv 1).succ (fv 0) (fv 2).succ)),
      .ofNat 0, fun _ ↦ a, fun _ ↦ by
        simp [fv, succIn_def]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun x hx ih t ht ↦ ?_)
    h.isOrdIn_right s h
  rcases hx.eq_zero_or_exists_succIn with rfl | ⟨j, hj, rfl⟩
  · obtain rfl : t = a := ht.unique (ordAddIn_zero h.isOrdIn_left)
    exact ordAddIn_zero h.isOrdIn_left.succIn
  · obtain ⟨sj, hsj⟩ := exists_ordAddIn h.isOrdIn_left hj
    obtain rfl : t = succIn sj := ht.unique hsj.succ_right
    exact (ih j (mem_succIn_iff.2 (Or.inr rfl)) sj hsj).succ_right

/-- Commutativity of internal ordinal addition: `a + b = s → b + a = s`. -/
theorem OrdAddIn.comm {a b s : M} (h : OrdAddIn M a b s) : OrdAddIn M b a s := by
  have hdef : IsDefinablePred M (fun x ↦ ∀ y t : M, OrdAddIn M x y t → OrdAddIn M y x t) :=
    (isDefinablePred_def M _).2
      ⟨.all (.ofNat 1) (.all (.ofNat 2) (.imp (ordAddForm (fv 0) (fv 1) (fv 2))
        (ordAddForm (fv 1) (fv 0) (fv 2)))),
      .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp [fv]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun x hx ih y t ht ↦ ?_)
    h.isOrdIn_left b s h
  rcases hx.eq_zero_or_exists_succIn with rfl | ⟨j, hj, rfl⟩
  · obtain rfl : t = y := ht.unique (zero_ordAddIn ht.isOrdIn_right)
    exact ordAddIn_zero ht.isOrdIn_right
  · obtain ⟨sj, hsj⟩ := exists_ordAddIn hj ht.isOrdIn_right
    obtain rfl : t = succIn sj := ht.unique (succ_ordAddIn hsj)
    exact (ih j (mem_succIn_iff.2 (Or.inr rfl)) y sj hsj).succ_right

end OrdAddComm

/-! ### Part 2: `IsConstTermIn` Stability, `vquotFm` Coding, and `PfIn.vquotFm_of_hfthm` -/

section PseudoCodingSoundness

variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- The zero code `0` is a constant-term code. -/
theorem isConstTermIn_zero : IsConstTermIn M HFStructure.zero := by
  simpa using isConstTermIn_quotTerm (M := M) (fun _ ↦ HFStructure.zero) (t := .zero) (by simp)

/-- Every constant-term code `t` is the quotation output `QRIn M x t` of some `x : M`. -/
theorem exists_qrIn_of_isConstTermIn {t : M} (ht : IsConstTermIn M t) :
    ∃ x : M, QRIn M x t := by
  rw [isConstTermIn_def] at ht
  obtain ⟨k, sc, hsc, hmemc, hstepc⟩ := ht
  have hscd := (isSeqIn_def M sc (succIn k)).1 hsc
  have hdef : IsDefinablePred M (fun b ↦ subsetIn M b (succIn k) →
      ∃ s' : M, IsSeqIn M s' b ∧
        (∀ m u : M, HFStructure.mem m b → HFStructure.mem (pairIn m u) sc →
          ∃ x : M, HFStructure.mem (pairIn m (pairIn x u)) s') ∧
        (∀ m : M, HFStructure.mem m b → ∃ x u' : M,
          HFStructure.mem (pairIn m (pairIn x u')) s' ∧
            ((x = HFStructure.zero ∧ u' = HFStructure.zero) ∨
             ∃ m₁ m₂ x₁ x₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
               HFStructure.mem (pairIn m₁ (pairIn x₁ u₁')) s' ∧
               HFStructure.mem (pairIn m₂ (pairIn x₂ u₂')) s' ∧
               x = HFStructure.eats x₁ x₂ ∧ u' = qEatsIn u₁' u₂'))) := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else sc
    refine (isDefinablePred_def M _).2
      ⟨.imp (.subset (fv 0) (fv 1)) (.ex (.ofNat 3) (.conj (isSeqForm (fv 3) (fv 0))
        (.conj
          (.all2 (.ofNat 4) (fv 0) (.all (.ofNat 5)
            (.imp (.mem ((fv 4).pair (fv 5)) (fv 2))
              (.ex (.ofNat 6) (.mem ((fv 4).pair ((fv 6).pair (fv 5))) (fv 3))))))
          (.all2 (.ofNat 4) (fv 0) (.ex (.ofNat 6) (.ex (.ofNat 7)
            (.conj (.mem ((fv 4).pair ((fv 6).pair (fv 7))) (fv 3))
              (.disj (.conj (.eq (fv 6) .zero) (.eq (fv 7) .zero))
                (.ex2 (.ofNat 8) (fv 4) (.ex2 (.ofNat 9) (fv 4)
                  (.ex (.ofNat 10) (.ex (.ofNat 11) (.ex (.ofNat 12) (.ex (.ofNat 13)
                    (.conj (.mem ((fv 8).pair ((fv 10).pair (fv 12))) (fv 3))
                      (.conj (.mem ((fv 9).pair ((fv 11).pair (fv 13))) (fv 3))
                        (.conj (.eq (fv 6) ((fv 10).eats (fv 11)))
                          (.eq (fv 7) (qEats (fv 12) (fv 13)))))))))))))))))))),
      .ofNat 0, e, fun _ ↦ by
        simp only [HFFormula.evalIn_imp, HFFormula.evalIn_subset, ← subsetIn_def,
          HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm,
          HFFormula.evalIn_all2, HFFormula.evalIn_all, HFFormula.evalIn_mem,
          HFTerm.evalIn_pair, HFTerm.evalIn_var, Function.update_apply, HFName.ofNat_inj,
          Nat.reduceEqDiff, ↓reduceIte, fv, e, HFName.idx_ofNat]
        refine imp_congr_right fun _ ↦ exists_congr fun s' ↦ and_congr_right fun _ ↦
          and_congr
            ⟨fun h m u hm hu ↦ h m hm u hu, fun h m hm u hu ↦ h m u hm hu⟩ ?_
        refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
          exists_congr fun x ↦ exists_congr fun u' ↦ ?_
        simp only [HFFormula.evalIn_conj, HFFormula.evalIn_disj,
          HFFormula.evalIn_eq, HFTerm.evalIn_zero, HFTerm.evalIn_var,
          Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]
        refine and_congr_right fun _ ↦ or_congr_right ?_
        simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
          HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_eats,
          evalIn_qEats, HFTerm.evalIn_var, Function.update_apply, HFName.ofNat_inj,
          Nat.reduceEqDiff, ↓reduceIte]
        exact ⟨fun ⟨m₁, m₂, x₁, x₂, u₁', u₂', hm₁, hm₂, h⟩ ↦
            ⟨m₁, hm₁, m₂, hm₂, x₁, x₂, u₁', u₂', h⟩,
          fun ⟨m₁, hm₁, m₂, hm₂, x₁, x₂, u₁', u₂', h⟩ ↦
            ⟨m₁, m₂, x₁, x₂, u₁', u₂', hm₁, hm₂, h⟩⟩⟩
  obtain ⟨s', hs', hmap, hstep'⟩ := IsOrdIn.strong_induction_of_definable hdef
    (fun b hb ih hb_sub ↦ by
      rcases hb.eq_zero_or_exists_succIn with rfl | ⟨m, _, rfl⟩
      · exact ⟨HFStructure.zero, isSeqIn_zero,
          fun q _ hqm _ ↦ False.elim (not_mem_zero q hqm),
          fun q hqm ↦ False.elim (not_mem_zero q hqm)⟩
      · have hm_sub : subsetIn M m (succIn k) :=
          subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1
            (subsetIn_refl _)
        have hm_mem : HFStructure.mem m (succIn k) :=
          ((subsetIn_def M _ _).1 hb_sub) m (mem_succIn_iff.2 (Or.inr rfl))
        obtain ⟨sm, hsm, hmapm, hstepm⟩ := ih m (mem_succIn_iff.2 (Or.inr rfl)) hm_sub
        obtain ⟨um, hum⟩ := hscd.2.2.1 m hm_mem
        rcases hstepc m um hm_mem hum with
          rfl | ⟨m₁, m₂, u₁', u₂', hm₁m, hm₂m, hpu₁, hpu₂, rfl⟩
        · refine ⟨HFStructure.eats sm (pairIn m (pairIn HFStructure.zero HFStructure.zero)),
            hsm.snoc _, fun q v hq hqv ↦ ?_, fun q hq ↦ ?_⟩
          · rcases mem_succIn_iff.1 hq with hqm | rfl
            · obtain ⟨x, hx⟩ := hmapm q v hqm hqv
              exact ⟨x, mem_eats_of_mem _ hx⟩
            · obtain rfl : v = HFStructure.zero := hsc.unique_val hqv hum
              exact ⟨HFStructure.zero, mem_eats_self _ _⟩
          · rcases mem_succIn_iff.1 hq with hqm | rfl
            · obtain ⟨x, u', hpu, hcase⟩ := hstepm q hqm
              refine ⟨x, u', mem_eats_of_mem _ hpu, hcase.imp id fun
                ⟨p₁, p₂, x₁, x₂, u₁, u₂, hp₁, hp₂, hsp₁, hsp₂, heq₁, heq₂⟩ ↦
                  ⟨p₁, p₂, x₁, x₂, u₁, u₂, hp₁, hp₂,
                    mem_eats_of_mem _ hsp₁, mem_eats_of_mem _ hsp₂, heq₁, heq₂⟩⟩
            · exact ⟨HFStructure.zero, HFStructure.zero, mem_eats_self _ _, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨x₁, hx₁⟩ := hmapm m₁ u₁' hm₁m hpu₁
          obtain ⟨x₂, hx₂⟩ := hmapm m₂ u₂' hm₂m hpu₂
          refine ⟨HFStructure.eats sm
              (pairIn m (pairIn (HFStructure.eats x₁ x₂) (qEatsIn u₁' u₂'))),
            hsm.snoc _, fun q v hq hqv ↦ ?_, fun q hq ↦ ?_⟩
          · rcases mem_succIn_iff.1 hq with hqm | rfl
            · obtain ⟨x, hx⟩ := hmapm q v hqm hqv
              exact ⟨x, mem_eats_of_mem _ hx⟩
            · obtain rfl : v = qEatsIn u₁' u₂' := hsc.unique_val hqv hum
              exact ⟨HFStructure.eats x₁ x₂, mem_eats_self _ _⟩
          · rcases mem_succIn_iff.1 hq with hqm | rfl
            · obtain ⟨x, u', hpu, hcase⟩ := hstepm q hqm
              refine ⟨x, u', mem_eats_of_mem _ hpu, hcase.imp id fun
                ⟨p₁, p₂, y₁, y₂, v₁, v₂, hp₁, hp₂, hsp₁, hsp₂, heq₁, heq₂⟩ ↦
                  ⟨p₁, p₂, y₁, y₂, v₁, v₂, hp₁, hp₂,
                    mem_eats_of_mem _ hsp₁, mem_eats_of_mem _ hsp₂, heq₁, heq₂⟩⟩
            · exact ⟨HFStructure.eats x₁ x₂, qEatsIn u₁' u₂', mem_eats_self _ _,
                Or.inr ⟨m₁, m₂, x₁, x₂, u₁', u₂', hm₁m, hm₂m,
                  mem_eats_of_mem _ hx₁, mem_eats_of_mem _ hx₂, rfl, rfl⟩⟩)
    hscd.1 (subsetIn_refl _)
  obtain ⟨x, hx⟩ := hmap k t (mem_succIn_iff.2 (Or.inr rfl)) hmemc
  exact ⟨x, (qrIn_def M x t).2 ⟨k, (qrSeqIn_def M k x t).2 ⟨s', hs', hx, hstep'⟩⟩⟩

/-- `IsConstTermIn` is closed under `qEatsIn`. -/
theorem IsConstTermIn.qEatsIn {t₁ t₂ : M} (h₁ : IsConstTermIn M t₁) (h₂ : IsConstTermIn M t₂) :
    IsConstTermIn M (Papers.arxiv_2104_14260.qEatsIn t₁ t₂) := by
  obtain ⟨x₁, hx₁⟩ := exists_qrIn_of_isConstTermIn h₁
  obtain ⟨x₂, hx₂⟩ := exists_qrIn_of_isConstTermIn h₂
  exact (hx₁.eats hx₂).isConstTermIn

private lemma isConstTermIn_double_seq {k sc : M} (hsc : IsSeqIn M sc (succIn k)) :
    ∃ s' : M, IsSeqIn M s' (succIn k) ∧
      ∀ m : M, HFStructure.mem m (succIn k) → ∀ u : M, HFStructure.mem (pairIn m u) sc →
        HFStructure.mem (pairIn m (pairIn u u)) s' := by
  have hscd := (isSeqIn_def M sc (succIn k)).1 hsc
  have hdef : IsDefinablePred M (fun b ↦ subsetIn M b (succIn k) →
      ∃ s' : M, IsSeqIn M s' b ∧
        ∀ m : M, HFStructure.mem m b → ∀ u : M, HFStructure.mem (pairIn m u) sc →
          HFStructure.mem (pairIn m (pairIn u u)) s') := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else sc
    refine (isDefinablePred_def M _).2 ⟨.imp (.subset (fv 0) (fv 1)) (.ex (.ofNat 3)
      (.conj (isSeqForm (fv 3) (fv 0)) (.all2 (.ofNat 4) (fv 0) (.all (.ofNat 5)
        (.imp (.mem ((fv 4).pair (fv 5)) (fv 2))
          (.mem ((fv 4).pair ((fv 5).pair (fv 5))) (fv 3))))))),
      .ofNat 0, e, fun _ ↦ by
        simp [subsetIn_def, HFFormula.evalIn_imp, HFFormula.evalIn_subset,
          HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm,
          HFFormula.evalIn_all2, HFFormula.evalIn_all, HFFormula.evalIn_mem,
          HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih hb_sub ↦ ?_)
    hscd.1 (subsetIn_refl _)
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨m, _, rfl⟩
  · exact ⟨HFStructure.zero, isSeqIn_zero, fun p hp _ _ ↦ False.elim (not_mem_zero p hp)⟩
  · have hm_sub : subsetIn M m (succIn k) :=
      subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1 (subsetIn_refl _)
    have hm_mem : HFStructure.mem m (succIn k) :=
      ((subsetIn_def M _ _).1 hb_sub) m (mem_succIn_iff.2 (Or.inr rfl))
    obtain ⟨sm, hsm, hstepm⟩ := ih m (mem_succIn_iff.2 (Or.inr rfl)) hm_sub
    obtain ⟨um, hum⟩ := hscd.2.2.1 m hm_mem
    refine ⟨HFStructure.eats sm (pairIn m (pairIn um um)), hsm.snoc _, fun q hq v hqv ↦ ?_⟩
    rcases mem_succIn_iff.1 hq with hqm | rfl
    · exact mem_eats_of_mem _ (hstepm q hqm v hqv)
    · obtain rfl : v = um := hsc.unique_val hqv hum
      exact mem_eats_self _ _

/-- Any constant-term code `t` is fixed by `AbstTermIn M v k`. -/
theorem AbstTermIn.of_isConstTermIn (v k : M) {t : M} (ht : IsConstTermIn M t) :
    AbstTermIn M v k t t := by
  rw [isConstTermIn_def] at ht
  obtain ⟨n, sc, hsc, hmemc, hstepc⟩ := ht
  have hscd := (isSeqIn_def M sc (succIn n)).1 hsc
  have hsc_sub : ∀ {a b : M}, HFStructure.mem a (succIn n) →
      HFStructure.mem b a → HFStructure.mem b (succIn n) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hscd.1).1 _ ha) _ hb
  obtain ⟨s', hs', hs'_mem⟩ := isConstTermIn_double_seq hsc
  rw [abstTermIn_def]
  refine ⟨n, s', hs', hs'_mem n (mem_succIn_iff.2 (Or.inr rfl)) t hmemc, fun m hm ↦ ?_⟩
  obtain ⟨u, hu⟩ := hscd.2.2.1 m hm
  refine ⟨u, u, hs'_mem m hm u hu, ?_⟩
  rcases hstepc m u hm hu with rfl | ⟨m₁, m₂, u₁, u₂, hm₁m, hm₂m, hu₁, hu₂, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m₁, m₂, u₁, u₂, u₁, u₂, hm₁m, hm₂m,
      hs'_mem m₁ (hsc_sub hm hm₁m) u₁ hu₁, hs'_mem m₂ (hsc_sub hm hm₂m) u₂ hu₂, rfl, rfl⟩)))

/-- Any constant-term code `t` is fixed by `SubstTermIn M v x`. -/
theorem SubstTermIn.of_isConstTermIn (v x : M) {t : M} (ht : IsConstTermIn M t) :
    SubstTermIn M v x t t := by
  rw [isConstTermIn_def] at ht
  obtain ⟨n, sc, hsc, hmemc, hstepc⟩ := ht
  have hscd := (isSeqIn_def M sc (succIn n)).1 hsc
  have hsc_sub : ∀ {a b : M}, HFStructure.mem a (succIn n) →
      HFStructure.mem b a → HFStructure.mem b (succIn n) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hscd.1).1 _ ha) _ hb
  obtain ⟨s', hs', hs'_mem⟩ := isConstTermIn_double_seq hsc
  rw [substTermIn_def]
  refine ⟨n, s', hs', hs'_mem n (mem_succIn_iff.2 (Or.inr rfl)) t hmemc, fun m hm ↦ ?_⟩
  obtain ⟨u, hu⟩ := hscd.2.2.1 m hm
  refine ⟨u, u, hs'_mem m hm u hu, ?_⟩
  rcases hstepc m u hm hu with rfl | ⟨m₁, m₂, u₁, u₂, hm₁m, hm₂m, hu₁, hu₂, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m₁, m₂, u₁, u₂, u₁, u₂, hm₁m, hm₂m,
      hs'_mem m₁ (hsc_sub hm hm₁m) u₁ hu₁, hs'_mem m₂ (hsc_sub hm hm₂m) u₂ hu₂, rfl, rfl⟩)))

/-- Evaluating `vquotDBTerm V dt` with `IsConstTermIn` values in `V` yields an `IsTermIn` code
for any locally closed `dt`. -/
theorem isTermIn_vquotDBTerm_of_isConstTermIn (e : HFName → M) {V : Finset HFName}
    (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) {dt : DBTerm} (hlc : dt.lcAt 0) :
    IsTermIn M ((vquotDBTerm V dt).evalIn M e) := by
  induction dt with
  | zero => simp [isTermIn_zero]
  | bvar k => exact absurd hlc (Nat.not_lt_zero k)
  | fvar j =>
    rw [vquotDBTerm_fvar]
    by_cases hj : j ∈ V
    · simp only [hj, ↓reduceIte, HFTerm.evalIn_var]
      exact (hconst j hj).isTermIn
    · simp only [hj, ↓reduceIte]
      rw [HFTerm.evalIn_ofNat]
      exact (isVarCodeIn_ofNatIn_succ (M := M) j.idx).isTermIn
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [vquotDBTerm_eats, evalIn_qEats]
    exact (ih₁ hlc.1).qEatsIn (ih₂ hlc.2)

/-- Coded abstraction `AbstTermIn` agrees with `DBTerm.abst` on `vquotDBTerm V dt` when `i ∉ V`
and `V` evaluates to `IsConstTermIn` codes. -/
theorem abstTermIn_vquotDBTerm_of_isConstTermIn (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) (dt : DBTerm) (d : ℕ) :
    AbstTermIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M d)
      ((vquotDBTerm V dt).evalIn M e) ((vquotDBTerm V (dt.abst i d)).evalIn M e) := by
  induction dt with
  | zero => simpa using AbstTermIn.zero ((quotTerm (.var i)).evalIn M e) (ofNatIn M d)
  | bvar k =>
    simpa [evalIn_qBVar] using
      AbstTermIn.qBVarIn ((quotTerm (.var i)).evalIn M e) (ofNatIn M d) (isOrdIn_ofNatIn k)
  | fvar j =>
    by_cases hij : i = j
    · subst hij
      have h_eq : (DBTerm.fvar i).abst i d = .bvar d := by
        change (if i = i then DBTerm.bvar d else .fvar i) = _
        simp
      rw [h_eq, vquotDBTerm_fvar, vquotDBTerm_bvar, evalIn_qBVar, quotTerm_var]
      simp only [hi, ↓reduceIte]
      rw [HFTerm.evalIn_ofNat, HFTerm.evalIn_ofNat, ofNatIn_succ]
      have hvc := isVarCodeIn_evalIn_quotTerm_var e i
      rw [quotTerm_var, HFTerm.evalIn_ofNat, ofNatIn_succ] at hvc
      exact AbstTermIn.var_eq hvc (ofNatIn M d)
    · have h_ne : (DBTerm.fvar j).abst i d = .fvar j := by
        change (if i = j then DBTerm.bvar d else .fvar j) = _
        simp [hij]
      rw [h_ne, vquotDBTerm_fvar]
      by_cases hjV : j ∈ V
      · simp only [hjV, ↓reduceIte, HFTerm.evalIn_var]
        exact AbstTermIn.of_isConstTermIn _ _ (hconst j hjV)
      · simp only [hjV, ↓reduceIte]
        have hvc : IsVarCodeIn M ((HFTerm.ofNat (j.idx + 1)).evalIn M e) := by
          rw [HFTerm.evalIn_ofNat]
          exact isVarCodeIn_ofNatIn_succ (M := M) j.idx
        have hne : (HFTerm.ofNat (j.idx + 1)).evalIn M e ≠ (quotTerm (.var i)).evalIn M e := by
          simp only [HFTerm.evalIn_ofNat, quotTerm_var, ne_eq, ofNatIn_inj,
            Nat.add_right_cancel_iff]
          exact fun h ↦ hij (HFName.ext h.symm)
        exact AbstTermIn.var_ne hvc hne (ofNatIn M d)
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [show (DBTerm.eats t₁ t₂).abst i d = .eats (t₁.abst i d) (t₂.abst i d) from rfl,
      vquotDBTerm_eats, vquotDBTerm_eats, evalIn_qEats, evalIn_qEats]
    exact ih₁.qEatsIn ih₂

/-- Coded abstraction `AbstFormIn` agrees with `DBFormula.abst` on `vquotDBFormula V φ` when
`i ∉ V` and `V` evaluates to `IsConstTermIn` codes. -/
theorem abstFormIn_vquotDBFormula_of_isConstTermIn (e : HFName → M) {V : Finset HFName}
    {i : HFName} (hi : i ∉ V) (hconst : ∀ j ∈ V, IsConstTermIn M (e j))
    (φ : DBFormula) (d : ℕ) :
    AbstFormIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M d)
      ((vquotDBFormula V φ).evalIn M e) ((vquotDBFormula V (φ.abst i d)).evalIn M e) := by
  induction φ generalizing d with
  | mem t₁ t₂ =>
    rw [show (DBFormula.mem t₁ t₂).abst i d = .mem (t₁.abst i d) (t₂.abst i d) from rfl,
      vquotDBFormula_mem, vquotDBFormula_mem, evalIn_qMem, evalIn_qMem]
    exact AbstFormIn.qMem (isOrdIn_ofNatIn d)
      (abstTermIn_vquotDBTerm_of_isConstTermIn e hi hconst t₁ d)
      (abstTermIn_vquotDBTerm_of_isConstTermIn e hi hconst t₂ d)
  | eq t₁ t₂ =>
    rw [show (DBFormula.eq t₁ t₂).abst i d = .eq (t₁.abst i d) (t₂.abst i d) from rfl,
      vquotDBFormula_eq, vquotDBFormula_eq, evalIn_qEq, evalIn_qEq]
    exact AbstFormIn.qEq (isOrdIn_ofNatIn d)
      (abstTermIn_vquotDBTerm_of_isConstTermIn e hi hconst t₁ d)
      (abstTermIn_vquotDBTerm_of_isConstTermIn e hi hconst t₂ d)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    rw [show (DBFormula.disj φ₁ φ₂).abst i d = .disj (φ₁.abst i d) (φ₂.abst i d) from rfl,
      vquotDBFormula_disj, vquotDBFormula_disj, evalIn_qDisj, evalIn_qDisj]
    exact (ih₁ d).qDisj (ih₂ d)
  | neg φ₁ ih =>
    rw [show (DBFormula.neg φ₁).abst i d = .neg (φ₁.abst i d) from rfl,
      vquotDBFormula_neg, vquotDBFormula_neg, evalIn_qNeg, evalIn_qNeg]
    exact (ih d).qNeg
  | ex φ₁ ih =>
    rw [show (DBFormula.ex φ₁).abst i d = .ex (φ₁.abst i (d + 1)) from rfl,
      vquotDBFormula_ex, vquotDBFormula_ex, evalIn_qEx, evalIn_qEx]
    exact AbstFormIn.qEx (isOrdIn_ofNatIn d) (by simpa [ofNatIn_succ] using ih (d + 1))

/-- Every pseudo-coded formula `vquotFm V A` with `IsConstTermIn` values in `V` satisfies
`IsFormIn`. -/
theorem isFormIn_vquotFm_of_isConstTermIn (e : HFName → M) {V : Finset HFName}
    (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) (A : HFFormula) :
    IsFormIn M ((vquotFm V A).evalIn M e) := by
  induction A using HFFormula.induction_on_fresh V with
  | hmem t₁ t₂ =>
    rw [vquotFm_mem, vquotTerm_def, vquotTerm_def, evalIn_qMem]
    exact IsFormIn.qMem
      (isTermIn_vquotDBTerm_of_isConstTermIn e hconst (DBTerm.ofHFTerm_lcAt 0 t₁))
      (isTermIn_vquotDBTerm_of_isConstTermIn e hconst (DBTerm.ofHFTerm_lcAt 0 t₂))
  | heq t₁ t₂ =>
    rw [vquotFm_eq, vquotTerm_def, vquotTerm_def, evalIn_qEq]
    exact IsFormIn.qEq
      (isTermIn_vquotDBTerm_of_isConstTermIn e hconst (DBTerm.ofHFTerm_lcAt 0 t₁))
      (isTermIn_vquotDBTerm_of_isConstTermIn e hconst (DBTerm.ofHFTerm_lcAt 0 t₂))
  | hdisj _ _ ihA ihB =>
    rw [vquotFm_disj, evalIn_qDisj]
    exact ihA.qDisj ihB
  | hneg _ ihA =>
    rw [vquotFm_neg, evalIn_qNeg]
    exact ihA.qNeg
  | hex i A hi ihA =>
    rw [vquotFm_def, HFFormula.toDB_ex, vquotDBFormula_ex, evalIn_qEx]
    refine ihA.qEx ((quotTerm (.var i)).evalIn M e) ?_
    simpa [vquotFm_def] using abstFormIn_vquotDBFormula_of_isConstTermIn e hi hconst A.toDB 0

/-- Coded term substitution of `e i` for `⌜i⌝` turns `vquotDBTerm V dt` into
`vquotDBTerm (insert i V) dt` when `i ∉ V` and `V` evaluates to `IsConstTermIn` codes. -/
theorem substTermIn_vquotDBTerm_insert (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) (dt : DBTerm) :
    SubstTermIn M ((quotTerm (.var i)).evalIn M e) (e i)
      ((vquotDBTerm V dt).evalIn M e) ((vquotDBTerm (insert i V) dt).evalIn M e) := by
  induction dt with
  | zero => simpa using SubstTermIn.zero ((quotTerm (.var i)).evalIn M e) (e i)
  | bvar k =>
    simpa [evalIn_qBVar] using
      SubstTermIn.qBVar ((quotTerm (.var i)).evalIn M e) (e i) (isOrdIn_ofNatIn k)
  | fvar j =>
    by_cases hij : i = j
    · subst hij
      rw [vquotDBTerm_fvar, vquotDBTerm_fvar, quotTerm_var]
      simp only [hi, ↓reduceIte, Finset.mem_insert_self, HFTerm.evalIn_var]
      rw [HFTerm.evalIn_ofNat, ofNatIn_succ]
      have hvc := isVarCodeIn_evalIn_quotTerm_var e i
      rw [quotTerm_var, HFTerm.evalIn_ofNat, ofNatIn_succ] at hvc
      exact SubstTermIn.var_eq hvc (e i)
    · rw [vquotDBTerm_fvar, vquotDBTerm_fvar]
      simp only [Finset.mem_insert, Ne.symm hij, false_or]
      by_cases hjV : j ∈ V
      · simp only [hjV, ↓reduceIte, HFTerm.evalIn_var]
        exact SubstTermIn.of_isConstTermIn _ _ (hconst j hjV)
      · simp only [hjV, ↓reduceIte]
        have hvc : IsVarCodeIn M ((HFTerm.ofNat (j.idx + 1)).evalIn M e) := by
          rw [HFTerm.evalIn_ofNat]
          exact isVarCodeIn_ofNatIn_succ (M := M) j.idx
        have hne : (HFTerm.ofNat (j.idx + 1)).evalIn M e ≠ (quotTerm (.var i)).evalIn M e := by
          simp only [HFTerm.evalIn_ofNat, quotTerm_var, ne_eq, ofNatIn_inj,
            Nat.add_right_cancel_iff]
          exact fun h ↦ hij (HFName.ext h.symm)
        exact SubstTermIn.var_ne hvc hne (e i)
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [vquotDBTerm_eats, vquotDBTerm_eats, evalIn_qEats, evalIn_qEats]
    exact ih₁.qEats ih₂

/-- Coded formula substitution of `e i` for `⌜i⌝` turns `vquotDBFormula V φ` into
`vquotDBFormula (insert i V) φ` when `i ∉ V` and `V` evaluates to `IsConstTermIn` codes. -/
theorem substFormIn_vquotDBFormula_insert (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) (φ : DBFormula) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) (e i)
      ((vquotDBFormula V φ).evalIn M e) ((vquotDBFormula (insert i V) φ).evalIn M e) := by
  induction φ with
  | mem t₁ t₂ =>
    rw [vquotDBFormula_mem, vquotDBFormula_mem, evalIn_qMem, evalIn_qMem]
    exact SubstFormIn.qMem (substTermIn_vquotDBTerm_insert e hi hconst t₁)
      (substTermIn_vquotDBTerm_insert e hi hconst t₂)
  | eq t₁ t₂ =>
    rw [vquotDBFormula_eq, vquotDBFormula_eq, evalIn_qEq, evalIn_qEq]
    exact SubstFormIn.qEq (substTermIn_vquotDBTerm_insert e hi hconst t₁)
      (substTermIn_vquotDBTerm_insert e hi hconst t₂)
  | disj _ _ ih₁ ih₂ =>
    rw [vquotDBFormula_disj, vquotDBFormula_disj, evalIn_qDisj, evalIn_qDisj]
    exact ih₁.qDisj ih₂
  | neg _ ih =>
    rw [vquotDBFormula_neg, vquotDBFormula_neg, evalIn_qNeg, evalIn_qNeg]
    exact ih.qNeg
  | ex _ ih =>
    rw [vquotDBFormula_ex, vquotDBFormula_ex, evalIn_qEx, evalIn_qEx]
    exact ih.qEx

/-- Coded formula substitution of `e i` for `⌜i⌝` turns `vquotFm V A` into
`vquotFm (insert i V) A` when `i ∉ V` and `V` evaluates to `IsConstTermIn` codes. -/
theorem substFormIn_vquotFm_insert (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) (A : HFFormula) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) (e i)
      ((vquotFm V A).evalIn M e) ((vquotFm (insert i V) A).evalIn M e) := by
  simpa [vquotFm_def] using substFormIn_vquotDBFormula_insert e hi hconst A.toDB

omit [IsHFModel M] in
private lemma vquotDBTerm_evalIn_congr_on_fvars {V W : Finset HFName} {e₁ e₂ : HFName → M}
    {dt : DBTerm} (h : ∀ v ∈ dt.fvars, (v ∈ V ↔ v ∈ W) ∧ (v ∈ V → e₁ v = e₂ v)) :
    (vquotDBTerm V dt).evalIn M e₁ = (vquotDBTerm W dt).evalIn M e₂ := by
  induction dt with
  | zero => simp
  | bvar k => simp [evalIn_qBVar]
  | fvar j =>
    have hj := h j (by simp)
    rw [vquotDBTerm_fvar, vquotDBTerm_fvar]
    by_cases hjV : j ∈ V <;> by_cases hjW : j ∈ W
    · simp only [hjV, hjW, ↓reduceIte, HFTerm.evalIn_var]
      exact hj.2 hjV
    · exact False.elim (hjW (hj.1.1 hjV))
    · exact False.elim (hjV (hj.1.2 hjW))
    · simp only [hjV, hjW, ↓reduceIte, HFTerm.evalIn_ofNat]
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [vquotDBTerm_eats, vquotDBTerm_eats, evalIn_qEats, evalIn_qEats]
    congr 1
    · exact ih₁ fun v hv ↦ h v (by simp [hv])
    · exact ih₂ fun v hv ↦ h v (by simp [hv])

omit [IsHFModel M] in
private lemma vquotDBFormula_evalIn_congr_on_fvars {V W : Finset HFName} {e₁ e₂ : HFName → M}
    {φ : DBFormula} (h : ∀ v ∈ φ.fvars, (v ∈ V ↔ v ∈ W) ∧ (v ∈ V → e₁ v = e₂ v)) :
    (vquotDBFormula V φ).evalIn M e₁ = (vquotDBFormula W φ).evalIn M e₂ := by
  induction φ with
  | mem t₁ t₂ =>
    rw [vquotDBFormula_mem, vquotDBFormula_mem, evalIn_qMem, evalIn_qMem]
    congr 1
    · exact vquotDBTerm_evalIn_congr_on_fvars fun v hv ↦ h v (by simp [hv])
    · exact vquotDBTerm_evalIn_congr_on_fvars fun v hv ↦ h v (by simp [hv])
  | eq t₁ t₂ =>
    rw [vquotDBFormula_eq, vquotDBFormula_eq, evalIn_qEq, evalIn_qEq]
    congr 1
    · exact vquotDBTerm_evalIn_congr_on_fvars fun v hv ↦ h v (by simp [hv])
    · exact vquotDBTerm_evalIn_congr_on_fvars fun v hv ↦ h v (by simp [hv])
  | disj φ₁ φ₂ ih₁ ih₂ =>
    rw [vquotDBFormula_disj, vquotDBFormula_disj, evalIn_qDisj, evalIn_qDisj]
    congr 1
    · exact ih₁ fun v hv ↦ h v (by simp [hv])
    · exact ih₂ fun v hv ↦ h v (by simp [hv])
  | neg φ₁ ih =>
    rw [vquotDBFormula_neg, vquotDBFormula_neg, evalIn_qNeg, evalIn_qNeg]
    exact congrArg qNegIn (ih h)
  | ex φ₁ ih =>
    rw [vquotDBFormula_ex, vquotDBFormula_ex, evalIn_qEx, evalIn_qEx]
    exact congrArg qExIn (ih h)

omit [IsHFModel M] in
/-- Evaluating `vquotFm V A` depends only on membership in `V` and values of `e` on `A.supp`. -/
theorem vquotFm_evalIn_congr_on_supp {V W : Finset HFName} {e₁ e₂ : HFName → M}
    {A : HFFormula} (h : ∀ v ∈ A.supp, (v ∈ V ↔ v ∈ W) ∧ (v ∈ V → e₁ v = e₂ v)) :
    (vquotFm V A).evalIn M e₁ = (vquotFm W A).evalIn M e₂ := by
  rw [vquotFm_def, vquotFm_def]
  rw [HFFormula.supp_def] at h
  exact vquotDBFormula_evalIn_congr_on_fvars h

/-- Any theorem `HFThm extraAxiom ∅ A` is internally provable (`PfIn extraAxiom M`) under any
pseudo-coding `vquotFm V A` whose parameter variables `V` evaluate to `IsConstTermIn` codes. -/
theorem PfIn.vquotFm_of_hfthm {extraAxiom : HFFormula} (e : HFName → M) {V : Finset HFName}
    (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) {A : HFFormula} (hA : HFThm extraAxiom ∅ A) :
    PfIn extraAxiom M ((vquotFm V A).evalIn M e) := by
  induction V using Finset.induction with
  | empty =>
    rw [← quotFm_def]
    exact PfIn.of_hfthm e hA
  | @insert i V hi ih =>
    have hconstV : ∀ j ∈ V, IsConstTermIn M (e j) :=
      fun j hj ↦ hconst j (Finset.mem_insert_of_mem hj)
    have hei : IsConstTermIn M (e i) := hconst i (Finset.mem_insert_self i V)
    exact PfIn.subst (isFormIn_vquotFm_of_isConstTermIn e hconstV A)
      (isFormIn_vquotFm_of_isConstTermIn e hconst A)
      (isVarCodeIn_evalIn_quotTerm_var e i) hei.isTermIn
      (substFormIn_vquotFm_insert e hi hconstV A) (ih hconstV)

end PseudoCodingSoundness

/-! ### Part 3: Disjunction Rules and Five Coded Set-Theoretic Equivalences -/

section CodedSetEquivalences

variable {extraAxiom : HFFormula} {M : Type*} [HFStructure M] [IsHFModel M]

/-- Coded subset formulas `qSubsetIn t u` over constant-term codes satisfy `IsFormIn`. -/
theorem IsFormIn.qSubset_of_isConstTermIn {t u : M} (ht : IsConstTermIn M t)
    (hu : IsConstTermIn M u) : IsFormIn M (qSubsetIn t u) := by
  let v : M := (quotTerm (.var (.ofNat 0))).evalIn M (fun _ ↦ HFStructure.zero)
  have hv : IsVarCodeIn M v :=
    isVarCodeIn_evalIn_quotTerm_var (fun _ ↦ HFStructure.zero) (.ofNat 0)
  have hmem₁ : IsFormIn M (qMemIn v t) := IsFormIn.qMem hv.isTermIn ht.isTermIn
  have hmem₂ : IsFormIn M (qMemIn v u) := IsFormIn.qMem hv.isTermIn hu.isTermIn
  have habs : AbstFormIn M v HFStructure.zero (qImpIn (qMemIn v t) (qMemIn v u))
      (qImpIn (qMemIn (qBVarIn HFStructure.zero) t)
        (qMemIn (qBVarIn HFStructure.zero) u)) := by
    rw [qImpIn_def, qImpIn_def]
    exact (AbstFormIn.qMem isOrdIn_zero (AbstTermIn.var_eq hv HFStructure.zero)
      (AbstTermIn.of_isConstTermIn v HFStructure.zero ht)).qNeg.qDisj
      (AbstFormIn.qMem isOrdIn_zero (AbstTermIn.var_eq hv HFStructure.zero)
        (AbstTermIn.of_isConstTermIn v HFStructure.zero hu))
  rw [qSubsetIn_def]
  exact (hmem₁.qImp hmem₂).qAll v habs

/-- Left disjunction introduction inside `PfIn`: from `a` derive `a ∨ b`. -/
theorem PfIn.disj_inl {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (h : PfIn extraAxiom M a) : PfIn extraAxiom M (qDisjIn a b) := by
  have hinl : PfIn extraAxiom M (qImpIn a (qDisjIn a b)) :=
    PfIn.bool ((isBoolAxIn_def M _).2 ⟨a, b, a, ha, hb, ha, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
  exact PfIn.mp hinl h

/-- Right disjunction introduction inside `PfIn`: from `b` derive `a ∨ b`. -/
theorem PfIn.disj_inr {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (h : PfIn extraAxiom M b) : PfIn extraAxiom M (qDisjIn a b) := by
  have hinr : PfIn extraAxiom M (qImpIn b (qDisjIn a b)) :=
    PfIn.bool ((isBoolAxIn_def M _).2
      ⟨a, b, a, ha, hb, ha, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  exact PfIn.mp hinr h

/-- Coded set equivalence `(z' ∈ 0) ↔ ⊥` inside `PfIn`. -/
theorem PfIn.mem_zero_iff_fls {z' : M} (hz : IsConstTermIn M z') :
    PfIn extraAxiom M (qIffIn (qMemIn z' HFStructure.zero) (qFlsIn M)) := by
  have hthm := PfIn.vquotFm_of_hfthm (extraAxiom := extraAxiom) (fun _ ↦ z')
    (V := {.ofNat 0}) (fun _ _ ↦ hz) (HFThm.mem_zero_iff_fls ∅ (.var (.ofNat 0)))
  simpa [vquotFm_iff, vquotFm_mem, vquotFm_fls, vquotTerm_var, vquotTerm_zero,
    evalIn_qIff, evalIn_qMem, evalIn_qFls] using hthm

/-- Coded set equivalence `(z' ∈ x' ◁ y') ↔ (z' ∈ x' ∨ z' = y')` inside `PfIn`. -/
theorem PfIn.mem_eats_iff_or_eq {z' x' y' : M} (hz : IsConstTermIn M z')
    (hx : IsConstTermIn M x') (hy : IsConstTermIn M y') :
    PfIn extraAxiom M
      (qIffIn (qMemIn z' (qEatsIn x' y')) (qDisjIn (qMemIn z' x') (qEqIn z' y'))) := by
  let env3 : HFName → M := fun k ↦ match k.idx with | 0 => z' | 1 => x' | _ => y'
  let W : Finset HFName := {.ofNat 0, .ofNat 1, .ofNat 2}
  have hconst : ∀ j ∈ W, IsConstTermIn M (env3 j) := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · simpa [env3] using hz
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · simpa [env3] using hx
      · obtain rfl : j = .ofNat 2 := Finset.mem_singleton.1 hj
        simpa [env3] using hy
  have hthm := PfIn.vquotFm_of_hfthm (extraAxiom := extraAxiom) env3 hconst
    (HFThm.mem_eats_iff_or_eq ∅ (.var (.ofNat 0)) (.var (.ofNat 1)) (.var (.ofNat 2)))
  simpa [W, env3, vquotFm_iff, vquotFm_mem, vquotFm_disj, vquotFm_eq, vquotTerm_eats,
    vquotTerm_var, evalIn_qIff, evalIn_qMem, evalIn_qDisj, evalIn_qEq, evalIn_qEats] using hthm

/-- Coded set equivalence `(0 ⊆ z') ↔ ⊤` inside `PfIn`. -/
theorem PfIn.zero_subset_iff_tru {z' : M} (hz : IsConstTermIn M z') :
    PfIn extraAxiom M (qIffIn (qSubsetIn HFStructure.zero z') (qTruIn M)) := by
  have hthm := PfIn.vquotFm_of_hfthm (extraAxiom := extraAxiom) (fun _ ↦ z')
    (V := {.ofNat 0}) (fun _ _ ↦ hz) (HFThm.zero_subset_iff_tru ∅ (.var (.ofNat 0)))
  simpa [vquotFm_iff, vquotFm_subset, vquotFm_tru, vquotTerm_var, vquotTerm_zero,
    evalIn_qIff, evalIn_qSubset, evalIn_qTru] using hthm

/-- Coded set equivalence `(x' ◁ y' ⊆ z') ↔ (x' ⊆ z' ∧ y' ∈ z')` inside `PfIn`. -/
theorem PfIn.eats_subset_iff_and {x' y' z' : M} (hx : IsConstTermIn M x')
    (hy : IsConstTermIn M y') (hz : IsConstTermIn M z') :
    PfIn extraAxiom M
      (qIffIn (qSubsetIn (qEatsIn x' y') z') (qConjIn (qSubsetIn x' z') (qMemIn y' z'))) := by
  let env3 : HFName → M := fun k ↦ match k.idx with | 0 => z' | 1 => x' | _ => y'
  let W : Finset HFName := {.ofNat 0, .ofNat 1, .ofNat 2}
  have hconst : ∀ j ∈ W, IsConstTermIn M (env3 j) := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · simpa [env3] using hz
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · simpa [env3] using hx
      · obtain rfl : j = .ofNat 2 := Finset.mem_singleton.1 hj
        simpa [env3] using hy
  have hthm := PfIn.vquotFm_of_hfthm (extraAxiom := extraAxiom) env3 hconst
    (HFThm.eats_subset_iff_and ∅ (.var (.ofNat 1)) (.var (.ofNat 2)) (.var (.ofNat 0)))
  simpa [W, env3, vquotFm_iff, vquotFm_subset, vquotFm_conj, vquotFm_mem, vquotTerm_eats,
    vquotTerm_var, evalIn_qIff, evalIn_qSubset, evalIn_qConj, evalIn_qMem, evalIn_qEats] using hthm

/-- Coded set equivalence `(x' = y') ↔ (x' ⊆ y' ∧ y' ⊆ x')` inside `PfIn`. -/
theorem PfIn.eq_iff_subset_and_subset {x' y' : M} (hx : IsConstTermIn M x')
    (hy : IsConstTermIn M y') :
    PfIn extraAxiom M (qIffIn (qEqIn x' y') (qConjIn (qSubsetIn x' y') (qSubsetIn y' x'))) := by
  let env2 : HFName → M := fun k ↦ if k.idx = 0 then x' else y'
  let W : Finset HFName := {.ofNat 0, .ofNat 1}
  have hconst : ∀ j ∈ W, IsConstTermIn M (env2 j) := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · simpa [env2] using hx
    · obtain rfl : j = .ofNat 1 := Finset.mem_singleton.1 hj
      simpa [env2] using hy
  have hthm := PfIn.vquotFm_of_hfthm (extraAxiom := extraAxiom) env2 hconst
    (HFThm.eq_iff_subset_and_subset ∅ (.var (.ofNat 0)) (.var (.ofNat 1)))
  simpa [W, env2, vquotFm_iff, vquotFm_eq, vquotFm_conj, vquotFm_subset, vquotTerm_var,
    evalIn_qIff, evalIn_qEq, evalIn_qConj, evalIn_qSubset] using hthm

end CodedSetEquivalences

/-! ### Part 4: Simultaneous `k₁ + k₂` Induction on `QRSeqIn` (`eqn:star-in`, `eqn:star-eq`) -/

section MutualQRInduction

variable {M : Type*} [HFStructure M] [IsHFModel M]

private lemma eqn_star_aux (sum : M) (hsum : IsOrdIn M sum) :
    ∀ k₁ k₂ x x' y y' : M,
      OrdAddIn M k₁ k₂ sum → QRSeqIn M k₁ x x' → QRSeqIn M k₂ y y' →
        (HFStructure.mem x y → PfIn .tru M (qMemIn x' y')) ∧
        (subsetIn M x y → PfIn .tru M (qSubsetIn x' y')) := by
  have hdef : IsDefinablePred M (fun s ↦ ∀ k₁ k₂ x x' y y' : M,
      OrdAddIn M k₁ k₂ s → QRSeqIn M k₁ x x' → QRSeqIn M k₂ y y' →
        (HFStructure.mem x y → PfIn .tru M (qMemIn x' y')) ∧
        (subsetIn M x y → PfIn .tru M (qSubsetIn x' y'))) :=
    (isDefinablePred_def M _).2
      ⟨.all (.ofNat 1) (.all (.ofNat 2) (.all (.ofNat 3) (.all (.ofNat 4)
        (.all (.ofNat 5) (.all (.ofNat 6)
          (.imp (ordAddForm (fv 1) (fv 2) (fv 0))
            (.imp (qrSeqForm (fv 1) (fv 3) (fv 4))
              (.imp (qrSeqForm (fv 2) (fv 5) (fv 6))
                (.conj
                  (.imp (.mem (fv 3) (fv 5)) (pfForm .tru (qMem (fv 4) (fv 6))))
                  (.imp (.subset (fv 3) (fv 5)) (pfForm .tru (qSubset (fv 4) (fv 6))))))))))))),
      .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by
        simp [fv, subsetIn_def]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun s _ ih k₁ k₂ x x' y y' hadd hx hy ↦ ?_)
    hsum
  have hx_const : IsConstTermIn M x' := ((qrIn_def M x x').2 ⟨k₁, hx⟩).isConstTermIn
  have hy_const : IsConstTermIn M y' := ((qrIn_def M y y').2 ⟨k₂, hy⟩).isConstTermIn
  refine ⟨fun hmem ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hy.cases with ⟨rfl, rfl⟩ | ⟨j₁, j₂, y₁, y₂, y₁', y₂', hj₁, hj₂, hy₁, hy₂, rfl, rfl⟩
    · exact False.elim (not_mem_zero x hmem)
    · have hy₁_const : IsConstTermIn M y₁' := ((qrIn_def M y₁ y₁').2 ⟨j₁, hy₁⟩).isConstTermIn
      have hy₂_const : IsConstTermIn M y₂' := ((qrIn_def M y₂ y₂').2 ⟨j₂, hy₂⟩).isConstTermIn
      have hmpr := PfIn.iff_mpr (extraAxiom := .tru)
        (IsFormIn.qMem hx_const.isTermIn (hy₁_const.qEatsIn hy₂_const).isTermIn)
        ((IsFormIn.qMem hx_const.isTermIn hy₁_const.isTermIn).qDisj
          (IsFormIn.qEq hx_const.isTermIn hy₂_const.isTermIn))
        (PfIn.mem_eats_iff_or_eq hx_const hy₁_const hy₂_const)
      refine PfIn.mp hmpr ?_
      rcases mem_eats_iff.1 hmem with hxy₁ | rfl
      · obtain ⟨s₁, hs₁⟩ := exists_ordAddIn hx.isOrdIn hy₁.isOrdIn
        have hlt₁ : HFStructure.mem s₁ s := hadd.lt_right hs₁ hj₁
        have hpf := (ih s₁ hlt₁ k₁ j₁ x x' y₁ y₁' hs₁ hx hy₁).1 hxy₁
        exact PfIn.disj_inl (IsFormIn.qMem hx_const.isTermIn hy₁_const.isTermIn)
          (IsFormIn.qEq hx_const.isTermIn hy₂_const.isTermIn) hpf
      · obtain ⟨s₂, hs₂⟩ := exists_ordAddIn hx.isOrdIn hy₂.isOrdIn
        have hlt₂ : HFStructure.mem s₂ s := hadd.lt_right hs₂ hj₂
        have hpf₁ := (ih s₂ hlt₂ k₁ j₂ x x' x y₂' hs₂ hx hy₂).2 (subsetIn_refl x)
        have hpf₂ := (ih s₂ hlt₂ j₂ k₁ x y₂' x x' hs₂.comm hy₂ hx).2 (subsetIn_refl x)
        have hconj := PfIn.conj_intro (IsFormIn.qSubset_of_isConstTermIn hx_const hy₂_const)
          (IsFormIn.qSubset_of_isConstTermIn hy₂_const hx_const) hpf₁ hpf₂
        have heq := PfIn.mp (PfIn.iff_mpr (extraAxiom := .tru)
            (IsFormIn.qEq hx_const.isTermIn hy₂_const.isTermIn)
            ((IsFormIn.qSubset_of_isConstTermIn hx_const hy₂_const).qConj
              (IsFormIn.qSubset_of_isConstTermIn hy₂_const hx_const))
            (PfIn.eq_iff_subset_and_subset hx_const hy₂_const)) hconj
        exact PfIn.disj_inr (IsFormIn.qMem hx_const.isTermIn hy₁_const.isTermIn)
          (IsFormIn.qEq hx_const.isTermIn hy₂_const.isTermIn) heq
  · rcases hx.cases with ⟨rfl, rfl⟩ | ⟨i₁, i₂, x₁, x₂, x₁', x₂', hi₁, hi₂, hx₁, hx₂, rfl, rfl⟩
    · exact PfIn.mp (PfIn.iff_mpr (extraAxiom := .tru)
        (IsFormIn.qSubset_of_isConstTermIn isConstTermIn_zero hy_const) IsFormIn.qTru
        (PfIn.zero_subset_iff_tru hy_const)) PfIn.tru
    · have hx₁_const : IsConstTermIn M x₁' := ((qrIn_def M x₁ x₁').2 ⟨i₁, hx₁⟩).isConstTermIn
      have hx₂_const : IsConstTermIn M x₂' := ((qrIn_def M x₂ x₂').2 ⟨i₂, hx₂⟩).isConstTermIn
      obtain ⟨hsub₁, hmem₂⟩ := eats_subsetIn_iff.1 hsub
      obtain ⟨s₁, hs₁⟩ := exists_ordAddIn hx₁.isOrdIn hy.isOrdIn
      have hlt₁ : HFStructure.mem s₁ s := hadd.lt_left hs₁ hi₁
      obtain ⟨s₂, hs₂⟩ := exists_ordAddIn hx₂.isOrdIn hy.isOrdIn
      have hlt₂ : HFStructure.mem s₂ s := hadd.lt_left hs₂ hi₂
      have hpf₁ := (ih s₁ hlt₁ i₁ k₂ x₁ x₁' y y' hs₁ hx₁ hy).2 hsub₁
      have hpf₂ := (ih s₂ hlt₂ i₂ k₂ x₂ x₂' y y' hs₂ hx₂ hy).1 hmem₂
      have hconj := PfIn.conj_intro (IsFormIn.qSubset_of_isConstTermIn hx₁_const hy_const)
        (IsFormIn.qMem hx₂_const.isTermIn hy_const.isTermIn) hpf₁ hpf₂
      exact PfIn.mp (PfIn.iff_mpr (extraAxiom := .tru)
          (IsFormIn.qSubset_of_isConstTermIn (hx₁_const.qEatsIn hx₂_const) hy_const)
          ((IsFormIn.qSubset_of_isConstTermIn hx₁_const hy_const).qConj
            (IsFormIn.qMem hx₂_const.isTermIn hy_const.isTermIn))
          (PfIn.eats_subset_iff_and hx₁_const hx₂_const hy_const)) hconj

/-- Internal completeness of atomic membership `∈` along quotation traces (`eqn:star-in`). -/
theorem eqn_star_in {extraAxiom : HFFormula} {x x' y y' : M} (hx : QRIn M x x')
    (hy : QRIn M y y') (hmem : HFStructure.mem x y) : PfIn extraAxiom M (qMemIn x' y') := by
  obtain ⟨k₁, hq₁⟩ := (qrIn_def M x x').1 hx
  obtain ⟨k₂, hq₂⟩ := (qrIn_def M y y').1 hy
  obtain ⟨s, hs⟩ := exists_ordAddIn hq₁.isOrdIn hq₂.isOrdIn
  exact PfIn.of_tru ((eqn_star_aux s hs.isOrdIn_sum k₁ k₂ x x' y y' hs hq₁ hq₂).1 hmem)

/-- Internal completeness of bounded inclusion `⊆` along quotation traces. -/
theorem eqn_star_subset {extraAxiom : HFFormula} {x x' y y' : M} (hx : QRIn M x x')
    (hy : QRIn M y y') (hsub : subsetIn M x y) : PfIn extraAxiom M (qSubsetIn x' y') := by
  obtain ⟨k₁, hq₁⟩ := (qrIn_def M x x').1 hx
  obtain ⟨k₂, hq₂⟩ := (qrIn_def M y y').1 hy
  obtain ⟨s, hs⟩ := exists_ordAddIn hq₁.isOrdIn hq₂.isOrdIn
  exact PfIn.of_tru ((eqn_star_aux s hs.isOrdIn_sum k₁ k₂ x x' y y' hs hq₁ hq₂).2 hsub)

/-- Internal completeness of equality `=` along quotation traces (`eqn:star-eq`). -/
theorem eqn_star_eq {extraAxiom : HFFormula} {x x' y y' : M} (hx : QRIn M x x')
    (hy : QRIn M y y') (heq : x = y) : PfIn extraAxiom M (qEqIn x' y') := by
  have hx_const := hx.isConstTermIn
  have hy_const := hy.isConstTermIn
  have h₁ := eqn_star_subset (extraAxiom := extraAxiom) hx hy (heq ▸ subsetIn_refl _)
  have h₂ := eqn_star_subset (extraAxiom := extraAxiom) hy hx (heq ▸ subsetIn_refl _)
  have hconj := PfIn.conj_intro (IsFormIn.qSubset_of_isConstTermIn hx_const hy_const)
    (IsFormIn.qSubset_of_isConstTermIn hy_const hx_const) h₁ h₂
  exact PfIn.mp (PfIn.iff_mpr (IsFormIn.qEq hx_const.isTermIn hy_const.isTermIn)
    ((IsFormIn.qSubset_of_isConstTermIn hx_const hy_const).qConj
      (IsFormIn.qSubset_of_isConstTermIn hy_const hx_const))
    (PfIn.eq_iff_subset_and_subset hx_const hy_const)) hconj

end MutualQRInduction

private lemma eqn_star_hfthm_aux (extraAxiom : HFFormula) (vx vx' vy vy' : HFName)
    (lhs rhs : HFFormula)
    (hstep : ∀ (M : Type) [HFStructure M] [IsHFModel M] (e : HFName → M),
      QRIn M (e vx) (e vx') → QRIn M (e vy) (e vy') → lhs.evalIn M e → rhs.evalIn M e) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} (lhs.imp rhs) := by
  refine HFThm.complete_of_set fun M _ _ _ e hH ↦ ?_
  have hqx : QRIn M (e vx) (e vx') := by
    simpa [evalIn_qrForm, HFTerm.evalIn_var] using hH _ (Set.mem_insert _ _)
  have hqy : QRIn M (e vy) (e vy') := by
    simpa [evalIn_qrForm, HFTerm.evalIn_var] using
      hH _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [HFFormula.evalIn_imp]
  exact hstep M e hqx hqy

/-- Object-level HF calculus internal membership completeness (`eqn:star-in`,
`logic-paper.tex` line 700): `{qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} ⊢`
`(vx ∈ vy) → PfP ⌊vx' ∈ vy'⌋_{vx', vy'}`. -/
theorem eqn_star_in_hfthm (extraAxiom : HFFormula) (vx vx' vy vy' : HFName) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')}
      ((HFFormula.mem (.var vx) (.var vy)).imp
        (pfForm extraAxiom (vquotFm {vx', vy'} (.mem (.var vx') (.var vy'))))) :=
  eqn_star_hfthm_aux extraAxiom vx vx' vy vy' _ _ fun M _ _ e hqx hqy h ↦ by
    simpa [HFFormula.evalIn_mem, HFTerm.evalIn_var, evalIn_pfForm, vquotFm_mem, vquotTerm_var,
      evalIn_qMem] using eqn_star_in hqx hqy (by simpa [HFFormula.evalIn_mem] using h)

/-- Object-level HF calculus internal inclusion completeness (`logic-paper.tex` line 720):
`{qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} ⊢`
`(vx ⊆ vy) → PfP ⌊vx' ⊆ vy'⌋_{vx', vy'}`. -/
theorem eqn_star_subset_hfthm (extraAxiom : HFFormula) (vx vx' vy vy' : HFName) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')}
      ((HFFormula.subset (.var vx) (.var vy)).imp
        (pfForm extraAxiom (vquotFm {vx', vy'} (.subset (.var vx') (.var vy'))))) :=
  eqn_star_hfthm_aux extraAxiom vx vx' vy vy' _ _ fun M _ _ e hqx hqy h ↦ by
    simpa [HFFormula.evalIn_subset, ← subsetIn_def, HFTerm.evalIn_var, evalIn_pfForm,
      vquotFm_subset, vquotTerm_var, evalIn_qSubset] using
      eqn_star_subset hqx hqy (by simpa [HFFormula.evalIn_subset, ← subsetIn_def] using h)

/-- Object-level HF calculus internal equality completeness (`eqn:star-eq`,
`logic-paper.tex` line 704): `{qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} ⊢`
`(vx = vy) → PfP ⌊vx' = vy'⌋_{vx', vy'}`. -/
theorem eqn_star_eq_hfthm (extraAxiom : HFFormula) (vx vx' vy vy' : HFName) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')}
      ((HFFormula.eq (.var vx) (.var vy)).imp
        (pfForm extraAxiom (vquotFm {vx', vy'} (.eq (.var vx') (.var vy'))))) :=
  eqn_star_hfthm_aux extraAxiom vx vx' vy vy' _ _ fun M _ _ e hqx hqy h ↦ by
    simpa [HFFormula.evalIn_eq, HFTerm.evalIn_var, evalIn_pfForm, vquotFm_eq, vquotTerm_var,
      evalIn_qEq] using eqn_star_eq hqx hqy (by simpa [HFFormula.evalIn_eq] using h)

/-- Simultaneous HF calculus induction display (`logic-paper.tex` line 720):
`{qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} ⊢`
`((vx ∈ vy) → PfP ⌊vx' ∈ vy'⌋_{vx', vy'}) ∧ ((vx ⊆ vy) → PfP ⌊vx' ⊆ vy'⌋_{vx', vy'})`. -/
theorem eqn_star_in_and_subset_hfthm (extraAxiom : HFFormula) (vx vx' vy vy' : HFName) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')}
      (((HFFormula.mem (.var vx) (.var vy)).imp
          (pfForm extraAxiom (vquotFm {vx', vy'} (.mem (.var vx') (.var vy'))))).conj
        ((HFFormula.subset (.var vx) (.var vy)).imp
          (pfForm extraAxiom (vquotFm {vx', vy'} (.subset (.var vx') (.var vy')))))) :=
  HFThm.conj_intro (eqn_star_in_hfthm extraAxiom vx vx' vy vy')
    (eqn_star_subset_hfthm extraAxiom vx vx' vy vy')

/-! ### Part 5: Bounded `all2` Induction, `sigma_completeness_vquot`, and `sigma_completeness` -/

section SigmaCompleteness

variable {M : Type*} [HFStructure M] [IsHFModel M]

private lemma vquotFm_all2_of_notMem (V : Finset HFName) {i : HFName} {t : HFTerm}
    (hit : i ∉ t.supp) (A : HFFormula) :
    vquotFm V (.all2 i t A) =
      qAll (qImp (qMem (qBVar (.ofNat 0)) (vquotTerm V t))
        (vquotDBFormula V (A.toDB.abst i 0))) := by
  have hab : (DBTerm.ofHFTerm t).abst i 0 = .ofHFTerm t := by
    induction t with
    | zero => rfl
    | var k =>
      have hik : i ≠ k := fun h ↦ hit (by simp [h])
      change (if i = k then DBTerm.bvar 0 else .fvar k) = .fvar k
      split_ifs with h
      · exact absurd h hik
      · rfl
    | eats t₁ t₂ ih₁ ih₂ =>
      have h₁ : i ∉ t₁.supp := fun h ↦ hit (by simp [h])
      have h₂ : i ∉ t₂.supp := fun h ↦ hit (by simp [h])
      change DBTerm.eats ((DBTerm.ofHFTerm t₁).abst i 0) ((DBTerm.ofHFTerm t₂).abst i 0) =
        .eats (.ofHFTerm t₁) (.ofHFTerm t₂)
      rw [ih₁ h₁, ih₂ h₂]
  have h_abst_body :
      (DBFormula.neg (.disj (.neg (.mem (.ofHFTerm (.var i)) (.ofHFTerm t))) A.toDB)).abst i 0 =
        .neg (.disj (.neg (.mem (.bvar 0) (.ofHFTerm t))) (A.toDB.abst i 0)) := by
    change DBFormula.neg (.disj (.neg (.mem (if i = i then DBTerm.bvar 0 else .fvar i)
        ((DBTerm.ofHFTerm t).abst i 0))) (A.toDB.abst i 0)) = _
    have hi_eq : (if i = i then DBTerm.bvar 0 else .fvar i) = .bvar 0 := by simp
    rw [hab, hi_eq]
  rw [vquotFm_def, HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def,
    HFFormula.toDB_neg, HFFormula.toDB_ex, HFFormula.toDB_neg, HFFormula.toDB_disj,
    HFFormula.toDB_neg, HFFormula.toDB_mem, h_abst_body]
  simp only [vquotDBFormula_neg, vquotDBFormula_ex, vquotDBFormula_disj, vquotDBFormula_mem,
    vquotDBTerm_bvar, qAll_def, qImp_def, vquotTerm_def]

omit [IsHFModel M] in
private lemma vquotDBTerm_substFVar_var_evalIn {V W : Finset HFName} {i z : HFName}
    {e₁ e₂ : HFName → M} (hiW : i ∈ W) (hzV : z ∈ V)
    {dt : DBTerm} (hz : z ∉ dt.fvars)
    (heq_z : e₁ z = e₂ i)
    (hcongr : ∀ v ∈ dt.fvars, v ≠ i → (v ∈ V ↔ v ∈ W) ∧ (v ∈ V → e₁ v = e₂ v)) :
    (vquotDBTerm V (dt.substFVar i (.var z))).evalIn M e₁ =
      (vquotDBTerm W dt).evalIn M e₂ := by
  induction dt with
  | zero => simp
  | bvar k => simp [evalIn_qBVar]
  | fvar j =>
    by_cases hij : i = j
    · subst hij
      have hsub : (DBTerm.fvar i).substFVar i (.var z) = .fvar z := by
        change (if i = i then DBTerm.fvar z else .fvar i) = _
        simp
      rw [hsub, vquotDBTerm_fvar, vquotDBTerm_fvar]
      simp [hzV, hiW, heq_z]
    · have hsub : (DBTerm.fvar j).substFVar i (.var z) = .fvar j := by
        change (if i = j then DBTerm.fvar z else .fvar j) = _
        simp [hij]
      have hc := hcongr j (by simp) (Ne.symm hij)
      rw [hsub, vquotDBTerm_fvar, vquotDBTerm_fvar]
      by_cases hjV : j ∈ V <;> by_cases hjW : j ∈ W
      · simp [hjV, hjW, hc.2 hjV]
      · exact False.elim (hjW (hc.1.1 hjV))
      · exact False.elim (hjV (hc.1.2 hjW))
      · simp [hjV, hjW]
  | eats t₁ t₂ ih₁ ih₂ =>
    have hz₁ : z ∉ t₁.fvars := fun h ↦ hz (by simp [h])
    have hz₂ : z ∉ t₂.fvars := fun h ↦ hz (by simp [h])
    rw [show (DBTerm.eats t₁ t₂).substFVar i (.var z) =
        .eats (t₁.substFVar i (.var z)) (t₂.substFVar i (.var z)) from rfl,
      vquotDBTerm_eats, vquotDBTerm_eats, evalIn_qEats, evalIn_qEats]
    congr 1
    · exact ih₁ hz₁ fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
    · exact ih₂ hz₂ fun v hv hvi ↦ hcongr v (by simp [hv]) hvi

omit [IsHFModel M] in
private lemma vquotDBFormula_substFVar_var_evalIn {V W : Finset HFName} {i z : HFName}
    {e₁ e₂ : HFName → M} (hiW : i ∈ W) (hzV : z ∈ V)
    {φ : DBFormula} (hz : z ∉ φ.fvars)
    (heq_z : e₁ z = e₂ i)
    (hcongr : ∀ v ∈ φ.fvars, v ≠ i → (v ∈ V ↔ v ∈ W) ∧ (v ∈ V → e₁ v = e₂ v)) :
    (vquotDBFormula V (φ.substFVar i (.var z))).evalIn M e₁ =
      (vquotDBFormula W φ).evalIn M e₂ := by
  induction φ with
  | mem t₁ t₂ =>
    rw [show (DBFormula.mem t₁ t₂).substFVar i (.var z) =
        .mem (t₁.substFVar i (.var z)) (t₂.substFVar i (.var z)) from rfl,
      vquotDBFormula_mem, vquotDBFormula_mem, evalIn_qMem, evalIn_qMem]
    congr 1
    · exact vquotDBTerm_substFVar_var_evalIn hiW hzV (fun h ↦ hz (by simp [h])) heq_z
        fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
    · exact vquotDBTerm_substFVar_var_evalIn hiW hzV (fun h ↦ hz (by simp [h])) heq_z
        fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
  | eq t₁ t₂ =>
    rw [show (DBFormula.eq t₁ t₂).substFVar i (.var z) =
        .eq (t₁.substFVar i (.var z)) (t₂.substFVar i (.var z)) from rfl,
      vquotDBFormula_eq, vquotDBFormula_eq, evalIn_qEq, evalIn_qEq]
    congr 1
    · exact vquotDBTerm_substFVar_var_evalIn hiW hzV (fun h ↦ hz (by simp [h])) heq_z
        fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
    · exact vquotDBTerm_substFVar_var_evalIn hiW hzV (fun h ↦ hz (by simp [h])) heq_z
        fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
  | disj φ₁ φ₂ ih₁ ih₂ =>
    rw [show (DBFormula.disj φ₁ φ₂).substFVar i (.var z) =
        .disj (φ₁.substFVar i (.var z)) (φ₂.substFVar i (.var z)) from rfl,
      vquotDBFormula_disj, vquotDBFormula_disj, evalIn_qDisj, evalIn_qDisj]
    congr 1
    · exact ih₁ (fun h ↦ hz (by simp [h])) fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
    · exact ih₂ (fun h ↦ hz (by simp [h])) fun v hv hvi ↦ hcongr v (by simp [hv]) hvi
  | neg φ₁ ih =>
    rw [show (DBFormula.neg φ₁).substFVar i (.var z) = .neg (φ₁.substFVar i (.var z)) from rfl,
      vquotDBFormula_neg, vquotDBFormula_neg, evalIn_qNeg, evalIn_qNeg]
    exact congrArg qNegIn (ih hz hcongr)
  | ex φ₁ ih =>
    rw [show (DBFormula.ex φ₁).substFVar i (.var z) = .ex (φ₁.substFVar i (.var z)) from rfl,
      vquotDBFormula_ex, vquotDBFormula_ex, evalIn_qEx, evalIn_qEx]
    exact congrArg qExIn (ih hz hcongr)

omit [IsHFModel M] in
/-- Evaluating `vquotFm V (A.subst i (.var z))` agrees with `vquotFm W A` when `z` is fresh for
`A`, `i ∈ W`, `z ∈ V`, and `e₁ z = e₂ i`. -/
theorem vquotFm_subst_var_evalIn {V W : Finset HFName} {i z : HFName}
    {e₁ e₂ : HFName → M} (hiW : i ∈ W) (hzV : z ∈ V)
    {A : HFFormula} (hz : z ∉ A.supp) (heq_z : e₁ z = e₂ i)
    (hcongr : ∀ v ∈ A.supp, v ≠ i → (v ∈ V ↔ v ∈ W) ∧ (v ∈ V → e₁ v = e₂ v)) :
    (vquotFm V (A.subst i (.var z))).evalIn M e₁ = (vquotFm W A).evalIn M e₂ := by
  rw [vquotFm_def, vquotFm_def, HFFormula.toDB_subst]
  rw [HFFormula.supp_def] at hz hcongr
  exact vquotDBFormula_substFVar_var_evalIn hiW hzV hz heq_z hcongr

/-- Structural pseudo-coded $\Sigma$-completeness: every strict $\Sigma$-formula `A` true at `e`
implies `PfIn .tru M ((vquotFm V A).evalIn M e')` whenever `A.supp ⊆ V` and `QRIn M (e v) (e' v)`
for all `v ∈ V`. -/
theorem sigma_completeness_vquot {A : HFFormula} (hA : IsStrictSigma A) :
    ∀ {V : Finset HFName}, A.supp ⊆ V →
      ∀ {e e' : HFName → M}, (∀ v ∈ V, QRIn M (e v) (e' v)) →
        A.evalIn M e → PfIn .tru M ((vquotFm V A).evalIn M e') := by
  induction hA with
  | mem i j =>
    intro V hsupp e e' hqr hev
    have hiV : i ∈ V := hsupp (by simp)
    have hjV : j ∈ V := hsupp (by simp)
    rw [HFFormula.evalIn_mem, HFTerm.evalIn_var, HFTerm.evalIn_var] at hev
    simpa [vquotFm_mem, vquotTerm_var, hiV, hjV, evalIn_qMem] using
      eqn_star_in (extraAxiom := .tru) (hqr i hiV) (hqr j hjV) hev
  | @disj A B _ _ ihA ihB =>
    intro V hsupp e e' hqr hev
    rw [HFFormula.supp_disj] at hsupp
    have hsuppA : A.supp ⊆ V := (Finset.subset_union_left).trans hsupp
    have hsuppB : B.supp ⊆ V := (Finset.subset_union_right).trans hsupp
    have hconst : ∀ v ∈ V, IsConstTermIn M (e' v) := fun v hv ↦ (hqr v hv).isConstTermIn
    have hFA : IsFormIn M ((vquotFm V A).evalIn M e') :=
      isFormIn_vquotFm_of_isConstTermIn e' hconst A
    have hFB : IsFormIn M ((vquotFm V B).evalIn M e') :=
      isFormIn_vquotFm_of_isConstTermIn e' hconst B
    rw [vquotFm_disj, evalIn_qDisj]
    rcases (HFFormula.evalIn_disj M e A B).1 hev with hAe | hBe
    · exact PfIn.disj_inl hFA hFB (ihA hsuppA hqr hAe)
    · exact PfIn.disj_inr hFA hFB (ihB hsuppB hqr hBe)
  | @conj A B _ _ ihA ihB =>
    intro V hsupp e e' hqr hev
    rw [HFFormula.supp_conj] at hsupp
    have hsuppA : A.supp ⊆ V := (Finset.subset_union_left).trans hsupp
    have hsuppB : B.supp ⊆ V := (Finset.subset_union_right).trans hsupp
    have hconst : ∀ v ∈ V, IsConstTermIn M (e' v) := fun v hv ↦ (hqr v hv).isConstTermIn
    have hFA : IsFormIn M ((vquotFm V A).evalIn M e') :=
      isFormIn_vquotFm_of_isConstTermIn e' hconst A
    have hFB : IsFormIn M ((vquotFm V B).evalIn M e') :=
      isFormIn_vquotFm_of_isConstTermIn e' hconst B
    obtain ⟨hAe, hBe⟩ := (HFFormula.evalIn_conj M e A B).1 hev
    rw [vquotFm_conj, evalIn_qConj]
    exact PfIn.conj_intro hFA hFB (ihA hsuppA hqr hAe) (ihB hsuppB hqr hBe)
  | @ex i A _ ih =>
    intro V hsupp e e' hqr hev
    obtain ⟨a, ha⟩ := (HFFormula.evalIn_ex M e i A).1 hev
    obtain ⟨a', ha'⟩ := exists_qrIn a
    let V₀ := V \ {i}
    have hiV₀ : i ∉ V₀ := fun h ↦ (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self i)
    let e₁ := Function.update e i a
    let e₁' := Function.update e' i a'
    have hsuppA : A.supp ⊆ insert i V₀ := by
      rw [HFFormula.supp_ex] at hsupp
      intro v hv
      by_cases hvi : v = i
      · exact hvi ▸ Finset.mem_insert_self i V₀
      · exact Finset.mem_insert_of_mem
          (Finset.mem_sdiff.2 ⟨hsupp (Finset.mem_sdiff.2 ⟨hv, Finset.notMem_singleton.2 hvi⟩),
            Finset.notMem_singleton.2 hvi⟩)
    have hqr₁ : ∀ v ∈ insert i V₀, QRIn M (e₁ v) (e₁' v) := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv₀
      · simpa [e₁, e₁'] using ha'
      · have hvi : v ≠ i := fun h ↦ hiV₀ (h ▸ hv₀)
        simpa [e₁, e₁', hvi] using hqr v (Finset.mem_sdiff.1 hv₀).1
    have hconstV₀ : ∀ v ∈ V₀, IsConstTermIn M (e₁' v) := fun v hv ↦
      (hqr₁ v (Finset.mem_insert_of_mem hv)).isConstTermIn
    have hconstV₁ : ∀ v ∈ insert i V₀, IsConstTermIn M (e₁' v) := fun v hv ↦
      (hqr₁ v hv).isConstTermIn
    have hpfA : PfIn .tru M ((vquotFm (insert i V₀) A).evalIn M e₁') := ih hsuppA hqr₁ ha
    have hFA₀ : IsFormIn M ((vquotFm V₀ A).evalIn M e₁') :=
      isFormIn_vquotFm_of_isConstTermIn e₁' hconstV₀ A
    have hFA₁ : IsFormIn M ((vquotFm (insert i V₀) A).evalIn M e₁') :=
      isFormIn_vquotFm_of_isConstTermIn e₁' hconstV₁ A
    have habs : AbstFormIn M ((quotTerm (.var i)).evalIn M e₁') HFStructure.zero
        ((vquotFm V₀ A).evalIn M e₁') ((vquotDBFormula V₀ (A.toDB.abst i 0)).evalIn M e₁') := by
      simpa [vquotFm_def, ofNatIn_zero] using
        abstFormIn_vquotDBFormula_of_isConstTermIn e₁' hiV₀ hconstV₀ A.toDB 0
    have hsub : SubstFormIn M ((quotTerm (.var i)).evalIn M e₁') (e₁' i)
        ((vquotFm V₀ A).evalIn M e₁') ((vquotFm (insert i V₀) A).evalIn M e₁') :=
      substFormIn_vquotFm_insert e₁' hiV₀ hconstV₀ A
    have hspec : PfIn .tru M (qImpIn ((vquotFm (insert i V₀) A).evalIn M e₁')
        (qExIn ((vquotDBFormula V₀ (A.toDB.abst i 0)).evalIn M e₁'))) :=
      PfIn.spec ((isSpecAxIn_def M _).2 ⟨(vquotFm V₀ A).evalIn M e₁',
        (quotTerm (.var i)).evalIn M e₁', e₁' i, (vquotFm (insert i V₀) A).evalIn M e₁',
        (vquotDBFormula V₀ (A.toDB.abst i 0)).evalIn M e₁', hFA₀, hFA₁,
        isVarCodeIn_evalIn_quotTerm_var e₁' i,
        (hconstV₁ i (Finset.mem_insert_self i V₀)).isTermIn, hsub, habs, rfl⟩)
    have hpfEx : PfIn .tru M (qExIn ((vquotDBFormula V₀ (A.toDB.abst i 0)).evalIn M e₁')) :=
      PfIn.mp hspec hpfA
    have hcongr : (vquotDBFormula V₀ (A.toDB.abst i 0)).evalIn M e₁' =
        (vquotDBFormula V (A.toDB.abst i 0)).evalIn M e' := by
      refine vquotDBFormula_evalIn_congr_on_fvars fun v hv ↦ ?_
      rw [DBFormula.fvars_abst, Finset.mem_sdiff, Finset.mem_singleton] at hv
      refine ⟨?_, fun hv₀ ↦ ?_⟩
      · simp [V₀, hv.2]
      · simp [e₁', hv.2]
    rwa [vquotFm_def, HFFormula.toDB_ex, vquotDBFormula_ex, evalIn_qEx, ← hcongr]
  | @all2 i j A _ hji hjA ih =>
    intro V hsupp e e' hqr hev
    have hj_supp : j ∈ (HFFormula.all2 i (.var j) A).supp := by
      simp [HFFormula.supp_all2, hji]
    have hjV : j ∈ V := hsupp hj_supp
    have hev_all : ∀ a : M, HFStructure.mem a (e j) → A.evalIn M (Function.update e i a) := by
      rw [HFFormula.evalIn_all2_of_notMem_supp M e (by simp [hji.symm]), HFTerm.evalIn_var] at hev
      exact hev
    let V₀ := V \ {i}
    have hiV₀ : i ∉ V₀ := fun h ↦ (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self i)
    have hjV₀ : j ∈ V₀ := Finset.mem_sdiff.2 ⟨hjV, Finset.notMem_singleton.2 hji⟩
    have hsuppA : A.supp ⊆ insert i V₀ := by
      intro v hv
      by_cases hvi : v = i
      · exact hvi ▸ Finset.mem_insert_self i V₀
      · exact Finset.mem_insert_of_mem
          (Finset.mem_sdiff.2 ⟨hsupp (by simp [HFFormula.supp_all2, hv, hvi]),
            Finset.notMem_singleton.2 hvi⟩)
    have hconstV₀ : ∀ v ∈ V₀, IsConstTermIn M (e' v) :=
      fun v hv ↦ (hqr v (Finset.mem_sdiff.1 hv).1).isConstTermIn
    let Q : HFTerm := vquotFm V₀ (.all2 i (.var j) A)
    let S : Finset HFName := insert i (insert j (V₀ ∪ A.supp))
    let N : ℕ := S.sup HFName.idx + 1
    let ρ₁ : HFName → HFName := fun v ↦ HFName.ofNat (v.idx + (N + 3))
    have hρ₁_inj : Function.Injective ρ₁ := fun a b hab ↦ by
      have hi := congrArg HFName.idx hab
      simp only [ρ₁, HFName.idx_ofNat] at hi
      exact HFName.ext (by omega)
    let env : HFName → M := fun v ↦
      if v.idx < N then e' v else e (HFName.ofNat (v.idx - (N + 3)))
    have hlt_N : ∀ u ∈ S, u.idx < N := fun u hu ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := HFName.idx) hu)
    have hdef : IsDefinablePred M (fun n ↦ ∀ k k' : M, QRSeqIn M n k k' →
        (∀ a : M, HFStructure.mem a k → A.evalIn M (Function.update e i a)) →
          PfIn .tru M (Q.evalIn M (Function.update e' j k'))) := by
      let nVar := HFName.ofNat N
      let kVar := HFName.ofNat (N + 1)
      let k'Var := HFName.ofNat (N + 2)
      have hρ₁i_ne : ρ₁ i ≠ kVar := fun h ↦ by
        have hi := congrArg HFName.idx h
        simp only [ρ₁, kVar, HFName.idx_ofNat] at hi
        omega
      refine (isDefinablePred_def M _).2
        ⟨.all kVar (.all k'Var
          (.imp (qrSeqForm (.var nVar) (.var kVar) (.var k'Var))
            (.imp (.all2 (ρ₁ i) (.var kVar) (renameFormula ρ₁ A))
              (pfForm .tru (Q.subst j (.var k'Var)))))),
        nVar, env, fun n ↦ ?_⟩
      simp only [HFFormula.evalIn_all, HFFormula.evalIn_imp, evalIn_qrSeqForm,
        evalIn_pfForm, HFTerm.evalIn_var]
      refine forall_congr' fun k ↦ forall_congr' fun k' ↦ ?_
      have hnVar : Function.update (Function.update (Function.update env nVar n) kVar k) k'Var k'
          nVar = n := by
        simp [nVar, kVar, k'Var]
      have hkVar : Function.update (Function.update (Function.update env nVar n) kVar k) k'Var k'
          kVar = k := by
        simp [kVar, k'Var]
      have hk'Var : Function.update (Function.update (Function.update env nVar n) kVar k) k'Var k'
          k'Var = k' := by
        simp [k'Var]
      rw [hnVar, hkVar, hk'Var]
      refine imp_congr_right fun _ ↦ imp_congr ?_ ?_
      · rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [hρ₁i_ne])]
        simp only [HFTerm.evalIn_var, hkVar]
        refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
        rw [renameFormula_evalIn]
        exact HFFormula.evalIn_congr M fun u hu ↦ by
          by_cases hui : u = i
          · subst hui; simp
          · have hne_i : ρ₁ u ≠ ρ₁ i := fun h ↦ hui (hρ₁_inj h)
            have hne_0 : ρ₁ u ≠ nVar := fun h ↦ by
              have hi := congrArg HFName.idx h; simp only [ρ₁, nVar, HFName.idx_ofNat] at hi
              omega
            have hne_1 : ρ₁ u ≠ kVar := fun h ↦ by
              have hi := congrArg HFName.idx h; simp only [ρ₁, kVar, HFName.idx_ofNat] at hi
              omega
            have hne_2 : ρ₁ u ≠ k'Var := fun h ↦ by
              have hi := congrArg HFName.idx h; simp only [ρ₁, k'Var, HFName.idx_ofNat] at hi
              omega
            simp only [Function.comp_apply, Function.update_of_ne hne_i,
              Function.update_of_ne hne_2, Function.update_of_ne hne_1,
              Function.update_of_ne hne_0, Function.update_of_ne hui]
            have hnot_lt : ¬ u.idx + (N + 3) < N := by omega
            simp [env, ρ₁, hnot_lt]
      · rw [HFTerm.evalIn_subst, HFTerm.evalIn_var, hk'Var]
        exact iff_of_eq (congrArg (PfIn .tru M) (HFTerm.evalIn_congr M fun u hu ↦ by
          have huQ : u ∈ V₀ := by
            have hsub := supp_vquotFm V₀ (.all2 i (.var j) A)
            rw [hsub] at hu
            exact (Finset.mem_inter.1 hu).2
          have huS : u ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ huQ))
          have huN : u.idx < N := hlt_N u huS
          by_cases huj : u = j
          · subst huj; simp
          · have hne_0 : u ≠ nVar := fun h ↦ by
              have hi := congrArg HFName.idx h; simp only [nVar, HFName.idx_ofNat] at hi; omega
            have hne_1 : u ≠ kVar := fun h ↦ by
              have hi := congrArg HFName.idx h; simp only [kVar, HFName.idx_ofNat] at hi; omega
            have hne_2 : u ≠ k'Var := fun h ↦ by
              have hi := congrArg HFName.idx h; simp only [k'Var, HFName.idx_ofNat] at hi; omega
            simp only [Function.update_of_ne huj, Function.update_of_ne hne_2,
              Function.update_of_ne hne_1, Function.update_of_ne hne_0]
            simp [env, huN]))
    have hind : ∀ n : M, IsOrdIn M n → ∀ k k' : M, QRSeqIn M n k k' →
        (∀ a : M, HFStructure.mem a k → A.evalIn M (Function.update e i a)) →
          PfIn .tru M (Q.evalIn M (Function.update e' j k')) := by
      refine fun n hn ↦ IsOrdIn.strong_induction_of_definable hdef (fun n _ ihN k k' hqr_n hk ↦ ?_)
        hn
      rcases hqr_n.cases with ⟨rfl, rfl⟩ | ⟨m₁, m₂, k₁, k₂, k₁', k₂', hm₁, hm₂, hq₁, hq₂, rfl, rfl⟩
      · have hbase : HFThm .tru ∅ (.all2 i .zero A) :=
          HFThm.complete fun M _ _ _ env' ↦ by simp
        have hconst0 : ∀ v ∈ V₀, IsConstTermIn M (Function.update e' j HFStructure.zero v) := by
          intro v hv
          by_cases hvj : v = j
          · subst hvj; simpa using isConstTermIn_zero
          · simpa [hvj] using hconstV₀ v hv
        have hpf0 := PfIn.vquotFm_of_hfthm (Function.update e' j HFStructure.zero) hconst0 hbase
        have h_eq :
            (vquotFm V₀ (.all2 i .zero A)).evalIn M (Function.update e' j HFStructure.zero) =
              Q.evalIn M (Function.update e' j HFStructure.zero) := by
          dsimp only [Q]
          rw [vquotFm_all2_of_notMem V₀ (by simp) A,
            vquotFm_all2_of_notMem V₀ (by simp [hji.symm]) A]
          simp [vquotTerm_zero, vquotTerm_var, hjV₀]
        rwa [← h_eq]
      · have hk₁_mem : ∀ a : M, HFStructure.mem a k₁ → A.evalIn M (Function.update e i a) :=
          fun a ha ↦ hk a (mem_eats_of_mem k₂ ha)
        have hpf₁ : PfIn .tru M (Q.evalIn M (Function.update e' j k₁')) :=
          ihN m₁ hm₁ k₁ k₁' hq₁ hk₁_mem
        have hk₂_mem : A.evalIn M (Function.update e i k₂) := hk k₂ (mem_eats_self k₁ k₂)
        have hqr_A : ∀ v ∈ insert i V₀,
            QRIn M (Function.update e i k₂ v) (Function.update e' i k₂' v) := by
          intro v hv
          rcases Finset.mem_insert.1 hv with rfl | hv₀
          · simpa using (qrIn_def M k₂ k₂').2 ⟨m₂, hq₂⟩
          · have hvi : v ≠ i := fun h ↦ hiV₀ (h ▸ hv₀)
            simpa [hvi] using hqr v (Finset.mem_sdiff.1 hv₀).1
        have hpfA : PfIn .tru M ((vquotFm (insert i V₀) A).evalIn M (Function.update e' i k₂')) :=
          ih hsuppA hqr_A hk₂_mem
        let av := insert i (insert j (V₀ ∪ A.supp))
        let vj₁ := HFName.freshN av 1
        let vj₂ := HFName.freshN av 2
        have hvj₁ : vj₁ ∉ av := HFName.freshN_notMem av 1
        have hvj₂ : vj₂ ∉ av := HFName.freshN_notMem av 2
        have hvj₁₂ : vj₁ ≠ vj₂ := (HFName.freshN_injective av).ne (by decide)
        simp only [av, Finset.mem_insert, Finset.mem_union, not_or] at hvj₁ hvj₂
        have hvj₁_ne_i : vj₁ ≠ i := hvj₁.1
        have hvj₁_ne_j : vj₁ ≠ j := hvj₁.2.1
        have hvj₁_V₀ : vj₁ ∉ V₀ := hvj₁.2.2.1
        have hvj₁_A : vj₁ ∉ A.supp := hvj₁.2.2.2
        have hvj₂_ne_i : vj₂ ≠ i := hvj₂.1
        have hvj₂_ne_j : vj₂ ≠ j := hvj₂.2.1
        have hvj₂_V₀ : vj₂ ∉ V₀ := hvj₂.2.2.1
        have hvj₂_A : vj₂ ∉ A.supp := hvj₂.2.2.2
        let StepFormula : HFFormula := (HFFormula.all2 i (.var vj₁) A).imp
          ((A.subst i (.var vj₂)).imp (.all2 i (.eats (.var vj₁) (.var vj₂)) A))
        have hstep_thm : HFThm .tru ∅ StepFormula := by
          refine HFThm.complete fun M' _ _ _ env' ↦ ?_
          dsimp only [StepFormula]
          rw [HFFormula.evalIn_imp, HFFormula.evalIn_imp,
            HFFormula.evalIn_all2_of_notMem_supp M' env' (t := .var vj₁)
              (by simp [hvj₁_ne_i.symm]),
            HFFormula.evalIn_subst,
            HFFormula.evalIn_all2_of_notMem_supp M' env' (t := .eats (.var vj₁) (.var vj₂))
              (by simp [hvj₁_ne_i.symm, hvj₂_ne_i.symm]),
            HFTerm.evalIn_eats, HFTerm.evalIn_var, HFTerm.evalIn_var]
          intro hall ha_sub a ha_mem
          rcases mem_eats_iff.1 ha_mem with ha₁ | rfl
          · exact hall a ha₁
          · exact ha_sub
        let V_step := insert vj₁ (insert vj₂ V₀)
        let e_step := Function.update (Function.update e' vj₁ k₁') vj₂ k₂'
        have hk₁'_const : IsConstTermIn M k₁' := ((qrIn_def M k₁ k₁').2 ⟨m₁, hq₁⟩).isConstTermIn
        have hk₂'_const : IsConstTermIn M k₂' := ((qrIn_def M k₂ k₂').2 ⟨m₂, hq₂⟩).isConstTermIn
        have hconst_step : ∀ v ∈ V_step, IsConstTermIn M (e_step v) := by
          intro v hv
          rcases Finset.mem_insert.1 hv with rfl | hv
          · simpa [e_step, hvj₁₂] using hk₁'_const
          · rcases Finset.mem_insert.1 hv with rfl | hv₀
            · simpa [e_step] using hk₂'_const
            · have hvj₁_v : v ≠ vj₁ := fun h ↦ hvj₁_V₀ (h ▸ hv₀)
              have hvj₂_v : v ≠ vj₂ := fun h ↦ hvj₂_V₀ (h ▸ hv₀)
              simpa [e_step, hvj₁_v, hvj₂_v] using hconstV₀ v hv₀
        have hpf_step := PfIn.vquotFm_of_hfthm e_step hconst_step hstep_thm
        dsimp only [StepFormula] at hpf_step
        rw [vquotFm_imp, vquotFm_imp, evalIn_qImp, evalIn_qImp] at hpf_step
        have heq₁ : (vquotFm V_step (.all2 i (.var vj₁) A)).evalIn M e_step =
            Q.evalIn M (Function.update e' j k₁') := by
          dsimp only [Q]
          rw [vquotFm_all2_of_notMem V_step (by simp [hvj₁_ne_i.symm]) A,
            vquotFm_all2_of_notMem V₀ (by simp [hji.symm]) A]
          simp only [evalIn_qAll, evalIn_qImp, evalIn_qMem, evalIn_qBVar, HFTerm.evalIn_ofNat,
            vquotTerm_var]
          have hvj₁_mem : vj₁ ∈ V_step := Finset.mem_insert_self _ _
          have he₁_vj₁ : e_step vj₁ = k₁' := by simp [e_step, hvj₁₂]
          simp only [hvj₁_mem, ↓reduceIte, hjV₀, HFTerm.evalIn_var, he₁_vj₁, Function.update_self]
          refine congrArg qAllIn (congrArg (qImpIn _) ?_)
          refine vquotDBFormula_evalIn_congr_on_fvars fun v hv ↦ ?_
          rw [DBFormula.fvars_abst, Finset.mem_sdiff, Finset.mem_singleton] at hv
          have hvA : v ∈ A.supp := by rw [HFFormula.supp_def]; exact hv.1
          have hvn1 : v ≠ vj₁ := fun h ↦ hvj₁_A (h ▸ hvA)
          have hvn2 : v ≠ vj₂ := fun h ↦ hvj₂_A (h ▸ hvA)
          have hvnj : v ≠ j := fun h ↦ hjA (h ▸ hvA)
          refine ⟨by simp [V_step, hvn1, hvn2], fun _ ↦ ?_⟩
          simp [e_step, hvn1, hvn2, hvnj]
        have heq₂ : (vquotFm V_step (A.subst i (.var vj₂))).evalIn M e_step =
            (vquotFm (insert i V₀) A).evalIn M (Function.update e' i k₂') := by
          have hvj₂Vs : vj₂ ∈ V_step :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          refine vquotFm_subst_var_evalIn (Finset.mem_insert_self i V₀) hvj₂Vs hvj₂_A
            (by simp [e_step]) fun v hv hvi ↦ ?_
          have hvn1 : v ≠ vj₁ := fun h ↦ hvj₁_A (h ▸ hv)
          have hvn2 : v ≠ vj₂ := fun h ↦ hvj₂_A (h ▸ hv)
          refine ⟨by simp [V_step, hvi, hvn1, hvn2], fun _ ↦ ?_⟩
          simp [e_step, hvn1, hvn2, hvi]
        have heq₃ : (vquotFm V_step (.all2 i (.eats (.var vj₁) (.var vj₂)) A)).evalIn M e_step =
            Q.evalIn M (Function.update e' j (qEatsIn k₁' k₂')) := by
          dsimp only [Q]
          rw [vquotFm_all2_of_notMem V_step (by simp [hvj₁_ne_i.symm, hvj₂_ne_i.symm]) A,
            vquotFm_all2_of_notMem V₀ (by simp [hji.symm]) A]
          simp only [evalIn_qAll, evalIn_qImp, evalIn_qMem, evalIn_qBVar, HFTerm.evalIn_ofNat,
            vquotTerm_eats, vquotTerm_var, evalIn_qEats]
          have hvj₁_mem : vj₁ ∈ V_step := Finset.mem_insert_self _ _
          have hvj₂_mem : vj₂ ∈ V_step :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have he₁_vj₁ : e_step vj₁ = k₁' := by simp [e_step, hvj₁₂]
          have he₁_vj₂ : e_step vj₂ = k₂' := by simp [e_step]
          simp only [hvj₁_mem, hvj₂_mem, ↓reduceIte, hjV₀, HFTerm.evalIn_var, he₁_vj₁, he₁_vj₂,
            Function.update_self]
          refine congrArg qAllIn (congrArg (qImpIn _) ?_)
          refine vquotDBFormula_evalIn_congr_on_fvars fun v hv ↦ ?_
          rw [DBFormula.fvars_abst, Finset.mem_sdiff, Finset.mem_singleton] at hv
          have hvA : v ∈ A.supp := by rw [HFFormula.supp_def]; exact hv.1
          have hvn1 : v ≠ vj₁ := fun h ↦ hvj₁_A (h ▸ hvA)
          have hvn2 : v ≠ vj₂ := fun h ↦ hvj₂_A (h ▸ hvA)
          have hvnj : v ≠ j := fun h ↦ hjA (h ▸ hvA)
          refine ⟨by simp [V_step, hvn1, hvn2], fun _ ↦ ?_⟩
          simp [e_step, hvn1, hvn2, hvnj]
        rw [heq₁, heq₂, heq₃] at hpf_step
        exact PfIn.mp (PfIn.mp hpf_step hpf₁) hpfA
    obtain ⟨n, hqn⟩ := (qrIn_def M (e j) (e' j)).1 (hqr j hjV)
    have hpf_res := hind n hqn.isOrdIn (e j) (e' j) hqn hev_all
    have h_eq : Q.evalIn M (Function.update e' j (e' j)) =
        (vquotFm V (.all2 i (.var j) A)).evalIn M e' := by
      rw [Function.update_eq_self]
      refine vquotFm_evalIn_congr_on_supp fun v hv ↦ ?_
      rw [HFFormula.supp_all2, Finset.mem_sdiff, Finset.mem_singleton] at hv
      refine ⟨by simp [V₀, hv.2], fun _ ↦ rfl⟩
    rwa [← h_eq]

/-- Paulson's `eqn:star` (`logic-paper.tex` line 574): every $\Sigma$-sentence `A` provably implies
its internal provability `pfForm extraAxiom (quotFm A)`. -/
theorem sigma_completeness (extraAxiom : HFFormula) {A : HFFormula}
    (hsigma : IsSigma extraAxiom A) (hground : A.IsGround) :
    HFThm extraAxiom ∅ (A.imp (pfForm extraAxiom (quotFm A))) := by
  obtain ⟨B, hB_strict, hB_supp, hiff⟩ := (isSigma_def extraAxiom A).1 hsigma
  have hB_gr : B.IsGround :=
    (HFFormula.isGround_iff B).2
      (Finset.subset_empty.1 (hB_supp.trans ((HFFormula.isGround_iff A).1 hground).le))
  have hB_star : HFThm extraAxiom ∅ (B.imp (pfForm extraAxiom (quotFm B))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_pfForm]
    intro hBe
    have hpf : PfIn .tru M ((vquotFm ∅ B).evalIn M e) :=
      sigma_completeness_vquot hB_strict
        (by rw [(HFFormula.isGround_iff B).1 hB_gr])
        (fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)) hBe
    rw [← quotFm_def] at hpf
    exact PfIn.of_tru hpf
  have hAB : HFThm extraAxiom ∅ (A.imp B) := HFThm.iff_mp hiff
  have hBA : HFThm extraAxiom ∅ (B.imp A) := HFThm.iff_mpr hiff
  have hPfBA : HFThm extraAxiom ∅
      ((pfForm extraAxiom (quotFm B)).imp (pfForm extraAxiom (quotFm A))) :=
    (hbl2_quot extraAxiom extraAxiom B A).mp' (hbl1 extraAxiom (B.imp A) hBA)
  exact HFThm.imp_trans_rule (HFThm.imp_trans_rule hPfBA hB_star) hAB

/-- Modus ponens rule form of `sigma_completeness`: if `H ⊢ A` for a $\Sigma$-sentence `A`,
then `H ⊢ pfForm extraAxiom (quotFm A)`. -/
theorem sigma_completeness_imp {extraAxiom : HFFormula} {H : Set HFFormula} {A : HFFormula}
    (hsigma : IsSigma extraAxiom A) (hground : A.IsGround) (hA : HFThm extraAxiom H A) :
    HFThm extraAxiom H (pfForm extraAxiom (quotFm A)) :=
  ((sigma_completeness extraAxiom hsigma hground).mono (Set.empty_subset H)).mp' hA

/-- Pure-HF $\Sigma$-completeness lifted to arbitrary `outerExtra` and `extraAxiom`. -/
theorem sigma_completeness_tru (outerExtra extraAxiom : HFFormula) {A : HFFormula}
    (hsigma : IsSigma .tru A) (hground : A.IsGround) :
    HFThm outerExtra ∅ (A.imp (pfForm extraAxiom (quotFm A))) := by
  have h_tru : HFThm outerExtra ∅ (A.imp (pfForm .tru (quotFm A))) :=
    HFThm.of_tru (sigma_completeness .tru hsigma hground)
  have h_lift : HFThm outerExtra ∅
      ((pfForm .tru (quotFm A)).imp (pfForm extraAxiom (quotFm A))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_pfForm]
    exact PfIn.of_tru
  exact HFThm.imp_trans_rule h_lift h_tru

end SigmaCompleteness

end Papers.arxiv_2104_14260
