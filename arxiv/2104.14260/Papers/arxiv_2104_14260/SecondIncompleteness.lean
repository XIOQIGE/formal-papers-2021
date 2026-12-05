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

public import Papers.arxiv_2104_14260.FirstIncompleteness
public import Papers.arxiv_2104_14260.CodedSigmaCompleteness

/-!
# Gödel's Second Incompleteness Theorem, Löb's Theorem, and Third Derivability Condition

Formalizes Paulson's Section 6 (``, `logic-paper.tex` lines 563–577) derivability
conditions, Löb's theorem, Gödel's Second Incompleteness Theorem, pure-HF consistency, and
non-vacuity instantiations, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. `hbl3` (`HBL3`, `logic-paper.tex` line 571):
   `∅ ⊢ PfP ⌜A⌝ → PfP ⌜PfP ⌜A⌝⌝`, together with `hbl3_general` (arbitrary `outerExtra` and
   `targetExtra` via `PfIn.of_tru`) and the rule form `hbl3_imp`.
2. `loeb_formalized` and `loeb_thm` (Löb's theorem):
   `∅ ⊢ PfP ⌜PfP ⌜A⌝ → A⌝ → PfP ⌜A⌝` and `∅ ⊢ PfP ⌜A⌝ → A` implies `∅ ⊢ A` for every
   `A : HFFormula` (without `A.IsGround` and without `extraAxiom` soundness in `HFSet`), plus
   `hfthm_of_pf_imp` and `loeb_iff`.
3. `goedel_II` and `goedel_II_formalized`:
   assuming only consistency `¬ HFThm extraAxiom ∅ .fls`, `¬ HFThm extraAxiom ∅ ¬PfP ⌜⊥⌝`,
   together with its internalized form `∅ ⊢ ¬PfP ⌜⊥⌝ → ¬PfP ⌜¬PfP ⌜⊥⌝⌝`, sound specializations
   `goedel_II_of_model` / `goedel_II_of_sound`, and `goedel_II_pf_con_iff_pf_fls`.
4. `not_hfthm_fls_tru`, `goedel_II_tru`, `goedel_I_II_tru`:
   unconditional pure-HF consistency, Second Incompleteness Theorem, and unified First and Second
   Incompleteness Theorems (`extraAxiom = .tru`).
5. Non-vacuity and Footnote 2 necessity (`consistent_pf_tru_fls`, `omega_inconsistent_pf_fls`,
   `goedel_II_pf_tru_fls`, `not_pf_quot_imp_hfthm_pf_tru_fls`):
   taking `extraAxiom = pfForm .tru (quotFm .fls)` yields a consistent theory (`¬ ∅ ⊢ ⊥`) to
   which `goedel_II` applies, yet which derives its own internal inconsistency (`∅ ⊢ PfP ⌜⊥⌝`),
   demonstrating that Paulson Footnote 2 (`extraAxiom` validity in `HFSet`) is indispensable for
   `pf_quot_imp_hfthm` and `goedel_I` even under consistency.

## Main declarations

* `Papers.arxiv_2104_14260.hbl3_general`, `Papers.arxiv_2104_14260.hbl3`,
  `Papers.arxiv_2104_14260.hbl3_imp`: third Hilbert–Bernays derivability condition (`HBL3`).
* `Papers.arxiv_2104_14260.loeb_formalized`, `Papers.arxiv_2104_14260.loeb_thm`,
  `Papers.arxiv_2104_14260.hfthm_of_pf_imp`, `Papers.arxiv_2104_14260.loeb_iff`:
  formalized and rule forms of Löb's theorem.
* `Papers.arxiv_2104_14260.goedel_II`, `Papers.arxiv_2104_14260.goedel_II_formalized`,
  `Papers.arxiv_2104_14260.goedel_II_of_model`, `Papers.arxiv_2104_14260.goedel_II_of_sound`:
  Gödel's Second Incompleteness Theorem and its formalized counterpart.
* `Papers.arxiv_2104_14260.not_hfthm_fls_tru`, `Papers.arxiv_2104_14260.goedel_II_tru`,
  `Papers.arxiv_2104_14260.goedel_I_II_tru`: pure-HF consistency and combined incompleteness.
* `Papers.arxiv_2104_14260.consistent_pf_tru_fls`,
  `Papers.arxiv_2104_14260.omega_inconsistent_pf_fls`,
  `Papers.arxiv_2104_14260.goedel_II_pf_tru_fls`,
  `Papers.arxiv_2104_14260.not_pf_quot_imp_hfthm_pf_tru_fls`:
  consistent $\omega$-inconsistent instantiation demonstrating necessity of Paulson Footnote 2.

## Source correspondence

* `logic-paper.tex`:
  - Section 3 (``, lines 340–345, Footnote 2): truth requirement on
    `extraAxiom`.
  - Section 6 (``, lines 563–577): `hbl3` (`HBL3`), `loeb_thm`, `goedel_II`, and
    `goedel_I_II_tru`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Third Hilbert–Bernays Derivability Condition (`HBL3`) -/

/-- Lift pure-HF internal provability `pfForm .tru t` to any `extraAxiom` inside `HFThm`. -/
theorem pfForm_of_tru_imp (outerExtra extraAxiom : HFFormula) (t : HFTerm) :
    HFThm outerExtra ∅ ((pfForm .tru t).imp (pfForm extraAxiom t)) := by
  refine HFThm.complete fun M _ _ _ e ↦ ?_
  simp only [HFFormula.evalIn_imp, evalIn_pfForm]
  exact PfIn.of_tru

/-- Generalized third Hilbert–Bernays derivability condition (`HBL3`) lifted across arbitrary
outer and target extra axioms via `sigma_completeness_tru` and `PfIn.of_tru`. -/
theorem hbl3_general (outerExtra innerExtra targetExtra A : HFFormula) :
    HFThm outerExtra ∅
      ((pfForm innerExtra (quotFm A)).imp
        (pfForm targetExtra (quotFm (pfForm innerExtra (quotFm A))))) := by
  have hgr : (pfForm innerExtra (quotFm A)).IsGround := by
    simp [HFFormula.isGround_iff]
  exact sigma_completeness_tru outerExtra targetExtra
    (isSigma_pfForm .tru innerExtra (quotFm A)) hgr

/-- Third Hilbert–Bernays derivability condition (`HBL3`, `logic-paper.tex` line 571):
`∅ ⊢ PfP ⌜A⌝ → PfP ⌜PfP ⌜A⌝⌝`, without assuming `extraAxiom` holds in `HFSet`. -/
theorem hbl3 (extraAxiom A : HFFormula) :
    HFThm extraAxiom ∅
      ((pfForm extraAxiom (quotFm A)).imp
        (pfForm extraAxiom (quotFm (pfForm extraAxiom (quotFm A))))) :=
  hbl3_general extraAxiom extraAxiom extraAxiom A

/-- Rule form of `hbl3` under an arbitrary hypothesis set `H`:
if `H ⊢ PfP ⌜A⌝`, then `H ⊢ PfP ⌜PfP ⌜A⌝⌝`. -/
theorem hbl3_imp {extraAxiom : HFFormula} {H : Set HFFormula} {A : HFFormula}
    (h : HFThm extraAxiom H (pfForm extraAxiom (quotFm A))) :
    HFThm extraAxiom H (pfForm extraAxiom (quotFm (pfForm extraAxiom (quotFm A)))) :=
  ((hbl3 extraAxiom A).mono (Set.empty_subset H)).mp' h

/-! ### Part 2: Löb's Theorem (`loeb_formalized`, `loeb_thm`) -/

/-- Formalized Löb's theorem: `∅ ⊢ PfP ⌜PfP ⌜A⌝ → A⌝ → PfP ⌜A⌝` for every formula `A`,
requiring neither `A.IsGround` nor validity of `extraAxiom` in `HFSet`. -/
theorem loeb_formalized (extraAxiom A : HFFormula) :
    HFThm extraAxiom ∅
      ((pfForm extraAxiom (quotFm ((pfForm extraAxiom (quotFm A)).imp A))).imp
        (pfForm extraAxiom (quotFm A))) := by
  let i : HFName := HFName.fresh A.supp
  let α : HFFormula := (pfForm extraAxiom (.var i)).imp A
  obtain ⟨δ, hdiag, _⟩ := diagonal extraAxiom α i
  have hsub : α.subst i (quotFm δ) = (pfForm extraAxiom (quotFm δ)).imp A := by
    dsimp only [α]
    rw [HFFormula.subst_imp, subst_pfForm, HFTerm.subst_var_self,
      HFFormula.subst_eq_self_of_notMem_supp (HFName.fresh_notMem A.supp)]
  rw [hsub] at hdiag
  have h1 :
      HFThm extraAxiom ∅
        ((pfForm extraAxiom (quotFm δ)).imp
          (pfForm extraAxiom (quotFm ((pfForm extraAxiom (quotFm δ)).imp A)))) :=
    (hbl2_quot extraAxiom extraAxiom δ ((pfForm extraAxiom (quotFm δ)).imp A)).mp'
      (hbl1 extraAxiom _ (HFThm.iff_mp hdiag))
  have h2 :
      HFThm extraAxiom ∅
        ((pfForm extraAxiom (quotFm ((pfForm extraAxiom (quotFm δ)).imp A))).imp
          ((pfForm extraAxiom (quotFm (pfForm extraAxiom (quotFm δ)))).imp
            (pfForm extraAxiom (quotFm A)))) :=
    hbl2_quot extraAxiom extraAxiom (pfForm extraAxiom (quotFm δ)) A
  have h3 :
      HFThm extraAxiom ∅
        ((pfForm extraAxiom (quotFm δ)).imp
          ((pfForm extraAxiom (quotFm (pfForm extraAxiom (quotFm δ)))).imp
            (pfForm extraAxiom (quotFm A)))) :=
    HFThm.imp_trans_rule h2 h1
  have hδA :
      HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm δ)).imp (pfForm extraAxiom (quotFm A))) :=
    ((HFThm.axS extraAxiom ∅ _ _ _).mp' h3).mp' (hbl3 extraAxiom δ)
  have htrans :
      HFThm extraAxiom ∅
        (((pfForm extraAxiom (quotFm A)).imp A).imp ((pfForm extraAxiom (quotFm δ)).imp A)) :=
    HFThm.deduction
      (HFThm.imp_trans_rule (HFThm.hyp (Set.mem_insert _ _)) (hδA.mono (Set.empty_subset _)))
  have hPtrans :
      HFThm extraAxiom ∅
        ((pfForm extraAxiom (quotFm ((pfForm extraAxiom (quotFm A)).imp A))).imp
          (pfForm extraAxiom (quotFm ((pfForm extraAxiom (quotFm δ)).imp A)))) :=
    (hbl2_quot extraAxiom extraAxiom _ _).mp' (hbl1 extraAxiom _ htrans)
  have hPmpr :
      HFThm extraAxiom ∅
        ((pfForm extraAxiom (quotFm ((pfForm extraAxiom (quotFm δ)).imp A))).imp
          (pfForm extraAxiom (quotFm δ))) :=
    (hbl2_quot extraAxiom extraAxiom _ _).mp' (hbl1 extraAxiom _ (HFThm.iff_mpr hdiag))
  exact HFThm.imp_trans_rule hδA (HFThm.imp_trans_rule hPmpr hPtrans)

/-- Löb's theorem: if `∅ ⊢ PfP ⌜A⌝ → A`, then `∅ ⊢ A`, for every formula `A` and arbitrary
`extraAxiom`. -/
theorem loeb_thm {extraAxiom A : HFFormula}
    (h : HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm A)).imp A)) :
    HFThm extraAxiom ∅ A :=
  h.mp' ((loeb_formalized extraAxiom A).mp' (hbl1 extraAxiom _ h))

/-- Implication-from-provability elimination rule (alias of `loeb_thm`):
`∅ ⊢ PfP ⌜A⌝ → A` implies `∅ ⊢ A`. -/
theorem hfthm_of_pf_imp {extraAxiom A : HFFormula}
    (h : HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm A)).imp A)) :
    HFThm extraAxiom ∅ A :=
  loeb_thm h

/-- Löb's equivalence: `∅ ⊢ PfP ⌜A⌝ → A` holds iff `∅ ⊢ A`. -/
theorem loeb_iff (extraAxiom A : HFFormula) :
    HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm A)).imp A) ↔ HFThm extraAxiom ∅ A :=
  ⟨loeb_thm, HFThm.imp_of_right (pfForm extraAxiom (quotFm A))⟩

/-- Assuming consistency `¬ ∅ ⊢ ⊥`, `∅ ⊢ PfP ⌜⊥⌝ → ⊥` is unprovable. -/
theorem pf_imp_fls_absurd {extraAxiom : HFFormula} (hcon : ¬ HFThm extraAxiom ∅ .fls) :
    ¬ HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm .fls)).imp .fls) :=
  fun h ↦ hcon (loeb_thm h)

/-! ### Part 3: Gödel's Second Incompleteness Theorem (`goedel_II`, `goedel_II_formalized`) -/

/-- Gödel's Second Incompleteness Theorem (`logic-paper.tex` Section 6): assuming only consistency
`¬ HFThm extraAxiom ∅ .fls` (without requiring `extraAxiom` to hold in `HFSet`), the consistency
statement `(pfForm extraAxiom (quotFm .fls)).neg` is unprovable from `∅`. -/
theorem goedel_II {extraAxiom : HFFormula} (hcon : ¬ HFThm extraAxiom ∅ .fls) :
    ¬ HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm .fls)).neg := by
  intro h
  have himp : HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm .fls)).imp .fls) :=
    HFThm.deduction
      (HFThm.neg_elim (h.mono (Set.empty_subset _)) (HFThm.hyp (Set.mem_insert _ _)))
  exact hcon (loeb_thm himp)

/-- Internalized provability equivalence for the consistency sentence:
`∅ ⊢ PfP ⌜¬PfP ⌜⊥⌝⌝ ↔ PfP ⌜⊥⌝`. -/
theorem goedel_II_pf_con_iff_pf_fls (extraAxiom : HFFormula) :
    HFThm extraAxiom ∅
      ((pfForm extraAxiom (quotFm (pfForm extraAxiom (quotFm .fls)).neg)).iff
        (pfForm extraAxiom (quotFm .fls))) := by
  let pfFls : HFFormula := pfForm extraAxiom (quotFm .fls)
  let con : HFFormula := pfFls.neg
  have h_to_imp : HFThm extraAxiom ∅ (con.imp (pfFls.imp .fls)) :=
    HFThm.deduction (HFThm.deduction
      (HFThm.neg_elim (HFThm.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (HFThm.hyp (Set.mem_insert _ _))))
  have h_pf_imp :
      HFThm extraAxiom ∅
        ((pfForm extraAxiom (quotFm con)).imp (pfForm extraAxiom (quotFm (pfFls.imp .fls)))) :=
    (hbl2_quot extraAxiom extraAxiom _ _).mp' (hbl1 extraAxiom _ h_to_imp)
  have hmp : HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm con)).imp pfFls) :=
    HFThm.imp_trans_rule (loeb_formalized extraAxiom .fls) h_pf_imp
  have hmpr : HFThm extraAxiom ∅ (pfFls.imp (pfForm extraAxiom (quotFm con))) :=
    (hbl2_quot extraAxiom extraAxiom .fls con).mp'
      (hbl1 extraAxiom _ (HFThm.efq extraAxiom ∅ con))
  exact HFThm.iff_intro hmp hmpr

/-- Formalized Gödel's Second Incompleteness Theorem:
`∅ ⊢ ¬PfP ⌜⊥⌝ → ¬PfP ⌜¬PfP ⌜⊥⌝⌝`. -/
theorem goedel_II_formalized (extraAxiom : HFFormula) :
    HFThm extraAxiom ∅
      ((pfForm extraAxiom (quotFm .fls)).neg.imp
        (pfForm extraAxiom (quotFm (pfForm extraAxiom (quotFm .fls)).neg)).neg) := by
  let pfFls : HFFormula := pfForm extraAxiom (quotFm .fls)
  let con : HFFormula := pfFls.neg
  have h_pf_fls : HFThm extraAxiom ∅ ((pfForm extraAxiom (quotFm con)).imp pfFls) :=
    HFThm.iff_mp (goedel_II_pf_con_iff_pf_fls extraAxiom)
  refine HFThm.deduction (HFThm.neg_intro ?_)
  have h1 : HFThm extraAxiom (insert (pfForm extraAxiom (quotFm con)) (insert con ∅))
      (pfForm extraAxiom (quotFm con)) :=
    HFThm.hyp (Set.mem_insert _ _)
  have h2 : HFThm extraAxiom (insert (pfForm extraAxiom (quotFm con)) (insert con ∅)) con :=
    HFThm.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact HFThm.neg_elim h2 ((h_pf_fls.mono (Set.empty_subset _)).mp' h1)

/-- Model-sound specialization of Gödel's Second Incompleteness Theorem: if `extraAxiom` holds
in some `IsHFModel M`, then `¬ HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm .fls)).neg`. -/
theorem goedel_II_of_model (M : Type*) [HFStructure M] [IsHFModel M]
    {extraAxiom : HFFormula} (hexM : ∀ e' : HFName → M, extraAxiom.evalIn M e') :
    ¬ HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm .fls)).neg :=
  goedel_II (not_hfthm_fls_of_model M hexM)

/-- Standard-model specialization of Gödel's Second Incompleteness Theorem: if `extraAxiom` holds
in `HFSet`, then `¬ HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm .fls)).neg`. -/
theorem goedel_II_of_sound {extraAxiom : HFFormula}
    (hextra : ∀ e' : HFName → HFSet, extraAxiom.evalIn HFSet e') :
    ¬ HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm .fls)).neg :=
  goedel_II (not_hfthm_fls_of_sound hextra)

/-! ### Part 4: Pure-HF Consistency and Combined Incompleteness (`extraAxiom = .tru`) -/

/-- Consistency of pure HF (`extraAxiom = .tru`): `¬ HFThm .tru ∅ .fls`. -/
theorem not_hfthm_fls_tru : ¬ HFThm .tru ∅ .fls :=
  not_hfthm_fls_of_sound fun _ ↦ by simp

/-- Pure-HF specialization of Gödel's Second Incompleteness Theorem (`extraAxiom = .tru`). -/
theorem goedel_II_tru : ¬ HFThm .tru ∅ (pfForm .tru (quotFm .fls)).neg :=
  goedel_II not_hfthm_fls_tru

/-- Unified pure-HF First and Second Incompleteness Theorems (`extraAxiom = .tru`), combining
consistency `not_hfthm_fls_tru`, Gödel's Second Incompleteness Theorem `goedel_II_tru`, and
Gödel's First Incompleteness Theorem `goedel_I_tru`. -/
theorem goedel_I_II_tru :
    ¬ HFThm .tru ∅ .fls ∧
    ¬ HFThm .tru ∅ (pfForm .tru (quotFm .fls)).neg ∧
    ∃ δ : HFFormula,
      HFThm .tru ∅ (δ.iff (pfForm .tru (quotFm δ)).neg) ∧
      ¬ HFThm .tru ∅ δ ∧
      ¬ HFThm .tru ∅ δ.neg ∧
      (∀ e : HFName → HFSet, δ.evalIn HFSet e) ∧
      δ.IsGround :=
  ⟨not_hfthm_fls_tru, goedel_II_tru, goedel_I_tru⟩

/-! ### Part 5: Non-Vacuity and Consistent $\omega$-Inconsistent Counterexample -/

/-- Ground extra axioms can be moved into the hypothesis set of pure-HF derivations:
if `E.IsGround` and `HFThm E H A`, then `HFThm .tru (insert E H) A`. -/
theorem hfthm_insert_extra_of_isGround {E : HFFormula} (hE : E.IsGround)
    {H : Set HFFormula} {A : HFFormula} (h : HFThm E H A) :
    HFThm .tru (insert E H) A := by
  induction h with
  | @hyp H₀ B hB => exact .hyp (Set.mem_insert_of_mem E hB)
  | extra H₀ => exact .hyp (Set.mem_insert E H₀)
  | bool H₀ hB => exact .bool (insert E H₀) hB
  | eq H₀ hB => exact .eq (insert E H₀) hB
  | spec H₀ hB => exact .spec (insert E H₀) hB
  | hf H₀ hB => exact .hf (insert E H₀) hB
  | ind H₀ hB => exact .ind (insert E H₀) hB
  | @mp H₁ H₂ C D _ _ ih₁ ih₂ =>
    exact (HFThm.mp ih₁ ih₂).mono fun x hx ↦ by
      simp only [Set.mem_union, Set.mem_insert_iff] at hx ⊢
      tauto
  | @exists_intro H₀ C D i _ hiD hiH ih =>
    refine .exists_intro i ih hiD fun G hG ↦ ?_
    rcases Set.mem_insert_iff.1 hG with rfl | hGH₀
    · rw [(HFFormula.isGround_iff G).1 hE]
      exact Finset.notMem_empty i
    · exact hiH G hGH₀

/-- Implicational form of `hfthm_insert_extra_of_isGround`: for a sentence `E`,
`HFThm E ∅ A` implies `HFThm .tru ∅ (E.imp A)`. -/
theorem hfthm_imp_of_extra_isGround {E A : HFFormula} (hE : E.IsGround)
    (h : HFThm E ∅ A) : HFThm .tru ∅ (E.imp A) :=
  HFThm.deduction (hfthm_insert_extra_of_isGround hE h)

/-- Consistency of `HF + PfP_tru ⌜⊥⌝`: adding `pfForm .tru (quotFm .fls)` as `extraAxiom`
yields a consistent theory (by `goedel_II_tru`). -/
theorem consistent_pf_tru_fls : ¬ HFThm (pfForm .tru (quotFm .fls)) ∅ .fls := by
  intro h
  have hgr : (pfForm .tru (quotFm .fls)).IsGround := by
    simp [HFFormula.isGround_iff]
  exact goedel_II_tru (HFThm.neg_intro (hfthm_insert_extra_of_isGround hgr h))

/-- `ω`-inconsistency of `HF + PfP_tru ⌜⊥⌝`: although `HF + PfP_tru ⌜⊥⌝` is consistent, it
derives its own internal inconsistency `pfForm (pfForm .tru (quotFm .fls)) (quotFm .fls)`. -/
theorem omega_inconsistent_pf_fls :
    HFThm (pfForm .tru (quotFm .fls)) ∅
      (pfForm (pfForm .tru (quotFm .fls)) (quotFm .fls)) :=
  (pfForm_of_tru_imp (pfForm .tru (quotFm .fls))
    (pfForm .tru (quotFm .fls)) (quotFm .fls)).mp'
    (HFThm.extra ∅)

/-- Instantiation of Gödel's Second Incompleteness Theorem on the consistent `ω`-inconsistent
extension `extraAxiom = pfForm .tru (quotFm .fls)`. -/
theorem goedel_II_pf_tru_fls :
    ¬ HFThm (pfForm .tru (quotFm .fls)) ∅
      (pfForm (pfForm .tru (quotFm .fls)) (quotFm .fls)).neg :=
  goedel_II consistent_pf_tru_fls

/-- `pfForm .tru (quotFm .fls)` fails in the standard model `HFSet`, witnessing that
`consistent_pf_tru_fls` is a genuinely non-standard consistent theory. -/
theorem not_evalIn_hfSet_pf_tru_fls (e : HFName → HFSet) :
    ¬ (pfForm .tru (quotFm .fls)).evalIn HFSet e := by
  intro h
  rw [evalIn_pfForm, HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm .fls) e defaultEnv] at h
  obtain ⟨B, hB, hEq⟩ := pfIn_hfSet_iff.1 h
  obtain rfl : HFFormula.fls = B := (evalIn_quotFm_inj HFSet defaultEnv).1 hEq
  exact not_hfthm_fls_tru hB

/-- Necessity of Paulson's Footnote 2 (`extraAxiom` validity in `HFSet`): for the consistent
extension `extraAxiom = pfForm .tru (quotFm .fls)`, `pf_quot_imp_hfthm` genuinely fails
(witnessed by `A = .fls`). -/
theorem not_pf_quot_imp_hfthm_pf_tru_fls :
    ¬ (∀ A : HFFormula,
      HFThm (pfForm .tru (quotFm .fls)) ∅
        (pfForm (pfForm .tru (quotFm .fls)) (quotFm A)) →
      HFThm (pfForm .tru (quotFm .fls)) ∅ A) :=
  fun h ↦ consistent_pf_tru_fls (h .fls omega_inconsistent_pf_fls)

end Papers.arxiv_2104_14260
