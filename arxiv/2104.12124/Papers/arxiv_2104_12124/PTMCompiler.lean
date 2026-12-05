module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.ProbabilisticTM
public import TauCeti.Computability.SingleOracle.Primrec

import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Single-Oracle Code Compilation to Gill Probabilistic Turing Machines

This module compiles any single-oracle partial recursive code `c : TauCeti.Oracle.Single.Code`
into a genuine one-tape Gill probabilistic Turing machine computing the induced random function
(`isComputableRandomFunction_of_singleOracleCode`), completing the machine-to-algebra bridge for
Proposition 1 (`Arit.tex`, lines 320–322) of Antonelli, Dal Lago, and Pistone,
*On Measure Quantifiers in First-Order Arithmetic (Long Version)* (`arXiv:2104.12124v1`).

## Main declarations

- `Papers.arxiv_2104_12124.isComputableRandomFunction_of_singleOracleCode`: compiler from
  `TauCeti.Oracle.Single.Code` to `ProbabilisticTM`.

## Source correspondence

Corresponds to Proposition 1 (``, `Arit.tex`, lines 320–322,
`arXiv:2104.12124v1`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12124

open scoped ENNReal

section SingleOracleToPTM

private def bitToNat (b : Bool) : ℕ := if b then 1 else 0

private def checkPrefix (c : TauCeti.Oracle.Single.Code) (n : ℕ) (t : List Bool) : Option ℕ :=
  (TauCeti.Oracle.Single.Code.evaln (fun z ↦ (t.map bitToNat)[z]?) t.length c n).map (·.output)

private lemma primrec_checkPrefix (c : TauCeti.Oracle.Single.Code) : Primrec₂ (checkPrefix c) := by
  have hbit : Primrec bitToNat :=
    Primrec.ite (PrimrecRel.comp Primrec.eq .id (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have hmap : Primrec (fun p : ℕ × List Bool ↦ p.2.map bitToNat) :=
    Primrec.list_map Primrec.snd (hbit.comp Primrec.snd).to₂
  have hev := TauCeti.Oracle.Single.Code.primrec_evaln_list.comp
    (Primrec.pair hmap (Primrec.pair (Primrec.list_length.comp Primrec.snd)
      (Primrec.pair (Primrec.const c) Primrec.fst)))
  exact (Primrec.option_map hev
    (TauCeti.Oracle.Single.Code.Halt.primrec_output.comp Primrec.snd).to₂).to₂

private lemma checkPrefix_nil (c : TauCeti.Oracle.Single.Code) (n : ℕ) :
    checkPrefix c n [] = none := by simp [checkPrefix, TauCeti.Oracle.Single.Code.evaln_zero]

private lemma checkPrefix_append_of_eq_some {c : TauCeti.Oracle.Single.Code} {n : ℕ}
    {t : List Bool} {y : ℕ} (u : List Bool) (h : checkPrefix c n t = some y) :
    checkPrefix c n (t ++ u) = some y := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  have huse := TauCeti.Oracle.Single.Code.evaln_use_le hd
  have heq : Set.EqOn (fun z ↦ (t.map bitToNat)[z]?)
      (fun z ↦ ((t ++ u).map bitToNat)[z]?) (Set.Iio d.use) := fun z hz ↦ by
    dsimp only
    rw [List.map_append, List.getElem?_append_left
      (by simp only [List.length_map]; exact lt_of_lt_of_le hz huse)]
  have hd' := TauCeti.Oracle.Single.Code.evaln_mono (Nat.le_add_right t.length u.length)
    (TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd heq)
  simp only [checkPrefix, List.length_append, hd', Option.map_some]

private noncomputable def oracleMass (c : TauCeti.Oracle.Single.Code) (n y : ℕ) :
    ℕ → List Bool → ℝ≥0∞
  | 0, _ => 0
  | L + 1, t => match checkPrefix c n t with
      | some y' => if y' = y then 1 else 0
      | none => (2 : ℝ≥0∞)⁻¹ * oracleMass c n y L (t ++ [false]) +
                (2 : ℝ≥0∞)⁻¹ * oracleMass c n y L (t ++ [true])

private lemma oracleMass_le_one (c : TauCeti.Oracle.Single.Code) (n y : ℕ) :
    ∀ (L : ℕ) (t : List Bool), oracleMass c n y L t ≤ 1
  | 0, _ => zero_le
  | L + 1, t => by
    rcases h : checkPrefix c n t with _ | y'
    · simp only [oracleMass, h]
      exact (add_le_add (mul_le_mul_right (oracleMass_le_one c n y L _) _)
        (mul_le_mul_right (oracleMass_le_one c n y L _) _)).trans_eq
        (by rw [mul_one, ENNReal.inv_two_add_inv_two])
    · simp only [oracleMass, h]; split_ifs <;> simp

private lemma oracleMass_mono (c : TauCeti.Oracle.Single.Code) (n y : ℕ) (t : List Bool) :
    Monotone (fun L ↦ oracleMass c n y L t) := by
  suffices ∀ (L : ℕ) (u : List Bool), oracleMass c n y L u ≤ oracleMass c n y (L + 1) u from
    monotone_nat_of_le_succ fun L ↦ this L t
  intro L; induction L with
  | zero => intro _; exact zero_le
  | succ L ih =>
    intro u; rcases h : checkPrefix c n u with _ | y' <;> simp only [oracleMass, h]
    · exact add_le_add (mul_le_mul_right (ih _) _) (mul_le_mul_right (ih _) _)
    · exact le_rfl

private lemma oracleMass_succ_succ (c : TauCeti.Oracle.Single.Code) (n y L : ℕ) (t : List Bool) :
    oracleMass c n y (L + 2) t =
      (2 : ℝ≥0∞)⁻¹ * oracleMass c n y (L + 1) (t ++ [false]) +
      (2 : ℝ≥0∞)⁻¹ * oracleMass c n y (L + 1) (t ++ [true]) := by
  rcases h : checkPrefix c n t with _ | y'
  · simp [oracleMass, h]
  · simp only [oracleMass, h, checkPrefix_append_of_eq_some [false] h,
      checkPrefix_append_of_eq_some [true] h, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

private lemma oracleMass_eq_card_wordsOfLength (c : TauCeti.Oracle.Single.Code) (n y : ℕ) :
    ∀ (L : ℕ) (t : List Bool), oracleMass c n y (L + 1) t =
      (((Computability.wordsOfLength L).toFinset.filter
        (fun u ↦ checkPrefix c n (t ++ u) = some y)).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ L
  | 0, t => by
    simp only [oracleMass, Computability.wordsOfLength_zero, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.filter_singleton, List.append_nil,
      pow_zero, mul_one]
    rcases checkPrefix c n t with _ | y'
    · simp
    · by_cases hy : y' = y <;> simp [hy]
  | L + 1, t => by
    classical
    rw [oracleMass_succ_succ, oracleMass_eq_card_wordsOfLength c n y L (t ++ [false]),
      oracleMass_eq_card_wordsOfLength c n y L (t ++ [true])]
    let S (k : ℕ) (p : List Bool) : Finset (List Bool) :=
      (Computability.wordsOfLength k).toFinset.filter fun u ↦ checkPrefix c n (p ++ u) = some y
    have hS : S (L + 1) t =
        (S L (t ++ [false])).image (false :: ·) ∪ (S L (t ++ [true])).image (true :: ·) := by
      ext (_ | ⟨b, v⟩) <;> [simp [S]; (cases b <;> simp [S, List.append_assoc])]
    have hd : Disjoint ((S L (t ++ [false])).image (false :: ·))
        ((S L (t ++ [true])).image (true :: ·)) := by
      rw [Finset.disjoint_left]; rintro _ h₀ h₁
      rcases Finset.mem_image.mp h₀ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₁ with ⟨_, _, heq⟩; cases heq
    have hinj : ∀ b : Bool, Function.Injective (b :: ·) := fun _ _ _ h ↦ (List.cons.inj h).2
    change (2 : ℝ≥0∞)⁻¹ * (((S L (t ++ [false])).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ L) +
        (2 : ℝ≥0∞)⁻¹ * (((S L (t ++ [true])).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ L) =
      ((S (L + 1) t).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (L + 1)
    rw [hS, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (hinj false),
      Finset.card_image_of_injective _ (hinj true), Nat.cast_add, pow_succ', add_mul]
    ring

private lemma iSup_oracleMass_nil (c : TauCeti.Oracle.Single.Code) (n y : ℕ) :
    (⨆ L : ℕ, oracleMass c n y (L + 1) []) = Computability.fairCoinMeasure
      {ω : CantorSpace | y ∈ c.eval (fun z ↦ Part.some (if ω z then 1 else 0)) n} := by
  classical
  let A (L : ℕ) : Set CantorSpace :=
    {ω : CantorSpace | checkPrefix c n (Computability.prefixWord ω L) = some y}
  have hA_meas : ∀ L : ℕ, Computability.fairCoinMeasure (A L) = oracleMass c n y (L + 1) [] := by
    intro L
    let S := (Computability.wordsOfLength L).toFinset.filter fun u ↦ checkPrefix c n u = some y
    have hA_eq : A L = wordCylinderOfFinset S := by
      ext ω; simp only [A, S, Set.mem_ofPred_eq, wordCylinderOfFinset_def, Set.mem_iUnion,
        Finset.mem_filter, List.mem_toFinset, Computability.mem_wordsOfLength, exists_prop,
        Computability.mem_wordCylinder_iff_prefixWord]
      refine ⟨fun h ↦ ⟨Computability.prefixWord ω L, ⟨Computability.length_prefixWord ω L, h⟩,
        by rw [Computability.length_prefixWord]⟩, fun ⟨u, ⟨hlen, hu⟩, hpref⟩ ↦ ?_⟩
      subst hlen; rwa [hpref]
    rw [hA_eq, fairCoinMeasure_wordCylinderOfFinset (n := L) (fun u hu ↦
      by simpa [S, Computability.mem_wordsOfLength] using (Finset.mem_filter.mp hu).1),
      oracleMass_eq_card_wordsOfLength]; simp [S]
  have hA_mono : Monotone A := fun L₁ L₂ hle ω hω ↦ by
    have hsplit := (List.take_append_drop L₁ (Computability.prefixWord ω L₂)).symm
    rw [Computability.take_prefixWord ω hle] at hsplit
    change checkPrefix c n (Computability.prefixWord ω L₂) = some y
    exact hsplit ▸ checkPrefix_append_of_eq_some _ hω
  have hA_union : (⋃ L : ℕ, A L) =
      {ω : CantorSpace | y ∈ c.eval (fun z ↦ Part.some (if ω z then 1 else 0)) n} := by
    ext ω; let O : ℕ → ℕ := fun z ↦ if ω z then 1 else 0
    have hmap : ∀ L : ℕ, (Computability.prefixWord ω L).map bitToNat = (List.range L).map O :=
      fun L ↦ List.ext_getElem (by simp [Computability.length_prefixWord]) fun i _ _ ↦ by
        simp [O, bitToNat, Computability.getElem_prefixWord]
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, checkPrefix, hmap,
      Computability.length_prefixWord, Option.map_eq_some_iff]
    exact (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_range_map (O := O)).symm
  rw [← hA_union, hA_mono.measure_iUnion]; exact iSup_congr fun L ↦ (hA_meas L).symm

private inductive DetReaches (M : ProbabilisticTM) : PTMCfg M → PTMCfg M → Prop
  | refl (c : PTMCfg M) : DetReaches M c c
  | head {c c₁ c₂ : PTMCfg M} (hc : c.1 ∉ M.finalStates) (hf : ptmStep M false c = c₁)
      (ht : ptmStep M true c = c₁) (h : DetReaches M c₁ c₂) : DetReaches M c c₂

private lemma DetReaches.trans {M : ProbabilisticTM} {c₁ c₂ c₃ : PTMCfg M}
    (h₁ : DetReaches M c₁ c₂) (h₂ : DetReaches M c₂ c₃) : DetReaches M c₁ c₃ := by
  induction h₁ with | refl => exact h₂ | head hc hf ht _ ih => exact .head hc hf ht (ih h₂)

private lemma fairCoinMeasure_ptmHaltsFrom_of_detReaches {M : ProbabilisticTM}
    {c c' : PTMCfg M} (h : DetReaches M c c') (y : ℕ) :
    Computability.fairCoinMeasure (ptmHaltsFrom M c y) =
      Computability.fairCoinMeasure (ptmHaltsFrom M c' y) := by
  induction h with
  | refl => rfl
  | head hc hf ht _ ih => exact (fairCoinMeasure_ptmHaltsFrom_det M hc hf ht y).trans ih

private lemma fairCoinMeasure_ptmHaltsWithin_of_detReaches {M : ProbabilisticTM}
    {c c' : PTMCfg M} (h : DetReaches M c c') (y : ℕ) :
    ∀ K : ℕ, Computability.fairCoinMeasure (ptmHaltsWithin M K c y) = 0 ∨
      ∃ K' ≤ K, Computability.fairCoinMeasure (ptmHaltsWithin M K c y) =
        Computability.fairCoinMeasure (ptmHaltsWithin M K' c' y) := by
  induction h with
  | refl => exact fun K ↦ Or.inr ⟨K, le_rfl, rfl⟩
  | head hc hf ht _ ih =>
    rintro (_ | K₀)
    · exact Or.inl (fairCoinMeasure_ptmHaltsWithin_zero_of_not_final M hc y)
    · rw [fairCoinMeasure_ptmHaltsWithin_det M K₀ hf ht y]
      exact (ih K₀).imp_right fun ⟨K', hle, heq⟩ ↦ ⟨K', hle.trans (Nat.le_succ K₀), heq⟩

private abbrev M₁Univ := Turing.TM2to1.tr Turing.PartrecToTM2.tr
private abbrev Λ₀Univ : Type := Turing.TM1to0.Λ' M₁Univ
private def qHalt₀ : Λ₀Univ := (none, none)

private noncomputable def m₀Univ : Turing.TM0.Machine PTMBaseSym Λ₀Univ :=
  @Turing.TM1to0.tr _ _ ⟨.normal (Turing.PartrecToTM2.trNormal .zero' .halt)⟩ _ _ M₁Univ

private lemma m₀Univ_eq (inh : Inhabited Turing.PartrecToTM2.Λ') :
    @Turing.TM1to0.tr _ _ ⟨.normal inh.default⟩ _ _ M₁Univ = m₀Univ := by
  funext x s; rcases x with ⟨_ | q, v⟩ <;> rfl

private noncomputable def supp₀Code (c : Turing.ToPartrec.Code) : Finset Λ₀Univ :=
  Turing.TM1to0.trStmts M₁Univ
    (Turing.TM2to1.trSupp Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp c .halt))

private def qStartCode (c : Turing.ToPartrec.Code) : Λ₀Univ :=
  (some (M₁Univ (.normal (Turing.PartrecToTM2.trNormal c .halt))), none)

private lemma qStartCode_mem_and_supports (c : Turing.ToPartrec.Code) :
    qStartCode c ∈ supp₀Code c ∧
      ∀ {q : Λ₀Univ} {a : PTMBaseSym} {q' : Λ₀Univ} {s : Turing.TM0.Stmt PTMBaseSym},
        (q', s) ∈ m₀Univ q a → q ∈ supp₀Code c → q' ∈ supp₀Code c := by
  let inh₂ : Inhabited Turing.PartrecToTM2.Λ' := ⟨Turing.PartrecToTM2.trNormal c .halt⟩
  let inh₁ : Inhabited (Turing.TM2to1.Λ' Turing.PartrecToTM2.K'
      (fun _ ↦ Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.Λ'
      (Option Turing.PartrecToTM2.Γ')) := ⟨.normal inh₂.default⟩
  have hs₁ := @Turing.TM2to1.tr_supports _ _ _ _ _ Turing.PartrecToTM2.tr inh₂ _
    (Turing.PartrecToTM2.tr_supports c .halt)
  have hs₀ := @Turing.TM1to0.tr_supports _ _ inh₁ _ _ M₁Univ _ _ hs₁
  rw [m₀Univ_eq inh₂] at hs₀; exact ⟨hs₀.1, fun h1 h2 ↦ hs₀.2 h1 h2⟩

private def TapeEncodes (w : List ℕ) (T₀ : Turing.Tape PTMBaseSym) : Prop :=
  Turing.TM2to1.TrCfg (Turing.PartrecToTM2.halt w) ⟨none, none, T₀⟩

private lemma tapeEncodes_init (xs : List ℕ) :
    TapeEncodes xs
      (Turing.Tape.mk₁ (Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList xs))) := by
  let inh : Inhabited Turing.PartrecToTM2.Λ' := ⟨Turing.PartrecToTM2.trNormal .zero' .halt⟩
  let l₀ : List PTMBaseSym :=
    Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K') (Γ := fun _ ↦ Turing.PartrecToTM2.Γ')
      .main (Turing.PartrecToTM2.trList xs)
  have hcfg := @Turing.TM2to1.trCfg_init Turing.PartrecToTM2.K'
    (fun _ ↦ Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.Λ'
    (Option Turing.PartrecToTM2.Γ') _ inh _ .main (Turing.PartrecToTM2.trList xs)
  have hstk : Function.update (fun _ : Turing.PartrecToTM2.K' ↦ ([] : List Turing.PartrecToTM2.Γ'))
      .main (Turing.PartrecToTM2.trList xs) =
      Turing.PartrecToTM2.K'.elim (Turing.PartrecToTM2.trList xs) [] [] [] := by
    ext k; cases k <;> rfl
  change Turing.TM2to1.TrCfg
    ⟨some _, none, Function.update (fun _ ↦ []) .main (Turing.PartrecToTM2.trList xs)⟩
    ⟨some _, none, Turing.Tape.mk₁ l₀⟩ at hcfg
  rw [hstk] at hcfg
  change Turing.TM2to1.TrCfg (Turing.PartrecToTM2.halt xs) ⟨none, none, Turing.Tape.mk₁ l₀⟩
  generalize Turing.Tape.mk₁ l₀ = T₀ at hcfg ⊢
  cases hcfg with | mk L hL => exact Turing.TM2to1.TrCfg.mk L hL

private lemma m₀Univ_eval_of_code_eval {c : Turing.ToPartrec.Code} {v w : List ℕ}
    {T₀ : Turing.Tape PTMBaseSym} (hT₀ : TapeEncodes v T₀) (heval : w ∈ c.eval v) :
    ∃ T₁ : Turing.Tape PTMBaseSym, TapeEncodes w T₁ ∧
      StateTransition.Reaches (Turing.TM0.step m₀Univ) ⟨qStartCode c, T₀⟩ ⟨qHalt₀, T₁⟩ := by
  let inh₂ : Inhabited Turing.PartrecToTM2.Λ' := ⟨Turing.PartrecToTM2.trNormal c .halt⟩
  let inh₁ : Inhabited (Turing.TM2to1.Λ' Turing.PartrecToTM2.K'
      (fun _ ↦ Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.Λ'
      (Option Turing.PartrecToTM2.Γ')) := ⟨.normal inh₂.default⟩
  have hinit₁ : Turing.TM2to1.TrCfg (Turing.PartrecToTM2.init c v)
      ⟨some (.normal (Turing.PartrecToTM2.trNormal c .halt)), none, T₀⟩ := by
    cases hT₀ with | mk L hL => exact Turing.TM2to1.TrCfg.mk L hL
  have hmem₂ : Turing.PartrecToTM2.halt w ∈ StateTransition.eval
      (Turing.TM2.step Turing.PartrecToTM2.tr) (Turing.PartrecToTM2.init c v) := by
    rw [Turing.PartrecToTM2.tr_eval]; exact (Part.mem_map_iff _).mpr ⟨w, heval, rfl⟩
  obtain ⟨b₁, hb₁_tr, hb₁_ev⟩ :=
    StateTransition.tr_eval (Turing.TM2to1.tr_respects Turing.PartrecToTM2.tr) hinit₁ hmem₂
  obtain ⟨T₁, rfl, hT₁⟩ : ∃ T₁, b₁ = ⟨none, none, T₁⟩ ∧ TapeEncodes w T₁ := by
    cases hb₁_tr with | mk L hL => exact ⟨_, rfl, Turing.TM2to1.TrCfg.mk L hL⟩
  have hresp₀ := @Turing.TM1to0.tr_respects _ _ inh₁ _ _ M₁Univ _
  rw [m₀Univ_eq inh₂] at hresp₀
  obtain ⟨b₀, rfl, hb₀_ev⟩ := StateTransition.tr_eval hresp₀ rfl hb₁_ev
  exact ⟨T₁, hT₁, (StateTransition.mem_eval.mp hb₀_ev).1⟩

private lemma tapeEncodes_singleton_nth1_ne_cons {y : ℕ} {T₀ : Turing.Tape PTMBaseSym}
    (hT₀ : TapeEncodes [y] T₀) : (T₀.nth 1).2 .main ≠ some .cons := by
  change (T₀.nth (1 : ℕ)).2 .main ≠ some .cons
  rw [trCfg_halt_nth_main hT₀ 1, show (Turing.PartrecToTM2.trList [y]).reverse =
      .cons :: (Turing.PartrecToTM2.trNat y).reverse by simp [Turing.PartrecToTM2.trList],
    List.getElem?_cons_succ]
  rcases h : (Turing.PartrecToTM2.trNat y).reverse with _ | ⟨b, bs⟩
  · simp
  · rcases trNat_bits_only y b (by simp [h]) with rfl | rfl <;> simp

private lemma tapeEncodes_triple_nth1_eq_cons {u n : ℕ} {T₀ : Turing.Tape PTMBaseSym}
    (hT₀ : TapeEncodes [u, n, 0] T₀) : (T₀.nth 1).2 .main = some .cons := by
  change (T₀.nth (1 : ℕ)).2 .main = some .cons
  cases hT₀ with | mk L hL =>
    rw [Turing.Tape.mk'_nth_nat, Turing.TM2to1.addBottom_nth_snd,
      Turing.TM2to1.stk_nth_val 1 (hL .main)]
    change ((Turing.PartrecToTM2.trList [u, n, 0]).reverse)[1]? = some .cons
    rw [show (Turing.PartrecToTM2.trList [u, n, 0]).reverse =
      .cons :: .cons :: (Turing.PartrecToTM2.trNat u ++ .cons ::
        Turing.PartrecToTM2.trNat n).reverse by
      simp [Turing.PartrecToTM2.trList, Turing.PartrecToTM2.trNat_zero, List.append_assoc]]
    rfl

private inductive SimState (S₀ : Finset Λ₀Univ) : Type
  | run : {q // q ∈ S₀} → SimState S₀ | check1 | rewind : Bool → SimState S₀ | halted

private def simStateEquiv (S₀ : Finset Λ₀Univ) :
    SimState S₀ ≃ ({q // q ∈ S₀} ⊕ Unit ⊕ Bool ⊕ Unit) where
  toFun | .run q => .inl q | .check1 => .inr (.inl ())
        | .rewind b => .inr (.inr (.inl b)) | .halted => .inr (.inr (.inr ()))
  invFun | .inl q => .run q | .inr (.inl ()) => .check1
         | .inr (.inr (.inl b)) => .rewind b | .inr (.inr (.inr ())) => .halted
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with q | ⟨⟨⟩⟩ | b | ⟨⟨⟩⟩ <;> rfl

private def unliftBaseSym : Turing.PointedMap (Option PTMBaseSym) PTMBaseSym :=
  ⟨fun o ↦ o.getD default, rfl⟩

private def liftBaseSym (b : PTMBaseSym) : Option PTMBaseSym :=
  @ite _ (b = default) (decEqPTMBaseSym b default) none (some b)

private lemma unliftBaseSym_liftBaseSym (b : PTMBaseSym) : unliftBaseSym (liftBaseSym b) = b := by
  change (@ite _ (b = default) (decEqPTMBaseSym b default) none (some b)).getD default = b
  split_ifs with hb <;> [exact hb.symm; rfl]

private lemma tape_write_head {Γ : Type*} [Inhabited Γ] (T : Turing.Tape Γ) :
    T.write T.head = T := by cases T; rfl

private lemma code_eval_nil (v : List ℕ) : Turing.ToPartrec.Code.nil.eval v = Part.some [] := by
  simp [Turing.ToPartrec.Code.nil, Turing.ToPartrec.Code.eval.eq_def]

private lemma code_eval_zero (v : List ℕ) : Turing.ToPartrec.Code.zero.eval v = Part.some [0] := by
  simp [Turing.ToPartrec.Code.zero, Turing.ToPartrec.Code.eval.eq_def]

private lemma code_eval_cons {f fs : Turing.ToPartrec.Code} {v : List ℕ} {a : ℕ} {as : List ℕ}
    (hf : f.eval v = Part.some [a]) (hfs : fs.eval v = Part.some as) :
    (f.cons fs).eval v = Part.some (a :: as) := by
  rw [Turing.ToPartrec.Code.eval.eq_def]; simp [hf, hfs]

private lemma code_eval_comp {c₁ c₂ : Turing.ToPartrec.Code} {v u w : List ℕ}
    (h₂ : c₂.eval v = Part.some u) (h₁ : c₁.eval u = Part.some w) :
    (c₁.comp c₂).eval v = Part.some w := by
  change c₂.eval v >>= c₁.eval = Part.some w; rw [h₂]; exact (Part.bind_some u c₁.eval).trans h₁

private lemma code_eval_case_head_tail_zero (y : ℕ) (rest : List ℕ) :
    (Turing.ToPartrec.Code.head.case Turing.ToPartrec.Code.tail).eval (0 :: y :: rest) =
      Part.some [y] := by
  simp [Turing.ToPartrec.Code.head, Turing.ToPartrec.Code.id, Turing.ToPartrec.Code.eval.eq_def]

private lemma code_eval_case_head_tail_one (rest : List ℕ) :
    (Turing.ToPartrec.Code.head.case Turing.ToPartrec.Code.tail).eval (1 :: rest) =
      Part.some rest := by simp [Turing.ToPartrec.Code.eval.eq_def]

/-- Direction 2 compiler for Proposition 1 (`Arit.tex`, lines 320–322): every random function
represented by a single-oracle partial recursive code `c` under `Computability.fairCoinMeasure` is
computed by a Gill one-tape probabilistic Turing machine. -/
theorem isComputableRandomFunction_of_singleOracleCode {m : ℕ}
    (c : TauCeti.Oracle.Single.Code)
    (enc : List.Vector ℕ m → ℕ) (hEnc : Nat.Primrec' enc)
    (f : RandomFunction m)
    (hf : ∀ (xs : List.Vector ℕ m) (y : ℕ),
      f xs y = Computability.fairCoinMeasure.real
        {ω : CantorSpace |
          y ∈ c.eval (fun x ↦ Part.some (if ω x then 1 else 0)) (enc xs)}) :
    IsComputableRandomFunction f := by
  classical
  obtain ⟨c_enc, hc_enc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.prim hEnc)
  obtain ⟨c_emp, hc_emp⟩ := Turing.ToPartrec.Code.exists_code
    (Nat.Partrec'.prim (Nat.Primrec'.const (n := m) (Encodable.encode ([] : List Bool))))
  let c_init : Turing.ToPartrec.Code :=
    c_emp.cons (c_enc.cons (Turing.ToPartrec.Code.zero.cons Turing.ToPartrec.Code.nil))
  have hc_init : ∀ xs : List.Vector ℕ m,
      [Encodable.encode ([] : List Bool), enc xs, 0] ∈ c_init.eval xs.toList := fun xs ↦ by
    have he1 : c_emp.eval xs.toList = Part.some [Encodable.encode ([] : List Bool)] := by
      simpa [List.Vector.toList, PFun.coe_val] using hc_emp xs
    have he2 : c_enc.eval xs.toList = Part.some [enc xs] := by
      simpa [List.Vector.toList, PFun.coe_val] using hc_enc xs
    simp [c_init, code_eval_cons he1 (code_eval_cons he2
      (code_eval_cons (code_eval_zero _) (code_eval_nil _)))]
  let decBits (u : ℕ) : List Bool := (Encodable.decode (α := List Bool) u).getD []
  have hdecBits : Primrec decBits :=
    Primrec.option_getD.comp (Primrec.decode (α := List Bool)) (Primrec.const [])
  have hStepCodes : ∀ b : Bool, ∃ cb : Turing.ToPartrec.Code, ∀ (t : List Bool) (n : ℕ),
      (match checkPrefix c n (t ++ [b]) with
       | some y => [y] | none => [Encodable.encode (t ++ [b]), n, 0]) ∈
        cb.eval [Encodable.encode t, n, 0] := fun b ↦ by
    let extBits (v : List.Vector ℕ 3) : List Bool := decBits (v.get 0) ++ [b]
    have hext : Primrec extBits := Primrec.list_append.comp
      (hdecBits.comp (Primrec.vector_get.comp .id (Primrec.const 0))) (Primrec.const [b])
    have hv1 : Primrec (fun v : List.Vector ℕ 3 ↦ v.get 1) :=
      Primrec.vector_get.comp .id (Primrec.const 1)
    have hchk := (primrec_checkPrefix c).comp hv1 hext
    let flagFn (v : List.Vector ℕ 3) : ℕ :=
      if (checkPrefix c (v.get 1) (extBits v)).isSome then 0 else 1
    let valFn (v : List.Vector ℕ 3) : ℕ := match checkPrefix c (v.get 1) (extBits v) with
      | some y => y | none => Encodable.encode (extBits v)
    have hflagP : Primrec flagFn := Primrec.ite
      (PrimrecRel.comp Primrec.eq (Primrec.option_isSome.comp hchk) (Primrec.const true))
      (Primrec.const 0) (Primrec.const 1)
    have hvalP : Primrec valFn :=
      (Primrec.option_casesOn hchk (Primrec.encode.comp hext) Primrec.snd.to₂).of_eq fun v ↦ by
        rcases h : checkPrefix c (v.get 1) (extBits v) <;> simp [valFn, h]
    obtain ⟨cf, hcf⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.of_prim hflagP)
    obtain ⟨cv, hcv⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.of_prim hvalP)
    obtain ⟨cn, hcn⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.of_prim hv1)
    refine ⟨(Turing.ToPartrec.Code.head.case Turing.ToPartrec.Code.tail).comp
      (cf.cons (cv.cons (cn.cons (Turing.ToPartrec.Code.zero.cons Turing.ToPartrec.Code.nil)))),
      fun t n ↦ ?_⟩
    let v : List.Vector ℕ 3 := ⟨[Encodable.encode t, n, 0], rfl⟩
    have hv_ext : extBits v = t ++ [b] := by simp [extBits, decBits, v, List.Vector.get]
    have hv1_eq : v.get 1 = n := rfl
    have hcn_v : cn.eval [Encodable.encode t, n, 0] = Part.some [n] := by
      have h0 := hcn v
      change cn.eval [Encodable.encode t, n, 0] = Part.map pure (Part.some (v.get 1)) at h0
      rwa [Part.map_some, hv1_eq] at h0
    rcases hcp : checkPrefix c n (t ++ [b]) with _ | y
    · have hcf_v : cf.eval [Encodable.encode t, n, 0] = Part.some [1] := by
        have h0 := hcf v
        change cf.eval [Encodable.encode t, n, 0] = Part.map pure (Part.some (flagFn v)) at h0
        rw [Part.map_some] at h0
        simpa [flagFn, hv_ext, hv1_eq, hcp] using h0
      have hcv_v : cv.eval [Encodable.encode t, n, 0] =
          Part.some [Encodable.encode (t ++ [b])] := by
        have h0 := hcv v
        change cv.eval [Encodable.encode t, n, 0] = Part.map pure (Part.some (valFn v)) at h0
        rw [Part.map_some] at h0
        simpa [valFn, hv_ext, hv1_eq, hcp] using h0
      have htuple := code_eval_cons hcf_v (code_eval_cons hcv_v
        (code_eval_cons hcn_v (code_eval_cons (code_eval_zero _) (code_eval_nil _))))
      rw [code_eval_comp htuple (code_eval_case_head_tail_one _)]; simp
    · have hcf_v : cf.eval [Encodable.encode t, n, 0] = Part.some [0] := by
        have h0 := hcf v
        change cf.eval [Encodable.encode t, n, 0] = Part.map pure (Part.some (flagFn v)) at h0
        rw [Part.map_some] at h0
        simpa [flagFn, hv_ext, hv1_eq, hcp] using h0
      have hcv_v : cv.eval [Encodable.encode t, n, 0] = Part.some [y] := by
        have h0 := hcv v
        change cv.eval [Encodable.encode t, n, 0] = Part.map pure (Part.some (valFn v)) at h0
        rw [Part.map_some] at h0
        simpa [valFn, hv_ext, hv1_eq, hcp] using h0
      have htuple := code_eval_cons hcf_v (code_eval_cons hcv_v
        (code_eval_cons hcn_v (code_eval_cons (code_eval_zero _) (code_eval_nil _))))
      rw [code_eval_comp htuple (code_eval_case_head_tail_zero _ _)]; simp
  choose c_step hc_step using hStepCodes
  let S₀ : Finset Λ₀Univ :=
    insert qHalt₀ (supp₀Code c_init ∪ supp₀Code (c_step false) ∪ supp₀Code (c_step true))
  have h_none_mem : qHalt₀ ∈ S₀ := by simp [S₀]
  have h_init_mem : qStartCode c_init ∈ S₀ := by simp [S₀, (qStartCode_mem_and_supports c_init).1]
  have h_step_mem : ∀ b : Bool, qStartCode (c_step b) ∈ S₀ := fun b ↦ by
    cases b <;> simp [S₀, (qStartCode_mem_and_supports _).1]
  have hS₀_closed : ∀ {q : Λ₀Univ} {a : PTMBaseSym} {q' : Λ₀Univ} {s : Turing.TM0.Stmt PTMBaseSym},
      (q', s) ∈ m₀Univ q a → q ∈ S₀ → q' ∈ S₀ := by
    intro q a q' s hstep hq; simp only [S₀, Finset.mem_insert, Finset.mem_union] at hq ⊢
    rcases hq with rfl | ((hq1 | hq2) | hq3)
    · cases hstep
    · exact Or.inr (Or.inl (Or.inl ((qStartCode_mem_and_supports c_init).2 hstep hq1)))
    · exact Or.inr (Or.inl (Or.inr ((qStartCode_mem_and_supports (c_step false)).2 hstep hq2)))
    · exact Or.inr (Or.inr ((qStartCode_mem_and_supports (c_step true)).2 hstep hq3))
  let detStep (st : SimState S₀) (o : Option PTMBaseSym) (mv : Option Turing.Dir) :
      PTMStep (SimState S₀) PTMBaseSym × PTMStep (SimState S₀) PTMBaseSym :=
    ((st, o, mv), (st, o, mv))
  let transFn (st : SimState S₀) (o : Option PTMBaseSym) :
      PTMStep (SimState S₀) PTMBaseSym × PTMStep (SimState S₀) PTMBaseSym :=
    match st with
    | .run q => match m₀Univ q.1 (o.getD default) with
        | none => detStep .check1 o (some .right)
        | some (q', .move d) =>
            if hq' : q' ∈ S₀ then detStep (.run ⟨q', hq'⟩) o (some d) else detStep .halted o none
        | some (q', .write a') =>
            if hq' : q' ∈ S₀ then detStep (.run ⟨q', hq'⟩) (liftBaseSym a') none
            else detStep .halted o none
    | .check1 => detStep (.rewind (decide ((o.getD default).2 .main = some .cons))) o (some .left)
    | .rewind false | .halted => detStep .halted o none
    | .rewind true =>
        ((.run ⟨qStartCode (c_step false), h_step_mem false⟩, o, none),
         (.run ⟨qStartCode (c_step true), h_step_mem true⟩, o, none))
  let M : ProbabilisticTM :=
    { State := SimState S₀, fintypeState := Fintype.ofEquiv _ (simStateEquiv S₀).symm,
      decEqState := Classical.typeDecidableEq _, Symbol := PTMBaseSym,
      fintypeSymbol := fintypePTMBaseSym, decEqSymbol := decEqPTMBaseSym,
      ioSym := Function.Embedding.refl PTMBaseSym, trans := transFn,
      initState := .run ⟨qStartCode c_init, h_init_mem⟩, finalStates := {.halted} }
  have hDecode : ∀ {y : ℕ} {T : Turing.Tape (Option M.Symbol)},
      TapeEncodes [y] (T.map unliftBaseSym) → ptmDecodeTape M T = some y := fun {y T} hcfg ↦
    ptmDecodeTape_of_trCfg_halt_of_nth M hcfg fun i ↦ by
      have hnth := tape_map_nth unliftBaseSym T i
      rcases hcell : T.nth i with _ | b <;> rw [hcell] at hnth
      · rw [ptmCellMain_none, hnth]; rfl
      · rw [hnth]; exact ptmCellMain_ioSym M b
  have hSimCode : ∀ (cd : Turing.ToPartrec.Code) (hq0 : qStartCode cd ∈ S₀)
      (v w : List ℕ) (T : Turing.Tape (Option M.Symbol)),
      TapeEncodes v (T.map unliftBaseSym) → w ∈ cd.eval v →
      ∃ T' : Turing.Tape (Option M.Symbol), TapeEncodes w (T'.map unliftBaseSym) ∧
        DetReaches M (.run ⟨qStartCode cd, hq0⟩, T)
          (.rewind (decide (((T'.map unliftBaseSym).nth 1).2 .main = some .cons)), T') := by
    intro cd hq0 v w T hTv heval
    obtain ⟨T₁, hT₁, hreach⟩ := m₀Univ_eval_of_code_eval hTv heval
    have hTM0 : ∀ (cfg₀ cfg₁ : Turing.TM0.Cfg PTMBaseSym Λ₀Univ),
        StateTransition.Reaches (Turing.TM0.step m₀Univ) cfg₀ cfg₁ → cfg₁ = ⟨qHalt₀, T₁⟩ →
        ∀ (hq : cfg₀.q ∈ S₀) (T_cur : Turing.Tape (Option M.Symbol)),
          T_cur.map unliftBaseSym = cfg₀.Tape →
          ∃ T_end : Turing.Tape (Option M.Symbol), T_end.map unliftBaseSym = T₁ ∧
            DetReaches M (.run ⟨cfg₀.q, hq⟩, T_cur) (.run ⟨qHalt₀, h_none_mem⟩, T_end) := by
      intro cfg₀ cfg₁ hr; induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => rintro rfl hq T_cur hmap; exact ⟨T_cur, hmap, .refl _⟩
      | @head c_a c_b hstep _ ih =>
        rintro rfl hq T_cur hmap; rcases c_a with ⟨qa, Ta⟩; dsimp only at hmap hq
        have hhead : (T_cur.head).getD default = Ta.head := by rw [← hmap]; rfl
        change _ ∈ Option.map _ (m₀Univ qa Ta.head) at hstep
        rcases hm : m₀Univ qa Ta.head with _ | ⟨qb, stmt⟩
        · rw [hm] at hstep; cases hstep
        · rw [hm, Option.map_some, Option.mem_def, Option.some.injEq] at hstep; subst hstep
          have hqb : qb ∈ S₀ := hS₀_closed hm hq
          have hm' : m₀Univ qa (T_cur.head.getD default) = some (qb, stmt) := hhead ▸ hm
          cases stmt with
          | move d =>
            have hsb : ∀ b, ptmStep M b (.run ⟨qa, hq⟩, T_cur) = (.run ⟨qb, hqb⟩, T_cur.move d) :=
              fun b ↦ by
                rw [ptmStep_of_not_mem_finalStates M b (by simp [M])]
                cases b <;> simp [M, transFn, hm', hqb, detStep, ptmMoveTape_some]
            obtain ⟨T_end, hTend, hdr⟩ :=
              ih rfl hqb (T_cur.move d) (by rw [Turing.Tape.map_move, hmap])
            exact ⟨T_end, hTend, .head (by simp [M]) (hsb false) (hsb true) hdr⟩
          | write a' =>
            have hsb : ∀ b, ptmStep M b (.run ⟨qa, hq⟩, T_cur) =
                (.run ⟨qb, hqb⟩, T_cur.write (liftBaseSym a')) := fun b ↦ by
              rw [ptmStep_of_not_mem_finalStates M b (by simp [M])]
              cases b <;> simp [M, transFn, hm', hqb, detStep, ptmMoveTape_none]
            obtain ⟨T_end, hTend, hdr⟩ := ih rfl hqb (T_cur.write (liftBaseSym a'))
              (by rw [Turing.Tape.map_write, hmap, unliftBaseSym_liftBaseSym])
            exact ⟨T_end, hTend, .head (by simp [M]) (hsb false) (hsb true) hdr⟩
    obtain ⟨T', hT'map, hdr_run⟩ := hTM0 _ _ hreach rfl hq0 T rfl
    have hnone_step : ∀ b, ptmStep M b (.run ⟨qHalt₀, h_none_mem⟩, T') =
        (.check1, T'.move .right) := fun b ↦ by
      rw [ptmStep_of_not_mem_finalStates M b (by simp [M])]
      have hnone : m₀Univ qHalt₀ (T'.head.getD default) = none := rfl
      cases b <;> simp [M, transFn, hnone, detStep, ptmMoveTape_some]
    let hm_flag := decide (((T'.map unliftBaseSym).nth 1).2 .main = some .cons)
    have hchk_step : ∀ b, ptmStep M b (.check1, T'.move .right) = (.rewind hm_flag, T') :=
      fun b ↦ by
      have hcell1 : ((T'.move .right).head.getD default) = (T'.map unliftBaseSym).nth 1 := by
        change unliftBaseSym (T'.move .right).head = (T'.map unliftBaseSym).nth (1 : ℕ)
        have h1 : (T'.move .right).head = T'.nth (1 : ℕ) := by
          simpa using Turing.Tape.move_right_n_head T' 1
        rw [h1, tape_map_nth unliftBaseSym T' (1 : ℕ)]
      rw [ptmStep_of_not_mem_finalStates M b (by simp [M])]
      cases b <;> simp [M, transFn, detStep, ptmMoveTape_some,
        Turing.Tape.move_right_left, hcell1, hm_flag]
    exact ⟨T', hT'map.symm ▸ hT₁, hdr_run.trans (.head (by simp [M])
      (hnone_step false) (hnone_step true)
      (.head (by simp [M]) (hchk_step false) (hchk_step true) (.refl _)))⟩
  have hbranch_step : ∀ (T : Turing.Tape (Option M.Symbol)) (b : Bool),
      ptmStep M b (.rewind true, T) = (.run ⟨qStartCode (c_step b), h_step_mem b⟩, T) :=
    fun T b ↦ by
      rw [ptmStep_of_not_mem_finalStates M b (by simp [M])]
      cases b <;> simp [M, transFn, ptmMoveTape_none]
  have hhalt_step : ∀ (T : Turing.Tape (Option M.Symbol)) (b : Bool),
      ptmStep M b (.rewind false, T) = (.halted, T) :=
    fun T b ↦ by
      rw [ptmStep_of_not_mem_finalStates M b (by simp [M])]
      cases b <;> simp [M, transFn, detStep, ptmMoveTape_none]
  have hLower : ∀ (n y L : ℕ) (t : List Bool) (T : Turing.Tape (Option M.Symbol)),
      checkPrefix c n t = none → TapeEncodes [Encodable.encode t, n, 0] (T.map unliftBaseSym) →
      oracleMass c n y L t ≤
        Computability.fairCoinMeasure (ptmHaltsFrom M (.rewind true, T) y) := by
    intro n y L; induction L with
    | zero => intro _ _ _ _; exact zero_le
    | succ L ih =>
      intro t T hnone hT; simp only [oracleMass, hnone]
      rw [fairCoinMeasure_ptmHaltsFrom_step M (c := (.rewind true, T)) (by simp [M]) y,
        hbranch_step T false, hbranch_step T true]
      have hhalf : ∀ b : Bool, oracleMass c n y L (t ++ [b]) ≤ Computability.fairCoinMeasure
          (ptmHaltsFrom M (.run ⟨qStartCode (c_step b), h_step_mem b⟩, T) y) := fun b ↦ by
        obtain ⟨Tb, hTb, hdr⟩ := hSimCode (c_step b) (h_step_mem b) _ _ T hT (hc_step b t n)
        rw [fairCoinMeasure_ptmHaltsFrom_of_detReaches hdr y]
        rcases hcp : checkPrefix c n (t ++ [b]) with _ | y' <;> rw [hcp] at hTb
        · simp only [tapeEncodes_triple_nth1_eq_cons hTb, decide_true]
          exact ih (t ++ [b]) Tb hcp hTb
        · simp only [tapeEncodes_singleton_nth1_ne_cons hTb, decide_false]
          rw [fairCoinMeasure_ptmHaltsFrom_det M (by simp [M])
              (hhalt_step Tb false) (hhalt_step Tb true) y,
            fairCoinMeasure_ptmHaltsFrom_of_final M (by simp [M]) y, hDecode hTb]
          by_cases hy : y' = y
          · subst y'; simp [oracleMass_le_one]
          · rcases L with _ | L' <;> simp [oracleMass, hcp, hy]
      exact add_le_add (mul_le_mul_right (hhalf false) _) (mul_le_mul_right (hhalf true) _)
  have hUpper : ∀ (n y K : ℕ) (t : List Bool) (T : Turing.Tape (Option M.Symbol)),
      checkPrefix c n t = none → TapeEncodes [Encodable.encode t, n, 0] (T.map unliftBaseSym) →
      Computability.fairCoinMeasure (ptmHaltsWithin M K (.rewind true, T) y) ≤
        ⨆ L : ℕ, oracleMass c n y (L + 1) t := by
    intro n y K; induction K using Nat.strong_induction_on with | ind K ih =>
      intro t T hnone hT; rcases K with _ | K₀
      · simp [fairCoinMeasure_ptmHaltsWithin_zero_of_not_final M (c := (.rewind true, T))
          (by simp [M]) y]
      · rw [fairCoinMeasure_ptmHaltsWithin_succ M K₀ (.rewind true, T) y,
          hbranch_step T false, hbranch_step T true]
        have hhalf : ∀ b : Bool, Computability.fairCoinMeasure
            (ptmHaltsWithin M K₀ (.run ⟨qStartCode (c_step b), h_step_mem b⟩, T) y) ≤
            ⨆ L : ℕ, oracleMass c n y (L + 1) (t ++ [b]) := fun b ↦ by
          obtain ⟨Tb, hTb, hdr⟩ := hSimCode (c_step b) (h_step_mem b) _ _ T hT (hc_step b t n)
          rcases fairCoinMeasure_ptmHaltsWithin_of_detReaches hdr y K₀ with h0 | ⟨K', hle, heq⟩
          · rw [h0]; exact zero_le
          · rw [heq]; rcases hcp : checkPrefix c n (t ++ [b]) with _ | y' <;> rw [hcp] at hTb
            · simp only [tapeEncodes_triple_nth1_eq_cons hTb, decide_true]
              exact ih K' (Nat.lt_succ_of_le hle) (t ++ [b]) Tb hcp hTb
            · simp only [tapeEncodes_singleton_nth1_ne_cons hTb, decide_false]
              rcases K' with _ | K₁
              · simp [fairCoinMeasure_ptmHaltsWithin_zero_of_not_final M
                  (c := (.rewind false, Tb)) (by simp [M]) y]
              · rw [fairCoinMeasure_ptmHaltsWithin_det M K₁
                    (hhalt_step Tb false) (hhalt_step Tb true) y,
                  fairCoinMeasure_ptmHaltsWithin_of_final M K₁ (by simp [M]) y, hDecode hTb]
                have hle_sup := le_iSup (fun L ↦ oracleMass c n y (L + 1) (t ++ [b])) 0
                rw [show oracleMass c n y 1 (t ++ [b]) = if y' = y then 1 else 0 by
                  simp [oracleMass, hcp]] at hle_sup
                simpa only [Option.some.injEq] using hle_sup
        have hm (b : Bool) :
            Monotone (fun L ↦ (2 : ℝ≥0∞)⁻¹ * oracleMass c n y (L + 1) (t ++ [b])) :=
          fun _ _ h ↦ mul_le_mul_right (oracleMass_mono c n y _ (Nat.succ_le_succ h)) _
        refine (add_le_add (mul_le_mul_right (hhalf false) _)
          (mul_le_mul_right (hhalf true) _)).trans ?_
        rw [ENNReal.mul_iSup, ENNReal.mul_iSup, ← monotone_iSup_add (hm false) (hm true)]
        exact iSup_le fun L ↦ (oracleMass_succ_succ c n y L t).symm.trans_le
          (le_iSup (fun k ↦ oracleMass c n y (k + 1) t) (L + 1))
  rw [isComputableRandomFunction_def]
  refine ⟨M, funext fun xs ↦ PseudoDist.ext fun y ↦ ?_⟩
  rw [ptmRandomFunction_apply, hf xs y]
  have hInitMap : (ptmInitTape M xs.toList).map unliftBaseSym =
      Turing.Tape.mk₁ (Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList xs.toList)) := by
    rw [ptmInitTape_def, Turing.Tape.map_mk₁, List.map_map,
      show (unliftBaseSym.f ∘ fun s ↦ some (M.ioSym s)) = id from rfl, List.map_id]
  obtain ⟨T_init, hT_init, hdr_init⟩ := hSimCode c_init h_init_mem xs.toList
    [Encodable.encode ([] : List Bool), enc xs, 0] (ptmInitTape M xs.toList)
    (hInitMap.symm ▸ tapeEncodes_init xs.toList) (hc_init xs)
  simp only [tapeEncodes_triple_nth1_eq_cons hT_init, decide_true] at hdr_init
  have hmeas_eq : Computability.fairCoinMeasure (ptmHaltSet M xs y) =
      Computability.fairCoinMeasure
        {ω : CantorSpace | y ∈ c.eval (fun x ↦ Part.some (if ω x then 1 else 0)) (enc xs)} := by
    rw [ptmHaltSet_eq_ptmHaltsFrom, fairCoinMeasure_ptmHaltsFrom_of_detReaches hdr_init y,
      ← iSup_oracleMass_nil c (enc xs) y, fairCoinMeasure_ptmHaltsFrom_eq_iSup]
    exact le_antisymm
      (iSup_le fun K ↦ hUpper (enc xs) y K [] T_init (checkPrefix_nil c (enc xs)) hT_init)
      (iSup_le fun L ↦ (fairCoinMeasure_ptmHaltsFrom_eq_iSup M (.rewind true, T_init) y) ▸
        hLower (enc xs) y (L + 1) [] T_init (checkPrefix_nil c (enc xs)) hT_init)
  simp only [MeasureTheory.measureReal_def, hmeas_eq]

end SingleOracleToPTM

end Papers.arxiv_2104_12124
