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

public import Papers.arxiv_2104_12124.Delta0Renaming
public import Papers.arxiv_2104_12124.PTMCompiler

/-!
# Arithmetization of Computable Random Functions in MQPA

This module completes Section 4 (`Arit.tex`) of Antonelli, Dal Lago, and Pistone,
*On Measure Quantifiers in First-Order Arithmetic (Long Version)* (`arXiv:2104.12124v1`), under
standard Lean axioms:

- **Proposition 1 (``, `Arit.tex`, lines 320–322)**: combines
  `inPR_of_isComputableRandomFunction` (`ProbabilisticTM.lean`), `exists_inOR_of_inPR`,
  `exists_singleOracleCode_of_inOR` (`OracleRecursion.lean`), and
  `isComputableRandomFunction_of_singleOracleCode` (`PTMCompiler.lean`) to prove
  `isComputableRandomFunction_of_inPR` and `isComputableRandomFunction_iff_inPR`.
- **Lemma 4 (``, `Arit.tex`, lines 607–706)**: proves by induction on
  `InOR f` that `auxSet f ns l` is defined in `MQPA` by a $\Sigma_1^0$ (`∃ B, G`,
  `IsDelta0Formula G`) formula (`exists_sigma10_represents_toRandomFunction_of_inOR`,
  `isArithmetical_toRandomFunction_of_inOR`).
- **Theorem 3 (``, `Arit.tex`, lines 146–150)**: proves every
  computable random function is represented by a $\Sigma_1^0$ (`∃* Δ₀`) formula
  (`exists_sigma10_represents_of_isComputableRandomFunction`,
  `isArithmetical_of_isComputableRandomFunction`).
- **Quantifier-free $\Sigma_1^0$ impossibility (`Arit.tex`, lines 149–150) & query formula
  counterexamples (`Arit.tex`, line 675)**: proves `IsSigma10QFFormula` cannot represent `prGeom0`,
  `prGeom`, or `prGeom1`, and gives counterexamples to malformed query encodings alongside
  `queryFormula`.

## Main declarations

- `Papers.arxiv_2104_12124.isComputableRandomFunction_of_inPR`,
  `Papers.arxiv_2104_12124.isComputableRandomFunction_iff_inPR`: full equivalence of
  $\mathcal{PR}$ and Gill-PTM computable random functions (`Proposition 1`).
- `Papers.arxiv_2104_12124.exists_sigma10_represents_toRandomFunction_of_inOR`,
  `Papers.arxiv_2104_12124.isArithmetical_toRandomFunction_of_inOR`: $\Sigma_1^0$ and
  arithmetical representability of $f^\#$ for `f ∈ InOR` (`Lemma 4`).
- `Papers.arxiv_2104_12124.exists_sigma10_represents_of_isComputableRandomFunction`,
  `Papers.arxiv_2104_12124.isArithmetical_of_isComputableRandomFunction`: main arithmetization
  theorem (`Theorem 3`) and $\Sigma_1^0$ (`∃* Δ₀`) strengthening.
- `Papers.arxiv_2104_12124.not_exists_sigma10QF_represents_prGeom`,
  `Papers.arxiv_2104_12124.not_exists_sigma10QF_represents_prGeom0`,
  `Papers.arxiv_2104_12124.not_exists_sigma10QF_represents_prGeom1`,
  `Papers.arxiv_2104_12124.queryFormula`,
  `Papers.arxiv_2104_12124.not_representsRandomFunction_query_iff`,
  `Papers.arxiv_2104_12124.not_representsRandomFunction_query_and`: impossibility counterexamples
  for literal quantifier-free $\Sigma_1^0$ and malformed query encodings.

## Source correspondence

Corresponds to `Arit.tex`, lines 146–150, 320–322, and 607–717
(`arXiv:2104.12124v1`):

- Proposition 1 (``, lines 320–322): `isComputableRandomFunction_of_inPR`,
  `isComputableRandomFunction_iff_inPR`.
- Lemma 4 (``, lines 607–706):
  `exists_sigma10_represents_toRandomFunction_of_inOR`,
  `isArithmetical_toRandomFunction_of_inOR`.
- Theorem 3 (``, lines 146–150):
  `exists_sigma10_represents_of_isComputableRandomFunction`,
  `isArithmetical_of_isComputableRandomFunction`.

## Formalization notes

1. `Arit.tex`, lines 149–150 defines $\Sigma_1^0$ with a strictly quantifier-free matrix
   `IsSigma10QFFormula`, which cannot represent the computable geometric distribution `prGeom1`
   (`not_exists_sigma10QF_represents_prGeom1`); allowing bounded $\Delta_0$ quantifiers
   (`IsSigma10Formula`) restores the strengthened Theorem 3.
2. `Arit.tex`, line 675 writes $F_q : x = \mathsf{FLIP}(x)$ in the query step of Lemma 4, which is
   ill-typed (`FLIP(x)` is a formula rather than a term) and omits the output variable `y` and the
   $y = 0$ / $y = 1$ disjunction `queryFormula`; simplified variants fail
   (`not_representsRandomFunction_query_iff`, `not_representsRandomFunction_query_and`).
-/

public section

namespace Papers.arxiv_2104_12124

open scoped ENNReal

section Proposition1

/-- **Proposition 1 ($\Rightarrow$)** (``, `Arit.tex`, lines 320–322): every
probabilistic recursive function `f` (`InPR f`) is computable by a Gill one-tape probabilistic
Turing machine. -/
theorem isComputableRandomFunction_of_inPR {m : ℕ} {f : RandomFunction m} (hf : InPR f) :
    IsComputableRandomFunction f := by
  obtain ⟨g, hg, rfl⟩ := exists_inOR_of_inPR hf
  obtain ⟨c, hc⟩ := exists_singleOracleCode_of_inOR hg
  refine isComputableRandomFunction_of_singleOracleCode c encodeNatVec
    (Nat.Primrec'.of_prim primrec_encodeNatVec) (toRandomFunction g) fun xs y ↦ ?_
  rw [toRandomFunction_apply_of_inOR hg xs y, auxSet_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ← cantorOracle_apply, hc xs ω]

/-- **Proposition 1** (``, `Arit.tex`, lines 320–322): a random function `f` is
computable by a Gill one-tape probabilistic Turing machine if and only if `InPR f`. -/
theorem isComputableRandomFunction_iff_inPR {m : ℕ} (f : RandomFunction m) :
    IsComputableRandomFunction f ↔ InPR f :=
  ⟨inPR_of_isComputableRandomFunction, isComputableRandomFunction_of_inPR⟩

/-- The `0`-ary geometric distribution `prGeom0` is computable. -/
theorem isComputableRandomFunction_prGeom0 : IsComputableRandomFunction prGeom0 :=
  isComputableRandomFunction_of_inPR inPR_prGeom0

/-- Every `k`-ary geometric distribution `prGeom` is computable. -/
theorem isComputableRandomFunction_prGeom {k : ℕ} :
    IsComputableRandomFunction (prGeom (k := k)) :=
  isComputableRandomFunction_of_inPR inPR_prGeom

/-- The unary geometric distribution `prGeom1` is computable. -/
theorem isComputableRandomFunction_prGeom1 : IsComputableRandomFunction prGeom1 :=
  isComputableRandomFunction_of_inPR inPR_prGeom1

end Proposition1

section Lemma4AndTheorem3

/-- Exact $\Delta_0$ query formula `((y = 1 ∧ FLIP(x)) ∨ (y = 0 ∧ ¬ FLIP(x)))` representing
`toRandomFunction orQuery`. -/
def queryFormula : Formula :=
  .or (.and (.eq (.var 1) (numeral 1)) (.flip (.var 0)))
      (.and (.eq (.var 1) .zero) (.neg (.flip (.var 0))))

@[simp] lemma isDelta0Formula_queryFormula : IsDelta0Formula queryFormula :=
  .or (.and (.eq _ _) (.flip _)) (.and (.eq _ _) (.neg (.flip _)))

lemma freeVars_queryFormula_subset : freeVars queryFormula ⊆ Finset.range 2 := by
  intro v hv
  simp only [queryFormula, freeVars_or, freeVars_and, freeVars_eq, freeVars_flip, freeVars_neg,
    freeVarsTerm_var, freeVarsTerm_numeral, freeVarsTerm_zero, Finset.union_empty,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_range] at hv ⊢
  omega

private lemma auxSet_orPrec_iff {n : ℕ} {h : OraclePartFun n} {g : OraclePartFun (n + 2)}
    {x : ℕ} {rest : List.Vector ℕ n} {ω : CantorSpace} {y : ℕ} :
    ω ∈ auxSet (orPrec h g) (x ::ᵥ rest) y ↔
      ∃ seq : Fin (x + 1) → ℕ, seq 0 ∈ h rest ω ∧
        (∀ i : Fin x, seq i.succ ∈ g (seq i.castSucc ::ᵥ i.1 ::ᵥ rest) ω) ∧
        seq (Fin.last x) = y := by
  induction x generalizing y with
  | zero =>
    simp only [auxSet_def, Set.mem_ofPred_eq, orPrec_zero]
    refine ⟨fun hy ↦ ⟨fun _ ↦ y, hy, fun i ↦ i.elim0, rfl⟩,
      fun ⟨seq, h0, _, hlast⟩ ↦ by simpa [← hlast] using h0⟩
  | succ x ih =>
    simp only [auxSet_def, Set.mem_ofPred_eq, orPrec_succ, Bind.bind, Part.mem_bind_iff] at ih ⊢
    refine ⟨fun ⟨r, hr, hy⟩ ↦ ?_, fun ⟨seq, h0, hstep, hlast⟩ ↦ ?_⟩
    · obtain ⟨seq, h0, hstep, rfl⟩ := ih.mp hr
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) seq y, by simpa using h0, fun i ↦ ?_, by simp [Fin.snoc]⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa using hy
      · have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) seq y i'.castSucc.succ = seq i'.succ := by
          have heq : i'.castSucc.succ = i'.succ.castSucc := rfl
          rw [heq, Fin.snoc_castSucc (α := fun _ ↦ ℕ) y seq i'.succ]
        simpa [hsnoc] using hstep i'
    · refine ⟨seq (Fin.last x).castSucc, ih.mpr ⟨fun i ↦ seq i.castSucc,
        by simpa using h0, fun i ↦ by simpa using hstep i.castSucc, rfl⟩, ?_⟩
      have hlast' := hstep (Fin.last x)
      rw [← hlast]
      simpa using hlast'

private theorem exists_delta0_auxSet_of_inOR :
    ∀ {m : ℕ} {f : OraclePartFun m}, InOR f →
      ∃ G : Formula, IsDelta0Formula G ∧ freeVars G ⊆ Finset.range (m + 2) ∧
        ∀ (ns : List.Vector ℕ m) (l : ℕ),
          (⋃ B : ℕ, evalFormula (oracleEnv ns l B) G) = auxSet f ns l
  | k, _, .zero _ => by
    refine ⟨.eq (.var k) .zero, .eq _ _, fun v hv ↦ ?_, fun ns l ↦ ?_⟩
    · simp only [freeVars_eq, freeVarsTerm_var, freeVarsTerm_zero, Finset.union_empty,
        Finset.mem_singleton, Finset.mem_range] at hv ⊢
      omega
    · ext ω
      simp only [Set.mem_iUnion, evalFormula_eq, evalTerm_var, evalTerm_zero, oracleEnv_m,
        auxSet_def, Set.mem_ofPred_eq, orZero_apply, Part.mem_some_iff]
      by_cases hl : l = 0
      · subst hl; simp
      · simp [hl]
  | 1, _, .succ => by
    refine ⟨.eq (.succ (.var 0)) (.var 1), .eq _ _, fun v hv ↦ ?_, fun ns l ↦ ?_⟩
    · simp only [freeVars_eq, freeVarsTerm_succ, freeVarsTerm_var, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_range] at hv ⊢
      omega
    · ext ω
      simp only [Set.mem_iUnion, evalFormula_eq, evalTerm_succ, evalTerm_var,
        oracleEnv_m, auxSet_def, Set.mem_ofPred_eq, orSucc_apply, Part.mem_some_iff]
      have hcon : ∀ B, oracleEnv ns l B 0 = ns.head := fun B ↦ by
        exact (oracleEnv_lt ns l B (0 : Fin 1)).trans (List.Vector.get_zero ns)
      simp only [hcon]
      by_cases hl : ns.head + 1 = l
      · simp [hl]
      · simp [hl, Ne.symm hl]
  | k, _, .proj i => by
    refine ⟨.eq (.var i.1) (.var k), .eq _ _, fun v hv ↦ ?_, fun ns l ↦ ?_⟩
    · simp only [freeVars_eq, freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_range] at hv ⊢
      rcases hv with rfl | rfl <;> omega
    · ext ω
      simp only [Set.mem_iUnion, evalFormula_eq, evalTerm_var, oracleEnv_lt ns l _ i, oracleEnv_m,
        auxSet_def, Set.mem_ofPred_eq, orProj_apply, Part.mem_some_iff]
      by_cases hl : ns.get i = l
      · simp [hl]
      · simp [hl, Ne.symm hl]
  | 1, _, .query => by
    refine ⟨queryFormula, isDelta0Formula_queryFormula, fun v hv ↦ ?_, fun ns l ↦ ?_⟩
    · have hsub := freeVars_queryFormula_subset hv
      simp only [Finset.mem_range] at hsub ⊢; omega
    · ext ω
      simp only [Set.mem_iUnion, queryFormula, evalFormula_or, evalFormula_and, evalFormula_eq,
        evalFormula_flip, evalFormula_neg, evalTerm_var, evalTerm_numeral, evalTerm_zero,
        oracleEnv_m, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        mem_flipSet_iff, auxSet_def, Set.mem_ofPred_eq, orQuery_apply, Part.mem_some_iff]
      have hcon : ∀ B, oracleEnv ns l B 0 = ns.head := fun B ↦ by
        exact (oracleEnv_lt ns l B (0 : Fin 1)).trans (List.Vector.get_zero ns)
      simp only [hcon]
      cases hbit : ω ns.head <;> simp
  | _, _, .comp (n := n) (m := m) (h := h) (gs := gs) hh hgs => by
    have hgs_ex : ∀ i : Fin n, ∃ G : Formula, IsDelta0Formula G ∧
        freeVars G ⊆ Finset.range (m + 2) ∧
        ∀ (ns : List.Vector ℕ m) (l : ℕ),
          (⋃ B : ℕ, evalFormula (oracleEnv ns l B) G) = auxSet (gs i) ns l :=
      fun i ↦ exists_delta0_auxSet_of_inOR (hgs i)
    choose Gg hGg_d0 hGg_fv hGg_eval using hgs_ex
    obtain ⟨Gh, hGh_d0, hGh_fv, hGh_eval⟩ := exists_delta0_auxSet_of_inOR hh
    let w : ℕ := m + 2 + 2 * n + 1
    let M : ℕ := m + 2 + 2 * n + 2
    let targetsG : Fin n → Fin (m + 2) → ℕ := fun i j ↦
      if hj : j.1 < m then j.1 else if j.1 = m then m + 2 + i.1 else m + 2 + n + i.1
    have htargetsG_inj : ∀ i : Fin n, Function.Injective (targetsG i) := fun i j₁ j₂ heq ↦ by
      dsimp only [targetsG] at heq
      split_ifs at heq with h₁ h₂ h₂ h₂ h₃ h₃ <;> ext <;> omega
    have htargetsG_bd : ∀ (i : Fin n) (j : Fin (m + 2)), targetsG i j < M := fun i j ↦ by
      dsimp only [targetsG]; split_ifs <;> omega
    let targetsH : Fin (n + 2) → ℕ := fun j ↦
      if hj : j.1 < n then m + 2 + j.1 else if j.1 = n then m else m + 2 + 2 * n
    have htargetsH_inj : Function.Injective targetsH := fun j₁ j₂ heq ↦ by
      dsimp only [targetsH] at heq
      split_ifs at heq with h₁ h₂ h₂ h₂ h₃ h₃ <;> ext <;> omega
    have htargetsH_bd : ∀ j : Fin (n + 2), targetsH j < M := fun j ↦ by
      dsimp only [targetsH]; split_ifs <;> omega
    let stepG : Fin n → Formula := fun i ↦
      delta0ExistsLe (m + 2 + n + i.1) w (.var (m + 1))
        (renameFormula (extendInj (targetsG i) M) (Gg i))
    let stepH : Formula :=
      delta0ExistsLe (m + 2 + 2 * n) w (.var (m + 1))
        (renameFormula (extendInj targetsH M) Gh)
    let conjG : Formula := conjList (((List.finRange n).map stepG) ++ [stepH])
    let Gcomp : Formula := wrapExistsLeFrom (m + 2) w (.var (m + 1)) n conjG
    have hstepG_d0 : ∀ i : Fin n, IsDelta0Formula (stepG i) := fun i ↦
      isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
        (isDelta0Formula_renameFormula (extendInj_injective (htargetsG_inj i) (htargetsG_bd i))
          (hGg_d0 i))
    have hstepH_d0 : IsDelta0Formula stepH :=
      isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
        (isDelta0Formula_renameFormula (extendInj_injective htargetsH_inj htargetsH_bd) hGh_d0)
    have hconj_d0 : IsDelta0Formula conjG := by
      refine isDelta0Formula_conjList fun F hF ↦ ?_
      simp only [List.mem_append, List.mem_map, List.mem_finRange, List.mem_singleton] at hF
      rcases hF with ⟨i, _, rfl⟩ | rfl
      · exact hstepG_d0 i
      · exact hstepH_d0
    have hGcomp_d0 : IsDelta0Formula Gcomp :=
      isDelta0Formula_wrapExistsLeFrom n (by omega) (fun i hi ↦ by simp; omega) (by simp; omega)
        hconj_d0
    have hconj_fv : freeVars conjG ⊆ Finset.range (m + 2 + n) := by
      refine freeVars_conjList_subset fun F hF ↦ ?_
      simp only [List.mem_append, List.mem_map, List.mem_finRange, List.mem_singleton] at hF
      rcases hF with ⟨i, _, rfl⟩ | rfl
      · intro v hv
        have hv' := freeVars_delta0ExistsLe_subset _ _ _ _ hv
        simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hv'
        rcases hv' with ⟨hne, rfl | hren⟩
        · simp; omega
        · have hsub := freeVars_rename_extendInj_subset (htargetsG_inj i) (htargetsG_bd i)
            (hGg_fv i) hren
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
          dsimp only [targetsG] at hne ⊢
          split_ifs with hj₁ hj₂
          · simp; omega
          · simp
          · exact False.elim (hne (by simp [hj₁, hj₂]))
      · intro v hv
        have hv' := freeVars_delta0ExistsLe_subset _ _ _ _ hv
        simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hv'
        rcases hv' with ⟨hne, rfl | hren⟩
        · simp; omega
        · have hsub := freeVars_rename_extendInj_subset htargetsH_inj htargetsH_bd hGh_fv hren
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
          dsimp only [targetsH] at hne ⊢
          split_ifs with hj₁ hj₂
          · simp; omega
          · simp; omega
          · exact False.elim (hne (by simp [hj₁, hj₂]))
    have hGcomp_fv : freeVars Gcomp ⊆ Finset.range (m + 2) := by
      intro v hv
      have hv' := freeVars_wrapExistsLeFrom_subset (m + 2) w (.var (m + 1)) n conjG hv
      simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_range] at hv' ⊢
      rcases hv' with rfl | ⟨hvC, hnot⟩
      · omega
      · have hlt := Finset.mem_range.mp (hconj_fv hvC)
        omega
    refine ⟨Gcomp, hGcomp_d0, hGcomp_fv, fun ns l ↦ ?_⟩
    ext ω
    simp only [Set.mem_iUnion, auxSet_def, Set.mem_ofPred_eq, mem_orComp_iff]
    have hstep_eval : ∀ (B : ℕ) (vs : Fin n → ℕ) (η : Env),
        (∀ j : Fin m, η j.1 = ns.get j) →
        η m = l → η (m + 1) = B →
        (∀ i : Fin n, η (m + 2 + i.1) = vs i) →
        (ω ∈ evalFormula η conjG ↔
          (∀ i : Fin n, ∃ bi ≤ B,
            ω ∈ evalFormula (oracleEnv ns (vs i) bi) (Gg i)) ∧
          ∃ bh ≤ B, ω ∈ evalFormula (oracleEnv (List.Vector.ofFn vs) l bh) Gh) := by
      intro B vs η hη_in hη_l hη_B hη_vs
      simp only [conjG, mem_evalFormula_conjList_iff, List.mem_append, List.mem_map,
        List.mem_finRange, List.mem_singleton]
      have hG_iff : ∀ i : Fin n, ω ∈ evalFormula η (stepG i) ↔
          ∃ bi ≤ B, ω ∈ evalFormula (oracleEnv ns (vs i) bi) (Gg i) := fun i ↦ by
        dsimp only [stepG]
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var, hη_B]
        refine exists_congr fun bi ↦ and_congr_right fun _ ↦ ?_
        have hren := evalFormula_rename_extendInj (htargetsG_inj i) (htargetsG_bd i) (hGg_fv i)
          (ξ := envUpdate η (m + 2 + n + i.1) bi) (η := oracleEnv ns (vs i) bi) fun j ↦ by
            dsimp only [targetsG]
            split_ifs with hjm hjeq
            · rw [oracleEnv_lt ns (vs i) bi ⟨j.1, hjm⟩, envUpdate_of_ne _ _ (by omega),
                hη_in ⟨j.1, hjm⟩]
            · have hji : j.1 = m := hjeq
              rw [hji, oracleEnv_m, envUpdate_of_ne _ _ (by omega), hη_vs i]
            · have hji : j.1 = m + 1 := by omega
              rw [hji, oracleEnv_succ_m, envUpdate_same]
        rw [hren]
      have hH_iff : ω ∈ evalFormula η stepH ↔
          ∃ bh ≤ B, ω ∈ evalFormula (oracleEnv (List.Vector.ofFn vs) l bh) Gh := by
        dsimp only [stepH]
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var, hη_B]
        refine exists_congr fun bh ↦ and_congr_right fun _ ↦ ?_
        have hren := evalFormula_rename_extendInj htargetsH_inj htargetsH_bd hGh_fv
          (ξ := envUpdate η (m + 2 + 2 * n) bh)
          (η := oracleEnv (List.Vector.ofFn vs) l bh) fun j ↦ by
            dsimp only [targetsH]
            split_ifs with hjn hjeq
            · rw [oracleEnv_lt _ l bh ⟨j.1, hjn⟩, List.Vector.get_ofFn,
                envUpdate_of_ne _ _ (by omega), hη_vs ⟨j.1, hjn⟩]
            · have hjn' : j.1 = n := hjeq
              rw [hjn', oracleEnv_m, envUpdate_of_ne _ _ (by omega), hη_l]
            · have hjn' : j.1 = n + 1 := by omega
              rw [hjn', oracleEnv_succ_m, envUpdate_same]
        rw [hren]
      refine ⟨fun h ↦ ⟨fun i ↦ (hG_iff i).mp (h (stepG i) (Or.inl ⟨i, trivial, rfl⟩)),
          hH_iff.mp (h stepH (Or.inr rfl))⟩,
        fun ⟨hGi, hH⟩ F hF ↦ ?_⟩
      rcases hF with ⟨i, _, rfl⟩ | rfl
      · exact (hG_iff i).mpr (hGi i)
      · exact hH_iff.mpr hH
    refine ⟨?_, ?_⟩
    · rintro ⟨B, hB⟩
      dsimp only [Gcomp] at hB
      rw [evalFormula_wrapExistsLeFrom_mem_iff n (by omega) (by simp; omega)
        (fun j _ ↦ by simp; omega)] at hB
      obtain ⟨vs, _, hconj⟩ := hB
      obtain ⟨hGs, bh, _, hGh⟩ := (hstep_eval B vs _
        (fun j ↦ by simp [show ¬ (m + 2 ≤ j.1 ∧ j.1 < m + 2 + n) by omega])
        (by simp) (by simp)
        (fun i ↦ by
          have hcnd : m + 2 ≤ m + 2 + i.1 ∧ m + 2 + i.1 < m + 2 + n := by omega
          simp [hcnd])).mp hconj
      refine ⟨List.Vector.ofFn vs, fun i ↦ ?_, ?_⟩
      · obtain ⟨bi, _, hbi⟩ := hGs i
        have hi : ω ∈ ⋃ B, evalFormula (oracleEnv ns (vs i) B) (Gg i) :=
          Set.mem_iUnion.mpr ⟨bi, hbi⟩
        rw [hGg_eval i ns (vs i), auxSet_def, Set.mem_ofPred_eq] at hi
        simpa using hi
      · have hh : ω ∈ ⋃ B, evalFormula (oracleEnv (List.Vector.ofFn vs) l B) Gh :=
          Set.mem_iUnion.mpr ⟨bh, hGh⟩
        rwa [hGh_eval (List.Vector.ofFn vs) l, auxSet_def, Set.mem_ofPred_eq] at hh
    · rintro ⟨vs, hgs_mem, hh_mem⟩
      have hbi_ex : ∀ i : Fin n, ∃ bi : ℕ, ω ∈ evalFormula (oracleEnv ns (vs.get i) bi) (Gg i) := by
        intro i
        have hi : ω ∈ auxSet (gs i) ns (vs.get i) := mem_auxSet_iff.mpr (hgs_mem i)
        rwa [← hGg_eval i ns (vs.get i), Set.mem_iUnion] at hi
      choose bVec hbVec using hbi_ex
      have hh' : ω ∈ auxSet h vs l := mem_auxSet_iff.mpr hh_mem
      rw [← hGh_eval vs l, Set.mem_iUnion] at hh'
      obtain ⟨bh, hbh⟩ := hh'
      let gBd : Fin n → ℕ := fun i ↦ max (vs.get i) (bVec i)
      let supG : ℕ := (Finset.univ : Finset (Fin n)).sup gBd
      let B := max bh supG
      refine ⟨B, ?_⟩
      dsimp only [Gcomp]
      rw [evalFormula_wrapExistsLeFrom_mem_iff n (by omega) (by simp; omega)
        (fun j _ ↦ by simp; omega)]
      refine ⟨vs.get, fun i ↦ ?_, ?_⟩
      · simp only [evalTerm_var, oracleEnv_succ_m]
        have hle_sup : gBd i ≤ supG := Finset.le_sup (Finset.mem_univ i)
        exact le_trans (le_max_left _ _) (le_trans hle_sup (le_max_right bh supG))
      · refine (hstep_eval B vs.get _
          (fun j ↦ by simp [show ¬ (m + 2 ≤ j.1 ∧ j.1 < m + 2 + n) by omega])
          (by simp) (by simp)
          (fun i ↦ by
            have hcnd : m + 2 ≤ m + 2 + i.1 ∧ m + 2 + i.1 < m + 2 + n := by omega
            simp [hcnd])).mpr ⟨fun i ↦ ⟨bVec i, ?_, hbVec i⟩, ⟨bh, le_max_left _ _, ?_⟩⟩
        · have hle_sup : gBd i ≤ supG := Finset.le_sup (Finset.mem_univ i)
          exact le_trans (le_max_right _ _) (le_trans hle_sup (le_max_right bh supG))
        · simpa using hbh
  | _, _, .prec (n := n) (h := h) (g := g) hh hg => by
    obtain ⟨Gh, hGh_d0, hGh_fv, hGh_eval⟩ := exists_delta0_auxSet_of_inOR hh
    obtain ⟨Gg, hGg_d0, hGg_fv, hGg_eval⟩ := exists_delta0_auxSet_of_inOR hg
    let Bvar : ℕ := n + 2
    let c : ℕ := n + 3
    let ivar : ℕ := n + 4
    let u : ℕ := n + 5
    let v : ℕ := n + 6
    let bLoc : ℕ := n + 7
    let w : ℕ := n + 8
    let M : ℕ := n + 9
    let targetsH : Fin (n + 2) → ℕ := fun j ↦
      if hj : j.1 < n then j.1 + 1 else if j.1 = n then u else bLoc
    have htargetsH_inj : Function.Injective targetsH := fun j₁ j₂ heq ↦ by
      dsimp only [targetsH] at heq
      split_ifs at heq with h₁ h₂ h₂ h₂ h₃ h₃ <;> ext <;> omega
    have htargetsH_bd : ∀ j : Fin (n + 2), targetsH j < M := fun j ↦ by
      dsimp only [targetsH]; split_ifs <;> omega
    let targetsG : Fin (n + 4) → ℕ := fun j ↦
      if j.1 = 0 then u
      else if j.1 = 1 then ivar
      else if hj : j.1 < n + 2 then j.1 - 1
      else if j.1 = n + 2 then v
      else bLoc
    have htargetsG_inj : Function.Injective targetsG := fun j₁ j₂ heq ↦ by
      dsimp only [targetsG] at heq
      split_ifs at heq with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ <;> ext <;> omega
    have htargetsG_bd : ∀ j : Fin (n + 4), targetsG j < M := fun j ↦ by
      dsimp only [targetsG]; split_ifs <;> omega
    let basePart : Formula :=
      delta0ExistsLe u w (.var c)
        (.and (betaFormula (.var c) .zero (.var u))
          (delta0ExistsLe bLoc w (.var Bvar) (renameFormula (extendInj targetsH M) Gh)))
    let stepPart : Formula :=
      delta0ForallLt ivar w (.var 0)
        (delta0ExistsLe u w (.var c)
          (delta0ExistsLe v w (.var c)
            (.and (betaFormula (.var c) (.var ivar) (.var u))
              (.and (betaFormula (.var c) (.succ (.var ivar)) (.var v))
                (delta0ExistsLe bLoc w (.var Bvar)
                  (renameFormula (extendInj targetsG M) Gg))))))
    let Gprec : Formula :=
      delta0ExistsLe c w (.var Bvar)
        (.and basePart (.and stepPart (betaFormula (.var c) (.var 0) (.var (n + 1)))))
    have hbase_d0 : IsDelta0Formula basePart :=
      isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
        (.and (isDelta0Formula_betaFormula _ _ _)
          (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
            (isDelta0Formula_renameFormula
              (extendInj_injective htargetsH_inj htargetsH_bd) hGh_d0)))
    have hstep_d0 : IsDelta0Formula stepPart :=
      isDelta0Formula_delta0ForallLt _ (by omega) (by simp) (by simp)
        (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
          (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
            (.and (isDelta0Formula_betaFormula _ _ _)
              (.and (isDelta0Formula_betaFormula _ _ _)
                (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
                  (isDelta0Formula_renameFormula
                    (extendInj_injective htargetsG_inj htargetsG_bd) hGg_d0))))))
    have hGprec_d0 : IsDelta0Formula Gprec :=
      isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
        (.and hbase_d0 (.and hstep_d0 (isDelta0Formula_betaFormula _ _ _)))
    have hGprec_fv : freeVars Gprec ⊆ Finset.range (n + 3) := by
      intro x hx
      have hx1 := freeVars_delta0ExistsLe_subset _ _ _ _ hx
      simp only [freeVarsTerm_var, freeVars_and, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_range] at hx1 ⊢
      rcases hx1 with ⟨hxc, rfl | hxBase | hxStep | hxEnd⟩
      · omega
      · have hb1 := freeVars_delta0ExistsLe_subset _ _ _ _ hxBase
        simp only [freeVarsTerm_var, freeVars_and, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hb1
        rcases hb1 with ⟨hxu, rfl | hbBeta | hbLoc⟩
        · simp only [u, c] at hxu; omega
        · have hb := freeVars_betaFormula_subset _ _ _ hbBeta
          simp only [freeVarsTerm_var, freeVarsTerm_zero, Finset.mem_union,
            Finset.mem_singleton, Finset.notMem_empty] at hb
          rcases hb with (rfl | hfalse) | rfl
          · exact False.elim (hxc rfl)
          · exact False.elim hfalse
          · exact False.elim (hxu rfl)
        · have hb2 := freeVars_delta0ExistsLe_subset _ _ _ _ hbLoc
          simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
            Finset.mem_singleton] at hb2
          rcases hb2 with ⟨hxb, rfl | hren⟩
          · omega
          · have hsub := freeVars_rename_extendInj_subset htargetsH_inj htargetsH_bd hGh_fv hren
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
            dsimp only [targetsH] at hxb hxu ⊢
            split_ifs with hj1 hj2
            · omega
            · exact False.elim (hxu (by simp [hj2]))
            · exact False.elim (hxb (by simp [hj1, hj2]))
      · have hs1 := freeVars_delta0ForallLt_subset _ _ _ _ hxStep
        simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hs1
        rcases hs1 with ⟨hxi, rfl | hs2⟩
        · omega
        · have hs2' := freeVars_delta0ExistsLe_subset _ _ _ _ hs2
          simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
            Finset.mem_singleton] at hs2'
          rcases hs2' with ⟨hxu, rfl | hs3⟩
          · simp only [u, c] at hxu; omega
          · have hs3' := freeVars_delta0ExistsLe_subset _ _ _ _ hs3
            simp only [freeVarsTerm_var, freeVars_and, Finset.mem_erase, Finset.mem_union,
              Finset.mem_singleton] at hs3'
            rcases hs3' with ⟨hxv, rfl | hb1 | hb2 | hs4⟩
            · simp only [v, c] at hxv; omega
            · have hb := freeVars_betaFormula_subset _ _ _ hb1
              simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hb
              rcases hb with (rfl | rfl) | rfl
              · exact False.elim (hxc rfl)
              · exact False.elim (hxi rfl)
              · exact False.elim (hxu rfl)
            · have hb := freeVars_betaFormula_subset _ _ _ hb2
              simp only [freeVarsTerm_var, freeVarsTerm_succ, Finset.mem_union,
                Finset.mem_singleton] at hb
              rcases hb with (rfl | rfl) | rfl
              · exact False.elim (hxc rfl)
              · exact False.elim (hxi rfl)
              · exact False.elim (hxv rfl)
            · have hs5 := freeVars_delta0ExistsLe_subset _ _ _ _ hs4
              simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
                Finset.mem_singleton] at hs5
              rcases hs5 with ⟨hxb, rfl | hren⟩
              · omega
              · have hsub := freeVars_rename_extendInj_subset htargetsG_inj htargetsG_bd hGg_fv hren
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
                dsimp only [targetsG] at hxb hxv hxu hxi ⊢
                split_ifs with hj0 hj1 hj2 hj3
                · exact False.elim (hxu (by simp [hj0]))
                · exact False.elim (hxi (by simp [hj1]))
                · omega
                · exact False.elim (hxv (by simp [hj3]))
                · exact False.elim (hxb (by simp [hj0, hj1, hj2, hj3]))
      · have hb := freeVars_betaFormula_subset _ _ _ hxEnd
        simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hb
        rcases hb with (rfl | rfl) | rfl <;> omega
    refine ⟨Gprec, hGprec_d0, hGprec_fv, fun ns l ↦ ?_⟩
    ext ω
    simp only [Set.mem_iUnion]
    have hPrecEq : auxSet (orPrec h g) ns l = auxSet (orPrec h g) (ns.head ::ᵥ ns.tail) l := by
      rw [List.Vector.cons_head_tail]
    rw [hPrecEq, auxSet_orPrec_iff]
    let x₀ : ℕ := ns.head
    let rest : List.Vector ℕ n := ns.tail
    have hGprec_iff : ∀ B : ℕ, ω ∈ evalFormula (oracleEnv ns l B) Gprec ↔
        ∃ vc ≤ B,
          (∃ vu ≤ vc, Nat.beta vc 0 = vu ∧ ∃ b₀ ≤ B,
            ω ∈ evalFormula (oracleEnv rest vu b₀) Gh) ∧
          (∀ i < x₀, ∃ vu ≤ vc, ∃ vv ≤ vc, Nat.beta vc i = vu ∧ Nat.beta vc (i + 1) = vv ∧
            ∃ b₁ ≤ B, ω ∈ evalFormula (oracleEnv (vu ::ᵥ i ::ᵥ rest) vv b₁) Gg) ∧
          Nat.beta vc x₀ = l := by
      intro B
      dsimp only [Gprec]
      rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
      simp only [evalTerm_var]
      rw [oracleEnv_succ_m]
      refine exists_congr fun vc ↦ and_congr_right fun _ ↦ ?_
      let ξc := envUpdate (oracleEnv ns l B) c vc
      have hξc_B : ξc Bvar = B := by
        dsimp only [ξc, Bvar]; rw [envUpdate_of_ne _ _ (by omega), oracleEnv_succ_m]
      have hξc_c : ξc c = vc := envUpdate_same _ _ _
      have hξc_x0 : ξc 0 = x₀ := by
        dsimp only [ξc, x₀]
        rw [envUpdate_of_ne _ _ (by omega)]
        exact (oracleEnv_lt ns l B (0 : Fin (n + 1))).trans (List.Vector.get_zero ns)
      have hξc_l : ξc (n + 1) = l := by
        dsimp only [ξc]; rw [envUpdate_of_ne _ _ (by omega), oracleEnv_m]
      have hξc_rest : ∀ j : Fin n, ξc (j.1 + 1) = rest.get j := fun j ↦ by
        dsimp only [ξc, rest]
        rw [envUpdate_of_ne _ _ (by omega)]
        exact (oracleEnv_lt ns l B j.succ).trans (List.Vector.get_tail_succ ns j).symm
      have hbase_iff : ω ∈ evalFormula ξc basePart ↔
          ∃ vu ≤ vc, Nat.beta vc 0 = vu ∧ ∃ b₀ ≤ B, ω ∈ evalFormula (oracleEnv rest vu b₀) Gh := by
        dsimp only [basePart]
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var, hξc_c]
        refine exists_congr fun vu ↦ and_congr_right fun _ ↦ ?_
        let ξu := envUpdate ξc u vu
        have hξu_c : ξu c = vc := by dsimp only [ξu]; rw [envUpdate_of_ne _ _ (by omega), hξc_c]
        have hξu_u : ξu u = vu := envUpdate_same _ _ _
        have hξu_B : ξu Bvar = B := by dsimp only [ξu]; rw [envUpdate_of_ne _ _ (by omega), hξc_B]
        rw [evalFormula_and, Set.mem_inter_iff, mem_evalFormula_betaFormula_iff, evalTerm_var,
          evalTerm_zero, evalTerm_var]
        change (Nat.beta (ξu c) 0 = ξu u ∧ _) ↔ _
        rw [hξu_c, hξu_u,
          evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var]
        change (_ ∧ ∃ b₀ ≤ ξu Bvar, _) ↔ _
        rw [hξu_B]
        refine and_congr_right fun _ ↦ exists_congr fun b₀ ↦ and_congr_right fun _ ↦ ?_
        have hren := evalFormula_rename_extendInj htargetsH_inj htargetsH_bd hGh_fv
          (ξ := envUpdate ξu bLoc b₀) (η := oracleEnv rest vu b₀) fun j ↦ by
            dsimp only [targetsH]
            split_ifs with hjn hjeq
            · rw [oracleEnv_lt rest vu b₀ ⟨j.1, hjn⟩, envUpdate_of_ne _ _ (by omega)]
              dsimp only [ξu]; rw [envUpdate_of_ne _ _ (by omega), hξc_rest ⟨j.1, hjn⟩]
            · have hjn' : j.1 = n := hjeq
              rw [hjn', oracleEnv_m, envUpdate_of_ne _ _ (by omega), hξu_u]
            · have hjn' : j.1 = n + 1 := by omega
              rw [hjn', oracleEnv_succ_m, envUpdate_same]
        rw [hren]
      have hstep_iff : ω ∈ evalFormula ξc stepPart ↔
          ∀ i < x₀, ∃ vu ≤ vc, ∃ vv ≤ vc, Nat.beta vc i = vu ∧ Nat.beta vc (i + 1) = vv ∧
            ∃ b₁ ≤ B, ω ∈ evalFormula (oracleEnv (vu ::ᵥ i ::ᵥ rest) vv b₁) Gg := by
        dsimp only [stepPart]
        rw [evalFormula_delta0ForallLt_mem_iff (by omega) (by simp) (by simp)]
        simp only [evalTerm_var, hξc_x0]
        refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
        let ξi := envUpdate ξc ivar i
        have hξi_c : ξi c = vc := by dsimp only [ξi]; rw [envUpdate_of_ne _ _ (by omega), hξc_c]
        have hξi_i : ξi ivar = i := envUpdate_same _ _ _
        have hξi_B : ξi Bvar = B := by dsimp only [ξi]; rw [envUpdate_of_ne _ _ (by omega), hξc_B]
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var]
        change (∃ vu ≤ ξi c, _) ↔ _
        rw [hξi_c]
        refine exists_congr fun vu ↦ and_congr_right fun _ ↦ ?_
        let ξu := envUpdate ξi u vu
        have hξu_c : ξu c = vc := by dsimp only [ξu]; rw [envUpdate_of_ne _ _ (by omega), hξi_c]
        have hξu_i : ξu ivar = i := by dsimp only [ξu]; rw [envUpdate_of_ne _ _ (by omega), hξi_i]
        have hξu_u : ξu u = vu := envUpdate_same _ _ _
        have hξu_B : ξu Bvar = B := by dsimp only [ξu]; rw [envUpdate_of_ne _ _ (by omega), hξi_B]
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var]
        change (∃ vv ≤ ξu c, _) ↔ _
        rw [hξu_c]
        refine exists_congr fun vv ↦ and_congr_right fun _ ↦ ?_
        let ξv := envUpdate ξu v vv
        have hξv_c : ξv c = vc := by dsimp only [ξv]; rw [envUpdate_of_ne _ _ (by omega), hξu_c]
        have hξv_i : ξv ivar = i := by dsimp only [ξv]; rw [envUpdate_of_ne _ _ (by omega), hξu_i]
        have hξv_u : ξv u = vu := by dsimp only [ξv]; rw [envUpdate_of_ne _ _ (by omega), hξu_u]
        have hξv_v : ξv v = vv := envUpdate_same _ _ _
        have hξv_B : ξv Bvar = B := by dsimp only [ξv]; rw [envUpdate_of_ne _ _ (by omega), hξu_B]
        rw [evalFormula_and, evalFormula_and, Set.mem_inter_iff, Set.mem_inter_iff,
          mem_evalFormula_betaFormula_iff, mem_evalFormula_betaFormula_iff,
          evalTerm_var, evalTerm_var, evalTerm_var, evalTerm_succ]
        change (Nat.beta (ξv c) (ξv ivar) = ξv u ∧
            Nat.beta (ξv c) (evalTerm ξv (.var ivar) + 1) = evalTerm ξv (.var v) ∧ _) ↔ _
        simp only [evalTerm_var]
        rw [hξv_c, hξv_i, hξv_u, hξv_v,
          evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var]
        change (_ ∧ _ ∧ ∃ b₁ ≤ ξv Bvar, _) ↔ _
        rw [hξv_B]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
          exists_congr fun b₁ ↦ and_congr_right fun _ ↦ ?_
        have hren := evalFormula_rename_extendInj htargetsG_inj htargetsG_bd hGg_fv
          (ξ := envUpdate ξv bLoc b₁) (η := oracleEnv (vu ::ᵥ i ::ᵥ rest) vv b₁) fun j ↦ by
            dsimp only [targetsG]
            split_ifs with hj0 hj1 hjn hjeq
            · rw [hj0]
              exact (oracleEnv_lt (vu ::ᵥ i ::ᵥ rest) vv b₁ 0).trans
                ((List.Vector.get_cons_zero _ _).trans
                  (by rw [envUpdate_of_ne _ _ (by omega), hξv_u]))
            · rw [hj1]
              exact (oracleEnv_lt (vu ::ᵥ i ::ᵥ rest) vv b₁ 1).trans
                ((List.Vector.get_cons_succ _ _ 0).trans
                  ((List.Vector.get_cons_zero _ _).trans
                    (by rw [envUpdate_of_ne _ _ (by omega), hξv_i])))
            · have hk : j.1 - 2 < n := by omega
              rw [oracleEnv_lt _ vv b₁ ⟨j.1, hjn⟩, envUpdate_of_ne _ _ (by omega)]
              dsimp only [ξv, ξu, ξi]
              iterate 3 rw [envUpdate_of_ne _ _ (by omega)]
              have hrest_get : (vu ::ᵥ i ::ᵥ rest).get ⟨j.1, hjn⟩ = rest.get ⟨j.1 - 2, hk⟩ := by
                have heq_idx : (⟨j.1, hjn⟩ : Fin (n + 2)) = (⟨j.1 - 2, hk⟩ : Fin n).succ.succ :=
                  Fin.ext (by simp; omega)
                rw [heq_idx, List.Vector.get_cons_succ, List.Vector.get_cons_succ]
              rw [hrest_get, show j.1 - 1 = (j.1 - 2) + 1 by omega, hξc_rest ⟨j.1 - 2, hk⟩]
            · rw [hjeq, oracleEnv_m, envUpdate_of_ne _ _ (by omega), hξv_v]
            · have hjn' : j.1 = n + 3 := by omega
              rw [hjn', oracleEnv_succ_m, envUpdate_same]
        rw [hren]
      have hend_iff : ω ∈ evalFormula ξc (betaFormula (.var c) (.var 0) (.var (n + 1))) ↔
          Nat.beta vc x₀ = l := by
        rw [mem_evalFormula_betaFormula_iff, evalTerm_var, evalTerm_var, evalTerm_var,
          hξc_c, hξc_x0, hξc_l]
      rw [evalFormula_and, evalFormula_and, Set.mem_inter_iff, Set.mem_inter_iff,
        hbase_iff, hstep_iff, hend_iff]
    simp_rw [hGprec_iff]
    refine ⟨fun ⟨B, vc, _, hbase, hstep, hend⟩ ↦ ?_, fun ⟨seq, h0, hsteps, hlast⟩ ↦ ?_⟩
    · refine ⟨fun k ↦ Nat.beta vc k.1, ?_, fun i ↦ ?_, hend⟩
      · obtain ⟨vu, _, hbu, b₀, _, hb0⟩ := hbase
        have h0' : ω ∈ ⋃ B, evalFormula (oracleEnv rest vu B) Gh := Set.mem_iUnion.mpr ⟨b₀, hb0⟩
        rw [hGh_eval rest vu, auxSet_def, Set.mem_ofPred_eq] at h0'
        simpa [hbu] using h0'
      · obtain ⟨vu, _, vv, _, hbu, hbv, b₁, _, hb1⟩ := hstep i.1 i.2
        have h1' : ω ∈ ⋃ B, evalFormula (oracleEnv (vu ::ᵥ i.1 ::ᵥ rest) vv B) Gg :=
          Set.mem_iUnion.mpr ⟨b₁, hb1⟩
        rw [hGg_eval (vu ::ᵥ i.1 ::ᵥ rest) vv, auxSet_def, Set.mem_ofPred_eq] at h1'
        simpa [hbu, hbv] using h1'
    · let seqList : List ℕ := List.ofFn seq
      let vc := Nat.unbeta seqList
      have hbeta_seq : ∀ k : Fin (x₀ + 1), Nat.beta vc k.1 = seq k := fun k ↦ by
        have hk : k.1 < seqList.length := by simpa [seqList] using k.isLt
        have hget : seqList[k.1]'hk = seq k := by
          dsimp only [seqList]; rw [List.getElem_ofFn]
        exact (Nat.beta_unbeta_coe seqList ⟨k.1, hk⟩).trans hget
      have hb0_ex : ∃ b₀ : ℕ, ω ∈ evalFormula (oracleEnv rest (seq 0) b₀) Gh := by
        have h0' : ω ∈ auxSet h rest (seq 0) := mem_auxSet_iff.mpr h0
        rwa [← hGh_eval rest (seq 0), Set.mem_iUnion] at h0'
      obtain ⟨b₀, hb₀⟩ := hb0_ex
      have hbi_ex : ∀ i : Fin x₀, ∃ b₁ : ℕ,
          ω ∈ evalFormula (oracleEnv (seq i.castSucc ::ᵥ i.1 ::ᵥ rest) (seq i.succ) b₁) Gg := by
        intro i
        have hi : ω ∈ auxSet g (seq i.castSucc ::ᵥ i.1 ::ᵥ rest) (seq i.succ) :=
          mem_auxSet_iff.mpr (hsteps i)
        rwa [← hGg_eval (seq i.castSucc ::ᵥ i.1 ::ᵥ rest) (seq i.succ), Set.mem_iUnion] at hi
      choose bStep hbStep using hbi_ex
      let supStep := (Finset.range x₀).sup fun i ↦ if hi : i < x₀ then bStep ⟨i, hi⟩ else 0
      let B := max vc (max b₀ supStep)
      refine ⟨B, vc, le_max_left _ _, ⟨seq 0, ?_, ?_, b₀,
          le_trans (le_max_left _ _) (le_max_right _ _), hb₀⟩,
        fun i hi ↦ ⟨seq ⟨i, Nat.lt_succ_of_lt hi⟩, ?_,
          seq ⟨i + 1, Nat.succ_lt_succ hi⟩, ?_,
          hbeta_seq ⟨i, Nat.lt_succ_of_lt hi⟩, hbeta_seq ⟨i + 1, Nat.succ_lt_succ hi⟩,
          bStep ⟨i, hi⟩, ?_, hbStep ⟨i, hi⟩⟩,
        (hbeta_seq (Fin.last x₀)).trans hlast⟩
      · rw [← hbeta_seq 0]; exact nat_beta_le vc 0
      · simpa using hbeta_seq 0
      · rw [← hbeta_seq ⟨i, Nat.lt_succ_of_lt hi⟩]; exact nat_beta_le vc i
      · rw [← hbeta_seq ⟨i + 1, Nat.succ_lt_succ hi⟩]; exact nat_beta_le vc (i + 1)
      · have hsup : bStep ⟨i, hi⟩ ≤ supStep := by
          have hmem : i ∈ Finset.range x₀ := Finset.mem_range.mpr hi
          simpa [supStep, hi] using
            Finset.le_sup (f := fun j ↦ if hj : j < x₀ then bStep ⟨j, hj⟩ else 0) hmem
        exact le_trans hsup (le_trans (le_max_right _ _) (le_max_right _ _))
  | _, _, .min (n := n) (g := g) hg => by
    obtain ⟨Gg, hGg_d0, hGg_fv, hGg_eval⟩ := exists_delta0_auxSet_of_inOR hg
    let Bvar : ℕ := n + 1
    let z : ℕ := n + 2
    let v : ℕ := n + 3
    let bLoc : ℕ := n + 4
    let w : ℕ := n + 5
    let zZero : ℕ := n + 6
    let M : ℕ := n + 7
    let targetsHit : Fin (n + 3) → ℕ := fun j ↦
      if hj : j.1 < n then j.1 else if j.1 = n then n else if j.1 = n + 1 then zZero else bLoc
    have htargetsHit_inj : Function.Injective targetsHit := fun j₁ j₂ heq ↦ by
      dsimp only [targetsHit] at heq
      split_ifs at heq with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ <;> ext <;> omega
    have htargetsHit_bd : ∀ j : Fin (n + 3), targetsHit j < M := fun j ↦ by
      dsimp only [targetsHit]; split_ifs <;> omega
    let targetsLt : Fin (n + 3) → ℕ := fun j ↦
      if hj : j.1 < n then j.1 else if j.1 = n then z else if j.1 = n + 1 then v else bLoc
    have htargetsLt_inj : Function.Injective targetsLt := fun j₁ j₂ heq ↦ by
      dsimp only [targetsLt] at heq
      split_ifs at heq with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ <;> ext <;> omega
    have htargetsLt_bd : ∀ j : Fin (n + 3), targetsLt j < M := fun j ↦ by
      dsimp only [targetsLt]; split_ifs <;> omega
    let hitZero : Formula :=
      delta0ExistsLe zZero w (.var Bvar)
        (.and (.eq (.var zZero) .zero)
          (delta0ExistsLe bLoc w (.var Bvar) (renameFormula (extendInj targetsHit M) Gg)))
    let ltLoop : Formula :=
      delta0ForallLt z w (.var n)
        (delta0ExistsLe v w (.var Bvar)
          (.and (.neg (.eq (.var v) .zero))
            (delta0ExistsLe bLoc w (.var Bvar) (renameFormula (extendInj targetsLt M) Gg))))
    let Gmin : Formula := .and hitZero ltLoop
    have hhit_d0 : IsDelta0Formula hitZero :=
      isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
        (.and (.eq _ _)
          (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
          (isDelta0Formula_renameFormula (extendInj_injective htargetsHit_inj htargetsHit_bd)
            hGg_d0)))
    have hlt_d0 : IsDelta0Formula ltLoop :=
      isDelta0Formula_delta0ForallLt _ (by omega) (by simp; omega) (by simp; omega)
        (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
          (.and (.neg (.eq _ _))
            (isDelta0Formula_delta0ExistsLe _ (by omega) (by simp; omega) (by simp; omega)
              (isDelta0Formula_renameFormula (extendInj_injective htargetsLt_inj htargetsLt_bd)
                hGg_d0))))
    have hGmin_d0 : IsDelta0Formula Gmin := .and hhit_d0 hlt_d0
    have hGmin_fv : freeVars Gmin ⊆ Finset.range (n + 2) := by
      intro x hx
      simp only [Gmin, freeVars_and, Finset.mem_union, Finset.mem_range] at hx ⊢
      rcases hx with hxHit | hxLt
      · have hh1 := freeVars_delta0ExistsLe_subset _ _ _ _ hxHit
        simp only [freeVarsTerm_var, freeVars_and, freeVars_eq, freeVarsTerm_zero,
          Finset.union_empty, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hh1
        rcases hh1 with ⟨hxzz, rfl | rfl | hh2⟩
        · omega
        · exact False.elim (hxzz rfl)
        · have hh3 := freeVars_delta0ExistsLe_subset _ _ _ _ hh2
          simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
            Finset.mem_singleton] at hh3
          rcases hh3 with ⟨hxb, rfl | hren⟩
          · omega
          · have hsub := freeVars_rename_extendInj_subset htargetsHit_inj htargetsHit_bd hGg_fv hren
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
            dsimp only [targetsHit] at hxb hxzz ⊢
            split_ifs with hj1 hj2 hj3
            · omega
            · omega
            · exact False.elim (hxzz (by simp [hj3]))
            · exact False.elim (hxb (by simp [hj1, hj2, hj3]))
      · have hl1 := freeVars_delta0ForallLt_subset _ _ _ _ hxLt
        simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hl1
        rcases hl1 with ⟨hxz, rfl | hl2⟩
        · omega
        · have hl2' := freeVars_delta0ExistsLe_subset _ _ _ _ hl2
          simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union, freeVars_and,
            freeVars_neg, freeVars_eq, freeVarsTerm_zero, Finset.union_empty,
            Finset.mem_singleton] at hl2'
          rcases hl2' with ⟨hxv, rfl | rfl | hl3⟩
          · omega
          · exact False.elim (hxv rfl)
          · have hl4 := freeVars_delta0ExistsLe_subset _ _ _ _ hl3
            simp only [freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
              Finset.mem_singleton] at hl4
            rcases hl4 with ⟨hxb, rfl | hren⟩
            · omega
            · have hsub := freeVars_rename_extendInj_subset htargetsLt_inj htargetsLt_bd hGg_fv hren
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsub
              dsimp only [targetsLt] at hxb hxv hxz ⊢
              split_ifs with hj1 hj2 hj3
              · omega
              · exact False.elim (hxz (by simp [hj2]))
              · exact False.elim (hxv (by simp [hj3]))
              · exact False.elim (hxb (by simp [hj1, hj2, hj3]))
    refine ⟨Gmin, hGmin_d0, hGmin_fv, fun ns l ↦ ?_⟩
    ext ω
    simp only [Set.mem_iUnion, auxSet_def, Set.mem_ofPred_eq, mem_orMin_iff]
    have hGmin_iff : ∀ B : ℕ, ω ∈ evalFormula (oracleEnv ns l B) Gmin ↔
        (∃ b₀ ≤ B, ω ∈ evalFormula (oracleEnv (vecSnoc ns l) 0 b₀) Gg) ∧
        (∀ vz < l, ∃ vv ≤ B, 0 < vv ∧ ∃ b₁ ≤ B,
          ω ∈ evalFormula (oracleEnv (vecSnoc ns vz) vv b₁) Gg) := by
      intro B
      let ξ := oracleEnv ns l B
      have hξB : ξ Bvar = B := oracleEnv_succ_m ns l B
      have hhit_ren : ∀ b₀ : ℕ,
          evalFormula (envUpdate (envUpdate ξ zZero 0) bLoc b₀)
            (renameFormula (extendInj targetsHit M) Gg) =
          evalFormula (oracleEnv (vecSnoc ns l) 0 b₀) Gg := fun b₀ ↦
        evalFormula_rename_extendInj htargetsHit_inj htargetsHit_bd hGg_fv fun j ↦ by
          dsimp only [targetsHit]
          split_ifs with hjn hj1 hj2
          · refine (oracleEnv_lt (vecSnoc ns l) 0 b₀ ⟨j.1, Nat.lt_succ_of_lt hjn⟩).trans ?_
            rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega)]
            exact (get_vecSnoc_castSucc ns l ⟨j.1, hjn⟩).trans
              (oracleEnv_lt ns l B ⟨j.1, hjn⟩).symm
          · rw [hj1]
            refine (oracleEnv_lt (vecSnoc ns l) 0 b₀ ⟨n, Nat.lt_succ_self n⟩).trans ?_
            rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega)]
            exact (get_vecSnoc_last ns l).trans (oracleEnv_m ns l B).symm
          · rw [hj2, oracleEnv_m, envUpdate_of_ne _ _ (by omega), envUpdate_same]
          · have hjn' : j.1 = n + 2 := by omega
            rw [hjn', oracleEnv_succ_m, envUpdate_same]
      have hhit_iff : ω ∈ evalFormula ξ hitZero ↔
          ∃ b₀ ≤ B, ω ∈ evalFormula (oracleEnv (vecSnoc ns l) 0 b₀) Gg := by
        dsimp only [hitZero]
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var, hξB]
        refine ⟨fun ⟨vz0, _, hbody⟩ ↦ ?_, fun ⟨b₀, hb₀, hG⟩ ↦ ⟨0, Nat.zero_le B, ?_⟩⟩
        · rw [evalFormula_and, evalFormula_eq, evalTerm_var, evalTerm_zero, envUpdate_same,
            Set.mem_inter_iff] at hbody
          rcases hbody with ⟨heq0, hloc⟩
          have hz0 : vz0 = 0 := by by_contra hne; simp [hne] at heq0
          subst hz0
          rw [evalFormula_delta0ExistsLe_mem_iff
            (by omega) (by simp; omega) (by simp; omega)] at hloc
          simp only [evalTerm_var] at hloc
          change ∃ vx ≤ envUpdate ξ zZero 0 Bvar, _ at hloc
          have hξz_B : envUpdate ξ zZero 0 Bvar = B := by
            rw [envUpdate_of_ne _ _ (by omega), hξB]
          rw [hξz_B] at hloc
          obtain ⟨b₀, hb₀, hG⟩ := hloc
          exact ⟨b₀, hb₀, (hhit_ren b₀) ▸ hG⟩
        · rw [evalFormula_and, evalFormula_eq, evalTerm_var, evalTerm_zero, envUpdate_same,
            Set.mem_inter_iff]
          refine ⟨by simp, ?_⟩
          rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
          simp only [evalTerm_var]
          have hξz_B : envUpdate ξ zZero 0 Bvar = B := by
            rw [envUpdate_of_ne _ _ (by omega), hξB]
          rw [hξz_B]
          exact ⟨b₀, hb₀, (hhit_ren b₀).symm ▸ hG⟩
      have hlt_iff : ω ∈ evalFormula ξ ltLoop ↔
          ∀ vz < l, ∃ vv ≤ B, 0 < vv ∧ ∃ b₁ ≤ B,
            ω ∈ evalFormula (oracleEnv (vecSnoc ns vz) vv b₁) Gg := by
        dsimp only [ltLoop]
        rw [evalFormula_delta0ForallLt_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var, ξ, oracleEnv_m]
        refine forall_congr' fun vz ↦ imp_congr_right fun _ ↦ ?_
        let ξz := envUpdate ξ z vz
        have hξz_B : ξz Bvar = B := by
          dsimp only [ξz]; rw [envUpdate_of_ne _ _ (by omega), hξB]
        have hξz_z : ξz z = vz := envUpdate_same _ _ _
        rw [evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var]
        change (∃ vx ≤ ξz Bvar, _) ↔ _
        rw [hξz_B]
        refine exists_congr fun vv ↦ and_congr_right fun _ ↦ ?_
        let ξv := envUpdate ξz v vv
        have hξv_B : ξv Bvar = B := by dsimp only [ξv]; rw [envUpdate_of_ne _ _ (by omega), hξz_B]
        have hξv_z : ξv z = vz := by dsimp only [ξv]; rw [envUpdate_of_ne _ _ (by omega), hξz_z]
        have hξv_v : ξv v = vv := envUpdate_same _ _ _
        rw [evalFormula_and, evalFormula_neg, evalFormula_eq, evalTerm_var, evalTerm_zero,
          Set.mem_inter_iff, Set.mem_compl_iff]
        change (ω ∉ (if ξv v = 0 then Set.univ else ∅) ∧ _) ↔ _
        rw [hξv_v,
          evalFormula_delta0ExistsLe_mem_iff (by omega) (by simp; omega) (by simp; omega)]
        simp only [evalTerm_var]
        change (_ ∧ ∃ vx ≤ ξv Bvar, _) ↔ _
        rw [hξv_B]
        have hpos_iff : (ω ∉ if vv = 0 then Set.univ else ∅) ↔ 0 < vv := by
          by_cases hv0 : vv = 0 <;> simp [hv0, Nat.pos_iff_ne_zero]
        rw [hpos_iff]
        refine and_congr_right fun _ ↦ exists_congr fun b₁ ↦ and_congr_right fun _ ↦ ?_
        have hren := evalFormula_rename_extendInj htargetsLt_inj htargetsLt_bd hGg_fv
          (ξ := envUpdate ξv bLoc b₁) (η := oracleEnv (vecSnoc ns vz) vv b₁) fun j ↦ by
            dsimp only [targetsLt]
            split_ifs with hjn hj1 hj2
            · refine (oracleEnv_lt (vecSnoc ns vz) vv b₁ ⟨j.1, Nat.lt_succ_of_lt hjn⟩).trans ?_
              rw [envUpdate_of_ne _ _ (by omega)]
              dsimp only [ξv, ξz]
              rw [envUpdate_of_ne _ _ (by omega), envUpdate_of_ne _ _ (by omega)]
              exact (get_vecSnoc_castSucc ns vz ⟨j.1, hjn⟩).trans
                (oracleEnv_lt ns l B ⟨j.1, hjn⟩).symm
            · rw [hj1]
              refine (oracleEnv_lt (vecSnoc ns vz) vv b₁ ⟨n, Nat.lt_succ_self n⟩).trans ?_
              rw [envUpdate_of_ne _ _ (by omega), hξv_z]
              exact get_vecSnoc_last ns vz
            · rw [hj2, oracleEnv_m, envUpdate_of_ne _ _ (by omega), hξv_v]
            · have hjn' : j.1 = n + 2 := by omega
              rw [hjn', oracleEnv_succ_m, envUpdate_same]
        rw [hren]
      rw [evalFormula_and, Set.mem_inter_iff, hhit_iff, hlt_iff]
    simp_rw [hGmin_iff]
    refine ⟨fun ⟨B, ⟨b₀, _, hb0⟩, hlt⟩ ↦ ⟨?_, fun vz hvz ↦ ?_⟩, fun ⟨h0, hlt⟩ ↦ ?_⟩
    · have h0' : ω ∈ ⋃ B, evalFormula (oracleEnv (vecSnoc ns l) 0 B) Gg :=
        Set.mem_iUnion.mpr ⟨b₀, hb0⟩
      rwa [hGg_eval (vecSnoc ns l) 0, auxSet_def, Set.mem_ofPred_eq] at h0'
    · obtain ⟨vv, _, hvpos, b₁, _, hb1⟩ := hlt vz hvz
      refine ⟨vv, hvpos, ?_⟩
      have h1' : ω ∈ ⋃ B, evalFormula (oracleEnv (vecSnoc ns vz) vv B) Gg :=
        Set.mem_iUnion.mpr ⟨b₁, hb1⟩
      rwa [hGg_eval (vecSnoc ns vz) vv, auxSet_def, Set.mem_ofPred_eq] at h1'
    · have hb0_ex : ∃ b₀ : ℕ, ω ∈ evalFormula (oracleEnv (vecSnoc ns l) 0 b₀) Gg := by
        have h0' : ω ∈ auxSet g (vecSnoc ns l) 0 := mem_auxSet_iff.mpr h0
        rwa [← hGg_eval (vecSnoc ns l) 0, Set.mem_iUnion] at h0'
      obtain ⟨b₀, hb₀⟩ := hb0_ex
      have hlt' : ∀ vz : Fin l, ∃ p : ℕ × ℕ,
          0 < p.1 ∧ ω ∈ evalFormula (oracleEnv (vecSnoc ns vz.1) p.1 p.2) Gg := by
        intro vz
        obtain ⟨vv, hvpos, hmem⟩ := hlt vz.1 vz.2
        have hm' : ω ∈ auxSet g (vecSnoc ns vz.1) vv := mem_auxSet_iff.mpr hmem
        rw [← hGg_eval (vecSnoc ns vz.1) vv, Set.mem_iUnion] at hm'
        obtain ⟨b₁, hb₁⟩ := hm'
        exact ⟨(vv, b₁), hvpos, hb₁⟩
      choose p hppos hpMem using hlt'
      let supLt := (Finset.range l).sup fun z ↦
        if hz : z < l then max (p ⟨z, hz⟩).1 (p ⟨z, hz⟩).2 else 0
      let B := max b₀ supLt
      refine ⟨B, ⟨b₀, le_max_left _ _, hb₀⟩, fun vz hvz ↦ ?_⟩
      have hsup : max (p ⟨vz, hvz⟩).1 (p ⟨vz, hvz⟩).2 ≤ supLt := by
        have hmem : vz ∈ Finset.range l := Finset.mem_range.mpr hvz
        simpa [supLt, hvz] using Finset.le_sup
          (f := fun z ↦ if hz : z < l then max (p ⟨z, hz⟩).1 (p ⟨z, hz⟩).2 else 0) hmem
      exact ⟨(p ⟨vz, hvz⟩).1, le_trans (le_max_left _ _) (le_trans hsup (le_max_right _ _)),
        hppos ⟨vz, hvz⟩, (p ⟨vz, hvz⟩).2,
        le_trans (le_max_right _ _) (le_trans hsup (le_max_right _ _)), hpMem ⟨vz, hvz⟩⟩

private lemma evalFormula_substNumerals_exists_oracleEnv {m : ℕ} (G : Formula)
    (hfree : freeVars G ⊆ Finset.range (m + 2)) (ns : List.Vector ℕ m) (l : ℕ) (ξ : Env) :
    evalFormula ξ (substNumerals (vecSnoc ns l).get (.exists (m + 1) G)) =
      ⋃ B : ℕ, evalFormula (oracleEnv ns l B) G := by
  rw [evalFormula_substNumerals]
  simp only [evalFormula_exists]
  refine Set.iUnion_congr fun B ↦ evalFormula_congr_env fun v hv ↦ ?_
  have hvlt : v < m + 2 := Finset.mem_range.mp (hfree hv)
  by_cases hvm1 : v = m + 1
  · subst hvm1; simp [oracleEnv_succ_m]
  · rw [envUpdate_of_ne _ _ hvm1]
    have hvlt1 : v < m + 1 := by omega
    simp only [hvlt1, ↓reduceDIte]
    by_cases hvm : v < m
    · rw [oracleEnv_lt ns l B ⟨v, hvm⟩]; exact get_vecSnoc_castSucc ns l ⟨v, hvm⟩
    · have hveq : v = m := by omega
      subst hveq; rw [oracleEnv_m ns l B]; exact get_vecSnoc_last ns l

/-- **Lemma 4 ($\Sigma_1^0$ exact set form)** (``, `Arit.tex`, lines
607–706 and 149–150): every oracle recursive function `f` (`InOR f`) has a $\Sigma_1^0$ (`∃ B, G`
with `IsDelta0Formula G`) `MQPA` formula `F` representing `toRandomFunction f` whose semantics at
`(ns, l)` equals `auxSet f ns l` identically as sets. -/
theorem exists_sigma10_represents_toRandomFunction_of_inOR {m : ℕ} {f : OraclePartFun m}
    (hf : InOR f) :
    ∃ F : Formula, IsSigma10Formula F ∧ RepresentsRandomFunction F (toRandomFunction f) ∧
      ∀ (ns : List.Vector ℕ m) (l : ℕ) (ξ : Env),
        evalFormula ξ (substNumerals (vecSnoc ns l).get F) = auxSet f ns l := by
  obtain ⟨G, hGd0, hGfv, hGeval⟩ := exists_delta0_auxSet_of_inOR hf
  refine ⟨.exists (m + 1) G, ?_, ?_, ?_⟩
  · rw [isSigma10Formula_def]
    refine ⟨[m + 1], G, hGd0, ?_⟩
    rw [logEquiv_def]; intro ξ; rw [existsMany_cons, existsMany_nil]
  · rw [representsRandomFunction_def]
    refine ⟨fun v hv ↦ ?_, fun ns l ξ ↦ ?_⟩
    · simp only [freeVars_exists, Finset.mem_erase, Finset.mem_range] at hv ⊢
      have hlt := Finset.mem_range.mp (hGfv hv.2); omega
    · rw [evalFormula_substNumerals_exists_oracleEnv G hGfv ns l ξ, hGeval ns l,
        toRandomFunction_apply_of_inOR hf ns l]
  · intro ns l ξ; rw [evalFormula_substNumerals_exists_oracleEnv G hGfv ns l ξ, hGeval ns l]

/-- **Lemma 4** (``, `Arit.tex`, lines 607–609): for every oracle
recursive function `f` (`InOR f`), the associated random function `toRandomFunction f` ($f^\#$)
is arithmetical. -/
theorem isArithmetical_toRandomFunction_of_inOR {m : ℕ} {f : OraclePartFun m} (hf : InOR f) :
    IsArithmeticalRandomFunction (toRandomFunction f) := by
  obtain ⟨F, _, hrep, _⟩ := exists_sigma10_represents_toRandomFunction_of_inOR hf
  rw [isArithmeticalRandomFunction_def]; exact ⟨F, hrep⟩

/-- **Theorem 3 ($\Sigma_1^0$ strengthened form)** (``, `Arit.tex`,
lines 146–150): every computable random function is represented in `MQPA` by a $\Sigma_1^0$
(`∃* Δ₀`) formula. -/
theorem exists_sigma10_represents_of_isComputableRandomFunction {m : ℕ} {f : RandomFunction m}
    (hf : IsComputableRandomFunction f) :
    ∃ F : Formula, IsSigma10Formula F ∧ RepresentsRandomFunction F f := by
  obtain ⟨g, hg, rfl⟩ := exists_inOR_of_inPR (inPR_of_isComputableRandomFunction hf)
  obtain ⟨F, hFsig, hFrep, _⟩ := exists_sigma10_represents_toRandomFunction_of_inOR hg
  exact ⟨F, hFsig, hFrep⟩

/-- **Theorem 3 (Arithmetization Theorem)** (``, `Arit.tex`,
lines 146–148): every computable random function is arithmetical in `MQPA`. -/
theorem isArithmetical_of_isComputableRandomFunction {m : ℕ} {f : RandomFunction m}
    (hf : IsComputableRandomFunction f) : IsArithmeticalRandomFunction f := by
  obtain ⟨F, _, hFrep⟩ := exists_sigma10_represents_of_isComputableRandomFunction hf
  rw [isArithmeticalRandomFunction_def]; exact ⟨F, hFrep⟩

end Lemma4AndTheorem3

section StatementDiscrepancyCounterexamples

private def flipPositions (ξ : Env) : Formula → Finset ℕ
  | .flip t => {evalTerm ξ t} | .eq _ _ => ∅ | .neg F => flipPositions ξ F
  | .or F G | .and F G => flipPositions ξ F ∪ flipPositions ξ G
  | .exists _ F | .forall _ F | .box _ _ F | .dia _ _ F => flipPositions ξ F

private def flipCount : Formula → ℕ
  | .flip _ => 1 | .eq _ _ => 0 | .neg F => flipCount F
  | .or F G | .and F G => flipCount F + flipCount G
  | .exists _ F | .forall _ F | .box _ _ F | .dia _ _ F => flipCount F

private lemma card_flipPositions_le (ξ : Env) (F : Formula) :
    (flipPositions ξ F).card ≤ flipCount F := by
  induction F with
  | flip _ | eq _ _ => simp [flipPositions, flipCount]
  | neg _ ih => simpa [flipPositions, flipCount] using ih
  | or _ _ ihF ihG | and _ _ ihF ihG =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihF ihG)
  | «exists» _ _ ih | «forall» _ _ ih | box _ _ _ ih | dia _ _ _ ih =>
    simpa [flipPositions, flipCount] using ih

private lemma mem_evalFormula_congr_of_isQuantifierFree {G : Formula}
    (hG : IsQuantifierFree G) (ξ : Env) {ω ω' : CantorSpace}
    (hagree : ∀ i ∈ flipPositions ξ G, ω i = ω' i) :
    ω ∈ evalFormula ξ G ↔ ω' ∈ evalFormula ξ G := by
  induction G with
  | flip t =>
    simp only [evalFormula_flip, mem_flipSet_iff]
    rw [hagree (evalTerm ξ t) (by simp [flipPositions])]
  | eq t s => simp
  | neg _ ih =>
    simp only [evalFormula_neg, Set.mem_compl_iff]
    exact not_congr (ih (isQuantifierFree_neg _ |>.mp hG) hagree)
  | or _ _ ihF ihG =>
    rw [isQuantifierFree_or] at hG; simp only [evalFormula_or, Set.mem_union]
    exact or_congr (ihF hG.1 fun i hi ↦ hagree i (Finset.mem_union_left _ hi))
      (ihG hG.2 fun i hi ↦ hagree i (Finset.mem_union_right _ hi))
  | and _ _ ihF ihG =>
    rw [isQuantifierFree_and] at hG; simp only [evalFormula_and, Set.mem_inter_iff]
    exact and_congr (ihF hG.1 fun i hi ↦ hagree i (Finset.mem_union_left _ hi))
      (ihG hG.2 fun i hi ↦ hagree i (Finset.mem_union_right _ hi))
  | «exists» x F => exact False.elim (isQuantifierFree_exists x F hG)
  | «forall» x F => exact False.elim (isQuantifierFree_forall x F hG)
  | box t s F => exact False.elim (isQuantifierFree_box t s F hG)
  | dia t s F => exact False.elim (isQuantifierFree_dia t s F hG)

private lemma inv_two_pow_flipCount_le_fairCoinMeasure_of_nonempty {G : Formula}
    (hG : IsQuantifierFree G) {ξ : Env} {ω₀ : CantorSpace} (hω₀ : ω₀ ∈ evalFormula ξ G) :
    (1 / 2 : ℝ) ^ flipCount G ≤ Computability.fairCoinMeasure.real (evalFormula ξ G) := by
  let S : Finset ℕ := flipPositions ξ G
  let C : Set CantorSpace := Set.pi (S : Set ℕ) fun i ↦ ({ω₀ i} : Set Bool)
  have hsub : C ⊆ evalFormula ξ G := fun ω hω ↦
    (mem_evalFormula_congr_of_isQuantifierFree hG ξ fun i hi ↦ by simpa [C] using hω i hi).mpr hω₀
  have hm : ∀ i ∈ S, MeasurableSet ({ω₀ i} : Set Bool) := fun i _ ↦ MeasurableSet.singleton (ω₀ i)
  have hmeasC : Computability.fairCoinMeasure C = (2 : ℝ≥0∞)⁻¹ ^ S.card := by
    calc Computability.fairCoinMeasure C
        = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ Computability.fairCoinBitMeasure)
            (Set.pi (S : Set ℕ) fun i ↦ ({ω₀ i} : Set Bool)) := by
          rw [Computability.fairCoinMeasure_def]
      _ = ∏ i ∈ S, Computability.fairCoinBitMeasure ({ω₀ i} : Set Bool) :=
          MeasureTheory.Measure.infinitePi_pi _ hm
      _ = (2 : ℝ≥0∞)⁻¹ ^ S.card := by
          rw [Finset.prod_congr rfl fun i _ ↦ Computability.fairCoinBitMeasure_singleton (ω₀ i),
            Finset.prod_const]
  have hrealC : Computability.fairCoinMeasure.real C = (1 / 2 : ℝ) ^ S.card := by
    rw [MeasureTheory.measureReal_def, hmeasC, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hpow : (1 / 2 : ℝ) ^ flipCount G ≤ (1 / 2 : ℝ) ^ S.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_flipPositions_le ξ G)
  exact hpow.trans (hrealC ▸ MeasureTheory.measureReal_mono hsub)

private lemma exists_env_sub_evalFormula_existsMany {xs : List ℕ} {G : Formula} {η : Env}
    (hne : (evalFormula η (existsMany xs G)).Nonempty) :
    ∃ η' : Env, (evalFormula η' G).Nonempty ∧
      evalFormula η' G ⊆ evalFormula η (existsMany xs G) := by
  induction xs generalizing η with
  | nil => rw [existsMany_nil] at hne ⊢; exact ⟨η, hne, subset_rfl⟩
  | cons x xs ih =>
    obtain ⟨ω, hω⟩ := hne
    simp only [existsMany_cons, evalFormula_exists, Set.mem_iUnion] at hω
    obtain ⟨i, hi⟩ := hω
    obtain ⟨η', hη'ne, hsub⟩ := ih ⟨ω, hi⟩
    exact ⟨η', hη'ne, hsub.trans fun ω' hω' ↦ by
      simp only [existsMany_cons, evalFormula_exists, Set.mem_iUnion]; exact ⟨i, hω'⟩⟩

/-- General impossibility result for literal quantifier-free $\Sigma_1^0$ (`IsSigma10QFFormula`)
representation of geometric distributions (`Arit.tex`, lines 149–150): any `m`-ary random function
with output probabilities `(1 / 2) ^ (l + 1)` cannot be represented by an `IsSigma10QFFormula`. -/
theorem not_exists_sigma10QF_represents_geom_law {m : ℕ} (f : RandomFunction m)
    (hf : ∀ (ns : List.Vector ℕ m) (l : ℕ), f ns l = (1 / 2 : ℝ) ^ (l + 1)) :
    ¬ ∃ F : Formula, IsSigma10QFFormula F ∧ RepresentsRandomFunction F f := by
  rintro ⟨F, hF, hrep⟩
  rw [isSigma10QFFormula_def] at hF; rw [representsRandomFunction_def] at hrep
  obtain ⟨xs, G, hGqf, hequiv⟩ := hF; obtain ⟨_, hrepFun⟩ := hrep
  let ns : List.Vector ℕ m := List.Vector.replicate m 0
  let ξ : Env := fun _ ↦ 0
  let η : Env := fun v ↦ if hv : v < m + 1 then (vecSnoc ns (flipCount G)).get ⟨v, hv⟩ else ξ v
  have hmeas_eq : Computability.fairCoinMeasure.real (evalFormula η (existsMany xs G)) =
      (1 / 2 : ℝ) ^ (flipCount G + 1) := by
    have h1 := hrepFun ns (flipCount G) ξ
    rwa [evalFormula_substNumerals, (logEquiv_def _ _).mp hequiv, hf ns (flipCount G)] at h1
  have hne : (evalFormula η (existsMany xs G)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, MeasureTheory.measureReal_empty] at hmeas_eq
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (flipCount G + 1) := by positivity
    linarith
  obtain ⟨η', ⟨ω₀, hω₀⟩, hsub⟩ := exists_env_sub_evalFormula_existsMany hne
  have hlow := inv_two_pow_flipCount_le_fairCoinMeasure_of_nonempty hGqf hω₀
  have hmono := MeasureTheory.measureReal_mono (μ := Computability.fairCoinMeasure) hsub
  have hle : (1 / 2 : ℝ) ^ flipCount G ≤ (1 / 2 : ℝ) ^ (flipCount G + 1) :=
    hlow.trans (hmono.trans hmeas_eq.le)
  have hgt : (1 / 2 : ℝ) ^ (flipCount G + 1) < (1 / 2 : ℝ) ^ flipCount G := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ flipCount G := by positivity
    rw [pow_succ]; linarith
  linarith

/-- Quantifier-free $\Sigma_1^0$ impossibility for the `k`-ary computable geometric distribution
`prGeom`. -/
theorem not_exists_sigma10QF_represents_prGeom (k : ℕ) :
    ¬ ∃ F : Formula, IsSigma10QFFormula F ∧ RepresentsRandomFunction F (prGeom (k := k)) :=
  not_exists_sigma10QF_represents_geom_law prGeom fun ns l ↦ prGeom_apply ns l

/-- Quantifier-free $\Sigma_1^0$ impossibility for `prGeom0` (`0`-ary computable geometric
distribution). -/
theorem not_exists_sigma10QF_represents_prGeom0 :
    ¬ ∃ F : Formula, IsSigma10QFFormula F ∧ RepresentsRandomFunction F prGeom0 :=
  not_exists_sigma10QF_represents_geom_law prGeom0 fun ns l ↦ prGeom0_apply ns l

/-- Quantifier-free $\Sigma_1^0$ impossibility for `prGeom1` (unary computable geometric
distribution). -/
theorem not_exists_sigma10QF_represents_prGeom1 :
    ¬ ∃ F : Formula, IsSigma10QFFormula F ∧ RepresentsRandomFunction F prGeom1 :=
  not_exists_sigma10QF_represents_geom_law prGeom1 fun ns l ↦ prGeom1_apply ns l

/-- Counterexample (`Arit.tex`, line 675): the single-biconditional formula `(y = 1) ↔ FLIP(x)`
does not represent `toRandomFunction orQuery` (at `x = 0, y = 2`, its fair-coin measure is
`1 / 2 ≠ 0`). -/
theorem not_representsRandomFunction_query_iff :
    ¬ RepresentsRandomFunction (Formula.iff (.eq (.var 1) (numeral 1)) (.flip (.var 0)))
        (toRandomFunction orQuery) := by
  intro hrep; rw [representsRandomFunction_def] at hrep
  have h := hrep.2 (0 ::ᵥ List.Vector.nil) 2 (fun _ ↦ 0)
  rw [toRandomFunction_apply_of_inOR InOR.query, evalFormula_substNumerals] at h
  have hv0 : (vecSnoc (0 ::ᵥ List.Vector.nil) 2).get ⟨0, by omega⟩ = 0 :=
    get_vecSnoc_castSucc (0 ::ᵥ List.Vector.nil) 2 0
  have hv1 : (vecSnoc (0 ::ᵥ List.Vector.nil) 2).get ⟨1, by omega⟩ = 2 :=
    get_vecSnoc_last (0 ::ᵥ List.Vector.nil) 2
  have hlhs :
      evalFormula (fun v ↦ if hv : v < 2 then (vecSnoc (0 ::ᵥ List.Vector.nil) 2).get ⟨v, hv⟩
          else 0)
        (Formula.iff (.eq (.var 1) (numeral 1)) (.flip (.var 0))) = bitCylinder 0 false := by
    ext ω
    simp only [Formula.iff_def, Formula.imp_def, evalFormula_and, evalFormula_or, evalFormula_neg,
      evalFormula_eq, evalFormula_flip, evalTerm_var, evalTerm_numeral, Set.mem_inter_iff,
      Set.mem_union, Set.mem_compl_iff, mem_flipSet_iff, mem_bitCylinder_iff, hv0, hv1]
    cases hω : ω 0 <;> simp [hω]
  have hrhs : auxSet orQuery (0 ::ᵥ List.Vector.nil) 2 = ∅ := by
    ext ω; simp only [auxSet_def, Set.mem_ofPred_eq, orQuery_apply, Part.mem_some_iff,
      Set.mem_empty_iff_false, iff_false]; cases hω : ω 0 <;> simp [hω]
  rw [hlhs, hrhs, MeasureTheory.measureReal_def, fairCoinMeasure_bitCylinder,
    MeasureTheory.measureReal_empty, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
  norm_num at h

/-- Counterexample (`Arit.tex`, line 675): the single-branch formula `(y = 1) ∧ FLIP(x)` without
the `y = 0 ∧ ¬ FLIP(x)` disjunct does not represent `toRandomFunction orQuery` (at `x = 0, y = 0`,
its fair-coin measure is `0 ≠ 1 / 2`). -/
theorem not_representsRandomFunction_query_and :
    ¬ RepresentsRandomFunction (.and (.eq (.var 1) (numeral 1)) (.flip (.var 0)))
        (toRandomFunction orQuery) := by
  intro hrep; rw [representsRandomFunction_def] at hrep
  have h := hrep.2 (0 ::ᵥ List.Vector.nil) 0 (fun _ ↦ 0)
  rw [toRandomFunction_apply_of_inOR InOR.query, evalFormula_substNumerals] at h
  have hv1 : (vecSnoc (0 ::ᵥ List.Vector.nil) 0).get ⟨1, by omega⟩ = 0 :=
    get_vecSnoc_last (0 ::ᵥ List.Vector.nil) 0
  have hlhs :
      evalFormula (fun v ↦ if hv : v < 2 then (vecSnoc (0 ::ᵥ List.Vector.nil) 0).get ⟨v, hv⟩
          else 0)
        (.and (.eq (.var 1) (numeral 1)) (.flip (.var 0))) = ∅ := by
    ext ω; simp only [evalFormula_and, evalFormula_eq, evalTerm_var, evalTerm_numeral,
      Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, hv1]; simp
  have hrhs : auxSet orQuery (0 ::ᵥ List.Vector.nil) 0 = bitCylinder 0 false := by
    ext ω; simp only [auxSet_def, Set.mem_ofPred_eq, orQuery_apply, Part.mem_some_iff,
      mem_bitCylinder_iff]; cases hω : ω 0 <;> simp [hω]
  rw [hlhs, hrhs, MeasureTheory.measureReal_empty, MeasureTheory.measureReal_def,
    fairCoinMeasure_bitCylinder, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
  norm_num at h

end StatementDiscrepancyCounterexamples

end Papers.arxiv_2104_12124
