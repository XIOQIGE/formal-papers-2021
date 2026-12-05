module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.ResolventClauseLemmas

/-!
# Simulation of Resolution in $\mathsf{TSoS}_\ge$ (§9.1 of `arXiv:2105.07531`)

This module formalizes **Proposition `pro:simulate_resolution`**
(`BA-SoS-full-version.tex:3227-3260`) and its unsatisfiable-CNF corollary
(`BA-SoS-full-version.tex:3213-3216`) in $\mathsf{TSoS}_\ge$: for any sequence
`C : ℕ → Cslib.Logic.PL.CNF ℕ` of CNF formulas refutable in Resolution
(`∀ n, ∃ s, (C n).RefutableInSize s`), $\mathsf{TSoS}_\ge$ refutes the uniform first-order
statement `cnfSatFormula C i` asserting that every clause of `C(i)` has a literal satisfied by the
Boolean oracle `X`. All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.pro_simulate_resolution`: Proposition `pro:simulate_resolution`.
* `Papers.arxiv_2105_07531.pro_simulate_resolution_of_unsat`: corollary for every sequence of
  unsatisfiable CNFs.
-/

public section

namespace Papers.arxiv_2105_07531
private theorem pro_simulate_resolution_var (C : ℕ → Cslib.Logic.PL.CNF ℕ)
    (href : ∀ n : ℕ, ∃ s : ℕ, (C n).RefutableInSize s) (m_var : ℕ) :
    TSoSGeCtx [] (embedFormula (cnfSatFormula C m_var)).not := by
  classical
  · let ls_raw (n : ℕ) : List (Cslib.Logic.PL.Clause ℕ) := (href n).choose_spec.choose
    have hproof : ∀ n, (C n).IsProof (ls_raw n) :=
      fun n ↦ (href n).choose_spec.choose_spec.1
    have hnil_mem : ∀ n, ([] : Cslib.Logic.PL.Clause ℕ) ∈ (ls_raw n).reverse :=
      fun n ↦ List.mem_reverse.mpr (href n).choose_spec.choose_spec.2.1
    let seq (n : ℕ) : List (Cslib.Logic.PL.Clause ℕ) := (ls_raw n).reverse
    let tLen (n : ℕ) : ℕ := (seq n).length
    let seqAt (n k : ℕ) : Cslib.Logic.PL.Clause ℕ := if hk : k < tLen n then (seq n)[k] else []
    have hempty_ex : ∀ n, ∃ k < tLen n, seqAt n k = [] := fun n ↦ by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (hnil_mem n)
      exact ⟨k, hk, by dsimp [seqAt]; rw [dite_eq_left hk]; exact heq⟩
    let emptyIdx (n : ℕ) : ℕ := (hempty_ex n).choose
    have hempty_lt : ∀ n, emptyIdx n < tLen n := fun n ↦ (hempty_ex n).choose_spec.1
    have hempty_eq : ∀ n, seqAt n (emptyIdx n) = [] := fun n ↦ (hempty_ex n).choose_spec.2
    have hstep_ex : ∀ n k, ∃ (tg j₀ p₁ p₂ v : ℕ), tg < 2 ∧
        (k < tLen n →
          (tg = 0 → j₀ < (C n).length ∧ seqAt n k = cnfClAt C n j₀) ∧
          (tg = 1 → p₁ < k ∧ p₂ < k ∧ seqAt n k = (seqAt n p₁).resolvent (seqAt n p₂) v)) := by
      intro n k
      by_cases hk : k < tLen n
      · have hsk : seqAt n k = (seq n)[k] := by dsimp [seqAt]; rw [dite_eq_left hk]
        rcases isProof_reverse_step (hproof n) k hk with
          ⟨j₀, hj₀, hinit⟩ | ⟨p₁, hp₁, p₂, hp₂, v, hres⟩
        · refine ⟨0, j₀, 0, 0, 0, by decide, fun _ ↦ ⟨fun _ ↦ ⟨hj₀, ?_⟩, by simp⟩⟩
          rw [hsk, hinit]; exact (dite_eq_left hj₀).symm
        · refine ⟨1, 0, p₁, p₂, v, by decide, fun _ ↦ ⟨by simp, fun _ ↦ ⟨hp₁, hp₂, ?_⟩⟩⟩
          rw [hsk, hres]
          have hp₁' : p₁ < tLen n := hp₁.trans hk
          have hp₂' : p₂ < tLen n := hp₂.trans hk
          dsimp [seqAt]; rw [dite_eq_left hp₁', dite_eq_left hp₂']
      · exact ⟨0, 0, 0, 0, 0, by decide, fun h ↦ False.elim (hk h)⟩
    let stTag (n k : ℕ) : ℕ := (hstep_ex n k).choose
    let stJ0 (n k : ℕ) : ℕ := (hstep_ex n k).choose_spec.choose
    let stP1 (n k : ℕ) : ℕ := (hstep_ex n k).choose_spec.choose_spec.choose
    let stP2 (n k : ℕ) : ℕ := (hstep_ex n k).choose_spec.choose_spec.choose_spec.choose
    let stVar (n k : ℕ) : ℕ :=
      (hstep_ex n k).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hstTag_lt : ∀ n k, stTag n k < 2 :=
      fun n k ↦ (hstep_ex n k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hst_spec : ∀ n k, k < tLen n →
        (stTag n k = 0 → stJ0 n k < (C n).length ∧ seqAt n k = cnfClAt C n (stJ0 n k)) ∧
        (stTag n k = 1 → stP1 n k < k ∧ stP2 n k < k ∧
          seqAt n k = (seqAt n (stP1 n k)).resolvent (seqAt n (stP2 n k)) (stVar n k)) :=
      fun n k ↦ (hstep_ex n k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
    refine TSoSGeCtx.not_intro ?_
    let Γ : List FormulaGe := [embedFormula (cnfSatFormula C m_var)]
    have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := List.forall_mem_singleton.mpr
      ((embedFormula_isLCAt _ 0 0).mpr (cnfSatFormula_isLC C m_var))
    let sN : IndTerm := .fvar m_var
    let tLenTerm : IndTerm := .app 1 (fun u ↦ tLen (u 0)) ![sN]
    have htLen_lc : tLenTerm.IsLC := fun r ↦ by fin_cases r; trivial
    let innerBody (s_k : IndTerm) : FormulaGe :=
      (FormulaGe.ltInd (.bvar 0) s_k).imp
        ((FormulaGe.ltInd (.bvar 0) tLenTerm).imp
          (.geRing (clGammaBodyTerm seqAt sN) (.one ℝ)))
    let phiInd : FormulaGe := .forallInd 1 (innerBody (.bvar 1))
    have hphi_lc : phiInd.IsLCAt 1 0 := by
      have ht_2 : tLenTerm.IsLCAt 2 := htLen_lc.isLCAt_mono (Nat.zero_le 2)
      exact ⟨⟨IndTerm.binApp_isLCAt _ (Nat.zero_lt_succ 1) Nat.one_lt_two,
          IndTerm.const_isLCAt 1 2⟩,
        ⟨⟨IndTerm.binApp_isLCAt _ (Nat.zero_lt_succ 1) ht_2, IndTerm.const_isLCAt 1 2⟩,
          ⟨clGammaBodyTerm_isLCAt seqAt (by decide) (s_n := sN) trivial,
            RingTerm.const_isLCAt 1 2 0⟩⟩⟩
    have hphi_sos : phiInd.IsIndSoS :=
      .forallInd 1 (.or (.pure rfl) (.or (.pure rfl) (.geRing _ _)))
    have hop_phi : ∀ u : IndTerm, phiInd.openInd 0 u = .forallInd 1 (innerBody u) := by
      intro u
      have hlt_u : (FormulaGe.ltInd (.bvar 0) (.bvar 1)).openInd 1 u = .ltInd (.bvar 0) u := by
        dsimp only [FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing, FormulaGe.openInd_geRing,
          FormulaGe.openInd_not, FormulaGe.openInd_or, FormulaGe.openInd_and,
          FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd, FormulaGe.openInd_forallRing,
          FormulaGe.openInd_existsRing, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
          IndTerm.openInd_app]
        rw [IndTerm.openInd_of_isLCAt IndTerm.one_isLC (Nat.zero_le 1) u]
        congr 1; congr 1; funext j
        by_cases hj : j.val =
          0 <;> simp [hj, IndTerm.openInd_bvar]
      have hlt_t : (FormulaGe.ltInd (.bvar 0) tLenTerm).openInd 1 u =
          .ltInd (.bvar 0) tLenTerm := by
        dsimp only [FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing, FormulaGe.openInd_geRing,
          FormulaGe.openInd_not, FormulaGe.openInd_or, FormulaGe.openInd_and,
          FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd, FormulaGe.openInd_forallRing,
          FormulaGe.openInd_existsRing, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
          IndTerm.openInd_app]
        rw [IndTerm.openInd_of_isLCAt IndTerm.one_isLC (Nat.zero_le 1) u]
        congr 1; congr 1; funext j
        by_cases hj : j.val = 0
        · simp [hj, IndTerm.openInd_bvar]
        · simp [hj, htLen_lc.openInd_of_isLCAt (Nat.zero_le 1) u]
      have hg_op : (clGammaBodyTerm seqAt sN).openInd 1 u = clGammaBodyTerm seqAt sN :=
        RingTerm.openInd_of_isLCAt
          (clGammaBodyTerm_isLCAt seqAt (dr := 0) le_rfl (s_n := sN) trivial) le_rfl u
      dsimp only [phiInd, innerBody, FormulaGe.imp_eq_not_or, FormulaGe.openInd_eqInd,
        FormulaGe.openInd_eqRing, FormulaGe.openInd_geRing, FormulaGe.openInd_not,
        FormulaGe.openInd_or, FormulaGe.openInd_and, FormulaGe.openInd_forallInd,
        FormulaGe.openInd_existsInd, FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
      rw [hlt_u, hlt_t, hg_op, RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) (Nat.zero_le 1) u]
    have hop_inner : ∀ (s_k s_r : IndTerm), s_k.IsLC →
        (innerBody s_k).openInd 0 s_r =
          (FormulaGe.ltInd s_r s_k).imp
            ((FormulaGe.ltInd s_r tLenTerm).imp
              (.geRing (clGammaTerm seqAt sN s_r) (.one ℝ))) := by
      intro s_k s_r hsk
      have h1 : (FormulaGe.ltInd (.bvar 0) s_k).openInd 0 s_r = .ltInd s_r s_k := by
        simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
          embedFormula_and, embedFormula_forallInd, embedFormula_existsInd,
          embedFormula_forallRing, embedFormula_existsRing] using congrArg embedFormula
          (openInd_ltInd_bvar0 (R := ℝ) (u := s_r) hsk)
      have h2 : (FormulaGe.ltInd (.bvar 0) tLenTerm).openInd 0 s_r = .ltInd s_r tLenTerm := by
        simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
          embedFormula_and, embedFormula_forallInd, embedFormula_existsInd,
          embedFormula_forallRing, embedFormula_existsRing] using congrArg embedFormula
          (openInd_ltInd_bvar0 (R := ℝ) (u := s_r) htLen_lc)
      have h3 : (clGammaBodyTerm seqAt sN).openInd 0 s_r = clGammaTerm seqAt sN s_r :=
        clGammaBodyTerm_openInd_zero seqAt (s_n := sN) trivial s_r
      dsimp only [innerBody, FormulaGe.imp_eq_not_or, FormulaGe.openInd_eqInd,
        FormulaGe.openInd_eqRing, FormulaGe.openInd_geRing, FormulaGe.openInd_not,
        FormulaGe.openInd_or, FormulaGe.openInd_and, FormulaGe.openInd_forallInd,
        FormulaGe.openInd_existsInd, FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
      rw [h1, h2, h3, RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl s_r]
    have hinner_lc : ∀ (s_k : IndTerm), s_k.IsLC → (innerBody s_k).IsLCAt 1 0 :=
      fun s_k hsk ↦ by
        have hsk1 : s_k.IsLCAt 1 := hsk.isLCAt_mono (Nat.zero_le 1)
        have ht1 : tLenTerm.IsLCAt 1 := htLen_lc.isLCAt_mono (Nat.zero_le 1)
        exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one hsk1, IndTerm.const_isLCAt 1 1⟩,
          ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one ht1, IndTerm.const_isLCAt 1 1⟩,
            ⟨clGammaBodyTerm_isLCAt seqAt le_rfl (s_n := sN) trivial,
              RingTerm.const_isLCAt 1 1 0⟩⟩⟩
    let extra_k := phiInd.freeIndVars ∪ {m_var}
    let k := freshVarOfFinset (extra_k ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
    obtain ⟨hk_ex, hk_Γ⟩ := freshVarOfFinset_notMem_geCtx Γ extra_k
    have hk_phi : k ∉ phiInd.freeIndVars := fun h ↦ hk_ex (Finset.mem_union_left _ h)
    have hbase : TSoSGeCtx Γ (phiInd.openInd 0 .zero) := by
      rw [hop_phi .zero]
      let extra_r := (innerBody .zero).freeIndVars
      let r := freshVarOfFinset (extra_r ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
      obtain ⟨hr_b, hr_Γ⟩ := freshVarOfFinset_notMem_geCtx Γ extra_r
      refine TSoSGeCtx.forallInd_intro 1 r (hinner_lc .zero IndTerm.zero_isLC) hr_Γ hr_b ?_
      rw [hop_inner .zero (.fvar r) IndTerm.zero_isLC]
      have hnlt0 : TSoSGeCtx Γ ((FormulaGe.ltInd (.fvar r) .zero).not) :=
        tsosGeCtx_of_pureIndex_valid hΓ (FormulaGe.ltInd_isLC trivial IndTerm.zero_isLC)
          rfl rfl fun _ _ ↦ by
            simp [FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
              IndTerm.zero_eq_const, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd, satisfiesGeAt_not,
              evalIndTermAt_fvar, evalIndTermAt_app]
      exact TSoSGeCtx.or_inl hnlt0
        ⟨FormulaGe.ltInd_isLC trivial htLen_lc,
          ⟨clGammaTerm_isLCAt seqAt (s_n := sN) (s_idx := .fvar r) trivial trivial,
            RingTerm.one_isLC ℝ⟩⟩
    have hstep : TSoSGeCtx (phiInd.openInd 0 (.fvar k) :: Γ)
        (phiInd.openInd 0 (.succ (.fvar k))) := by
      rw [hop_phi (.fvar k), hop_phi (.succ (.fvar k))]
      let Γk := (FormulaGe.forallInd 1 (innerBody (.fvar k))) :: Γ
      have hΓk : ∀ ψ ∈ Γk, ψ.IsLC := List.forall_mem_cons.mpr ⟨hinner_lc (.fvar k) trivial, hΓ⟩
      let extra_r := (innerBody (.succ (.fvar k))).freeIndVars ∪ {k, m_var}
      let r := freshVarOfFinset (extra_r ∪ Γk.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
      obtain ⟨hr_ex, hr_Γk⟩ := freshVarOfFinset_notMem_geCtx Γk extra_r
      have hr_b : r ∉ (innerBody (.succ (.fvar k))).freeIndVars :=
        fun h ↦ hr_ex (Finset.mem_union_left _ h)
      refine TSoSGeCtx.forallInd_intro 1 r
        (hinner_lc (.succ (.fvar k)) (IndTerm.succ_isLC trivial)) hr_Γk hr_b ?_
      rw [hop_inner (.succ (.fvar k)) (.fvar r) (IndTerm.succ_isLC trivial)]
      refine TSoSGeCtx.imp_intro (TSoSGeCtx.imp_intro ?_)
      let Δ := (FormulaGe.ltInd (.fvar r) tLenTerm) ::
        (FormulaGe.ltInd (.fvar r) (.succ (.fvar k))) :: Γk
      have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
        ⟨FormulaGe.ltInd_isLC trivial htLen_lc,
          List.forall_mem_cons.mpr
            ⟨FormulaGe.ltInd_isLC trivial (IndTerm.succ_isLC trivial), hΓk⟩⟩
      have hsplit : TSoSGeCtx Δ
          ((FormulaGe.ltInd (.fvar r) (.succ (.fvar k))).imp
            ((FormulaGe.ltInd (.fvar r) (.fvar k)).or (.eqInd (.fvar r) (.fvar k)))) :=
        tsosGeCtx_of_pureIndex_valid hΔ
          ⟨FormulaGe.ltInd_isLC trivial (IndTerm.succ_isLC trivial),
            ⟨FormulaGe.ltInd_isLC trivial trivial, ⟨trivial, trivial⟩⟩⟩
          rfl rfl fun _ α ↦ by
            simp only [FormulaGe.imp_eq_not_or, FormulaGe.ltInd_eq_eqInd,
              IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd, satisfiesGeAt_not,
              satisfiesGeAt_or, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
              Fin.val_one, one_ne_zero, ↓reduceIte]
            refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
            have hs := not_not.mp h
            have hlt' : α.ind r < α.ind k + 1 := by
              by_contra hge; rw [ite_eq_right hge] at hs; exact Nat.zero_ne_one hs
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt') with h1 | h2
            · exact Or.inl (ite_eq_left h1)
            · exact Or.inr h2
      have hor_rk := TSoSGeCtx.mp hsplit
        (TSoSGeCtx.hyp hΔ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine TSoSGeCtx.or_elim hor_rk ?_ ?_
      · let Δ1 := (FormulaGe.ltInd (.fvar r) (.fvar k)) :: Δ
        have hΔ1 : ∀ ψ ∈ Δ1, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨FormulaGe.ltInd_isLC trivial trivial, hΔ⟩
        have hih_all : TSoSGeCtx Δ1 (.forallInd 1 (innerBody (.fvar k))) :=
          TSoSGeCtx.hyp hΔ1
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hih_r := TSoSGeCtx.forallInd_elim 1 (s := .fvar r) trivial
          (hinner_lc (.fvar k) trivial) hih_all
        rw [hop_inner (.fvar k) (.fvar r) trivial] at hih_r
        exact TSoSGeCtx.mp
          (TSoSGeCtx.mp hih_r (TSoSGeCtx.hyp hΔ1 List.mem_cons_self))
          (TSoSGeCtx.hyp hΔ1 (List.mem_cons_of_mem _ List.mem_cons_self))
      · let Δ2 := (FormulaGe.eqInd (.fvar r) (.fvar k)) :: Δ
        have hΔ2 : ∀ ψ ∈ Δ2, ψ.IsLC := List.forall_mem_cons.mpr ⟨⟨trivial, trivial⟩, hΔ⟩
        have hr_eq_k : TSoSGeCtx Δ2 (.eqInd (.fvar r) (.fvar k)) :=
          TSoSGeCtx.hyp hΔ2 List.mem_cons_self
        have hk_lt_t : TSoSGeCtx Δ2 (.ltInd (.fvar k) tLenTerm) := by
          have himp : TSoSGeCtx Δ2
              (((FormulaGe.eqInd (.fvar r) (.fvar k)).and (.ltInd (.fvar r) tLenTerm)).imp
                (.ltInd (.fvar k) tLenTerm)) :=
            tsosGeCtx_of_pureIndex_valid hΔ2
              ⟨⟨⟨trivial, trivial⟩, FormulaGe.ltInd_isLC trivial htLen_lc⟩,
                FormulaGe.ltInd_isLC trivial htLen_lc⟩
              rfl rfl fun _ α ↦ by
                simp only [FormulaGe.imp_eq_not_or, FormulaGe.ltInd_eq_eqInd,
                  IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                  IndTerm.const_eq_app, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
                  satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and, evalIndTermAt_fvar,
                  evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
                exact Classical.or_iff_not_imp_left.mpr fun h ↦ by
                  obtain ⟨he, hl⟩ := not_not.mp h; rwa [← he]
          exact TSoSGeCtx.mp himp
            (TSoSGeCtx.and_intro hr_eq_k
              (TSoSGeCtx.hyp hΔ2 (List.mem_cons_of_mem _ List.mem_cons_self)))
        suffices hgk : TSoSGeCtx Δ2 (.geRing (clGammaTerm seqAt sN (.fvar k)) (.one ℝ)) by
          have heq_g_tpc : TPCCtx ℝ [Formula.eqInd (.fvar r) (.fvar k)]
              (.eqRing (clGammaTerm seqAt sN (.fvar k)) (clGammaTerm seqAt sN (.fvar r))) := by
            have hsym : TPCCtx ℝ [Formula.eqInd (.fvar r) (.fvar k)]
                (.eqInd (.fvar k) (.fvar r)) :=
              CtxNoRingQ.mp (fun _ ha ↦ ha.isLC)
                (CtxNoRingQ.ofFOL (fun _ ha ↦ ha.isLC)
                  (List.forall_mem_singleton.mpr ⟨trivial, trivial⟩) (.eqInd_symm trivial trivial))
                (CtxNoRingQ.hyp (List.forall_mem_singleton.mpr ⟨trivial, trivial⟩)
                  List.mem_cons_self)
            have hopen := eqInd_subst_ringTerm hsym
              (clGammaBodyTerm_isLCAt seqAt le_rfl (s_n := sN) trivial)
            rwa [clGammaBodyTerm_openInd_zero seqAt (s_n := sN) trivial (.fvar k),
              clGammaBodyTerm_openInd_zero seqAt (s_n := sN) trivial (.fvar r)] at hopen
          have heq_g : TSoSGeCtx Δ2
              (.eqRing (clGammaTerm seqAt sN (.fvar k)) (clGammaTerm seqAt sN (.fvar r))) :=
            TSoSGeCtx.weaken
              (fun _ hm ↦ by rw [List.mem_singleton.mp hm]; exact List.mem_cons_self)
              hΔ2 heq_g_tpc.toTSoSGeCtx
          exact tsosGe_congr_ge heq_g (TSoSGeCtx.ofFOL hΔ2 (.eqRing_refl (RingTerm.one_isLC ℝ))) hgk
        have h2_nk : ∀ q : Fin 2, (![sN, IndTerm.fvar k] q).IsLC := fun q ↦ by
          fin_cases q <;> trivial
        let tgTerm : IndTerm := .app 2 (fun w ↦ stTag (w 0) (w 1)) ![sN, .fvar k]
        let j0Term : IndTerm := .app 2 (fun w ↦ stJ0 (w 0) (w 1)) ![sN, .fvar k]
        let p1Term : IndTerm := .app 2 (fun w ↦ stP1 (w 0) (w 1)) ![sN, .fvar k]
        let p2Term : IndTerm := .app 2 (fun w ↦ stP2 (w 0) (w 1)) ![sN, .fvar k]
        let vResTerm : IndTerm := .app 2 (fun w ↦ stVar (w 0) (w 1)) ![sN, .fvar k]
        have htg_lc : tgTerm.IsLC := h2_nk
        have hj0_lc : j0Term.IsLC := h2_nk
        have hp1_lc : p1Term.IsLC := h2_nk
        have hp2_lc : p2Term.IsLC := h2_nk
        have hvRes_lc : vResTerm.IsLC := h2_nk
        have hlenC_lc : (IndTerm.app 1 (fun u ↦ (C (u 0)).length) ![sN]).IsLC :=
          fun q ↦ by fin_cases q; trivial
        have hseq_nk_lc : (IndTerm.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length)
            ![sN, .fvar k]).IsLC := h2_nk
        have htg_or : TSoSGeCtx Δ2
            ((FormulaGe.eqInd tgTerm (.const 0)).or (.eqInd tgTerm (.const 1))) :=
          tsosGeCtx_of_pureIndex_valid hΔ2
            ⟨⟨htg_lc, IndTerm.const_isLC 0⟩, ⟨htg_lc, IndTerm.const_isLC 1⟩⟩
            rfl rfl fun _ α ↦ by
              have h2 := hstTag_lt (α.ind m_var) (α.ind k)
              simp only [tgTerm, sN, IndTerm.const_eq_app, satisfiesStdGe_eq_at_nil,
                satisfiesGeAt_eqInd, satisfiesGeAt_or, evalIndTermAt_fvar, evalIndTermAt_app,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              omega
        refine TSoSGeCtx.or_elim htg_or ?_ ?_
        · -- Subcase `stTag = 0`: initial clause `seqAt n k = cnfClAt C n (stJ0 n k)`
          let Ε0 := (FormulaGe.eqInd tgTerm (.const 0)) :: Δ2
          have hΕ0 : ∀ ψ ∈ Ε0, ψ.IsLC :=
            List.forall_mem_cons.mpr ⟨⟨htg_lc, IndTerm.const_isLC 0⟩, hΔ2⟩
          have hj0_lt : TSoSGeCtx Ε0
              (.ltInd j0Term (.app 1 (fun u ↦ (C (u 0)).length) ![sN])) := by
            have himp : TSoSGeCtx Ε0
                (((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 0))).imp
                  (.ltInd j0Term (.app 1 (fun u ↦ (C (u 0)).length) ![sN]))) :=
              tsosGeCtx_of_pureIndex_valid hΕ0
                ⟨⟨FormulaGe.ltInd_isLC trivial htLen_lc, ⟨htg_lc, IndTerm.const_isLC 0⟩⟩,
                  FormulaGe.ltInd_isLC hj0_lc hlenC_lc⟩
                rfl rfl fun _ α ↦ by
                  simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
                    satisfiesGeAt_eqInd, satisfiesGeAt_not, satisfiesGeAt_or,
                    satisfiesGeAt_and]
                  refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
                  obtain ⟨hs1, hs2⟩ := not_not.mp h
                  have hkl : α.ind k < tLen (α.ind m_var) := by
                    simp only [tLenTerm, sN, FormulaGe.ltInd_eq_eqInd,
                      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                      IndTerm.const_eq_app, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
                      evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
                      Matrix.cons_val_zero] at hs1
                    by_contra hge; rw [ite_eq_right hge] at hs1; exact Nat.zero_ne_one hs1
                  have htg0 : stTag (α.ind m_var) (α.ind k) = 0 := by
                    simpa [tgTerm, sN, IndTerm.const_eq_app, satisfiesGeAt_eqInd,
                      satisfiesGeAt_eqRing, satisfiesGeAt_geRing, satisfiesGeAt_not,
                      satisfiesGeAt_or, satisfiesGeAt_and, satisfiesGeAt_forallInd,
                      satisfiesGeAt_existsInd, satisfiesGeAt_forallRing,
                      satisfiesGeAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                      evalIndTermAt_app] using hs2
                  have hj0 := ((hst_spec (α.ind m_var) (α.ind k) hkl).1 htg0).1
                  simp [j0Term, sN, FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                    IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                    satisfiesGeAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, hj0]
            exact TSoSGeCtx.mp himp
              (TSoSGeCtx.and_intro
                (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕ0 hk_lt_t)
                (TSoSGeCtx.hyp hΕ0 List.mem_cons_self))
          have hcnf_hyp : TSoSGeCtx Ε0 (embedFormula (cnfSatFormula C m_var)) :=
            TSoSGeCtx.hyp hΕ0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))))
          let cnfBodyF : Formula ℝ :=
            (Formula.ltInd (.bvar 0) (.app 1 (fun u ↦ (C (u 0)).length) ![sN])).imp
              (clHasSatLit (cnfClAt C) sN (.bvar 1))
          have hcnf_body_lc : cnfBodyF.IsLCAt 1 0 := cnfSatFormula_isLC C m_var
          have hinst := TSoSGeCtx.forallInd_elim 0 (s := j0Term) hj0_lc
            ((embedFormula_isLCAt cnfBodyF 1 0).mpr hcnf_body_lc) hcnf_hyp
          have hop_j0_raw : cnfBodyF.openInd 0 j0Term =
              (Formula.ltInd j0Term (.app 1 (fun u ↦ (C (u 0)).length) ![sN])).imp
                (clHasSatLit (cnfClAt C) sN j0Term) := by
            change ((Formula.ltInd (.bvar 0) _).openInd 0 j0Term).imp _ = _
            rw [openInd_ltInd_bvar0 hlenC_lc]
            congr 1
            dsimp only [clHasSatLit_eq_existsInd, Formula.openInd_eqInd, Formula.openInd_eqRing,
              Formula.openInd_not, Formula.openInd_or, Formula.openInd_and,
              Formula.openInd_forallInd, Formula.openInd_existsInd, Formula.openInd_forallRing,
              Formula.openInd_existsRing]
            congr 1
            have h2_op : (fun r' : Fin 2 ↦ (![sN, IndTerm.bvar 1] r').openInd 1 j0Term) =
                ![sN, j0Term] := by funext q; fin_cases q <;> rfl
            dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
              Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
              Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
              Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
              IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app,
              RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
              RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg,
              RingTerm.openInd_mul, RingTerm.openInd_bigSum]
            rw [IndTerm.openInd_of_isLCAt IndTerm.one_isLC (Nat.zero_le 1) j0Term,
              clLitValTerm_openInd,
              RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) (Nat.zero_le 1) j0Term]
            congr 2; congr 1; funext q
            by_cases hq0 : q.val = 0
            · simp [hq0, IndTerm.openInd_bvar]
            · simp [hq0, IndTerm.openInd_app, h2_op]
          have hop_j0 : (embedFormula cnfBodyF).openInd 0 j0Term =
              (FormulaGe.ltInd j0Term (.app 1 (fun u ↦ (C (u 0)).length) ![sN])).imp
                (embedFormula (clHasSatLit (cnfClAt C) sN j0Term)) := by
            rw [← embedFormula_openInd, hop_j0_raw]
            rfl
          rw [hop_j0] at hinst
          have hsat_j0 : TSoSGeCtx Ε0 (embedFormula (clHasSatLit (cnfClAt C) sN j0Term)) :=
            TSoSGeCtx.mp hinst hj0_lt
          let lenJ0Term : IndTerm := .app 2 (fun w ↦ (cnfClAt C (w 0) (w 1)).length) ![sN, j0Term]
          have hlenJ0_lc : lenJ0Term.IsLC := fun r' ↦ by
            fin_cases r'
            · exact trivial
            · exact hj0_lc
          let exCnfBody : FormulaGe :=
            (FormulaGe.ltInd (.bvar 0) lenJ0Term).and
              (.eqRing (clLitValTerm (cnfClAt C) sN j0Term (.bvar 0)) (.one ℝ))
          have hexCnf_lc : exCnfBody.IsLCAt 1 0 :=
            (embedFormula_isLCAt (clHasSatLit (cnfClAt C) sN j0Term) 0 0).mpr
              (clHasSatLit_isLC (cnfClAt C) (s_n := sN) trivial hj0_lc)
          let goal0 : FormulaGe := .geRing (clGammaTerm seqAt sN (.fvar k)) (.one ℝ)
          let extra_q0 := exCnfBody.freeIndVars ∪ goal0.freeIndVars ∪ {k, m_var}
          let q0 := freshVarOfFinset (extra_q0 ∪ Ε0.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
          obtain ⟨hq0_ex, hq0_Ε0⟩ := freshVarOfFinset_notMem_geCtx Ε0 extra_q0
          have hq0_b : q0 ∉ exCnfBody.freeIndVars :=
            fun h ↦ hq0_ex (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hq0_g : q0 ∉ goal0.freeIndVars :=
            fun h ↦ hq0_ex (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          refine TSoSGeCtx.existsInd_elim 1 q0 (body := exCnfBody) hexCnf_lc hq0_Ε0 hq0_b hq0_g
            hsat_j0 ?_
          have hop_q0 : exCnfBody.openInd 0 (.fvar q0) =
              (FormulaGe.ltInd (.fvar q0) lenJ0Term).and
                (.eqRing (clLitValTerm (cnfClAt C) sN j0Term (.fvar q0)) (.one ℝ)) := by
            have hlt_op : (FormulaGe.ltInd (.bvar 0) lenJ0Term).openInd 0 (.fvar q0) =
                .ltInd (.fvar q0) lenJ0Term := by
              simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
                embedFormula_and, embedFormula_forallInd, embedFormula_existsInd,
                embedFormula_forallRing, embedFormula_existsRing] using congrArg embedFormula
                (openInd_ltInd_bvar0 (R := ℝ) (u := .fvar q0) hlenJ0_lc)
            dsimp only [exCnfBody, FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing,
              FormulaGe.openInd_geRing, FormulaGe.openInd_not, FormulaGe.openInd_or,
              FormulaGe.openInd_and, FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd,
              FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
            rw [hlt_op, clLitValTerm_openInd, IndTerm.openInd_of_isLCAt (s := sN) trivial le_rfl,
              hj0_lc.openInd_of_isLCAt le_rfl,
              RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
            rfl
          rw [hop_q0]
          let Ε0q := ((FormulaGe.ltInd (.fvar q0) lenJ0Term).and
              (.eqRing (clLitValTerm (cnfClAt C) sN j0Term (.fvar q0)) (.one ℝ))) :: Ε0
          have hΕ0q : ∀ ψ ∈ Ε0q, ψ.IsLC := List.forall_mem_cons.mpr
            ⟨⟨FormulaGe.ltInd_isLC trivial hlenJ0_lc,
              ⟨clLitValTerm_isLCAt (cnfClAt C) (s_n := sN) trivial hj0_lc trivial,
                RingTerm.one_isLC ℝ⟩⟩, hΕ0⟩
          have hhyp_q0 := TSoSGeCtx.hyp hΕ0q List.mem_cons_self
          let H0_form : FormulaGe :=
            ((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 0))).and
              (.ltInd (.fvar q0) lenJ0Term)
          have hH0 : TSoSGeCtx Ε0q H0_form :=
            TSoSGeCtx.and_intro
              (TSoSGeCtx.and_intro
                (TSoSGeCtx.weaken
                  (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hΕ0q hk_lt_t)
                (TSoSGeCtx.hyp hΕ0q (List.mem_cons_of_mem _ List.mem_cons_self)))
              (TSoSGeCtx.and_left hhyp_q0)
          have hq0_extract : ∀ α : Assignment ℝ,
              SatisfiesStdGe (fun _ ↦ 0) α H0_form →
              ∃ (h₁ : α.ind q0 < (seqAt (α.ind m_var) (α.ind k)).length)
                (h₂ : α.ind q0 < (cnfClAt C (α.ind m_var) (stJ0 (α.ind m_var) (α.ind k))).length),
                (seqAt (α.ind m_var) (α.ind k))[α.ind q0] =
                  (cnfClAt C (α.ind m_var) (stJ0 (α.ind m_var) (α.ind k)))[α.ind q0] := by
            intro α ⟨⟨hs1, hs2⟩, hs3⟩
            have hkl : α.ind k < tLen (α.ind m_var) := by
              simp only [tLenTerm, sN, FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                satisfiesGeAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero] at hs1
              by_contra hge; rw [ite_eq_right hge] at hs1; exact Nat.zero_ne_one hs1
            have htg0 : stTag (α.ind m_var) (α.ind k) = 0 := by
              simpa [tgTerm, sN, IndTerm.const_eq_app, satisfiesGeAt_eqInd, satisfiesGeAt_eqRing,
                satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and,
                satisfiesGeAt_forallInd, satisfiesGeAt_existsInd, satisfiesGeAt_forallRing,
                satisfiesGeAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                evalIndTermAt_app] using hs2
            have hseq_eq := ((hst_spec (α.ind m_var) (α.ind k) hkl).1 htg0).2
            have hq_lt : α.ind q0 <
                (cnfClAt C (α.ind m_var) (stJ0 (α.ind m_var) (α.ind k))).length := by
              simp only [lenJ0Term, j0Term, sN, FormulaGe.ltInd_eq_eqInd,
                IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                IndTerm.const_eq_app, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
                evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
                Matrix.cons_val_zero, Matrix.cons_val_one] at hs3
              by_contra hge; rw [ite_eq_right hge] at hs3; exact Nat.zero_ne_one hs3
            exact ⟨by rwa [hseq_eq], hq_lt, by simp [hseq_eq]⟩
          have hq0_seq_lt : TSoSGeCtx Ε0q
              (.ltInd (.fvar q0) (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])) := by
            refine TSoSGeCtx.mp (tsosGeCtx_of_pureIndex_valid hΕ0q
              (φ := H0_form.imp
                (.ltInd (.fvar q0) (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])))
              ⟨hH0.2.1, FormulaGe.ltInd_isLC trivial hseq_nk_lc⟩ rfl rfl fun A α ↦ ?_) hH0
            simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
              satisfiesGeAt_or]
            refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
            have hs0 := (satisfiesGeAt_of_isPureIndex A (fun _ ↦ 0) α α rfl [] []
              (φ := H0_form) rfl).mp (not_not.mp h)
            obtain ⟨h₁, _, _⟩ := hq0_extract α hs0
            simp [satisfiesGeAt_eqInd, sN, FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
              evalIndTermAt_fvar, evalIndTermAt_app, h₁]
          have hlit_eq : TSoSGeCtx Ε0q
              (.eqRing (clLitValTerm seqAt sN (.fvar k) (.fvar q0))
                (clLitValTerm (cnfClAt C) sN j0Term (.fvar q0))) :=
            tsosGe_clLitValTerm_congr_of_lit_eq seqAt (cnfClAt C) hH0 rfl rfl
              (n₁ := sN) (idx₁ := .fvar k) (q₁ := .fvar q0)
              (n₂ := sN) (idx₂ := j0Term) (q₂ := .fvar q0)
              trivial trivial trivial trivial hj0_lc trivial
              fun α hs0 ↦ by
                have hev_j0 : evalIndTermAt α.ind [] j0Term = stJ0 (α.ind m_var) (α.ind k) := rfl
                simpa [sN, hev_j0, evalIndTermAt_fvar, evalIndTermAt_bvar,
                  evalIndTermAt_app] using hq0_extract α hs0
          have hseq_sat : TSoSGeCtx Ε0q (embedFormula (clHasSatLit seqAt sN (.fvar k))) := by
            let exSeqBody : FormulaGe :=
              (FormulaGe.ltInd (.bvar 0)
                (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])).and
                (.eqRing (clLitValTerm seqAt sN (.fvar k) (.bvar 0)) (.one ℝ))
            have hexSeq_lc : exSeqBody.IsLCAt 1 0 :=
              (embedFormula_isLCAt (clHasSatLit seqAt sN (.fvar k)) 0 0).mpr
                (clHasSatLit_isLC seqAt (s_n := sN) (s_idx := .fvar k) trivial trivial)
            refine TSoSGeCtx.existsInd_intro 1 (s := .fvar q0) (body := exSeqBody) trivial
              hexSeq_lc ?_
            have hop_sq : exSeqBody.openInd 0 (.fvar q0) =
                (FormulaGe.ltInd (.fvar q0)
                  (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])).and
                  (.eqRing (clLitValTerm seqAt sN (.fvar k) (.fvar q0)) (.one ℝ)) := by
              have hlt_op : (FormulaGe.ltInd (.bvar 0)
                  (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])).openInd 0
                  (.fvar q0) = .ltInd (.fvar q0)
                    (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k]) := by
                simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not,
                  embedFormula_or, embedFormula_and, embedFormula_forallInd,
                  embedFormula_existsInd, embedFormula_forallRing,
                  embedFormula_existsRing] using congrArg embedFormula
                  (openInd_ltInd_bvar0 (R := ℝ) (u := .fvar q0) hseq_nk_lc)
              dsimp only [exSeqBody, FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing,
                FormulaGe.openInd_geRing, FormulaGe.openInd_not, FormulaGe.openInd_or,
                FormulaGe.openInd_and, FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd,
                FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
              rw [hlt_op, clLitValTerm_openInd,
                RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
              rfl
            rw [hop_sq]
            exact TSoSGeCtx.and_intro hq0_seq_lt
              (tsosGe_eqRing_trans hlit_eq (TSoSGeCtx.and_right hhyp_q0))
          exact tsosGe_gamma_ge_one_of_hasSatLit seqAt (s_n := sN) (s_idx := .fvar k)
            trivial trivial hseq_sat
        · -- Subcase `stTag = 1`: resolution step `(seqAt n p1).resolvent (seqAt n p2) v`
          let Ε1 := (FormulaGe.eqInd tgTerm (.const 1)) :: Δ2
          have hΕ1 : ∀ ψ ∈ Ε1, ψ.IsLC :=
            List.forall_mem_cons.mpr ⟨⟨htg_lc, IndTerm.const_isLC 1⟩, hΔ2⟩
          have hH1 : TSoSGeCtx Ε1
              ((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))) :=
            TSoSGeCtx.and_intro
              (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕ1 hk_lt_t)
              (TSoSGeCtx.hyp hΕ1 List.mem_cons_self)
          have hih_all1 : TSoSGeCtx Ε1 (.forallInd 1 (innerBody (.fvar k))) :=
            TSoSGeCtx.hyp hΕ1
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have hp1_bounds : TSoSGeCtx Ε1
              ((FormulaGe.ltInd p1Term (.fvar k)).and (.ltInd p1Term tLenTerm)) := by
            have himp : TSoSGeCtx Ε1
                (((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))).imp
                  ((FormulaGe.ltInd p1Term (.fvar k)).and (.ltInd p1Term tLenTerm))) :=
              tsosGeCtx_of_pureIndex_valid hΕ1
                (φ := ((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))).imp
                  ((FormulaGe.ltInd p1Term (.fvar k)).and (.ltInd p1Term tLenTerm)))
                ⟨hH1.2.1, ⟨FormulaGe.ltInd_isLC hp1_lc trivial,
                  FormulaGe.ltInd_isLC hp1_lc htLen_lc⟩⟩
                rfl rfl fun _ α ↦ by
                  simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
                    satisfiesGeAt_eqInd, satisfiesGeAt_not, satisfiesGeAt_or,
                    satisfiesGeAt_and]
                  refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
                  obtain ⟨hs1, hs2⟩ := not_not.mp h
                  have hkl : α.ind k < tLen (α.ind m_var) := by
                    simp only [tLenTerm, sN, FormulaGe.ltInd_eq_eqInd,
                      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                      IndTerm.const_eq_app, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
                      evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
                      Matrix.cons_val_zero] at hs1
                    by_contra hge; rw [ite_eq_right hge] at hs1; exact Nat.zero_ne_one hs1
                  have htg1 : stTag (α.ind m_var) (α.ind k) = 1 := by
                    simpa [tgTerm, sN, IndTerm.const_eq_app, satisfiesGeAt_eqInd,
                      satisfiesGeAt_eqRing, satisfiesGeAt_geRing, satisfiesGeAt_not,
                      satisfiesGeAt_or, satisfiesGeAt_and, satisfiesGeAt_forallInd,
                      satisfiesGeAt_existsInd, satisfiesGeAt_forallRing,
                      satisfiesGeAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                      evalIndTermAt_app] using hs2
                  have hp1 := ((hst_spec (α.ind m_var) (α.ind k) hkl).2 htg1).1
                  have hp1t : stP1 (α.ind m_var) (α.ind k) < tLen (α.ind m_var) := hp1.trans hkl
                  simp [p1Term, tLenTerm, sN, FormulaGe.ltInd_eq_eqInd,
                    IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                    IndTerm.const_eq_app, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
                    evalIndTermAt_app, hp1, hp1t]
            exact TSoSGeCtx.mp himp hH1
          have hp2_bounds : TSoSGeCtx Ε1
              ((FormulaGe.ltInd p2Term (.fvar k)).and (.ltInd p2Term tLenTerm)) := by
            have himp : TSoSGeCtx Ε1
                (((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))).imp
                  ((FormulaGe.ltInd p2Term (.fvar k)).and (.ltInd p2Term tLenTerm))) :=
              tsosGeCtx_of_pureIndex_valid hΕ1
                (φ := ((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))).imp
                  ((FormulaGe.ltInd p2Term (.fvar k)).and (.ltInd p2Term tLenTerm)))
                ⟨hH1.2.1, ⟨FormulaGe.ltInd_isLC hp2_lc trivial,
                  FormulaGe.ltInd_isLC hp2_lc htLen_lc⟩⟩
                rfl rfl fun _ α ↦ by
                  simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
                    satisfiesGeAt_eqInd, satisfiesGeAt_not, satisfiesGeAt_or,
                    satisfiesGeAt_and]
                  refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
                  obtain ⟨hs1, hs2⟩ := not_not.mp h
                  have hkl : α.ind k < tLen (α.ind m_var) := by
                    simp only [tLenTerm, sN, FormulaGe.ltInd_eq_eqInd,
                      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                      IndTerm.const_eq_app, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
                      evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
                      Matrix.cons_val_zero] at hs1
                    by_contra hge; rw [ite_eq_right hge] at hs1; exact Nat.zero_ne_one hs1
                  have htg1 : stTag (α.ind m_var) (α.ind k) = 1 := by
                    simpa [tgTerm, sN, IndTerm.const_eq_app, satisfiesGeAt_eqInd,
                      satisfiesGeAt_eqRing, satisfiesGeAt_geRing, satisfiesGeAt_not,
                      satisfiesGeAt_or, satisfiesGeAt_and, satisfiesGeAt_forallInd,
                      satisfiesGeAt_existsInd, satisfiesGeAt_forallRing,
                      satisfiesGeAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                      evalIndTermAt_app] using hs2
                  have hp2 := ((hst_spec (α.ind m_var) (α.ind k) hkl).2 htg1).2.1
                  have hp2t : stP2 (α.ind m_var) (α.ind k) < tLen (α.ind m_var) := hp2.trans hkl
                  simp [p2Term, tLenTerm, sN, FormulaGe.ltInd_eq_eqInd,
                    IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                    IndTerm.const_eq_app, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
                    evalIndTermAt_app, hp2, hp2t]
            exact TSoSGeCtx.mp himp hH1
          have hgp1 : TSoSGeCtx Ε1 (.geRing (clGammaTerm seqAt sN p1Term) (.one ℝ)) := by
            have hinst := TSoSGeCtx.forallInd_elim 1 (s := p1Term) hp1_lc
              (hinner_lc (.fvar k) trivial) hih_all1
            rw [hop_inner (.fvar k) p1Term trivial] at hinst
            exact TSoSGeCtx.mp (TSoSGeCtx.mp hinst (TSoSGeCtx.and_left hp1_bounds))
              (TSoSGeCtx.and_right hp1_bounds)
          have hgp2 : TSoSGeCtx Ε1 (.geRing (clGammaTerm seqAt sN p2Term) (.one ℝ)) := by
            have hinst := TSoSGeCtx.forallInd_elim 1 (s := p2Term) hp2_lc
              (hinner_lc (.fvar k) trivial) hih_all1
            rw [hop_inner (.fvar k) p2Term trivial] at hinst
            exact TSoSGeCtx.mp (TSoSGeCtx.mp hinst (TSoSGeCtx.and_left hp2_bounds))
              (TSoSGeCtx.and_right hp2_bounds)
          have hsat_p1 := tsosGe_hasSatLit_of_gamma_ge_one seqAt (s_n := sN) trivial hp1_lc hgp1
          have hsat_p2 := tsosGe_hasSatLit_of_gamma_ge_one seqAt (s_n := sN) trivial hp2_lc hgp2
          have hor_v := TSoSGeCtx.weaken (by simp) hΕ1
            ((tsos_oracle_zero_or_one (Γ := []) (by simp) (s := vResTerm) hvRes_lc).toTSoSGeCtx)
          let resIdx (pol : Bool) (w : Fin 3 → ℕ) : ℕ :=
            let n_v := w 0; let k_v := w 1; let q_v := w 2
            let p_v := if pol then stP1 n_v k_v else stP2 n_v k_v
            if hq : q_v < (seqAt n_v p_v).length then
              let l := (seqAt n_v p_v)[q_v]
              if hm : l ∈ seqAt n_v k_v then
                (List.mem_iff_getElem.mp hm).choose
              else 0
            else 0
          have resIdx_apply : ∀ (pol : Bool) (n_v k_v q_v : ℕ),
              resIdx pol ![n_v, k_v, q_v] =
                (let p_v := if pol then stP1 n_v k_v else stP2 n_v k_v
                  if hq : q_v < (seqAt n_v p_v).length then
                    if hm : (seqAt n_v p_v)[q_v] ∈ seqAt n_v k_v then
                      (List.mem_iff_getElem.mp hm).choose
                    else 0
                  else 0) := fun _ _ _ _ ↦ rfl
          have hres_branch : ∀ (pol : Bool),
              let xVal : RingTerm ℝ := if pol then .zero ℝ else .one ℝ
              let pTerm : IndTerm := if pol then p1Term else p2Term
              TSoSGeCtx Ε1 (embedFormula (clHasSatLit seqAt sN pTerm)) →
              TSoSGeCtx ((FormulaGe.eqRing (.oracle vResTerm) xVal) :: Ε1)
                (.geRing (clGammaTerm seqAt sN (.fvar k)) (.one ℝ)) := by
            intro pol xVal pTerm hsat_p
            have hxVal_lc : xVal.IsLC := by cases pol <;> exact RingTerm.const_isLC _
            have hp_lc : pTerm.IsLC := by cases pol <;> exact h2_nk
            let lenPTerm : IndTerm := .app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, pTerm]
            have hlenP_lc : lenPTerm.IsLC := fun r' ↦ by
              fin_cases r'
              · exact trivial
              · exact hp_lc
            let Εv := (FormulaGe.eqRing (.oracle vResTerm) xVal) :: Ε1
            have hΕv : ∀ ψ ∈ Εv, ψ.IsLC :=
              List.forall_mem_cons.mpr ⟨⟨hvRes_lc, hxVal_lc⟩, hΕ1⟩
            let exPBody : FormulaGe :=
              (FormulaGe.ltInd (.bvar 0) lenPTerm).and
                (.eqRing (clLitValTerm seqAt sN pTerm (.bvar 0)) (.one ℝ))
            have hexP_lc : exPBody.IsLCAt 1 0 :=
              (embedFormula_isLCAt (clHasSatLit seqAt sN pTerm) 0 0).mpr
                (clHasSatLit_isLC seqAt (s_n := sN) trivial hp_lc)
            let goal_v : FormulaGe := .geRing (clGammaTerm seqAt sN (.fvar k)) (.one ℝ)
            let extra_qv := exPBody.freeIndVars ∪ goal_v.freeIndVars ∪ {k, m_var}
            let qv := freshVarOfFinset (extra_qv ∪ Εv.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
            obtain ⟨hqv_ex, hqv_Εv⟩ := freshVarOfFinset_notMem_geCtx Εv extra_qv
            have hqv_b : qv ∉ exPBody.freeIndVars :=
              fun h ↦ hqv_ex (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            have hqv_g : qv ∉ goal_v.freeIndVars :=
              fun h ↦ hqv_ex (Finset.mem_union_left _ (Finset.mem_union_right _ h))
            refine TSoSGeCtx.existsInd_elim 1 qv (body := exPBody) hexP_lc hqv_Εv hqv_b hqv_g
              (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕv hsat_p) ?_
            have hop_qv : exPBody.openInd 0 (.fvar qv) =
                (FormulaGe.ltInd (.fvar qv) lenPTerm).and
                  (.eqRing (clLitValTerm seqAt sN pTerm (.fvar qv)) (.one ℝ)) := by
              have hlt_op : (FormulaGe.ltInd (.bvar 0) lenPTerm).openInd 0 (.fvar qv) =
                  .ltInd (.fvar qv) lenPTerm := by
                simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not,
                  embedFormula_or, embedFormula_and, embedFormula_forallInd,
                  embedFormula_existsInd, embedFormula_forallRing,
                  embedFormula_existsRing] using congrArg embedFormula
                  (openInd_ltInd_bvar0 (R := ℝ) (u := .fvar qv) hlenP_lc)
              dsimp only [exPBody, FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing,
                FormulaGe.openInd_geRing, FormulaGe.openInd_not, FormulaGe.openInd_or,
                FormulaGe.openInd_and, FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd,
                FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
              rw [hlt_op, clLitValTerm_openInd,
                IndTerm.openInd_of_isLCAt (s := sN) trivial le_rfl,
                hp_lc.openInd_of_isLCAt le_rfl,
                RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
              rfl
            rw [hop_qv]
            let Εvq := ((FormulaGe.ltInd (.fvar qv) lenPTerm).and
                (.eqRing (clLitValTerm seqAt sN pTerm (.fvar qv)) (.one ℝ))) :: Εv
            have hΕvq : ∀ ψ ∈ Εvq, ψ.IsLC := List.forall_mem_cons.mpr
              ⟨⟨FormulaGe.ltInd_isLC trivial hlenP_lc,
                ⟨clLitValTerm_isLCAt seqAt (s_n := sN) trivial hp_lc trivial,
                  RingTerm.one_isLC ℝ⟩⟩, hΕv⟩
            have hhyp_qv := TSoSGeCtx.hyp hΕvq List.mem_cons_self
            have hx_eq : TSoSGeCtx Εvq (.eqRing (.oracle vResTerm) xVal) :=
              TSoSGeCtx.hyp hΕvq (List.mem_cons_of_mem _ List.mem_cons_self)
            have hH1_q : TSoSGeCtx Εvq
                ((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))) :=
              TSoSGeCtx.weaken
                (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hΕvq hH1
            let isBadLit (w : Fin 3 → ℕ) : ℕ :=
              let n_v := w 0; let k_v := w 1; let q_v := w 2
              let p_v := if pol then stP1 n_v k_v else stP2 n_v k_v
              if hq : q_v < (seqAt n_v p_v).length then
                if (seqAt n_v p_v)[q_v] = (stVar n_v k_v, pol) then 1 else 0
              else 0
            have isBadLit_apply : ∀ n_v k_v q_v : ℕ,
                isBadLit ![n_v, k_v, q_v] =
                  if hq : q_v < (seqAt n_v (if pol then stP1 n_v k_v else stP2 n_v k_v)).length then
                    if (seqAt n_v (if pol then stP1 n_v k_v else stP2 n_v k_v))[q_v] =
                        (stVar n_v k_v, pol) then 1 else 0
                  else 0 := fun _ _ _ ↦ rfl
            have h3_nkq : ∀ r' : Fin 3, (![sN, IndTerm.fvar k, .fvar qv] r').IsLC :=
              fun r' ↦ by fin_cases r' <;> trivial
            let badTerm : IndTerm := .app 3 isBadLit ![sN, .fvar k, .fvar qv]
            have hbad_lc : badTerm.IsLC := h3_nkq
            have hbad_zero : TSoSGeCtx Εvq (.eqInd badTerm (.const 0)) := by
              have hor_bad : TSoSGeCtx Εvq
                  ((FormulaGe.eqInd badTerm (.const 0)).or (.eqInd badTerm (.const 1))) :=
                tsosGeCtx_of_pureIndex_valid hΕvq
                  ⟨⟨hbad_lc, IndTerm.const_isLC 0⟩, ⟨hbad_lc, IndTerm.const_isLC 1⟩⟩
                  rfl rfl fun _ α ↦ by
                    have hev3_nkq : (fun r' : Fin 3 ↦
                        evalIndTermAt α.ind [] (![sN, IndTerm.fvar k, .fvar qv] r')) =
                        ![α.ind m_var, α.ind k, α.ind qv] := by funext r'; fin_cases r' <;> rfl
                    simp only [badTerm, IndTerm.const_eq_app, satisfiesStdGe_eq_at_nil,
                      satisfiesGeAt_eqInd, satisfiesGeAt_or, evalIndTermAt_app, hev3_nkq]
                    rw [isBadLit_apply]
                    by_cases h1 : α.ind qv <
                        (seqAt (α.ind m_var)
                          (if pol then stP1 (α.ind m_var) (α.ind k)
                            else stP2 (α.ind m_var) (α.ind k))).length
                    · rw [dite_eq_left h1]
                      by_cases h2 : (seqAt (α.ind m_var)
                          (if pol then stP1 (α.ind m_var) (α.ind k)
                            else stP2 (α.ind m_var) (α.ind k)))[α.ind qv] =
                          (stVar (α.ind m_var) (α.ind k), pol)
                      · exact Or.inr (ite_eq_left h2)
                      · exact Or.inl (ite_eq_right h2)
                    · exact Or.inl (dite_eq_right h1)
              refine TSoSGeCtx.or_elim hor_bad
                (TSoSGeCtx.hyp (List.forall_mem_cons.mpr ⟨⟨hbad_lc, IndTerm.const_isLC 0⟩, hΕvq⟩)
                  List.mem_cons_self) ?_
              let Εbad := (FormulaGe.eqInd badTerm (.const 1)) :: Εvq
              have hΕbad : ∀ ψ ∈ Εbad, ψ.IsLC :=
                List.forall_mem_cons.mpr ⟨⟨hbad_lc, IndTerm.const_isLC 1⟩, hΕvq⟩
              have h3p : ∀ r' : Fin 3, (![sN, pTerm, .fvar qv] r').IsLC := fun r' ↦ by
                fin_cases r'
                · exact trivial
                · exact hp_lc
                · exact trivial
              have hv_eq_res : TSoSGeCtx Εbad
                  (.eqInd (.app 3 (clLitVar seqAt) ![sN, pTerm, .fvar qv]) vResTerm) := by
                have himp : TSoSGeCtx Εbad
                    ((FormulaGe.eqInd badTerm (.const 1)).imp
                      (.eqInd (.app 3 (clLitVar seqAt) ![sN, pTerm, .fvar qv]) vResTerm)) :=
                  tsosGeCtx_of_pureIndex_valid hΕbad
                    ⟨⟨hbad_lc, IndTerm.const_isLC 1⟩, ⟨h3p, hvRes_lc⟩⟩
                    rfl rfl fun _ α ↦ by
                      simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
                        satisfiesGeAt_eqInd, satisfiesGeAt_not, satisfiesGeAt_or]
                      refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
                      have hb1 := not_not.mp h
                      have hev3_nkq : (fun r' : Fin 3 ↦
                          evalIndTermAt α.ind [] (![sN, IndTerm.fvar k, .fvar qv] r')) =
                          ![α.ind m_var, α.ind k, α.ind qv] := by funext r'; fin_cases r' <;> rfl
                      have hev3_npq : (fun r' : Fin 3 ↦
                          evalIndTermAt α.ind [] (![sN, pTerm, .fvar qv] r')) =
                          ![α.ind m_var,
                            if pol then stP1 (α.ind m_var) (α.ind k)
                              else stP2 (α.ind m_var) (α.ind k),
                            α.ind qv] := by
                        funext r'; fin_cases r'
                        · rfl
                        · cases pol <;> rfl
                        · rfl
                      have hv_app : ∀ n_v p_v q_v, clLitVar seqAt ![n_v, p_v, q_v] =
                          (if h : q_v < (seqAt n_v p_v).length then ((seqAt n_v p_v)[q_v]).1
                            else 0) := fun _ _ _ ↦ rfl
                      simp only [badTerm, vResTerm, sN, IndTerm.const_eq_app,
                        evalIndTermAt_fvar, evalIndTermAt_app, hev3_nkq, hev3_npq,
                        Matrix.cons_val_zero, Matrix.cons_val_one] at hb1 ⊢
                      rw [isBadLit_apply] at hb1
                      rw [hv_app]
                      by_cases hq : α.ind qv <
                          (seqAt (α.ind m_var)
                            (if pol then stP1 (α.ind m_var) (α.ind k)
                              else stP2 (α.ind m_var) (α.ind k))).length
                      · rw [dite_eq_left hq] at hb1 ⊢
                        by_cases heq : (seqAt (α.ind m_var)
                            (if pol then stP1 (α.ind m_var) (α.ind k)
                              else stP2 (α.ind m_var) (α.ind k)))[α.ind qv] =
                            (stVar (α.ind m_var) (α.ind k), pol)
                        · rw [heq]
                        · rw [ite_eq_right heq] at hb1; exact False.elim (Nat.zero_ne_one hb1)
                      · rw [dite_eq_right hq] at hb1; exact False.elim (Nat.zero_ne_one hb1)
                exact TSoSGeCtx.mp himp (TSoSGeCtx.hyp hΕbad List.mem_cons_self)
              have hor_x_eq : TSoSGeCtx Εbad
                  (.eqRing (.oracle (.app 3 (clLitVar seqAt) ![sN, pTerm, .fvar qv])) xVal) :=
                tsosGe_eqRing_trans
                  (TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΕbad (.congr_oracle h3p hvRes_lc)) hv_eq_res)
                  (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕbad hx_eq)
              have hval_eq_pure : TSoSGeCtx Εbad
                  (.eqRing (.add (.app 3 (clLitConst seqAt) ![sN, pTerm, .fvar qv])
                      (.mul (.app 3 (clLitSign seqAt) ![sN, pTerm, .fvar qv]) xVal))
                    (.zero ℝ)) := by
                have himp : TSoSGeCtx Εbad
                    ((FormulaGe.eqInd badTerm (.const 1)).imp
                      (.eqRing (.add (.app 3 (clLitConst seqAt) ![sN, pTerm, .fvar qv])
                          (.mul (.app 3 (clLitSign seqAt) ![sN, pTerm, .fvar qv]) xVal))
                        (.zero ℝ))) :=
                  tsosGeCtx_of_pureIndex_valid hΕbad
                    ⟨⟨hbad_lc, IndTerm.const_isLC 1⟩,
                      ⟨⟨h3p, ⟨h3p, hxVal_lc⟩⟩, RingTerm.zero_isLC ℝ⟩⟩
                    (by cases pol <;> rfl) (by cases pol <;> rfl) fun _ α ↦ by
                      simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil,
                        satisfiesGeAt_eqInd, satisfiesGeAt_eqRing, satisfiesGeAt_not,
                        satisfiesGeAt_or]
                      refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
                      have hb1 := not_not.mp h
                      have hev3_nkq : (fun r' : Fin 3 ↦
                          evalIndTermAt α.ind [] (![sN, IndTerm.fvar k, .fvar qv] r')) =
                          ![α.ind m_var, α.ind k, α.ind qv] := by funext r'; fin_cases r' <;> rfl
                      have hev3_npq : (fun r' : Fin 3 ↦
                          evalIndTermAt α.ind [] (![sN, pTerm, .fvar qv] r')) =
                          ![α.ind m_var,
                            if pol then stP1 (α.ind m_var) (α.ind k)
                              else stP2 (α.ind m_var) (α.ind k),
                            α.ind qv] := by
                        funext r'; fin_cases r'
                        · rfl
                        · cases pol <;> rfl
                        · rfl
                      have hc_app : ∀ n_v p_v q_v, clLitConst seqAt ![n_v, p_v, q_v] =
                          (if h : q_v < (seqAt n_v p_v).length then
                            (if ((seqAt n_v p_v)[q_v]).2 then 0 else 1) else 0) := fun _ _ _ ↦ rfl
                      have hs_app : ∀ n_v p_v q_v, clLitSign seqAt ![n_v, p_v, q_v] =
                          (if h : q_v < (seqAt n_v p_v).length then
                            (if ((seqAt n_v p_v)[q_v]).2 then 1 else -1) else 0) := fun _ _ _ ↦ rfl
                      simp only [badTerm, IndTerm.const_eq_app, evalAlgRingAt_app,
                        evalAlgRingAt_add, evalAlgRingAt_mul, evalIndTermAt_app, hev3_nkq,
                        hev3_npq, Algebra.algebraMap_self, RingHom.id_apply] at hb1 ⊢
                      rw [isBadLit_apply] at hb1
                      rw [hc_app, hs_app]
                      by_cases hq : α.ind qv <
                          (seqAt (α.ind m_var)
                            (if pol then stP1 (α.ind m_var) (α.ind k)
                              else stP2 (α.ind m_var) (α.ind k))).length
                      · rw [dite_eq_left hq] at hb1
                        rw [dite_eq_left hq, dite_eq_left hq]
                        by_cases heq : (seqAt (α.ind m_var)
                            (if pol then stP1 (α.ind m_var) (α.ind k)
                              else stP2 (α.ind m_var) (α.ind k)))[α.ind qv] =
                            (stVar (α.ind m_var) (α.ind k), pol)
                        · rw [heq]
                          cases pol
                          · simp [xVal, RingTerm.zero_eq_const, RingTerm.one_eq_const,
                            RingTerm.const_eq_app, evalAlgRingAt_app]
                          · simp [xVal, RingTerm.zero_eq_const, RingTerm.const_eq_app,
                            evalAlgRingAt_app]
                        · rw [ite_eq_right heq] at hb1; exact False.elim (Nat.zero_ne_one hb1)
                      · rw [dite_eq_right hq] at hb1; exact False.elim (Nat.zero_ne_one hb1)
                exact TSoSGeCtx.mp himp (TSoSGeCtx.hyp hΕbad List.mem_cons_self)
              let cP : RingTerm ℝ := .app 3 (clLitConst seqAt) ![sN, pTerm, .fvar qv]
              let sP : RingTerm ℝ := .app 3 (clLitSign seqAt) ![sN, pTerm, .fvar qv]
              let vP : IndTerm := .app 3 (clLitVar seqAt) ![sN, pTerm, .fvar qv]
              have hlit_0 : TSoSGeCtx Εbad
                  (.eqRing (clLitValTerm seqAt sN pTerm (.fvar qv)) (.zero ℝ)) :=
                tsosGe_eqRing_trans
                  (TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΕbad
                    (.congr_add (t₁ := cP) (t₁' := cP) (t₂ := .mul sP (.oracle vP))
                      (t₂' := .mul sP xVal) h3p h3p ⟨h3p, h3p⟩ ⟨h3p, hxVal_lc⟩))
                    (TSoSGeCtx.and_intro (TSoSGeCtx.ofFOL hΕbad (.eqRing_refl (t := cP) h3p))
                      (TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΕbad
                        (.congr_mul (t₁ := sP) (t₁' := sP) (t₂ := .oracle vP) (t₂' := xVal)
                          h3p h3p h3p hxVal_lc))
                        (TSoSGeCtx.and_intro (TSoSGeCtx.ofFOL hΕbad (.eqRing_refl (t := sP) h3p))
                          hor_x_eq))))
                  hval_eq_pure
              have hlit_1 : TSoSGeCtx Εbad
                  (.eqRing (clLitValTerm seqAt sN pTerm (.fvar qv)) (.one ℝ)) :=
                TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΕbad
                  (TSoSGeCtx.and_right hhyp_qv)
              have h0_eq_1 : TSoSGeCtx Εbad (.eqRing (.zero ℝ) (.one ℝ)) :=
                tsosGe_eqRing_trans (tsosGe_eqRing_symm hlit_0) hlit_1
              have h0_ne_1 : TSoSGeCtx Εbad ((FormulaGe.eqRing (.zero ℝ) (.one ℝ)).not) :=
                tsosGeCtx_of_pureIndex_valid hΕbad ⟨RingTerm.zero_isLC ℝ, RingTerm.one_isLC ℝ⟩
                  rfl rfl fun _ _ ↦ by
                    simp [satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing, satisfiesGeAt_not,
                      evalAlgRingAt_app, RingTerm.zero_eq_const, RingTerm.one_eq_const,
                      RingTerm.const_eq_app]
              exact TSoSGeCtx.exfalso h0_eq_1 h0_ne_1 ⟨hbad_lc, IndTerm.const_isLC 0⟩
            let q'Term : IndTerm := .app 3 (resIdx pol) ![sN, .fvar k, .fvar qv]
            have hq'_lc : q'Term.IsLC := h3_nkq
            have hmem_res : ∀ (n_v k_v q_v : ℕ),
                k_v < tLen n_v → stTag n_v k_v = 1 →
                let p_v := if pol then stP1 n_v k_v else stP2 n_v k_v
                ∀ (_ : q_v < (seqAt n_v p_v).length),
                isBadLit ![n_v, k_v, q_v] = 0 →
                ∃ (_ : resIdx pol ![n_v, k_v, q_v] < (seqAt n_v k_v).length),
                  (seqAt n_v k_v)[resIdx pol ![n_v, k_v, q_v]] = (seqAt n_v p_v)[q_v] := by
              intro n_v k_v q_v hkl htg1 p_v hq hbad0
              have hres_eq := ((hst_spec n_v k_v hkl).2 htg1).2.2
              have hne : (seqAt n_v p_v)[q_v] ≠ (stVar n_v k_v, pol) := by
                intro heq
                rw [isBadLit_apply, dite_eq_left hq, ite_eq_left heq] at hbad0
                exact Nat.one_ne_zero hbad0
              have hm_k : (seqAt n_v p_v)[q_v] ∈ seqAt n_v k_v := by
                rw [hres_eq, Cslib.Logic.PL.Clause.mem_resolvent]
                cases pol
                · exact Or.inr ⟨List.getElem_mem hq, hne⟩
                · exact Or.inl ⟨List.getElem_mem hq, hne⟩
              rw [resIdx_apply]
              dsimp only
              rw [dite_eq_left hq, dite_eq_left hm_k]
              exact ⟨(List.mem_iff_getElem.mp hm_k).choose_spec.1,
                (List.mem_iff_getElem.mp hm_k).choose_spec.2⟩
            let H_all_form : FormulaGe :=
              (((FormulaGe.ltInd (.fvar k) tLenTerm).and (.eqInd tgTerm (.const 1))).and
                (.ltInd (.fvar qv) lenPTerm)).and
                (.eqInd badTerm (.const 0))
            have hH_all : TSoSGeCtx Εvq H_all_form := TSoSGeCtx.and_intro
              (TSoSGeCtx.and_intro hH1_q (TSoSGeCtx.and_left hhyp_qv)) hbad_zero
            have h_extract : ∀ (α : Assignment ℝ),
                SatisfiesStdGe (fun _ ↦ 0) α H_all_form →
                ∃ (h1 : resIdx pol ![α.ind m_var, α.ind k, α.ind qv] <
                    (seqAt (α.ind m_var) (α.ind k)).length)
                  (h2 : α.ind qv < (seqAt (α.ind m_var)
                    (if pol then stP1 (α.ind m_var) (α.ind k)
                      else stP2 (α.ind m_var) (α.ind k))).length),
                  (seqAt (α.ind m_var) (α.ind k))[
                      resIdx pol ![α.ind m_var, α.ind k, α.ind qv]] =
                    (seqAt (α.ind m_var)
                      (if pol then stP1 (α.ind m_var) (α.ind k)
                        else stP2 (α.ind m_var) (α.ind k)))[α.ind qv] := by
              intro α ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
              have hkl : α.ind k < tLen (α.ind m_var) := by
                simp only [tLenTerm, sN, FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                  IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                  satisfiesGeAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                  Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero] at hs1
                by_contra hge; rw [ite_eq_right hge] at hs1; exact Nat.zero_ne_one hs1
              have htg1 : stTag (α.ind m_var) (α.ind k) = 1 := by
                simpa [tgTerm, sN, IndTerm.const_eq_app, satisfiesGeAt_eqInd,
                  satisfiesGeAt_eqRing, satisfiesGeAt_geRing, satisfiesGeAt_not,
                  satisfiesGeAt_or, satisfiesGeAt_and, satisfiesGeAt_forallInd,
                  satisfiesGeAt_existsInd, satisfiesGeAt_forallRing, satisfiesGeAt_existsRing,
                  evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app] using hs2
              have hql : α.ind qv < (seqAt (α.ind m_var)
                  (if pol then stP1 (α.ind m_var) (α.ind k)
                    else stP2 (α.ind m_var) (α.ind k))).length := by
                cases pol
                · simp only [lenPTerm, pTerm, p2Term, sN, Bool.false_eq_true, ↓reduceIte,
                  FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                  IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesGeAt_eqInd,
                  evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
                  one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hs3 ⊢
                  by_contra hge; rw [ite_eq_right hge] at hs3; exact Nat.zero_ne_one hs3
                · simp only [lenPTerm, pTerm, p1Term, sN, ↓reduceIte,
                  FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                  IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesGeAt_eqInd,
                  evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
                  one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hs3 ⊢
                  by_contra hge; rw [ite_eq_right hge] at hs3; exact Nat.zero_ne_one hs3
              have hb0 : isBadLit ![α.ind m_var, α.ind k, α.ind qv] = 0 := by
                have hev3_nkq : (fun r' : Fin 3 ↦
                    evalIndTermAt α.ind [] (![sN, IndTerm.fvar k, .fvar qv] r')) =
                    ![α.ind m_var, α.ind k, α.ind qv] := by funext r'; fin_cases r' <;> rfl
                simpa [badTerm, IndTerm.const_eq_app, satisfiesGeAt_eqInd, satisfiesGeAt_eqRing,
                  satisfiesGeAt_geRing, satisfiesGeAt_not, satisfiesGeAt_or, satisfiesGeAt_and,
                  satisfiesGeAt_forallInd, satisfiesGeAt_existsInd, satisfiesGeAt_forallRing,
                  satisfiesGeAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                  evalIndTermAt_app, hev3_nkq] using hs4
              obtain ⟨hr_lt, hr_eq⟩ := hmem_res _ _ _ hkl htg1 hql hb0
              exact ⟨hr_lt, hql, hr_eq⟩
            have hH_pure : H_all_form.isPureIndex = true := by
              cases pol <;> rfl
            have hH_fr : H_all_form.freeRingVars = ∅ := by
              cases pol <;> rfl
            have hq'_lt : TSoSGeCtx Εvq
                (.ltInd q'Term (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])) := by
              refine TSoSGeCtx.mp (tsosGeCtx_of_pureIndex_valid hΕvq
                (φ := H_all_form.imp
                  (.ltInd q'Term (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])))
                ⟨hH_all.2.1, FormulaGe.ltInd_isLC hq'_lc hseq_nk_lc⟩
                (by cases pol <;> rfl) (by cases pol <;> rfl)
                fun A α ↦ ?_) hH_all
              simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_not,
                satisfiesGeAt_or]
              refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
              have hs0 := (satisfiesGeAt_of_isPureIndex A (fun _ ↦ 0) α α rfl [] [] hH_pure).mp
                (not_not.mp h)
              obtain ⟨hr_lt, _, _⟩ := h_extract α hs0
              have hev_args : (fun r' : Fin 3 ↦
                  evalIndTermAt α.ind [] (![sN, IndTerm.fvar k, .fvar qv] r')) =
                  ![α.ind m_var, α.ind k, α.ind qv] := by funext r'; fin_cases r' <;> rfl
              simp [satisfiesGeAt_eqInd, q'Term, sN, FormulaGe.ltInd_eq_eqInd,
                IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
                IndTerm.const_eq_app, evalIndTermAt_fvar, evalIndTermAt_app, hev_args, hr_lt]
            have hlit_q'_eq : TSoSGeCtx Εvq
                (.eqRing (clLitValTerm seqAt sN (.fvar k) q'Term)
                  (clLitValTerm seqAt sN pTerm (.fvar qv))) :=
              tsosGe_clLitValTerm_congr_of_lit_eq seqAt seqAt hH_all hH_pure hH_fr
                (n₁ := sN) (idx₁ := .fvar k) (q₁ := q'Term)
                (n₂ := sN) (idx₂ := pTerm) (q₂ := .fvar qv)
                trivial trivial hq'_lc trivial hp_lc trivial
                fun α hs0 ↦ by
                  obtain ⟨h1, h2, heq_el⟩ := h_extract α hs0
                  have hev_q' : evalIndTermAt α.ind [] q'Term =
                      resIdx pol ![α.ind m_var, α.ind k, α.ind qv] := rfl
                  have hev_p : evalIndTermAt α.ind [] pTerm =
                      (if pol then stP1 (α.ind m_var) (α.ind k)
                        else stP2 (α.ind m_var) (α.ind k)) := by
                    cases pol <;> rfl
                  simpa [sN, hev_q', hev_p, evalIndTermAt_fvar, evalIndTermAt_bvar,
                    evalIndTermAt_app] using ⟨h1, h2, heq_el⟩
            have hseq_sat : TSoSGeCtx Εvq (embedFormula (clHasSatLit seqAt sN (.fvar k))) := by
              let exSeqBody : FormulaGe :=
                (FormulaGe.ltInd (.bvar 0)
                  (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])).and
                  (.eqRing (clLitValTerm seqAt sN (.fvar k) (.bvar 0)) (.one ℝ))
              have hexSeq_lc : exSeqBody.IsLCAt 1 0 :=
                (embedFormula_isLCAt (clHasSatLit seqAt sN (.fvar k)) 0 0).mpr
                  (clHasSatLit_isLC seqAt (s_n := sN) (s_idx := .fvar k) trivial trivial)
              refine TSoSGeCtx.existsInd_intro 1 (s := q'Term) (body := exSeqBody) hq'_lc
                hexSeq_lc ?_
              have hop_sq : exSeqBody.openInd 0 q'Term =
                  (FormulaGe.ltInd q'Term
                    (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])).and
                    (.eqRing (clLitValTerm seqAt sN (.fvar k) q'Term) (.one ℝ)) := by
                have hlt_op : (FormulaGe.ltInd (.bvar 0)
                    (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k])).openInd 0
                    q'Term = .ltInd q'Term
                      (.app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, .fvar k]) := by
                  simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not,
                    embedFormula_or, embedFormula_and, embedFormula_forallInd,
                    embedFormula_existsInd, embedFormula_forallRing,
                    embedFormula_existsRing] using congrArg embedFormula
                    (openInd_ltInd_bvar0 (R := ℝ) (u := q'Term) hseq_nk_lc)
                dsimp only [exSeqBody, FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing,
                  FormulaGe.openInd_geRing, FormulaGe.openInd_not, FormulaGe.openInd_or,
                  FormulaGe.openInd_and, FormulaGe.openInd_forallInd,
                  FormulaGe.openInd_existsInd, FormulaGe.openInd_forallRing,
                  FormulaGe.openInd_existsRing]
                rw [hlt_op, clLitValTerm_openInd,
                  RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
                rfl
              rw [hop_sq]
              exact TSoSGeCtx.and_intro hq'_lt
                (tsosGe_eqRing_trans hlit_q'_eq (TSoSGeCtx.and_right hhyp_qv))
            exact tsosGe_gamma_ge_one_of_hasSatLit seqAt (s_n := sN) (s_idx := .fvar k)
              trivial trivial hseq_sat
          exact TSoSGeCtx.or_elim hor_v (hres_branch true hsat_p1) (hres_branch false hsat_p2)
    have hall_t := TSoSGeCtx.ind_on k hphi_lc hphi_sos htLen_lc hk_Γ hk_phi hbase hstep
    rw [hop_phi tLenTerm] at hall_t
    let emptyTerm : IndTerm := .app 1 (fun u ↦ emptyIdx (u 0)) ![sN]
    have hempty_lc : emptyTerm.IsLC := fun q ↦ by fin_cases q; trivial
    have hinst_emp := TSoSGeCtx.forallInd_elim 1 (s := emptyTerm) hempty_lc
      (hinner_lc tLenTerm htLen_lc) hall_t
    rw [hop_inner tLenTerm emptyTerm htLen_lc] at hinst_emp
    have hemp_lt : TSoSGeCtx Γ (.ltInd emptyTerm tLenTerm) :=
      tsosGeCtx_of_pureIndex_valid hΓ (FormulaGe.ltInd_isLC hempty_lc htLen_lc) rfl rfl fun _ _ ↦ by
        simp [emptyTerm, tLenTerm, sN, FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
          IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
          satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
          evalIndTermAt_app, hempty_lt]
    have hg_emp_ge1 : TSoSGeCtx Γ (.geRing (clGammaTerm seqAt sN emptyTerm) (.one ℝ)) :=
      TSoSGeCtx.mp (TSoSGeCtx.mp hinst_emp hemp_lt) hemp_lt
    let lenEmpTerm : IndTerm := .app 2 (fun w ↦ (seqAt (w 0) (w 1)).length) ![sN, emptyTerm]
    have hlenEmp_lc : lenEmpTerm.IsLC := fun q ↦ by
      fin_cases q
      · exact trivial
      · exact hempty_lc
    have hlen_emp0 : TSoSGeCtx Γ (.eqInd lenEmpTerm .zero) :=
      tsosGeCtx_of_pureIndex_valid hΓ
        ⟨hlenEmp_lc, IndTerm.zero_isLC⟩ rfl rfl fun _ _ ↦ by
          simp [lenEmpTerm, emptyTerm, sN, IndTerm.zero_eq_const, IndTerm.const_eq_app,
            satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd, evalIndTermAt_fvar,
            evalIndTermAt_app, hempty_eq]
    have hg_emp_eq0 : TSoSGeCtx Γ (.eqRing (clGammaTerm seqAt sN emptyTerm) (.zero ℝ)) := by
      have hbody_lc : (clLitValTerm seqAt sN emptyTerm (.bvar 0)).IsLCAt 1 0 :=
        clLitValTerm_isLCAt seqAt (s_n := sN) trivial (hempty_lc.isLCAt_mono (Nat.zero_le 1))
          Nat.zero_lt_one
      have hbnd := TSoSGeCtx.mp
        (TSoSGeCtx.ofFOL hΓ (.congr_bigSum_bound 0 hlenEmp_lc IndTerm.zero_isLC hbody_lc))
        hlen_emp0
      have hz0 : TSoSGeCtx Γ
          (.eqRing (.bigSum 0 .zero (clLitValTerm seqAt sN emptyTerm (.bvar 0))) (.zero ℝ)) :=
        TSoSGeCtx.weaken (by simp) hΓ
          ((tpc_basic (Γ := []) (by simp) (.bigSum_zero 0 hbody_lc)).toTSoSGeCtx)
      exact tsosGe_eqRing_trans hbnd hz0
    have h0_ge_1 : TSoSGeCtx Γ (.geRing (.zero ℝ) (.one ℝ)) :=
      tsosGe_congr_ge hg_emp_eq0 (TSoSGeCtx.ofFOL hΓ (.eqRing_refl (RingTerm.one_isLC ℝ)))
        hg_emp_ge1
    exact TSoSGeCtx.exfalso h0_ge_1 (tsosGe_not_zero_ge_one hΓ) FormulaGe.falsum_isLC

/-- **Proposition `pro:simulate_resolution`** (`BA-SoS-full-version.tex:3227-3260`): let `C` be any
sequence of CNF formulas `C(n)` in variables $x_0, x_1, \dots$ which are refutable in Resolution
(`∀ n, ∃ s, (C n).RefutableInSize s`). Then $\mathsf{TSoS}_\ge$ refutes the statement
`cnfSatFormula C i` asserting that all clauses of `C(i)` are satisfied by the assignment given by
`X`. -/
theorem pro_simulate_resolution (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ)
    (href : ∀ n : ℕ, ∃ s : ℕ, (C n).RefutableInSize s) :
    TSoSGeProvable (.mkForallInd i (embedFormula (cnfSatFormula C i)).not) := by
  let closedBody := ((embedFormula (cnfSatFormula C i)).not).closeInd 0 i
  have hcb_lc : closedBody.IsLCAt 1 0 :=
    FormulaGe.closeInd_isLCAt i ((embedFormula_isLCAt _ 0 0).mpr (cnfSatFormula_isLC C i))
  let m_var := freshVarOfFinset closedBody.freeIndVars
  have hm_not : m_var ∉ closedBody.freeIndVars := freshVarOfFinset_notMem _
  have hop_m : closedBody.openInd 0 (.fvar m_var) = (embedFormula (cnfSatFormula C m_var)).not := by
    rw [FormulaGe.openInd_closeInd (φ := (embedFormula (cnfSatFormula C i)).not)
      ((embedFormula_isLCAt _ 0 0).mpr (cnfSatFormula_isLC C i)) i (.fvar m_var)]
    dsimp only [FormulaGe.substInd_eq_psubst, cnfSatFormula_eq_forallInd,
      clHasSatLit_eq_existsInd, clLitValTerm_eq_add, embedFormula_eqInd, embedFormula_eqRing,
      embedFormula_not, embedFormula_or, embedFormula_and, embedFormula_forallInd,
      embedFormula_existsInd, embedFormula_forallRing, embedFormula_existsRing,
      Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, RingTerm.one_eq_const,
      RingTerm.const_eq_app, FormulaGe.psubst_eqInd, FormulaGe.psubst_eqRing,
      FormulaGe.psubst_geRing, FormulaGe.psubst_not, FormulaGe.psubst_or, FormulaGe.psubst_and,
      FormulaGe.psubst_forallInd, FormulaGe.psubst_existsInd, FormulaGe.psubst_forallRing,
      FormulaGe.psubst_existsRing, RingTerm.psubst_fvar, RingTerm.psubst_bvar,
      RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add, RingTerm.psubst_neg,
      RingTerm.psubst_mul, RingTerm.psubst_bigSum, IndTerm.psubst_fvar, IndTerm.psubst_bvar,
      IndTerm.psubst_app]
    have h2 : (fun j : Fin 2 ↦ (![IndTerm.fvar i, .bvar 1] j).psubst
        (Function.update IndTerm.fvar i (.fvar m_var))) = ![.fvar m_var, .bvar 1] := by
      funext j; fin_cases j <;> simp [IndTerm.psubst_fvar, IndTerm.psubst_bvar]
    have h3 : (fun j : Fin 3 ↦ (![IndTerm.fvar i, .bvar 1, .bvar 0] j).psubst
        (Function.update IndTerm.fvar i (.fvar m_var))) = ![.fvar m_var, .bvar 1, .bvar 0] := by
      funext j; fin_cases j <;> simp [IndTerm.psubst_fvar, IndTerm.psubst_bvar]
    have hc1 : (fun j : Fin 0 ↦ (Fin.elim0 j : IndTerm).psubst
        (Function.update IndTerm.fvar i (.fvar m_var))) = Fin.elim0 := by
      funext j; exact Fin.elim0 j
    have hlt1 : (fun j : Fin 2 ↦
        (if j.val = 0 then IndTerm.bvar 0
          else .app 1 (fun u ↦ (C (u 0)).length) ![.fvar i]).psubst
          (Function.update IndTerm.fvar i (.fvar m_var))) =
        fun j : Fin 2 ↦ if j.val = 0 then IndTerm.bvar 0
          else .app 1 (fun u ↦ (C (u 0)).length) ![.fvar m_var] := by
      funext j; by_cases hj : j.val = 0
      · simp [hj, IndTerm.psubst_bvar]
      · simp only [hj, ↓reduceIte, IndTerm.psubst_app]
        congr 1; funext r; fin_cases r; simp [IndTerm.psubst_fvar]
    have hlt2 : (fun j : Fin 2 ↦
        (if j.val = 0 then IndTerm.bvar 0
          else .app 2 (fun w ↦ (cnfClAt C (w 0) (w 1)).length) ![.fvar i, .bvar 1]).psubst
          (Function.update IndTerm.fvar i (.fvar m_var))) =
        fun j : Fin 2 ↦ if j.val = 0 then IndTerm.bvar 0
          else .app 2 (fun w ↦ (cnfClAt C (w 0) (w 1)).length) ![.fvar m_var, .bvar 1] := by
      funext j; by_cases hj : j.val = 0
      · simp [hj, IndTerm.psubst_bvar]
      · simp only [hj, ↓reduceIte, IndTerm.psubst_app, h2]
    rw [hlt1, hlt2, h3, hc1]
  have hctx_m : TSoSGeCtx [] (closedBody.openInd 0 (.fvar m_var)) := by
    rw [hop_m]; exact pro_simulate_resolution_var C href m_var
  exact TSoSGeCtx.toFOL (TSoSGeCtx.forallInd_intro i m_var hcb_lc (by simp) hm_not hctx_m)

/-- Semantic corollary of **Proposition `pro:simulate_resolution`**
(`BA-SoS-full-version.tex:3214-3215`): by refutation completeness of Resolution
(`Cslib.Logic.PL.CNF.exists_refutableInSize_iff_not_satisfiable`), $\mathsf{TSoS}_\ge$ refutes
`cnfSatFormula C i` for every sequence of unsatisfiable CNFs `C`. -/
theorem pro_simulate_resolution_of_unsat (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ)
    (hunsat : ∀ n : ℕ, ¬ (C n).Satisfiable) :
    TSoSGeProvable (.mkForallInd i (embedFormula (cnfSatFormula C i)).not) :=
  pro_simulate_resolution C i fun n ↦
    Cslib.Logic.PL.CNF.exists_refutableInSize_iff_not_satisfiable.mpr (hunsat n)

end Papers.arxiv_2105_07531
