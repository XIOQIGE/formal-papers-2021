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

public import Papers.arxiv_2105_07531.ClauseEncoding
public import CslibFrontier.Logics.Propositional.Resolution.Proof

/-!
# Reversed Resolution Proof Decomposition and Literal Congruence (§9.1 of `arXiv:2105.07531`)

This module proves literal-evaluation congruence under pure-index hypotheses
(`tsosGe_clLitValTerm_congr_of_lit_eq`), chronological step decomposition for
`Cslib.Logic.PL.CNF.IsProof` (`isProof_reverse_step`), and bound-variable opening for
`clGammaBodyTerm`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


/-- Under a pure-index hypothesis `H` in `TSoSGeCtx Γ`, if two in-range clause positions carry the
exact same literal under every assignment satisfying `H`, then their `clLitValTerm` ring terms are
provably equal in `TSoSGeCtx Γ`. -/
theorem tsosGe_clLitValTerm_congr_of_lit_eq
    (clAt₁ clAt₂ : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {Γ : List FormulaGe} {H : FormulaGe} (hH : TSoSGeCtx Γ H)
    (hpure : H.isPureIndex = true) (hfr : H.freeRingVars = ∅)
    {n₁ idx₁ q₁ n₂ idx₂ q₂ : IndTerm}
    (hn₁ : n₁.IsLC) (hi₁ : idx₁.IsLC) (hq₁ : q₁.IsLC)
    (hn₂ : n₂.IsLC) (hi₂ : idx₂.IsLC) (hq₂ : q₂.IsLC)
    (hlit : ∀ α : Assignment ℝ, SatisfiesStdGe (fun _ ↦ 0) α H →
      ∃ (h₁ : evalIndTermAt α.ind [] q₁ <
          (clAt₁ (evalIndTermAt α.ind [] n₁) (evalIndTermAt α.ind [] idx₁)).length)
        (h₂ : evalIndTermAt α.ind [] q₂ <
          (clAt₂ (evalIndTermAt α.ind [] n₂) (evalIndTermAt α.ind [] idx₂)).length),
        (clAt₁ (evalIndTermAt α.ind [] n₁) (evalIndTermAt α.ind [] idx₁))[
            evalIndTermAt α.ind [] q₁] =
          (clAt₂ (evalIndTermAt α.ind [] n₂) (evalIndTermAt α.ind [] idx₂))[
            evalIndTermAt α.ind [] q₂]) :
    TSoSGeCtx Γ (.eqRing (clLitValTerm clAt₁ n₁ idx₁ q₁) (clLitValTerm clAt₂ n₂ idx₂ q₂)) := by
  classical
  have hΓ := hH.1
  have h3a : ∀ r : Fin 3, (![n₁, idx₁, q₁] r).IsLC := fun r ↦ by fin_cases r <;> assumption
  have h3b : ∀ r : Fin 3, (![n₂, idx₂, q₂] r).IsLC := fun r ↦ by fin_cases r <;> assumption
  have hev₁ : ∀ α : Assignment ℝ,
      (fun r : Fin 3 ↦ evalIndTermAt α.ind [] (![n₁, idx₁, q₁] r)) =
        ![evalIndTermAt α.ind [] n₁, evalIndTermAt α.ind [] idx₁, evalIndTermAt α.ind [] q₁] :=
    fun _ ↦ by funext r; fin_cases r <;> rfl
  have hev₂ : ∀ α : Assignment ℝ,
      (fun r : Fin 3 ↦ evalIndTermAt α.ind [] (![n₂, idx₂, q₂] r)) =
        ![evalIndTermAt α.ind [] n₂, evalIndTermAt α.ind [] idx₂, evalIndTermAt α.ind [] q₂] :=
    fun _ ↦ by funext r; fin_cases r <;> rfl
  have hc_eq : TSoSGeCtx Γ
      (.eqRing (.app 3 (clLitConst clAt₁) ![n₁, idx₁, q₁])
        (.app 3 (clLitConst clAt₂) ![n₂, idx₂, q₂])) := by
    refine TSoSGeCtx.mp (tsosGeCtx_of_pureIndex_valid hΓ
      (φ := H.imp (.eqRing (.app 3 (clLitConst clAt₁) ![n₁, idx₁, q₁])
        (.app 3 (clLitConst clAt₂) ![n₂, idx₂, q₂])))
      ⟨hH.2.1, ⟨h3a, h3b⟩⟩
      (by simp [FormulaGe.imp_eq_not_or, FormulaGe.isPureIndex_eqRing,
        FormulaGe.isPureIndex_not, FormulaGe.isPureIndex_or, RingTerm.isPureIndex_app, hpure])
      (by simp [FormulaGe.imp_eq_not_or, FormulaGe.freeRingVars_eqRing,
        FormulaGe.freeRingVars_not, FormulaGe.freeRingVars_or, RingTerm.freeRingVars_app, hfr])
      fun A α ↦ ?_) hH
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_not, satisfiesGeAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hs0 := (satisfiesGeAt_of_isPureIndex A (fun _ ↦ 0) α α rfl [] [] hpure).mp (not_not.mp h)
    obtain ⟨h₁, h₂, heq⟩ := hlit α hs0
    have hc_app : ∀ (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ) (a b c : ℕ),
        clLitConst clAt ![a, b, c] =
          if h : c < (clAt a b).length then (if ((clAt a b)[c]).2 then 0 else 1) else 0 :=
      fun _ _ _ _ ↦ rfl
    dsimp only [evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
      evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
    rw [hev₁, hev₂, hc_app, hc_app, dite_eq_left h₁, dite_eq_left h₂, heq]
  have hsgn_eq : TSoSGeCtx Γ
      (.eqRing (.app 3 (clLitSign clAt₁) ![n₁, idx₁, q₁])
        (.app 3 (clLitSign clAt₂) ![n₂, idx₂, q₂])) := by
    refine TSoSGeCtx.mp (tsosGeCtx_of_pureIndex_valid hΓ
      (φ := H.imp (.eqRing (.app 3 (clLitSign clAt₁) ![n₁, idx₁, q₁])
        (.app 3 (clLitSign clAt₂) ![n₂, idx₂, q₂])))
      ⟨hH.2.1, ⟨h3a, h3b⟩⟩
      (by simp [FormulaGe.imp_eq_not_or, FormulaGe.isPureIndex_eqRing,
        FormulaGe.isPureIndex_not, FormulaGe.isPureIndex_or, RingTerm.isPureIndex_app, hpure])
      (by simp [FormulaGe.imp_eq_not_or, FormulaGe.freeRingVars_eqRing,
        FormulaGe.freeRingVars_not, FormulaGe.freeRingVars_or, RingTerm.freeRingVars_app, hfr])
      fun A α ↦ ?_) hH
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqRing,
      satisfiesGeAt_not, satisfiesGeAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hs0 := (satisfiesGeAt_of_isPureIndex A (fun _ ↦ 0) α α rfl [] [] hpure).mp (not_not.mp h)
    obtain ⟨h₁, h₂, heq⟩ := hlit α hs0
    have hs_app : ∀ (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ) (a b c : ℕ),
        clLitSign clAt ![a, b, c] =
          if h : c < (clAt a b).length then (if ((clAt a b)[c]).2 then 1 else -1) else 0 :=
      fun _ _ _ _ ↦ rfl
    dsimp only [evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
      evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
    rw [hev₁, hev₂, hs_app, hs_app, dite_eq_left h₁, dite_eq_left h₂, heq]
  have hv_eq : TSoSGeCtx Γ
      (.eqInd (.app 3 (clLitVar clAt₁) ![n₁, idx₁, q₁])
        (.app 3 (clLitVar clAt₂) ![n₂, idx₂, q₂])) := by
    refine TSoSGeCtx.mp (tsosGeCtx_of_pureIndex_valid hΓ
      (φ := H.imp (.eqInd (.app 3 (clLitVar clAt₁) ![n₁, idx₁, q₁])
        (.app 3 (clLitVar clAt₂) ![n₂, idx₂, q₂])))
      ⟨hH.2.1, ⟨h3a, h3b⟩⟩
      (by simp [FormulaGe.imp_eq_not_or, FormulaGe.isPureIndex_eqInd,
        FormulaGe.isPureIndex_not, FormulaGe.isPureIndex_or, hpure])
      (by simp [FormulaGe.imp_eq_not_or, FormulaGe.freeRingVars_eqInd,
        FormulaGe.freeRingVars_not, FormulaGe.freeRingVars_or, hfr])
      fun A α ↦ ?_) hH
    simp only [FormulaGe.imp_eq_not_or, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
      satisfiesGeAt_not, satisfiesGeAt_or]
    refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
    have hs0 := (satisfiesGeAt_of_isPureIndex A (fun _ ↦ 0) α α rfl [] [] hpure).mp (not_not.mp h)
    obtain ⟨h₁, h₂, heq⟩ := hlit α hs0
    have hv_app : ∀ (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ) (a b c : ℕ),
        clLitVar clAt ![a, b, c] =
          if h : c < (clAt a b).length then ((clAt a b)[c]).1 else 0 :=
      fun _ _ _ _ ↦ rfl
    dsimp only [evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
    rw [hev₁, hev₂, hv_app, hv_app, dite_eq_left h₁, dite_eq_left h₂, heq]
  have hor_eq : TSoSGeCtx Γ
      (.eqRing (.oracle (.app 3 (clLitVar clAt₁) ![n₁, idx₁, q₁]))
        (.oracle (.app 3 (clLitVar clAt₂) ![n₂, idx₂, q₂]))) :=
    TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΓ (.congr_oracle h3a h3b)) hv_eq
  have hmul_eq : TSoSGeCtx Γ
      (.eqRing (.mul (.app 3 (clLitSign clAt₁) ![n₁, idx₁, q₁])
          (.oracle (.app 3 (clLitVar clAt₁) ![n₁, idx₁, q₁])))
        (.mul (.app 3 (clLitSign clAt₂) ![n₂, idx₂, q₂])
          (.oracle (.app 3 (clLitVar clAt₂) ![n₂, idx₂, q₂])))) :=
    TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΓ (.congr_mul h3a h3b h3a h3b))
      (TSoSGeCtx.and_intro hsgn_eq hor_eq)
  exact TSoSGeCtx.mp (TSoSGeCtx.ofFOL hΓ
    (.congr_add h3a h3b ⟨h3a, h3a⟩ ⟨h3b, h3b⟩)) (TSoSGeCtx.and_intro hc_eq hmul_eq)

/-- Forward-indexed decomposition of a reversed `Cslib.Logic.PL.CNF.IsProof` derivation: each line
`k < ls.reverse.length` is either an initial clause of `φ` or the resolvent of two strictly earlier
lines `p₁ < k` and `p₂ < k`. -/
theorem isProof_reverse_step {φ : Cslib.Logic.PL.CNF ℕ}
    {ls : List (Cslib.Logic.PL.Clause ℕ)} (h : φ.IsProof ls) :
    ∀ k (hk : k < ls.reverse.length),
      (∃ (j₀ : ℕ) (_ : j₀ < φ.length), ls.reverse[k] = φ[j₀]) ∨
      (∃ (p₁ : ℕ) (hp₁ : p₁ < k) (p₂ : ℕ) (hp₂ : p₂ < k) (v : ℕ),
        ls.reverse[k] =
          (ls.reverse[p₁]'(hp₁.trans hk)).resolvent (ls.reverse[p₂]'(hp₂.trans hk)) v) := by
  induction h with
  | nil => intro k hk; simp at hk
  | @mem ls₀ c _ hc ih =>
    intro k hk
    have hk_orig := hk
    simp only [List.reverse_cons, List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have heq_k : (c :: ls₀).reverse[k] = ls₀.reverse[k] := by
        simp [List.reverse_cons, List.getElem_append_left hlt]
      rcases ih k hlt with ⟨j₀, hj₀, hmem⟩ | ⟨p₁, hp₁, p₂, hp₂, v, hres⟩
      · exact Or.inl ⟨j₀, hj₀, heq_k.trans hmem⟩
      · refine Or.inr ⟨p₁, hp₁, p₂, hp₂, v, ?_⟩
        have heq₁ :
            (c :: ls₀).reverse[p₁]'(hp₁.trans hk_orig) = ls₀.reverse[p₁]'(hp₁.trans hlt) := by
          simp [List.reverse_cons, List.getElem_append_left (hp₁.trans hlt)]
        have heq₂ :
            (c :: ls₀).reverse[p₂]'(hp₂.trans hk_orig) = ls₀.reverse[p₂]'(hp₂.trans hlt) := by
          simp [List.reverse_cons, List.getElem_append_left (hp₂.trans hlt)]
        rw [heq_k, heq₁, heq₂]; exact hres
    · obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hc
      refine Or.inl ⟨j₀, hj₀, ?_⟩
      simp [List.reverse_cons]
  | @resolvent ls₀ c₁ c₂ v _ h₁ h₂ _ _ ih =>
    intro k hk
    have hk_orig := hk
    simp only [List.reverse_cons, List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have heq_k : ((c₁.resolvent c₂ v) :: ls₀).reverse[k] = ls₀.reverse[k] := by
        simp [List.reverse_cons, List.getElem_append_left hlt]
      rcases ih k hlt with ⟨j₀, hj₀, hmem⟩ | ⟨p₁, hp₁, p₂, hp₂, u, hres⟩
      · exact Or.inl ⟨j₀, hj₀, heq_k.trans hmem⟩
      · refine Or.inr ⟨p₁, hp₁, p₂, hp₂, u, ?_⟩
        have heq₁ : ((c₁.resolvent c₂ v) :: ls₀).reverse[p₁]'(hp₁.trans hk_orig) =
            ls₀.reverse[p₁]'(hp₁.trans hlt) := by
          simp [List.reverse_cons, List.getElem_append_left (hp₁.trans hlt)]
        have heq₂ : ((c₁.resolvent c₂ v) :: ls₀).reverse[p₂]'(hp₂.trans hk_orig) =
            ls₀.reverse[p₂]'(hp₂.trans hlt) := by
          simp [List.reverse_cons, List.getElem_append_left (hp₂.trans hlt)]
        rw [heq_k, heq₁, heq₂]; exact hres
    · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h₁)
      obtain ⟨p₂, hp₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h₂)
      refine Or.inr ⟨p₁, hp₁, p₂, hp₂, v, ?_⟩
      simp [List.reverse_cons, List.getElem_append_left hp₁, List.getElem_append_left hp₂]

/-- Locally nameless body version of `clGammaTerm clAt s_n (.bvar 0)` where `.bvar 0` of an
enclosing quantifier is shifted to `.bvar 1` under `.bigSum 0`. -/
def clGammaBodyTerm (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n : IndTerm) : RingTerm ℝ :=
  .bigSum 0 (.app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, .bvar 0])
    (clLitValTerm clAt s_n (.bvar 1) (.bvar 0))

theorem clGammaBodyTerm_isLCAt (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {s_n : IndTerm} {di dr : ℕ} (hdi : 1 ≤ di) (hn : s_n.IsLCAt di) :
    (clGammaBodyTerm clAt s_n).IsLCAt di dr := by
  have h2 : ∀ r : Fin 2, (![s_n, .bvar 0] r).IsLCAt di := fun r ↦ by
    fin_cases r
    · exact hn
    · exact hdi
  exact ⟨h2, clLitValTerm_isLCAt clAt (hn.isLCAt_mono (Nat.le_succ di))
    (Nat.succ_le_succ hdi) (Nat.zero_lt_succ di)⟩

theorem clGammaBodyTerm_openInd_zero (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {s_n : IndTerm} (hn : s_n.IsLC) (u : IndTerm) :
    (clGammaBodyTerm clAt s_n).openInd 0 u = clGammaTerm clAt s_n u := by
  have hlen : (fun r : Fin 2 ↦ (![s_n, IndTerm.bvar 0] r).openInd 0 u) = ![s_n, u] := by
    funext q; fin_cases q
    · exact hn.openInd_of_isLCAt le_rfl u
    · rfl
  dsimp only [clGammaBodyTerm, clGammaTerm_eq_bigSum, RingTerm.openInd_fvar,
    RingTerm.openInd_bvar, RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
    RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, IndTerm.openInd_fvar,
    IndTerm.openInd_bvar, IndTerm.openInd_app]
  rw [hlen, clLitValTerm_openInd, hn.openInd_of_isLCAt (Nat.zero_le 1) u]
  rfl

end Papers.arxiv_2105_07531
