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

public import Papers.arxiv_2105_07531.ProofLineEncoding

/-!
# Formalizing $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ Soundness in $\mathsf{TPC}_{\mathcal{R}}$
(§7.3)

This module proves **Theorem `the:prop_soundness_PCrad`** (`BA-SoS-full-version.tex:2882-2928`) of
*First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil
Thapen, and Iddo Tzameret: over any integral domain `R`, if for every $m \in \mathbb{N}$ a sequence
$\mathcal{S}_m = (\mathcal{S}_{m, 0}, \dots, \mathcal{S}_{m, s(m)})$ of degree-`d` polynomial
equations has a degree-`d` $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ refutation, then
$\mathsf{TPC}_{\mathcal{R}}$ proves
$\forall m,\, \exists i \le s(m),\, \mathcal{S}_{m, i}[X]_d \neq 0$.

All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.the_prop_soundness_PCrad`: Theorem `the:prop_soundness_PCrad` in
  `TPCNoRingQProvable R`.
* `Papers.arxiv_2105_07531.the_prop_soundness_PCrad_tpc`: Theorem `the:prop_soundness_PCrad` in
  `TPCProvable R`.
* `Papers.arxiv_2105_07531.the_prop_soundness_PCrad_seq`: explicit refutation-sequence corollary.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

section PropSoundnessPCRad

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Theorem `the:prop_soundness_PCrad`** (`BA-SoS-full-version.tex:2882-2928`, in
`TPCNoRingQProvable R`): over any integral domain `R`, if for every $m \in \mathbb{N}$ the
degree-`d` polynomial sequence $\mathcal{S}_m = (\mathcal{S}_{m, 0}, \dots, \mathcal{S}_{m, s(m)})$
has a degree-`d` $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ refutation, then
$\mathsf{TPC}_{\mathcal{R}}$ (without ring quantifiers) proves
$\forall m,\, \exists i \le s(m),\, \mathcal{S}_{m, i}[X]_d \neq 0$. -/
theorem the_prop_soundness_PCrad (v_m v_i d : ℕ) (s : ℕ → ℕ)
    (S_seq : ℕ → ℕ → MvPolynomial ℕ R)
    (hdeg : ∀ m i, i ≤ s m → (S_seq m i).totalDegree ≤ d)
    (href : ∀ m, PCRadRefutable { p | ∃ i ≤ s m, p = S_seq m i } d) :
    TPCNoRingQProvable R
      (.forallInd v_m
        (.existsInd v_i
          ((Formula.leInd R (.bvar 0) (.app 1 (fun u ↦ s (u 0)) (fun _ ↦ .bvar 1))).and
            ((Formula.eqRing
              (polyFamilyEvalTerm d (fun w ↦ S_seq (w 0) (w 1)) ![.bvar 1, .bvar 0])
              (.zero R)).not)))) := by
  classical
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let ls (m : ℕ) : List (MvPolynomial ℕ R) := (href m).choose
  have hls_prf : ∀ m, PCRadProof { p | ∃ i ≤ s m, p = S_seq m i } (ls m) :=
    fun m ↦ (href m).choose_spec.1
  have hls_one : ∀ m, (1 : MvPolynomial ℕ R) ∈ ls m := fun m ↦ (href m).choose_spec.2.1
  have hls_deg : ∀ m, proofDegree (ls m) ≤ d := fun m ↦ (href m).choose_spec.2.2
  let tLen (m : ℕ) : ℕ := (ls m).reverse.length
  let π (m r : ℕ) : MvPolynomial ℕ R := chronLineAt (ls m) r
  have hπ_deg : ∀ m r, (π m r).totalDegree ≤ d := fun m r ↦ by
    dsimp only [π, chronLineAt_eq_dite]
    split_ifs with hr
    · exact (proofDegree_le_iff.mp (hls_deg m)) _ (List.mem_reverse.mp (List.getElem_mem hr))
    · simp
  have hex_goal : ∀ m, ∃ r < tLen m, π m r = 1 := fun m ↦ by
    obtain ⟨r, hr, heq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr (hls_one m))
    exact ⟨r, hr, by dsimp [π, chronLineAt_eq_dite]; rw [dite_eq_left hr, heq]⟩
  let rGoal (m : ℕ) : ℕ := (hex_goal m).choose
  have hrGoal_lt : ∀ m, rGoal m < tLen m := fun m ↦ (hex_goal m).choose_spec.1
  have hrGoal_eq : ∀ m, π m (rGoal m) = 1 := fun m ↦ (hex_goal m).choose_spec.2
  let lineData (m r : ℕ) :
      { D : ChronLineData d (s m) (S_seq m) (π m) r // r < tLen m } ⊕ Unit :=
    if hr : r < tLen m then
      Sum.inl ⟨Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr), hr⟩
    else Sum.inr ()
  let tag (m r : ℕ) : ℕ :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.tag | Sum.inr () => 0
  let axIdx (m r : ℕ) : ℕ :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.axIdx | Sum.inr () => 0
  let pred1 (m r : ℕ) : ℕ :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.pred1 | Sum.inr () => 0
  let pred2 (m r : ℕ) : ℕ :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.pred2 | Sum.inr () => 0
  let coeffA (m r : ℕ) : R :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.coeffA | Sum.inr () => 0
  let coeffB (m r : ℕ) : R :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.coeffB | Sum.inr () => 0
  let varIdx (m r : ℕ) : ℕ :=
    match lineData m r with | Sum.inl ⟨D, _⟩ => D.varIdx | Sum.inr () => 0
  have htag_lt : ∀ m r, tag m r < 5 := fun m r ↦ by
    dsimp only [tag, lineData]; split_ifs with hr
    · exact (Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr)).htag
    · exact (show 0 < 5 by omega)
  have htag0 : ∀ m r, r < tLen m → tag m r = 0 → π m r = 0 := fun m r hr ht ↦ by
    dsimp only [tag, lineData] at ht; rw [dite_eq_left hr] at ht
    exact (Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr)).hspec.1 ht
  have htag1 : ∀ m r, r < tLen m → tag m r = 1 →
      axIdx m r ≤ s m ∧ π m r = S_seq m (axIdx m r) := fun m r hr ht ↦ by
    dsimp only [tag, axIdx, lineData] at ht ⊢; rw [dite_eq_left hr] at ht ⊢
    exact (Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr)).hspec.2.1 ht
  have htag2 : ∀ m r, r < tLen m → tag m r = 2 →
      pred1 m r < r ∧ pred2 m r < r ∧
        π m r = C (coeffA m r) * π m (pred1 m r) + C (coeffB m r) * π m (pred2 m r) :=
    fun m r hr ht ↦ by
      dsimp only [tag, pred1, pred2, coeffA, coeffB, lineData] at ht ⊢
      rw [dite_eq_left hr] at ht ⊢
      exact (Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr)).hspec.2.2.1 ht
  have htag3 : ∀ m r, r < tLen m → tag m r = 3 →
      pred1 m r < r ∧ π m r = X (varIdx m r) * π m (pred1 m r) ∧
        1 ≤ d ∧ (π m (pred1 m r)).totalDegree ≤ d - 1 := fun m r hr ht ↦ by
    dsimp only [tag, pred1, varIdx, lineData] at ht ⊢; rw [dite_eq_left hr] at ht ⊢
    exact (Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr)).hspec.2.2.2.1 ht
  have htag4 : ∀ m r, r < tLen m → tag m r = 4 →
      pred1 m r < r ∧ π m (pred1 m r) = (π m r) ^ 2 ∧ (π m r).totalDegree ≤ d / 2 :=
    fun m r hr ht ↦ by
      dsimp only [tag, pred1, lineData] at ht ⊢; rw [dite_eq_left hr] at ht ⊢
      exact (Classical.choice (exists_chronLineData (hls_prf m) (hls_deg m) r hr)).hspec.2.2.2.2 ht
  have hz_fi : (RingTerm.zero R).freeIndVars = ∅ := by
    simp [RingTerm.zero_eq_const, RingTerm.const_eq_app, RingTerm.freeIndVars_app]
  have hzi_fi : IndTerm.zero.freeIndVars = ∅ := by
    simp [IndTerm.zero_eq_const, IndTerm.const_eq_app, IndTerm.freeIndVars_app]
  let S_fam : (Fin 2 → ℕ) → MvPolynomial ℕ R := fun w ↦ S_seq (w 0) (w 1)
  let S_clamp : (Fin 2 → ℕ) → MvPolynomial ℕ R :=
    fun w ↦ if w 1 ≤ s (w 0) then S_seq (w 0) (w 1) else 0
  have hS_clamp_deg : ∀ w, (S_clamp w).totalDegree ≤ d := fun w ↦ by
    dsimp only [S_clamp]; split_ifs with hw
    · exact hdeg (w 0) (w 1) hw
    · simp
  let π_fam : (Fin 2 → ℕ) → MvPolynomial ℕ R := fun w ↦ π (w 0) (w 1)
  have hπ_fam_deg : ∀ w, (π_fam w).totalDegree ≤ d := fun w ↦ hπ_deg (w 0) (w 1)
  let outerBody : Formula R :=
    .existsInd v_i
      ((Formula.leInd R (.bvar 0) (.app 1 (fun u ↦ s (u 0)) (fun _ ↦ .bvar 1))).and
        ((Formula.eqRing (polyFamilyEvalTerm d S_fam ![.bvar 1, .bvar 0]) (.zero R)).not))
  have hbvar10_lc : ∀ r : Fin 2, (![IndTerm.bvar 1, .bvar 0] r).IsLCAt 2 := fun r ↦ by
    fin_cases r <;> (dsimp [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app]; omega)
  have houter_lc : outerBody.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ (show (0 : ℕ) < 2 by omega)
          (IndTerm.succ_isLCAt (fun _ ↦ show (1 : ℕ) < 2 by omega)),
        IndTerm.const_isLCAt 1 2⟩,
      ⟨polyEvalTerm_isLCAt d _ _ hbvar10_lc, RingTerm.const_isLCAt 0 2 0⟩⟩
  have houter_fi : 0 ∉ outerBody.freeIndVars := by
    intro h0
    simp only [outerBody, freeIndVars_leInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_and, Formula.freeIndVars_existsInd, hz_fi,
      IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app, Finset.empty_union,
      Finset.union_empty, Finset.mem_union] at h0
    rcases h0 with hL | hR
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL
      simp at hq
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
        (polyEvalTerm_freeIndVars_subset d _ _ ![.bvar 1, .bvar 0] hR)
      fin_cases q <;> simp [IndTerm.freeIndVars_bvar] at hq
  refine CtxNoRingQ.toFOL
    (CtxNoRingQ.forallInd_intro hAx v_m 0 houter_lc (by simp) houter_fi ?_)
  let s_m : IndTerm := .app 1 (fun u ↦ s (u 0)) (fun _ ↦ .fvar 0)
  have hs_m_lc : s_m.IsLC := fun _ ↦ trivial
  let exBody : Formula R :=
    (Formula.leInd R (.bvar 0) s_m).and
      ((Formula.eqRing (polyFamilyEvalTerm d S_fam ![.fvar 0, .bvar 0]) (.zero R)).not)
  have hf0_b0_lc : ∀ q : Fin 2, (![IndTerm.fvar 0, .bvar 0] q).IsLCAt 1 := fun q ↦ by
    fin_cases q <;> simp [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar]
  have hexBody_lc : exBody.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.succ_isLCAt (fun _ ↦ trivial)),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨polyEvalTerm_isLCAt d _ _ hf0_b0_lc, RingTerm.const_isLCAt 0 1 0⟩⟩
  have hop_outer : outerBody.openInd 0 (.fvar 0) = .existsInd v_i exBody := by
    dsimp only [outerBody, exBody, s_m, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
    congr 1; congr 1
    · dsimp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
      IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app]
      congr 1
      · congr 1; funext q; by_cases hq : q.val = 0
        · simp [hq, IndTerm.openInd_bvar]
        · simp only [hq, ↓reduceIte, IndTerm.openInd_app]; congr 1; funext z
          by_cases hz : z.val = 0
          · simp [hz, IndTerm.openInd_bvar, IndTerm.openInd_app]
          · simp only [hz, ↓reduceIte,
            IndTerm.openInd_app]; congr 1; funext x; exact Fin.elim0 x
      · congr 1; funext x; exact Fin.elim0 x
    · rw [polyFamilyEvalTerm_openInd d 1 _ _ (u := .fvar 0) trivial,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar 0)]
      congr 1; congr 1; congr 1; funext q; fin_cases q <;> rfl
  rw [hop_outer]
  let hNotEx : Formula R := (Formula.existsInd v_i exBody).not
  have hNotEx_lc : hNotEx.IsLC := hexBody_lc
  refine CtxNoRingQ.by_contra hAx ?_
  let Γ₀ : List (Formula R) := [hNotEx]
  have hΓ₀ : ∀ ψ ∈ Γ₀, ψ.IsLC := List.forall_mem_singleton.mpr hNotEx_lc
  have hS_zero : ∀ {Δ : List (Formula R)} {u_i : IndTerm},
      (∀ ψ ∈ Δ, ψ.IsLC) → hNotEx ∈ Δ → u_i.IsLC →
      TPCCtx R Δ (.leInd R u_i s_m) →
      TPCCtx R Δ (.eqRing (polyFamilyEvalTerm d S_fam ![.fvar 0, u_i]) (.zero R)) := by
    intro Δ u_i hΔ hmem hu_i hle_u
    have hu_pair_lc : ∀ q : Fin 2, (![IndTerm.fvar 0, u_i] q).IsLC := fun q ↦ by
      fin_cases q
      · trivial
      · exact hu_i
    let neqF : Formula R :=
      (Formula.eqRing (polyFamilyEvalTerm d S_fam ![.fvar 0, u_i]) (.zero R)).not
    have hneq_lc : neqF.IsLC := ⟨polyEvalTerm_isLCAt d _ _ hu_pair_lc, RingTerm.zero_isLC R⟩
    refine CtxNoRingQ.by_contra hAx ?_
    have hΔ' : ∀ ψ ∈ neqF :: Δ, ψ.IsLC := List.forall_mem_cons.mpr ⟨hneq_lc, hΔ⟩
    have hand := CtxNoRingQ.and_intro hAx
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ' hle_u)
      (CtxNoRingQ.hyp hΔ' List.mem_cons_self)
    have hop_ex : exBody.openInd 0 u_i = (Formula.leInd R u_i s_m).and neqF := by
      change ((Formula.leInd R (.bvar 0) s_m).openInd 0 u_i).and _ = _
      rw [openInd_leInd_bvar0 hs_m_lc]
      dsimp only [Formula.not, Formula.openInd_eqInd, Formula.openInd_eqRing,
        Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
        Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing, neqF]
      rw [polyFamilyEvalTerm_openInd d 0 _ _ hu_i,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl u_i]
      congr 2; congr 1; congr 1; funext q; fin_cases q <;> simp [IndTerm.openInd_fvar,
        IndTerm.openInd_bvar]
    rw [← hop_ex] at hand
    have hex := CtxNoRingQ.existsInd_intro hAx v_i hu_i hexBody_lc hand
    exact CtxNoRingQ.exfalso hAx hex
      (CtxNoRingQ.hyp hΔ' (List.mem_cons_of_mem _ hmem)) (Formula.falsum_isLC R)
  let tLen_m : IndTerm := .app 1 (fun u ↦ tLen (u 0)) (fun _ ↦ .fvar 0)
  have htLen_lc : tLen_m.IsLC := fun _ ↦ trivial
  let piAll (u_k : IndTerm) : Formula R :=
    .forallInd 0
      ((Formula.ltInd (.bvar 0) (u_k.bvarLift 0)).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R)))
  let indBody : Formula R :=
    (Formula.leInd R (.bvar 0) tLen_m).imp (piAll (.bvar 0))
  have hpi_inner_lc : ∀ {di : ℕ} {u_k : IndTerm}, u_k.IsLCAt di →
      ((Formula.ltInd (R := R) (.bvar 0) (u_k.bvarLift 0)).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).IsLCAt (di + 1) 0 :=
    fun {di u_k} huk ↦
      ⟨⟨IndTerm.binApp_isLCAt _ (Nat.zero_lt_succ di) (IndTerm.bvarLift_isLCAt huk),
          IndTerm.const_isLCAt 1 (di + 1)⟩,
        ⟨polyEvalTerm_isLCAt d _ _ (fun q ↦ by
            fin_cases q
            · trivial
            · exact Nat.zero_lt_succ di),
          RingTerm.const_isLCAt 0 (di + 1) 0⟩⟩
  have hindBody_lc : indBody.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.succ_isLCAt (fun _ ↦ trivial)),
        IndTerm.const_isLCAt 1 1⟩,
      hpi_inner_lc Nat.zero_lt_one⟩
  have hindBody_ind : indBody.IsIndPC :=
    .or (.pure rfl) (.forallInd 0 (.or (.pure rfl) (.eqRing _ _)))
  have h1_Γ₀ : ∀ χ ∈ Γ₀, 1 ∉ χ.freeIndVars := by
    intro χ hχ h1
    rw [List.mem_singleton.mp hχ] at h1
    simp only [hNotEx, exBody, s_m, freeIndVars_leInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_and, Formula.freeIndVars_existsInd, hz_fi,
      IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
      Finset.empty_union, Finset.union_empty, Finset.mem_union] at h1
    rcases h1 with hL | hR
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL
      simp at hq
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
        (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] hR)
      fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
  have h1_indBody : 1 ∉ indBody.freeIndVars := by
    intro h1
    simp only [indBody, piAll, tLen_m, Formula.imp_eq_not_or, freeIndVars_leInd,
      freeIndVars_ltInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, hz_fi,
      IndTerm.bvarLift_freeIndVars, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar,
      IndTerm.freeIndVars_app, Finset.empty_union, Finset.union_empty, Finset.mem_union] at h1
    rcases h1 with hL | hR
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL
      simp at hq
    · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
        (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] hR)
      fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
  have hop_indBody : ∀ u : IndTerm, u.IsLC →
      indBody.openInd 0 u =
        (Formula.leInd R u tLen_m).imp
          (.forallInd 0
            ((Formula.ltInd (.bvar 0) u).imp
              (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R)))) := by
    intro u hu
    change ((Formula.leInd R (.bvar 0) tLen_m).openInd 0 u).imp _ = _
    rw [openInd_leInd_bvar0 htLen_lc]
    congr 1; dsimp only [piAll, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]; congr 1
    have hlt_op : (Formula.ltInd (R := R) (.bvar 0) ((IndTerm.bvar 0).bvarLift 0)).openInd 1 u =
        .ltInd (.bvar 0) u := by
      dsimp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd,
        Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or, Formula.openInd_and,
        Formula.openInd_forallInd, Formula.openInd_existsInd, Formula.openInd_forallRing,
        Formula.openInd_existsRing, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
        IndTerm.openInd_app, IndTerm.bvarLift_fvar, IndTerm.bvarLift_bvar, IndTerm.bvarLift_app]
      congr 1
      · congr 1; funext q; by_cases hq : q.val =
        0 <;> simp [hq, IndTerm.openInd_bvar]
      · congr 1; funext x; exact Fin.elim0 x
    have heq_op : (Formula.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0])
        (.zero R)).openInd 1 u =
        .eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R) := by
      dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
        Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
        Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
      rw [polyFamilyEvalTerm_openInd d 1 _ _ hu,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) u]
      congr 1; congr 1; funext q; fin_cases q <;> simp [IndTerm.openInd_fvar,
        IndTerm.openInd_bvar]
    change ((Formula.ltInd (R := R) (.bvar 0) ((IndTerm.bvar 0).bvarLift 0)).openInd 1 u).imp
      ((Formula.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0])
        (.zero R)).openInd 1 u) = _
    rw [hlt_op, heq_op]
  have hbase : TPCCtx R Γ₀ (indBody.openInd 0 .zero) := by
    rw [hop_indBody .zero IndTerm.zero_isLC]
    refine CtxNoRingQ.imp_intro ?_
    let Γb := (Formula.leInd R .zero tLen_m) :: Γ₀
    have hΓb : ∀ ψ ∈ Γb, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.leInd_isLC (R := R) IndTerm.zero_isLC htLen_lc, hΓ₀⟩
    have hbody0_lc :
        ((Formula.ltInd (R := R) (.bvar 0) .zero).imp
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).IsLCAt 1 0 := by
      simpa [IndTerm.bvarLift_of_isLC IndTerm.zero_isLC 0] using
        hpi_inner_lc (di := 0) IndTerm.zero_isLC
    have h2_Γb : ∀ ψ ∈ Γb, 2 ∉ ψ.freeIndVars := by
      intro ψ hψ h2
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · simp only [tLen_m, freeIndVars_leInd, hzi_fi, IndTerm.freeIndVars_fvar,
        IndTerm.freeIndVars_app, Finset.empty_union] at h2
        obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h2
        simp at hq
      · rw [List.mem_singleton.mp hψ'] at h2
        simp only [hNotEx, exBody, s_m, freeIndVars_leInd, Formula.freeIndVars_eqRing,
          Formula.freeIndVars_not, Formula.freeIndVars_and, Formula.freeIndVars_existsInd,
          hz_fi, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
          Finset.empty_union, Finset.union_empty, Finset.mem_union] at h2
        rcases h2 with hL | hR
        · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL; simp at hq
        · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
            (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] hR)
          fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
    have h2_body0 : 2 ∉ ((Formula.ltInd (R := R) (.bvar 0) .zero).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).freeIndVars := by
      intro h2
      simp only [Formula.imp_eq_not_or, freeIndVars_ltInd, hzi_fi, Formula.freeIndVars_eqRing,
        Formula.freeIndVars_not, Formula.freeIndVars_or, hz_fi, IndTerm.freeIndVars_bvar,
        Finset.empty_union, Finset.union_empty] at h2
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
        (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] h2)
      fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
    refine CtxNoRingQ.forallInd_intro hAx 0 2 hbody0_lc h2_Γb h2_body0 ?_
    have hop_b0 : ((Formula.ltInd (R := R) (.bvar 0) .zero).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).openInd 0 (.fvar 2) =
        (Formula.ltInd (.fvar 2) .zero).imp
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 2]) (.zero R)) := by
      change ((Formula.ltInd (R := R) (.bvar 0) .zero).openInd 0 (.fvar 2)).imp _ = _
      rw [openInd_ltInd_bvar0 IndTerm.zero_isLC]
      dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
        Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
        Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
      rw [polyFamilyEvalTerm_openInd d 0 _ _ (u := .fvar 2) trivial,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar 2)]
      congr 2; congr 1; funext q; fin_cases q <;> rfl
    rw [hop_b0]
    refine CtxNoRingQ.imp_intro ?_
    let Γb2 := (Formula.ltInd (R := R) (.fvar 2) .zero) :: Γb
    have hΓb2 : ∀ ψ ∈ Γb2, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar 2) trivial IndTerm.zero_isLC, hΓb⟩
    have hnlt0 : TPCCtx R Γb2 ((Formula.ltInd (.fvar 2) .zero).not) := by
      refine tpcCtx_of_pureIndex_valid hΓb2
        (Formula.ltInd_isLC (R := R) (s₁ := .fvar 2) trivial IndTerm.zero_isLC)
        rfl rfl fun _ _ ↦ ?_
      simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.zero_eq_const, IndTerm.const_eq_app,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
        satisfiesAlgAt_not, evalIndTermAt_fvar, evalIndTermAt_app]
    exact CtxNoRingQ.exfalso hAx (CtxNoRingQ.hyp hΓb2 List.mem_cons_self) hnlt0
      ⟨polyEvalTerm_isLCAt d _ _ (fun q ↦ by fin_cases q <;> trivial), RingTerm.zero_isLC R⟩
  have hstep : TPCCtx R ((indBody.openInd 0 (.fvar 1)) :: Γ₀)
      (indBody.openInd 0 (.succ (.fvar 1))) := by
    rw [hop_indBody (.fvar 1) trivial,
      hop_indBody (.succ (.fvar 1)) (IndTerm.succ_isLC (s := .fvar 1) trivial)]
    let ihF : Formula R :=
      (Formula.leInd R (.fvar 1) tLen_m).imp
        (.forallInd 0
          ((Formula.ltInd (.bvar 0) (.fvar 1)).imp
            (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))))
    have hpi_k_lc :
        ((Formula.ltInd (R := R) (.bvar 0) (.fvar 1)).imp
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).IsLCAt 1 0 := by
      simpa [IndTerm.bvarLift_fvar, IndTerm.bvarLift_bvar,
        IndTerm.bvarLift_app] using hpi_inner_lc (di := 0) (u_k := .fvar 1) trivial
    have hpi_sk_lc :
        ((Formula.ltInd (R := R) (.bvar 0) (.succ (.fvar 1))).imp
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).IsLCAt 1 0 := by
      simpa [IndTerm.bvarLift_of_isLC (IndTerm.succ_isLC (s := .fvar 1) trivial) 0] using
        hpi_inner_lc (di := 0) (IndTerm.succ_isLC (s := .fvar 1) trivial)
    have hihF_lc : ihF.IsLC :=
      ⟨Formula.leInd_isLC (R := R) (s₁ := .fvar 1) trivial htLen_lc, hpi_k_lc⟩
    refine CtxNoRingQ.imp_intro ?_
    let hypSk : Formula R := .leInd R (.succ (.fvar 1)) tLen_m
    let Γs : List (Formula R) := hypSk :: ihF :: Γ₀
    have hΓs : ∀ ψ ∈ Γs, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨Formula.leInd_isLC (R := R) (IndTerm.succ_isLC (s := .fvar 1) trivial) htLen_lc,
      List.forall_mem_cons.mpr ⟨hihF_lc, hΓ₀⟩⟩
    have hle_and_lt :
        TPCCtx R Γs ((Formula.leInd R (.fvar 1) tLen_m).and (.ltInd (.fvar 1) tLen_m)) := by
      have hpure : TPCCtx R Γs
          (hypSk.imp ((Formula.leInd R (.fvar 1) tLen_m).and (.ltInd (.fvar 1) tLen_m))) := by
        refine tpcCtx_of_pureIndex_valid hΓs
          ⟨Formula.leInd_isLC (R := R) (IndTerm.succ_isLC (s := .fvar 1) trivial) htLen_lc,
            ⟨Formula.leInd_isLC (R := R) (s₁ := .fvar 1) trivial htLen_lc,
              Formula.ltInd_isLC (R := R) (s₁ := .fvar 1) trivial htLen_lc⟩⟩
          rfl rfl fun _ α ↦ ?_
        simp only [hypSk, tLen_m, Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ,
          Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one,
          IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
          IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
          ↓reduceIte]
        by_cases hlt : α.ind 1 + 1 < tLen (α.ind 0) + 1
        · right
          have h1 : α.ind 1 < tLen (α.ind 0) + 1 := by omega
          have h2 : α.ind 1 < tLen (α.ind 0) := by omega
          simp [h1, h2]
        · left; simp [hlt]
      exact CtxNoRingQ.mp hAx hpure (CtxNoRingQ.hyp hΓs List.mem_cons_self)
    have hall_ih : TPCCtx R Γs
        (.forallInd 0
          ((Formula.ltInd (.bvar 0) (.fvar 1)).imp
            (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R)))) :=
      CtxNoRingQ.mp hAx
        (CtxNoRingQ.hyp hΓs (List.mem_cons_of_mem _ List.mem_cons_self))
        (CtxNoRingQ.and_left hAx hle_and_lt)
    have hk_lt_tLen : TPCCtx R Γs (.ltInd (.fvar 1) tLen_m) :=
      CtxNoRingQ.and_right hAx hle_and_lt
    have hih_at : ∀ {Δ : List (Formula R)} {u_r : IndTerm},
        (∀ ψ ∈ Δ, ψ.IsLC) → (∀ ψ ∈ Γs, ψ ∈ Δ) → u_r.IsLC →
        TPCCtx R Δ (.ltInd u_r (.fvar 1)) →
        TPCCtx R Δ (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, u_r]) (.zero R)) := by
      intro Δ u_r hΔ hsub hu_r hlt_ur
      have hall_w := CtxNoRingQ.weaken hAx hsub hΔ hall_ih
      have hel := CtxNoRingQ.forallInd_elim hAx 0 hu_r hpi_k_lc hall_w
      have hop_el : ((Formula.ltInd (R := R) (.bvar 0) (.fvar 1)).imp
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).openInd 0 u_r =
          (Formula.ltInd u_r (.fvar 1)).imp
            (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, u_r]) (.zero R)) := by
        change ((Formula.ltInd (R := R) (.bvar 0) (.fvar 1)).openInd 0 u_r).imp _ = _
        rw [openInd_ltInd_bvar0 (n := .fvar 1) trivial]
        dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
          Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
          Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
        rw [polyFamilyEvalTerm_openInd d 0 _ _ hu_r,
          RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl u_r]
        congr 2; congr 1; funext q; fin_cases q <;> simp [IndTerm.openInd_fvar,
          IndTerm.openInd_bvar]
      rw [hop_el] at hel
      exact CtxNoRingQ.mp hAx hel hlt_ur
    have h2_Γs : ∀ ψ ∈ Γs, 2 ∉ ψ.freeIndVars := by
      intro ψ hψ h2
      rcases List.mem_cons.mp hψ with rfl | hψ1
      · simp only [hypSk, tLen_m, freeIndVars_leInd, IndTerm.succ_eq_add_one,
        IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
        IndTerm.const_eq_app, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_app,
        Finset.mem_union] at h2
        rcases h2 with hL | hR
        · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL
          by_cases hq0 : q.val =
            0 <;> simp [hq0, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_app] at hq
        · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hR; simp at hq
      · rcases List.mem_cons.mp hψ1 with rfl | hψ0
        · simp only [ihF, tLen_m, Formula.imp_eq_not_or, freeIndVars_leInd, freeIndVars_ltInd,
          Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
          Formula.freeIndVars_forallInd, hz_fi, IndTerm.freeIndVars_fvar,
          IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app, Finset.empty_union,
          Finset.union_empty, Finset.mem_union] at h2
          rcases h2 with (h1 | hL) | (h1 | hR)
          · simp at h1
          · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL; simp at hq
          · simp at h1
          · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
              (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] hR)
            fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
        · rw [List.mem_singleton.mp hψ0] at h2
          simp only [hNotEx, exBody, s_m, freeIndVars_leInd, Formula.freeIndVars_eqRing,
            Formula.freeIndVars_not, Formula.freeIndVars_and, Formula.freeIndVars_existsInd,
            hz_fi, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar,
            IndTerm.freeIndVars_app, Finset.empty_union, Finset.union_empty,
            Finset.mem_union] at h2
          rcases h2 with hL | hR
          · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL; simp at hq
          · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
              (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] hR)
            fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
    have h2_pi_sk : 2 ∉ ((Formula.ltInd (R := R) (.bvar 0) (.succ (.fvar 1))).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).freeIndVars := by
      intro h2
      simp only [Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.succ_eq_add_one,
        IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
        IndTerm.const_eq_app, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
        Formula.freeIndVars_or, hz_fi, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
        Finset.empty_union, Finset.union_empty, Finset.mem_union] at h2
      rcases h2 with hL | hR
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hL
        by_cases hq0 : q.val =
          0 <;> simp [hq0, IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_app] at hq
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp
          (polyEvalTerm_freeIndVars_subset d _ _ ![.fvar 0, .bvar 0] hR)
        fin_cases q <;> simp [IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar] at hq
    refine CtxNoRingQ.forallInd_intro hAx 0 2 hpi_sk_lc h2_Γs h2_pi_sk ?_
    have hop_sk2 : ((Formula.ltInd (R := R) (.bvar 0) (.succ (.fvar 1))).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).openInd 0 (.fvar 2) =
        (Formula.ltInd (.fvar 2) (.succ (.fvar 1))).imp
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 2]) (.zero R)) := by
      change ((Formula.ltInd (R := R) (.bvar 0) (.succ (.fvar 1))).openInd 0 (.fvar 2)).imp _ = _
      rw [openInd_ltInd_bvar0 (IndTerm.succ_isLC (s := .fvar 1) trivial)]
      dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
        Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
        Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
      rw [polyFamilyEvalTerm_openInd d 0 _ _ (u := .fvar 2) trivial,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar 2)]
      congr 2; congr 1; funext q; fin_cases q <;> rfl
    rw [hop_sk2]
    refine CtxNoRingQ.imp_intro ?_
    let Γr : List (Formula R) := (Formula.ltInd (.fvar 2) (.succ (.fvar 1))) :: Γs
    have hΓr : ∀ ψ ∈ Γr, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar 2) trivial
        (IndTerm.succ_isLC (s := .fvar 1) trivial), hΓs⟩
    have hf01_lc : ∀ q : Fin 2, (![IndTerm.fvar 0, .fvar 1] q).IsLC := fun q ↦ by
      fin_cases q <;> trivial
    have hf01_ev : ∀ α_ind : ℕ → ℕ,
        (fun r : Fin 2 ↦ evalIndTermAt α_ind [] (![IndTerm.fvar 0, .fvar 1] r)) =
          ![α_ind 0, α_ind 1] := fun _ ↦ by funext r; fin_cases r <;> rfl
    have hsplit_rk : TPCCtx R Γr
        ((Formula.ltInd (.fvar 2) (.fvar 1)).or (.eqInd (.fvar 2) (.fvar 1))) := by
      have hpure : TPCCtx R Γr
          ((Formula.ltInd (.fvar 2) (.succ (.fvar 1))).imp
            ((Formula.ltInd (.fvar 2) (.fvar 1)).or (.eqInd (.fvar 2) (.fvar 1)))) := by
        refine tpcCtx_of_pureIndex_valid hΓr
          ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar 2) trivial
            (IndTerm.succ_isLC (s := .fvar 1) trivial),
            ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar 2) (s₂ := .fvar 1) trivial trivial,
              ⟨trivial, trivial⟩⟩⟩ rfl rfl fun _ α ↦ ?_
        simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
          IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
          satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_not, satisfiesAlgAt_or,
          evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
          ↓reduceIte]
        by_cases hlt : α.ind 2 < α.ind 1 + 1
        · right
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact Or.inl (ite_eq_left h1)
          · exact Or.inr h2
        · left; simp [hlt]
      exact CtxNoRingQ.mp hAx hpure (CtxNoRingQ.hyp hΓr List.mem_cons_self)
    refine CtxNoRingQ.or_elim hAx hsplit_rk ?_ ?_
    · let Δlt := (Formula.ltInd (R := R) (.fvar 2) (.fvar 1)) :: Γr
      have hΔlt : ∀ ψ ∈ Δlt, ψ.IsLC := List.forall_mem_cons.mpr
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar 2) (s₂ := .fvar 1) trivial trivial, hΓr⟩
      exact hih_at hΔlt (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) trivial
        (CtxNoRingQ.hyp hΔlt List.mem_cons_self)
    · let Δeq := (Formula.eqInd (R := R) (.fvar 2) (.fvar 1)) :: Γr
      have hΔeq : ∀ ψ ∈ Δeq, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨⟨trivial, trivial⟩, hΓr⟩
      have heq21 : TPCCtx R Δeq (.eqInd (.fvar 2) (.fvar 1)) :=
        CtxNoRingQ.hyp hΔeq List.mem_cons_self
      have hsubst_rk : TPCCtx R Δeq
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 2])
            (polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 1])) := by
        have hb : (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]).IsLCAt 1 0 :=
          polyEvalTerm_isLCAt d _ _ hf0_b0_lc
        have hsub := eqInd_subst_ringTerm heq21 hb
        have hop2 : (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]).openInd 0 (.fvar 2) =
            polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 2] := by
          rw [polyFamilyEvalTerm_openInd d 0 _ _ (u := .fvar 2) trivial]
          congr 1; funext q; fin_cases q <;> rfl
        have hop1 : (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]).openInd 0 (.fvar 1) =
            polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 1] := by
          rw [polyFamilyEvalTerm_openInd d 0 _ _ (u := .fvar 1) trivial]
          congr 1; funext q; fin_cases q <;> rfl
        rwa [hop2, hop1] at hsub
      suffices hpk0 : TPCCtx R Γs
          (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 1]) (.zero R)) from
        tpc_eqRing_trans hsubst_rk
          (CtxNoRingQ.weaken hAx
            (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΔeq hpk0)
      let tagTerm : IndTerm := .app 2 (fun w ↦ tag (w 0) (w 1)) ![.fvar 0, .fvar 1]
      have htagTerm_lc : tagTerm.IsLC := hf01_lc
      let tagCases : List (Formula R) := [0, 1, 2, 3, 4].map fun tg ↦ .eqInd tagTerm (.const tg)
      have htagCases_lc : (disjList R tagCases).IsLC :=
        disjList_isLCAt fun φ hφ ↦ by
          obtain ⟨tg, _, rfl⟩ := List.mem_map.mp hφ
          exact ⟨htagTerm_lc, IndTerm.const_isLC tg⟩
      have htag_disj : TPCCtx R Γs (disjList R tagCases) := by
        refine tpcCtx_of_pureIndex_valid hΓs htagCases_lc rfl rfl fun _ α ↦ ?_
        have hlt5 := htag_lt (α.ind 0) (α.ind 1)
        have hval : evalIndTermAt α.ind [] tagTerm = tag (α.ind 0) (α.ind 1) := by
          simp [tagTerm, evalIndTermAt_fvar, evalIndTermAt_app]
        simp only [tagCases, List.map_cons, List.map_nil, disjList_nil, disjList_cons,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_or, hval, IndTerm.const_eq_app, evalIndTermAt_app]
        omega
      have hgoal_k_lc :
          (Formula.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .fvar 1]) (.zero R)).IsLC :=
        ⟨polyEvalTerm_isLCAt d _ _ hf01_lc, RingTerm.zero_isLC R⟩
      -- Helper extracting `α.ind 1 < tLen (α.ind 0) ∧ tag (α.ind 0) (α.ind 1) = tg` from
      -- `SatisfiesStd`:
      have hsat_tag : ∀ (tg : ℕ) (A : ℕ → R) (α : Assignment R),
          SatisfiesStd A α
            ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const tg))) →
          α.ind 1 < tLen (α.ind 0) ∧ tag (α.ind 0) (α.ind 1) = tg := by
        intro tg _ α ⟨h1, h2⟩
        simp only [tLen_m, tagTerm, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
          IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
          satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
          Fin.val_one, one_ne_zero, ↓reduceIte] at h1 h2
        refine ⟨?_, h2⟩
        by_contra hge; rw [ite_eq_right hge] at h1; exact Nat.zero_ne_one h1
      let pred1Term : IndTerm := .app 2 (fun w ↦ pred1 (w 0) (w 1)) ![.fvar 0, .fvar 1]
      let pred2Term : IndTerm := .app 2 (fun w ↦ pred2 (w 0) (w 1)) ![.fvar 0, .fvar 1]
      have hp1_lc : pred1Term.IsLC := hf01_lc
      have hp2_lc : pred2Term.IsLC := hf01_lc
      have hp1_comp : ∀ (Δ : List (Formula R)) (hΔ : ∀ ψ ∈ Δ, ψ.IsLC),
          TPCCtx R Δ
            (.eqRing (polyFamilyEvalTerm d (fun w ↦ π (w 0) (pred1 (w 0) (w 1))) ![.fvar 0,
              .fvar 1])
              (polyFamilyEvalTerm d π_fam ![.fvar 0, pred1Term])) := fun Δ hΔ ↦
        polyFamilyEvalTerm_comp_args hΔ d π_fam ![fun v ↦ v 0, fun v ↦ pred1 (v 0) (v 1)]
          hf01_lc (fun q ↦ by
            fin_cases q
            · trivial
            · exact hp1_lc)
          fun α_ind q ↦ by
            fin_cases q
            · rfl
            · simp [pred1Term, evalIndTermAt_fvar, evalIndTermAt_app]
      refine CtxNoRingQ.disjList_elim hAx hgoal_k_lc htag_disj fun φ hφ ↦ ?_
      simp only [tagCases, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with ⟨tg, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · -- Tag 0: `π(m, k) = 0`
        let Δ0 := (Formula.eqInd (R := R) tagTerm (.const 0)) :: Γs
        have hΔ0 : ∀ ψ ∈ Δ0, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htagTerm_lc, IndTerm.const_isLC 0⟩, hΓs⟩
        have hH0 : TPCCtx R Δ0
            ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 0))) :=
          CtxNoRingQ.and_intro hAx
            (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ0 hk_lt_tLen)
            (CtxNoRingQ.hyp hΔ0 List.mem_cons_self)
        have hsame0 := same_coeffs_f01 hΔ0 hH0 rfl rfl d 0 π_fam (fun _ ↦ C 0) hπ_fam_deg
          (by simp) fun A α hsat ↦ by
            obtain ⟨h1, h2⟩ := hsat_tag 0 A α hsat
            simpa [π_fam] using htag0 _ _ h1 h2
        have hc0 : TPCCtx R Δ0
            (.eqRing (polyFamilyEvalTerm 0 (fun _ : Fin 2 → ℕ ↦ C (0 : R)) ![.fvar 0, .fvar 1])
              (.zero R)) :=
          tpc_eqRing_trans (constPoly_eval_eq hΔ0 0 (fun _ ↦ (0 : R)) hf01_lc)
            (tpcCtx_of_pureIndex_valid hΔ0 ⟨hf01_lc, RingTerm.zero_isLC R⟩ rfl rfl fun _ _ ↦ rfl)
        exact tpc_eqRing_trans hsame0 hc0
      · -- Tag 1: `axIdx(m, k) ≤ s(m)` and `π(m, k) = S_seq m (axIdx(m, k))`
        let Δ1 := (Formula.eqInd (R := R) tagTerm (.const 1)) :: Γs
        have hΔ1 : ∀ ψ ∈ Δ1, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htagTerm_lc, IndTerm.const_isLC 1⟩, hΓs⟩
        let axTerm : IndTerm := .app 2 (fun w ↦ axIdx (w 0) (w 1)) ![.fvar 0, .fvar 1]
        have haxTerm_lc : axTerm.IsLC := hf01_lc
        have hf0ax_lc : ∀ q : Fin 2, (![IndTerm.fvar 0, axTerm] q).IsLC := fun q ↦ by
          fin_cases q
          · trivial
          · exact haxTerm_lc
        have hH1 : TPCCtx R Δ1
            ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1))) :=
          CtxNoRingQ.and_intro hAx
            (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ1 hk_lt_tLen)
            (CtxNoRingQ.hyp hΔ1 List.mem_cons_self)
        have hax_le : TPCCtx R Δ1 (.leInd R axTerm s_m) := by
          have himp : TPCCtx R Δ1
              (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1))).imp
                (.leInd R axTerm s_m)) := by
            refine tpcCtx_of_pureIndex_valid hΔ1
              ⟨hH1.2.1, Formula.leInd_isLC (R := R) haxTerm_lc hs_m_lc⟩ rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ SatisfiesAlgAt A α [] [] _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1)))
            · right
              obtain ⟨h1, h2⟩ := hsat_tag 1 A α hsat
              simp only [axTerm, s_m, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
                IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
                IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                Fin.val_one, one_ne_zero, ↓reduceIte]
              exact ite_eq_left (Nat.lt_succ_of_le (htag1 _ _ h1 h2).1)
            · exact Or.inl hsat
          exact CtxNoRingQ.mp hAx himp hH1
        have hS_ax_zero : TPCCtx R Δ1
            (.eqRing (polyFamilyEvalTerm d S_fam ![.fvar 0, axTerm]) (.zero R)) :=
          hS_zero hΔ1
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
            haxTerm_lc hax_le
        have hsame1 := same_coeffs_f01 hΔ1 hH1 rfl rfl d d π_fam
          (fun w ↦ S_clamp ![w 0, axIdx (w 0) (w 1)]) hπ_fam_deg
          (fun w ↦ hS_clamp_deg _) fun A α hsat ↦ by
            obtain ⟨h1, h2⟩ := hsat_tag 1 A α hsat
            obtain ⟨hle, heq⟩ := htag1 _ _ h1 h2
            simpa [π_fam, S_clamp, hle] using heq
        have hcomp1 : TPCCtx R Δ1
            (.eqRing (polyFamilyEvalTerm d (fun w ↦ S_clamp ![w 0, axIdx (w 0) (w 1)])
                ![.fvar 0, .fvar 1])
              (polyFamilyEvalTerm d S_clamp ![.fvar 0, axTerm])) :=
          polyFamilyEvalTerm_comp_args hΔ1 d S_clamp ![fun v ↦ v 0, fun v ↦ axIdx (v 0) (v 1)]
            hf01_lc hf0ax_lc fun α_ind q ↦ by
              fin_cases q
              · rfl
              · simp [axTerm, evalIndTermAt_fvar, evalIndTermAt_app]
        -- Under `hH1`, `S_clamp ![0, axTerm]` and `S_fam ![0, axTerm]` have identical bound &
        -- coefficients:
        have hclamp_eq_fam : TPCCtx R Δ1
            (.eqRing (polyFamilyEvalTerm d S_clamp ![.fvar 0, axTerm])
              (polyFamilyEvalTerm d S_fam ![.fvar 0, axTerm])) := by
          let bdC : IndTerm := .app 2 (fun v ↦ polyIdxBound (S_clamp v)) ![.fvar 0, axTerm]
          let bdF : IndTerm := .app 2 (fun v ↦ polyIdxBound (S_fam v)) ![.fvar 0, axTerm]
          have hbdC : bdC.IsLC := hf0ax_lc
          have hbdF : bdF.IsLC := hf0ax_lc
          have hbLift_ax : (fun q ↦ (![IndTerm.fvar 0, axTerm] q).bvarLift 0) =
              ![.fvar 0, axTerm] :=
            funext fun q ↦ IndTerm.bvarLift_of_isLC (hf0ax_lc q) 0
          let bodyC : RingTerm R := .mul
            (.app 3 (fun w ↦ (S_clamp (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last 2))))
              (Fin.snoc (fun r ↦ (![IndTerm.fvar 0, axTerm] r).bvarLift 0) (.bvar 0)))
            (monomialEvalTerm R d (.bvar 0))
          let bodyF : RingTerm R := .mul
            (.app 3 (fun w ↦ (S_fam (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last 2))))
              (Fin.snoc (fun r ↦ (![IndTerm.fvar 0, axTerm] r).bvarLift 0) (.bvar 0)))
            (monomialEvalTerm R d (.bvar 0))
          have hbodyC_lc : bodyC.IsLCAt 1 0 :=
            ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hf0ax_lc r)) Nat.zero_lt_one,
              monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
          have hbodyF_lc : bodyF.IsLCAt 1 0 :=
            ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hf0ax_lc r)) Nat.zero_lt_one,
              monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
          have hbd_imp : TPCCtx R Δ1
              (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1))).imp
                (.eqInd bdC bdF)) := by
            refine tpcCtx_of_pureIndex_valid hΔ1 ⟨hH1.2.1, ⟨hbdC, hbdF⟩⟩ rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ SatisfiesAlgAt A α [] [] _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1)))
            · right
              obtain ⟨h1, h2⟩ := hsat_tag 1 A α hsat
              have hle := (htag1 _ _ h1 h2).1
              simp [bdC, bdF, axTerm, S_clamp, S_fam, satisfiesAlgAt_eqInd, evalIndTermAt_fvar,
                evalIndTermAt_app, hle]
            · exact Or.inl hsat
          have hbd_eq := CtxNoRingQ.mp hAx hbd_imp hH1
          have hs1 := CtxNoRingQ.mp hAx
            (CtxNoRingQ.ofFOL hAx hΔ1 (.congr_bigSum_bound 0 hbdC hbdF hbodyC_lc)) hbd_eq
          have hs2 : TPCCtx R Δ1 (.eqRing (.bigSum 0 bdF bodyC) (.bigSum 0 bdF bodyF)) := by
            refine bigSum_congr_of_fresh 0 0 hΔ1 hbdF hbodyC_lc hbodyF_lc ∅ fun j _ ↦ ?_
            let Δ1j := (Formula.ltInd (.fvar j) bdF) :: Δ1
            have hΔ1j := List.forall_mem_cons.mpr
              ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hbdF, hΔ1⟩
            have hopC : bodyC.openInd 0 (.fvar j) = .mul
                (.app 3 (fun w ↦ (S_clamp (fun r ↦ w r.castSucc)).coeff
                    (monomialAt (w (Fin.last 2))))
                  (Fin.snoc ![.fvar 0, axTerm] (.fvar j)))
                (monomialEvalTerm R d (.fvar j)) := by
              dsimp only [bodyC, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
                RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
                RingTerm.openInd_neg, RingTerm.openInd_mul,
                RingTerm.openInd_bigSum]; rw [monomialEvalTerm_openInd]
              simp only [IndTerm.openInd_bvar, ↓reduceIte]; congr 1; congr 1; funext q
              refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
              · rw [Fin.snoc_last, Fin.snoc_last]; rfl
              · simp [hbLift_ax, IndTerm.openInd_of_isLC (hf0ax_lc r₀)]
            have hopF : bodyF.openInd 0 (.fvar j) = .mul
                (.app 3 (fun w ↦ (S_fam (fun r ↦ w r.castSucc)).coeff
                    (monomialAt (w (Fin.last 2))))
                  (Fin.snoc ![.fvar 0, axTerm] (.fvar j)))
                (monomialEvalTerm R d (.fvar j)) := by
              dsimp only [bodyF, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
                RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
                RingTerm.openInd_neg, RingTerm.openInd_mul,
                RingTerm.openInd_bigSum]; rw [monomialEvalTerm_openInd]
              simp only [IndTerm.openInd_bvar, ↓reduceIte]; congr 1; congr 1; funext q
              refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
              · rw [Fin.snoc_last, Fin.snoc_last]; rfl
              · simp [hbLift_ax, IndTerm.openInd_of_isLC (hf0ax_lc r₀)]
            rw [hopC, hopF]
            have hc_imp : TPCCtx R Δ1j
                (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1))).imp
                  (.eqRing
                    (.app 3 (fun w ↦ (S_clamp (fun r ↦ w r.castSucc)).coeff
                        (monomialAt (w (Fin.last 2))))
                      (Fin.snoc ![.fvar 0, axTerm] (.fvar j)))
                    (.app 3 (fun w ↦ (S_fam (fun r ↦ w r.castSucc)).coeff
                        (monomialAt (w (Fin.last 2))))
                      (Fin.snoc ![.fvar 0, axTerm] (.fvar j))))) := by
              refine tpcCtx_of_pureIndex_valid hΔ1j
                ⟨hH1.2.1, ⟨snoc_isLCAt hf0ax_lc trivial, snoc_isLCAt hf0ax_lc trivial⟩⟩
                rfl rfl fun A α ↦ ?_
              change (¬ SatisfiesAlgAt A α [] [] _) ∨ evalAlgRingAt A α [] [] _ = _
              by_cases hsat : SatisfiesStd A α
                  ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 1)))
              · right
                obtain ⟨h1, h2⟩ := hsat_tag 1 A α hsat
                have hle := (htag1 _ _ h1 h2).1
                simp [axTerm, S_clamp, S_fam, evalAlgRingAt_app, evalIndTermAt_fvar,
                  evalIndTermAt_app, hle]
              · exact Or.inl hsat
            have hce := CtxNoRingQ.mp hAx hc_imp
              (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ1j hH1)
            exact tpc_congr_mul hce (tpc_eqRing_refl hΔ1j (monomialEvalTerm_isLCAt d (hs :=
              trivial)))
          exact tpc_eqRing_trans hs1 hs2
        exact tpc_eqRing_trans hsame1
          (tpc_eqRing_trans hcomp1 (tpc_eqRing_trans hclamp_eq_fam hS_ax_zero))
      · -- Tag 2: `π(m, k) = C a * π(m, pred1) + C b * π(m, pred2)` with `pred1, pred2 < k`
        let Δ2 := (Formula.eqInd (R := R) tagTerm (.const 2)) :: Γs
        have hΔ2 : ∀ ψ ∈ Δ2, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htagTerm_lc, IndTerm.const_isLC 2⟩, hΓs⟩
        have hH2 : TPCCtx R Δ2
            ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 2))) :=
          CtxNoRingQ.and_intro hAx
            (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ2 hk_lt_tLen)
            (CtxNoRingQ.hyp hΔ2 List.mem_cons_self)
        have hp1_lt : TPCCtx R Δ2 (.ltInd pred1Term (.fvar 1)) := by
          have himp : TPCCtx R Δ2
              (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 2))).imp
                (.ltInd pred1Term (.fvar 1))) := by
            refine tpcCtx_of_pureIndex_valid hΔ2
              ⟨hH2.2.1, Formula.ltInd_isLC (R := R) hp1_lc (s₂ := .fvar 1) trivial⟩
              rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ SatisfiesAlgAt A α [] [] _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 2)))
            · right
              obtain ⟨h1, h2⟩ := hsat_tag 2 A α hsat
              simp only [pred1Term, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                Fin.val_one, one_ne_zero, ↓reduceIte]
              exact ite_eq_left (htag2 _ _ h1 h2).1
            · exact Or.inl hsat
          exact CtxNoRingQ.mp hAx himp hH2
        have hp2_lt : TPCCtx R Δ2 (.ltInd pred2Term (.fvar 1)) := by
          have himp : TPCCtx R Δ2
              (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 2))).imp
                (.ltInd pred2Term (.fvar 1))) := by
            refine tpcCtx_of_pureIndex_valid hΔ2
              ⟨hH2.2.1, Formula.ltInd_isLC (R := R) hp2_lc (s₂ := .fvar 1) trivial⟩
              rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ SatisfiesAlgAt A α [] [] _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 2)))
            · right
              obtain ⟨h1, h2⟩ := hsat_tag 2 A α hsat
              simp only [pred2Term, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                Fin.val_one, one_ne_zero, ↓reduceIte]
              exact ite_eq_left (htag2 _ _ h1 h2).2.1
            · exact Or.inl hsat
          exact CtxNoRingQ.mp hAx himp hH2
        have hih1 := hih_at hΔ2 (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hp1_lc hp1_lt
        have hih2 := hih_at hΔ2 (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hp2_lc hp2_lt
        have hp2_comp : TPCCtx R Δ2
            (.eqRing (polyFamilyEvalTerm d (fun w ↦ π (w 0) (pred2 (w 0) (w 1))) ![.fvar 0,
              .fvar 1])
              (polyFamilyEvalTerm d π_fam ![.fvar 0, pred2Term])) :=
          polyFamilyEvalTerm_comp_args hΔ2 d π_fam ![fun v ↦ v 0, fun v ↦ pred2 (v 0) (v 1)]
            hf01_lc
            (fun q ↦ by
              fin_cases q
              · trivial
              · exact hp2_lc)
            fun α_ind q ↦ by
              fin_cases q
              · rfl
              · simp [pred2Term, evalIndTermAt_fvar, evalIndTermAt_app]
        let F₁ : (Fin 2 → ℕ) → MvPolynomial ℕ R :=
          fun w ↦ C (coeffA (w 0) (w 1)) * π (w 0) (pred1 (w 0) (w 1))
        let F₂ : (Fin 2 → ℕ) → MvPolynomial ℕ R :=
          fun w ↦ C (coeffB (w 0) (w 1)) * π (w 0) (pred2 (w 0) (w 1))
        have hF₁_deg : ∀ w, (F₁ w).totalDegree ≤ 0 + d := fun w ↦
          (totalDegree_mul _ _).trans (by simp [hπ_deg])
        have hF₂_deg : ∀ w, (F₂ w).totalDegree ≤ 0 + d := fun w ↦
          (totalDegree_mul _ _).trans (by simp [hπ_deg])
        have hsame2 := same_coeffs_f01 hΔ2 hH2 rfl rfl d (max (0 + d) (0 + d)) π_fam
          (fun w ↦ F₁ w + F₂ w) hπ_fam_deg
          (fun w ↦ (totalDegree_add _ _).trans (max_le_max (hF₁_deg w) (hF₂_deg w)))
          fun A α hsat ↦ by
            obtain ⟨h1, h2⟩ := hsat_tag 2 A α hsat
            simpa [π_fam, F₁, F₂] using (htag2 _ _ h1 h2).2.2
        have hadd2 := lm_eval_add hΔ2 (0 + d) (0 + d) F₁ F₂ hF₁_deg hF₂_deg hf01_lc
        have hmul1 := lm_eval_mul hΔ2 0 d (fun w ↦ C (coeffA (w 0) (w 1)))
          (fun w ↦ π (w 0) (pred1 (w 0) (w 1))) (by simp) (fun w ↦ hπ_deg _ _) hf01_lc
        have hmul2 := lm_eval_mul hΔ2 0 d (fun w ↦ C (coeffB (w 0) (w 1)))
          (fun w ↦ π (w 0) (pred2 (w 0) (w 1))) (by simp) (fun w ↦ hπ_deg _ _) hf01_lc
        let cATerm := polyFamilyEvalTerm 0 (fun w : Fin 2 → ℕ ↦ C (coeffA (w 0) (w 1)))
          ![.fvar 0, .fvar 1]
        let cBTerm := polyFamilyEvalTerm 0 (fun w : Fin 2 → ℕ ↦ C (coeffB (w 0) (w 1)))
          ![.fvar 0, .fvar 1]
        have hcA_lc : cATerm.IsLC := polyEvalTerm_isLCAt 0 _ _ hf01_lc
        have hcB_lc : cBTerm.IsLC := polyEvalTerm_isLCAt 0 _ _ hf01_lc
        have hF₁_0 : TPCCtx R Δ2 (.eqRing (polyFamilyEvalTerm (0 + d) F₁ ![.fvar 0, .fvar 1])
            (.zero R)) :=
          tpc_eqRing_trans hmul1
            (tpc_eqRing_trans
              (tpc_congr_mul (tpc_eqRing_refl hΔ2 hcA_lc)
                (tpc_eqRing_trans (hp1_comp Δ2 hΔ2) hih1))
              (tpc_mul_zero hΔ2 hcA_lc))
        have hF₂_0 : TPCCtx R Δ2 (.eqRing (polyFamilyEvalTerm (0 + d) F₂ ![.fvar 0, .fvar 1])
            (.zero R)) :=
          tpc_eqRing_trans hmul2
            (tpc_eqRing_trans
              (tpc_congr_mul (tpc_eqRing_refl hΔ2 hcB_lc)
                (tpc_eqRing_trans hp2_comp hih2))
              (tpc_mul_zero hΔ2 hcB_lc))
        exact tpc_eqRing_trans hsame2
          (tpc_eqRing_trans hadd2
            (tpc_eqRing_trans (tpc_congr_add hF₁_0 hF₂_0)
              (tpc_add_zero hΔ2 (RingTerm.zero_isLC R))))
      · -- Tag 3: `π(m, k) = X v * π(m, pred1)` with `pred1 < k`, `1 ≤ d`, `deg ≤ d - 1`
        let Δ3 := (Formula.eqInd (R := R) tagTerm (.const 3)) :: Γs
        have hΔ3 : ∀ ψ ∈ Δ3, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htagTerm_lc, IndTerm.const_isLC 3⟩, hΓs⟩
        have hH3 : TPCCtx R Δ3
            ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 3))) :=
          CtxNoRingQ.and_intro hAx
            (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ3 hk_lt_tLen)
            (CtxNoRingQ.hyp hΔ3 List.mem_cons_self)
        by_cases hd1 : 1 ≤ d
        · have hp1_lt : TPCCtx R Δ3 (.ltInd pred1Term (.fvar 1)) := by
            have himp : TPCCtx R Δ3
                (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 3))).imp
                  (.ltInd pred1Term (.fvar 1))) := by
              refine tpcCtx_of_pureIndex_valid hΔ3
                ⟨hH3.2.1, Formula.ltInd_isLC (R := R) hp1_lc (s₂ := .fvar 1) trivial⟩
                rfl rfl fun A α ↦ ?_
              change (¬ SatisfiesAlgAt A α [] [] _) ∨ SatisfiesAlgAt A α [] [] _
              by_cases hsat : SatisfiesStd A α
                  ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 3)))
              · right
                obtain ⟨h1, h2⟩ := hsat_tag 3 A α hsat
                simp only [pred1Term, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                  IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                  satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                  Fin.val_one, one_ne_zero, ↓reduceIte]
                exact ite_eq_left (htag3 _ _ h1 h2).1
              · exact Or.inl hsat
            exact CtxNoRingQ.mp hAx himp hH3
          have hih1 := hih_at hΔ3 (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hp1_lc hp1_lt
          let π_mulPred : (Fin 2 → ℕ) → MvPolynomial ℕ R := fun w ↦
            if w 1 < tLen (w 0) ∧ tag (w 0) (w 1) = 3 then π (w 0) (pred1 (w 0) (w 1)) else 0
          have hmp_deg : ∀ w, (π_mulPred w).totalDegree ≤ d - 1 := fun w ↦ by
            dsimp only [π_mulPred]; split_ifs with hw
            · exact (htag3 _ _ hw.1 hw.2).2.2.2
            · simp
          let X_fam : (Fin 2 → ℕ) → MvPolynomial ℕ R :=
            fun w ↦ MvPolynomial.X (varIdx (w 0) (w 1))
          have hX_deg : ∀ w, (X_fam w).totalDegree ≤ 1 := fun _ ↦ totalDegree_X_le _
          have hsame3 := same_coeffs_f01 hΔ3 hH3 rfl rfl d (1 + (d - 1)) π_fam
            (fun w ↦ X_fam w * π_mulPred w) hπ_fam_deg
            (fun w ↦ (totalDegree_mul _ _).trans (Nat.add_le_add (hX_deg w) (hmp_deg w)))
            fun A α hsat ↦ by
              obtain ⟨h1, h2⟩ := hsat_tag 3 A α hsat
              have hb : α.ind 1 < tLen (α.ind 0) ∧ tag (α.ind 0) (α.ind 1) = 3 := ⟨h1, h2⟩
              simpa [π_fam, X_fam, π_mulPred, hb] using (htag3 _ _ h1 h2).2.1
          have hmul3 := lm_eval_mul hΔ3 1 (d - 1) X_fam π_mulPred hX_deg hmp_deg hf01_lc
          have hmp_eq_p1 := same_coeffs_f01 hΔ3 hH3 rfl rfl (d - 1) d π_mulPred
            (fun w ↦ π (w 0) (pred1 (w 0) (w 1))) hmp_deg (fun _ ↦ hπ_deg _ _)
            fun A α hsat ↦ by
              obtain ⟨h1, h2⟩ := hsat_tag 3 A α hsat
              have hb : α.ind 1 < tLen (α.ind 0) ∧ tag (α.ind 0) (α.ind 1) = 3 := ⟨h1, h2⟩
              simp [π_mulPred, hb]
          let xEval := polyFamilyEvalTerm 1 X_fam ![.fvar 0, .fvar 1]
          have hxEval_lc : xEval.IsLC := polyEvalTerm_isLCAt 1 _ _ hf01_lc
          exact tpc_eqRing_trans hsame3
            (tpc_eqRing_trans hmul3
              (tpc_eqRing_trans
                (tpc_congr_mul (tpc_eqRing_refl hΔ3 hxEval_lc)
                  (tpc_eqRing_trans hmp_eq_p1 (tpc_eqRing_trans (hp1_comp Δ3 hΔ3) hih1)))
                (tpc_mul_zero hΔ3 hxEval_lc)))
        · -- `¬ (1 ≤ d)` (`d = 0`): `tag = 3` is impossible in the standard model
          have habs_imp : TPCCtx R Δ3
              (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 3))).imp
                (.falsum R)) := by
            refine tpcCtx_of_pureIndex_valid hΔ3
              (show (((Formula.ltInd (R := R) (.fvar 1) tLen_m).and
                  (.eqInd tagTerm (.const 3))).imp (.falsum R)).IsLC from
                ⟨hH3.2.1, Formula.falsum_isLC R⟩)
              rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ _
            left; intro hsat
            obtain ⟨h1, h2⟩ := hsat_tag 3 A α hsat
            exact hd1 (htag3 _ _ h1 h2).2.2.1
          exact CtxNoRingQ.exfalso hAx
            (CtxNoRingQ.ofFOL hAx hΔ3 (.eqInd_refl IndTerm.zero_isLC))
            (CtxNoRingQ.mp hAx habs_imp hH3) hgoal_k_lc
      · -- Tag 4: `π(m, pred1) = π(m, k)^2` with `pred1 < k` and `deg ≤ d / 2`
        let Δ4 := (Formula.eqInd (R := R) tagTerm (.const 4)) :: Γs
        have hΔ4 : ∀ ψ ∈ Δ4, ψ.IsLC :=
          List.forall_mem_cons.mpr ⟨⟨htagTerm_lc, IndTerm.const_isLC 4⟩, hΓs⟩
        have hH4 : TPCCtx R Δ4
            ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 4))) :=
          CtxNoRingQ.and_intro hAx
            (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ4 hk_lt_tLen)
            (CtxNoRingQ.hyp hΔ4 List.mem_cons_self)
        have hp1_lt : TPCCtx R Δ4 (.ltInd pred1Term (.fvar 1)) := by
          have himp : TPCCtx R Δ4
              (((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 4))).imp
                (.ltInd pred1Term (.fvar 1))) := by
            refine tpcCtx_of_pureIndex_valid hΔ4
              ⟨hH4.2.1, Formula.ltInd_isLC (R := R) hp1_lc (s₂ := .fvar 1) trivial⟩
              rfl rfl fun A α ↦ ?_
            change (¬ SatisfiesAlgAt A α [] [] _) ∨ SatisfiesAlgAt A α [] [] _
            by_cases hsat : SatisfiesStd A α
                ((Formula.ltInd (.fvar 1) tLen_m).and (.eqInd tagTerm (.const 4)))
            · right
              obtain ⟨h1, h2⟩ := hsat_tag 4 A α hsat
              simp only [pred1Term, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
                IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
                satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
                Fin.val_one, one_ne_zero, ↓reduceIte]
              exact ite_eq_left (htag4 _ _ h1 h2).1
            · exact Or.inl hsat
          exact CtxNoRingQ.mp hAx himp hH4
        have hih1 := hih_at hΔ4 (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hp1_lc hp1_lt
        let π_rad : (Fin 2 → ℕ) → MvPolynomial ℕ R := fun w ↦
          if w 1 < tLen (w 0) ∧ tag (w 0) (w 1) = 4 then π (w 0) (w 1) else 0
        have hrad_deg : ∀ w, (π_rad w).totalDegree ≤ d / 2 := fun w ↦ by
          dsimp only [π_rad]; split_ifs with hw
          · exact (htag4 _ _ hw.1 hw.2).2.2
          · simp
        have hmul4 := lm_eval_mul hΔ4 (d / 2) (d / 2) π_rad π_rad hrad_deg hrad_deg hf01_lc
        have hsq_eq_p1 := same_coeffs_f01 hΔ4 hH4 rfl rfl (d / 2 + d / 2) d
          (fun w ↦ π_rad w * π_rad w) (fun w ↦ π (w 0) (pred1 (w 0) (w 1)))
          (fun w ↦ (totalDegree_mul _ _).trans (Nat.add_le_add (hrad_deg w) (hrad_deg w)))
          (fun _ ↦ hπ_deg _ _) fun A α hsat ↦ by
            obtain ⟨h1, h2⟩ := hsat_tag 4 A α hsat
            have hb : α.ind 1 < tLen (α.ind 0) ∧ tag (α.ind 0) (α.ind 1) = 4 := ⟨h1, h2⟩
            simpa [π_rad, hb, sq] using (htag4 _ _ h1 h2).2.1.symm
        let rEval := polyFamilyEvalTerm (d / 2) π_rad ![.fvar 0, .fvar 1]
        have hsq0 : TPCCtx R Δ4 (.eqRing (.mul rEval rEval) (.zero R)) :=
          tpc_eqRing_trans (tpc_eqRing_symm hmul4)
            (tpc_eqRing_trans hsq_eq_p1 (tpc_eqRing_trans (hp1_comp Δ4 hΔ4) hih1))
        have hr0 : TPCCtx R Δ4 (.eqRing rEval (.zero R)) := by
          have hdom := tpc_domain hsq0
          have heq0_lc : (Formula.eqRing rEval (.zero R)).IsLC :=
            ⟨polyEvalTerm_isLCAt (d / 2) _ _ hf01_lc, RingTerm.zero_isLC R⟩
          exact CtxNoRingQ.or_elim hAx hdom
            (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨heq0_lc, hΔ4⟩) List.mem_cons_self)
            (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨heq0_lc, hΔ4⟩) List.mem_cons_self)
        have hsame4 := same_coeffs_f01 hΔ4 hH4 rfl rfl d (d / 2) π_fam π_rad hπ_fam_deg hrad_deg
          fun A α hsat ↦ by
            obtain ⟨h1, h2⟩ := hsat_tag 4 A α hsat
            have hb : α.ind 1 < tLen (α.ind 0) ∧ tag (α.ind 0) (α.ind 1) = 4 := ⟨h1, h2⟩
            simp [π_fam, π_rad, hb]
        exact tpc_eqRing_trans hsame4 hr0
  -- Run induction up to `tLen_m`:
  have hind := CtxNoRingQ.ind_on 1 htLen_lc hindBody_lc hindBody_ind h1_Γ₀ h1_indBody hbase hstep
  rw [hop_indBody tLen_m htLen_lc] at hind
  have hle_tLen : TPCCtx R Γ₀ (.leInd R tLen_m tLen_m) := by
    refine tpcCtx_of_pureIndex_valid hΓ₀ (Formula.leInd_isLC (R := R) htLen_lc htLen_lc)
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte]
    exact ite_eq_left (Nat.lt_succ_self _)
  have hall_tLen := CtxNoRingQ.mp hAx hind hle_tLen
  -- Instantiate at `rGoalTerm := rGoal(0) < tLen(0)`:
  let rGoalTerm : IndTerm := .app 1 (fun u ↦ rGoal (u 0)) (fun _ ↦ .fvar 0)
  have hrGoal_lc : rGoalTerm.IsLC := fun _ ↦ trivial
  have hpi_tLen_lc :
      ((Formula.ltInd (R := R) (.bvar 0) tLen_m).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).IsLCAt 1 0 := by
    simpa [IndTerm.bvarLift_of_isLC htLen_lc 0] using hpi_inner_lc (di := 0) htLen_lc
  have hel_goal := CtxNoRingQ.forallInd_elim hAx 0 hrGoal_lc hpi_tLen_lc hall_tLen
  have hop_goal : ((Formula.ltInd (R := R) (.bvar 0) tLen_m).imp
      (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, .bvar 0]) (.zero R))).openInd 0 rGoalTerm =
      (Formula.ltInd rGoalTerm tLen_m).imp
        (.eqRing (polyFamilyEvalTerm d π_fam ![.fvar 0, rGoalTerm]) (.zero R)) := by
    change ((Formula.ltInd (R := R) (.bvar 0) tLen_m).openInd 0 rGoalTerm).imp _ = _
    rw [openInd_ltInd_bvar0 htLen_lc]
    dsimp only [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
      Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing]
    rw [polyFamilyEvalTerm_openInd d 0 _ _ hrGoal_lc,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl rGoalTerm]
    congr 2; congr 1; funext q; fin_cases q <;> simp [IndTerm.openInd_fvar,
      IndTerm.openInd_bvar]
  rw [hop_goal] at hel_goal
  have hrGoal_lt_ctx : TPCCtx R Γ₀ (.ltInd rGoalTerm tLen_m) := by
    refine tpcCtx_of_pureIndex_valid hΓ₀ (Formula.ltInd_isLC (R := R) hrGoal_lc htLen_lc)
      rfl rfl fun _ α ↦ ?_
    simp only [rGoalTerm, tLen_m, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
      ↓reduceIte]
    exact ite_eq_left (hrGoal_lt (α.ind 0))
  have hgoal_zero := CtxNoRingQ.mp hAx hel_goal hrGoal_lt_ctx
  -- On the other hand, `π m (rGoal m) = 1 = C 1`, so `π_fam ![.fvar 0, rGoalTerm][X]_d = 1`:
  have hcomp_goal : TPCCtx R Γ₀
      (.eqRing (polyFamilyEvalTerm d (fun u : Fin 1 → ℕ ↦ π (u 0) (rGoal (u 0)))
          (fun _ ↦ .fvar 0))
        (polyFamilyEvalTerm d π_fam ![.fvar 0, rGoalTerm])) :=
    polyFamilyEvalTerm_comp_args hΓ₀ d π_fam ![fun u ↦ u 0, fun u ↦ rGoal (u 0)]
      (fun _ ↦ trivial) (fun q ↦ by
        fin_cases q
        · trivial
        · exact hrGoal_lc)
      fun α_ind q ↦ by
        fin_cases q
        · rfl
        · simp [rGoalTerm, evalIndTermAt_fvar, evalIndTermAt_app]
  have hfun_eq : (fun u : Fin 1 → ℕ ↦ π (u 0) (rGoal (u 0))) =
      fun _ : Fin 1 → ℕ ↦ MvPolynomial.C (1 : R) := by
    funext u; simp [hrGoal_eq (u 0)]
  have hone_eval : TPCCtx R Γ₀
      (.eqRing (polyFamilyEvalTerm d (fun _ : Fin 1 → ℕ ↦ MvPolynomial.C (1 : R))
          (fun _ ↦ .fvar 0))
        (.one R)) :=
    tpc_eqRing_trans (constPoly_eval_eq hΓ₀ d (fun _ : Fin 1 → ℕ ↦ (1 : R)) (fun _ ↦ trivial))
      (tpcCtx_of_pureIndex_valid hΓ₀ ⟨fun _ ↦ trivial, RingTerm.one_isLC R⟩ rfl rfl fun _ _ ↦ rfl)
  rw [hfun_eq] at hcomp_goal
  have hone_eq_zero : TPCCtx R Γ₀ (.eqRing (.one R) (.zero R)) :=
    tpc_eqRing_trans (tpc_eqRing_symm hone_eval) (tpc_eqRing_trans hcomp_goal hgoal_zero)
  have hone_ne_zero : TPCCtx R Γ₀ ((Formula.eqRing (.one R) (.zero R)).not) := by
    refine tpcCtx_of_pureIndex_valid hΓ₀ ⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩
      rfl rfl fun _ _ ↦ ?_
    simp [RingTerm.one_eq_const, RingTerm.zero_eq_const, RingTerm.const_eq_app,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, evalAlgRingAt_app, one_ne_zero]
  exact CtxNoRingQ.exfalso hAx hone_eq_zero hone_ne_zero (Formula.falsum_isLC R)

/-- **Theorem `the:prop_soundness_PCrad`** lifted to full `TPCProvable R`
(`BA-SoS-full-version.tex:2882-2896`). -/
theorem the_prop_soundness_PCrad_tpc (v_m v_i d : ℕ) (s : ℕ → ℕ)
    (S_seq : ℕ → ℕ → MvPolynomial ℕ R)
    (hdeg : ∀ m i, i ≤ s m → (S_seq m i).totalDegree ≤ d)
    (href : ∀ m, PCRadRefutable { p | ∃ i ≤ s m, p = S_seq m i } d) :
    TPCProvable R
      (.forallInd v_m
        (.existsInd v_i
          ((Formula.leInd R (.bvar 0) (.app 1 (fun u ↦ s (u 0)) (fun _ ↦ .bvar 1))).and
            ((Formula.eqRing
              (polyFamilyEvalTerm d (fun w ↦ S_seq (w 0) (w 1)) ![.bvar 1, .bvar 0])
              (.zero R)).not)))) :=
  (the_prop_soundness_PCrad v_m v_i d s S_seq hdeg href).toTPCProvable

/-- Explicit refutation-sequence presentation of **Theorem `the:prop_soundness_PCrad`**
(`BA-SoS-full-version.tex:2882-2896`). -/
theorem the_prop_soundness_PCrad_seq (v_m v_i d : ℕ) (s : ℕ → ℕ)
    (S_seq : ℕ → ℕ → MvPolynomial ℕ R)
    (π_ls : ℕ → List (MvPolynomial ℕ R))
    (hdeg : ∀ m i, i ≤ s m → (S_seq m i).totalDegree ≤ d)
    (hprf : ∀ m, PCRadProof { p | ∃ i ≤ s m, p = S_seq m i } (π_ls m))
    (hone : ∀ m, (1 : MvPolynomial ℕ R) ∈ π_ls m)
    (hπ_deg : ∀ m, proofDegree (π_ls m) ≤ d) :
    TPCProvable R
      (.forallInd v_m
        (.existsInd v_i
          ((Formula.leInd R (.bvar 0) (.app 1 (fun u ↦ s (u 0)) (fun _ ↦ .bvar 1))).and
            ((Formula.eqRing
              (polyFamilyEvalTerm d (fun w ↦ S_seq (w 0) (w 1)) ![.bvar 1, .bvar 0])
              (.zero R)).not)))) :=
  the_prop_soundness_PCrad_tpc v_m v_i d s S_seq hdeg fun m ↦ ⟨π_ls m, hprf m, hone m, hπ_deg m⟩

end PropSoundnessPCRad

end Papers.arxiv_2105_07531
