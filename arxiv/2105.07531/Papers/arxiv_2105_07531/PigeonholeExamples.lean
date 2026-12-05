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

public import Papers.arxiv_2105_07531.GraphBijectivePigeonhole

/-!
# Functional Pigeonhole Principle in $\mathsf{TSoS}$ (§4.2)

This module formalizes Subsection 4.2 (`sec:tsos_fphp`, `BA-SoS-full-version.tex:1630-1743`) of
*First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part,
Neil Thapen, and Iddo Tzameret:
* `fPHP`: first-order functional pigeonhole principle $\mathrm{fPHP}(\theta, m, n)$ (`1635-1642`);
* `php_sos_counting_ctx`, `php_sos_counting_provable`, `php_sos_counting_tpc`:
  **Lemma `lem:PHP_SOS_counting`** (`1646-1664`);
* `fPHP_refute_tsos`: **Proposition `pro:fPHP_TSOS`** (`1680-1710`);
* `fPHPGraph`, `graph_fPHP_refute_tsos`: $\Phi_=^{\mathbb{R}}$ functional graph PHP
  $\mathrm{fPHP}_G(n)$ and **Proposition `pro:graph_fPHP_TSOS`** (`1713-1736`);
* `cor_graph_fPHP_forall_tsos`, `cor_graph_fPHP_sosBool`: **Corollary** (`1738-1743`);
* `fPHPGraphLiteralItems123` and `not_tsosProvable_not_fPHPGraphLiteralItems123`: sharp
  counterexample on $K_{3, 2}$ showing that replacing item 4 (hole injectivity) with item 3
  (hole surjectivity) at `BA-SoS-full-version.tex:1719-1720` admits a satisfying Boolean
  surjection when $m > n$.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.fPHP`: first-order functional pigeonhole principle.
* `Papers.arxiv_2105_07531.fPHPGraph`: bounded-degree functional graph PHP in
  $\Phi_=^{\mathbb{R}}$.

## Main results

* `Papers.arxiv_2105_07531.php_sos_counting_tpc`: Lemma `lem:PHP_SOS_counting`.
* `Papers.arxiv_2105_07531.fPHP_refute_tsos`: Proposition `pro:fPHP_TSOS`.
* `Papers.arxiv_2105_07531.graph_fPHP_refute_tsos`,
  `Papers.arxiv_2105_07531.cor_graph_fPHP_sosBool`: Proposition `pro:graph_fPHP_TSOS` and
  constant-degree $\mathsf{SoS + Bool}$ corollary.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. Unary Bound-Variable Shifting & Lemma `lem:PHP_SOS_counting` (`1646-1664`) -/

/-- Shift bound index `k` to `k + 1` in an `IndTerm` (to place a unary term under the outer of 2
nested binders). -/
@[expose] def IndTerm.shiftBVar0 (k : ℕ) : IndTerm → IndTerm
  | .fvar x => .fvar x
  | .bvar r => if r = k then .bvar (k + 1) else .bvar r
  | .app a f args => .app a f fun j ↦ (args j).shiftBVar0 k

/-- Shift bound index `0` to `1` at binder depth `k` in a unary `RingTerm R`. -/
@[expose] def RingTerm.shiftBVar0 {R : Type*} (k : ℕ) : RingTerm R → RingTerm R
  | .fvar y => .fvar y
  | .bvar r => .bvar r
  | .oracle s => .oracle (s.shiftBVar0 k)
  | .app a f args => .app a f fun j ↦ (args j).shiftBVar0 k
  | .add t₁ t₂ => .add (t₁.shiftBVar0 k) (t₂.shiftBVar0 k)
  | .neg t => .neg (t.shiftBVar0 k)
  | .mul t₁ t₂ => .mul (t₁.shiftBVar0 k) (t₂.shiftBVar0 k)
  | .bigSum v bd body => .bigSum v (bd.shiftBVar0 k) (body.shiftBVar0 (k + 1))

theorem RingTerm.shiftBVar0_isLCAt2 {R : Type*} {t : RingTerm R} (ht : t.IsLCAt 1 0) :
    (t.shiftBVar0 0).IsLCAt 2 0 := by
  have hs : ∀ (w : IndTerm) (k : ℕ), w.IsLCAt (k + 1) → (w.shiftBVar0 k).IsLCAt (k + 2) := by
    intro w; induction w with
    | fvar _ => intro _ _; trivial
    | bvar r =>
      intro k hr; dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar,
        IndTerm.isLCAt_app] at hr; dsimp only [IndTerm.shiftBVar0]
      split_ifs <;> dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar,
        IndTerm.isLCAt_app] <;> omega
    | app _ _ _ ih => intro k hw j; exact ih j k (hw j)
  have hgo : ∀ (w : RingTerm R) (k : ℕ), w.IsLCAt (k + 1) 0 →
      (w.shiftBVar0 k).IsLCAt (k + 2) 0 := by
    intro w; induction w with
    | fvar _ => intro _ _; trivial
    | bvar r => intro _ hr; exact False.elim (Nat.not_lt_zero r hr)
    | oracle s => intro k hw; exact hs s k hw
    | app _ _ args => intro k hw j; exact hs (args j) k (hw j)
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => intro k hw; exact ⟨ih₁ k hw.1, ih₂ k hw.2⟩
    | neg _ ih => intro k hw; exact ih k hw
    | bigSum _ bd _ ih =>
      intro k hw
      have hw2 : _ := hw.2
      rw [show k + 1 + 1 = (k + 1) + 1 by omega] at hw2
      have hrec := ih (k + 1) hw2
      rw [show (k + 1) + 2 = k + 2 + 1 by omega] at hrec
      exact ⟨hs bd k hw.1, hrec⟩
  exact hgo t 0 ht

theorem RingTerm.shiftBVar0_openInd2 {R : Type*} {t : RingTerm R} (ht : t.IsLCAt 1 0)
    {u₀ u₁ : IndTerm} (hu₁ : u₁.IsLC) :
    ((t.shiftBVar0 0).openInd 1 u₁).openInd 0 u₀ = t.openInd 0 u₁ := by
  have hs : ∀ (w : IndTerm) (k : ℕ), w.IsLCAt (k + 1) →
      ((w.shiftBVar0 k).openInd (k + 1) u₁).openInd k u₀ = w.openInd k u₁ := by
    intro w; induction w with
    | fvar _ => intro _ _; rfl
    | bvar r =>
      intro k hr; dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] at hr
      by_cases hk : r = k
      · subst hk; simp [IndTerm.shiftBVar0, IndTerm.openInd_bvar,
        IndTerm.openInd_of_isLC hu₁ r u₀]
      · have hne1 : r ≠ k + 1 := by omega
        simp [IndTerm.shiftBVar0, IndTerm.openInd_bvar, hk, hne1]
    | app _ _ _ ih => intro k hw; simp [IndTerm.shiftBVar0, IndTerm.openInd_app,
      fun j ↦ ih j k (hw j)]
  have hgo : ∀ (w : RingTerm R) (k : ℕ), w.IsLCAt (k + 1) 0 →
      ((w.shiftBVar0 k).openInd (k + 1) u₁).openInd k u₀ = w.openInd k u₁ := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _ _; rfl
    | oracle s => intro k hw; simp [RingTerm.shiftBVar0, RingTerm.openInd_oracle, hs s k hw]
    | app _ _ args =>
      intro k hw; simp [RingTerm.shiftBVar0, RingTerm.openInd_app,
        fun j ↦ hs (args j) k (hw j)]
    | add _ _ ih₁ ih₂ =>
      intro k hw; simp [RingTerm.shiftBVar0, RingTerm.openInd_add, ih₁ k hw.1, ih₂ k hw.2]
    | neg _ ih => intro k hw; simp [RingTerm.shiftBVar0, RingTerm.openInd_neg, ih k hw]
    | mul _ _ ih₁ ih₂ =>
      intro k hw; simp [RingTerm.shiftBVar0, RingTerm.openInd_mul, ih₁ k hw.1, ih₂ k hw.2]
    | bigSum _ bd _ ih =>
      intro k hw
      have hw2 : _ := hw.2
      rw [show k + 1 + 1 = (k + 1) + 1 by omega] at hw2
      simp [RingTerm.shiftBVar0, RingTerm.openInd_bigSum, hs bd k hw.1, ih (k + 1) hw2]
  exact hgo t 0 ht

section CountingAndDelta

variable {R : Type*} [CommRing R]

/-- Context-rule form of **Lemma `lem:PHP_SOS_counting`** (`BA-SoS-full-version.tex:1646-1664`):
over any commutative ring `R`, if $t(i)^2 = t(i)$ for all $i < n$ and $t(i) t(j) = 0$ for distinct
$i, j < n$, then $\sum_{i < n} t(i) = 1 - (\sum_{i < n} t(i) - 1)^2$ in `TPCCtx R`. -/
theorem php_sos_counting_ctx (v : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} {t : RingTerm R} (hn : n.IsLC) (ht : t.IsLCAt 1 0)
    (hidem : ∀ i : ℕ,
      TPCCtx R ((Formula.ltInd (.fvar i) n) :: Γ)
        (.eqRing (.sq (t.openInd 0 (.fvar i))) (t.openInd 0 (.fvar i))))
    (horth : ∀ i j : ℕ,
      TPCCtx R ((Formula.not (.eqInd (.fvar i) (.fvar j))) ::
        (Formula.ltInd (.fvar i) n) :: (Formula.ltInd (.fvar j) n) :: Γ)
        (.eqRing (.mul (t.openInd 0 (.fvar i)) (t.openInd 0 (.fvar j))) (.zero R))) :
    TPCCtx R Γ (.eqRing (.bigSum v n t) (.sub (.one R) (.sq (.sub (.bigSum v n t) (.one R))))) := by
  let S : RingTerm R := .bigSum v n t
  have hS : S.IsLC := ⟨hn, ht⟩
  have hS1 : S.IsLCAt 1 0 := RingTerm.isLCAt_mono hS (Nat.zero_le 1) le_rfl
  refine tpc_eq_one_sub_sq_sub_one_of_sq_eq ?_
  have hleft := bigSum_mul_left_provable v hΓ hn hS ht
  refine tpc_eqRing_trans hleft ?_
  refine bigSum_congr_of_fresh v v hΓ hn ⟨hS1, ht⟩ ht ∅ fun j _ ↦ ?_
  simp only [RingTerm.openInd_mul, RingTerm.openInd_of_isLCAt hS le_rfl (.fvar j)]
  let tj := t.openInd 0 (.fvar j)
  have htj : tj.IsLC := RingTerm.openInd_isLCAt ht (u := .fvar j) trivial
  have htj1 : tj.IsLCAt 1 0 := RingTerm.isLCAt_mono htj (Nat.zero_le 1) le_rfl
  let Γj := (Formula.ltInd (.fvar j) n) :: Γ
  have hΓj : ∀ ψ ∈ Γj, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩
  have hdist := bigSum_mul_right_provable v hΓj hn ht htj
  have hsingle : TPCCtx R Γj (.eqRing (.bigSum v n (.mul t tj)) (.mul tj tj)) := by
    have h := bigSum_single_eq_ctx v (m := .fvar j) (n := n) (t := .mul t tj)
      trivial hn ⟨ht, htj1⟩ (CtxNoRingQ.hyp hΓj List.mem_cons_self) fun i _ ↦ by
        simp only [RingTerm.openInd_mul, RingTerm.openInd_of_isLCAt htj le_rfl (.fvar i)]
        exact horth i j
    simpa only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
      RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
      RingTerm.openInd_bigSum, RingTerm.openInd_of_isLCAt htj le_rfl (.fvar j)] using h
  exact tpc_eqRing_trans hdist (tpc_eqRing_trans hsingle (hidem j))

/-- **Lemma `lem:PHP_SOS_counting`** (`BA-SoS-full-version.tex:1646-1664`, in
`TPCNoRingQProvable`): over any commutative ring `R`,
$\mathsf{TPC}_{\mathcal{R}} \vdash (\forall i < n,\, t(i)^2 = t(i)) \land
(\forall i < n,\, \forall j < n,\, i \neq j \to t(i) t(j) = 0) \to
\sum_{i < n} t(i) = 1 - (\sum_{i < n} t(i) - 1)^2$. -/
theorem php_sos_counting_provable (v : ℕ) {n : IndTerm} {t : RingTerm R}
    (hn : n.IsLC) (ht : t.IsLCAt 1 0) :
    TPCNoRingQProvable R
      (((Formula.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp (.eqRing t.sq t))).and
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
            (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
              (.eqRing (.mul (t.shiftBVar0 0) t) (.zero R)))))))).imp
        (.eqRing (.bigSum v n t) (.sub (.one R) (.sq (.sub (.bigSum v n t) (.one R)))))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hts : (t.shiftBVar0 0).IsLCAt 2 0 := t.shiftBVar0_isLCAt2 ht
  have ht2 : t.IsLCAt 2 0 := RingTerm.isLCAt_mono ht (Nat.le_succ 1) le_rfl
  let idemF : Formula R := .forallInd 0 ((Formula.ltInd (.bvar 0) n).imp (.eqRing t.sq t))
  let orthF : Formula R :=
    .forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
        (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
          (.eqRing (.mul (t.shiftBVar0 0) t) (.zero R))))))
  have hidem_lc : idemF.IsLC :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩, ⟨⟨ht, ht⟩, ht⟩⟩
  have horth_lc : orthF.IsLC :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hn 2),
          IndTerm.const_isLCAt 1 2⟩,
        ⟨⟨(bvar_isLCAt (by decide)), (bvar_isLCAt (by decide))⟩,
          ⟨⟨hts, ht2⟩, RingTerm.const_isLCAt 0 2 0⟩⟩⟩⟩
  refine CtxNoRingQ.toFOL (CtxNoRingQ.imp_intro ?_)
  let Γ := [idemF.and orthF]
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := List.forall_mem_singleton.mpr ⟨hidem_lc, horth_lc⟩
  have hH : TPCCtx R Γ (idemF.and orthF) := CtxNoRingQ.hyp hΓ List.mem_cons_self
  have hI := CtxNoRingQ.and_left hAx hH
  have hO := CtxNoRingQ.and_right hAx hH
  refine php_sos_counting_ctx v hΓ hn ht (fun i ↦ ?_) (fun i j ↦ ?_)
  · let Γi := (Formula.ltInd (.fvar i) n) :: Γ
    have hΓi : ∀ ψ ∈ Γi, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar i) trivial hn, hΓ⟩
    have hel := CtxNoRingQ.forallInd_elim hAx 0 (s := .fvar i) trivial hidem_lc
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓi hI)
    have hop : (((Formula.ltInd (.bvar 0) n).imp (.eqRing t.sq t)).openInd 0 (.fvar i)) =
        (Formula.ltInd (.fvar i) n).imp
          (.eqRing (.sq (t.openInd 0 (.fvar i))) (t.openInd 0 (.fvar i))) := by
      change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar i)).imp _ = _
      rw [openInd_ltInd_bvar0 hn]; rfl
    rw [hop] at hel
    exact CtxNoRingQ.mp hAx hel (CtxNoRingQ.hyp hΓi List.mem_cons_self)
  · let Γij := (Formula.not (.eqInd (.fvar i) (.fvar j))) ::
      (Formula.ltInd (.fvar i) n) :: (Formula.ltInd (.fvar j) n) :: Γ
    have hΓij : ∀ ψ ∈ Γij, ψ.IsLC :=
      List.forall_mem_cons.mpr
        ⟨(show (Formula.eqInd (R := R) (.fvar i) (.fvar j)).IsLC from ⟨trivial, trivial⟩),
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar i) trivial hn,
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩⟩⟩
    have ha0 := CtxNoRingQ.forallInd_elim hAx 0 (s := .fvar i) trivial horth_lc
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))) hΓij hO)
    have ha : TPCCtx R Γij
        ((Formula.ltInd (.fvar i) n).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
            (((Formula.eqInd (.fvar i) (.bvar 0)).not).imp
              (.eqRing (.mul ((t.shiftBVar0 0).openInd 1 (.fvar i)) (t.openInd 1 (.fvar i)))
                (.zero R)))))) :=
      ha0.cast_concl (by
        change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar i)).imp
          (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) n).openInd 1 (.fvar i)).imp _)) = _
        rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hn]
        simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
          Formula.openInd_not, Formula.openInd_or, RingTerm.openInd_mul,
          Formula.imp_eq_not_or,
          RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar i)])
    have hb := CtxNoRingQ.mp hAx ha
      (CtxNoRingQ.hyp hΓij (List.mem_cons_of_mem _ List.mem_cons_self))
    have hc0 := CtxNoRingQ.forallInd_elim hAx 0 (s := .fvar j) trivial hb.2.1 hb
    have hc : TPCCtx R Γij
        ((Formula.ltInd (.fvar j) n).imp
          (((Formula.eqInd (.fvar i) (.fvar j)).not).imp
            (.eqRing (.mul (t.openInd 0 (.fvar i)) (t.openInd 0 (.fvar j))) (.zero R)))) :=
      hc0.cast_concl (by
        change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar j)).imp _ = _
        rw [openInd_ltInd_at 0 hn]
        simp only [IndTerm.openInd_fvar, IndTerm.openInd_bvar, ↓reduceIte,
          Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
          Formula.openInd_or, RingTerm.openInd_mul, Formula.imp_eq_not_or,
          RingTerm.openInd_of_isLCAt ht le_rfl (.fvar i),
          RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar j),
          t.shiftBVar0_openInd2 ht (u₀ := .fvar j) (u₁ := .fvar i) trivial])
    exact CtxNoRingQ.mp hAx
      (CtxNoRingQ.mp hAx hc
        (CtxNoRingQ.hyp hΓij (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (CtxNoRingQ.hyp hΓij List.mem_cons_self)

/-- **Lemma `lem:PHP_SOS_counting`** (`BA-SoS-full-version.tex:1646-1664`, in `TPCProvable R`). -/
theorem php_sos_counting_tpc (v : ℕ) {n : IndTerm} {t : RingTerm R}
    (hn : n.IsLC) (ht : t.IsLCAt 1 0) :
    TPCProvable R
      (((Formula.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp (.eqRing t.sq t))).and
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
            (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
              (.eqRing (.mul (t.shiftBVar0 0) t) (.zero R)))))))).imp
        (.eqRing (.bigSum v n t) (.sub (.one R) (.sq (.sub (.bigSum v n t) (.one R)))))) :=
  (php_sos_counting_provable v hn ht).toTPCProvable

/-- Truncated sum helper: when $n \le m$, $\sum_{r < m} \delta_{<}(n, r) \cdot f(r) =
\sum_{r < n} f(r)$ in `TPCCtx R`. -/
theorem bigSum_deltaLt_of_le (v : ℕ) {Γ : List (Formula R)}
    {n m : IndTerm} {f : RingTerm R}
    (hn : n.IsLC) (hm : m.IsLC) (hf : f.IsLCAt 1 0)
    (hle : TPCCtx R Γ (.leInd R n m)) :
    TPCCtx R Γ (.eqRing (.bigSum v m (.mul (deltaLtTerm R n (.bvar 0)) f)) (.bigSum v n f)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hle.1
  let g : RingTerm R := .mul (deltaLtTerm R n (.bvar 0)) f
  have hg : g.IsLCAt 1 0 :=
    ⟨deltaLtTerm_isLCAt (IndTerm.isLCAt_of_isLC hn 1) Nat.zero_lt_one, hf⟩
  have hg2 : g.IsLCAt 2 0 := RingTerm.isLCAt_mono hg (Nat.le_succ 1) le_rfl
  have hop_del : ∀ u : IndTerm, (deltaLtTerm R n (.bvar 0)).openInd 0 u = deltaLtTerm R n u := by
    intro u; dsimp only [deltaLtTerm_eq_app, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
      RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg,
      RingTerm.openInd_mul, RingTerm.openInd_bigSum]; congr 1; funext r
    by_cases hr0 : r.val = 0
    · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
    · simp [hr0, IndTerm.openInd_bvar]
  have hop_le : ∀ u : IndTerm, (Formula.leInd R n (.bvar 0)).openInd 0 u = .leInd R n u := by
    intro u
    simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd, IndTerm.openInd_app]
    congr 1
    · congr 1; funext r; by_cases hr0 : r.val = 0
      · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
      · simp only [hr0, ↓reduceIte, IndTerm.openInd_app]
        congr 1; funext q; by_cases hq0 : q.val = 0
        · simp [hq0, IndTerm.openInd_bvar]
        · simp only [hq0, ↓reduceIte, IndTerm.openInd_app]
          congr 1; funext x; exact Fin.elim0 x
    · congr 1; funext x; exact Fin.elim0 x
  let extra := n.freeIndVars ∪ m.freeIndVars ∪ f.freeIndVars
  let k := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hk_ex, hk_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := extra)
  have hk_n : k ∉ n.freeIndVars :=
    fun hm' ↦ hk_ex (Finset.mem_union_left _ (Finset.mem_union_left _ hm'))
  have hk_f : k ∉ f.freeIndVars := fun hm' ↦ hk_ex (Finset.mem_union_right _ hm')
  let body : Formula R :=
    (Formula.leInd R n (.bvar 0)).imp (.eqRing (.bigSum v (.bvar 0) g) (.bigSum v n f))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ (IndTerm.isLCAt_of_isLC hn 1)
        (IndTerm.succ_isLCAt Nat.zero_lt_one), IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨Nat.zero_lt_one, hg2⟩, RingTerm.isLCAt_mono ⟨hn, hf⟩ (Nat.zero_le 1) le_rfl⟩⟩
  have hb_ind : body.IsIndPC := .or (.pure rfl) (.eqRing _ _)
  have hk_b : k ∉ body.freeIndVars := by
    intro hm'
    simp only [body, Formula.imp_eq_not_or, freeIndVars_leInd, g, deltaLtTerm_eq_app,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      RingTerm.freeIndVars_app, RingTerm.freeIndVars_mul, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, Finset.empty_union, Finset.union_empty, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hm'
    rcases hm' with hn' | ((⟨r, hr⟩ | hf') | (hn' | hf'))
    · exact hk_n hn'
    · by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte] at hr; exact hk_n hr
      · simp [hr0, IndTerm.freeIndVars_bvar] at hr
    · exact hk_f hf'
    · exact hk_n hn'
    · exact hk_f hf'
  have hop_body : ∀ u : IndTerm, body.openInd 0 u =
      (Formula.leInd R n u).imp (.eqRing (.bigSum v u g) (.bigSum v n f)) := by
    intro u
    change ((Formula.leInd R n (.bvar 0)).openInd 0 u).imp
      (Formula.eqRing (.bigSum v ((IndTerm.bvar 0).openInd 0 u) (g.openInd 1 u))
        ((RingTerm.bigSum v n f).openInd 0 u)) = _
    rw [hop_le u, RingTerm.openInd_of_isLCAt hg le_rfl u,
      RingTerm.openInd_of_isLCAt (show (RingTerm.bigSum v n f).IsLC from ⟨hn, hf⟩) le_rfl u]
    simp [IndTerm.openInd_bvar]
  have hbase : TPCCtx R Γ (body.openInd 0 .zero) := by
    rw [hop_body .zero]
    refine CtxNoRingQ.imp_intro ?_
    let Γ₀ := (Formula.leInd R n .zero) :: Γ
    have hΓ₀ : ∀ ψ ∈ Γ₀, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.leInd_isLC (R := R) hn IndTerm.zero_isLC, hΓ⟩
    have h0n : TPCCtx R Γ₀ (.eqInd .zero n) := by
      have hpure : TPCCtx R Γ₀ ((Formula.leInd R n .zero).imp (.eqInd .zero n)) := by
        refine tpcCtx_of_pureIndex_valid hΓ₀
          ⟨Formula.leInd_isLC (R := R) hn IndTerm.zero_isLC, ⟨IndTerm.zero_isLC, hn⟩⟩
          rfl rfl fun _ α ↦ ?_
        simp only [Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
          IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
          IndTerm.binApp_eq_app, IndTerm.zero_eq_const, IndTerm.one_eq_const,
          IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_not, satisfiesAlgAt_or, evalIndTermAt_app,
          Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, zero_add]
        by_cases hlt : evalIndTermAt α.ind [] n < 1
        · right; omega
        · left; simp [hlt]
      exact CtxNoRingQ.mp hAx hpure (CtxNoRingQ.hyp hΓ₀ List.mem_cons_self)
    have hc_bd := CtxNoRingQ.mp hAx
      (CtxNoRingQ.ofFOL hAx hΓ₀ (.congr_bigSum_bound v IndTerm.zero_isLC hn hf)) h0n
    exact tpc_eqRing_trans (tpc_basic hΓ₀ (.bigSum_zero v hg))
      (tpc_eqRing_trans (tpc_eqRing_symm (tpc_basic hΓ₀ (.bigSum_zero v hf))) hc_bd)
  have hstep : TPCCtx R ((body.openInd 0 (.fvar k)) :: Γ)
      (body.openInd 0 (.succ (.fvar k))) := by
    rw [hop_body (.fvar k), hop_body (.succ (.fvar k))]
    let ihF := (Formula.leInd R n (.fvar k)).imp (.eqRing (.bigSum v (.fvar k) g) (.bigSum v n f))
    have hihF : ihF.IsLC :=
      ⟨Formula.leInd_isLC (R := R) hn (s₂ := .fvar k) trivial, ⟨⟨trivial, hg⟩, ⟨hn, hf⟩⟩⟩
    let hypLe := Formula.leInd R n (.succ (.fvar k))
    have hhypLe : hypLe.IsLC :=
      Formula.leInd_isLC (R := R) hn (IndTerm.succ_isLC (s := .fvar k) trivial)
    let Γs := hypLe :: ihF :: Γ
    have hΓs : ∀ ψ ∈ Γs, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨hhypLe, List.forall_mem_cons.mpr ⟨hihF, hΓ⟩⟩
    refine CtxNoRingQ.imp_intro ?_
    have hsplit_imp : TPCCtx R Γs
        (hypLe.imp ((Formula.eqInd (.succ (.fvar k)) n).or (.leInd R n (.fvar k)))) := by
      refine tpcCtx_of_pureIndex_valid hΓs
        ⟨hhypLe, ⟨⟨IndTerm.succ_isLC (s := .fvar k) trivial, hn⟩,
          Formula.leInd_isLC (R := R) hn (s₂ := .fvar k) trivial⟩⟩
        rfl rfl fun A α ↦ ?_
      change ¬ SatisfiesStd A α hypLe ∨
        (SatisfiesStd A α (.eqInd (.succ (.fvar k)) n) ∨
          SatisfiesStd A α (.leInd R n (.fvar k)))
      simp only [hypLe, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
        evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte]
      by_cases hlt : evalIndTermAt α.ind [] n < α.ind k + 1 + 1
      · by_cases heq : α.ind k + 1 = evalIndTermAt α.ind [] n
        · right; left; exact heq
        · right; right; have hlt' : evalIndTermAt α.ind [] n < α.ind k + 1 := by omega
          exact ite_eq_left hlt'
      · left; rw [ite_eq_right hlt]; exact Nat.zero_ne_one
    have hsplit := CtxNoRingQ.mp hAx hsplit_imp (CtxNoRingQ.hyp hΓs List.mem_cons_self)
    refine CtxNoRingQ.or_elim hAx hsplit ?_ ?_
    · -- Branch `k + 1 = n`:
      let eqF : Formula R := .eqInd (.succ (.fvar k)) n
      have hΓeq := List.forall_mem_cons.mpr
        ⟨(show eqF.IsLC from ⟨IndTerm.succ_isLC (s := .fvar k) trivial, hn⟩), hΓs⟩
      have heq_kn : TPCCtx R (eqF :: Γs) eqF := CtxNoRingQ.hyp hΓeq List.mem_cons_self
      have hcongr : TPCCtx R (eqF :: Γs)
          (.eqRing (.bigSum v (.succ (.fvar k)) g) (.bigSum v (.succ (.fvar k)) f)) := by
        refine bigSum_congr_of_fresh v v hΓeq (IndTerm.succ_isLC (s := .fvar k) trivial) hg hf ∅
          fun r _ ↦ ?_
        let Γr := (Formula.ltInd (.fvar r) (.succ (.fvar k))) :: eqF :: Γs
        have hΓr := List.forall_mem_cons.mpr
          ⟨Formula.ltInd_isLC (s₁ := .fvar r) trivial (IndTerm.succ_isLC (s := .fvar k) trivial),
            hΓeq⟩
        change TPCCtx R Γr
          (.eqRing (.mul ((deltaLtTerm R n (.bvar 0)).openInd 0 (.fvar r)) (f.openInd 0 (.fvar r)))
            (f.openInd 0 (.fvar r)))
        rw [hop_del (.fvar r)]
        have hfr : (f.openInd 0 (.fvar r)).IsLC := RingTerm.openInd_isLCAt hf (u := .fvar r) trivial
        have hd1_imp : TPCCtx R Γr
            (((Formula.ltInd (.fvar r) (.succ (.fvar k))).and eqF).imp
              (.eqRing (deltaLtTerm R n (.fvar r)) (.one R))) := by
          refine tpcCtx_of_pureIndex_valid hΓr
            ⟨⟨Formula.ltInd_isLC (s₁ := .fvar r) trivial
                (IndTerm.succ_isLC (s := .fvar k) trivial),
              ⟨IndTerm.succ_isLC (s := .fvar k) trivial, hn⟩⟩,
              ⟨deltaLtTerm_isLCAt hn (by trivial), RingTerm.one_isLC R⟩⟩ rfl rfl fun A α ↦ ?_
          change ¬ (SatisfiesStd A α (.ltInd (.fvar r) (.succ (.fvar k))) ∧
            SatisfiesStd A α eqF) ∨
            SatisfiesStd A α (.eqRing (deltaLtTerm R n (.fvar r)) (.one R))
          simp only [eqF, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
            IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
            IndTerm.one_eq_const, IndTerm.const_eq_app, deltaLtTerm_eq_app,
            RingTerm.one_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
            satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
            evalAlgRingAt_app, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
            Fin.val_one, one_ne_zero, ↓reduceIte]
          by_cases h1 : α.ind r < α.ind k + 1 ∧ α.ind k + 1 = evalIndTermAt α.ind [] n
          · right; have hlt_rn : α.ind r < evalIndTermAt α.ind [] n := by omega
            simp [hlt_rn]
          · left; intro ⟨ha, hb⟩; apply h1
            refine ⟨?_, hb⟩
            by_contra hge; rw [ite_eq_right hge] at ha; exact Nat.zero_ne_one ha
        have hd1 := CtxNoRingQ.mp hAx hd1_imp
          (CtxNoRingQ.and_intro hAx (CtxNoRingQ.hyp hΓr List.mem_cons_self)
            (CtxNoRingQ.hyp hΓr (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact tpc_eqRing_trans (tpc_congr_mul hd1 (tpc_eqRing_refl hΓr hfr))
          (tpc_one_mul hΓr hfr)
      have hc_bd := CtxNoRingQ.mp hAx
        (CtxNoRingQ.ofFOL hAx hΓeq
          (.congr_bigSum_bound v (IndTerm.succ_isLC (s := .fvar k) trivial) hn hf)) heq_kn
      exact tpc_eqRing_trans hcongr hc_bd
    · -- Branch `n ≤ k`:
      let leF := Formula.leInd R n (.fvar k)
      have hΓle := List.forall_mem_cons.mpr
        ⟨Formula.leInd_isLC (R := R) hn (s₂ := .fvar k) trivial, hΓs⟩
      have hle_k : TPCCtx R (leF :: Γs) leF := CtxNoRingQ.hyp hΓle List.mem_cons_self
      have hih_eq := CtxNoRingQ.mp hAx
        (CtxNoRingQ.hyp (φ := ihF) hΓle
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hle_k
      have hd0_imp : TPCCtx R (leF :: Γs)
          (leF.imp (.eqRing (deltaLtTerm R n (.fvar k)) (.zero R))) := by
        refine tpcCtx_of_pureIndex_valid hΓle
          ⟨Formula.leInd_isLC (R := R) hn (s₂ := .fvar k) trivial,
            ⟨deltaLtTerm_isLCAt hn (by trivial), RingTerm.zero_isLC R⟩⟩ rfl rfl fun A α ↦ ?_
        change ¬ SatisfiesStd A α leF ∨
          SatisfiesStd A α (.eqRing (deltaLtTerm R n (.fvar k)) (.zero R))
        simp only [leF, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
          IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
          IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
          deltaLtTerm_eq_app, RingTerm.zero_eq_const, RingTerm.const_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, evalAlgRingAt_app, evalIndTermAt_fvar, evalIndTermAt_app,
          Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
        by_cases hnk : evalIndTermAt α.ind [] n < α.ind k + 1
        · right; have hge : ¬ (α.ind k < evalIndTermAt α.ind [] n) := by omega
          simp [hge]
        · left; rw [ite_eq_right hnk]; exact Nat.zero_ne_one
      have hd0 := CtxNoRingQ.mp hAx hd0_imp hle_k
      have hfk : (f.openInd 0 (.fvar k)).IsLC := RingTerm.openInd_isLCAt hf (u := .fvar k) trivial
      have hgk0 : TPCCtx R (leF :: Γs) (.eqRing (g.openInd 0 (.fvar k)) (.zero R)) := by
        change TPCCtx R (leF :: Γs)
          (.eqRing (.mul ((deltaLtTerm R n (.bvar 0)).openInd 0 (.fvar k)) (f.openInd 0 (.fvar k)))
            (.zero R))
        rw [hop_del (.fvar k)]
        exact tpc_eqRing_trans (tpc_congr_mul hd0 (tpc_eqRing_refl hΓle hfk))
          (tpc_zero_mul hΓle hfk)
      exact tpc_eqRing_trans
        (tpc_basic hΓle (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) trivial hg))
        (tpc_eqRing_trans (tpc_congr_add hih_eq hgk0) (tpc_add_zero hΓle ⟨hn, hf⟩))
  have hind := CtxNoRingQ.ind_on k hm hb_lc hb_ind hk_Γ hk_b hbase hstep
  rw [hop_body m] at hind
  exact CtxNoRingQ.mp hAx hind hle

end CountingAndDelta

/-! ### 2. Functional PHP $\mathrm{fPHP}(\theta, m,
  n)$ & Proposition `pro:fPHP_TSOS` (`1635-1710`) -/

/-- **Functional Pigeonhole Principle $\mathrm{fPHP}(\theta, m, n)$**
(`BA-SoS-full-version.tex:1635-1642`): items 1, 2, 3, and 5 of $\mathrm{bPHP}(\theta, m, n)$. -/
@[expose] def fPHP {R : Type*} [Zero R] [One R] (θ : RingTerm R) (m n : IndTerm) : Formula R :=
  (((bPHPItem1 θ m n).and (bPHPItem2 θ m n)).and (bPHPItem3 θ m n)).and (bPHPItem5 θ m n)

theorem fPHP_isLC {R : Type*} [Zero R] [One R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (fPHP θ m n).IsLC :=
  ⟨⟨⟨bPHPItem1_isLC hθ hm hn, bPHPItem2_isLC hθ hm hn⟩, bPHPItem3_isLC hθ hm hn⟩,
    bPHPItem5_isLC hθ hm hn⟩

/-- **Proposition `pro:fPHP_TSOS`** (`BA-SoS-full-version.tex:1680-1710`): $\mathsf{TSoS}$ proves
that if $n < m$ ($m > n$) then $\mathrm{fPHP}(\theta, m, n)$ is false. -/
theorem fPHP_refute_tsos {θ : RingTerm ℝ} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) :
    TSoSProvable ((Formula.ltInd n m).imp ((fPHP θ m n).not)) := by
  have hAxTPC : ∀ χ : Formula ℝ, TPCAxiomNoRingQ ℝ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hAxSoS : ∀ χ : Formula ℝ, TSoSAxiom χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hθ_sw : θ.swapBVar01.IsLCAt 2 0 := RingTerm.swapBVar01_isLCAt hθ
  have hlt_lc : (Formula.ltInd (R := ℝ) n m).IsLC := Formula.ltInd_isLC hn hm
  have hf_lc : (fPHP θ m n).IsLC := fPHP_isLC hθ hm hn
  let Γ : List (Formula ℝ) := [fPHP θ m n, .ltInd n m]
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨hf_lc, List.forall_mem_singleton.mpr hlt_lc⟩
  -- Step 1: Build the combined sum-of-squares term `B` and prove `∑_{r < m} B(r)^2 = 0` and
  -- `B(n) = 1` inside `TPCCtx ℝ Γ`.
  let colSum : RingTerm ℝ := .bigSum 0 m θ.swapBVar01
  have hcolSum_lc : colSum.IsLCAt 1 0 := ⟨IndTerm.isLCAt_of_isLC hm 1, hθ_sw⟩
  let A_term : RingTerm ℝ := .sub colSum (.one ℝ)
  have hA_lc : A_term.IsLCAt 1 0 := ⟨hcolSum_lc, RingTerm.const_isLCAt 1 1 0⟩
  let del_r : RingTerm ℝ := deltaLtTerm ℝ n (.bvar 0)
  have hdel_lc : del_r.IsLCAt 1 0 :=
    deltaLtTerm_isLCAt (IndTerm.isLCAt_of_isLC hn 1) Nat.zero_lt_one
  let B_term : RingTerm ℝ := .add (.mul del_r A_term) (.sub (.one ℝ) del_r)
  have hB_lc : B_term.IsLCAt 1 0 := ⟨⟨hdel_lc, hA_lc⟩, ⟨RingTerm.const_isLCAt 1 1 0, hdel_lc⟩⟩
  have hop_del : ∀ u : IndTerm, del_r.openInd 0 u = deltaLtTerm ℝ n u := by
    intro u; dsimp only [del_r, deltaLtTerm_eq_app, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
      RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg,
      RingTerm.openInd_mul, RingTerm.openInd_bigSum]; congr 1; funext r
    by_cases hr0 : r.val = 0
    · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
    · simp [hr0, IndTerm.openInd_bvar]
  have hsumB_zero : TPCCtx ℝ Γ (.eqRing (.bigSum 0 m B_term.sq) (.zero ℝ)) := by
    have hF : TPCCtx ℝ Γ (fPHP θ m n) := CtxNoRingQ.hyp hΓ List.mem_cons_self
    have hlt_nm : TPCCtx ℝ Γ (.ltInd n m) :=
      CtxNoRingQ.hyp hΓ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h123 := CtxNoRingQ.and_left hAxTPC hF
    have h12 := CtxNoRingQ.and_left hAxTPC h123
    have h1 := CtxNoRingQ.and_left hAxTPC h12
    have h2 := CtxNoRingQ.and_right hAxTPC h12
    have h3 := CtxNoRingQ.and_right hAxTPC h123
    have h5 := CtxNoRingQ.and_right hAxTPC hF
    -- Row sum + swap order of summations: `∑_{j < n} colSum(j) = ρ(m)`
    have hrow := pigeon_doubleSum_eq_rho hθ hm hn h2 h3
    have hcomm := bigSum_comm_provable 0 0 hΓ hm hn hθ
    have hcol_total : TPCCtx ℝ Γ (.eqRing (.bigSum 0 n colSum) (rhoTerm ℝ m)) :=
      tpc_eqRing_trans (tpc_eqRing_symm hcomm) hrow
    -- Column counting via Lemma `lem:PHP_SOS_counting`: `∑_{j < n} colSum(j) = ∑_{j < n} (1 -
    -- A(j)^2)`
    have hcol_count : TPCCtx ℝ Γ
        (.eqRing (.bigSum 0 n colSum) (.bigSum 0 n (.sub (.one ℝ) A_term.sq))) := by
      refine bigSum_congr_of_fresh 0 0 hΓ hn hcolSum_lc
        ⟨RingTerm.const_isLCAt 1 1 0, ⟨hA_lc, hA_lc⟩⟩ ∅ fun j _ ↦ ?_
      let Γj := (Formula.ltInd (.fvar j) n) :: Γ
      have hΓj : ∀ ψ ∈ Γj, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩
      have hlt_j : TPCCtx ℝ Γj (.ltInd (.fvar j) n) := CtxNoRingQ.hyp hΓj List.mem_cons_self
      let cj := θ.swapBVar01.openInd 1 (.fvar j)
      have hcj : cj.IsLCAt 1 0 := RingTerm.openInd_succ_isLCAt (s := .fvar j) trivial 0 hθ_sw
      have hcount_j := php_sos_counting_ctx 0 hΓj hm hcj
        (fun i ↦ by
          let Γij := (Formula.ltInd (.fvar i) m) :: Γj
          have hΓij : ∀ ψ ∈ Γij, ψ.IsLC :=
            List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar i) trivial hm, hΓj⟩
          have hor := bPHPItem1_elim hθ hm hn (s_i := .fvar i) (s_j := .fvar j) trivial trivial
            (CtxNoRingQ.weaken hAxTPC
              (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΓij h1)
            (CtxNoRingQ.hyp hΓij List.mem_cons_self)
            (CtxNoRingQ.weaken hAxTPC (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓij hlt_j)
          have hsw := swapBVar01_openInd_comm (t := θ) (u₁ := .fvar i) (u₂ := .fvar j)
            trivial trivial
          exact hsw.symm ▸ tpc_sq_eq_self_of_zero_or_one hor)
        (fun i i' ↦ by
          let Γii := (Formula.not (.eqInd (.fvar i) (.fvar i'))) ::
            (Formula.ltInd (.fvar i) m) :: (Formula.ltInd (.fvar i') m) :: Γj
          have hΓii : ∀ ψ ∈ Γii, ψ.IsLC :=
            List.forall_mem_cons.mpr
              ⟨(show (Formula.eqInd (R := ℝ) (.fvar i) (.fvar i')).IsLC from ⟨trivial, trivial⟩),
              List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar i) trivial hm,
              List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar i') trivial hm, hΓj⟩⟩⟩
          have hor := bPHPItem5_elim hθ hm hn
            (s_j := .fvar j) (s_i := .fvar i) (s_i' := .fvar i') trivial trivial trivial
            (CtxNoRingQ.weaken hAxTPC (fun χ hχ ↦ List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))))
              hΓii h5)
            (CtxNoRingQ.weaken hAxTPC (fun χ hχ ↦ List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))) hΓii hlt_j)
            (CtxNoRingQ.hyp hΓii (List.mem_cons_of_mem _ List.mem_cons_self))
            (CtxNoRingQ.hyp hΓii
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (CtxNoRingQ.hyp hΓii List.mem_cons_self)
          have hsw1 := swapBVar01_openInd_comm (t := θ) (u₁ := .fvar i) (u₂ := .fvar j)
            trivial trivial
          have hsw2 := swapBVar01_openInd_comm (t := θ) (u₁ := .fvar i') (u₂ := .fvar j)
            trivial trivial
          dsimp only [RingTerm.inst2_eq_openInd] at hor
          rw [← hsw1, ← hsw2] at hor
          exact tpc_mul_eq_zero_of_or hor)
      simpa only [colSum, A_term, cj, RingTerm.sub_eq_add_neg, RingTerm.sq_eq_mul_self,
        RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hm 0 (.fvar j),
        RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl (.fvar j)] using hcount_j
    -- Pointwise `B(r)^2 = δ_{r < n} * A(r)^2 + (1 - δ_{r < n})`:
    have hB_pt : TPCCtx ℝ Γ
        (.eqRing (.bigSum 0 m B_term.sq)
          (.bigSum 0 m (.add (.mul del_r A_term.sq) (.sub (.one ℝ) del_r)))) := by
      refine bigSum_congr_of_fresh 0 0 hΓ hm ⟨hB_lc, hB_lc⟩
        ⟨⟨hdel_lc, ⟨hA_lc, hA_lc⟩⟩, ⟨RingTerm.const_isLCAt 1 1 0, hdel_lc⟩⟩ ∅ fun r _ ↦ ?_
      let Γr := (Formula.ltInd (.fvar r) m) :: Γ
      have hΓr : ∀ ψ ∈ Γr, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar r) trivial hm, hΓ⟩
      let dr := deltaLtTerm ℝ n (.fvar r)
      have hdr : dr.IsLC := deltaLtTerm_isLCAt hn (by trivial)
      let Ar := A_term.openInd 0 (.fvar r)
      have hAr : Ar.IsLC := RingTerm.openInd_isLCAt hA_lc (u := .fvar r) trivial
      have h1 : (RingTerm.one ℝ).IsLC := RingTerm.one_isLC ℝ
      have hz : (RingTerm.zero ℝ).IsLC := RingTerm.zero_isLC ℝ
      change TPCCtx ℝ Γr
        (.eqRing (.sq (.add (.mul (del_r.openInd 0 (.fvar r)) Ar)
            (.sub ((RingTerm.one ℝ).openInd 0 (.fvar r)) (del_r.openInd 0 (.fvar r)))))
          (.add (.mul (del_r.openInd 0 (.fvar r)) (.sq Ar))
            (.sub ((RingTerm.one ℝ).openInd 0 (.fvar r)) (del_r.openInd 0 (.fvar r)))))
      rw [hop_del (.fvar r), RingTerm.openInd_of_isLCAt h1 le_rfl (.fvar r)]
      have hd01 : TPCCtx ℝ Γr ((Formula.eqRing dr (.zero ℝ)).or (.eqRing dr (.one ℝ))) := by
        refine tpcCtx_of_pureIndex_valid hΓr ⟨⟨hdr, hz⟩, ⟨hdr, h1⟩⟩ rfl rfl fun _ α ↦ ?_
        change evalAlgRingAt _ α [] [] dr = 0 ∨ evalAlgRingAt _ α [] [] dr = 1
        simp only [dr, deltaLtTerm_eq_app, evalAlgRingAt_app, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      refine CtxNoRingQ.or_elim hAxTPC hd01 ?_ ?_
      · let d0F : Formula ℝ := .eqRing dr (.zero ℝ)
        have hΓ0 := List.forall_mem_cons.mpr ⟨(show d0F.IsLC from ⟨hdr, hz⟩), hΓr⟩
        have hd0 : TPCCtx ℝ (d0F :: Γr) (.eqRing dr (.zero ℝ)) :=
          CtxNoRingQ.hyp hΓ0 List.mem_cons_self
        have h1m0 : TPCCtx ℝ (d0F :: Γr) (.eqRing (.sub (.one ℝ) dr) (.one ℝ)) :=
          tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl hΓ0 h1)
              (tpc_eqRing_trans (tpc_congr_neg hd0) (tpc_neg_zero hΓ0)))
            (tpc_add_zero hΓ0 h1)
        have hBr1 : TPCCtx ℝ (d0F :: Γr)
            (.eqRing (.add (.mul dr Ar) (.sub (.one ℝ) dr)) (.one ℝ)) :=
          tpc_eqRing_trans
            (tpc_congr_add
              (tpc_eqRing_trans (tpc_congr_mul hd0 (tpc_eqRing_refl hΓ0 hAr))
                (tpc_zero_mul hΓ0 hAr)) h1m0)
            (tpc_zero_add hΓ0 h1)
        have hL := tpc_eqRing_trans (tpc_congr_mul hBr1 hBr1) (tpc_one_mul hΓ0 h1)
        have hR : TPCCtx ℝ (d0F :: Γr)
            (.eqRing (.add (.mul dr Ar.sq) (.sub (.one ℝ) dr)) (.one ℝ)) :=
          tpc_eqRing_trans
            (tpc_congr_add
              (tpc_eqRing_trans (tpc_congr_mul hd0 (tpc_eqRing_refl hΓ0 ⟨hAr, hAr⟩))
                (tpc_zero_mul hΓ0 ⟨hAr, hAr⟩)) h1m0)
            (tpc_zero_add hΓ0 h1)
        exact tpc_eqRing_trans hL (tpc_eqRing_symm hR)
      · let d1F : Formula ℝ := .eqRing dr (.one ℝ)
        have hΓ1 := List.forall_mem_cons.mpr ⟨(show d1F.IsLC from ⟨hdr, h1⟩), hΓr⟩
        have hd1 : TPCCtx ℝ (d1F :: Γr) (.eqRing dr (.one ℝ)) :=
          CtxNoRingQ.hyp hΓ1 List.mem_cons_self
        have h1m1 : TPCCtx ℝ (d1F :: Γr) (.eqRing (.sub (.one ℝ) dr) (.zero ℝ)) :=
          tpc_eqRing_trans (tpc_congr_sub (tpc_eqRing_refl hΓ1 h1) hd1) (tpc_add_neg hΓ1 h1)
        have hBrA : TPCCtx ℝ (d1F :: Γr)
            (.eqRing (.add (.mul dr Ar) (.sub (.one ℝ) dr)) Ar) :=
          tpc_eqRing_trans
            (tpc_congr_add
              (tpc_eqRing_trans (tpc_congr_mul hd1 (tpc_eqRing_refl hΓ1 hAr))
                (tpc_one_mul hΓ1 hAr)) h1m1)
            (tpc_add_zero hΓ1 hAr)
        have hL := tpc_congr_mul hBrA hBrA
        have hR : TPCCtx ℝ (d1F :: Γr)
            (.eqRing (.add (.mul dr Ar.sq) (.sub (.one ℝ) dr)) Ar.sq) :=
          tpc_eqRing_trans
            (tpc_congr_add
              (tpc_eqRing_trans (tpc_congr_mul hd1 (tpc_eqRing_refl hΓ1 ⟨hAr, hAr⟩))
                (tpc_one_mul hΓ1 ⟨hAr, hAr⟩)) h1m1)
            (tpc_add_zero hΓ1 ⟨hAr, hAr⟩)
        exact tpc_eqRing_trans hL (tpc_eqRing_symm hR)
    -- Apply `bigSum_deltaLt_of_le` (`n < m → n ≤ m`):
    have hle_nm : TPCCtx ℝ Γ (.leInd ℝ n m) := by
      have hpure : TPCCtx ℝ Γ ((Formula.ltInd n m).imp (.leInd ℝ n m)) := by
        refine tpcCtx_of_pureIndex_valid hΓ
          ⟨hlt_lc, Formula.leInd_isLC (R := ℝ) hn hm⟩ rfl rfl fun _ α ↦ ?_
        simp only [Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
          IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
          IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_not, satisfiesAlgAt_or, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        by_cases h : evalIndTermAt α.ind [] n < evalIndTermAt α.ind [] m
        · right; have h' : evalIndTermAt α.ind [] n < evalIndTermAt α.ind [] m + 1 := by omega
          exact ite_eq_left h'
        · left; rw [ite_eq_right h]; exact Nat.zero_ne_one
      exact CtxNoRingQ.mp hAxTPC hpure hlt_nm
    have htrunc_A := bigSum_deltaLt_of_le 0 hn hm (f := A_term.sq) ⟨hA_lc, hA_lc⟩ hle_nm
    have htrunc_1 := tpc_eqRing_trans
      (bigSum_congr_of_fresh 0 0 hΓ hm (t := .mul del_r (.one ℝ)) hdel_lc
        ⟨hdel_lc, RingTerm.const_isLCAt 1 1 0⟩ ∅ fun r _ ↦ by
        let Γr := (Formula.ltInd (.fvar r) m) :: Γ
        have hΓr := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar r) trivial hm, hΓ⟩
        change TPCCtx ℝ Γr
          (.eqRing (del_r.openInd 0 (.fvar r))
            (.mul (del_r.openInd 0 (.fvar r)) ((RingTerm.one ℝ).openInd 0 (.fvar r))))
        rw [hop_del (.fvar r), RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl (.fvar r)]
        exact tpc_eqRing_symm (tpc_mul_one hΓr (deltaLtTerm_isLCAt hn (by trivial))))
      (bigSum_deltaLt_of_le 0 hn hm (RingTerm.const_isLCAt 1 1 0) hle_nm)
    -- Combine:
    -- `∑_{r < m} B^2 = ∑_{j < n} A^2 + (ρ(m) - ρ(n))`, while `ρ(m) = ρ(n) - ∑_{j < n} A^2`:
    let SA : RingTerm ℝ := .bigSum 0 n A_term.sq
    have hSA : SA.IsLC := ⟨hn, ⟨hA_lc, hA_lc⟩⟩
    have hrm : (rhoTerm ℝ m).IsLC := rhoTerm_isLC ℝ hm
    have hrn : (rhoTerm ℝ n).IsLC := rhoTerm_isLC ℝ hn
    have hcol_split : TPCCtx ℝ Γ (.eqRing (rhoTerm ℝ m) (.sub (rhoTerm ℝ n) SA)) :=
      tpc_eqRing_trans (tpc_eqRing_symm hcol_total)
        (tpc_eqRing_trans hcol_count
          (tpc_eqRing_trans
            (bigSum_add_provable 0 hΓ hn (RingTerm.const_isLCAt 1 1 0) ⟨hA_lc, hA_lc⟩)
            (tpc_congr_add (tpc_eqRing_refl hΓ hrn)
              (tpc_eqRing_symm (bigSum_neg_provable 0 hΓ hn ⟨hA_lc, hA_lc⟩)))))
    have hB_split : TPCCtx ℝ Γ
        (.eqRing (.bigSum 0 m B_term.sq) (.add SA (.sub (rhoTerm ℝ m) (rhoTerm ℝ n)))) :=
      tpc_eqRing_trans hB_pt
        (tpc_eqRing_trans
          (bigSum_add_provable 0 hΓ hm ⟨hdel_lc, ⟨hA_lc, hA_lc⟩⟩
            ⟨RingTerm.const_isLCAt 1 1 0, hdel_lc⟩)
          (tpc_congr_add htrunc_A
            (tpc_eqRing_trans
              (bigSum_add_provable 0 hΓ hm (RingTerm.const_isLCAt 1 1 0) hdel_lc)
              (tpc_congr_add (tpc_eqRing_refl hΓ hrm)
                (tpc_eqRing_trans (tpc_eqRing_symm (bigSum_neg_provable 0 hΓ hm hdel_lc))
                  (tpc_congr_neg htrunc_1))))))
    -- `(SA + ((rn - SA) - rn)) = 0`:
    have halg : TPCCtx ℝ Γ (.eqRing (.add SA (.sub (rhoTerm ℝ m) (rhoTerm ℝ n))) (.zero ℝ)) := by
      have s1 := tpc_congr_add (tpc_eqRing_refl hΓ hSA)
        (tpc_congr_sub hcol_split (tpc_eqRing_refl hΓ hrn))
      have s2 : TPCCtx ℝ Γ (.eqRing (.sub (.sub (rhoTerm ℝ n) SA) (rhoTerm ℝ n)) (.neg SA)) :=
        tpc_eqRing_trans (tpc_add_comm hΓ (a := .sub (rhoTerm ℝ n) SA) ⟨hrn, hSA⟩ hrn)
          (tpc_eqRing_trans (tpc_eqRing_symm (tpc_add_assoc hΓ (a := .neg (rhoTerm ℝ n))
              hrn hrn hSA))
            (tpc_eqRing_trans
              (tpc_congr_add (tpc_neg_add hΓ hrn) (tpc_eqRing_refl hΓ (t := .neg SA) hSA))
              (tpc_zero_add hΓ (a := .neg SA) hSA)))
      exact tpc_eqRing_trans s1
        (tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl hΓ hSA) s2) (tpc_add_neg hΓ hSA))
    exact tpc_eqRing_trans hB_split halg
  -- Step 2: Prove `B(n) = 1` in `TPCCtx ℝ Γ` (since `δ_{n < n} = 0`):
  have hBn_one : TPCCtx ℝ Γ (.eqRing (B_term.openInd 0 n) (.one ℝ)) := by
    have hAn : (A_term.openInd 0 n).IsLC := RingTerm.openInd_isLCAt hA_lc hn
    have h1 : (RingTerm.one ℝ).IsLC := RingTerm.one_isLC ℝ
    change TPCCtx ℝ Γ
      (.eqRing (.add (.mul (del_r.openInd 0 n) (A_term.openInd 0 n))
        (.sub ((RingTerm.one ℝ).openInd 0 n) (del_r.openInd 0 n))) (.one ℝ))
    rw [hop_del n, RingTerm.openInd_of_isLCAt h1 le_rfl n]
    have hdn0 : TPCCtx ℝ Γ (.eqRing (deltaLtTerm ℝ n n) (.zero ℝ)) := by
      refine tpcCtx_of_pureIndex_valid hΓ
        ⟨deltaLtTerm_isLCAt hn hn, RingTerm.zero_isLC ℝ⟩ rfl rfl fun _ α ↦ ?_
      simp [deltaLtTerm_eq_app, RingTerm.zero_eq_const, RingTerm.const_eq_app,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
        evalAlgRingAt_app]
    have h1m0 : TPCCtx ℝ Γ (.eqRing (.sub (.one ℝ) (deltaLtTerm ℝ n n)) (.one ℝ)) :=
      tpc_eqRing_trans
        (tpc_congr_add (tpc_eqRing_refl hΓ h1)
          (tpc_eqRing_trans (tpc_congr_neg hdn0) (tpc_neg_zero hΓ)))
        (tpc_add_zero hΓ h1)
    exact tpc_eqRing_trans
      (tpc_congr_add
        (tpc_eqRing_trans (tpc_congr_mul hdn0 (tpc_eqRing_refl hΓ hAn)) (tpc_zero_mul hΓ hAn))
        h1m0)
      (tpc_zero_add hΓ h1)
  have hne10 : TPCCtx ℝ Γ ((Formula.eqRing (.one ℝ) (.zero ℝ)).not) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩ rfl rfl fun _ _ ↦ ?_
    simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
      satisfiesAlgAt_not, evalAlgRingAt_app, RingTerm.one_eq_const, RingTerm.zero_eq_const,
      RingTerm.const_eq_app]
  -- Step 3: Lift to `CtxProvable TSoSAxiom Γ` and apply `TSoSAxiom.sos` at `s_j := n`:
  have lift : ∀ {φ}, TPCCtx ℝ Γ φ → CtxProvable TSoSAxiom Γ φ :=
    fun h ↦ CtxNoRingQ.toCtxProvable (fun _ ha ↦ .tpc ha.toTPCAxiom) h
  have hsos_ax : CtxProvable TSoSAxiom Γ
      (((Formula.eqRing (.bigSum 0 m B_term.sq) (.zero ℝ)).and (.ltInd n m)).imp
        (.eqRing (B_term.openInd 0 n) (.zero ℝ))) :=
    CtxProvable.ofFOL hAxSoS hΓ (.ax (.sos 0 hn hm hB_lc))
  have hBn_zero : CtxProvable TSoSAxiom Γ (.eqRing (B_term.openInd 0 n) (.zero ℝ)) :=
    CtxProvable.mp hAxSoS hsos_ax
      (CtxProvable.and_intro hAxSoS (lift hsumB_zero)
        (CtxProvable.hyp hΓ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h10 : CtxProvable TSoSAxiom Γ (.eqRing (.one ℝ) (.zero ℝ)) := by
    have hsym := CtxProvable.mp hAxSoS
      (CtxProvable.ofFOL hAxSoS hΓ (.eqRing_symm (RingTerm.openInd_isLCAt hB_lc hn)
        (RingTerm.one_isLC ℝ)))
      (lift hBn_one)
    exact CtxProvable.mp hAxSoS
      (CtxProvable.ofFOL hAxSoS hΓ (.eqRing_trans (RingTerm.one_isLC ℝ)
        (RingTerm.openInd_isLCAt hB_lc hn) (RingTerm.zero_isLC ℝ)))
      (CtxProvable.and_intro hAxSoS hsym hBn_zero)
  have hbot : CtxProvable TSoSAxiom Γ (.falsum ℝ) :=
    CtxProvable.exfalso hAxSoS h10 (lift hne10) (Formula.falsum_isLC ℝ)
  -- Convert `CtxProvable TSoSAxiom [fPHP, n < m] ⊥` to `TSoSProvable (n < m → ¬ fPHP)`:
  have hneg : CtxProvable TSoSAxiom [.ltInd n m] ((fPHP θ m n).not) := by
    have h1 := List.forall_mem_singleton.mpr hlt_lc
    have hlem : CtxProvable TSoSAxiom [.ltInd n m] (((fPHP θ m n).not).or (fPHP θ m n)) :=
      CtxProvable.ofFOL hAxSoS h1 (.lem hf_lc)
    exact CtxProvable.or_elim hAxSoS hlem
      (CtxProvable.hyp (List.forall_mem_cons.mpr ⟨hf_lc, h1⟩) List.mem_cons_self)
      (CtxProvable.exfalso hAxSoS
        (CtxProvable.ofFOL hAxSoS hΓ (.eqInd_refl IndTerm.zero_isLC)) hbot hf_lc)
  exact CtxProvable.toFOL (CtxProvable.imp_intro hneg)

/-! ### 3. Bounded-Degree Functional Graph PHP $\mathrm{fPHP}_G(n)$ (`1713-1743`) -/

/-- Edge-Boolean condition of $\mathrm{fPHP}_G(n)$ (`BA-SoS-full-version.tex:1720-1721`):
$X(i, j)$ takes the value $0$ or $1$ on edges of $G_n$. -/
@[expose] def fPHPGraphBoolEdge {d : ℕ} (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    Formula ℝ :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).imp
    (conjList ℝ ((List.finRange d).map fun k ↦
      (Formula.eqRing (graphEdgeTerm ℝ G s_n (.bvar 0) (holeNbrTerm G k s_n (.bvar 0)))
        (.zero ℝ)).or
      ((Formula.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k s_n (.bvar 0))))
        (.zero ℝ)).or
        (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k s_n (.bvar 0)))) (.one ℝ))))))

/-- **Functional Graph Pigeonhole Principle $\mathrm{fPHP}_G(n)$**
(`BA-SoS-full-version.tex:1713-1721`, using items 1, 2, and 4 of $\mathrm{bPHP}_G(n)$ so $X$
encodes an injective mapping from $[0, m(n))$ to $[0, n)$ along edges of $G_n$, together with
`fPHPGraphBoolEdge`). -/
@[expose] def fPHPGraph {d : ℕ} (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : Formula ℝ :=
  (((bPHPGraphItem1 ℝ G s_n).and (bPHPGraphItem2 ℝ G s_n)).and (bPHPGraphItem4 ℝ G s_n)).and
    (fPHPGraphBoolEdge G s_n)

theorem fPHPGraph_isLC {d : ℕ} (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm}
    (hn : s_n.IsLC) : (fPHPGraph G s_n).IsLC := by
  have hb := bPHPGraph_isLC (R := ℝ) G hn
  have hbe : (fPHPGraphBoolEdge G s_n).IsLC := by
    have hn1 : s_n.IsLCAt 1 := IndTerm.isLCAt_of_isLC hn 1
    have hb0 : (IndTerm.bvar 0).IsLCAt 1 := Nat.zero_lt_one
    refine ⟨⟨IndTerm.binApp_isLCAt _ hb0 (mIndTerm_isLCAt G hn1), IndTerm.const_isLCAt 1 1⟩,
      conjList_isLCAt fun φ hφ ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
    have hh : (holeNbrTerm G k s_n (.bvar 0)).IsLCAt 1 := IndTerm.binApp_isLCAt _ hn1 hb0
    exact ⟨⟨graphEdgeTerm_isLCAt G hn1 hb0 hh, RingTerm.const_isLCAt 0 1 0⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ hb0 hh, RingTerm.const_isLCAt 0 1 0⟩,
        ⟨IndTerm.binApp_isLCAt _ hb0 hh, RingTerm.const_isLCAt 1 1 0⟩⟩⟩
  exact ⟨⟨⟨hb.1.1.1, hb.1.1.2⟩, hb.2⟩, hbe⟩

theorem fPHPGraph_isIndPC {d : ℕ} (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    (fPHPGraph G s_n).IsIndPC := by
  have hb1 : (bPHPGraphItem1 ℝ G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (disjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact .and (.eqRing _ _) (.eqRing _ _)
  have hb2 : (bPHPGraphItem2 ℝ G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (conjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, hφ'⟩ := List.mem_flatMap.mp hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ'
    exact .or (.or (.pure rfl) (.eqRing _ _)) (.eqRing _ _)
  have hb4 : (bPHPGraphItem4 ℝ G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (conjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, hφ'⟩ := List.mem_flatMap.mp hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ'
    exact .or (.or (.pure rfl) (.eqRing _ _)) (.eqRing _ _)
  have hbe : (fPHPGraphBoolEdge G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (conjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact .or (.eqRing _ _) (.or (.eqRing _ _) (.eqRing _ _))
  exact .and (.and (.and hb1 hb2) hb4) hbe

/-- **Proposition `pro:graph_fPHP_TSOS`** (`BA-SoS-full-version.tex:1726-1736`): $\mathsf{TSoS}$
proves that if $n < m(n)$ then $\mathrm{fPHP}_G(n)$ is false. -/
theorem graph_fPHP_refute_tsos {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    {s_n : IndTerm} (hn : s_n.IsLC) :
    TSoSProvable ((Formula.ltInd s_n (mIndTerm G s_n)).imp ((fPHPGraph G s_n).not)) := by
  have hAxTPC : ∀ χ : Formula ℝ, TPCAxiomNoRingQ ℝ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hAxSoS : ∀ χ : Formula ℝ, TSoSAxiom χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let m := mIndTerm G s_n
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  have hlt_lc : (Formula.ltInd (R := ℝ) s_n m).IsLC := Formula.ltInd_isLC hn hm
  have hg_lc : (fPHPGraph G s_n).IsLC := fPHPGraph_isLC G hn
  -- Prove `fPHPGraph G s_n ⊢ fPHP (graphTheta ℝ G s_n) m s_n` in `TPCCtx ℝ`:
  have hred : TPCCtx ℝ [fPHPGraph G s_n] (fPHP (graphTheta ℝ G s_n) m s_n) := by
    have hΓ1 := List.forall_mem_singleton.mpr hg_lc
    have hg := CtxNoRingQ.hyp (Ax := TPCAxiomNoRingQ ℝ) hΓ1 List.mem_cons_self
    have hg124 := CtxNoRingQ.and_left hAxTPC hg
    have hg12 := CtxNoRingQ.and_left hAxTPC hg124
    have hg1 := CtxNoRingQ.and_left hAxTPC hg12
    have hg2 := CtxNoRingQ.and_right hAxTPC hg12
    have hg4 := CtxNoRingQ.and_right hAxTPC hg124
    have hne10 : TPCCtx ℝ [fPHPGraph G s_n] ((Formula.eqRing (.one ℝ) (.zero ℝ)).not) := by
      refine tpcCtx_of_pureIndex_valid hΓ1
        ⟨RingTerm.one_isLC ℝ, RingTerm.zero_isLC ℝ⟩ rfl rfl fun _ _ ↦ ?_
      simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqRing,
        satisfiesAlgAt_not, evalAlgRingAt_app, RingTerm.one_eq_const, RingTerm.zero_eq_const,
        RingTerm.const_eq_app]
    exact CtxNoRingQ.and_intro hAxTPC
      (CtxNoRingQ.and_intro hAxTPC
        (CtxNoRingQ.and_intro hAxTPC
          (bPHPItem1_of_graphItems12 G hn hne10 hg1 hg2)
          (bPHPItem2_of_graphItem1 G hn hne10 hg1))
        (bPHPItem3_of_graphItem2 G hn hne10 hg2))
      (bPHPItem5_of_graphItem4 G hn hne10 hg4)
  have hred_imp : TSoSProvable ((fPHPGraph G s_n).imp (fPHP (graphTheta ℝ G s_n) m s_n)) :=
    (CtxNoRingQ.toFOL (CtxNoRingQ.imp_intro hred)).toFOLProvable (fun _ ha ↦ .tpc ha.toTPCAxiom)
  have href := fPHP_refute_tsos (graphTheta_isLCAt G hn) hm hn
  -- Combine `s_n < m → ¬ fPHP` and `fPHPGraph → fPHP`:
  let Δ : List (Formula ℝ) := [fPHPGraph G s_n, .ltInd s_n m]
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨hg_lc, List.forall_mem_singleton.mpr hlt_lc⟩
  have hfphp : CtxProvable TSoSAxiom Δ (fPHP (graphTheta ℝ G s_n) m s_n) :=
    CtxProvable.mp hAxSoS (CtxProvable.ofFOL hAxSoS hΔ hred_imp)
      (CtxProvable.hyp hΔ List.mem_cons_self)
  have hnfphp : CtxProvable TSoSAxiom Δ ((fPHP (graphTheta ℝ G s_n) m s_n).not) :=
    CtxProvable.mp hAxSoS (CtxProvable.ofFOL hAxSoS hΔ href)
      (CtxProvable.hyp hΔ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbot : CtxProvable TSoSAxiom Δ (.falsum ℝ) :=
    CtxProvable.exfalso hAxSoS hfphp hnfphp (Formula.falsum_isLC ℝ)
  have h1 := List.forall_mem_singleton.mpr hlt_lc
  have hlem : CtxProvable TSoSAxiom [.ltInd s_n m] (((fPHPGraph G s_n).not).or (fPHPGraph G s_n)) :=
    CtxProvable.ofFOL hAxSoS h1 (.lem hg_lc)
  exact CtxProvable.toFOL (CtxProvable.imp_intro
    (CtxProvable.or_elim hAxSoS hlem
      (CtxProvable.hyp (List.forall_mem_cons.mpr ⟨hg_lc, h1⟩) List.mem_cons_self)
      (CtxProvable.exfalso hAxSoS
        (CtxProvable.ofFOL hAxSoS hΔ (.eqInd_refl IndTerm.zero_isLC)) hbot hg_lc)))

/-- Free-variable refutation in $\mathsf{TSoS}$ when $n < m(n)$ for all $n \in \mathbb{N}$. -/
theorem graph_fPHP_not_of_lt {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (hlt : ∀ n : ℕ, n < G.numPigeons n) (i : ℕ) :
    TSoSProvable ((fPHPGraph G (.fvar i)).not) := by
  have hlt_prov : TPCNoRingQProvable ℝ (.ltInd (.fvar i) (mIndTerm G (.fvar i))) := by
    refine tpcNoRingQ_of_pureIndex_valid
      (Formula.ltInd_isLC (s₁ := .fvar i) trivial (mIndTerm_isLCAt G (s_n := .fvar i) trivial))
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
      ↓reduceIte]
    exact ite_eq_left (hlt (α.ind i))
  exact .mp (graph_fPHP_refute_tsos G (s_n := .fvar i) trivial)
    (hlt_prov.toFOLProvable (fun _ ha ↦ .tpc ha.toTPCAxiom))

/-- **Corollary (First-Order Refutation in $\mathsf{TSoS}$, `BA-SoS-full-version.tex:1738-1740`)**:
if $n < m(n)$ for all $n \in \mathbb{N}$, then $\mathsf{TSoS} \vdash \forall n,\, \neg
\mathrm{fPHP}_G(n)$. -/
theorem cor_graph_fPHP_forall_tsos {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (hlt : ∀ n : ℕ, n < G.numPigeons n) :
    TSoSProvable (.mkForallInd 0 ((fPHPGraph G (.fvar 0)).not)) :=
  FOLProvable.mkForallInd_intro 0 (fPHPGraph_isLC G (s_n := .fvar 0) trivial)
    (graph_fPHP_not_of_lt G hlt 0)

/-- **Corollary (Constant-Degree $\mathsf{SoS + Bool}$ Refutations,
`BA-SoS-full-version.tex:1738-1743`)**: if $n < m(n)$ for all $n \in \mathbb{N}$, then the
propositional family $\langle \mathrm{fPHP}_G \rangle_{[n]}$ has refutations in $\mathsf{SoS +
Bool}$ within a uniform constant degree `d_ref`. -/
theorem cor_graph_fPHP_sosBool {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (hlt : ∀ n : ℕ, n < G.numPigeons n) :
    ∃ d_ref : ℕ, ∀ (α : Assignment ℝ) (n : ℕ),
      SoSBoolRefutable (transFormula (α.updateInd 0 n) (fPHPGraph G (.fvar 0))) d_ref := by
  obtain ⟨d_ref, hd⟩ := transTSoS_sosBool (fPHPGraph_isIndPC G (.fvar 0))
    (graph_fPHP_not_of_lt G hlt 0)
  exact ⟨d_ref, fun α n ↦ hd (α.updateInd 0 n)⟩

/-! ### 4. Sharpness of Item 4 vs. Item 3 in $\mathrm{fPHP}_G(n)$ (`1719-1721`) -/

/-- Literal conjunction of items 1, 2, and 3 (hole surjectivity instead of item 4 hole injectivity)
together with `fPHPGraphBoolEdge` (`BA-SoS-full-version.tex:1719-1721`). -/
@[expose] def fPHPGraphLiteralItems123 {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (s_n : IndTerm) : Formula ℝ :=
  (((bPHPGraphItem1 ℝ G s_n).and (bPHPGraphItem2 ℝ G s_n)).and (bPHPGraphItem3 ℝ G s_n)).and
    (fPHPGraphBoolEdge G s_n)

/-- Constant-$K_{3, n}$ bounded-degree bipartite graph family (`d = 3`, $m(n) = 3$; at $n = 2$,
$G_2 = K_{3, 2}$ has $3 > 2$ pigeons). -/
def k32GraphFamily : BoundedBipartiteGraphFamily 3 where
  numPigeons _ := 3
  adj n i j := decide (i < 3 ∧ j < min n 2)
  holeNbr k _ _ := k.val % 2
  pigeonNbr k _ _ := k.val
  adj_bounds n i j h := by
    have ⟨hi, hj⟩ := of_decide_eq_true h
    exact ⟨hi, Nat.lt_of_lt_of_le hj (Nat.min_le_left n 2)⟩
  mem_holeNbr_of_adj n i j h := by
    have ⟨_, hj⟩ := of_decide_eq_true h
    have hj2 : j < 2 := Nat.lt_of_lt_of_le hj (Nat.min_le_right n 2)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  mem_pigeonNbr_of_adj _ i _ h := by
    have ⟨hi, _⟩ := of_decide_eq_true h
    exact ⟨⟨i, hi⟩, rfl⟩

/-- **Sharpness Counterexample (`BA-SoS-full-version.tex:1719-1721`)**: on $K_{3, 2}$ ($n = 2$,
$m(2) = 3 > 2$), the literal conjunction of items 1, 2, and 3 with `fPHPGraphBoolEdge` is satisfied
by the Boolean surjection sending pigeons $0, 2 \mapsto 0$ and $1 \mapsto 1$, and is therefore not
refutable in $\mathsf{TSoS}$. -/
theorem not_tsosProvable_not_fPHPGraphLiteralItems123 :
    ¬ TSoSProvable
        (((Formula.ltInd (.const 2) (mIndTerm k32GraphFamily (.const 2))).and
          (fPHPGraphLiteralItems123 k32GraphFamily (.const 2))).not) := by
  intro hprov
  let A : ℕ → ℝ := fun p ↦
    if p = Nat.pair 0 0 ∨ p = Nat.pair 1 1 ∨ p = Nat.pair 2 0 then 1 else 0
  have hBool : ∀ p, A p * (1 - A p) = 0 := by
    intro p; dsimp only [A]; split_ifs <;> ring
  let α₀ : Assignment ℝ := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  have hsound := tsosProvable_sound_std A hBool hprov α₀
  apply hsound
  have hsat_lt : SatisfiesStd A α₀ (.ltInd (.const 2) (mIndTerm k32GraphFamily (.const 2))) := by
    simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app, k32GraphFamily,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      evalIndTermAt_app]
  refine ⟨hsat_lt, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · -- Item 1: every pigeon `i < 3` maps to at least one hole in `[0, 2)`
    intro i
    change ¬ _ ∨ _
    by_cases hi : i < 3
    · right
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · left
        simp [satisfiesAlgAt_eqRing, satisfiesAlgAt_and, evalAlgRingAt_oracle,
          evalAlgRingAt_app, evalIndTermAt_bvar, evalIndTermAt_app, graphEdgeTerm_eq_app,
          holeNbrTerm_eq_binApp, pairIndTerm_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.const_eq_app, RingTerm.one_eq_const, RingTerm.const_eq_app, k32GraphFamily,
          A]
      · right; left
        simp [satisfiesAlgAt_eqRing, satisfiesAlgAt_and, evalAlgRingAt_oracle,
          evalAlgRingAt_app, evalIndTermAt_bvar, evalIndTermAt_app, graphEdgeTerm_eq_app,
          holeNbrTerm_eq_binApp, pairIndTerm_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.const_eq_app, RingTerm.one_eq_const, RingTerm.const_eq_app, k32GraphFamily,
          A]
      · left
        simp [satisfiesAlgAt_eqRing, satisfiesAlgAt_and, evalAlgRingAt_oracle,
          evalAlgRingAt_app, evalIndTermAt_bvar, evalIndTermAt_app, graphEdgeTerm_eq_app,
          holeNbrTerm_eq_binApp, pairIndTerm_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.const_eq_app, RingTerm.one_eq_const, RingTerm.const_eq_app, k32GraphFamily,
          A]
    · left
      simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app, k32GraphFamily,
        satisfiesAlgAt_eqInd, evalIndTermAt_bvar, evalIndTermAt_app, hi]
  · -- Item 2: every pigeon `i < 3` maps to at most one hole
    intro i
    change ¬ _ ∨ _
    by_cases hi : i < 3
    · right
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp [List.finRange, conjList_nil, conjList_cons, Formula.verum_eq_eqInd,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_or, satisfiesAlgAt_and,
          evalAlgRingAt_oracle, evalAlgRingAt_app, evalIndTermAt_bvar, evalIndTermAt_app,
          holeNbrTerm_eq_binApp, pairIndTerm_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.const_eq_app, RingTerm.zero_eq_const, RingTerm.const_eq_app, k32GraphFamily,
          A]
    · left
      simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app, k32GraphFamily,
        satisfiesAlgAt_eqInd, evalIndTermAt_bvar, evalIndTermAt_app, hi]
  · -- Item 3: every hole `j < 2` is hit by at least one pigeon (`0 ↦ 0`, `1 ↦ 1`)
    intro j
    change ¬ _ ∨ _
    by_cases hj : j < 2
    · right
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · left
        simp [satisfiesAlgAt_eqRing, satisfiesAlgAt_and, evalAlgRingAt_oracle,
          evalAlgRingAt_app, evalIndTermAt_bvar, evalIndTermAt_app, graphEdgeTerm_eq_app,
          pigeonNbrTerm_eq_binApp, pairIndTerm_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.const_eq_app, RingTerm.one_eq_const, RingTerm.const_eq_app, k32GraphFamily,
          A]
      · right; left
        simp [satisfiesAlgAt_eqRing, satisfiesAlgAt_and, evalAlgRingAt_oracle,
          evalAlgRingAt_app, evalIndTermAt_bvar, evalIndTermAt_app, graphEdgeTerm_eq_app,
          pigeonNbrTerm_eq_binApp, pairIndTerm_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.const_eq_app, RingTerm.one_eq_const, RingTerm.const_eq_app, k32GraphFamily,
          A]
    · left
      simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, evalIndTermAt_bvar,
        evalIndTermAt_app, hj]
  · -- `fPHPGraphBoolEdge`: `A` only takes values `0` or `1`
    intro i
    change ¬ _ ∨ _
    by_cases hi : i < 3
    · right
      have hA01 : ∀ p : ℕ, A p = 0 ∨ A p = 1 := fun p ↦ by
        dsimp only [A]; split_ifs <;> simp
      simp [List.finRange, conjList_nil, conjList_cons, Formula.verum_eq_eqInd,
        satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_or, satisfiesAlgAt_and,
        evalAlgRingAt_oracle, evalAlgRingAt_app, RingTerm.zero_eq_const,
        RingTerm.one_eq_const, RingTerm.const_eq_app, hA01]
    · left
      simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, mIndTerm_eq_app, k32GraphFamily,
        satisfiesAlgAt_eqInd, evalIndTermAt_bvar, evalIndTermAt_app, hi]

/-- `fPHPGraph G s_n` contains no ring quantifiers for any bounded-degree bipartite graph family
`G`. -/
theorem fPHPGraph_noRingQuantifiers {d : ℕ} (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    (fPHPGraph G s_n).NoRingQuantifiers := by
  have hd : ∀ fs : List (Formula ℝ), (∀ ψ ∈ fs, ψ.NoRingQuantifiers) →
      (disjList ℝ fs).NoRingQuantifiers := fun fs h ↦ by
    induction fs with
    | nil => exact ⟨⟩
    | cons φ fs ih =>
      exact ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩
  have hc : ∀ fs : List (Formula ℝ), (∀ ψ ∈ fs, ψ.NoRingQuantifiers) →
      (conjList ℝ fs).NoRingQuantifiers := fun fs h ↦ by
    induction fs with
    | nil => exact ⟨⟩
    | cons φ fs ih =>
      exact ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩
  refine ⟨⟨⟨⟨⟨⟩, hd _ fun φ hφ ↦ ?_⟩, ⟨⟨⟩, hc _ fun φ hφ ↦ ?_⟩⟩, ⟨⟨⟩, hc _ fun φ hφ ↦ ?_⟩⟩,
    ⟨⟨⟩, hc _ fun φ hφ ↦ ?_⟩⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact ⟨⟨⟩, ⟨⟩⟩
  · obtain ⟨_, _, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ'; exact ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  · obtain ⟨_, _, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ'; exact ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

end Papers.arxiv_2105_07531
