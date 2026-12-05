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

public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2105_07531.BigSumProperties
public import Papers.arxiv_2105_07531.PropositionalSimulations
public import Papers.arxiv_2105_07531.SequentTranslation

/-!
# Bijective and Bounded-Degree Graph Pigeonhole Principles in $\mathsf{TPC}_{\mathcal{R}}$ (§4.1)

This module formalizes Subsection 4.1 (`sec:bphp_proof`, `BA-SoS-full-version.tex:1470-1628`) of
*First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part,
Neil Thapen, and Iddo Tzameret:
* `bPHP`: first-order bijective pigeonhole principle $\mathrm{bPHP}(\theta, m, n)$ (`1480-1498`);
* `bPHP_refute_tpcNoRingQ` / `bPHP_refute_tpc`: **Proposition `pro:bPHP_TPCR`** (`1505-1531`);
* `BoundedBipartiteGraphFamily` and `bPHPGraph`: bounded-degree bipartite graph family $G_n$ and the
  $\Phi_=^{\mathcal{R}}$ formula $\mathrm{bPHP}_G(n)$ (`1534-1586`);
* `graph_bPHP_refute_tpcNoRingQ` / `graph_bPHP_refute_tpc`: **Proposition `pro:graph_bPHP_TPCR`**
  (`1596-1610`);
* `cor_graph_bPHP_forall_tpcNoRingQ`, `cor_graph_bPHP_forall_tpc`, `cor_graph_bPHP_pcrad`, and
  `cor_graph_bPHP_pcr_of_charP`: **Corollary** (`1618-1628`).

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.bPHP`: first-order bijective pigeonhole principle.
* `Papers.arxiv_2105_07531.BoundedBipartiteGraphFamily`: sequence of bipartite graphs $G_n$ on
  $[0, m(n)) \times [0, n)$ of degree bounded by $d$.
* `Papers.arxiv_2105_07531.bPHPGraph`: bounded-degree bijective graph PHP in
  $\Phi_=^{\mathcal{R}}$.

## Main results

* `Papers.arxiv_2105_07531.bPHP_refute_tpc`: Proposition `pro:bPHP_TPCR`.
* `Papers.arxiv_2105_07531.graph_bPHP_refute_tpc`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcrad`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcr_of_charP`: Proposition `pro:graph_bPHP_TPCR` and
  constant-degree $\mathsf{PC}_{\mathrm{rad}}$ / $\mathsf{PC}_{\mathcal{R}}$ corollaries.
-/

public section

namespace Papers.arxiv_2105_07531

theorem bvar_isLCAt {r d : ℕ} (h : r < d) : (IndTerm.bvar r).IsLCAt d := h

@[simp] theorem freeIndVars_indConst (c : ℕ) : (IndTerm.const c).freeIndVars = ∅ := by
  simp [IndTerm.const_eq_app, IndTerm.freeIndVars_app]

@[simp] theorem freeIndVars_indZero : IndTerm.zero.freeIndVars = ∅ :=
  freeIndVars_indConst 0

@[simp] theorem freeIndVars_ringConst {R : Type*} (c : R) :
    (RingTerm.const c).freeIndVars = ∅ := by
  simp [RingTerm.const_eq_app, RingTerm.freeIndVars_app]

@[simp] theorem freeIndVars_ringZero (R : Type*) [Zero R] :
    (RingTerm.zero R).freeIndVars = ∅ :=
  freeIndVars_ringConst 0

@[simp] theorem freeIndVars_ringOne (R : Type*) [One R] :
    (RingTerm.one R).freeIndVars = ∅ :=
  freeIndVars_ringConst 1


theorem CtxNoRingQ.cast_concl {R : Type*} {Ax : Formula R → Prop} {Γ : List (Formula R)}
    {φ ψ : Formula R} (h : CtxNoRingQ Ax Γ φ) (heq : φ = ψ) : CtxNoRingQ Ax Γ ψ :=
  heq ▸ h

theorem freeIndVars_openInd_subset {R : Type*} (t : RingTerm R) (u : IndTerm) (k : ℕ) :
    (t.openInd k u).freeIndVars ⊆ t.freeIndVars ∪ u.freeIndVars := by
  have hs : ∀ (s : IndTerm) (d : ℕ),
      (s.openInd d u).freeIndVars ⊆ s.freeIndVars ∪ u.freeIndVars := by
    intro s; induction s with
    | fvar v => intro _; exact fun x hx ↦ Finset.mem_union_left _ hx
    | bvar j =>
      intro d; by_cases hjd : j = d
      · subst hjd; simp [IndTerm.openInd_bvar]
      · simp [IndTerm.openInd_bvar, hjd, IndTerm.freeIndVars_bvar]
    | app _ _ _ ih =>
      intro d x hx; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp (ih r d hr) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h1⟩)
      · exact Finset.mem_union_right _ h2
  have hgo : ∀ (w : RingTerm R) (d : ℕ),
      (w.openInd d u).freeIndVars ⊆ w.freeIndVars ∪ u.freeIndVars := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _; simp [RingTerm.openInd_fvar, RingTerm.openInd_bvar,
      RingTerm.freeIndVars_fvar, RingTerm.freeIndVars_bvar]
    | oracle s => intro d; exact hs s d
    | app _ _ args =>
      intro d x hx; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp (hs (args r) d hr) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h1⟩)
      · exact Finset.mem_union_right _ h2
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d x hx; rcases Finset.mem_union.mp hx with hL | hR
      · rcases Finset.mem_union.mp (ih₁ d hL) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ h2
      · rcases Finset.mem_union.mp (ih₂ d hR) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · exact Finset.mem_union_right _ h2
    | neg _ ih => intro d; exact ih d
    | bigSum _ bd _ ih =>
      intro d x hx; rcases Finset.mem_union.mp hx with hL | hR
      · rcases Finset.mem_union.mp (hs bd d hL) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ h2
      · rcases Finset.mem_union.mp (ih (d + 1) hR) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · exact Finset.mem_union_right _ h2
  exact hgo t k


/-! ### 1. Binary Term Instantiation & 3-Binder Bound-Variable Remapping -/

/-- Instantiate a binary `RingTerm R` (`θ.IsLCAt 2 0`, with bound index `1` = first argument and
bound index `0` = second argument) at index terms `s_i` and `s_j`. -/
@[expose] def RingTerm.inst2 {R : Type*} (θ : RingTerm R) (s_i s_j : IndTerm) : RingTerm R :=
  (θ.openInd 1 s_i).openInd 0 s_j

theorem RingTerm.inst2_isLC {R : Type*} {θ : RingTerm R} (hθ : θ.IsLCAt 2 0)
    {s_i s_j : IndTerm} (hi : s_i.IsLC) (hj : s_j.IsLC) : (θ.inst2 s_i s_j).IsLC :=
  RingTerm.openInd_isLCAt (RingTerm.openInd_succ_isLCAt hi 0 hθ) hj

/-- Simultaneously remap bound index variables `k + 1` and `k` of an `IndTerm` to `k + a_i` and
`k + a_j` (used to place a binary term `θ` inside 3 nested binders without capture). -/
@[expose] def IndTerm.remap2 (k a_i a_j : ℕ) : IndTerm → IndTerm
  | .fvar x => .fvar x
  | .bvar r => if r = k + 1 then .bvar (k + a_i) else if r = k then .bvar (k + a_j) else .bvar r
  | .app a f args => .app a f fun j ↦ (args j).remap2 k a_i a_j

/-- Simultaneously remap bound index variables `1` and `0` of a binary `RingTerm R` to `a_i` and
`a_j` at binder depth `k`. -/
@[expose] def RingTerm.remap2 {R : Type*} (k a_i a_j : ℕ) : RingTerm R → RingTerm R
  | .fvar y => .fvar y
  | .bvar r => .bvar r
  | .oracle s => .oracle (s.remap2 k a_i a_j)
  | .app a f args => .app a f fun j ↦ (args j).remap2 k a_i a_j
  | .add t₁ t₂ => .add (t₁.remap2 k a_i a_j) (t₂.remap2 k a_i a_j)
  | .neg t => .neg (t.remap2 k a_i a_j)
  | .mul t₁ t₂ => .mul (t₁.remap2 k a_i a_j) (t₂.remap2 k a_i a_j)
  | .bigSum v bound body => .bigSum v (bound.remap2 k a_i a_j) (body.remap2 (k + 1) a_i a_j)

theorem RingTerm.remap2_isLCAt3 {R : Type*} {θ : RingTerm R} (hθ : θ.IsLCAt 2 0)
    {a_i a_j : ℕ} (hi : a_i < 3) (hj : a_j < 3) : (θ.remap2 0 a_i a_j).IsLCAt 3 0 := by
  have hs : ∀ (w : IndTerm) (k : ℕ), w.IsLCAt (k + 2) → (w.remap2 k a_i a_j).IsLCAt (k + 3) := by
    intro w; induction w with
    | fvar _ => intro _ _; trivial
    | bvar r =>
      intro k hr
      dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] at hr
      dsimp only [IndTerm.remap2]
      split_ifs <;> dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar,
        IndTerm.isLCAt_app] <;> omega
    | app _ _ _ ih => intro k hw j; exact ih j k (hw j)
  have hgo : ∀ (w : RingTerm R) (k : ℕ), w.IsLCAt (k + 2) 0 →
      (w.remap2 k a_i a_j).IsLCAt (k + 3) 0 := by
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
      rw [show k + 2 + 1 = (k + 1) + 2 by omega] at hw2
      have hrec := ih (k + 1) hw2
      rw [show (k + 1) + 3 = k + 3 + 1 by omega] at hrec
      exact ⟨hs bd k hw.1, hrec⟩
  exact hgo θ 0 hθ

theorem RingTerm.remap2_freeIndVars {R : Type*} (θ : RingTerm R) (a_i a_j : ℕ) :
    (θ.remap2 0 a_i a_j).freeIndVars = θ.freeIndVars := by
  have hs : ∀ (w : IndTerm) (k : ℕ), (w.remap2 k a_i a_j).freeIndVars = w.freeIndVars := by
    intro w; induction w with
    | fvar _ => intro _; rfl
    | bvar r =>
      intro k; dsimp only [IndTerm.remap2]; split_ifs <;> rfl
    | app _ _ _ ih =>
      intro k; ext v; simp [IndTerm.remap2, IndTerm.freeIndVars_app, fun j ↦ ih j k]
  have hgo : ∀ (w : RingTerm R) (k : ℕ), (w.remap2 k a_i a_j).freeIndVars = w.freeIndVars := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _; rfl
    | oracle s => intro k; exact hs s k
    | app _ _ args =>
      intro k; ext v; simp [RingTerm.remap2, RingTerm.freeIndVars_app, fun j ↦ hs (args j) k]
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro k; simp [RingTerm.remap2, RingTerm.freeIndVars_add, RingTerm.freeIndVars_mul,
        ih₁ k, ih₂ k]
    | neg _ ih => intro k; exact ih k
    | bigSum _ bd _ ih =>
      intro k; simp [RingTerm.remap2, RingTerm.freeIndVars_bigSum, hs bd k, ih (k + 1)]
  exact hgo θ 0

/-- Selector picking index `0, 1, 2` from `(u₀, u₁, u₂)`. -/
@[expose] def sel3 (a : ℕ) (u₀ u₁ u₂ : IndTerm) : IndTerm :=
  if a = 0 then u₀ else if a = 1 then u₁ else u₂

theorem RingTerm.remap2_openInd3 {R : Type*} {θ : RingTerm R} (hθ : θ.IsLCAt 2 0)
    {a_i a_j : ℕ} (hi : a_i < 3) (hj : a_j < 3)
    {u₀ u₁ u₂ : IndTerm} (hu₀ : u₀.IsLC) (hu₁ : u₁.IsLC) (hu₂ : u₂.IsLC) :
    (((θ.remap2 0 a_i a_j).openInd 2 u₂).openInd 1 u₁).openInd 0 u₀ =
      θ.inst2 (sel3 a_i u₀ u₁ u₂) (sel3 a_j u₀ u₁ u₂) := by
  have hsel_lc : ∀ a < 3, (sel3 a u₀ u₁ u₂).IsLC := by
    intro a _; dsimp only [sel3]; split_ifs <;> assumption
  have hs_eval : ∀ (a k : ℕ), a < 3 →
      ((((IndTerm.bvar (k + a)).openInd (k + 2) u₂).openInd (k + 1) u₁).openInd k u₀) =
        sel3 a u₀ u₁ u₂ := by
    intro a k ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · simp [IndTerm.openInd_bvar, sel3]
    · simp [IndTerm.openInd_bvar, IndTerm.openInd_of_isLC hu₁ k u₀, sel3]
    · simp [IndTerm.openInd_bvar, IndTerm.openInd_of_isLC hu₂ (k + 1) u₁,
      IndTerm.openInd_of_isLC hu₂ k u₀, sel3]
  have hs : ∀ (w : IndTerm) (k : ℕ), w.IsLCAt (k + 2) →
      ((((w.remap2 k a_i a_j).openInd (k + 2) u₂).openInd (k + 1) u₁).openInd k u₀) =
        (w.openInd (k + 1) (sel3 a_i u₀ u₁ u₂)).openInd k (sel3 a_j u₀ u₁ u₂) := by
    intro w; induction w with
    | fvar _ => intro _ _; rfl
    | bvar r =>
      intro k hr
      dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] at hr
      by_cases h1 : r = k + 1
      · subst h1
        have hL : ((((IndTerm.bvar (k + 1)).remap2 k a_i a_j).openInd (k + 2) u₂).openInd
            (k + 1) u₁).openInd k u₀ = sel3 a_i u₀ u₁ u₂ := by
          dsimp only [IndTerm.remap2]; rw [ite_eq_left rfl]; exact hs_eval a_i k hi
        have hR : ((IndTerm.bvar (k + 1)).openInd (k + 1) (sel3 a_i u₀ u₁ u₂)).openInd k
            (sel3 a_j u₀ u₁ u₂) = sel3 a_i u₀ u₁ u₂ := by
          simp [IndTerm.openInd_bvar, IndTerm.openInd_of_isLC (hsel_lc a_i hi) k]
        exact hL.trans hR.symm
      · by_cases h0 : r = k
        · subst h0
          have hne : ¬ (r = r + 1) := by omega
          have hL : ((((IndTerm.bvar r).remap2 r a_i a_j).openInd (r + 2) u₂).openInd
              (r + 1) u₁).openInd r u₀ = sel3 a_j u₀ u₁ u₂ := by
            dsimp only [IndTerm.remap2]; rw [ite_eq_right hne, ite_eq_left rfl]
            exact hs_eval a_j r hj
          have hR : ((IndTerm.bvar r).openInd (r + 1) (sel3 a_i u₀ u₁ u₂)).openInd r
              (sel3 a_j u₀ u₁ u₂) = sel3 a_j u₀ u₁ u₂ := by
            simp [IndTerm.openInd_bvar]
          exact hL.trans hR.symm
        · have hr_lt : r < k := by omega
          have hn2 : r ≠ k + 2 := by omega
          simp [IndTerm.remap2, IndTerm.openInd_bvar, h1, h0, hn2]
    | app _ _ _ ih =>
      intro k hw
      simp [IndTerm.remap2, IndTerm.openInd_app, fun j ↦ ih j k (hw j)]
  have hgo : ∀ (w : RingTerm R) (k : ℕ), w.IsLCAt (k + 2) 0 →
      ((((w.remap2 k a_i a_j).openInd (k + 2) u₂).openInd (k + 1) u₁).openInd k u₀) =
        (w.openInd (k + 1) (sel3 a_i u₀ u₁ u₂)).openInd k (sel3 a_j u₀ u₁ u₂) := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _ _; rfl
    | oracle s => intro k hw; simp [RingTerm.remap2, RingTerm.openInd_oracle, hs s k hw]
    | app _ _ args =>
      intro k hw; simp [RingTerm.remap2, RingTerm.openInd_app, fun j ↦ hs (args j) k (hw j)]
    | add _ _ ih₁ ih₂ =>
      intro k hw; simp [RingTerm.remap2, RingTerm.openInd_add, ih₁ k hw.1, ih₂ k hw.2]
    | neg _ ih => intro k hw; simp [RingTerm.remap2, RingTerm.openInd_neg, ih k hw]
    | mul _ _ ih₁ ih₂ =>
      intro k hw; simp [RingTerm.remap2, RingTerm.openInd_mul, ih₁ k hw.1, ih₂ k hw.2]
    | bigSum _ bd _ ih =>
      intro k hw
      have hw2 : _ := hw.2
      rw [show k + 2 + 1 = (k + 1) + 2 by omega] at hw2
      simp [RingTerm.remap2, RingTerm.openInd_bigSum, hs bd k hw.1, ih (k + 1) hw2]
  exact hgo θ 0 hθ

theorem openInd_ltInd_at {R : Type*} (k : ℕ) {a n u : IndTerm} (hn : n.IsLC) :
    (Formula.ltInd (R := R) a n).openInd k u = .ltInd (a.openInd k u) n := by
  simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd, IndTerm.openInd_app]
  congr 1
  · congr 1; funext r; by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, IndTerm.openInd_of_isLC hn k u]
  · congr 1; funext x; exact Fin.elim0 x

/-! ### 2. Bijective PHP $\mathrm{bPHP}(\theta, m,
  n)$ & Proposition `pro:bPHP_TPCR` (`1480-1531`) -/

/-- Item 1 of $\mathrm{bPHP}(\theta, m, n)$ (`BA-SoS-full-version.tex:1488-1489`):
$\forall i < m,\, \forall j < n,\, (\theta(i, j) = 0 \lor \theta(i, j) = 1)$. -/
@[expose] def bPHPItem1 {R : Type*} [Zero R] [One R] (θ : RingTerm R) (m n : IndTerm) :
    Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
    (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
      ((Formula.eqRing θ (.zero R)).or (.eqRing θ (.one R))))))

/-- Item 2 of $\mathrm{bPHP}(\theta, m, n)$ (`BA-SoS-full-version.tex:1490-1491`):
$\forall i < m,\, \exists j < n,\, \theta(i, j) = 1$. -/
@[expose] def bPHPItem2 {R : Type*} [One R] (θ : RingTerm R) (m n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
    (.existsInd 0 ((Formula.ltInd (.bvar 0) n).and (.eqRing θ (.one R)))))

/-- Item 3 of $\mathrm{bPHP}(\theta, m, n)$ (`BA-SoS-full-version.tex:1492-1493`):
$\forall i < m,\, \forall j < n,\, \forall j' < n,\, j \neq j' \to
(\theta(i, j) = 0 \lor \theta(i, j') = 0)$. -/
@[expose] def bPHPItem3 {R : Type*} [Zero R] (θ : RingTerm R) (m n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
    (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
        (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
          ((Formula.eqRing (θ.remap2 0 2 1) (.zero R)).or
            (.eqRing (θ.remap2 0 2 0) (.zero R)))))))))

/-- Item 4 of $\mathrm{bPHP}(\theta, m, n)$ (`BA-SoS-full-version.tex:1494-1495`):
$\forall j < n,\, \exists i < m,\, \theta(i, j) = 1$. -/
@[expose] def bPHPItem4 {R : Type*} [One R] (θ : RingTerm R) (m n : IndTerm) : Formula R :=
  bPHPItem2 θ.swapBVar01 n m

/-- Item 5 of $\mathrm{bPHP}(\theta, m, n)$ (`BA-SoS-full-version.tex:1496-1497`, using the
intended hole variable $j$ in $\theta(i', j) = 0$ as confirmed by `1694`):
$\forall j < n,\, \forall i < m,\, \forall i' < m,\, i \neq i' \to
(\theta(i, j) = 0 \lor \theta(i', j) = 0)$. -/
@[expose] def bPHPItem5 {R : Type*} [Zero R] (θ : RingTerm R) (m n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
    (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
          ((Formula.eqRing (θ.remap2 0 1 2) (.zero R)).or
            (.eqRing (θ.remap2 0 0 2) (.zero R)))))))))

/-- **Bijective Pigeonhole Principle $\mathrm{bPHP}(\theta, m, n)$**
(`BA-SoS-full-version.tex:1480-1498`): conjunction of items 1--5. -/
@[expose] def bPHP {R : Type*} [Zero R] [One R] (θ : RingTerm R) (m n : IndTerm) : Formula R :=
  ((((bPHPItem1 θ m n).and (bPHPItem2 θ m n)).and (bPHPItem3 θ m n)).and (bPHPItem4 θ m n)).and
    (bPHPItem5 θ m n)

theorem bPHPItem1_isLC {R : Type*} [Zero R] [One R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (bPHPItem1 θ m n).IsLC :=
  ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
      IndTerm.const_isLCAt 1 1⟩,
    ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hn 2),
        IndTerm.const_isLCAt 1 2⟩,
      ⟨⟨hθ, RingTerm.const_isLCAt 0 2 0⟩, ⟨hθ, RingTerm.const_isLCAt 1 2 0⟩⟩⟩⟩

theorem bPHPItem2_isLC {R : Type*} [One R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (bPHPItem2 θ m n).IsLC :=
  ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
      IndTerm.const_isLCAt 1 1⟩,
    ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hn 2),
        IndTerm.const_isLCAt 1 2⟩,
      ⟨hθ, RingTerm.const_isLCAt 1 2 0⟩⟩⟩

theorem bPHPItem3_isLC {R : Type*} [Zero R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (bPHPItem3 θ m n).IsLC :=
  ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
      IndTerm.const_isLCAt 1 1⟩,
    ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hn 2),
        IndTerm.const_isLCAt 1 2⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hn 3),
          IndTerm.const_isLCAt 1 3⟩,
        ⟨⟨(bvar_isLCAt (by decide)), (bvar_isLCAt (by decide))⟩,
          ⟨⟨θ.remap2_isLCAt3 hθ (by decide) (by decide), RingTerm.const_isLCAt 0 3 0⟩,
            ⟨θ.remap2_isLCAt3 hθ (by decide) (by decide), RingTerm.const_isLCAt 0 3 0⟩⟩⟩⟩⟩⟩

theorem bPHPItem4_isLC {R : Type*} [One R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (bPHPItem4 θ m n).IsLC :=
  bPHPItem2_isLC (RingTerm.swapBVar01_isLCAt hθ) hn hm

theorem bPHPItem5_isLC {R : Type*} [Zero R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (bPHPItem5 θ m n).IsLC :=
  ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
      IndTerm.const_isLCAt 1 1⟩,
    ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hm 2),
        IndTerm.const_isLCAt 1 2⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hm 3),
          IndTerm.const_isLCAt 1 3⟩,
        ⟨⟨(bvar_isLCAt (by decide)), (bvar_isLCAt (by decide))⟩,
          ⟨⟨θ.remap2_isLCAt3 hθ (by decide) (by decide), RingTerm.const_isLCAt 0 3 0⟩,
            ⟨θ.remap2_isLCAt3 hθ (by decide) (by decide), RingTerm.const_isLCAt 0 3 0⟩⟩⟩⟩⟩⟩

theorem bPHP_isLC {R : Type*} [Zero R] [One R] {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) : (bPHP θ m n).IsLC :=
  ⟨⟨⟨⟨bPHPItem1_isLC hθ hm hn, bPHPItem2_isLC hθ hm hn⟩, bPHPItem3_isLC hθ hm hn⟩,
    bPHPItem4_isLC hθ hm hn⟩, bPHPItem5_isLC hθ hm hn⟩

section BijectivePHPProofs

variable {R : Type*} [CommRing R]

theorem bPHPItem1_elim {Γ : List (Formula R)} {θ : RingTerm R} {m n s_i s_j : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) (hi : s_i.IsLC) (hj : s_j.IsLC)
    (h1 : TPCCtx R Γ (bPHPItem1 θ m n))
    (hlt_i : TPCCtx R Γ (.ltInd s_i m)) (hlt_j : TPCCtx R Γ (.ltInd s_j n)) :
    TPCCtx R Γ ((Formula.eqRing (θ.inst2 s_i s_j) (.zero R)).or
      (.eqRing (θ.inst2 s_i s_j) (.one R))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have ha := CtxNoRingQ.forallInd_elim hAx 0 hi (bPHPItem1_isLC hθ hm hn) h1
  have hop1 : (((Formula.ltInd (.bvar 0) m).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
        ((Formula.eqRing θ (.zero R)).or (.eqRing θ (.one R)))))).openInd 0 s_i) =
      (Formula.ltInd s_i m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          ((Formula.eqRing (θ.openInd 1 s_i) (.zero R)).or
            (.eqRing (θ.openInd 1 s_i) (.one R))))) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 s_i).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) n).openInd 1 s_i).imp _)) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, Formula.openInd_or,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) s_i,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le 1) s_i]
  rw [hop1] at ha
  have hb := CtxNoRingQ.mp hAx ha hlt_i
  have hc := CtxNoRingQ.forallInd_elim hAx 0 hj hb.2.1 hb
  have hop2 : (((Formula.ltInd (.bvar 0) n).imp
      ((Formula.eqRing (θ.openInd 1 s_i) (.zero R)).or
        (.eqRing (θ.openInd 1 s_i) (.one R)))).openInd 0 s_j) =
      (Formula.ltInd s_j n).imp
        ((Formula.eqRing (θ.inst2 s_i s_j) (.zero R)).or
          (.eqRing (θ.inst2 s_i s_j) (.one R))) := by
    change ((Formula.ltInd (.bvar 0) n).openInd 0 s_j).imp _ = _
    rw [openInd_ltInd_at 0 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, Formula.openInd_or, RingTerm.inst2,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl s_j,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl s_j]
  rw [hop2] at hc
  exact CtxNoRingQ.mp hAx hc hlt_j

theorem bPHPItem3_elim {Γ : List (Formula R)} {θ : RingTerm R} {m n s_i s_j s_j' : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC)
    (hi : s_i.IsLC) (hj : s_j.IsLC) (hj' : s_j'.IsLC)
    (h3 : TPCCtx R Γ (bPHPItem3 θ m n))
    (hlt_i : TPCCtx R Γ (.ltInd s_i m))
    (hlt_j : TPCCtx R Γ (.ltInd s_j n)) (hlt_j' : TPCCtx R Γ (.ltInd s_j' n))
    (hne : TPCCtx R Γ ((Formula.eqInd s_j s_j').not)) :
    TPCCtx R Γ ((Formula.eqRing (θ.inst2 s_i s_j) (.zero R)).or
      (.eqRing (θ.inst2 s_i s_j') (.zero R))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have ha0 := CtxNoRingQ.forallInd_elim hAx 0 hi (bPHPItem3_isLC hθ hm hn) h3
  have ha : TPCCtx R Γ
      ((Formula.ltInd s_i m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
            (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
              ((Formula.eqRing ((θ.remap2 0 2 1).openInd 2 s_i) (.zero R)).or
                (.eqRing ((θ.remap2 0 2 0).openInd 2 s_i) (.zero R))))))))) :=
    ha0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) m).openInd 0 s_i).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) n).openInd 1 s_i).imp
          (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) n).openInd 2 s_i).imp _)))) = _
      rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hn, openInd_ltInd_at 2 hn]
      simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
        Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 2) s_i])
  have hb := CtxNoRingQ.mp hAx ha hlt_i
  have hc0 := CtxNoRingQ.forallInd_elim hAx 0 hj hb.2.1 hb
  have hc : TPCCtx R Γ
      ((Formula.ltInd s_j n).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          (((Formula.eqInd s_j (.bvar 0)).not).imp
            ((Formula.eqRing (((θ.remap2 0 2 1).openInd 2 s_i).openInd 1 s_j) (.zero R)).or
              (.eqRing (((θ.remap2 0 2 0).openInd 2 s_i).openInd 1 s_j) (.zero R))))))) :=
    hc0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) n).openInd 0 s_j).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) n).openInd 1 s_j).imp _)) = _
      rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hn]
      simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
        Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) s_j])
  have hd := CtxNoRingQ.mp hAx hc hlt_j
  have he0 := CtxNoRingQ.forallInd_elim hAx 0 hj' hd.2.1 hd
  have he : TPCCtx R Γ
      ((Formula.ltInd s_j' n).imp
        (((Formula.eqInd s_j s_j').not).imp
          ((Formula.eqRing (θ.inst2 s_i s_j) (.zero R)).or
            (.eqRing (θ.inst2 s_i s_j') (.zero R))))) :=
    he0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) n).openInd 0 s_j').imp _ = _
      rw [openInd_ltInd_at 0 hn]
      simp only [IndTerm.openInd_bvar, ↓reduceIte, Formula.openInd_eqInd,
        Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or,
        Formula.imp_eq_not_or, IndTerm.openInd_of_isLC hj 0 s_j',
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl s_j',
        θ.remap2_openInd3 hθ (a_i := 2) (a_j := 1) (by decide) (by decide) hj' hj hi,
        θ.remap2_openInd3 hθ (a_i := 2) (a_j := 0) (by decide) (by decide) hj' hj hi]
      rfl)
  exact CtxNoRingQ.mp hAx (CtxNoRingQ.mp hAx he hlt_j') hne

theorem bPHPItem5_elim {Γ : List (Formula R)} {θ : RingTerm R} {m n s_j s_i s_i' : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC)
    (hj : s_j.IsLC) (hi : s_i.IsLC) (hi' : s_i'.IsLC)
    (h5 : TPCCtx R Γ (bPHPItem5 θ m n))
    (hlt_j : TPCCtx R Γ (.ltInd s_j n))
    (hlt_i : TPCCtx R Γ (.ltInd s_i m)) (hlt_i' : TPCCtx R Γ (.ltInd s_i' m))
    (hne : TPCCtx R Γ ((Formula.eqInd s_i s_i').not)) :
    TPCCtx R Γ ((Formula.eqRing (θ.inst2 s_i s_j) (.zero R)).or
      (.eqRing (θ.inst2 s_i' s_j) (.zero R))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have ha0 := CtxNoRingQ.forallInd_elim hAx 0 hj (bPHPItem5_isLC hθ hm hn) h5
  have ha : TPCCtx R Γ
      ((Formula.ltInd s_j n).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
            (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
              ((Formula.eqRing ((θ.remap2 0 1 2).openInd 2 s_j) (.zero R)).or
                (.eqRing ((θ.remap2 0 0 2).openInd 2 s_j) (.zero R))))))))) :=
    ha0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) n).openInd 0 s_j).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 s_j).imp
          (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 2 s_j).imp _)))) = _
      rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hm, openInd_ltInd_at 2 hm]
      simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
        Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 2) s_j])
  have hb := CtxNoRingQ.mp hAx ha hlt_j
  have hc0 := CtxNoRingQ.forallInd_elim hAx 0 hi hb.2.1 hb
  have hc : TPCCtx R Γ
      ((Formula.ltInd s_i m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
          (((Formula.eqInd s_i (.bvar 0)).not).imp
            ((Formula.eqRing (((θ.remap2 0 1 2).openInd 2 s_j).openInd 1 s_i) (.zero R)).or
              (.eqRing (((θ.remap2 0 0 2).openInd 2 s_j).openInd 1 s_i) (.zero R))))))) :=
    hc0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) m).openInd 0 s_i).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 s_i).imp _)) = _
      rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hm]
      simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
        Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) s_i])
  have hd := CtxNoRingQ.mp hAx hc hlt_i
  have he0 := CtxNoRingQ.forallInd_elim hAx 0 hi' hd.2.1 hd
  have he : TPCCtx R Γ
      ((Formula.ltInd s_i' m).imp
        (((Formula.eqInd s_i s_i').not).imp
          ((Formula.eqRing (θ.inst2 s_i s_j) (.zero R)).or
            (.eqRing (θ.inst2 s_i' s_j) (.zero R))))) :=
    he0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) m).openInd 0 s_i').imp _ = _
      rw [openInd_ltInd_at 0 hm]
      simp only [IndTerm.openInd_bvar, ↓reduceIte, Formula.openInd_eqInd,
        Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or,
        Formula.imp_eq_not_or, IndTerm.openInd_of_isLC hi 0 s_i',
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl s_i',
        θ.remap2_openInd3 hθ (a_i := 1) (a_j := 2) (by decide) (by decide) hi' hi hj,
        θ.remap2_openInd3 hθ (a_i := 0) (a_j := 2) (by decide) (by decide) hi' hi hj]
      rfl)
  exact CtxNoRingQ.mp hAx (CtxNoRingQ.mp hAx he hlt_i') hne

/-- From items 2 and 3 of `bPHP(θ, m, n)`, `TPCCtx R` proves
$\sum_{i < m} \sum_{j < n} \theta(i, j) = \rho(m)$. -/
theorem pigeon_doubleSum_eq_rho {Γ : List (Formula R)} {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC)
    (h2 : TPCCtx R Γ (bPHPItem2 θ m n))
    (h3 : TPCCtx R Γ (bPHPItem3 θ m n)) :
    TPCCtx R Γ (.eqRing (.bigSum 0 m (.bigSum 0 n θ)) (rhoTerm R m)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := h2.1
  refine bigSum_congr_of_fresh 0 0 hΓ hm ⟨IndTerm.isLCAt_of_isLC hn 1, hθ⟩
    (RingTerm.const_isLCAt (1 : R) 1 0) ∅ fun i_p _ ↦ ?_
  simp only [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hn 0 (.fvar i_p),
    RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar i_p)]
  let Γ₁ := (Formula.ltInd (.fvar i_p) m) :: Γ
  have hΓ₁ : ∀ ψ ∈ Γ₁, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar i_p) trivial hm, hΓ⟩
  have hlt_i : TPCCtx R Γ₁ (.ltInd (.fvar i_p) m) := CtxNoRingQ.hyp hΓ₁ List.mem_cons_self
  have h2_w := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ₁ h2
  have h3_w := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ₁ h3
  -- Instantiate `h2` at `s_i := .fvar i_p`:
  have h2_i := CtxNoRingQ.forallInd_elim hAx 0 (s := .fvar i_p) trivial
    (bPHPItem2_isLC hθ hm hn) h2_w
  have hop2 : (((Formula.ltInd (.bvar 0) m).imp
      (.existsInd 0 ((Formula.ltInd (.bvar 0) n).and (.eqRing θ (.one R))))).openInd
        0 (.fvar i_p)) =
      (Formula.ltInd (.fvar i_p) m).imp
        (.existsInd 0 ((Formula.ltInd (.bvar 0) n).and
          (.eqRing (θ.openInd 1 (.fvar i_p)) (.one R)))) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar i_p)).imp
      (Formula.existsInd 0 (((Formula.ltInd (.bvar 0) n).openInd 1 (.fvar i_p)).and _)) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le 1) (.fvar i_p)]
  rw [hop2] at h2_i
  have hex_j := CtxNoRingQ.mp hAx h2_i hlt_i
  -- Pick fresh witness `j_w` and eliminate `hex_j`:
  let ex_extra := ({i_p} : Finset ℕ) ∪ θ.freeIndVars ∪ m.freeIndVars ∪ n.freeIndVars
  let j_w := freshVarOfFinset (ex_extra ∪ Γ₁.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hjw_ex, hjw_Γ₁⟩ := notMem_ctx_of_fresh (Γ := Γ₁) (extra := ex_extra)
  have hjw_ip : j_w ≠ i_p := fun h ↦ hjw_ex (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
  have hjw_θ : j_w ∉ θ.freeIndVars :=
    fun h ↦ hjw_ex (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hjw_n : j_w ∉ n.freeIndVars := fun h ↦ hjw_ex (Finset.mem_union_right _ h)
  have hjw_body : j_w ∉ ((Formula.ltInd (.bvar 0) n).and
      (.eqRing (θ.openInd 1 (.fvar i_p)) (.one R))).freeIndVars := by
    intro hm'
    rcases Finset.mem_union.mp hm' with hlt_m | heq_m
    · rw [freeIndVars_ltInd] at hlt_m
      rcases Finset.mem_union.mp hlt_m with hb0 | hn'
      · simp [IndTerm.freeIndVars_bvar] at hb0
      · exact hjw_n hn'
    · rcases Finset.mem_union.mp heq_m with hrow | h1m
      · rcases Finset.mem_union.mp
          (freeIndVars_openInd_subset θ (.fvar i_p) 1 hrow) with hθ' | hip
        · exact hjw_θ hθ'
        · exact hjw_ip (Finset.mem_singleton.mp hip)
      · exact False.elim (Finset.notMem_empty _ (freeIndVars_ringOne R ▸ h1m))
  have hjw_goal : j_w ∉ (Formula.eqRing (.bigSum 0 n (θ.openInd 1 (.fvar i_p)))
      (.one R)).freeIndVars := by
    intro hm'
    rcases Finset.mem_union.mp hm' with hsum_m | h1m
    · rcases Finset.mem_union.mp hsum_m with hn' | hrow
      · exact hjw_n hn'
      · rcases Finset.mem_union.mp
          (freeIndVars_openInd_subset θ (.fvar i_p) 1 hrow) with hθ' | hip
        · exact hjw_θ hθ'
        · exact hjw_ip (Finset.mem_singleton.mp hip)
    · exact False.elim (Finset.notMem_empty _ (freeIndVars_ringOne R ▸ h1m))
  refine CtxNoRingQ.existsInd_elim hAx 0 j_w hex_j.2.1 hjw_Γ₁ hjw_body hjw_goal hex_j ?_
  have hop_jw : (((Formula.ltInd (.bvar 0) n).and
      (.eqRing (θ.openInd 1 (.fvar i_p)) (.one R))).openInd 0 (.fvar j_w)) =
      (Formula.ltInd (.fvar j_w) n).and
        (.eqRing (θ.inst2 (.fvar i_p) (.fvar j_w)) (.one R)) := by
    change Formula.and ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar j_w)) _ = _
    rw [openInd_ltInd_at 0 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, RingTerm.inst2,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar j_w)]
  rw [hop_jw]
  let hypJW : Formula R := (Formula.ltInd (.fvar j_w) n).and
    (.eqRing (θ.inst2 (.fvar i_p) (.fvar j_w)) (.one R))
  have hΓ₂ : ∀ ψ ∈ hypJW :: Γ₁, ψ.IsLC :=
    List.forall_mem_cons.mpr
      ⟨⟨Formula.ltInd_isLC (s₁ := .fvar j_w) trivial hn,
        ⟨θ.inst2_isLC hθ (s_i := .fvar i_p) (s_j := .fvar j_w) trivial trivial,
          RingTerm.one_isLC R⟩⟩, hΓ₁⟩
  have hJW := CtxNoRingQ.hyp (Ax := TPCAxiomNoRingQ R) hΓ₂ List.mem_cons_self
  have hlt_jw := CtxNoRingQ.and_left hAx hJW
  have heq1_jw := CtxNoRingQ.and_right hAx hJW
  have hrow_lc : (θ.openInd 1 (.fvar i_p)).IsLCAt 1 0 :=
    RingTerm.openInd_succ_isLCAt (s := .fvar i_p) trivial 0 hθ
  refine bigSum_single_one_ctx 0 (m := .fvar j_w) trivial hn hrow_lc hlt_jw heq1_jw fun j_q _ ↦ ?_
  let Γ₃ := (Formula.not (.eqInd (.fvar j_q) (.fvar j_w))) ::
    (Formula.ltInd (.fvar j_q) n) :: hypJW :: Γ₁
  have hΓ₃ : ∀ ψ ∈ Γ₃, ψ.IsLC :=
    List.forall_mem_cons.mpr
      ⟨(show (Formula.eqInd (R := R) (.fvar j_q) (.fvar j_w)).IsLC from ⟨trivial, trivial⟩),
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j_q) trivial hn, hΓ₂⟩⟩
  have hor := bPHPItem3_elim hθ hm hn (s_i := .fvar i_p) (s_j := .fvar j_q) (s_j' := .fvar j_w)
    trivial trivial trivial
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hχ))) hΓ₃ h3_w)
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hχ))) hΓ₃ hlt_i)
    (CtxNoRingQ.hyp hΓ₃ (List.mem_cons_of_mem _ List.mem_cons_self))
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))
      hΓ₃ hlt_jw)
    (CtxNoRingQ.hyp hΓ₃ List.mem_cons_self)
  have hθ_iq := θ.inst2_isLC hθ (s_i := .fvar i_p) (s_j := .fvar j_q) trivial trivial
  have hθ_iw := θ.inst2_isLC hθ (s_i := .fvar i_p) (s_j := .fvar j_w) trivial trivial
  refine CtxNoRingQ.or_elim hAx hor
    (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨⟨hθ_iq, RingTerm.zero_isLC R⟩, hΓ₃⟩)
      List.mem_cons_self) ?_
  have hΓ₄ : ∀ ψ ∈ (Formula.eqRing (θ.inst2 (.fvar i_p) (.fvar j_w)) (.zero R)) :: Γ₃, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨⟨hθ_iw, RingTerm.zero_isLC R⟩, hΓ₃⟩
  have h10 := tpc_eqRing_trans
    (tpc_eqRing_symm (CtxNoRingQ.weaken hAx
      (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))
      hΓ₄ heq1_jw))
    (CtxNoRingQ.hyp hΓ₄ List.mem_cons_self)
  exact tpc_eq_of_one_eq_zero hθ_iq (RingTerm.zero_isLC R) h10

/-- From `bPHPItem5 θ m n`, derive `bPHPItem3 θ.swapBVar01 n m` in `TPCCtx R`. -/
theorem bPHPItem3_swap_of_item5 {Γ : List (Formula R)} {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC)
    (h5 : TPCCtx R Γ (bPHPItem5 θ m n)) :
    TPCCtx R Γ (bPHPItem3 θ.swapBVar01 n m) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := h5.1
  have hθ_sw : θ.swapBVar01.IsLCAt 2 0 := RingTerm.swapBVar01_isLCAt hθ
  let ex0 := θ.freeIndVars ∪ m.freeIndVars ∪ n.freeIndVars
  let z0 := freshVarOfFinset (ex0 ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  have hz_lt : ∀ (c w : ℕ),
      w ∈ ex0 ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅ → w < z0 + c := by
    intro c w hw
    have hle := Finset.le_sup (f := (· + 1)) hw
    dsimp only [z0, freshVarOfFinset_eq_sup]; omega
  have hz_Γ : ∀ (c : ℕ), ∀ χ ∈ Γ, (z0 + c) ∉ χ.freeIndVars := fun c χ hχ hm' ↦
    Nat.lt_irrefl _ (hz_lt c _
      (Finset.mem_union_right _ (mem_iff_foldr_freeIndVars.mpr ⟨χ, hχ, hm'⟩)))
  have hz_ex : ∀ (c : ℕ), (z0 + c) ∉ ex0 := fun c hm' ↦
    Nat.lt_irrefl _ (hz_lt c _ (Finset.mem_union_left _ hm'))
  have hsw_sub : ∀ (w : RingTerm R) (k : ℕ),
      (RingTerm.swapBVar01.go k w).freeIndVars ⊆ w.freeIndVars := by
    have hs : ∀ (w : IndTerm) (k : ℕ), (w.swapBVar k).freeIndVars ⊆ w.freeIndVars := by
      intro w; induction w with
      | fvar _ => intro _ _ h; exact h
      | bvar j => intro k; dsimp only [IndTerm.swapBVar_fvar, IndTerm.swapBVar_bvar,
        IndTerm.swapBVar_app]; split_ifs <;> simp [IndTerm.freeIndVars_bvar]
      | app _ _ _ ih =>
        intro k v hv; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ih r k hr⟩
    intro w; induction w with
    | fvar _ | bvar _ => intro _ _ h; exact h
    | oracle s => intro k; exact hs s k
    | app _ _ args =>
      intro k v hv; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hs (args r) k hr⟩
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro k v hv; rcases Finset.mem_union.mp hv with hL | hR
      · exact Finset.mem_union_left _ (ih₁ k hL)
      · exact Finset.mem_union_right _ (ih₂ k hR)
    | neg _ ih => intro k; exact ih k
    | bigSum _ bd _ ih =>
      intro k v hv; rcases Finset.mem_union.mp hv with hL | hR
      · exact Finset.mem_union_left _ (hs bd k hL)
      · exact Finset.mem_union_right _ (ih (k + 1) hR)
  have hsw_fv : θ.swapBVar01.freeIndVars = θ.freeIndVars := by
    apply Finset.Subset.antisymm (hsw_sub θ 0)
    have hs_inv : ∀ (x : IndTerm) (k : ℕ), (x.swapBVar k).swapBVar k = x := by
      intro x; induction x with
      | fvar _ => intro _; rfl
      | bvar j =>
        intro k; by_cases h1 : j = k
        · subst h1; simp [IndTerm.swapBVar_bvar]
        · by_cases h2 : j = k + 1
          · subst h2; simp [IndTerm.swapBVar_bvar]
          · simp [IndTerm.swapBVar_bvar, h1, h2]
      | app _ _ _ ih => intro k; simp [IndTerm.swapBVar_app, fun r ↦ ih r k]
    have hinv : ∀ (w : RingTerm R) (k : ℕ),
        RingTerm.swapBVar01.go k (RingTerm.swapBVar01.go k w) = w := by
      intro w; induction w with
      | fvar _ | bvar _ => intro _; rfl
      | oracle s => intro k; simp [RingTerm.swapBVar01_go_oracle, hs_inv s k]
      | app _ _ args => intro k; simp [RingTerm.swapBVar01_go_app, fun r ↦ hs_inv (args r) k]
      | add _ _ ih₁ ih₂ => intro k; simp [RingTerm.swapBVar01_go_add, ih₁ k, ih₂ k]
      | neg _ ih => intro k; simp [RingTerm.swapBVar01_go_neg, ih k]
      | mul _ _ ih₁ ih₂ => intro k; simp [RingTerm.swapBVar01_go_mul, ih₁ k, ih₂ k]
      | bigSum _ bd _ ih => intro k; simp [RingTerm.swapBVar01_go_bigSum, hs_inv bd k,
        ih (k + 1)]
    intro v hv
    have hsub := hsw_sub θ.swapBVar01 0
    dsimp only [RingTerm.swapBVar01_eq_go_zero] at hsub ⊢
    rw [hinv θ 0] at hsub
    exact hsub hv
  -- In context `Δ := [z1 ≠ z2, z2 < m, z1 < m, z0 < n] ++ Γ`, deduce the swapped disjunction via
  -- `bPHPItem5_elim`:
  let vj := z0
  let vi1 := z0 + 1
  let vi2 := z0 + 2
  let Δ := (Formula.not (.eqInd (.fvar vi1) (.fvar vi2))) ::
    (Formula.ltInd (.fvar vi2) m) :: (Formula.ltInd (.fvar vi1) m) ::
    (Formula.ltInd (.fvar vj) n) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr
      ⟨(show (Formula.eqInd (R := R) (.fvar vi1) (.fvar vi2)).IsLC from ⟨trivial, trivial⟩),
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi2) trivial hm,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi1) trivial hm,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vj) trivial hn, hΓ⟩⟩⟩⟩
  have hor := bPHPItem5_elim hθ hm hn (s_j := .fvar vj) (s_i := .fvar vi1) (s_i' := .fvar vi2)
    trivial trivial trivial
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))) hΔ h5)
    (CtxNoRingQ.hyp hΔ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    (CtxNoRingQ.hyp hΔ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (CtxNoRingQ.hyp hΔ (List.mem_cons_of_mem _ List.mem_cons_self))
    (CtxNoRingQ.hyp hΔ List.mem_cons_self)
  dsimp only [RingTerm.inst2] at hor
  rw [← swapBVar01_openInd_comm (t := θ) (u₁ := .fvar vi1) (u₂ := .fvar vj) trivial trivial,
    ← swapBVar01_openInd_comm (t := θ) (u₁ := .fvar vi2) (u₂ := .fvar vj) trivial trivial] at hor
  have himp3 := CtxNoRingQ.imp_intro (CtxNoRingQ.imp_intro hor)
  -- Generalize `vi2`, `vi1`, `vj` into `bPHPItem3 θ.swapBVar01 n m`:
  let body2 : Formula R :=
    (Formula.ltInd (.bvar 0) m).imp
      (((Formula.eqInd (.fvar vi1) (.bvar 0)).not).imp
        ((Formula.eqRing (((θ.swapBVar01.remap2 0 2 1).openInd 2 (.fvar vj)).openInd 1 (.fvar vi1))
            (.zero R)).or
          (.eqRing (((θ.swapBVar01.remap2 0 2 0).openInd 2 (.fvar vj)).openInd 1 (.fvar vi1))
            (.zero R))))
  have hb2_lc : body2.IsLCAt 1 0 := by
    have hr1 := (θ.swapBVar01.remap2_isLCAt3 hθ_sw (a_i := 2) (a_j := 1) (by decide) (by decide))
    have hr0 := (θ.swapBVar01.remap2_isLCAt3 hθ_sw (a_i := 2) (a_j := 0) (by decide) (by decide))
    exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨trivial, Nat.zero_lt_one⟩,
        ⟨⟨RingTerm.openInd_isLCAt (RingTerm.openInd_isLCAt hr1 trivial) trivial,
            RingTerm.const_isLCAt 0 1 0⟩,
          ⟨RingTerm.openInd_isLCAt (RingTerm.openInd_isLCAt hr0 trivial) trivial,
            RingTerm.const_isLCAt 0 1 0⟩⟩⟩⟩
  have hop_vi2 : body2.openInd 0 (.fvar vi2) =
      (Formula.ltInd (.fvar vi2) m).imp
        (((Formula.eqInd (.fvar vi1) (.fvar vi2)).not).imp
          ((Formula.eqRing (θ.swapBVar01.inst2 (.fvar vj) (.fvar vi1)) (.zero R)).or
            (.eqRing (θ.swapBVar01.inst2 (.fvar vj) (.fvar vi2)) (.zero R)))) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi2)).imp _ = _
    rw [openInd_ltInd_at 0 hm]
    simp only [IndTerm.openInd_fvar, IndTerm.openInd_bvar, ↓reduceIte, Formula.openInd_eqInd,
      Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar vi2),
      θ.swapBVar01.remap2_openInd3 hθ_sw (a_i := 2) (a_j := 1) (by decide) (by decide)
        (u₀ := .fvar vi2) (u₁ := .fvar vi1) (u₂ := .fvar vj) trivial trivial trivial,
      θ.swapBVar01.remap2_openInd3 hθ_sw (a_i := 2) (a_j := 0) (by decide) (by decide)
        (u₀ := .fvar vi2) (u₁ := .fvar vi1) (u₂ := .fvar vj) trivial trivial trivial]
    rfl
  have hvi2_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vi1) m) ::
      (Formula.ltInd (.fvar vj) n) :: Γ, vi2 ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, IndTerm.freeIndVars_fvar, Finset.mem_union,
      Finset.mem_singleton] at hm'
      rcases hm' with h | h; · omega
      · exact hz_ex 2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · rcases List.mem_cons.mp hχ' with rfl | hχ''
      · simp only [freeIndVars_ltInd, IndTerm.freeIndVars_fvar, Finset.mem_union,
        Finset.mem_singleton] at hm'
        rcases hm' with h | h; · omega
        · exact hz_ex 2 (Finset.mem_union_right _ h)
      · exact hz_Γ 2 χ hχ'' hm'
  have hvi2_b2 : vi2 ∉ body2.freeIndVars := by
    intro hm'
    simp only [body2, Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.freeIndVars_fvar,
      IndTerm.freeIndVars_bvar, Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_or, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hm'
    rcases hm' with hm_v | (h12 | (hr1 | hr0))
    · exact hz_ex 2 (Finset.mem_union_left _ (Finset.mem_union_right _ hm_v))
    · omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 1 hr1) with hr1' | h1
      · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr1') with hr1'' | h0
        · rw [RingTerm.remap2_freeIndVars, hsw_fv] at hr1''
          exact hz_ex 2 (Finset.mem_union_left _ (Finset.mem_union_left _ hr1''))
        · simp [IndTerm.freeIndVars_fvar] at h0; omega
      · simp [IndTerm.freeIndVars_fvar] at h1; omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 1 hr0) with hr0' | h1
      · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr0') with hr0'' | h0
        · rw [RingTerm.remap2_freeIndVars, hsw_fv] at hr0''
          exact hz_ex 2 (Finset.mem_union_left _ (Finset.mem_union_left _ hr0''))
        · simp [IndTerm.freeIndVars_fvar] at h0; omega
      · simp [IndTerm.freeIndVars_fvar] at h1; omega
  have hg2 := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vi2 hb2_lc
    hvi2_ctx hvi2_b2 (hop_vi2 ▸ himp3))
  let body1 : Formula R :=
    (Formula.ltInd (.bvar 0) m).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
          ((Formula.eqRing ((θ.swapBVar01.remap2 0 2 1).openInd 2 (.fvar vj)) (.zero R)).or
            (.eqRing ((θ.swapBVar01.remap2 0 2 0).openInd 2 (.fvar vj)) (.zero R))))))
  have hb1_lc : body1.IsLCAt 1 0 := by
    have hr1 := (θ.swapBVar01.remap2_isLCAt3 hθ_sw (a_i := 2) (a_j := 1) (by decide) (by decide))
    have hr0 := (θ.swapBVar01.remap2_isLCAt3 hθ_sw (a_i := 2) (a_j := 0) (by decide) (by decide))
    exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hm 2),
          IndTerm.const_isLCAt 1 2⟩,
        ⟨⟨(bvar_isLCAt (by decide)), (bvar_isLCAt (by decide))⟩,
          ⟨⟨RingTerm.openInd_isLCAt hr1 trivial, RingTerm.const_isLCAt 0 2 0⟩,
            ⟨RingTerm.openInd_isLCAt hr0 trivial, RingTerm.const_isLCAt 0 2 0⟩⟩⟩⟩⟩
  have hop_vi1 : body1.openInd 0 (.fvar vi1) =
      (Formula.ltInd (.fvar vi1) m).imp (.forallInd 0 body2) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi1)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 (.fvar vi1)).imp _)) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hm]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or, body2,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar vi1)]
  have hvi1_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vj) n) :: Γ, vi1 ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, IndTerm.freeIndVars_fvar, Finset.mem_union,
      Finset.mem_singleton] at hm'
      rcases hm' with h | h; · omega
      · exact hz_ex 1 (Finset.mem_union_right _ h)
    · exact hz_Γ 1 χ hχ' hm'
  have hvi1_b1 : vi1 ∉ body1.freeIndVars := by
    intro hm'
    simp only [body1, Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.freeIndVars_bvar,
      Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union] at hm'
    rcases hm' with hm_v | (hm_v | (hr1 | hr0))
    · exact hz_ex 1 (Finset.mem_union_left _ (Finset.mem_union_right _ hm_v))
    · exact hz_ex 1 (Finset.mem_union_left _ (Finset.mem_union_right _ hm_v))
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr1) with hr1' | h0
      · rw [RingTerm.remap2_freeIndVars, hsw_fv] at hr1'
        exact hz_ex 1 (Finset.mem_union_left _ (Finset.mem_union_left _ hr1'))
      · simp [IndTerm.freeIndVars_fvar] at h0; omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr0) with hr0' | h0
      · rw [RingTerm.remap2_freeIndVars, hsw_fv] at hr0'
        exact hz_ex 1 (Finset.mem_union_left _ (Finset.mem_union_left _ hr0'))
      · simp [IndTerm.freeIndVars_fvar] at h0; omega
  have hg1 := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vi1 hb1_lc
    hvi1_ctx hvi1_b1 (hop_vi1 ▸ hg2))
  have hb0_lc : _ := bPHPItem3_isLC hθ_sw hn hm
  have hop_vj : (((Formula.ltInd (.bvar 0) n).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
          (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
            ((Formula.eqRing (θ.swapBVar01.remap2 0 2 1) (.zero R)).or
              (.eqRing (θ.swapBVar01.remap2 0 2 0) (.zero R))))))))).openInd 0 (.fvar vj)) =
      (Formula.ltInd (.fvar vj) n).imp (.forallInd 0 body1) := by
    change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar vj)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 (.fvar vj)).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 2 (.fvar vj)).imp _)))) = _
    rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hm, openInd_ltInd_at 2 hm]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or, body1,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 2) (.fvar vj)]
  have hvj_b0 : vj ∉ (bPHPItem3 θ.swapBVar01 n m).freeIndVars := by
    intro hm'
    simp only [bPHPItem3, Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.freeIndVars_bvar,
      Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, RingTerm.remap2_freeIndVars,
      hsw_fv] at hm'
    rcases hm' with hn_v | (hm_v | (hm_v | (hθ' | hθ')))
    · exact hz_ex 0 (Finset.mem_union_right _ hn_v)
    · exact hz_ex 0 (Finset.mem_union_left _ (Finset.mem_union_right _ hm_v))
    · exact hz_ex 0 (Finset.mem_union_left _ (Finset.mem_union_right _ hm_v))
    · exact hz_ex 0 (Finset.mem_union_left _ (Finset.mem_union_left _ hθ'))
    · exact hz_ex 0 (Finset.mem_union_left _ (Finset.mem_union_left _ hθ'))
  exact CtxNoRingQ.forallInd_intro hAx 0 vj hb0_lc (hz_Γ 0) hvj_b0 (hop_vj ▸ hg1)

/-- **Proposition `pro:bPHP_TPCR`** (`BA-SoS-full-version.tex:1505-1531`, in `TPCNoRingQProvable`):
over any commutative ring `R`, `TPCNoRingQProvable R` proves that if $\rho(m) \neq \rho(n)$ then
$\mathrm{bPHP}(\theta, m, n)$ is false. -/
theorem bPHP_refute_tpcNoRingQ {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) :
    TPCNoRingQProvable R
      (((Formula.eqRing (rhoTerm R m) (rhoTerm R n)).not).imp ((bPHP θ m n).not)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hneq_lc : (Formula.not (.eqRing (rhoTerm R m) (rhoTerm R n))).IsLC :=
    ⟨rhoTerm_isLC R hm, rhoTerm_isLC R hn⟩
  have hbphp_lc : (bPHP θ m n).IsLC := bPHP_isLC hθ hm hn
  refine CtxNoRingQ.toFOL (CtxNoRingQ.imp_intro (CtxNoRingQ.not_intro hAx ?_))
  let Γ : List (Formula R) := [bPHP θ m n, (Formula.eqRing (rhoTerm R m) (rhoTerm R n)).not]
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨hbphp_lc, List.forall_mem_singleton.mpr hneq_lc⟩
  have hB : TPCCtx R Γ (bPHP θ m n) := CtxNoRingQ.hyp hΓ List.mem_cons_self
  have hneq : TPCCtx R Γ ((Formula.eqRing (rhoTerm R m) (rhoTerm R n)).not) :=
    CtxNoRingQ.hyp hΓ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1234 := CtxNoRingQ.and_left hAx hB
  have h123 := CtxNoRingQ.and_left hAx h1234
  have h12 := CtxNoRingQ.and_left hAx h123
  have h2 := CtxNoRingQ.and_right hAx h12
  have h3 := CtxNoRingQ.and_right hAx h123
  have h4 := CtxNoRingQ.and_right hAx h1234
  have h5 := CtxNoRingQ.and_right hAx hB
  have hrow := pigeon_doubleSum_eq_rho hθ hm hn h2 h3
  have hcol := pigeon_doubleSum_eq_rho (RingTerm.swapBVar01_isLCAt hθ) hn hm h4
    (bPHPItem3_swap_of_item5 hθ hm hn h5)
  have hcomm := bigSum_comm_provable 0 0 hΓ hm hn hθ
  have hrho_eq : TPCCtx R Γ (.eqRing (rhoTerm R m) (rhoTerm R n)) :=
    tpc_eqRing_trans (tpc_eqRing_symm hrow) (tpc_eqRing_trans hcomm hcol)
  exact CtxNoRingQ.exfalso hAx hrho_eq hneq (Formula.falsum_isLC R)

/-- **Proposition `pro:bPHP_TPCR`** (`BA-SoS-full-version.tex:1505-1531`):
$\mathsf{TPC}_{\mathcal{R}}$ proves $(\rho(m) \neq \rho(n)) \to \neg \mathrm{bPHP}(\theta, m,
  n)$. -/
theorem bPHP_refute_tpc {θ : RingTerm R} {m n : IndTerm}
    (hθ : θ.IsLCAt 2 0) (hm : m.IsLC) (hn : n.IsLC) :
    TPCProvable R
      (((Formula.eqRing (rhoTerm R m) (rhoTerm R n)).not).imp ((bPHP θ m n).not)) :=
  (bPHP_refute_tpcNoRingQ hθ hm hn).toTPCProvable

end BijectivePHPProofs

/-! ### 3. Syntactic Characterization Lemmas for `bPHP` -/

/-- Syntactic representation of `RingTerm.inst2` via nested `openInd`. -/
theorem RingTerm.inst2_eq_openInd {R : Type*} (θ : RingTerm R) (s_i s_j : IndTerm) :
    θ.inst2 s_i s_j = (θ.openInd 1 s_i).openInd 0 s_j := rfl

/-- Syntactic characterization of `bPHPItem1`. -/
theorem bPHPItem1_eq_forallInd {R : Type*} [Zero R] [One R] (θ : RingTerm R) (m n : IndTerm) :
    bPHPItem1 θ m n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          ((Formula.eqRing θ (.zero R)).or (.eqRing θ (.one R)))))) := rfl

/-- Syntactic characterization of `bPHPItem2`. -/
theorem bPHPItem2_eq_forallInd {R : Type*} [One R] (θ : RingTerm R) (m n : IndTerm) :
    bPHPItem2 θ m n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (.existsInd 0 ((Formula.ltInd (.bvar 0) n).and (.eqRing θ (.one R))))) := rfl

/-- Syntactic characterization of `bPHPItem3`. -/
theorem bPHPItem3_eq_forallInd {R : Type*} [Zero R] (θ : RingTerm R) (m n : IndTerm) :
    bPHPItem3 θ m n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
            (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
              ((Formula.eqRing (θ.remap2 0 2 1) (.zero R)).or
                (.eqRing (θ.remap2 0 2 0) (.zero R))))))))) := rfl

/-- Syntactic characterization of `bPHPItem4` via `bPHPItem2` and `swapBVar01`. -/
theorem bPHPItem4_eq_bPHPItem2 {R : Type*} [One R] (θ : RingTerm R) (m n : IndTerm) :
    bPHPItem4 θ m n = bPHPItem2 θ.swapBVar01 n m := rfl

/-- Syntactic characterization of `bPHPItem5`. -/
theorem bPHPItem5_eq_forallInd {R : Type*} [Zero R] (θ : RingTerm R) (m n : IndTerm) :
    bPHPItem5 θ m n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) n).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
          (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
            (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
              ((Formula.eqRing (θ.remap2 0 1 2) (.zero R)).or
                (.eqRing (θ.remap2 0 0 2) (.zero R))))))))) := rfl

end Papers.arxiv_2105_07531
