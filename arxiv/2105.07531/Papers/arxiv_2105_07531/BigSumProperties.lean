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

public import Papers.arxiv_2105_07531.FirstOrderDeduction

/-!
# Big-Sum Properties & Natural Homomorphism Term in $\mathsf{TPC}_{\mathcal{R}}$ (§4)

This module formalizes **Lemma `lem:sum_properties`** (items 1--4,
`BA-SoS-full-version.tex:1427-1460`) and the natural homomorphism term $\rho(n) := \sum_{j < n} 1$
(`BA-SoS-full-version.tex:1462-1464`) inside the ring-quantifier-free theory `TPCNoRingQProvable R`
over an arbitrary commutative ring `R`.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.Formula.leInd`: pure-index order relation `s₁ ≤ s₂`.
* `Papers.arxiv_2105_07531.RingTerm.swapBVar01`: bound-index swap for double sums.
* `Papers.arxiv_2105_07531.rhoTerm`: $\rho(n) := \sum_{j < n} 1$ (`BA-SoS-full-version.tex:1463`).

## Main results

* `Papers.arxiv_2105_07531.bigSum_congr_provable`,
  `Papers.arxiv_2105_07531.bigSum_congr_of_fresh`: pointwise congruence of `bigSum` on `[0, n)`.
* `Papers.arxiv_2105_07531.bigSum_add_provable`: Lemma `lem:sum_properties`, Item 1.
* `Papers.arxiv_2105_07531.bigSum_mul_right_provable`,
  `Papers.arxiv_2105_07531.bigSum_mul_left_provable`: Lemma `lem:sum_properties`, Item 2.
* `Papers.arxiv_2105_07531.bigSum_comm_provable`: Lemma `lem:sum_properties`, Item 3.
* `Papers.arxiv_2105_07531.bigSum_single_eq_ctx`,
  `Papers.arxiv_2105_07531.bigSum_single_one_ctx`,
  `Papers.arxiv_2105_07531.bigSum_single_one_provable`: Lemma `lem:sum_properties`, Item 4.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 0. Pure-Syntax Locally-Nameless Helpers -/

/-- Index inequality `s₁ ≤ s₂` encoded as `s₁ < s₂ + 1` (pure-index formula). -/
@[expose] def Formula.leInd (R : Type*) (s₁ s₂ : IndTerm) : Formula R :=
  .ltInd s₁ (.succ s₂)


/-- Syntactic representation of `Formula.leInd` as `s₁ < s₂ + 1`. -/
theorem Formula.leInd_eq_ltInd_succ (R : Type*) (s₁ s₂ : IndTerm) :
    Formula.leInd R s₁ s₂ = .ltInd s₁ (.succ s₂) := rfl

theorem Formula.leInd_isLC {R : Type*} {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
    (Formula.leInd R s₁ s₂).IsLC :=
  ⟨IndTerm.ltChar_isLC h₁ (IndTerm.succ_isLC h₂), IndTerm.one_isLC⟩

theorem Formula.ltInd_isLC {R : Type*} {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
    (Formula.ltInd (R := R) s₁ s₂).IsLC :=
  ⟨IndTerm.ltChar_isLC h₁ h₂, IndTerm.one_isLC⟩

theorem IndTerm.isLCAt_of_isLC {s : IndTerm} (hs : s.IsLC) (d : ℕ) : s.IsLCAt d :=
  IndTerm.isLCAt_mono hs (Nat.zero_le d)

theorem IndTerm.openInd_of_isLC {s : IndTerm} (hs : s.IsLC) (k : ℕ) (u : IndTerm) :
    s.openInd k u = s :=
  IndTerm.openInd_of_isLCAt hs (Nat.zero_le k) u

theorem RingTerm.isLCAt_mono_ind {R : Type*} {t : RingTerm R} {d₁ d₂ : ℕ}
    (ht : t.IsLCAt d₁ 0) (hle : d₁ ≤ d₂) : t.IsLCAt d₂ 0 :=
  RingTerm.isLCAt_mono ht hle le_rfl

theorem RingTerm.openInd_succ_isLCAt {R : Type*} {t : RingTerm R} {s : IndTerm}
    (hs : s.IsLC) :
    ∀ (d : ℕ), t.IsLCAt (d + 2) 0 → (t.openInd (d + 1) s).IsLCAt (d + 1) 0 := by
  intro d ht
  exact RingTerm.openInd_isLCAt ht (IndTerm.isLCAt_of_isLC hs (d + 1))

theorem mem_iff_foldr_freeIndVars {R : Type*} {Γ : List (Formula R)} {v : ℕ} :
    v ∈ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅ ↔ ∃ χ ∈ Γ, v ∈ χ.freeIndVars := by
  induction Γ with
  | nil => simp
  | cons ψ Δ ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hψ ↦ ⟨ψ, Or.inl rfl, hψ⟩)
        (fun ⟨χ, hχ, hv⟩ ↦ ⟨χ, Or.inr hχ, hv⟩),
      fun ⟨χ, hχ, hv⟩ ↦ hχ.elim (fun h ↦ Or.inl (h ▸ hv)) (fun h ↦ Or.inr ⟨χ, h, hv⟩)⟩

theorem notMem_ctx_of_fresh {R : Type*} {Γ : List (Formula R)} {extra : Finset ℕ} :
    let j := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
    (j ∉ extra) ∧ (∀ χ ∈ Γ, j ∉ χ.freeIndVars) := by
  have hj := freshVarOfFinset_notMem (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  exact ⟨fun hm ↦ hj (Finset.mem_union_left _ hm),
    fun χ hχ hm ↦ hj (Finset.mem_union_right _ (mem_iff_foldr_freeIndVars.mpr ⟨χ, hχ, hm⟩))⟩

theorem freeIndVars_ltInd {R : Type*} (s₁ s₂ : IndTerm) :
    (Formula.ltInd (R := R) s₁ s₂).freeIndVars = s₁.freeIndVars ∪ s₂.freeIndVars := by
  ext v
  simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.freeIndVars_eqInd,
    IndTerm.freeIndVars_app, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ Or.inl (h.elim (fun h₁ ↦ ⟨⟨0, by decide⟩, h₁⟩)
    (fun h₂ ↦ ⟨⟨1, by decide⟩, h₂⟩))⟩
  rintro (⟨r, hr⟩ | ⟨r, hr⟩)
  · by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte] at hr; exact Or.inl hr
    · simp only [hr0, ↓reduceIte] at hr; exact Or.inr hr
  · exact Fin.elim0 r

private theorem freeIndVars_succ (s : IndTerm) :
    (IndTerm.succ s).freeIndVars = s.freeIndVars := by
  ext v
  simp only [IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, IndTerm.freeIndVars_app, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hv ↦ ⟨⟨0, by decide⟩, hv⟩⟩
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte] at hr; exact hr
  · simp [hr0, IndTerm.freeIndVars_app] at hr

theorem freeIndVars_leInd {R : Type*} (s₁ s₂ : IndTerm) :
    (Formula.leInd R s₁ s₂).freeIndVars = s₁.freeIndVars ∪ s₂.freeIndVars := by
  rw [Formula.leInd, freeIndVars_ltInd, freeIndVars_succ]

theorem openInd_ltInd_bvar0 {R : Type*} {n u : IndTerm} (hn : n.IsLC) :
    (Formula.ltInd (R := R) (.bvar 0) n).openInd 0 u = .ltInd u n := by
  simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd, IndTerm.openInd_app]
  congr 1
  · congr 1; funext r; by_cases hr : r.val = 0
    · simp [hr, IndTerm.openInd_bvar]
    · simp [hr, IndTerm.openInd_of_isLC hn 0 u]
  · congr 1; funext x; exact Fin.elim0 x

theorem openInd_leInd_bvar0 {R : Type*} {n u : IndTerm} (hn : n.IsLC) :
    (Formula.leInd R (.bvar 0) n).openInd 0 u = .leInd R u n := by
  simp only [Formula.leInd, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
    IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, Formula.openInd_eqInd, IndTerm.openInd_app]
  congr 1
  · congr 1; funext j; by_cases hj : j.val = 0
    · simp [hj, IndTerm.openInd_bvar]
    · simp only [hj, ↓reduceIte,
      IndTerm.openInd_app]; congr 1; funext r; by_cases hr : r.val = 0
      · simp [hr, IndTerm.openInd_of_isLC hn 0 u]
      · simp only [hr, ↓reduceIte, IndTerm.openInd_app]; congr 1; funext x; exact Fin.elim0 x
  · congr 1; funext x; exact Fin.elim0 x

/-- Swap bound index variables `k` and `k + 1` in an `IndTerm`. -/
@[expose] def IndTerm.swapBVar (k : ℕ) : IndTerm → IndTerm
  | .fvar i => .fvar i
  | .bvar j => if j = k then .bvar (k + 1) else if j = k + 1 then .bvar k else .bvar j
  | .app a f args => .app a f fun j ↦ (args j).swapBVar k

/-- Auxiliary depth-tracked bound-index swap for `RingTerm.swapBVar01`. -/
@[expose] def RingTerm.swapBVar01.go {R : Type*} (k : ℕ) : RingTerm R → RingTerm R
  | .fvar y => .fvar y
  | .bvar j => .bvar j
  | .oracle s => .oracle (s.swapBVar k)
  | .app a f args => .app a f fun j ↦ (args j).swapBVar k
  | .add t₁ t₂ => .add (RingTerm.swapBVar01.go k t₁) (RingTerm.swapBVar01.go k t₂)
  | .neg t => .neg (RingTerm.swapBVar01.go k t)
  | .mul t₁ t₂ => .mul (RingTerm.swapBVar01.go k t₁) (RingTerm.swapBVar01.go k t₂)
  | .bigSum v bound body => .bigSum v (bound.swapBVar k) (RingTerm.swapBVar01.go (k + 1) body)

/-- Swap bound index variables `0` and `1` in a `RingTerm` (for double-sum interchange). -/
@[expose] def RingTerm.swapBVar01 {R : Type*} : RingTerm R → RingTerm R :=
  RingTerm.swapBVar01.go 0


/-- Constructor equation for `IndTerm.swapBVar` on `.fvar`. -/
theorem IndTerm.swapBVar_fvar (k i : ℕ) : (IndTerm.fvar i).swapBVar k = .fvar i := rfl

/-- Constructor equation for `IndTerm.swapBVar` on `.bvar`. -/
theorem IndTerm.swapBVar_bvar (k j : ℕ) :
    (IndTerm.bvar j).swapBVar k =
      if j = k then .bvar (k + 1) else if j = k + 1 then .bvar k else .bvar j := rfl

/-- Constructor equation for `IndTerm.swapBVar` on `.app`. -/
theorem IndTerm.swapBVar_app (k a : ℕ) (f : (Fin a → ℕ) → ℕ) (args : Fin a → IndTerm) :
    (IndTerm.app a f args).swapBVar k = .app a f fun j ↦ (args j).swapBVar k := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.fvar`. -/
theorem RingTerm.swapBVar01_go_fvar {R : Type*} (k y : ℕ) :
    RingTerm.swapBVar01.go k (.fvar y : RingTerm R) = .fvar y := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.bvar`. -/
theorem RingTerm.swapBVar01_go_bvar {R : Type*} (k j : ℕ) :
    RingTerm.swapBVar01.go k (.bvar j : RingTerm R) = .bvar j := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.oracle`. -/
theorem RingTerm.swapBVar01_go_oracle {R : Type*} (k : ℕ) (s : IndTerm) :
    RingTerm.swapBVar01.go k (.oracle s : RingTerm R) = .oracle (s.swapBVar k) := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.app`. -/
theorem RingTerm.swapBVar01_go_app {R : Type*} (k a : ℕ) (f : (Fin a → ℕ) → R)
    (args : Fin a → IndTerm) :
    RingTerm.swapBVar01.go k (.app a f args) = .app a f fun j ↦ (args j).swapBVar k := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.add`. -/
theorem RingTerm.swapBVar01_go_add {R : Type*} (k : ℕ) (t₁ t₂ : RingTerm R) :
    RingTerm.swapBVar01.go k (.add t₁ t₂) =
      .add (RingTerm.swapBVar01.go k t₁) (RingTerm.swapBVar01.go k t₂) := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.neg`. -/
theorem RingTerm.swapBVar01_go_neg {R : Type*} (k : ℕ) (t : RingTerm R) :
    RingTerm.swapBVar01.go k (.neg t) = .neg (RingTerm.swapBVar01.go k t) := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.mul`. -/
theorem RingTerm.swapBVar01_go_mul {R : Type*} (k : ℕ) (t₁ t₂ : RingTerm R) :
    RingTerm.swapBVar01.go k (.mul t₁ t₂) =
      .mul (RingTerm.swapBVar01.go k t₁) (RingTerm.swapBVar01.go k t₂) := rfl

/-- Constructor equation for `RingTerm.swapBVar01.go` on `.bigSum`. -/
theorem RingTerm.swapBVar01_go_bigSum {R : Type*} (k v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    RingTerm.swapBVar01.go k (.bigSum v bd body) =
      .bigSum v (bd.swapBVar k) (RingTerm.swapBVar01.go (k + 1) body) := rfl

/-- Characterization of `RingTerm.swapBVar01` at depth `0`. -/
theorem RingTerm.swapBVar01_eq_go_zero {R : Type*} (t : RingTerm R) :
    t.swapBVar01 = RingTerm.swapBVar01.go 0 t := rfl

theorem RingTerm.swapBVar01_isLCAt {R : Type*} {t : RingTerm R} (ht : t.IsLCAt 2 0) :
    t.swapBVar01.IsLCAt 2 0 := by
  have hs : ∀ (w : IndTerm) (k : ℕ), w.IsLCAt (k + 2) → (w.swapBVar k).IsLCAt (k + 2) := by
    intro w; induction w with
    | fvar _ => intro _ _; trivial
    | bvar j =>
      intro k hj
      dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] at hj
      dsimp only [IndTerm.swapBVar]
      split_ifs <;> dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar,
        IndTerm.isLCAt_app] <;> omega
    | app _ _ _ ih => intro k hw r; exact ih r k (hw r)
  have hgo : ∀ (w : RingTerm R) (k : ℕ), w.IsLCAt (k + 2) 0 →
      (RingTerm.swapBVar01.go k w).IsLCAt (k + 2) 0 := by
    intro w; induction w with
    | fvar _ => intro _ _; trivial
    | bvar j => intro _ hj; exact False.elim (Nat.not_lt_zero j hj)
    | oracle s => intro k hw; exact hs s k hw
    | app _ _ args => intro k hw r; exact hs (args r) k (hw r)
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => intro k hw; exact ⟨ih₁ k hw.1, ih₂ k hw.2⟩
    | neg _ ih => intro k hw; exact ih k hw
    | bigSum _ bound _ ih =>
      intro k hw
      have hw2 : _ := hw.2
      rw [show k + 2 + 1 = (k + 1) + 2 by omega] at hw2
      have hrec := ih (k + 1) hw2
      rw [show (k + 1) + 2 = k + 2 + 1 by omega] at hrec
      exact ⟨hs bound k hw.1, hrec⟩
  exact hgo t 0 ht

theorem swapBVar01_openInd_comm {R : Type*} {t : RingTerm R} {u₁ u₂ : IndTerm}
    (hu₁ : u₁.IsLC) (hu₂ : u₂.IsLC) :
    (t.swapBVar01.openInd 1 u₂).openInd 0 u₁ = (t.openInd 1 u₁).openInd 0 u₂ := by
  have hs : ∀ (w : IndTerm) (k : ℕ),
      ((w.swapBVar k).openInd (k + 1) u₂).openInd k u₁ =
        (w.openInd (k + 1) u₁).openInd k u₂ := by
    intro w; induction w with
    | fvar _ => intro _; rfl
    | bvar j =>
      intro k
      by_cases h1 : j = k
      · subst h1
        have hne : ¬ (j = j + 1) := by omega
        simp only [IndTerm.swapBVar, ↓reduceIte, IndTerm.openInd_bvar, hne]
        exact IndTerm.openInd_of_isLC hu₂ j u₁
      · by_cases h2 : j = k + 1
        · subst h2
          have hne : ¬ (k = k + 1) := by omega
          simp only [IndTerm.swapBVar, h1, ↓reduceIte, IndTerm.openInd_bvar, hne]
          exact (IndTerm.openInd_of_isLC hu₁ k u₂).symm
        · simp [IndTerm.swapBVar, IndTerm.openInd_bvar, h1, h2]
    | app _ _ _ ih => intro k; simp [IndTerm.swapBVar, IndTerm.openInd_app, fun r ↦ ih r k]
  have hgo : ∀ (w : RingTerm R) (k : ℕ),
      ((RingTerm.swapBVar01.go k w).openInd (k + 1) u₂).openInd k u₁ =
        (w.openInd (k + 1) u₁).openInd k u₂ := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _; rfl
    | oracle s => intro k; simp [RingTerm.swapBVar01.go, RingTerm.openInd_oracle, hs s k]
    | app _ _ args =>
      intro k; simp [RingTerm.swapBVar01.go, RingTerm.openInd_app, fun r ↦ hs (args r) k]
    | add _ _ ih₁ ih₂ => intro k; simp [RingTerm.swapBVar01.go, RingTerm.openInd_add, ih₁ k,
      ih₂ k]
    | neg _ ih => intro k; simp [RingTerm.swapBVar01.go, RingTerm.openInd_neg, ih k]
    | mul _ _ ih₁ ih₂ => intro k; simp [RingTerm.swapBVar01.go, RingTerm.openInd_mul, ih₁ k,
      ih₂ k]
    | bigSum _ bound _ ih =>
      intro k; simp [RingTerm.swapBVar01.go, RingTerm.openInd_bigSum, hs bound k, ih (k + 1)]
  exact hgo t 0

private theorem swapBVar01_freeIndVars_sub {R : Type*} (t : RingTerm R) :
    t.swapBVar01.freeIndVars ⊆ t.freeIndVars := by
  have hs : ∀ (w : IndTerm) (k : ℕ), (w.swapBVar k).freeIndVars ⊆ w.freeIndVars := by
    intro w; induction w with
    | fvar _ => intro _; exact fun _ h ↦ h
    | bvar j =>
      intro k; by_cases h1 : j = k <;> by_cases h2 : j = k + 1 <;>
        simp [IndTerm.swapBVar, h1, h2, IndTerm.freeIndVars_bvar]
    | app _ _ _ ih =>
      intro k v hv; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ih r k hr⟩
  have hgo : ∀ (w : RingTerm R) (k : ℕ),
      (RingTerm.swapBVar01.go k w).freeIndVars ⊆ w.freeIndVars := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _; exact fun _ h ↦ h
    | oracle s => intro k; exact hs s k
    | app _ _ args =>
      intro k v hv; obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hs (args r) k hr⟩
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro k v hv; rcases Finset.mem_union.mp hv with hL | hR
      · exact Finset.mem_union_left _ (ih₁ k hL)
      · exact Finset.mem_union_right _ (ih₂ k hR)
    | neg _ ih => intro k; exact ih k
    | bigSum _ bound _ ih =>
      intro k v hv; rcases Finset.mem_union.mp hv with hL | hR
      · exact Finset.mem_union_left _ (hs bound k hL)
      · exact Finset.mem_union_right _ (ih (k + 1) hR)
  exact hgo t 0

private def RingTerm.astDepth {R : Type*} : RingTerm R → ℕ
  | .fvar _ | .bvar _ | .oracle _ | .app _ _ _ => 0
  | .add t₁ t₂ | .mul t₁ t₂ => max t₁.astDepth t₂.astDepth + 1
  | .neg t | .bigSum _ _ t => t.astDepth + 1

private theorem RingTerm.astDepth_openInd {R : Type*} (t : RingTerm R) :
    ∀ (d : ℕ) (u : IndTerm), (t.openInd d u).astDepth = t.astDepth := by
  induction t with
  | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _ _; rfl
  | add _ _ ih₁ ih₂ => intro d u; simp [RingTerm.openInd_add, RingTerm.astDepth, ih₁ d u,
    ih₂ d u]
  | neg _ ih => intro d u; simp [RingTerm.openInd_neg, RingTerm.astDepth, ih d u]
  | mul _ _ ih₁ ih₂ => intro d u; simp [RingTerm.openInd_mul, RingTerm.astDepth, ih₁ d u,
    ih₂ d u]
  | bigSum _ _ _ ih => intro d u; simp [RingTerm.openInd_bigSum, RingTerm.astDepth,
    ih (d + 1) u]

private theorem RingTerm.astDepth_swapBVar01 {R : Type*} (t : RingTerm R) :
    t.swapBVar01.astDepth = t.astDepth := by
  have hgo : ∀ (w : RingTerm R) (k : ℕ), (RingTerm.swapBVar01.go k w).astDepth = w.astDepth := by
    intro w; induction w with
    | fvar _ | bvar _ => intro _; rfl
    | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ => intro k; simp [RingTerm.swapBVar01.go, RingTerm.astDepth, ih₁ k, ih₂ k]
    | neg _ ih => intro k; simp [RingTerm.swapBVar01.go, RingTerm.astDepth, ih k]
    | mul _ _ ih₁ ih₂ => intro k; simp [RingTerm.swapBVar01.go, RingTerm.astDepth, ih₁ k, ih₂ k]
    | bigSum _ _ _ ih => intro k; simp [RingTerm.swapBVar01.go, RingTerm.astDepth, ih (k + 1)]
  exact hgo t 0

/-- Pure-index 0/1 step function $\delta_{<}(k, m) := [m < k] \in \{0, 1\} \subseteq R$ used in the
proof of Lemma `lem:sum_properties` item 4 (`BA-SoS-full-version.tex:1456-1459`). -/
@[expose] def deltaLtTerm (R : Type*) [Zero R] [One R] (s_k s_m : IndTerm) : RingTerm R :=
  .app 2 (fun km ↦ if km 1 < km 0 then (1 : R) else 0)
    (fun r ↦ if r.val = 0 then s_k else s_m)


/-- Syntactic representation of `deltaLtTerm` as a binary `RingTerm.app`. -/
theorem deltaLtTerm_eq_app (R : Type*) [Zero R] [One R] (s_k s_m : IndTerm) :
    deltaLtTerm R s_k s_m =
      .app 2 (fun km ↦ if km 1 < km 0 then (1 : R) else 0)
        (fun r ↦ if r.val = 0 then s_k else s_m) := rfl

theorem deltaLtTerm_isLCAt {R : Type*} [Zero R] [One R] {d : ℕ} {s_k s_m : IndTerm}
    (hk : s_k.IsLCAt d) (hm : s_m.IsLCAt d) : (deltaLtTerm R s_k s_m).IsLCAt d 0 := by
  intro r
  by_cases hr : r.val = 0 <;> simp [hr, hk, hm]

/-- Natural homomorphism term $\rho(n) := \sum_{j < n} 1$ mapping an index term `n` into the ring
sort (`BA-SoS-full-version.tex:1463`). -/
@[expose] def rhoTerm (R : Type*) [One R] (n : IndTerm) : RingTerm R :=
  .bigSum 0 n (.one R)

theorem rhoTerm_isLC (R : Type*) [One R] {n : IndTerm} (hn : n.IsLC) : (rhoTerm R n).IsLC :=
  ⟨hn, RingTerm.const_isLCAt 1 1 0⟩

/-! ### 1. Pointwise Big-Sum Congruence & Lemma `lem:sum_properties` (Items 1--3) -/

section BigSumProperties

variable {R : Type*} [CommRing R]

private theorem hAxLC' : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC :=
  fun _ ha ↦ ha.isLC

private theorem tpcCtx_succ_le_imp_le_and_lt {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {u n : IndTerm} (hu : u.IsLC) (hn : n.IsLC)
    (h : TPCCtx R Γ (.leInd R (.succ u) n)) :
    TPCCtx R Γ ((Formula.leInd R u n).and (.ltInd u n)) := by
  have hpure : TPCCtx R Γ
      ((Formula.leInd R (.succ u) n).imp ((Formula.leInd R u n).and (.ltInd u n))) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨Formula.leInd_isLC (R := R) (IndTerm.succ_isLC hu) hn,
        ⟨Formula.leInd_isLC (R := R) hu hn, Formula.ltInd_isLC (R := R) hu hn⟩⟩
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.imp_eq_not_or, Formula.leInd, Formula.ltInd_eq_eqInd,
      IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and, evalIndTermAt_app,
      Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    let K := evalIndTermAt α.ind [] u
    let N := evalIndTermAt α.ind [] n
    change ¬ ((if K + 1 < N + 1 then 1 else 0) = 1) ∨
      ((if K < N + 1 then 1 else 0) = 1 ∧ (if K < N then 1 else 0) = 1)
    by_cases hlt : K + 1 < N + 1
    · right
      have h1 : K < N + 1 := by omega
      have h2 : K < N := by omega
      simp [h1, h2]
    · left; simp [hlt]
  exact CtxNoRingQ.mp hAxLC' hpure h

private theorem tpcCtx_leInd_refl {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} (hn : n.IsLC) : TPCCtx R Γ (.leInd R n n) := by
  refine tpcCtx_of_pureIndex_valid hΓ (Formula.leInd_isLC hn hn) rfl rfl fun _ α ↦ ?_
  simp only [Formula.leInd, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
    IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
    satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
    Fin.val_one, one_ne_zero, ↓reduceIte]
  have hlt : evalIndTermAt α.ind [] n < evalIndTermAt α.ind [] n + 1 := Nat.lt_succ_self _
  exact ite_eq_left hlt

/-- Pointwise congruence of `bigSum` on `[0, n)`:
`(∀ i, i < n → s(i) = t(i)) ⊢ ∑_{i < n} s(i) = ∑_{i < n} t(i)`. -/
theorem bigSum_congr_provable (v₁ v₂ : ℕ) {Γ : List (Formula R)}
    {n : IndTerm} {s t : RingTerm R}
    (hn : n.IsLC) (hs : s.IsLCAt 1 0) (ht : t.IsLCAt 1 0)
    (hpt : TPCCtx R Γ (.forallInd 0 ((Formula.ltInd (.bvar 0) n).imp (.eqRing s t)))) :
    TPCCtx R Γ (.eqRing (.bigSum v₁ n s) (.bigSum v₂ n t)) := by
  have hΓ := hpt.1
  let extra := n.freeIndVars ∪ s.freeIndVars ∪ t.freeIndVars
  let k := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hk_ex, hk_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := extra)
  have hk_n : k ∉ n.freeIndVars :=
    fun hm ↦ hk_ex (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hk_s : k ∉ s.freeIndVars :=
    fun hm ↦ hk_ex (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  have hk_t : k ∉ t.freeIndVars :=
    fun hm ↦ hk_ex (Finset.mem_union_right _ hm)
  let body : Formula R :=
    (Formula.leInd R (.bvar 0) n).imp
      (.eqRing (.bigSum v₁ (.bvar 0) s) (.bigSum v₂ (.bvar 0) t))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one
        (IndTerm.succ_isLCAt (IndTerm.isLCAt_of_isLC hn 1)),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨Nat.zero_lt_one, RingTerm.isLCAt_mono_ind hs (Nat.le_succ 1)⟩,
        ⟨Nat.zero_lt_one, RingTerm.isLCAt_mono_ind ht (Nat.le_succ 1)⟩⟩⟩
  have hb_ind : body.IsIndPC := .or (.pure rfl) (.eqRing _ _)
  have hk_b : k ∉ body.freeIndVars := by
    simp [body, Formula.imp_eq_not_or, freeIndVars_leInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_or, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, hk_n, hk_s, hk_t]
  have hop_body : ∀ u : IndTerm,
      body.openInd 0 u =
        (Formula.leInd R u n).imp (.eqRing (.bigSum v₁ u s) (.bigSum v₂ u t)) := by
    intro u
    change ((Formula.leInd R (.bvar 0) n).openInd 0 u).imp
      ((Formula.eqRing (.bigSum v₁ (.bvar 0) s) (.bigSum v₂ (.bvar 0) t)).openInd 0 u) = _
    rw [openInd_leInd_bvar0 hn]
    simp [Formula.openInd_eqRing, RingTerm.openInd_bigSum, IndTerm.openInd_bvar,
      RingTerm.openInd_of_isLCAt hs le_rfl u, RingTerm.openInd_of_isLCAt ht le_rfl u]
  have hbase : TPCCtx R Γ (body.openInd 0 .zero) := by
    rw [hop_body .zero]
    refine CtxNoRingQ.imp_intro ?_
    have hΓ₀ := List.forall_mem_cons.mpr ⟨Formula.leInd_isLC (R := R) IndTerm.zero_isLC hn, hΓ⟩
    exact tpc_eqRing_trans (tpc_basic hΓ₀ (.bigSum_zero v₁ hs))
      (tpc_eqRing_symm (tpc_basic hΓ₀ (.bigSum_zero v₂ ht)))
  have hstep : TPCCtx R ((body.openInd 0 (.fvar k)) :: Γ)
      (body.openInd 0 (.succ (.fvar k))) := by
    rw [hop_body (.fvar k), hop_body (.succ (.fvar k))]
    let ihF := (Formula.leInd R (.fvar k) n).imp
      (.eqRing (.bigSum v₁ (.fvar k) s) (.bigSum v₂ (.fvar k) t))
    have hihF : ihF.IsLC :=
      ⟨Formula.leInd_isLC (R := R) (s₁ := .fvar k) trivial hn, ⟨⟨trivial, hs⟩, ⟨trivial, ht⟩⟩⟩
    let hypLe := Formula.leInd R (.succ (.fvar k)) n
    have hhypLe : hypLe.IsLC :=
      Formula.leInd_isLC (R := R) (IndTerm.succ_isLC (s := .fvar k) trivial) hn
    let Γs : List (Formula R) := hypLe :: ihF :: Γ
    have hΓs : ∀ ψ ∈ Γs, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨hhypLe, List.forall_mem_cons.mpr ⟨hihF, hΓ⟩⟩
    refine CtxNoRingQ.imp_intro ?_
    have hboth := tpcCtx_succ_le_imp_le_and_lt hΓs (u := .fvar k) trivial hn
      (CtxNoRingQ.hyp hΓs List.mem_cons_self)
    have hle_k := CtxNoRingQ.and_left hAxLC' hboth
    have hlt_k := CtxNoRingQ.and_right hAxLC' hboth
    have hsum_eq := CtxNoRingQ.mp hAxLC'
      (CtxNoRingQ.hyp (φ := ihF) hΓs (List.mem_cons_of_mem _ List.mem_cons_self)) hle_k
    have hpt_w := CtxNoRingQ.weaken hAxLC'
      (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΓs hpt
    have hpt_k := CtxNoRingQ.forallInd_elim hAxLC' 0 (s := .fvar k)
      (body := (Formula.ltInd (.bvar 0) n).imp (.eqRing s t)) trivial
      ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
          IndTerm.const_isLCAt 1 1⟩, ⟨hs, ht⟩⟩ hpt_w
    have hop_pt : (((Formula.ltInd (.bvar 0) n).imp (.eqRing s t)).openInd 0 (.fvar k)) =
        (Formula.ltInd (.fvar k) n).imp
          (.eqRing (s.openInd 0 (.fvar k)) (t.openInd 0 (.fvar k))) := by
      change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar k)).imp _ = _
      rw [openInd_ltInd_bvar0 hn]; rfl
    rw [hop_pt] at hpt_k
    have hterm_eq := CtxNoRingQ.mp hAxLC' hpt_k hlt_k
    exact tpc_eqRing_trans (tpc_basic hΓs (.bigSum_succ v₁ (s := .fvar k) trivial hs))
      (tpc_eqRing_trans (tpc_congr_add hsum_eq hterm_eq)
        (tpc_eqRing_symm (tpc_basic hΓs (.bigSum_succ v₂ (s := .fvar k) trivial ht))))
  have hind := CtxNoRingQ.ind_on k hn hb_lc hb_ind hk_Γ hk_b hbase hstep
  rw [hop_body n] at hind
  exact CtxNoRingQ.mp hAxLC' hind (tpcCtx_leInd_refl hΓ hn)

/-- Fresh-variable wrapper for `bigSum_congr_provable`: proves `∑_{i < n} s(i) = ∑_{i < n} t(i)`
directly from a fresh-index pointwise proof. -/
theorem bigSum_congr_of_fresh (v₁ v₂ : ℕ) {Γ : List (Formula R)}
    (_hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {n : IndTerm} {s t : RingTerm R}
    (hn : n.IsLC) (hs : s.IsLCAt 1 0) (ht : t.IsLCAt 1 0) (avoid : Finset ℕ)
    (hpt : ∀ j : ℕ, j ∉ avoid → TPCCtx R ((Formula.ltInd (.fvar j) n) :: Γ)
      (.eqRing (s.openInd 0 (.fvar j)) (t.openInd 0 (.fvar j)))) :
    TPCCtx R Γ (.eqRing (.bigSum v₁ n s) (.bigSum v₂ n t)) := by
  refine bigSum_congr_provable v₁ v₂ hn hs ht ?_
  let extra := avoid ∪ n.freeIndVars ∪ s.freeIndVars ∪ t.freeIndVars
  let j := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hj_ex, hj_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := extra)
  have hj_av : j ∉ avoid :=
    fun hm ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hm)))
  have hj_n : j ∉ n.freeIndVars :=
    fun hm ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hm)))
  have hj_s : j ∉ s.freeIndVars :=
    fun hm ↦ hj_ex (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  have hj_t : j ∉ t.freeIndVars :=
    fun hm ↦ hj_ex (Finset.mem_union_right _ hm)
  have hj_f : j ∉ ((Formula.ltInd (.bvar 0) n).imp (.eqRing s t)).freeIndVars := by
    simp [Formula.imp_eq_not_or, freeIndVars_ltInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_or, IndTerm.freeIndVars_bvar, hj_n, hj_s,
      hj_t]
  refine CtxNoRingQ.forallInd_intro hAxLC' 0 j
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩, ⟨hs, ht⟩⟩ hj_Γ hj_f ?_
  have hop : (((Formula.ltInd (.bvar 0) n).imp (.eqRing s t)).openInd 0 (.fvar j)) =
      (Formula.ltInd (.fvar j) n).imp
        (.eqRing (s.openInd 0 (.fvar j)) (t.openInd 0 (.fvar j))) := by
    change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar j)).imp _ = _
    rw [openInd_ltInd_bvar0 hn]; rfl
  rw [hop]
  exact CtxNoRingQ.imp_intro (hpt j hj_av)

/-- Bound-variable renaming on `bigSum`: `∑_{v₁ < n} body = ∑_{v₂ < n} body`. -/
theorem bigSum_rename_hint_provable (v₁ v₂ : ℕ) {Γ : List (Formula R)}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {n : IndTerm} {body : RingTerm R}
    (hn : n.IsLC) (hb : body.IsLCAt 1 0) :
    TPCCtx R Γ (.eqRing (.bigSum v₁ n body) (.bigSum v₂ n body)) :=
  bigSum_congr_of_fresh v₁ v₂ hΓ hn hb hb ∅ fun j _ ↦
    tpc_eqRing_refl (List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩)
      (RingTerm.openInd_isLCAt hb (u := .fvar j) trivial)

private theorem eqRing_ind_on_fresh {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {m : IndTerm} (hm : m.IsLC) {body : Formula R} (hb_lc : body.IsLCAt 1 0)
    (hb_ind : body.IsIndPC)
    (lhs rhs : IndTerm → RingTerm R)
    (hop_b : ∀ u : IndTerm, body.openInd 0 u = .eqRing (lhs u) (rhs u))
    (hbase : TPCCtx R Γ (.eqRing (lhs .zero) (rhs .zero)))
    (hstep : ∀ (k : ℕ) (_hΓs : ∀ ψ ∈ (Formula.eqRing (lhs (.fvar k)) (rhs (.fvar k))) :: Γ, ψ.IsLC),
      TPCCtx R ((Formula.eqRing (lhs (.fvar k)) (rhs (.fvar k))) :: Γ)
        (.eqRing (lhs (.fvar k)) (rhs (.fvar k))) →
      TPCCtx R ((Formula.eqRing (lhs (.fvar k)) (rhs (.fvar k))) :: Γ)
        (.eqRing (lhs (.succ (.fvar k))) (rhs (.succ (.fvar k))))) :
    TPCCtx R Γ (.eqRing (lhs m) (rhs m)) := by
  let k := freshVarOfFinset (body.freeIndVars ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hk_b, hk_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := body.freeIndVars)
  have hb0 : TPCCtx R Γ (body.openInd 0 .zero) := by rw [hop_b .zero]; exact hbase
  have hs : TPCCtx R ((body.openInd 0 (.fvar k)) :: Γ)
      (body.openInd 0 (.succ (.fvar k))) := by
    have hΓs := List.forall_mem_cons.mpr ⟨Formula.openInd_isLCAt hb_lc (u := .fvar k) trivial, hΓ⟩
    rw [hop_b (.fvar k)] at hΓs
    rw [hop_b (.fvar k), hop_b (.succ (.fvar k))]
    exact hstep k hΓs (CtxNoRingQ.hyp hΓs List.mem_cons_self)
  have hind := CtxNoRingQ.ind_on k hm hb_lc hb_ind hk_Γ hk_b hb0 hs
  rwa [hop_b m] at hind

/-- **Lemma `lem:sum_properties`, Item 1** (`BA-SoS-full-version.tex:1430-1431`):
$\mathsf{TPC}_{\mathcal{R}} \vdash \sum_{i < n} (s(i) + t(i)) = \sum_{i < n} s(i) +
\sum_{i < n} t(i)$. -/
theorem bigSum_add_provable (v : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} {s t : RingTerm R}
    (hn : n.IsLC) (hs : s.IsLCAt 1 0) (ht : t.IsLCAt 1 0) :
    TPCCtx R Γ
      (.eqRing (.bigSum v n (.add s t)) (.add (.bigSum v n s) (.bigSum v n t))) := by
  let body : Formula R :=
    .eqRing (.bigSum v (.bvar 0) (.add s t))
      (.add (.bigSum v (.bvar 0) s) (.bigSum v (.bvar 0) t))
  have hs2 : s.IsLCAt 2 0 := RingTerm.isLCAt_mono_ind hs (Nat.le_succ 1)
  have ht2 : t.IsLCAt 2 0 := RingTerm.isLCAt_mono_ind ht (Nat.le_succ 1)
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨⟨Nat.zero_lt_one, ⟨hs2, ht2⟩⟩, ⟨⟨Nat.zero_lt_one, hs2⟩, ⟨Nat.zero_lt_one, ht2⟩⟩⟩
  refine eqRing_ind_on_fresh hΓ hn hb_lc (.eqRing _ _)
    (fun u ↦ .bigSum v u (.add s t))
    (fun u ↦ .add (.bigSum v u s) (.bigSum v u t))
    (fun u ↦ by
      simp [body, Formula.openInd_eqRing, RingTerm.openInd_bigSum, RingTerm.openInd_add,
        IndTerm.openInd_bvar, RingTerm.openInd_of_isLCAt hs le_rfl u,
        RingTerm.openInd_of_isLCAt ht le_rfl u])
    (tpc_eqRing_trans (tpc_basic hΓ (.bigSum_zero v ⟨hs, ht⟩))
      (tpc_eqRing_symm
        (tpc_eqRing_trans (tpc_congr_add (tpc_basic hΓ (.bigSum_zero v hs))
            (tpc_basic hΓ (.bigSum_zero v ht)))
          (tpc_add_zero hΓ (RingTerm.zero_isLC R)))))
    fun k hΓs hih ↦ ?_
  have hsk : (s.openInd 0 (.fvar k)).IsLC := RingTerm.openInd_isLCAt hs (u := .fvar k) trivial
  have htk : (t.openInd 0 (.fvar k)).IsLC := RingTerm.openInd_isLCAt ht (u := .fvar k) trivial
  have hL := tpc_basic hΓs
    (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) (body := s.add t) trivial ⟨hs, ht⟩)
  have hmid := tpc_congr_add hih (tpc_eqRing_refl hΓs (t := (s.add t).openInd 0 (.fvar k))
    ⟨hsk, htk⟩)
  have hcomm := tpc_add_add_add_comm hΓs
    (a := .bigSum v (.fvar k) s) (b := .bigSum v (.fvar k) t) ⟨trivial, hs⟩ ⟨trivial, ht⟩
    hsk htk
  have hR := tpc_congr_add
    (tpc_basic hΓs (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) trivial hs))
    (tpc_basic hΓs (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) trivial ht))
  exact tpc_eqRing_trans hL
    (tpc_eqRing_trans hmid (tpc_eqRing_trans hcomm (tpc_eqRing_symm hR)))

/-- **Lemma `lem:sum_properties`, Item 2** (`BA-SoS-full-version.tex:1432-1433`):
$\mathsf{TPC}_{\mathcal{R}} \vdash \big(\sum_{i < n} s(i)\big) \cdot t =
\sum_{i < n} (s(i) \cdot t)$ for any locally closed `t : RingTerm R`. -/
theorem bigSum_mul_right_provable (v : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} {s t : RingTerm R}
    (hn : n.IsLC) (hs : s.IsLCAt 1 0) (ht : t.IsLC) :
    TPCCtx R Γ (.eqRing (.mul (.bigSum v n s) t) (.bigSum v n (.mul s t))) := by
  have ht1 : t.IsLCAt 1 0 := RingTerm.isLCAt_mono_ind ht (Nat.zero_le 1)
  have ht2 : t.IsLCAt 2 0 := RingTerm.isLCAt_mono_ind ht (Nat.zero_le 2)
  have hs2 : s.IsLCAt 2 0 := RingTerm.isLCAt_mono_ind hs (Nat.le_succ 1)
  let body : Formula R :=
    .eqRing (.mul (.bigSum v (.bvar 0) s) t) (.bigSum v (.bvar 0) (.mul s t))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨⟨⟨Nat.zero_lt_one, hs2⟩, ht1⟩, ⟨Nat.zero_lt_one, ⟨hs2, ht2⟩⟩⟩
  refine eqRing_ind_on_fresh hΓ hn hb_lc (.eqRing _ _)
    (fun u ↦ .mul (.bigSum v u s) t)
    (fun u ↦ .bigSum v u (.mul s t))
    (fun u ↦ by
      simp [body, Formula.openInd_eqRing, RingTerm.openInd_mul, RingTerm.openInd_bigSum,
        IndTerm.openInd_bvar, RingTerm.openInd_of_isLCAt hs le_rfl u,
        RingTerm.openInd_of_isLCAt ht le_rfl u, RingTerm.openInd_of_isLCAt ht1 le_rfl u])
    (tpc_eqRing_trans
      (tpc_congr_mul (tpc_basic hΓ (.bigSum_zero v hs)) (tpc_eqRing_refl hΓ ht))
      (tpc_eqRing_trans (tpc_zero_mul hΓ ht)
        (tpc_eqRing_symm (tpc_basic hΓ (.bigSum_zero v ⟨hs, ht1⟩)))))
    fun k hΓs hih ↦ ?_
  have hsk : (s.openInd 0 (.fvar k)).IsLC := RingTerm.openInd_isLCAt hs (u := .fvar k) trivial
  have h1 := tpc_congr_mul
    (tpc_basic hΓs (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) trivial hs))
    (tpc_eqRing_refl hΓs ht)
  have h2 := tpc_right_distrib hΓs (a := .bigSum v (.fvar k) s) ⟨trivial, hs⟩ hsk ht
  have h3 := tpc_congr_add hih
    (tpc_eqRing_refl hΓs (t := .mul (s.openInd 0 (.fvar k)) t) ⟨hsk, ht⟩)
  have h4 := tpc_basic hΓs
    (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) (body := s.mul t) trivial ⟨hs, ht1⟩)
  simp only [RingTerm.openInd_mul, RingTerm.openInd_of_isLCAt ht le_rfl (.fvar k)] at h4
  exact tpc_eqRing_trans h1 (tpc_eqRing_trans h2 (tpc_eqRing_trans h3 (tpc_eqRing_symm h4)))

/-- Left-multiplication companion to Item 2:
$t \cdot \sum_{i < n} s(i) = \sum_{i < n} (t \cdot s(i))$. -/
theorem bigSum_mul_left_provable (v : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} {t s : RingTerm R}
    (hn : n.IsLC) (ht : t.IsLC) (hs : s.IsLCAt 1 0) :
    TPCCtx R Γ (.eqRing (.mul t (.bigSum v n s)) (.bigSum v n (.mul t s))) := by
  have ht1 : t.IsLCAt 1 0 := RingTerm.isLCAt_mono_ind ht (Nat.zero_le 1)
  refine tpc_eqRing_trans (tpc_mul_comm hΓ ht ⟨hn, hs⟩)
    (tpc_eqRing_trans (bigSum_mul_right_provable v hΓ hn hs ht) ?_)
  refine bigSum_congr_of_fresh v v hΓ hn ⟨hs, ht1⟩ ⟨ht1, hs⟩ ∅ fun j _ ↦ ?_
  simp only [RingTerm.openInd_mul, RingTerm.openInd_of_isLCAt ht le_rfl (.fvar j)]
  exact tpc_mul_comm (List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩)
    (RingTerm.openInd_isLCAt hs (u := .fvar j) trivial) ht

/-- Negation distributes through `bigSum`: `-(∑_{i < n} s(i)) = ∑_{i < n} (-s(i))`. -/
theorem bigSum_neg_provable (v : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} {s : RingTerm R} (hn : n.IsLC) (hs : s.IsLCAt 1 0) :
    TPCCtx R Γ (.eqRing (.neg (.bigSum v n s)) (.bigSum v n (.neg s))) := by
  have hm1 : (RingTerm.neg (.one R)).IsLC := RingTerm.one_isLC R
  have hm1_1 : (RingTerm.neg (.one R)).IsLCAt 1 0 := RingTerm.const_isLCAt 1 1 0
  have h1 : TPCCtx R Γ (.eqRing (.neg (.bigSum v n s)) (.mul (.neg (.one R)) (.bigSum v n s))) :=
    tpc_eqRing_symm (tpc_eqRing_trans (tpc_neg_mul hΓ (RingTerm.one_isLC R) ⟨hn, hs⟩)
      (tpc_congr_neg (tpc_one_mul hΓ ⟨hn, hs⟩)))
  refine tpc_eqRing_trans h1
    (tpc_eqRing_trans (bigSum_mul_left_provable v hΓ hn hm1 hs) ?_)
  refine bigSum_congr_of_fresh v v hΓ hn ⟨hm1_1, hs⟩ hs ∅ fun j _ ↦ ?_
  simp only [RingTerm.openInd_neg, RingTerm.openInd_mul,
    RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar j)]
  have hΓj := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩
  have hsj : (s.openInd 0 (.fvar j)).IsLC := RingTerm.openInd_isLCAt hs (u := .fvar j) trivial
  exact tpc_eqRing_trans (tpc_neg_mul hΓj (RingTerm.one_isLC R) hsj)
    (tpc_congr_neg (tpc_one_mul hΓj hsj))

/-- Sum of zeros: `∑_{i < n} 0 = 0`. -/
theorem bigSum_zero_const_provable (v : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} (hn : n.IsLC) :
    TPCCtx R Γ (.eqRing (.bigSum v n (.zero R)) (.zero R)) := by
  have hm0 := bigSum_mul_right_provable v hΓ hn (RingTerm.const_isLCAt (1 : R) 1 0)
    (RingTerm.zero_isLC R)
  have hc0 : TPCCtx R Γ
      (.eqRing (.bigSum v n (.mul (.one R) (.zero R))) (.bigSum v n (.zero R))) := by
    refine bigSum_congr_of_fresh v v hΓ hn
      ⟨RingTerm.const_isLCAt 1 1 0, RingTerm.const_isLCAt 0 1 0⟩
      (RingTerm.const_isLCAt 0 1 0) ∅ fun j _ ↦ ?_
    simp only [RingTerm.openInd_mul,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar j),
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar j)]
    exact tpc_one_mul (List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩)
      (RingTerm.zero_isLC R)
  exact tpc_eqRing_trans (tpc_eqRing_symm hc0)
    (tpc_eqRing_trans (tpc_eqRing_symm hm0)
      (tpc_mul_zero hΓ ⟨hn, RingTerm.const_isLCAt 1 1 0⟩))

/-- **Lemma `lem:sum_properties`, Item 3** (`BA-SoS-full-version.tex:1434-1435`, `1446-1454`):
$\mathsf{TPC}_{\mathcal{R}} \vdash \sum_{i < m} \sum_{j < n} t(i, j) =
\sum_{j < n} \sum_{i < m} t(i, j)$. -/
theorem bigSum_comm_provable (v_i v_j : ℕ) {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {m n : IndTerm} {t : RingTerm R}
    (hm : m.IsLC) (hn : n.IsLC) (ht : t.IsLCAt 2 0) :
    TPCCtx R Γ
      (.eqRing (.bigSum v_i m (.bigSum v_j n t))
        (.bigSum v_j n (.bigSum v_i m t.swapBVar01))) := by
  let extra := n.freeIndVars ∪ t.freeIndVars
  let k := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hk_ex, hk_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := extra)
  have hk_n : k ∉ n.freeIndVars := fun hm' ↦ hk_ex (Finset.mem_union_left _ hm')
  have hk_t : k ∉ t.freeIndVars := fun hm' ↦ hk_ex (Finset.mem_union_right _ hm')
  have hn1 : n.IsLCAt 1 := IndTerm.isLCAt_of_isLC hn 1
  have hn2 : n.IsLCAt 2 := IndTerm.isLCAt_of_isLC hn 2
  have htsw : t.swapBVar01.IsLCAt 2 0 := RingTerm.swapBVar01_isLCAt ht
  have ht3 : t.IsLCAt 3 0 := RingTerm.isLCAt_mono_ind ht (Nat.le_succ 2)
  have htsw3 : t.swapBVar01.IsLCAt 3 0 := RingTerm.isLCAt_mono_ind htsw (Nat.le_succ 2)
  let body : Formula R :=
    .eqRing (.bigSum v_i (.bvar 0) (.bigSum v_j n t))
      (.bigSum v_j n (.bigSum v_i (.bvar 1) t.swapBVar01))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨⟨Nat.zero_lt_one, ⟨hn2, ht3⟩⟩, ⟨hn1, ⟨Nat.lt_succ_self 1, htsw3⟩⟩⟩
  have hk_b : k ∉ body.freeIndVars := by
    have hk_sw : k ∉ t.swapBVar01.freeIndVars := fun h ↦ hk_t (swapBVar01_freeIndVars_sub t h)
    simp [body, Formula.freeIndVars_eqRing, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, hk_n, hk_t, hk_sw]
  have hop_b : ∀ u : IndTerm, body.openInd 0 u =
      .eqRing (.bigSum v_i u (.bigSum v_j n t))
        (.bigSum v_j n (.bigSum v_i u t.swapBVar01)) := by
    intro u
    simp [body, Formula.openInd_eqRing, RingTerm.openInd_bigSum, IndTerm.openInd_bvar,
      IndTerm.openInd_of_isLC hn 1 u, IndTerm.openInd_of_isLC hn 0 u,
      RingTerm.openInd_of_isLCAt ht le_rfl u, RingTerm.openInd_of_isLCAt htsw le_rfl u]
  have hbase : TPCCtx R Γ (body.openInd 0 .zero) := by
    rw [hop_b .zero]
    have hL := tpc_basic hΓ
      (TPCBasicIndPCAxiom.bigSum_zero v_i (body := .bigSum v_j n t) ⟨hn1, ht⟩)
    have hcong0 : TPCCtx R Γ
        (.eqRing (.bigSum v_j n (.bigSum v_i .zero t.swapBVar01))
          (.bigSum v_j n (.zero R))) := by
      refine bigSum_congr_of_fresh v_j v_j hΓ hn
        ⟨IndTerm.isLCAt_of_isLC IndTerm.zero_isLC 1, htsw⟩
        (RingTerm.const_isLCAt 0 1 0) ∅ fun j _ ↦ ?_
      simp only [RingTerm.openInd_bigSum,
        IndTerm.openInd_of_isLC IndTerm.zero_isLC 0 (.fvar j),
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar j)]
      exact tpc_basic (List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩)
        (.bigSum_zero v_i (RingTerm.openInd_succ_isLCAt (s := .fvar j) trivial 0 htsw))
    exact tpc_eqRing_trans hL
      (tpc_eqRing_symm (tpc_eqRing_trans hcong0 (bigSum_zero_const_provable v_j hΓ hn)))
  have hstep : TPCCtx R ((body.openInd 0 (.fvar k)) :: Γ)
      (body.openInd 0 (.succ (.fvar k))) := by
    have hΓs := List.forall_mem_cons.mpr ⟨Formula.openInd_isLCAt hb_lc (u := .fvar k) trivial, hΓ⟩
    rw [hop_b (.fvar k)] at hΓs
    rw [hop_b (.fvar k), hop_b (.succ (.fvar k))]
    have hih : TPCCtx R _ _ := CtxNoRingQ.hyp hΓs List.mem_cons_self
    have h1 := tpc_basic hΓs
      (TPCBasicIndPCAxiom.bigSum_succ v_i (s := .fvar k) (body := .bigSum v_j n t) trivial
        ⟨hn1, ht⟩)
    have hop_inner : (RingTerm.bigSum v_j n t).openInd 0 (.fvar k) =
        .bigSum v_j n (t.openInd 1 (.fvar k)) := by
      simp [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hn 0 (.fvar k)]
    rw [hop_inner] at h1
    have ht_k : (t.openInd 1 (.fvar k)).IsLCAt 1 0 :=
      RingTerm.openInd_succ_isLCAt (s := .fvar k) trivial 0 ht
    have h2 := tpc_congr_add hih (tpc_eqRing_refl hΓs (t := .bigSum v_j n (t.openInd 1 (.fvar k)))
      ⟨hn, ht_k⟩)
    have htsw_sum : (RingTerm.bigSum v_i (.fvar k) t.swapBVar01).IsLCAt 1 0 := ⟨trivial, htsw⟩
    have h3 := tpc_eqRing_symm (bigSum_add_provable v_j hΓs hn htsw_sum ht_k)
    let Γs := (Formula.eqRing (.bigSum v_i (.fvar k) (.bigSum v_j n t))
      (.bigSum v_j n (.bigSum v_i (.fvar k) t.swapBVar01))) :: Γ
    have h4 : TPCCtx R Γs
        (.eqRing (.bigSum v_j n (.add (.bigSum v_i (.fvar k) t.swapBVar01)
            (t.openInd 1 (.fvar k))))
          (.bigSum v_j n (.bigSum v_i (.succ (.fvar k)) t.swapBVar01))) := by
      refine bigSum_congr_of_fresh v_j v_j hΓs hn ⟨htsw_sum, ht_k⟩
        ⟨IndTerm.succ_isLCAt (s := .fvar k) trivial, htsw⟩ ∅ fun j _ ↦ ?_
      have hsucc_op : (IndTerm.succ (.fvar k)).openInd 0 (.fvar j) = .succ (.fvar k) :=
        IndTerm.openInd_of_isLC (IndTerm.succ_isLC (s := .fvar k) trivial) 0 (.fvar j)
      simp only [RingTerm.openInd_add, RingTerm.openInd_bigSum, IndTerm.openInd_fvar, hsucc_op]
      have hΓj := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓs⟩
      have hswap_eq : (t.swapBVar01.openInd 1 (.fvar j)).openInd 0 (.fvar k) =
          (t.openInd 1 (.fvar k)).openInd 0 (.fvar j) :=
        swapBVar01_openInd_comm (u₁ := .fvar k) (u₂ := .fvar j) trivial trivial
      have hbs := tpc_basic hΓj
        (TPCBasicIndPCAxiom.bigSum_succ v_i (s := .fvar k) trivial
          (RingTerm.openInd_succ_isLCAt (s := .fvar j) trivial 0 htsw))
      rw [hswap_eq] at hbs
      exact tpc_eqRing_symm hbs
    exact tpc_eqRing_trans h1 (tpc_eqRing_trans h2 (tpc_eqRing_trans h3 h4))
  have hind := CtxNoRingQ.ind_on k hm hb_lc (.eqRing _ _) hk_Γ hk_b hbase hstep
  rwa [hop_b m] at hind

/-! ### 2. Index-Term Congruence & Lemma `lem:sum_properties` (Item 4) + `rhoTerm` -/

/-- Index-term congruence on `RingTerm.openInd 0`:
`s₁ =_ind s₂ ⊢ body.openInd 0 s₁ =_ring body.openInd 0 s₂` for any `body.IsLCAt 1 0`. -/
theorem eqInd_subst_ringTerm {Γ : List (Formula R)} {s₁ s₂ : IndTerm}
    (heq : TPCCtx R Γ (.eqInd s₁ s₂)) {body : RingTerm R} (hb : body.IsLCAt 1 0) :
    TPCCtx R Γ (.eqRing (body.openInd 0 s₁) (body.openInd 0 s₂)) := by
  have hs₁ : s₁.IsLC := heq.2.1.1
  have hs₂ : s₂.IsLC := heq.2.1.2
  have hrec : ∀ (n : ℕ) (w : RingTerm R), w.astDepth = n → w.IsLCAt 1 0 →
      ∀ (Γ' : List (Formula R)), (∀ ψ ∈ Γ', ψ.IsLC) →
      TPCCtx R Γ' (.eqInd s₁ s₂) →
      TPCCtx R Γ' (.eqRing (w.openInd 0 s₁) (w.openInd 0 s₂)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hsz hw Γ' hΓ' heq'
      have hind_eq : ∀ (x : IndTerm), x.IsLCAt 1 →
          TPCCtx R Γ' (.eqInd (x.openInd 0 s₁) (x.openInd 0 s₂)) := by
        intro x hx; induction x with
        | fvar i => exact CtxNoRingQ.ofFOL hAxLC' hΓ' (.eqInd_refl (s := .fvar i) trivial)
        | bvar j =>
          have hj0 : j = 0 := Nat.lt_one_iff.mp hx
          subst hj0; simpa [IndTerm.openInd_fvar, IndTerm.openInd_bvar,
            IndTerm.openInd_app] using heq'
        | @app a f args ihx =>
          have hfold : ∀ l : List (Fin a),
              TPCCtx R Γ' (l.foldr (fun j acc ↦
                (Formula.eqInd ((args j).openInd 0 s₁) ((args j).openInd 0 s₂)).and acc)
                (.verum R)) := by
            intro l; induction l with
            | nil => exact CtxNoRingQ.ofFOL hAxLC' hΓ' (.eqInd_refl IndTerm.zero_isLC)
            | cons j l ihl => exact CtxNoRingQ.and_intro hAxLC' (ihx j (hx j)) ihl
          exact CtxNoRingQ.mp hAxLC'
            (CtxNoRingQ.ofFOL hAxLC' hΓ'
              (.congr_indApp a f (fun j ↦ IndTerm.openInd_isLCAt (hx j) hs₁)
                (fun j ↦ IndTerm.openInd_isLCAt (hx j) hs₂)))
            (hfold (List.finRange a))
      cases w with
      | fvar y => exact tpc_eqRing_refl hΓ' (t := .fvar y) trivial
      | bvar j => exact False.elim (Nat.not_lt_zero j hw)
      | oracle s =>
        exact CtxNoRingQ.mp hAxLC'
          (CtxNoRingQ.ofFOL hAxLC' hΓ'
            (.congr_oracle (IndTerm.openInd_isLCAt hw hs₁) (IndTerm.openInd_isLCAt hw hs₂)))
          (hind_eq s hw)
      | app a f args =>
        have hfold : ∀ l : List (Fin a),
            TPCCtx R Γ' (l.foldr (fun j acc ↦
              (Formula.eqInd ((args j).openInd 0 s₁) ((args j).openInd 0 s₂)).and acc)
              (.verum R)) := by
          intro l; induction l with
          | nil => exact CtxNoRingQ.ofFOL hAxLC' hΓ' (.eqInd_refl IndTerm.zero_isLC)
          | cons j l ihl => exact CtxNoRingQ.and_intro hAxLC' (hind_eq (args j) (hw j)) ihl
        exact CtxNoRingQ.mp hAxLC'
          (CtxNoRingQ.ofFOL hAxLC' hΓ'
            (.congr_ringApp a f (fun j ↦ IndTerm.openInd_isLCAt (hw j) hs₁)
              (fun j ↦ IndTerm.openInd_isLCAt (hw j) hs₂)))
          (hfold (List.finRange a))
      | add t₁ t₂ =>
        exact tpc_congr_add
          (ih t₁.astDepth (by rw [← hsz]; simp [RingTerm.astDepth]) t₁ rfl hw.1 Γ' hΓ' heq')
          (ih t₂.astDepth (by rw [← hsz]; simp [RingTerm.astDepth]) t₂ rfl hw.2 Γ' hΓ' heq')
      | neg t₁ =>
        exact tpc_congr_neg
          (ih t₁.astDepth (by rw [← hsz]; simp [RingTerm.astDepth]) t₁ rfl hw Γ' hΓ' heq')
      | mul t₁ t₂ =>
        exact tpc_congr_mul
          (ih t₁.astDepth (by rw [← hsz]; simp [RingTerm.astDepth]) t₁ rfl hw.1 Γ' hΓ' heq')
          (ih t₂.astDepth (by rw [← hsz]; simp [RingTerm.astDepth]) t₂ rfl hw.2 Γ' hΓ' heq')
      | bigSum v bound inner =>
        have hbd1 : (bound.openInd 0 s₁).IsLC := IndTerm.openInd_isLCAt hw.1 hs₁
        have hbd2 : (bound.openInd 0 s₂).IsLC := IndTerm.openInd_isLCAt hw.1 hs₂
        have hin1 : (inner.openInd 1 s₁).IsLCAt 1 0 := RingTerm.openInd_succ_isLCAt hs₁ 0 hw.2
        have hin2 : (inner.openInd 1 s₂).IsLCAt 1 0 := RingTerm.openInd_succ_isLCAt hs₂ 0 hw.2
        have hstepA : TPCCtx R Γ'
            (.eqRing (.bigSum v (bound.openInd 0 s₁) (inner.openInd 1 s₁))
              (.bigSum v (bound.openInd 0 s₂) (inner.openInd 1 s₁))) :=
          CtxNoRingQ.mp hAxLC'
            (CtxNoRingQ.ofFOL hAxLC' hΓ' (.congr_bigSum_bound v hbd1 hbd2 hin1))
            (hind_eq bound hw.1)
        have hstepB : TPCCtx R Γ'
            (.eqRing (.bigSum v (bound.openInd 0 s₂) (inner.openInd 1 s₁))
              (.bigSum v (bound.openInd 0 s₂) (inner.openInd 1 s₂))) := by
          refine bigSum_congr_of_fresh v v hΓ' hbd2 hin1 hin2 ∅ fun j _ ↦ ?_
          have hΓj := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ :=
            .fvar j) trivial hbd2, hΓ'⟩
          let inner_j := inner.swapBVar01.openInd 1 (.fvar j)
          have hlc_j : inner_j.IsLCAt 1 0 :=
            RingTerm.openInd_succ_isLCAt (s := .fvar j) trivial 0 (RingTerm.swapBVar01_isLCAt hw.2)
          have hdepth_j : inner_j.astDepth = inner.astDepth :=
            (RingTerm.astDepth_openInd inner.swapBVar01 1 (.fvar j)).trans
              (RingTerm.astDepth_swapBVar01 inner)
          have hop₁ : inner_j.openInd 0 s₁ = (inner.openInd 1 s₁).openInd 0 (.fvar j) :=
            swapBVar01_openInd_comm (t := inner) (u₁ := s₁) (u₂ := .fvar j) hs₁ trivial
          have hop₂ : inner_j.openInd 0 s₂ = (inner.openInd 1 s₂).openInd 0 (.fvar j) :=
            swapBVar01_openInd_comm (t := inner) (u₁ := s₂) (u₂ := .fvar j) hs₂ trivial
          rw [← hop₁, ← hop₂]
          exact ih inner_j.astDepth
            (by rw [hdepth_j, ← hsz]; simp [RingTerm.astDepth])
            inner_j rfl hlc_j _ hΓj
            (CtxNoRingQ.weaken hAxLC' (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓj heq')
        exact tpc_eqRing_trans hstepA hstepB
  exact hrec body.astDepth body rfl hb Γ heq.1 heq

/-- Generalized single-nonzero-term sum rule in `TPCCtx R`: if `m < n` and `t(i) = 0` for all
`i < n` with `i ≠ m`, then `∑_{i < n} t(i) = t(m)`. -/
theorem bigSum_single_eq_ctx (v : ℕ) {Γ : List (Formula R)}
    {m n : IndTerm} {t : RingTerm R}
    (hm : m.IsLC) (hn : n.IsLC) (ht : t.IsLCAt 1 0)
    (hlt : TPCCtx R Γ (.ltInd m n))
    (hzero : ∀ j : ℕ, j ∉ m.freeIndVars ∪ n.freeIndVars ∪ t.freeIndVars ∪
        Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅ →
      TPCCtx R ((Formula.not (.eqInd (.fvar j) m)) :: (Formula.ltInd (.fvar j) n) :: Γ)
        (.eqRing (t.openInd 0 (.fvar j)) (.zero R))) :
    TPCCtx R Γ (.eqRing (.bigSum v n t) (t.openInd 0 m)) := by
  have hΓ := hlt.1
  let tm := t.openInd 0 m
  have htm : tm.IsLC := RingTerm.openInd_isLCAt ht hm
  have htm1 : tm.IsLCAt 1 0 := RingTerm.isLCAt_mono_ind htm (Nat.zero_le 1)
  let extra := m.freeIndVars ∪ n.freeIndVars ∪ t.freeIndVars ∪ tm.freeIndVars
  let k := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hk_ex, hk_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := extra)
  have hk_m : k ∉ m.freeIndVars :=
    fun h ↦ hk_ex (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hk_n : k ∉ n.freeIndVars :=
    fun h ↦ hk_ex (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hk_t : k ∉ t.freeIndVars :=
    fun h ↦ hk_ex (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hk_tm : k ∉ tm.freeIndVars :=
    fun h ↦ hk_ex (Finset.mem_union_right _ h)
  have hk_hz_av : k ∉ m.freeIndVars ∪ n.freeIndVars ∪ t.freeIndVars ∪
      Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅ := by
    intro h
    rcases Finset.mem_union.mp h with hL | hR
    · rcases Finset.mem_union.mp hL with hLL | ht'
      · rcases Finset.mem_union.mp hLL with hm' | hn'
        · exact hk_m hm'
        · exact hk_n hn'
      · exact hk_t ht'
    · obtain ⟨χ, hχ, hvk⟩ := mem_iff_foldr_freeIndVars.mp hR
      exact hk_Γ χ hχ hvk
  let body : Formula R :=
    (Formula.leInd R (.bvar 0) n).imp
      (.eqRing (.bigSum v (.bvar 0) t) (.mul (deltaLtTerm R (.bvar 0) m) tm))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one
        (IndTerm.succ_isLCAt (IndTerm.isLCAt_of_isLC hn 1)),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨Nat.zero_lt_one, RingTerm.isLCAt_mono_ind ht (Nat.le_succ 1)⟩,
        ⟨deltaLtTerm_isLCAt Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1), htm1⟩⟩⟩
  have hb_ind : body.IsIndPC := .or (.pure rfl) (.eqRing _ _)
  have hk_b : k ∉ body.freeIndVars := by
    intro h
    simp only [body, Formula.imp_eq_not_or, freeIndVars_leInd, deltaLtTerm,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      RingTerm.freeIndVars_app, RingTerm.freeIndVars_mul, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, Finset.empty_union, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact hk_n h₁
    · rcases h₂ with hL | (hd | htm')
      · exact hk_t hL
      · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hd
        by_cases hr0 : r.val = 0
        · simp [hr0, IndTerm.freeIndVars_bvar] at hr
        · simp only [hr0, ↓reduceIte] at hr; exact hk_m hr
      · exact hk_tm htm'
  have hop_body : ∀ u : IndTerm,
      body.openInd 0 u =
        (Formula.leInd R u n).imp
          (.eqRing (.bigSum v u t) (.mul (deltaLtTerm R u m) tm)) := by
    intro u
    change ((Formula.leInd R (.bvar 0) n).openInd 0 u).imp
      ((Formula.eqRing (.bigSum v (.bvar 0) t)
        (.mul (deltaLtTerm R (.bvar 0) m) tm)).openInd 0 u) = _
    rw [openInd_leInd_bvar0 hn]
    simp only [Formula.openInd_eqRing, RingTerm.openInd_app, RingTerm.openInd_mul,
      RingTerm.openInd_bigSum, IndTerm.openInd_bvar, ↓reduceIte,
      RingTerm.openInd_of_isLCAt ht le_rfl u, RingTerm.openInd_of_isLCAt htm le_rfl u,
      deltaLtTerm]
    congr 2; congr 1; congr 1; funext r; by_cases hr : r.val = 0
    · simp [hr, IndTerm.openInd_bvar]
    · simp [hr, IndTerm.openInd_of_isLC hm 0 u]
  have hbase : TPCCtx R Γ (body.openInd 0 .zero) := by
    rw [hop_body .zero]
    refine CtxNoRingQ.imp_intro ?_
    have hΓ₀ := List.forall_mem_cons.mpr ⟨Formula.leInd_isLC (R := R) IndTerm.zero_isLC hn, hΓ⟩
    have hd0 : TPCCtx R ((Formula.leInd R .zero n) :: Γ)
        (.eqRing (deltaLtTerm R .zero m) (.zero R)) := by
      refine tpcCtx_of_pureIndex_valid hΓ₀
        ⟨deltaLtTerm_isLCAt IndTerm.zero_isLC hm, RingTerm.zero_isLC R⟩ rfl rfl fun _ _ ↦ ?_
      simp [deltaLtTerm, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
        satisfiesAlgAt_eqRing, evalAlgRingAt_app, evalIndTermAt_app, IndTerm.zero_eq_const,
        IndTerm.const_eq_app, RingTerm.zero_eq_const, RingTerm.const_eq_app]
    exact tpc_eqRing_trans (tpc_basic hΓ₀ (.bigSum_zero v ht))
      (tpc_eqRing_symm
        (tpc_eqRing_trans (tpc_congr_mul hd0 (tpc_eqRing_refl hΓ₀ htm)) (tpc_zero_mul hΓ₀ htm)))
  have hstep : TPCCtx R ((body.openInd 0 (.fvar k)) :: Γ)
      (body.openInd 0 (.succ (.fvar k))) := by
    rw [hop_body (.fvar k), hop_body (.succ (.fvar k))]
    let ihF := (Formula.leInd R (.fvar k) n).imp
      (.eqRing (.bigSum v (.fvar k) t) (.mul (deltaLtTerm R (.fvar k) m) tm))
    have hihF : ihF.IsLC :=
      ⟨Formula.leInd_isLC (R := R) (s₁ := .fvar k) trivial hn,
        ⟨⟨trivial, ht⟩, ⟨deltaLtTerm_isLCAt (s_k := .fvar k) trivial hm, htm⟩⟩⟩
    let hypLe := Formula.leInd R (.succ (.fvar k)) n
    have hhypLe : hypLe.IsLC :=
      Formula.leInd_isLC (R := R) (IndTerm.succ_isLC (s := .fvar k) trivial) hn
    let Γs : List (Formula R) := hypLe :: ihF :: Γ
    have hΓs : ∀ ψ ∈ Γs, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨hhypLe, List.forall_mem_cons.mpr ⟨hihF, hΓ⟩⟩
    refine CtxNoRingQ.imp_intro ?_
    have hboth := tpcCtx_succ_le_imp_le_and_lt hΓs (u := .fvar k) trivial hn
      (CtxNoRingQ.hyp hΓs List.mem_cons_self)
    have hle_k := CtxNoRingQ.and_left hAxLC' hboth
    have hlt_k := CtxNoRingQ.and_right hAxLC' hboth
    have hsum_ih := CtxNoRingQ.mp hAxLC'
      (CtxNoRingQ.hyp (φ := ihF) hΓs (List.mem_cons_of_mem _ List.mem_cons_self)) hle_k
    have hlem : TPCCtx R Γs (((Formula.eqInd (.fvar k) m).not).or (.eqInd (.fvar k) m)) :=
      CtxNoRingQ.ofFOL hAxLC' hΓs (.lem (φ := .eqInd (.fvar k) m) ⟨trivial, hm⟩)
    have hdk_lc : (deltaLtTerm R (.fvar k) m).IsLC :=
      deltaLtTerm_isLCAt (s_k := .fvar k) trivial hm
    -- Case `k ≠ m`:
    have hcase_ne : TPCCtx R (((Formula.eqInd (.fvar k) m).not) :: Γs)
        (.eqRing (.bigSum v (.succ (.fvar k)) t)
          (.mul (deltaLtTerm R (.succ (.fvar k)) m) tm)) := by
      have hΓne : ∀ ψ ∈ ((Formula.eqInd (.fvar k) m).not) :: Γs, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨(show (Formula.eqInd (R :=
          R) (.fvar k) m).IsLC from ⟨trivial, hm⟩),
          hΓs⟩
      have htk_zero : TPCCtx R (((Formula.eqInd (.fvar k) m).not) :: Γs)
          (.eqRing (t.openInd 0 (.fvar k)) (.zero R)) := by
        have hz0 := hzero k hk_hz_av
        have hlt_ne := CtxNoRingQ.weaken hAxLC' (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓne hlt_k
        have h1 := CtxNoRingQ.imp_intro (CtxNoRingQ.imp_intro hz0)
        have h1w := CtxNoRingQ.weaken hAxLC'
          (fun χ hχ ↦ List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))) hΓne h1
        exact CtxNoRingQ.mp hAxLC' (CtxNoRingQ.mp hAxLC' h1w hlt_ne)
          (CtxNoRingQ.hyp hΓne List.mem_cons_self)
      have hd_ne_imp : TPCCtx R (((Formula.eqInd (.fvar k) m).not) :: Γs)
          (((Formula.eqInd (.fvar k) m).not).imp
            (.eqRing (deltaLtTerm R (.succ (.fvar k)) m) (deltaLtTerm R (.fvar k) m))) := by
        refine tpcCtx_of_pureIndex_valid hΓne
          ⟨(show (Formula.eqInd (R := R) (.fvar k) m).IsLC from ⟨trivial, hm⟩),
            ⟨deltaLtTerm_isLCAt (IndTerm.succ_isLC (s := .fvar k) trivial) hm, hdk_lc⟩⟩
          rfl rfl fun _ α ↦ ?_
        simp only [Formula.imp_eq_not_or, deltaLtTerm, IndTerm.succ_eq_add_one,
          IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
          IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or,
          evalAlgRingAt_app, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        by_cases hkm : α.ind k = evalIndTermAt α.ind [] m
        · left; exact not_not.mpr hkm
        · right
          have hiff : evalIndTermAt α.ind [] m < α.ind k + 1 ↔
              evalIndTermAt α.ind [] m < α.ind k := by omega
          simp [hiff]
      have hd_ne := CtxNoRingQ.mp hAxLC' hd_ne_imp (CtxNoRingQ.hyp hΓne List.mem_cons_self)
      have hsum_ih_w := CtxNoRingQ.weaken hAxLC' (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓne hsum_ih
      have hdktm_lc : (RingTerm.mul (deltaLtTerm R (.fvar k) m) tm).IsLC := ⟨hdk_lc, htm⟩
      exact tpc_eqRing_trans
        (tpc_basic hΓne (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) trivial ht))
        (tpc_eqRing_trans (tpc_congr_add hsum_ih_w htk_zero)
          (tpc_eqRing_trans (tpc_add_zero hΓne hdktm_lc)
            (tpc_congr_mul (tpc_eqRing_symm hd_ne) (tpc_eqRing_refl hΓne htm))))
    -- Case `k = m`:
    have hcase_eq : TPCCtx R ((Formula.eqInd (.fvar k) m) :: Γs)
        (.eqRing (.bigSum v (.succ (.fvar k)) t)
          (.mul (deltaLtTerm R (.succ (.fvar k)) m) tm)) := by
      have hΓeq : ∀ ψ ∈ (Formula.eqInd (.fvar k) m) :: Γs, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨(show (Formula.eqInd (R :=
          R) (.fvar k) m).IsLC from ⟨trivial, hm⟩),
          hΓs⟩
      have hkm_hyp : TPCCtx R ((Formula.eqInd (.fvar k) m) :: Γs) (.eqInd (.fvar k) m) :=
        CtxNoRingQ.hyp hΓeq List.mem_cons_self
      have htk_tm : TPCCtx R ((Formula.eqInd (.fvar k) m) :: Γs)
          (.eqRing (t.openInd 0 (.fvar k)) tm) :=
        eqInd_subst_ringTerm hkm_hyp ht
      have hd_eq_imp : TPCCtx R ((Formula.eqInd (.fvar k) m) :: Γs)
          ((Formula.eqInd (.fvar k) m).imp
            (.eqRing (deltaLtTerm R (.succ (.fvar k)) m)
              (.add (deltaLtTerm R (.fvar k) m) (.one R)))) := by
        refine tpcCtx_of_pureIndex_valid hΓeq
          ⟨(show (Formula.eqInd (R := R) (.fvar k) m).IsLC from ⟨trivial, hm⟩),
            ⟨deltaLtTerm_isLCAt (IndTerm.succ_isLC (s := .fvar k) trivial) hm,
              ⟨hdk_lc, RingTerm.one_isLC R⟩⟩⟩
          rfl rfl fun _ α ↦ ?_
        simp only [Formula.imp_eq_not_or, deltaLtTerm, IndTerm.succ_eq_add_one,
          IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
          IndTerm.const_eq_app, RingTerm.one_eq_const, RingTerm.const_eq_app,
          satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app,
          evalAlgRingAt_add, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        by_cases hkm : α.ind k = evalIndTermAt α.ind [] m
        · right
          rw [← hkm]
          simp
        · left; exact hkm
      have hd_eq := CtxNoRingQ.mp hAxLC' hd_eq_imp hkm_hyp
      have hsum_ih_w := CtxNoRingQ.weaken hAxLC' (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓeq hsum_ih
      have hdktm_lc : (RingTerm.mul (deltaLtTerm R (.fvar k) m) tm).IsLC := ⟨hdk_lc, htm⟩
      have hrhs : TPCCtx R ((Formula.eqInd (.fvar k) m) :: Γs)
          (.eqRing (.add (.mul (deltaLtTerm R (.fvar k) m) tm) tm)
            (.mul (deltaLtTerm R (.succ (.fvar k)) m) tm)) :=
        tpc_eqRing_trans
          (tpc_congr_add (tpc_eqRing_refl hΓeq hdktm_lc)
            (tpc_eqRing_symm (tpc_one_mul hΓeq htm)))
          (tpc_eqRing_trans
            (tpc_eqRing_symm (tpc_right_distrib hΓeq hdk_lc (RingTerm.one_isLC R) htm))
            (tpc_congr_mul (tpc_eqRing_symm hd_eq) (tpc_eqRing_refl hΓeq htm)))
      exact tpc_eqRing_trans
        (tpc_basic hΓeq (TPCBasicIndPCAxiom.bigSum_succ v (s := .fvar k) trivial ht))
        (tpc_eqRing_trans (tpc_congr_add hsum_ih_w htk_tm) hrhs)
    exact CtxNoRingQ.or_elim hAxLC' hlem hcase_ne hcase_eq
  have hind := CtxNoRingQ.ind_on k hn hb_lc hb_ind hk_Γ hk_b hbase hstep
  rw [hop_body n] at hind
  have hsum_n := CtxNoRingQ.mp hAxLC' hind (tpcCtx_leInd_refl hΓ hn)
  have hdn_imp : TPCCtx R Γ
      ((Formula.ltInd m n).imp (.eqRing (deltaLtTerm R n m) (.one R))) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨Formula.ltInd_isLC (R := R) hm hn, ⟨deltaLtTerm_isLCAt hn hm, RingTerm.one_isLC R⟩⟩
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, deltaLtTerm,
      RingTerm.one_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
      satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
      one_ne_zero, ↓reduceIte]
    by_cases hmn : evalIndTermAt α.ind [] m < evalIndTermAt α.ind [] n
    · right; simp [hmn]
    · left; simp [hmn]
  have hdn := CtxNoRingQ.mp hAxLC' hdn_imp hlt
  exact tpc_eqRing_trans hsum_n
    (tpc_eqRing_trans (tpc_congr_mul hdn (tpc_eqRing_refl hΓ htm)) (tpc_one_mul hΓ htm))

/-- Context-rule form of **Lemma `lem:sum_properties`, Item 4**
(`BA-SoS-full-version.tex:1436-1438`): if `m < n`, `t(m) = 1`, and `t(i) = 0` for all `i < n` with
`i ≠ m`, then `∑_{i < n} t(i) = 1`. -/
theorem bigSum_single_one_ctx (v : ℕ) {Γ : List (Formula R)}
    {m n : IndTerm} {t : RingTerm R}
    (hm : m.IsLC) (hn : n.IsLC) (ht : t.IsLCAt 1 0)
    (hlt : TPCCtx R Γ (.ltInd m n))
    (hm1 : TPCCtx R Γ (.eqRing (t.openInd 0 m) (.one R)))
    (hzero : ∀ j : ℕ, j ∉ m.freeIndVars ∪ n.freeIndVars ∪ t.freeIndVars ∪
        Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅ →
      TPCCtx R ((Formula.not (.eqInd (.fvar j) m)) :: (Formula.ltInd (.fvar j) n) :: Γ)
        (.eqRing (t.openInd 0 (.fvar j)) (.zero R))) :
    TPCCtx R Γ (.eqRing (.bigSum v n t) (.one R)) :=
  tpc_eqRing_trans (bigSum_single_eq_ctx v hm hn ht hlt hzero) hm1

/-- **Lemma `lem:sum_properties`, Item 4** (`BA-SoS-full-version.tex:1436-1438`, `1456-1459`):
$\mathsf{TPC}_{\mathcal{R}} \vdash (m < n \land t(m) = 1 \land
\forall i < n\,(i \neq m \to t(i) = 0)) \to \sum_{i < n} t(i) = 1$. -/
theorem bigSum_single_one_provable (v : ℕ) {m n : IndTerm} {t : RingTerm R}
    (hm : m.IsLC) (hn : n.IsLC) (ht : t.IsLCAt 1 0) :
    TPCNoRingQProvable R
      ((((Formula.ltInd m n).and (.eqRing (t.openInd 0 m) (.one R))).and
        (.forallInd v ((Formula.ltInd (.bvar 0) n).imp
          (((Formula.eqInd (.bvar 0) m).not).imp (.eqRing t (.zero R)))))).imp
        (.eqRing (.bigSum v n t) (.one R))) := by
  let qBody : Formula R :=
    (Formula.ltInd (.bvar 0) n).imp
      (((Formula.eqInd (.bvar 0) m).not).imp (.eqRing t (.zero R)))
  have hq_lc : qBody.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨Nat.zero_lt_one, IndTerm.isLCAt_of_isLC hm 1⟩, ⟨ht, RingTerm.const_isLCAt 0 1 0⟩⟩⟩
  let hypF : Formula R :=
    ((Formula.ltInd m n).and (.eqRing (t.openInd 0 m) (.one R))).and (.forallInd v qBody)
  have hhyp_lc : hypF.IsLC :=
    ⟨⟨Formula.ltInd_isLC (R := R) hm hn, ⟨RingTerm.openInd_isLCAt ht hm, RingTerm.one_isLC R⟩⟩,
      hq_lc⟩
  refine CtxNoRingQ.toFOL (CtxNoRingQ.imp_intro ?_)
  have hΓ : ∀ ψ ∈ [hypF], ψ.IsLC := List.forall_mem_singleton.mpr hhyp_lc
  have hH : TPCCtx R [hypF] hypF := CtxNoRingQ.hyp hΓ List.mem_cons_self
  have hL := CtxNoRingQ.and_left hAxLC' hH
  have hlt := CtxNoRingQ.and_left hAxLC' hL
  have hm1 := CtxNoRingQ.and_right hAxLC' hL
  have hall := CtxNoRingQ.and_right hAxLC' hH
  refine bigSum_single_one_ctx v hm hn ht hlt hm1 fun j _ ↦ ?_
  have hΓj : ∀ ψ ∈ (Formula.not (.eqInd (.fvar j) m)) :: (Formula.ltInd (.fvar j) n) :: [hypF],
      ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨(show (Formula.eqInd (R := R) (.fvar j) m).IsLC from ⟨trivial, hm⟩),
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar j) trivial hn, hΓ⟩⟩
  have hall_w := CtxNoRingQ.weaken hAxLC'
    (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΓj hall
  have hj_inst := CtxNoRingQ.forallInd_elim hAxLC' v (s := .fvar j) trivial hq_lc hall_w
  have hop_q : qBody.openInd 0 (.fvar j) =
      (Formula.ltInd (.fvar j) n).imp
        (((Formula.eqInd (.fvar j) m).not).imp
          (.eqRing (t.openInd 0 (.fvar j)) (.zero R))) := by
    change ((Formula.ltInd (.bvar 0) n).openInd 0 (.fvar j)).imp
      ((((Formula.eqInd (.bvar 0) m).not).openInd 0 (.fvar j)).imp
        ((Formula.eqRing t (.zero R)).openInd 0 (.fvar j))) = _
    rw [openInd_ltInd_bvar0 hn]
    simp [Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
      IndTerm.openInd_bvar, IndTerm.openInd_of_isLC hm 0 (.fvar j),
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar j)]
  rw [hop_q] at hj_inst
  exact CtxNoRingQ.mp hAxLC'
    (CtxNoRingQ.mp hAxLC' hj_inst
      (CtxNoRingQ.hyp hΓj (List.mem_cons_of_mem _ List.mem_cons_self)))
    (CtxNoRingQ.hyp hΓj List.mem_cons_self)

theorem evalStdRing_rhoTerm (A : ℕ → R) (α : Assignment R) (n : IndTerm) :
    evalStdRing A α (rhoTerm R n) = (evalIndTerm α.ind n : R) := by
  simp [rhoTerm, evalStdRing_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_app,
    evalAlgRingAt_bigSum, evalIndTerm_eq_at_nil, RingTerm.one_eq_const, RingTerm.const_eq_app]

theorem rhoTerm_zero_provable {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) :
    TPCCtx R Γ (.eqRing (rhoTerm R .zero) (.zero R)) :=
  tpc_basic hΓ (.bigSum_zero 0 (RingTerm.const_isLCAt (1 : R) 1 0))

theorem rhoTerm_succ_provable {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {n : IndTerm} (hn : n.IsLC) :
    TPCCtx R Γ (.eqRing (rhoTerm R (.succ n)) (.add (rhoTerm R n) (.one R))) := by
  have h := tpc_basic hΓ
    (.bigSum_succ 0 hn (show (RingTerm.one R).IsLCAt 1 0 from RingTerm.const_isLCAt (1 : R) 1 0))
  rwa [RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl n] at h

end BigSumProperties

end Papers.arxiv_2105_07531
