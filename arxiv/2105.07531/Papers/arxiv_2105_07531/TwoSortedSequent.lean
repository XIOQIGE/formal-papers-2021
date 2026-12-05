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

public import Papers.arxiv_2105_07531.PropositionalTranslation

/-!
# Two-Sorted Gentzen Sequent Calculus and Substitution (§§6.1, 8 of `arXiv:2105.07531`)

This module defines the free-cut rank `Formula.freeCutRank`, extra initial sequent
specifications (`IsValidSeqAx`, `EmptySeqAx`, `SoSSeqAx`), the height- and cut-rank-indexed
sequent calculus `LKSeqAt` (`LKRAt`, `LKSosAt`), and height-preserving simultaneous substitution
(`LKSeqAt.psubst`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


/-! ### 1. Free-Cut Rank & Subformula Rank Drop -/

/-- Free-cut rank of an $\mathcal{L}_=^{\mathcal{R}}$ formula: `0` on anchored formulas in
$\Phi_=^{\mathcal{R}}$, and `φ.logicalSize + 1` on non-$\Phi_=^{\mathcal{R}}$ formulas. -/
noncomputable def Formula.freeCutRank {R : Type*} (φ : Formula R) : ℕ :=
  by classical exact if φ.IsIndPC then 0 else φ.logicalSize + 1

theorem Formula.freeCutRank_eq_zero_iff {R : Type*} {φ : Formula R} :
    φ.freeCutRank = 0 ↔ φ.IsIndPC := by
  classical
  unfold freeCutRank
  split_ifs with h
  · simp [h]
  · simp [h]

theorem Formula.not_isIndPC_of_pos_freeCutRank {R : Type*} {φ : Formula R}
    (h : 0 < φ.freeCutRank) : ¬ φ.IsIndPC := by
  intro hInd
  rw [freeCutRank_eq_zero_iff.mpr hInd] at h
  exact Nat.lt_irrefl 0 h

theorem Formula.freeCutRank_le_succ_logicalSize {R : Type*} (φ : Formula R) :
    φ.freeCutRank ≤ φ.logicalSize + 1 := by
  classical
  unfold freeCutRank
  split_ifs <;> omega

theorem Formula.freeCutRank_psubst_le {R : Type*} (φ : Formula R)
    (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (φ.psubst σ_i σ_r).freeCutRank ≤ φ.freeCutRank := by
  classical
  by_cases h : φ.IsIndPC
  · rw [freeCutRank_eq_zero_iff.mpr (h.psubst σ_i σ_r)]
    exact Nat.zero_le _
  · have h1 := (φ.psubst σ_i σ_r).freeCutRank_le_succ_logicalSize
    have h2 : φ.freeCutRank = φ.logicalSize + 1 := by simp [freeCutRank, h]
    simpa [h2] using h1

theorem Formula.freeCutRank_lt_of_not {R : Type*} {ψ : Formula R}
    (h : ¬ (Formula.not ψ).IsIndPC) : ψ.freeCutRank < (Formula.not ψ).freeCutRank := by
  have heq : (Formula.not ψ).freeCutRank = ψ.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have hle := ψ.freeCutRank_le_succ_logicalSize
  omega

theorem Formula.freeCutRank_lt_of_or {R : Type*} {ψ₁ ψ₂ : Formula R}
    (h : ¬ (Formula.or ψ₁ ψ₂).IsIndPC) :
    ψ₁.freeCutRank < (Formula.or ψ₁ ψ₂).freeCutRank ∧
      ψ₂.freeCutRank < (Formula.or ψ₁ ψ₂).freeCutRank := by
  have heq : (Formula.or ψ₁ ψ₂).freeCutRank = max ψ₁.logicalSize ψ₂.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have h₁ := ψ₁.freeCutRank_le_succ_logicalSize
  have h₂ := ψ₂.freeCutRank_le_succ_logicalSize
  omega

theorem Formula.freeCutRank_lt_of_and {R : Type*} {ψ₁ ψ₂ : Formula R}
    (h : ¬ (Formula.and ψ₁ ψ₂).IsIndPC) :
    ψ₁.freeCutRank < (Formula.and ψ₁ ψ₂).freeCutRank ∧
      ψ₂.freeCutRank < (Formula.and ψ₁ ψ₂).freeCutRank := by
  have heq : (Formula.and ψ₁ ψ₂).freeCutRank = max ψ₁.logicalSize ψ₂.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have h₁ := ψ₁.freeCutRank_le_succ_logicalSize
  have h₂ := ψ₂.freeCutRank_le_succ_logicalSize
  omega

theorem Formula.freeCutRank_lt_of_forallInd {R : Type*} {v : ℕ} {body : Formula R}
    (h : ¬ (Formula.forallInd v body).IsIndPC) (s : IndTerm) :
    (body.openInd 0 s).freeCutRank < (Formula.forallInd v body).freeCutRank := by
  have heq : (Formula.forallInd v body).freeCutRank = body.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have hle := (body.openInd 0 s).freeCutRank_le_succ_logicalSize
  rw [Formula.logicalSize_openInd] at hle
  omega

theorem Formula.freeCutRank_lt_of_existsInd {R : Type*} {v : ℕ} {body : Formula R}
    (h : ¬ (Formula.existsInd v body).IsIndPC) (s : IndTerm) :
    (body.openInd 0 s).freeCutRank < (Formula.existsInd v body).freeCutRank := by
  have heq : (Formula.existsInd v body).freeCutRank = body.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have hle := (body.openInd 0 s).freeCutRank_le_succ_logicalSize
  rw [Formula.logicalSize_openInd] at hle
  omega

theorem Formula.freeCutRank_lt_of_forallRing {R : Type*} {y : ℕ} {body : Formula R}
    (h : ¬ (Formula.forallRing y body).IsIndPC) (r : RingTerm R) :
    (body.openRing 0 r).freeCutRank < (Formula.forallRing y body).freeCutRank := by
  have heq : (Formula.forallRing y body).freeCutRank = body.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have hle := (body.openRing 0 r).freeCutRank_le_succ_logicalSize
  rw [Formula.logicalSize_openRing] at hle
  omega

theorem Formula.freeCutRank_lt_of_existsRing {R : Type*} {y : ℕ} {body : Formula R}
    (h : ¬ (Formula.existsRing y body).IsIndPC) (r : RingTerm R) :
    (body.openRing 0 r).freeCutRank < (Formula.existsRing y body).freeCutRank := by
  have heq : (Formula.existsRing y body).freeCutRank = body.logicalSize + 2 := by
    classical simp [freeCutRank, h, logicalSize]
  have hle := (body.openRing 0 r).freeCutRank_le_succ_logicalSize
  rw [Formula.logicalSize_openRing] at hle
  omega

/-! ### 2. Extra Initial Sequents & Two-Sorted Sequent Calculus `LKSeqAt` -/

/-- Well-formedness specification for extra non-logical initial sequents (`EmptySeqAx` for
$\mathsf{LKR}$, `SoSSeqAx` for $\mathsf{LKSos}$). -/
structure IsValidSeqAx {R : Type*} (ExtraAx : List (Formula R) → List (Formula R) → Prop) :
    Prop where
  /-- Every formula in an extra initial sequent is locally closed. -/
  isLC : ∀ {Γ Δ}, ExtraAx Γ Δ → (∀ φ ∈ Γ, φ.IsLC) ∧ (∀ ψ ∈ Δ, ψ.IsLC)
  /-- Every formula in an extra initial sequent belongs to $\Phi_=^{\mathcal{R}}$. -/
  isIndPC : ∀ {Γ Δ}, ExtraAx Γ Δ → (∀ φ ∈ Γ, φ.IsIndPC) ∧ (∀ ψ ∈ Δ, ψ.IsIndPC)
  /-- Every formula in an extra initial sequent is ring-quantifier-free. -/
  noRingQ : ∀ {Γ Δ}, ExtraAx Γ Δ →
    (∀ φ ∈ Γ, φ.NoRingQuantifiers) ∧ (∀ ψ ∈ Δ, ψ.NoRingQuantifiers)
  /-- Extra initial sequents are closed under simultaneous term substitution. -/
  psubst : ∀ {Γ Δ}, ExtraAx Γ Δ → ∀ {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R},
    (∀ v, (σ_i v).IsLC) → (∀ y, (σ_r y).IsLC) →
    ExtraAx (Γ.map fun φ ↦ φ.psubst σ_i σ_r) (Δ.map fun ψ ↦ ψ.psubst σ_i σ_r)

/-- Empty extra-axiom relation (yielding $\mathsf{LKR}$). -/
@[expose] def EmptySeqAx (R : Type*) : List (Formula R) → List (Formula R) → Prop :=
  fun _ _ ↦ False

theorem isValidSeqAx_empty (R : Type*) : IsValidSeqAx (EmptySeqAx R) where
  isLC h := False.elim h
  isIndPC h := False.elim h
  noRingQ h := False.elim h
  psubst h := False.elim h

/-- Extra initial sequents of $\mathsf{LKSos}$ (`BA-SoS-full-version.tex:3089-3116`). -/
inductive SoSSeqAx : List (Formula ℝ) → List (Formula ℝ) → Prop
  | boolean {s : IndTerm} (hs : s.IsLC) :
      SoSSeqAx [] [.eqRing (.mul (.oracle s) (.sub (.one ℝ) (.oracle s))) (.zero ℝ)]
  | sos (v : ℕ) {s_j s_n : IndTerm} {body : RingTerm ℝ}
      (hj : s_j.IsLC) (hn : s_n.IsLC) (hb : body.IsLCAt 1 0) :
      SoSSeqAx [.eqRing (.bigSum v s_n (.sq body)) (.zero ℝ), .ltInd s_j s_n]
        [.eqRing (body.openInd 0 s_j) (.zero ℝ)]

theorem isValidSeqAx_sos : IsValidSeqAx SoSSeqAx where
  isLC h := by
    cases h with
    | boolean hs =>
      exact ⟨by simp, List.forall_mem_singleton.mpr
        ⟨⟨hs, ⟨RingTerm.one_isLC ℝ, hs⟩⟩, RingTerm.zero_isLC ℝ⟩⟩
    | sos _ hj hn hb =>
      refine ⟨?_, List.forall_mem_singleton.mpr ⟨hb.openInd_isLCAt hj, RingTerm.zero_isLC ℝ⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact ⟨⟨hn, ⟨hb, hb⟩⟩, RingTerm.zero_isLC ℝ⟩
      · exact ⟨IndTerm.ltChar_isLC hj hn, IndTerm.one_isLC⟩
  isIndPC h := by
    cases h with
    | boolean _ =>
      exact ⟨by simp, List.forall_mem_singleton.mpr (.eqRing _ _)⟩
    | sos _ _ _ _ =>
      refine ⟨?_, List.forall_mem_singleton.mpr (.eqRing _ _)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact .eqRing _ _
      · exact .eqInd _ _
  noRingQ h := by
    cases h with
    | boolean _ => exact ⟨by simp, List.forall_mem_singleton.mpr trivial⟩
    | sos _ _ _ _ =>
      refine ⟨?_, List.forall_mem_singleton.mpr trivial⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> trivial
  psubst h := by
    intro σ_i σ_r hσi hσr
    have ho_r : (RingTerm.one ℝ).psubst σ_i σ_r = .one ℝ := by
      simp only [RingTerm.one_eq_const, RingTerm.const_eq_app,
        RingTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    have hz_r : (RingTerm.zero ℝ).psubst σ_i σ_r = .zero ℝ := by
      simp only [RingTerm.zero_eq_const, RingTerm.const_eq_app,
        RingTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    have ho_i : IndTerm.one.psubst σ_i = .one := by
      simp only [IndTerm.one_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    cases h with
    | boolean hs =>
      simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
        Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
        Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
        RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
        RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum,
        RingTerm.sub_eq_add_neg, ho_r, hz_r] using
        SoSSeqAx.boolean (hs.psubst_isLCAt hσi)
    | @sos v s_j s_n body hj hn hb =>
      have hlt_sub : (Formula.ltInd (R := ℝ) s_j s_n).psubst σ_i σ_r =
          .ltInd (s_j.psubst σ_i) (s_n.psubst σ_i) := by
        simp only [Formula.ltInd_eq_eqInd, Formula.psubst_eqInd, ho_i,
          IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.psubst_app]
        congr 2; funext x; by_cases hx : x.val = 0 <;> simp [hx]
      simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
        Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
        Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
        RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
        RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum,
        RingTerm.sq_eq_mul_self, hz_r, hlt_sub, body.psubst_openInd 0 hσi hσr] using
        SoSSeqAx.sos v (hj.psubst_isLCAt hσi) (hn.psubst_isLCAt hσi)
          (hb.psubst_isLCAt hσi hσr)

/-- Two-sorted Gentzen sequent calculus indexed by cut-rank bound `c` (every cut formula has
`freeCutRank < c`, so `c = 1` means zero free cuts) and derivation height `h`
(`BA-SoS-full-version.tex:2102-2148`). -/
inductive LKSeqAt (R : Type*) [CommRing R]
    (ExtraAx : List (Formula R) → List (Formula R) → Prop) (allowRingQ : Prop) (c : ℕ) :
    ℕ → List (Formula R) → List (Formula R) → Prop
  | id {φ : Formula R} (hφ : φ.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [φ] [φ]
  | basic {φ : Formula R} (hb : TPCBasicIndPCAxiom R φ) :
      LKSeqAt R ExtraAx allowRingQ c 0 [] [φ]
  | domain {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqRing (.mul t₁ t₂) (.zero R)]
        [.eqRing t₁ (.zero R), .eqRing t₂ (.zero R)]
  | eqInd_refl {s : IndTerm} (hs : s.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [] [.eqInd s s]
  | eqRing_refl {t : RingTerm R} (ht : t.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [] [.eqRing t t]
  | eqInd_symm {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqInd s₁ s₂] [.eqInd s₂ s₁]
  | eqRing_symm {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqRing t₁ t₂] [.eqRing t₂ t₁]
  | eqInd_trans {s₁ s₂ s₃ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (h₃ : s₃.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqInd s₁ s₂, .eqInd s₂ s₃] [.eqInd s₁ s₃]
  | eqRing_trans {t₁ t₂ t₃ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) (h₃ : t₃.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqRing t₁ t₂, .eqRing t₂ t₃] [.eqRing t₁ t₃]
  | congr_indApp (k : ℕ) (f : (Fin k → ℕ) → ℕ) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0
        ((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j))
        [.eqInd (.app k f args₁) (.app k f args₂)]
  | congr_ringApp (k : ℕ) (f : (Fin k → ℕ) → R) {args₁ args₂ : Fin k → IndTerm}
      (h₁ : ∀ j, (args₁ j).IsLC) (h₂ : ∀ j, (args₂ j).IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0
        ((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j))
        [.eqRing (.app k f args₁) (.app k f args₂)]
  | congr_oracle {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqInd s₁ s₂] [.eqRing (.oracle s₁) (.oracle s₂)]
  | congr_add {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqRing t₁ t₁', .eqRing t₂ t₂']
        [.eqRing (.add t₁ t₂) (.add t₁' t₂')]
  | congr_neg {t₁ t₂ : RingTerm R} (h₁ : t₁.IsLC) (h₂ : t₂.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqRing t₁ t₂] [.eqRing (.neg t₁) (.neg t₂)]
  | congr_mul {t₁ t₁' t₂ t₂' : RingTerm R}
      (h₁ : t₁.IsLC) (h₁' : t₁'.IsLC) (h₂ : t₂.IsLC) (h₂' : t₂'.IsLC) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqRing t₁ t₁', .eqRing t₂ t₂']
        [.eqRing (.mul t₁ t₂) (.mul t₁' t₂')]
  | congr_bigSum_bound (v : ℕ) {s₁ s₂ : IndTerm} {body : RingTerm R}
      (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) (hb : body.IsLCAt 1 0) :
      LKSeqAt R ExtraAx allowRingQ c 0 [.eqInd s₁ s₂]
        [.eqRing (.bigSum v s₁ body) (.bigSum v s₂ body)]
  | extra {Γ Δ} (hex : ExtraAx Γ Δ) :
      LKSeqAt R ExtraAx allowRingQ c 0 Γ Δ
  | struct {h Γ₀ Δ₀ Γ Δ}
      (hΓ : ∀ φ ∈ Γ₀, φ ∈ Γ) (hΔ : ∀ ψ ∈ Δ₀, ψ ∈ Δ)
      (hΓ_lc : ∀ φ ∈ Γ, φ.IsLC) (hΔ_lc : ∀ ψ ∈ Δ, ψ.IsLC)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ₀ Δ₀) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ Δ
  | not_left {h φ Γ Δ} (d : LKSeqAt R ExtraAx allowRingQ c h Γ (φ :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) (φ.not :: Γ) Δ
  | not_right {h φ Γ Δ} (d : LKSeqAt R ExtraAx allowRingQ c h (φ :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ (φ.not :: Δ)
  | or_left {h₁ h₂ φ ψ Γ Δ}
      (d₁ : LKSeqAt R ExtraAx allowRingQ c h₁ (φ :: Γ) Δ)
      (d₂ : LKSeqAt R ExtraAx allowRingQ c h₂ (ψ :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (max h₁ h₂ + 1) ((φ.or ψ) :: Γ) Δ
  | or_right {h φ ψ Γ Δ}
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ (φ :: ψ :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ ((φ.or ψ) :: Δ)
  | and_left {h φ ψ Γ Δ}
      (d : LKSeqAt R ExtraAx allowRingQ c h (φ :: ψ :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) ((φ.and ψ) :: Γ) Δ
  | and_right {h₁ h₂ φ ψ Γ Δ}
      (d₁ : LKSeqAt R ExtraAx allowRingQ c h₁ Γ (φ :: Δ))
      (d₂ : LKSeqAt R ExtraAx allowRingQ c h₂ Γ (ψ :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (max h₁ h₂ + 1) Γ ((φ.and ψ) :: Δ)
  | forallInd_left (v : ℕ) {h s body Γ Δ} (hs : s.IsLC) (hb : body.IsLCAt 1 0)
      (d : LKSeqAt R ExtraAx allowRingQ c h ((body.openInd 0 s) :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) ((.forallInd v body) :: Γ) Δ
  | forallInd_right (v i' : ℕ) {h body Γ Δ} (hb : body.IsLCAt 1 0)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ, i' ∉ χ.freeIndVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openInd 0 (.fvar i')) :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ ((.forallInd v body) :: Δ)
  | existsInd_left (v i' : ℕ) {h body Γ Δ} (hb : body.IsLCAt 1 0)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ, i' ∉ χ.freeIndVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h ((body.openInd 0 (.fvar i')) :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) ((.existsInd v body) :: Γ) Δ
  | existsInd_right (v : ℕ) {h s body Γ Δ} (hs : s.IsLC) (hb : body.IsLCAt 1 0)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openInd 0 s) :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ ((.existsInd v body) :: Δ)
  | forallRing_left (y : ℕ) {h t body Γ Δ} (hrq : allowRingQ) (ht : t.IsLC)
      (hb : body.IsLCAt 0 1)
      (d : LKSeqAt R ExtraAx allowRingQ c h ((body.openRing 0 t) :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) ((.forallRing y body) :: Γ) Δ
  | forallRing_right (y y' : ℕ) {h body Γ Δ} (hrq : allowRingQ) (hb : body.IsLCAt 0 1)
      (hy'_b : y' ∉ body.freeRingVars)
      (hy'_Γ : ∀ χ ∈ Γ, y' ∉ χ.freeRingVars) (hy'_Δ : ∀ χ ∈ Δ, y' ∉ χ.freeRingVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openRing 0 (.fvar y')) :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ ((.forallRing y body) :: Δ)
  | existsRing_left (y y' : ℕ) {h body Γ Δ} (hrq : allowRingQ) (hb : body.IsLCAt 0 1)
      (hy'_b : y' ∉ body.freeRingVars)
      (hy'_Γ : ∀ χ ∈ Γ, y' ∉ χ.freeRingVars) (hy'_Δ : ∀ χ ∈ Δ, y' ∉ χ.freeRingVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h ((body.openRing 0 (.fvar y')) :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) ((.existsRing y body) :: Γ) Δ
  | existsRing_right (y : ℕ) {h t body Γ Δ} (hrq : allowRingQ) (ht : t.IsLC)
      (hb : body.IsLCAt 0 1)
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ ((body.openRing 0 t) :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) Γ ((.existsRing y body) :: Δ)
  | ind (i' : ℕ) {h : ℕ} {s : IndTerm} {body : Formula R} {Γ Δ : List (Formula R)}
      (hs : s.IsLC) (hb : body.IsLCAt 1 0) (hInd : body.IsIndPC)
      (hi'_b : i' ∉ body.freeIndVars)
      (hi'_Γ : ∀ χ ∈ Γ, i' ∉ χ.freeIndVars) (hi'_Δ : ∀ χ ∈ Δ, i' ∉ χ.freeIndVars)
      (d : LKSeqAt R ExtraAx allowRingQ c h ((body.openInd 0 (.fvar i')) :: Γ)
        ((body.openInd 0 (.succ (.fvar i'))) :: Δ)) :
      LKSeqAt R ExtraAx allowRingQ c (h + 1) ((body.openInd 0 .zero) :: Γ) ((body.openInd 0 s) :: Δ)
  | cut {h₁ h₂ ψ Γ Δ} (hcut : ψ.freeCutRank < c)
      (d₁ : LKSeqAt R ExtraAx allowRingQ c h₁ Γ (ψ :: Δ))
      (d₂ : LKSeqAt R ExtraAx allowRingQ c h₂ (ψ :: Γ) Δ) :
      LKSeqAt R ExtraAx allowRingQ c (max h₁ h₂ + 1) Γ Δ

/-- The two-sorted sequent calculus $\mathsf{LKR}$ (`BA-SoS-full-version.tex:2100-2148`). -/
abbrev LKRAt (R : Type*) [CommRing R] := LKSeqAt R (EmptySeqAx R) True

/-- Ring-quantifier-free $\mathsf{LKR}$ derivations (no ring $\forall/\exists$ rules). -/
abbrev LKRNoRingQAt (R : Type*) [CommRing R] := LKSeqAt R (EmptySeqAx R) False

/-- Unindexed derivability in $\mathsf{LKR}$. -/
@[expose] def LKRDerivable (R : Type*) [CommRing R] (Γ Δ : List (Formula R)) : Prop :=
  ∃ c h, LKRAt R c h Γ Δ

/-- Unindexed ring-quantifier-free derivability in $\mathsf{LKR}$. -/
@[expose] def LKRNoRingQDerivable (R : Type*) [CommRing R] (Γ Δ : List (Formula R)) : Prop :=
  ∃ c h, LKRNoRingQAt R c h Γ Δ

/-- The two-sorted sequent calculus $\mathsf{LKSos}$ (`BA-SoS-full-version.tex:3086-3116`). -/
abbrev LKSosAt := LKSeqAt ℝ SoSSeqAx True

/-- Unindexed derivability in $\mathsf{LKSos}$. -/
@[expose] def LKSosDerivable (Γ Δ : List (Formula ℝ)) : Prop :=
  ∃ c h, LKSosAt c h Γ Δ

/-! ### 3. Local Closure, Monotonicity, and Height-Preserving Substitution -/

theorem LKSeqAt.isLC {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c h : ℕ} {Γ Δ : List (Formula R)}
    (d : LKSeqAt R ExtraAx allowRingQ c h Γ Δ) :
    (∀ φ ∈ Γ, φ.IsLC) ∧ (∀ ψ ∈ Δ, ψ.IsLC) := by
  induction d with
  | id hφ => exact ⟨List.forall_mem_singleton.mpr hφ, List.forall_mem_singleton.mpr hφ⟩
  | basic hb => exact ⟨by simp, List.forall_mem_singleton.mpr hb.isLC⟩
  | domain h₁ h₂ =>
    refine ⟨List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, RingTerm.zero_isLC R⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨‹_›, RingTerm.zero_isLC R⟩
  | eqInd_refl hs => exact ⟨by simp, List.forall_mem_singleton.mpr ⟨hs, hs⟩⟩
  | eqRing_refl ht => exact ⟨by simp, List.forall_mem_singleton.mpr ⟨ht, ht⟩⟩
  | eqInd_symm h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨h₁, h₂⟩, List.forall_mem_singleton.mpr ⟨h₂, h₁⟩⟩
  | eqRing_symm h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨h₁, h₂⟩, List.forall_mem_singleton.mpr ⟨h₂, h₁⟩⟩
  | eqInd_trans h₁ h₂ h₃ =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨h₁, h₃⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨h₁, h₂⟩, ⟨h₂, h₃⟩]
  | eqRing_trans h₁ h₂ h₃ =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨h₁, h₃⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨h₁, h₂⟩, ⟨h₂, h₃⟩]
  | congr_indApp _ _ h₁ h₂ =>
    refine ⟨List.forall_mem_map.mpr fun j _ ↦ ⟨h₁ j, h₂ j⟩,
      List.forall_mem_singleton.mpr ⟨h₁, h₂⟩⟩
  | congr_ringApp _ _ h₁ h₂ =>
    refine ⟨List.forall_mem_map.mpr fun j _ ↦ ⟨h₁ j, h₂ j⟩,
      List.forall_mem_singleton.mpr ⟨h₁, h₂⟩⟩
  | congr_oracle h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨h₁, h₂⟩, List.forall_mem_singleton.mpr ⟨h₁, h₂⟩⟩
  | congr_add h₁ h₁' h₂ h₂' =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩]
  | congr_neg h₁ h₂ =>
    exact ⟨List.forall_mem_singleton.mpr ⟨h₁, h₂⟩, List.forall_mem_singleton.mpr ⟨h₁, h₂⟩⟩
  | congr_mul h₁ h₁' h₂ h₂' =>
    refine ⟨?_, List.forall_mem_singleton.mpr ⟨⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩]
  | congr_bigSum_bound _ h₁ h₂ hb =>
    exact ⟨List.forall_mem_singleton.mpr ⟨h₁, h₂⟩,
      List.forall_mem_singleton.mpr ⟨⟨h₁, hb⟩, ⟨h₂, hb⟩⟩⟩
  | extra hex => exact hValid.isLC hex
  | struct _ _ hΓ_lc hΔ_lc _ _ => exact ⟨hΓ_lc, hΔ_lc⟩
  | @not_left _ φ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨ih.2 φ List.mem_cons_self, ih.1⟩,
      fun ψ hψ ↦ ih.2 ψ (List.mem_cons_of_mem _ hψ)⟩
  | @not_right _ φ _ _ _ ih =>
    exact ⟨fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ),
      List.forall_mem_cons.mpr ⟨ih.1 φ List.mem_cons_self, ih.2⟩⟩
  | or_left _ _ ih₁ ih₂ =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨ih₁.1 _ List.mem_cons_self, ih₂.1 _ List.mem_cons_self⟩,
      fun χ hχ ↦ ih₁.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih₁.2⟩
  | or_right _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr
      ⟨⟨ih.2 _ List.mem_cons_self, ih.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
        fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))⟩⟩
  | and_left _ ih =>
    exact ⟨List.forall_mem_cons.mpr
      ⟨⟨ih.1 _ List.mem_cons_self, ih.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
        fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))⟩, ih.2⟩
  | and_right _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1, List.forall_mem_cons.mpr
      ⟨⟨ih₁.2 _ List.mem_cons_self, ih₂.2 _ List.mem_cons_self⟩,
        fun χ hχ ↦ ih₁.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | forallInd_left _ _ hb _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | forallInd_right _ _ hb _ _ _ _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | existsInd_left _ _ hb _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | existsInd_right _ _ hb _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | forallRing_left _ _ _ hb _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | forallRing_right _ _ _ hb _ _ _ _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | existsRing_left _ _ _ hb _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩, ih.2⟩
  | existsRing_right _ _ _ hb _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨hb, fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | ind _ hs hb _ _ _ _ _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt IndTerm.zero_isLC,
        fun χ hχ ↦ ih.1 χ (List.mem_cons_of_mem _ hχ)⟩,
      List.forall_mem_cons.mpr ⟨hb.openInd_isLCAt hs,
        fun χ hχ ↦ ih.2 χ (List.mem_cons_of_mem _ hχ)⟩⟩
  | cut _ _ _ ih₁ _ =>
    exact ⟨ih₁.1, fun χ hχ ↦ ih₁.2 χ (List.mem_cons_of_mem _ hχ)⟩

theorem LKSeqAt.mono_cutRank {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop} {c₁ c₂ h : ℕ}
    {Γ Δ : List (Formula R)} (d : LKSeqAt R ExtraAx allowRingQ c₁ h Γ Δ) (hle : c₁ ≤ c₂) :
    LKSeqAt R ExtraAx allowRingQ c₂ h Γ Δ := by
  induction d with
  | id hφ => exact .id hφ
  | basic hb => exact .basic hb
  | domain h₁ h₂ => exact .domain h₁ h₂
  | eqInd_refl hs => exact .eqInd_refl hs
  | eqRing_refl ht => exact .eqRing_refl ht
  | eqInd_symm h₁ h₂ => exact .eqInd_symm h₁ h₂
  | eqRing_symm h₁ h₂ => exact .eqRing_symm h₁ h₂
  | eqInd_trans h₁ h₂ h₃ => exact .eqInd_trans h₁ h₂ h₃
  | eqRing_trans h₁ h₂ h₃ => exact .eqRing_trans h₁ h₂ h₃
  | congr_indApp k f h₁ h₂ => exact .congr_indApp k f h₁ h₂
  | congr_ringApp k f h₁ h₂ => exact .congr_ringApp k f h₁ h₂
  | congr_oracle h₁ h₂ => exact .congr_oracle h₁ h₂
  | congr_add h₁ h₁' h₂ h₂' => exact .congr_add h₁ h₁' h₂ h₂'
  | congr_neg h₁ h₂ => exact .congr_neg h₁ h₂
  | congr_mul h₁ h₁' h₂ h₂' => exact .congr_mul h₁ h₁' h₂ h₂'
  | congr_bigSum_bound v h₁ h₂ hb => exact .congr_bigSum_bound v h₁ h₂ hb
  | extra hex => exact .extra hex
  | struct hΓ hΔ hΓ_lc hΔ_lc _ ih => exact .struct hΓ hΔ hΓ_lc hΔ_lc ih
  | not_left _ ih => exact .not_left ih
  | not_right _ ih => exact .not_right ih
  | or_left _ _ ih₁ ih₂ => exact .or_left ih₁ ih₂
  | or_right _ ih => exact .or_right ih
  | and_left _ ih => exact .and_left ih
  | and_right _ _ ih₁ ih₂ => exact .and_right ih₁ ih₂
  | forallInd_left v hs hb _ ih => exact .forallInd_left v hs hb ih
  | forallInd_right v i' hb hi₁ hi₂ hi₃ _ ih => exact .forallInd_right v i' hb hi₁ hi₂ hi₃ ih
  | existsInd_left v i' hb hi₁ hi₂ hi₃ _ ih => exact .existsInd_left v i' hb hi₁ hi₂ hi₃ ih
  | existsInd_right v hs hb _ ih => exact .existsInd_right v hs hb ih
  | forallRing_left y hrq ht hb _ ih => exact .forallRing_left y hrq ht hb ih
  | forallRing_right y y' hrq hb hy₁ hy₂ hy₃ _ ih =>
    exact .forallRing_right y y' hrq hb hy₁ hy₂ hy₃ ih
  | existsRing_left y y' hrq hb hy₁ hy₂ hy₃ _ ih =>
    exact .existsRing_left y y' hrq hb hy₁ hy₂ hy₃ ih
  | existsRing_right y hrq ht hb _ ih => exact .existsRing_right y hrq ht hb ih
  | ind i' hs hb hInd hi₁ hi₂ hi₃ _ ih => exact .ind i' hs hb hInd hi₁ hi₂ hi₃ ih
  | cut hcut _ _ ih₁ ih₂ => exact .cut (Nat.lt_of_lt_of_le hcut hle) ih₁ ih₂

private theorem mem_foldr_freeIndVars {R : Type*} {xs : List (Formula R)} {ξ : Formula R}
    (hξ : ξ ∈ xs) : ξ.freeIndVars ⊆ xs.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅ := by
  induction xs with
  | nil => simp at hξ
  | cons x xs ih =>
    rcases List.mem_cons.mp hξ with rfl | hξ
    · exact Finset.subset_union_left
    · exact (ih hξ).trans Finset.subset_union_right

private theorem mem_foldr_freeRingVars {R : Type*} {xs : List (Formula R)} {ξ : Formula R}
    (hξ : ξ ∈ xs) : ξ.freeRingVars ⊆ xs.foldr (fun χ acc ↦ χ.freeRingVars ∪ acc) ∅ := by
  induction xs with
  | nil => simp at hξ
  | cons x xs ih =>
    rcases List.mem_cons.mp hξ with rfl | hξ
    · exact Finset.subset_union_left
    · exact (ih hξ).trans Finset.subset_union_right

/-- Simultaneous substitution on `LKSeqAt` preserving `c` and `h`
(`BA-SoS-full-version.tex:2103-2106`). -/
theorem LKSeqAt.psubst {R : Type*} [CommRing R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    (hValid : IsValidSeqAx ExtraAx) {c h : ℕ} {Γ Δ : List (Formula R)}
      (d : LKSeqAt R ExtraAx allowRingQ c h Γ Δ)
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    LKSeqAt R ExtraAx allowRingQ c h (Γ.map fun φ ↦ φ.psubst σ_i σ_r)
      (Δ.map fun ψ ↦ ψ.psubst σ_i σ_r) := by
  induction d generalizing σ_i σ_r with
  | id hφ => exact .id (hφ.psubst_isLCAt hσi hσr)
  | basic hb => exact .basic (hb.psubst hσi hσr)
  | domain h₁ h₂ =>
    have hz : (RingTerm.zero R).psubst σ_i σ_r = .zero R := by
      simp only [RingTerm.zero_eq_const, RingTerm.const_eq_app,
        RingTerm.psubst_app]; congr 1; funext j; exact Fin.elim0 j
    simpa [Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not, Formula.psubst_or,
      Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum, hz] using
      .domain (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
  | eqInd_refl hs => exact .eqInd_refl (hs.psubst_isLCAt hσi)
  | eqRing_refl ht => exact .eqRing_refl (ht.psubst_isLCAt hσi hσr)
  | eqInd_symm h₁ h₂ => exact .eqInd_symm (h₁.psubst_isLCAt hσi) (h₂.psubst_isLCAt hσi)
  | eqRing_symm h₁ h₂ => exact .eqRing_symm (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
  | eqInd_trans h₁ h₂ h₃ =>
    exact .eqInd_trans (h₁.psubst_isLCAt hσi) (h₂.psubst_isLCAt hσi) (h₃.psubst_isLCAt hσi)
  | eqRing_trans h₁ h₂ h₃ =>
    exact .eqRing_trans (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
      (h₃.psubst_isLCAt hσi hσr)
  | congr_indApp k f h₁ h₂ =>
    simpa [List.map_map, Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
      Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, IndTerm.psubst_fvar,
      IndTerm.psubst_bvar, IndTerm.psubst_app] using
      .congr_indApp k f (fun j ↦ (h₁ j).psubst_isLCAt hσi) (fun j ↦ (h₂ j).psubst_isLCAt hσi)
  | congr_ringApp k f h₁ h₂ =>
    simpa [List.map_map, Formula.psubst_eqInd, Formula.psubst_eqRing, Formula.psubst_not,
      Formula.psubst_or, Formula.psubst_and, Formula.psubst_forallInd, Formula.psubst_existsInd,
      Formula.psubst_forallRing, Formula.psubst_existsRing, RingTerm.psubst_fvar,
      RingTerm.psubst_bvar, RingTerm.psubst_oracle, RingTerm.psubst_app, RingTerm.psubst_add,
      RingTerm.psubst_neg, RingTerm.psubst_mul, RingTerm.psubst_bigSum] using
      .congr_ringApp k f (fun j ↦ (h₁ j).psubst_isLCAt hσi) (fun j ↦ (h₂ j).psubst_isLCAt hσi)
  | congr_oracle h₁ h₂ => exact .congr_oracle (h₁.psubst_isLCAt hσi) (h₂.psubst_isLCAt hσi)
  | congr_add h₁ h₁' h₂ h₂' =>
    exact .congr_add (h₁.psubst_isLCAt hσi hσr) (h₁'.psubst_isLCAt hσi hσr)
      (h₂.psubst_isLCAt hσi hσr) (h₂'.psubst_isLCAt hσi hσr)
  | congr_neg h₁ h₂ => exact .congr_neg (h₁.psubst_isLCAt hσi hσr) (h₂.psubst_isLCAt hσi hσr)
  | congr_mul h₁ h₁' h₂ h₂' =>
    exact .congr_mul (h₁.psubst_isLCAt hσi hσr) (h₁'.psubst_isLCAt hσi hσr)
      (h₂.psubst_isLCAt hσi hσr) (h₂'.psubst_isLCAt hσi hσr)
  | congr_bigSum_bound v h₁ h₂ hb =>
    exact .congr_bigSum_bound v (h₁.psubst_isLCAt hσi) (h₂.psubst_isLCAt hσi)
      (hb.psubst_isLCAt hσi hσr)
  | extra hex => exact .extra (hValid.psubst hex hσi hσr)
  | struct hΓ hΔ hΓ_lc hΔ_lc _ ih =>
    refine .struct ?_ ?_
      (List.forall_mem_map.mpr fun φ hφ ↦ (hΓ_lc φ hφ).psubst_isLCAt hσi hσr)
      (List.forall_mem_map.mpr fun ψ hψ ↦ (hΔ_lc ψ hψ).psubst_isLCAt hσi hσr)
      (ih hσi hσr)
    · simp only [List.mem_map]
      rintro _ ⟨φ, hφ, rfl⟩
      exact ⟨φ, hΓ φ hφ, rfl⟩
    · simp only [List.mem_map]
      rintro _ ⟨ψ, hψ, rfl⟩
      exact ⟨ψ, hΔ ψ hψ, rfl⟩
  | not_left _ ih => exact .not_left (ih hσi hσr)
  | not_right _ ih => exact .not_right (ih hσi hσr)
  | or_left _ _ ih₁ ih₂ => exact .or_left (ih₁ hσi hσr) (ih₂ hσi hσr)
  | or_right _ ih => exact .or_right (ih hσi hσr)
  | and_left _ ih => exact .and_left (ih hσi hσr)
  | and_right _ _ ih₁ ih₂ => exact .and_right (ih₁ hσi hσr) (ih₂ hσi hσr)
  | @forallInd_left v _ s body _ _ hs hb _ ih =>
    have hop := body.psubst_openInd 0 hσi hσr (u := s)
    exact .forallInd_left v (hs.psubst_isLCAt hσi) (hb.psubst_isLCAt hσi hσr)
      (by simpa [hop] using ih hσi hσr)
  | @forallInd_right v i' _ body Γ Δ hb hi'_b hi'_Γ hi'_Δ _ ih =>
    let avoid : Finset ℕ :=
      (body.psubst σ_i σ_r).freeIndVars ∪
        ((Γ ++ Δ).map fun χ ↦ χ.psubst σ_i σ_r).foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅
    let i'' := freshVarOfFinset avoid
    have hi''_not : i'' ∉ avoid := freshVarOfFinset_notMem avoid
    have hi''_b : i'' ∉ (body.psubst σ_i σ_r).freeIndVars :=
      fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
    have hi''_list : ∀ l : List (Formula R), (∀ χ ∈ l, χ ∈ Γ ++ Δ) →
        ∀ ξ ∈ l.map (fun χ ↦ χ.psubst σ_i σ_r), i'' ∉ ξ.freeIndVars := by
      intro l hl ξ hξ hm; obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hξ
      exact hi''_not (Finset.mem_union_right _
        (mem_foldr_freeIndVars (List.mem_map_of_mem (hl χ hχ)) hm))
    let σ_i' : ℕ → IndTerm := Function.update σ_i i' (.fvar i'')
    have hσi' : ∀ w, (σ_i' w).IsLC := fun w ↦ by
      by_cases hw : w = i' <;> simp only [σ_i', Function.update_apply, hw, ↓reduceIte]
      exacts [trivial, hσi w]
    have hΓ_eq : (Γ.map fun χ ↦ χ.psubst σ_i' σ_r) = Γ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr
        (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_Γ χ hχ hw) _ _)
        (fun _ _ ↦ rfl)
    have hΔ_eq : (Δ.map fun χ ↦ χ.psubst σ_i' σ_r) = Δ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr
        (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_Δ χ hχ hw) _ _)
        (fun _ _ ↦ rfl)
    have hopen_eq : (body.openInd 0 (.fvar i')).psubst σ_i' σ_r =
        (body.psubst σ_i σ_r).openInd 0 (.fvar i'') := by
      rw [body.psubst_openInd 0 hσi' hσr]
      have hb_eq : body.psubst σ_i' σ_r = body.psubst σ_i σ_r :=
        body.psubst_congr (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_b hw) _ _)
          (fun _ _ ↦ rfl)
      simp [hb_eq, IndTerm.psubst_fvar, σ_i']
    have ih' := ih hσi' hσr
    simp only [List.map_cons, hΓ_eq, hΔ_eq, hopen_eq] at ih'
    exact .forallInd_right v i'' (hb.psubst_isLCAt hσi hσr) hi''_b
      (hi''_list Γ fun χ hχ ↦ List.mem_append_left _ hχ)
      (hi''_list Δ fun χ hχ ↦ List.mem_append_right _ hχ) ih'
  | @existsInd_left v i' _ body Γ Δ hb hi'_b hi'_Γ hi'_Δ _ ih =>
    let avoid : Finset ℕ :=
      (body.psubst σ_i σ_r).freeIndVars ∪
        ((Γ ++ Δ).map fun χ ↦ χ.psubst σ_i σ_r).foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅
    let i'' := freshVarOfFinset avoid
    have hi''_not : i'' ∉ avoid := freshVarOfFinset_notMem avoid
    have hi''_b : i'' ∉ (body.psubst σ_i σ_r).freeIndVars :=
      fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
    have hi''_list : ∀ l : List (Formula R), (∀ χ ∈ l, χ ∈ Γ ++ Δ) →
        ∀ ξ ∈ l.map (fun χ ↦ χ.psubst σ_i σ_r), i'' ∉ ξ.freeIndVars := by
      intro l hl ξ hξ hm; obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hξ
      exact hi''_not (Finset.mem_union_right _
        (mem_foldr_freeIndVars (List.mem_map_of_mem (hl χ hχ)) hm))
    let σ_i' : ℕ → IndTerm := Function.update σ_i i' (.fvar i'')
    have hσi' : ∀ w, (σ_i' w).IsLC := fun w ↦ by
      by_cases hw : w = i' <;> simp only [σ_i', Function.update_apply, hw, ↓reduceIte]
      exacts [trivial, hσi w]
    have hΓ_eq : (Γ.map fun χ ↦ χ.psubst σ_i' σ_r) = Γ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr
        (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_Γ χ hχ hw) _ _)
        (fun _ _ ↦ rfl)
    have hΔ_eq : (Δ.map fun χ ↦ χ.psubst σ_i' σ_r) = Δ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr
        (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_Δ χ hχ hw) _ _)
        (fun _ _ ↦ rfl)
    have hopen_eq : (body.openInd 0 (.fvar i')).psubst σ_i' σ_r =
        (body.psubst σ_i σ_r).openInd 0 (.fvar i'') := by
      rw [body.psubst_openInd 0 hσi' hσr]
      have hb_eq : body.psubst σ_i' σ_r = body.psubst σ_i σ_r :=
        body.psubst_congr (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_b hw) _ _)
          (fun _ _ ↦ rfl)
      simp [hb_eq, IndTerm.psubst_fvar, σ_i']
    have ih' := ih hσi' hσr
    simp only [List.map_cons, hΓ_eq, hΔ_eq, hopen_eq] at ih'
    exact .existsInd_left v i'' (hb.psubst_isLCAt hσi hσr) hi''_b
      (hi''_list Γ fun χ hχ ↦ List.mem_append_left _ hχ)
      (hi''_list Δ fun χ hχ ↦ List.mem_append_right _ hχ) ih'
  | @existsInd_right v _ s body _ _ hs hb _ ih =>
    have hop := body.psubst_openInd 0 hσi hσr (u := s)
    exact .existsInd_right v (hs.psubst_isLCAt hσi) (hb.psubst_isLCAt hσi hσr)
      (by simpa [hop] using ih hσi hσr)
  | @forallRing_left y _ t body _ _ hrq ht hb _ ih =>
    have hop := body.psubst_openRing 0 hσr (σ_i := σ_i) (r := t)
    exact .forallRing_left y hrq (ht.psubst_isLCAt hσi hσr) (hb.psubst_isLCAt hσi hσr)
      (by simpa [hop] using ih hσi hσr)
  | @forallRing_right y y' _ body Γ Δ hrq hb hy'_b hy'_Γ hy'_Δ _ ih =>
    let avoid : Finset ℕ :=
      (body.psubst σ_i σ_r).freeRingVars ∪
        ((Γ ++ Δ).map fun χ ↦ χ.psubst σ_i σ_r).foldr (fun χ acc ↦ χ.freeRingVars ∪ acc) ∅
    let y'' := freshVarOfFinset avoid
    have hy''_not : y'' ∉ avoid := freshVarOfFinset_notMem avoid
    have hy''_b : y'' ∉ (body.psubst σ_i σ_r).freeRingVars :=
      fun hm ↦ hy''_not (Finset.mem_union_left _ hm)
    have hy''_list : ∀ l : List (Formula R), (∀ χ ∈ l, χ ∈ Γ ++ Δ) →
        ∀ ξ ∈ l.map (fun χ ↦ χ.psubst σ_i σ_r), y'' ∉ ξ.freeRingVars := by
      intro l hl ξ hξ hm; obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hξ
      exact hy''_not (Finset.mem_union_right _
        (mem_foldr_freeRingVars (List.mem_map_of_mem (hl χ hχ)) hm))
    let σ_r' : ℕ → RingTerm R := Function.update σ_r y' (.fvar y'')
    have hσr' : ∀ z, (σ_r' z).IsLC := fun z ↦ by
      by_cases hz : z = y' <;> simp only [σ_r', Function.update_apply, hz, ↓reduceIte]
      exacts [trivial, hσr z]
    have hΓ_eq : (Γ.map fun χ ↦ χ.psubst σ_i σ_r') = Γ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr (fun _ _ ↦ rfl)
        (fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hy'_Γ χ hχ hz) _ _)
    have hΔ_eq : (Δ.map fun χ ↦ χ.psubst σ_i σ_r') = Δ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr (fun _ _ ↦ rfl)
        (fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hy'_Δ χ hχ hz) _ _)
    have hopen_eq : (body.openRing 0 (.fvar y')).psubst σ_i σ_r' =
        (body.psubst σ_i σ_r).openRing 0 (.fvar y'') := by
      rw [body.psubst_openRing 0 hσr']
      have hb_eq : body.psubst σ_i σ_r' = body.psubst σ_i σ_r :=
        body.psubst_congr (fun _ _ ↦ rfl)
          (fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hy'_b hz) _ _)
      simp [hb_eq, RingTerm.psubst_fvar, σ_r']
    have ih' := ih hσi hσr'
    simp only [List.map_cons, hΓ_eq, hΔ_eq, hopen_eq] at ih'
    exact .forallRing_right y y'' hrq (hb.psubst_isLCAt hσi hσr) hy''_b
      (hy''_list Γ fun χ hχ ↦ List.mem_append_left _ hχ)
      (hy''_list Δ fun χ hχ ↦ List.mem_append_right _ hχ) ih'
  | @existsRing_left y y' _ body Γ Δ hrq hb hy'_b hy'_Γ hy'_Δ _ ih =>
    let avoid : Finset ℕ :=
      (body.psubst σ_i σ_r).freeRingVars ∪
        ((Γ ++ Δ).map fun χ ↦ χ.psubst σ_i σ_r).foldr (fun χ acc ↦ χ.freeRingVars ∪ acc) ∅
    let y'' := freshVarOfFinset avoid
    have hy''_not : y'' ∉ avoid := freshVarOfFinset_notMem avoid
    have hy''_b : y'' ∉ (body.psubst σ_i σ_r).freeRingVars :=
      fun hm ↦ hy''_not (Finset.mem_union_left _ hm)
    have hy''_list : ∀ l : List (Formula R), (∀ χ ∈ l, χ ∈ Γ ++ Δ) →
        ∀ ξ ∈ l.map (fun χ ↦ χ.psubst σ_i σ_r), y'' ∉ ξ.freeRingVars := by
      intro l hl ξ hξ hm; obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hξ
      exact hy''_not (Finset.mem_union_right _
        (mem_foldr_freeRingVars (List.mem_map_of_mem (hl χ hχ)) hm))
    let σ_r' : ℕ → RingTerm R := Function.update σ_r y' (.fvar y'')
    have hσr' : ∀ z, (σ_r' z).IsLC := fun z ↦ by
      by_cases hz : z = y' <;> simp only [σ_r', Function.update_apply, hz, ↓reduceIte]
      exacts [trivial, hσr z]
    have hΓ_eq : (Γ.map fun χ ↦ χ.psubst σ_i σ_r') = Γ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr (fun _ _ ↦ rfl)
        (fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hy'_Γ χ hχ hz) _ _)
    have hΔ_eq : (Δ.map fun χ ↦ χ.psubst σ_i σ_r') = Δ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr (fun _ _ ↦ rfl)
        (fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hy'_Δ χ hχ hz) _ _)
    have hopen_eq : (body.openRing 0 (.fvar y')).psubst σ_i σ_r' =
        (body.psubst σ_i σ_r).openRing 0 (.fvar y'') := by
      rw [body.psubst_openRing 0 hσr']
      have hb_eq : body.psubst σ_i σ_r' = body.psubst σ_i σ_r :=
        body.psubst_congr (fun _ _ ↦ rfl)
          (fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hy'_b hz) _ _)
      simp [hb_eq, RingTerm.psubst_fvar, σ_r']
    have ih' := ih hσi hσr'
    simp only [List.map_cons, hΓ_eq, hΔ_eq, hopen_eq] at ih'
    exact .existsRing_left y y'' hrq (hb.psubst_isLCAt hσi hσr) hy''_b
      (hy''_list Γ fun χ hχ ↦ List.mem_append_left _ hχ)
      (hy''_list Δ fun χ hχ ↦ List.mem_append_right _ hχ) ih'
  | @existsRing_right y _ t body _ _ hrq ht hb _ ih =>
    have hop := body.psubst_openRing 0 hσr (σ_i := σ_i) (r := t)
    exact .existsRing_right y hrq (ht.psubst_isLCAt hσi hσr) (hb.psubst_isLCAt hσi hσr)
      (by simpa [hop] using ih hσi hσr)
  | @ind i' _ s body Γ Δ hs hb hInd hi'_b hi'_Γ hi'_Δ _ ih =>
    let avoid : Finset ℕ :=
      (body.psubst σ_i σ_r).freeIndVars ∪
        ((Γ ++ Δ).map fun χ ↦ χ.psubst σ_i σ_r).foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅
    let i'' := freshVarOfFinset avoid
    have hi''_not : i'' ∉ avoid := freshVarOfFinset_notMem avoid
    have hi''_b : i'' ∉ (body.psubst σ_i σ_r).freeIndVars :=
      fun hm ↦ hi''_not (Finset.mem_union_left _ hm)
    have hi''_list : ∀ l : List (Formula R), (∀ χ ∈ l, χ ∈ Γ ++ Δ) →
        ∀ ξ ∈ l.map (fun χ ↦ χ.psubst σ_i σ_r), i'' ∉ ξ.freeIndVars := by
      intro l hl ξ hξ hm; obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hξ
      exact hi''_not (Finset.mem_union_right _
        (mem_foldr_freeIndVars (List.mem_map_of_mem (hl χ hχ)) hm))
    let σ_i' : ℕ → IndTerm := Function.update σ_i i' (.fvar i'')
    have hσi' : ∀ w, (σ_i' w).IsLC := fun w ↦ by
      by_cases hw : w = i' <;> simp only [σ_i', Function.update_apply, hw, ↓reduceIte]
      exacts [trivial, hσi w]
    have hΓ_eq : (Γ.map fun χ ↦ χ.psubst σ_i' σ_r) = Γ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr
        (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_Γ χ hχ hw) _ _)
        (fun _ _ ↦ rfl)
    have hΔ_eq : (Δ.map fun χ ↦ χ.psubst σ_i' σ_r) = Δ.map fun χ ↦ χ.psubst σ_i σ_r :=
      List.map_congr_left fun χ hχ ↦ χ.psubst_congr
        (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_Δ χ hχ hw) _ _)
        (fun _ _ ↦ rfl)
    have hb_eq : body.psubst σ_i' σ_r = body.psubst σ_i σ_r :=
      body.psubst_congr (fun w hw ↦ Function.update_of_ne (by rintro rfl; exact hi'_b hw) _ _)
        (fun _ _ ↦ rfl)
    have hopen1 : (body.openInd 0 (.fvar i')).psubst σ_i' σ_r =
        (body.psubst σ_i σ_r).openInd 0 (.fvar i'') := by
      rw [body.psubst_openInd 0 hσi' hσr, hb_eq]
      simp [IndTerm.psubst_fvar, σ_i']
    have hopen2 : (body.openInd 0 (.succ (.fvar i'))).psubst σ_i' σ_r =
        (body.psubst σ_i σ_r).openInd 0 (.succ (.fvar i'')) := by
      rw [body.psubst_openInd 0 hσi' hσr, hb_eq]
      congr 1
      simp only [IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.psubst_app]
      congr 1; funext j
      by_cases hj : j.val = 0
      · simp [hj, IndTerm.psubst_fvar, σ_i']
      · simp only [hj, ↓reduceIte, IndTerm.one_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]
        congr 1; funext x; exact Fin.elim0 x
    have ih' := ih hσi' hσr
    simp only [List.map_cons, hΓ_eq, hΔ_eq, hopen1, hopen2] at ih'
    have hzero : IndTerm.zero.psubst σ_i = .zero := by
      simp only [IndTerm.zero_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]; congr 1; funext x; exact Fin.elim0 x
    have h0_eq : (body.openInd 0 .zero).psubst σ_i σ_r =
        (body.psubst σ_i σ_r).openInd 0 .zero := by
      rw [body.psubst_openInd 0 hσi hσr, hzero]
    have hs_eq : (body.openInd 0 s).psubst σ_i σ_r =
        (body.psubst σ_i σ_r).openInd 0 (s.psubst σ_i) :=
      body.psubst_openInd 0 hσi hσr
    simp only [List.map_cons, h0_eq, hs_eq]
    exact .ind i'' (hs.psubst_isLCAt hσi) (hb.psubst_isLCAt hσi hσr) (hInd.psubst σ_i σ_r) hi''_b
      (hi''_list Γ fun χ hχ ↦ List.mem_append_left _ hχ)
      (hi''_list Δ fun χ hχ ↦ List.mem_append_right _ hχ) ih'
  | @cut _ _ ψ _ _ hcut _ _ ih₁ ih₂ =>
    exact .cut (lt_of_le_of_lt (ψ.freeCutRank_psubst_le σ_i σ_r) hcut)
      (ih₁ hσi hσr) (ih₂ hσi hσr)

end Papers.arxiv_2105_07531
