module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08958.ParametricityTheorems

/-!
# Multi-Variable Substitution, Cryptomorphism, and General Signature Simplification

Provides multi-variable weakening and simultaneous substitution combinators (`hasType_psubst1/2/3`,
`eval_psubst1/2/3_of_wf`), the Section 3.3 cryptomorphism relation between classes
(`main.tex:536-543, 626-627`), and the Section 3.5 general `Π`-signature simplification theorem
(`main.tex:695`) without any `isoDepth = 0` restriction.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section MultiSubst

/-- Shifting at arbitrary cutoff `c` adds offsets. -/
theorem shift_add_at (d₁ d₂ c : ℕ) (e : Expr) :
    shift d₂ c (shift d₁ c e) = shift (d₂ + d₁) c e := by
  induction e generalizing c with
  | var i =>
    by_cases h : c ≤ i
    · have h' : c ≤ i + d₁ := by omega
      simp [h, h']; omega
    · simp [h]
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp [iha c, ihb (c + 1)]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [iha c, ihb c]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [ihe c]
  | isoEq _ _ _ iha ihb ihc => simp [iha c, ihb c, ihc c]

/-- `shift d c e` expressed as a parallel substitution. -/
theorem shift_eq_psubst (d c : ℕ) (e : Expr) :
    shift d c e = psubst (fun i ↦ .var (if c ≤ i then i + d else i)) e := by
  induction e generalizing c with
  | var i => simp
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    have hlift : liftSub (fun i ↦ .var (if c ≤ i then i + d else i)) =
        fun i ↦ .var (if c + 1 ≤ i then i + d else i) := by
      funext i; cases i with
      | zero => simp
      | succ i =>
        by_cases h : c ≤ i
        · have h2 : i + d + 1 = i + 1 + d := by omega
          simp [h, h2]
        · simp [h]
    simp [iha c, ihb (c + 1), hlift]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [iha c, ihb c]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [ihe c]
  | isoEq _ _ _ iha ihb ihc => simp [iha c, ihb c, ihc c]

/-- `shiftCtx` adds offsets when composed at the same cutoff. -/
theorem shiftCtx_add (d₁ d₂ c : ℕ) : ∀ Δ : Ctx,
    shiftCtx d₂ c (shiftCtx d₁ c Δ) = shiftCtx (d₂ + d₁) c Δ
  | [] => rfl
  | .decl τ :: Δ => by
      simp only [shiftCtx, numVars_shiftCtx, shift_add_at, shiftCtx_add d₁ d₂ c Δ]
  | .assume φ :: Δ => by
      simp only [shiftCtx, numVars_shiftCtx, shift_add_at, shiftCtx_add d₁ d₂ c Δ]

/-- `shiftCtx 0 c Δ = Δ`. -/
@[simp] theorem shiftCtx_zero (c : ℕ) : ∀ Δ : Ctx, shiftCtx 0 c Δ = Δ
  | [] => rfl
  | .decl τ :: Δ => by simp [shiftCtx, shift_zero, shiftCtx_zero c Δ]
  | .assume φ :: Δ => by simp [shiftCtx, shift_zero, shiftCtx_zero c Δ]

/-- `WfExpr` weakening inserting an arbitrary well-formed prefix `Δ₀` beneath `Δ`. -/
theorem wfExpr_weaken_mid_append : ∀ {Δ₀ Δ Γ : Ctx} {e : Expr},
    WfCtx.{u} (Δ₀ ++ Γ) → WfExpr.{u} (Δ ++ Γ) e →
    WfExpr.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ Δ₀ ++ Γ) (shift (numVars Δ₀) (numVars Δ) e)
  | [], Δ, _, _, _, he => by simpa [numVars, shift_zero] using he
  | .decl τ :: Δ₀, Δ, Γ, e, hctx, he => by
      have ih := wfExpr_weaken_mid_append (Δ₀ := Δ₀) (Δ := Δ) (wfCtx_tail hctx) he
      have hw := wfExpr_weaken_mid_decl (Δ := shiftCtx (numVars Δ₀) 0 Δ)
        (Γ := Δ₀ ++ Γ) hctx (by simpa [List.append_assoc] using ih)
      simpa [numVars_shiftCtx, shiftCtx_add, shift_add_at, List.append_assoc, Nat.add_comm] using hw
  | .assume φ :: Δ₀, Δ, Γ, e, hctx, he => by
      have ih := wfExpr_weaken_mid_append (Δ₀ := Δ₀) (Δ := Δ) (wfCtx_tail hctx) he
      have hw := wfExpr_weaken_mid_assume (Δ := shiftCtx (numVars Δ₀) 0 Δ)
        (Γ := Δ₀ ++ Γ) hctx (by simpa [List.append_assoc] using ih)
      simpa [List.append_assoc] using hw

/-- `HasType` weakening inserting an arbitrary well-formed prefix `Δ₀` beneath `Δ`. -/
theorem hasType_weaken_mid_append : ∀ {Δ₀ Δ Γ : Ctx} {e σ : Expr},
    WfCtx.{u} (Δ₀ ++ Γ) → HasType.{u} (Δ ++ Γ) e σ →
    HasType.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ Δ₀ ++ Γ)
      (shift (numVars Δ₀) (numVars Δ) e) (shift (numVars Δ₀) (numVars Δ) σ)
  | [], Δ, _, _, _, _, he => by simpa [numVars, shift_zero] using he
  | .decl τ :: Δ₀, Δ, Γ, e, σ, hctx, he => by
      have ih := hasType_weaken_mid_append (Δ₀ := Δ₀) (Δ := Δ) (wfCtx_tail hctx) he
      have hw := hasType_weaken_mid_decl (Δ := shiftCtx (numVars Δ₀) 0 Δ)
        (Γ := Δ₀ ++ Γ) hctx (by simpa [List.append_assoc] using ih)
      simpa [numVars_shiftCtx, shiftCtx_add, shift_add_at, List.append_assoc, Nat.add_comm] using hw
  | .assume φ :: Δ₀, Δ, Γ, e, σ, hctx, he => by
      have ih := hasType_weaken_mid_append (Δ₀ := Δ₀) (Δ := Δ) (wfCtx_tail hctx) he
      have hw := hasType_weaken_mid_assume (Δ := shiftCtx (numVars Δ₀) 0 Δ)
        (Γ := Δ₀ ++ Γ) hctx (by simpa [List.append_assoc] using ih)
      simpa [List.append_assoc] using hw

/-- `IsClass` weakening inserting an arbitrary well-formed prefix `Δ₀` beneath `Δ`. -/
theorem isClass_weaken_mid_append : ∀ {Δ₀ Δ Γ : Ctx} {σ : Expr},
    WfCtx.{u} (Δ₀ ++ Γ) → IsClass.{u} (Δ ++ Γ) σ →
    IsClass.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ Δ₀ ++ Γ) (shift (numVars Δ₀) (numVars Δ) σ)
  | [], Δ, _, _, _, hσ => by simpa [numVars, shift_zero] using hσ
  | .decl τ :: Δ₀, Δ, Γ, σ, hctx, hσ => by
      have ih := isClass_weaken_mid_append (Δ₀ := Δ₀) (Δ := Δ) (wfCtx_tail hctx) hσ
      have hw := isClass_weaken_mid_decl (Δ := shiftCtx (numVars Δ₀) 0 Δ)
        (Γ := Δ₀ ++ Γ) hctx (by simpa [List.append_assoc] using ih)
      simpa [numVars_shiftCtx, shiftCtx_add, shift_add_at, List.append_assoc, Nat.add_comm] using hw
  | .assume φ :: Δ₀, Δ, Γ, σ, hctx, hσ => by
      have ih := isClass_weaken_mid_append (Δ₀ := Δ₀) (Δ := Δ) (wfCtx_tail hctx) hσ
      have h1 : WfCtx.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ (Δ₀ ++ Γ)) := by
        rw [← List.append_assoc]; exact ih.1
      have h2 : WfExpr.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ (Δ₀ ++ Γ))
          (shift (numVars Δ₀) (numVars Δ) σ) := by
        rw [← List.append_assoc]; exact ih.2.1
      have hw : IsClass.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ .assume φ :: (Δ₀ ++ Γ))
          (shift (numVars Δ₀) (numVars Δ) σ) :=
        ⟨wfCtx_weaken_mid_assume hctx h1, wfExpr_weaken_mid_assume hctx h2, ih.2.2⟩
      simpa [List.append_assoc] using hw

/-- `IsType` weakening inserting an arbitrary well-formed prefix `Δ₀` beneath `Δ`. -/
theorem isType_weaken_mid_append {Δ₀ Δ Γ : Ctx} {σ : Expr}
    (hctx : WfCtx.{u} (Δ₀ ++ Γ)) (hσ : IsType.{u} (Δ ++ Γ) σ) :
    IsType.{u} (shiftCtx (numVars Δ₀) 0 Δ ++ Δ₀ ++ Γ) (shift (numVars Δ₀) (numVars Δ) σ) :=
  hσ.imp (hasType_weaken_mid_append hctx) (isClass_weaken_mid_append hctx)

/-- Simultaneous 1-variable substitution decomposition `subst0 u (shift d 1 e)`. -/
theorem subst0_shift_at_one (d : ℕ) (u e : Expr) :
    subst0 u (shift d 1 e) = psubst (fun | 0 => u | k + 1 => .var (k + d)) e := by
  rw [subst0_eq_psubst]
  rw [shift_eq_psubst, psubst_comp]
  congr 1; funext k; cases k with
  | zero => simp
  | succ k =>
    have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have h2 : k + 1 + d = (k + d) + 1 := by omega
    simp [h1, h2]

/-- Simultaneous 2-variable substitution decomposition. -/
theorem subst0_substAt1_shift2 (d : ℕ) (u₀ u₁ e : Expr) :
    subst0 u₀ (psubst (substAt 1 u₁) (shift d 2 e)) =
      psubst (fun | 0 => u₀ | 1 => u₁ | k + 2 => .var (k + d)) e := by
  rw [subst0_eq_psubst]
  rw [shift_eq_psubst, psubst_comp, psubst_comp]
  congr 1; funext k; match k with
  | 0 => simp [substAt_at]
  | 1 =>
    simpa [Nat.not_le.mpr (by omega : 1 < 2), ↓reduceIte, substAt_at, subst0_eq_psubst] using
      subst0_shift_one u₀ u₁
  | k + 2 =>
    have h1 : 2 ≤ k + 2 := by omega
    have h2 : ¬ (k + 2 + d < 1) := by omega
    have h3 : k + 2 + d ≠ 1 := by omega
    have h4 : k + 2 + d - 1 = (k + d) + 1 := by omega
    simp [h1, substAt_at, h2, h3, h4]

/-- Simultaneous 3-variable substitution decomposition. -/
theorem subst0_substAt1_substAt2_shift3 (d : ℕ) (u₀ u₁ u₂ e : Expr) :
    subst0 u₀ (psubst (substAt 1 u₁) (psubst (substAt 2 u₂) (shift d 3 e))) =
      psubst (fun | 0 => u₀ | 1 => u₁ | 2 => u₂ | k + 3 => .var (k + d)) e := by
  rw [subst0_eq_psubst]
  rw [shift_eq_psubst, psubst_comp, psubst_comp, psubst_comp]
  congr 1; funext k; match k with
  | 0 => simp [substAt_at]
  | 1 =>
    simpa [Nat.not_le.mpr (by omega : 1 < 3), ↓reduceIte, substAt_at, show (1 : ℕ) < 2 by omega,
      subst0_eq_psubst] using subst0_shift_one u₀ u₁
  | 2 =>
    change psubst (fun k ↦ psubst (fun | 0 => u₀ | k + 1 => .var k) (substAt 1 u₁ k))
      (shift 2 0 u₂) = u₂
    rw [shift_eq_psubst 2 0 u₂, psubst_comp]
    refine (congrArg (fun f ↦ psubst f u₂) ?_).trans (psubst_var u₂)
    funext i
    have h0 : 0 ≤ i := Nat.zero_le i
    have h2 : i + 2 ≠ 1 := by omega
    have h3 : i + 2 - 1 = i + 1 := by omega
    simp [h0, substAt_at, h2, h3]
  | k + 3 =>
    have h1 : 3 ≤ k + 3 := by omega
    have h2 : ¬ (k + 3 + d < 2) := by omega
    have h3 : k + 3 + d ≠ 2 := by omega
    have h4 : k + 3 + d - 1 = k + 2 + d := by omega
    have h6 : k + 2 + d ≠ 1 := by omega
    have h7 : k + 2 + d - 1 = (k + d) + 1 := by omega
    simp [h1, substAt_at, h2, h3, h4, h6, h7]

/-- Useful index identity `subst0 (.var 1) (shift 2 1 e) = shift 1 0 e`. -/
theorem subst0_var1_shift21 (e : Expr) :
    subst0 (.var 1) (shift 2 1 e) = shift 1 0 e := by
  rw [subst0_shift_at_one, shift_eq_psubst]
  congr 1; funext k; cases k <;> simp

/-- `psubst` with `k + 1 ↦ .var (k + d)` simplifies `shift 1 0 e` to `shift d 0 e`. -/
theorem psubst1_shift_one (d : ℕ) (u e : Expr) :
    psubst (fun | 0 => u | k + 1 => .var (k + d)) (shift 1 0 e) = shift d 0 e := by
  rw [psubst_shift_one, shift_eq_psubst]; rfl

/-- `psubst` with `k + 2 ↦ .var (k + d)` simplifies `shift 2 0 e` to `shift d 0 e`. -/
theorem psubst2_shift_two (d : ℕ) (u₀ u₁ e : Expr) :
    psubst (fun | 0 => u₀ | 1 => u₁ | k + 2 => .var (k + d)) (shift 2 0 e) = shift d 0 e := by
  rw [shift_eq_psubst 2 0 e, psubst_comp, shift_eq_psubst d 0 e]
  congr 1

/-- 1-variable simultaneous substitution for `HasType`. -/
theorem hasType_psubst1 {Δ Γ : Ctx} {d : ℕ} {σ u e τ : Expr}
    (hd : numVars Δ = d) (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsType.{u} Γ σ)
    (hu : HasType.{u} (Δ ++ Γ) u (shift d 0 σ))
    (he : HasType.{u} (.decl σ :: Γ) e τ) :
    HasType.{u} (Δ ++ Γ)
      (psubst (fun | 0 => u | k + 1 => .var (k + d)) e)
      (psubst (fun | 0 => u | k + 1 => .var (k + d)) τ) := by
  subst hd
  have he' := hasType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl σ]) hctx he
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at he'
  have hsub := hasType_subst0 (isType_weaken_append hctx hσ) hu he'
  simpa only [subst0_shift_at_one] using hsub

/-- Evaluation of 1-variable simultaneous substitution on well-formed expressions. -/
theorem eval_psubst1_of_wf {Δ Γ : Ctx} {d : ℕ} {σ u e : Expr}
    (hd : numVars Δ = d) (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsType.{u} Γ σ)
    (hu : HasType.{u} (Δ ++ Γ) u (shift d 0 σ))
    (he : WfExpr.{u} (.decl σ :: Γ) e)
    {ρ : Env.{u}} (hρ : Sat (Δ ++ Γ) ρ) :
    eval ρ (psubst (fun | 0 => u | k + 1 => .var (k + d)) e) =
      eval (Env.cons (evalElem ρ u) (fun j ↦ ρ (d + j))) e := by
  subst hd
  have he' := wfExpr_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl σ]) hctx he
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at he'
  rw [← subst0_shift_at_one, eval_subst0_of_wf (isType_weaken_append hctx hσ) hu he' hρ]
  rw [shift_eq_psubst, eval_psubst_of_isTuple (by
    intro k; cases k <;> simp)]
  congr 1; funext k; cases k with
  | zero => simp
  | succ k =>
    have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    simp only [h1, ↓reduceIte, evalElem_eq_toElem, eval_var, SemVal.toElem_elem, Env.cons_succ]
    rw [show k + 1 + numVars Δ = (k + numVars Δ) + 1 by omega, Env.cons_succ, Nat.add_comm]

/-- 2-variable simultaneous substitution for `HasType`. -/
theorem hasType_psubst2 {Δ Γ : Ctx} {d : ℕ} {σ τ u₁ u₀ e γ : Expr}
    (hd : numVars Δ = d) (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsType.{u} Γ σ)
    (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hu₁ : HasType.{u} (Δ ++ Γ) u₁ (shift d 0 σ))
    (hu₀ : HasType.{u} (Δ ++ Γ) u₀ (psubst (fun | 0 => u₁ | k + 1 => .var (k + d)) τ))
    (he : HasType.{u} (.decl τ :: .decl σ :: Γ) e γ) :
    HasType.{u} (Δ ++ Γ)
      (psubst (fun | 0 => u₀ | 1 => u₁ | k + 2 => .var (k + d)) e)
      (psubst (fun | 0 => u₀ | 1 => u₁ | k + 2 => .var (k + d)) γ) := by
  subst hd
  have he1 := hasType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl τ, .decl σ]) hctx he
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at he1
  have hτ1 := isType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl σ]) hctx hτ
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at hτ1
  have hσw := isType_weaken_append hctx hσ
  have he2 := hasType_substAt (Δ := [.decl (shift (numVars Δ) 1 τ)]) hσw hu₁ he1
  simp only [substCtx_cons_decl, substCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    psubst_substAt_zero, List.cons_append, List.nil_append] at he2
  have hτ2 : IsType.{u} (Δ ++ Γ) (subst0 u₁ (shift (numVars Δ) 1 τ)) := isType_subst0 hσw hu₁ hτ1
  have hu₀' : HasType.{u} (Δ ++ Γ) u₀ (subst0 u₁ (shift (numVars Δ) 1 τ)) := by
    rwa [subst0_shift_at_one]
  have he3 := hasType_subst0 hτ2 hu₀' he2
  simpa only [show (1 : ℕ) + 1 = 2 from rfl, subst0_substAt1_shift2] using he3

/-- Evaluation of 2-variable simultaneous substitution on well-formed expressions. -/
theorem eval_psubst2_of_wf {Δ Γ : Ctx} {d : ℕ} {σ τ u₁ u₀ e : Expr}
    (hd : numVars Δ = d) (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsType.{u} Γ σ)
    (hτ : IsType.{u} (.decl σ :: Γ) τ)
    (hu₁ : HasType.{u} (Δ ++ Γ) u₁ (shift d 0 σ))
    (hu₀ : HasType.{u} (Δ ++ Γ) u₀ (psubst (fun | 0 => u₁ | k + 1 => .var (k + d)) τ))
    (he : WfExpr.{u} (.decl τ :: .decl σ :: Γ) e)
    {ρ : Env.{u}} (hρ : Sat (Δ ++ Γ) ρ) :
    eval ρ (psubst (fun | 0 => u₀ | 1 => u₁ | k + 2 => .var (k + d)) e) =
      eval (Env.cons (evalElem ρ u₀) (Env.cons (evalElem ρ u₁) (fun j ↦ ρ (d + j)))) e := by
  subst hd
  have he1 := wfExpr_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl τ, .decl σ]) hctx he
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at he1
  have hτ1 := isType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl σ]) hctx hτ
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at hτ1
  have hσw := isType_weaken_append hctx hσ
  have he2 := wfExpr_substAt (Δ := [.decl (shift (numVars Δ) 1 τ)]) hσw hu₁ he1
  simp only [substCtx_cons_decl, substCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    psubst_substAt_zero, List.cons_append, List.nil_append] at he2
  have hτ2 : IsType.{u} (Δ ++ Γ) (subst0 u₁ (shift (numVars Δ) 1 τ)) := isType_subst0 hσw hu₁ hτ1
  have hu₀' : HasType.{u} (Δ ++ Γ) u₀ (subst0 u₁ (shift (numVars Δ) 1 τ)) := by
    rwa [subst0_shift_at_one]
  rw [← subst0_substAt1_shift2, eval_subst0_of_wf hτ2 hu₀' he2 hρ]
  have hsat1 : Sat (.decl (subst0 u₁ (shift (numVars Δ) 1 τ)) :: (Δ ++ Γ))
      (Env.cons (evalElem ρ u₀) ρ) := sat_cons_decl.mpr ⟨hρ, hu₀'.2.2.2 ρ hρ⟩
  have hev := eval_substAt_of_wf (Δ := [.decl (shift (numVars Δ) 1 τ)]) hσw hu₁ he1
    (by simpa only [substCtx_cons_decl, substCtx_nil, numVars_nil, psubst_substAt_zero,
      List.cons_append, List.nil_append] using hsat1)
  simp only [numVars_cons_decl, numVars_nil, Nat.zero_add] at hev
  rw [hev, shift_eq_psubst, eval_psubst_of_isTuple (by
    intro k; match k with
    | 0 | 1 => trivial
    | k + 2 => simp)]
  congr 1; funext k; match k with
  | 0 => simp [Env.insertAt_at]
  | 1 =>
    simp only [Nat.not_le.mpr (by omega : 1 < 2), ↓reduceIte, evalElem_eq_toElem, eval_var,
      SemVal.toElem_elem, Env.insertAt_at, lt_irrefl, Env.cons_succ, Env.cons_zero]
    have hshift : (fun j ↦ Env.cons (eval ρ u₀).toElem ρ (1 + j)) = ρ := by
      funext j; rw [Nat.add_comm]; rfl
    rw [hshift]
  | k + 2 =>
    have h1 : 2 ≤ k + 2 := by omega
    have h2 : ¬ (k + 2 + numVars Δ < 1) := by omega
    have h3 : k + 2 + numVars Δ ≠ 1 := by omega
    have h4 : k + 2 + numVars Δ - 1 = (k + numVars Δ) + 1 := by omega
    simp only [h1, ↓reduceIte, evalElem_eq_toElem, eval_var, SemVal.toElem_elem, Env.insertAt_at,
      h2, h3, h4, Env.cons_succ]
    rw [Nat.add_comm]

/-- 3-variable simultaneous substitution for `HasType`. -/
theorem hasType_psubst3 {Δ Γ : Ctx} {d : ℕ} {σ τ γ u₂ u₁ u₀ e δ : Expr}
    (hd : numVars Δ = d) (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsType.{u} Γ σ)
    (hτ : IsType.{u} (.decl σ :: Γ) τ) (hγ : IsType.{u} (.decl τ :: .decl σ :: Γ) γ)
    (hu₂ : HasType.{u} (Δ ++ Γ) u₂ (shift d 0 σ))
    (hu₁ : HasType.{u} (Δ ++ Γ) u₁ (psubst (fun | 0 => u₂ | k + 1 => .var (k + d)) τ))
    (hu₀ : HasType.{u} (Δ ++ Γ) u₀ (psubst (fun | 0 => u₁ | 1 => u₂ | k + 2 => .var (k + d)) γ))
    (he : HasType.{u} (.decl γ :: .decl τ :: .decl σ :: Γ) e δ) :
    HasType.{u} (Δ ++ Γ)
      (psubst (fun | 0 => u₀ | 1 => u₁ | 2 => u₂ | k + 3 => .var (k + d)) e)
      (psubst (fun | 0 => u₀ | 1 => u₁ | 2 => u₂ | k + 3 => .var (k + d)) δ) := by
  subst hd
  have he1 := hasType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl γ, .decl τ, .decl σ]) hctx he
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at he1
  have hγ1 := isType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl τ, .decl σ]) hctx hγ
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at hγ1
  have hτ1 := isType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl σ]) hctx hτ
  simp only [shiftCtx_cons_decl, shiftCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    List.cons_append, List.nil_append] at hτ1
  have hσw := isType_weaken_append hctx hσ
  have he2 := hasType_substAt
    (Δ := [.decl (shift (numVars Δ) 2 γ), .decl (shift (numVars Δ) 1 τ)]) hσw hu₂ he1
  have hγ2 := isType_substAt (Δ := [.decl (shift (numVars Δ) 1 τ)]) hσw hu₂ hγ1
  have hτ2 : IsType.{u} (Δ ++ Γ) (subst0 u₂ (shift (numVars Δ) 1 τ)) := isType_subst0 hσw hu₂ hτ1
  simp only [substCtx_cons_decl, substCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    psubst_substAt_zero, List.cons_append, List.nil_append] at he2 hγ2
  have hu₁' : HasType.{u} (Δ ++ Γ) u₁ (subst0 u₂ (shift (numVars Δ) 1 τ)) := by
    rwa [subst0_shift_at_one]
  have he3 := hasType_substAt (Δ := [.decl (psubst (substAt 1 u₂) (shift (numVars Δ) 2 γ))])
    hτ2 hu₁' he2
  simp only [substCtx_cons_decl, substCtx_nil, numVars_cons_decl, numVars_nil, Nat.zero_add,
    psubst_substAt_zero, List.cons_append, List.nil_append] at he3
  have hγ3 := isType_subst0 hτ2 hu₁' hγ2
  have hu₀' : HasType.{u} (Δ ++ Γ) u₀
      (subst0 u₁ (psubst (substAt 1 u₂) (shift (numVars Δ) 2 γ))) := by
    rwa [subst0_substAt1_shift2]
  have he4 := hasType_subst0 hγ3 hu₀' he3
  simpa only [show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
    subst0_substAt1_substAt2_shift3] using he4

/-- Unconditional subset typing: if `Γ ⊨ s : Set` and `Γ; x:s ⊨ φ : Bool`, then
`Γ ⊨ S_{x:s} φ : Set` (with no `isClassShape` side condition). -/
theorem hasType_sub_set_uncond {Γ : Ctx} {s φ : Expr}
    (hs : HasType.{u} Γ s .setType) (hφ : HasType.{u} (.decl s :: Γ) φ .boolType) :
    HasType.{u} Γ (.sub s φ) .setType := by
  refine ⟨hs.1, wfExpr_sub (Or.inl hs) hφ, wfExpr_setType hs.1, fun ρ hρ ↦ ?_⟩
  obtain ⟨S, hS⟩ := (bttMem_semSett _).mp (by simpa [eval_setType] using hs.2.2.2 ρ hρ)
  have hS' : eval ρ s = .elem (valSet S) := by
    cases he : eval ρ s with
    | elem v => simp only [evalElem_eq_toElem, he, SemVal.toElem_elem] at hS; rw [hS]
    | cls _ =>
      simp only [evalElem_eq_toElem, he, SemVal.toElem_cls] at hS
      exact False.elim ((valSet_ne_empty S).symm hS)
  rw [eval_setType, evalElem_eq_toElem, eval_sub, hS', semSub_valSet, SemVal.toElem_elem,
    bttMem_semSett]
  exact ⟨_, rfl⟩

/-- Subclass/subset introduction: if `Γ ⊨ e : τ` and `Γ ⊨ φ[e]` holds semantically on `Γ`, then
`Γ ⊨ e : S_{x:τ} φ[x]`. -/
theorem hasType_sub_intro {Γ : Ctx} {e τ φ : Expr}
    (hτ : IsType.{u} Γ τ) (hφ : HasType.{u} (.decl τ :: Γ) φ .boolType)
    (he : HasType.{u} Γ e τ)
    (hhold : ∀ ρ : Env.{u}, Sat Γ ρ →
      eval (Env.cons (evalElem ρ e) ρ) φ = .elem (valBool true)) :
    HasType.{u} Γ e (.sub τ φ) :=
  ⟨he.1, he.2.1, wfExpr_sub hτ hφ, fun ρ hρ ↦ by
    rw [eval_sub, bttMem_semSub]
    exact ⟨he.2.2.2 ρ hρ, hhold ρ hρ⟩⟩

/-- Narrowing `HasType` from `.decl τ :: Γ` to `.decl (.sub τ φ) :: Γ`. -/
theorem hasType_narrow_sub {Γ : Ctx} {τ φ e γ : Expr}
    (hτ : IsType.{u} Γ τ) (hφ : HasType.{u} (.decl τ :: Γ) φ .boolType)
    (he : HasType.{u} (.decl τ :: Γ) e γ) :
    HasType.{u} (.decl (.sub τ φ) :: Γ) e γ := by
  have hsub : IsType.{u} Γ (.sub τ φ) := isType_sub hτ hφ
  have hctx := wfCtx_cons_decl hsub
  have hv0 : HasType.{u} (.decl (.sub τ φ) :: Γ) (.var 0) (shift 1 0 (.sub τ φ)) :=
    hasType_var_zero hsub
  have hv0' : HasType.{u} (.decl (.sub τ φ) :: Γ) (.var 0) (shift 1 0 τ) := by
    have hτw : WfExpr.{u} Γ τ := by rcases hτ with h | h <;> exact h.2.1
    refine ⟨hctx, hv0.2.1, wfExpr_weaken_decl hctx hτw, fun ρ hρ ↦ ?_⟩
    have hm := hv0.2.2.2 ρ hρ
    rw [shift_sub, eval_sub, bttMem_semSub] at hm
    exact hm.1
  have hres := hasType_psubst1 (Δ := [.decl (.sub τ φ)]) (d := 1) rfl hctx hτ hv0' he
  have hid : (fun | 0 => Expr.var 0 | k + 1 => Expr.var (k + 1)) = Expr.var := by
    funext k; cases k <;> rfl
  simpa only [List.cons_append, List.nil_append, hid, psubst_var] using hres

end MultiSubst

section Cryptomorphism

/-- Two well-formed classes `σ` and `τ` in context `Γ` are *cryptomorphic* (`main.tex:536-543`)
if there exist well-formed functor expressions `F[x]` (`Γ; x:σ ⊨ F : τ`) and `G[y]`
(`Γ; y:τ ⊨ G : σ`) forming mutual set-theoretic inverses (`G[F[x]] = x` and `F[G[y]] = y`). -/
@[expose] def Cryptomorphic (Γ : Ctx) (σ τ : Expr) : Prop :=
  IsClass.{u} Γ σ ∧ IsClass.{u} Γ τ ∧
  ∃ F G : Expr,
    HasType.{u} (.decl σ :: Γ) F (shift 1 0 τ) ∧
    HasType.{u} (.decl τ :: Γ) G (shift 1 0 σ) ∧
    (∀ ρ : Env.{u}, Sat (.decl σ :: Γ) ρ →
      evalElem ρ (psubst (fun | 0 => F | k + 1 => .var (k + 1)) G) = ρ 0) ∧
    (∀ ρ : Env.{u}, Sat (.decl τ :: Γ) ρ →
      evalElem ρ (psubst (fun | 0 => G | k + 1 => .var (k + 1)) F) = ρ 0)

/-- Cryptomorphism is reflexive on well-formed classes. -/
theorem Cryptomorphic.refl {Γ : Ctx} {σ : Expr} (hσ : IsClass.{u} Γ σ) :
    Cryptomorphic.{u} Γ σ σ := by
  have hv := hasType_var_zero (Or.inr hσ)
  refine ⟨hσ, hσ, .var 0, .var 0, hv, hv, fun ρ _ ↦ ?_, fun ρ _ ↦ ?_⟩ <;>
    simp

/-- Cryptomorphism is symmetric. -/
theorem Cryptomorphic.symm {Γ : Ctx} {σ τ : Expr} (h : Cryptomorphic.{u} Γ σ τ) :
    Cryptomorphic.{u} Γ τ σ := by
  obtain ⟨hσ, hτ, F, G, hF, hG, hGF, hFG⟩ := h
  exact ⟨hτ, hσ, G, F, hG, hF, hFG, hGF⟩

/-- Cryptomorphism is transitive. -/
theorem Cryptomorphic.trans {Γ : Ctx} {σ τ γ : Expr}
    (h1 : Cryptomorphic.{u} Γ σ τ) (h2 : Cryptomorphic.{u} Γ τ γ) :
    Cryptomorphic.{u} Γ σ γ := by
  obtain ⟨hσ, hτ, F₁, G₁, hF₁, hG₁, hGF₁, hFG₁⟩ := h1
  obtain ⟨_, hγ, F₂, G₂, hF₂, hG₂, hGF₂, hFG₂⟩ := h2
  let F := psubst (fun | 0 => F₁ | k + 1 => .var (k + 1)) F₂
  let G := psubst (fun | 0 => G₂ | k + 1 => .var (k + 1)) G₁
  have hctxσ := wfCtx_cons_decl (Or.inr hσ)
  have hctxγ := wfCtx_cons_decl (Or.inr hγ)
  have hF : HasType.{u} (.decl σ :: Γ) F (shift 1 0 γ) := by
    simpa only [List.cons_append, List.nil_append, psubst1_shift_one] using
      hasType_psubst1 (Δ := [.decl σ]) (d := 1) rfl hctxσ (Or.inr hτ) hF₁ hF₂
  have hG : HasType.{u} (.decl γ :: Γ) G (shift 1 0 σ) := by
    simpa only [List.cons_append, List.nil_append, psubst1_shift_one] using
      hasType_psubst1 (Δ := [.decl γ]) (d := 1) rfl hctxγ (Or.inr hτ) hG₂ hG₁
  refine ⟨hσ, hγ, F, G, hF, hG, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have hρ' : (fun j ↦ ρ (1 + j)) = ρ.tail := by
      funext j; simp [Env.tail_at, Nat.add_comm]
    have hsatF : Sat (.decl γ :: Γ) (Env.cons (evalElem ρ F) ρ.tail) := by
      refine sat_cons_decl.mpr ⟨hρ.1, ?_⟩
      have hm := hF.2.2.2 ρ hρ
      rw [eval_shift_one_eq_dropAt] at hm
      have hd : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt_at, Env.tail_at]
      rwa [hd] at hm
    have hsatF₁ : Sat (.decl τ :: Γ) (Env.cons (evalElem ρ F₁) ρ.tail) := by
      refine sat_cons_decl.mpr ⟨hρ.1, ?_⟩
      have hm := hF₁.2.2.2 ρ hρ
      rw [eval_shift_one_eq_dropAt] at hm
      have hd : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt_at, Env.tail_at]
      rwa [hd] at hm
    have hstep1 : evalElem ρ (psubst (fun | 0 => F | k + 1 => .var (k + 1)) G) =
        evalElem (Env.cons (evalElem ρ F) ρ.tail) G := by
      exact congrArg SemVal.toElem
        ((eval_psubst1_of_wf (Δ := [.decl σ]) (d := 1) rfl hctxσ (Or.inr hγ) hF hG.2.1 hρ).trans
          (by rw [hρ']))
    have hstep2 : evalElem (Env.cons (evalElem ρ F) ρ.tail) G =
        evalElem (Env.cons (evalElem (Env.cons (evalElem ρ F) ρ.tail) G₂) ρ.tail) G₁ := by
      exact congrArg SemVal.toElem
        ((eval_psubst1_of_wf (Δ := [.decl γ]) (d := 1) rfl hctxγ (Or.inr hτ) hG₂ hG₁.2.1
          hsatF).trans (by congr 2; funext j; simp [Nat.add_comm]))
    have hstep3 : evalElem (Env.cons (evalElem ρ F) ρ.tail) G₂ = evalElem ρ F₁ := by
      have hFval : evalElem ρ F = evalElem (Env.cons (evalElem ρ F₁) ρ.tail) F₂ :=
        congrArg SemVal.toElem
          ((eval_psubst1_of_wf (Δ := [.decl σ]) (d := 1) rfl hctxσ (Or.inr hτ) hF₁ hF₂.2.1 hρ).trans
            (by rw [hρ']))
      have hGF2 := hGF₂ (Env.cons (evalElem ρ F₁) ρ.tail) hsatF₁
      simp only [Env.cons_zero] at hGF2
      rw [hFval]
      have hev : evalElem (Env.cons (evalElem ρ F₁) ρ.tail)
          (psubst (fun | 0 => F₂ | k + 1 => .var (k + 1)) G₂) =
          evalElem (Env.cons (evalElem (Env.cons (evalElem ρ F₁) ρ.tail) F₂) ρ.tail) G₂ :=
        congrArg SemVal.toElem
          ((eval_psubst1_of_wf (Δ := [.decl τ]) (d := 1) rfl (wfCtx_cons_decl (Or.inr hτ))
            (Or.inr hγ) hF₂ hG₂.2.1 hsatF₁).trans (by congr 2; funext j; simp [Nat.add_comm]))
      exact hev.symm.trans hGF2
    have hstep4 : evalElem (Env.cons (evalElem ρ F₁) ρ.tail) G₁ = ρ 0 := by
      have hev : evalElem ρ (psubst (fun | 0 => F₁ | k + 1 => .var (k + 1)) G₁) =
          evalElem (Env.cons (evalElem ρ F₁) ρ.tail) G₁ :=
        congrArg SemVal.toElem
          ((eval_psubst1_of_wf (Δ := [.decl σ]) (d := 1) rfl hctxσ (Or.inr hτ) hF₁ hG₁.2.1 hρ).trans
            (by rw [hρ']))
      exact hev.symm.trans (hGF₁ ρ hρ)
    rw [hstep1, hstep2, hstep3, hstep4]
  · have hρ' : (fun j ↦ ρ (1 + j)) = ρ.tail := by
      funext j; simp [Env.tail_at, Nat.add_comm]
    have hsatG : Sat (.decl σ :: Γ) (Env.cons (evalElem ρ G) ρ.tail) := by
      refine sat_cons_decl.mpr ⟨hρ.1, ?_⟩
      have hm := hG.2.2.2 ρ hρ
      rw [eval_shift_one_eq_dropAt] at hm
      have hd : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt_at, Env.tail_at]
      rwa [hd] at hm
    have hsatG₂ : Sat (.decl τ :: Γ) (Env.cons (evalElem ρ G₂) ρ.tail) := by
      refine sat_cons_decl.mpr ⟨hρ.1, ?_⟩
      have hm := hG₂.2.2.2 ρ hρ
      rw [eval_shift_one_eq_dropAt] at hm
      have hd : Env.dropAt 0 ρ = ρ.tail := by funext i; simp [Env.dropAt_at, Env.tail_at]
      rwa [hd] at hm
    have hstep1 : evalElem ρ (psubst (fun | 0 => G | k + 1 => .var (k + 1)) F) =
        evalElem (Env.cons (evalElem ρ G) ρ.tail) F :=
      congrArg SemVal.toElem
        ((eval_psubst1_of_wf (Δ := [.decl γ]) (d := 1) rfl hctxγ (Or.inr hσ) hG hF.2.1 hρ).trans
          (by rw [hρ']))
    have hstep2 : evalElem (Env.cons (evalElem ρ G) ρ.tail) F =
        evalElem (Env.cons (evalElem (Env.cons (evalElem ρ G) ρ.tail) F₁) ρ.tail) F₂ :=
      congrArg SemVal.toElem
        ((eval_psubst1_of_wf (Δ := [.decl σ]) (d := 1) rfl hctxσ (Or.inr hτ) hF₁ hF₂.2.1
          hsatG).trans (by congr 2; funext j; simp [Nat.add_comm]))
    have hstep3 : evalElem (Env.cons (evalElem ρ G) ρ.tail) F₁ = evalElem ρ G₂ := by
      have hGval : evalElem ρ G = evalElem (Env.cons (evalElem ρ G₂) ρ.tail) G₁ :=
        congrArg SemVal.toElem
          ((eval_psubst1_of_wf (Δ := [.decl γ]) (d := 1) rfl hctxγ (Or.inr hτ) hG₂ hG₁.2.1 hρ).trans
            (by rw [hρ']))
      have hFG1 := hFG₁ (Env.cons (evalElem ρ G₂) ρ.tail) hsatG₂
      simp only [Env.cons_zero] at hFG1
      rw [hGval]
      have hev : evalElem (Env.cons (evalElem ρ G₂) ρ.tail)
          (psubst (fun | 0 => G₁ | k + 1 => .var (k + 1)) F₁) =
          evalElem (Env.cons (evalElem (Env.cons (evalElem ρ G₂) ρ.tail) G₁) ρ.tail) F₁ :=
        congrArg SemVal.toElem
          ((eval_psubst1_of_wf (Δ := [.decl τ]) (d := 1) rfl (wfCtx_cons_decl (Or.inr hτ))
            (Or.inr hσ) hG₁ hF₁.2.1 hsatG₂).trans (by congr 2; funext j; simp [Nat.add_comm]))
      exact hev.symm.trans hFG1
    have hstep4 : evalElem (Env.cons (evalElem ρ G₂) ρ.tail) F₂ = ρ 0 := by
      have hev : evalElem ρ (psubst (fun | 0 => G₂ | k + 1 => .var (k + 1)) F₂) =
          evalElem (Env.cons (evalElem ρ G₂) ρ.tail) F₂ :=
        congrArg SemVal.toElem
          ((eval_psubst1_of_wf (Δ := [.decl γ]) (d := 1) rfl hctxγ (Or.inr hτ) hG₂ hF₂.2.1 hρ).trans
            (by rw [hρ']))
      exact hev.symm.trans (hFG₂ ρ hρ)
    rw [hstep1, hstep2, hstep3, hstep4]

/-- Product reversal cryptomorphism (`main.tex:626-627`): `σ × τ` is cryptomorphic to `τ × σ`
whenever both `σ` and `τ` are well-formed classes. -/
theorem cryptomorphic_prod_swap {Γ : Ctx} {σ τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hτ : IsClass.{u} Γ τ) :
    Cryptomorphic.{u} Γ (prodE σ τ) (prodE τ σ) := by
  have hctxσ := wfCtx_cons_decl (Or.inr hσ)
  have hctxτ := wfCtx_cons_decl (Or.inr hτ)
  have hστ : IsClass.{u} Γ (prodE σ τ) :=
    isClass_sigma (Or.inr hσ) (Or.inr (isClass_weaken_decl hctxσ hτ)) (by simp [hσ.2.2])
  have hτσ : IsClass.{u} Γ (prodE τ σ) :=
    isClass_sigma (Or.inr hτ) (Or.inr (isClass_weaken_decl hctxτ hσ)) (by simp [hτ.2.2])
  have hmk : ∀ {A B : Expr} (hA : IsClass.{u} Γ A) (hB : IsClass.{u} Γ B)
      (hAB : IsClass.{u} Γ (prodE A B)),
      HasType.{u} (.decl (prodE A B) :: Γ) (.pair (.snd (.var 0)) (.fst (.var 0)))
        (shift 1 0 (prodE B A)) := by
    intro A B hA hB hAB
    have hctx := wfCtx_cons_decl (Or.inr hAB)
    have hv := hasType_var_zero (Or.inr hAB)
    have hAw := isClass_weaken_decl hctx hA
    have hBw := isClass_weaken_decl hctx hB
    have hBw1 := isClass_weaken_decl (wfCtx_cons_decl (Or.inr hAw)) hBw
    have hAw1 := isClass_weaken_decl (wfCtx_cons_decl (Or.inr hBw)) hAw
    have hfst : HasType.{u} (.decl (prodE A B) :: Γ) (.fst (.var 0)) (shift 1 0 A) :=
      hasType_fst (Or.inr hAw) (Or.inr hBw1)
        (by simpa [shift_one_comm] using hv)
    have hsnd : HasType.{u} (.decl (prodE A B) :: Γ) (.snd (.var 0)) (shift 1 0 B) := by
      have h := hasType_snd (Or.inr hAw) (Or.inr hBw1)
        (by simpa [shift_one_comm] using hv)
      simpa [subst0_shift_one] using h
    have hp := hasType_pair (Or.inr hBw) (Or.inr hAw1) hsnd (by simpa [subst0_shift_one] using hfst)
    simpa [shift_one_comm] using hp
  refine ⟨hστ, hτσ, .pair (.snd (.var 0)) (.fst (.var 0)),
    .pair (.snd (.var 0)) (.fst (.var 0)), hmk hσ hτ hστ, hmk hτ hσ hτσ,
    fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have hm := hρ.2; rw [eval_sigma, bttMem_semSigma] at hm
    obtain ⟨a, b, hab, _, _⟩ := hm
    simp [hab]
  · have hm := hρ.2; rw [eval_sigma, bttMem_semSigma] at hm
    obtain ⟨a, b, hab, _, _⟩ := hm
    simp [hab]

end Cryptomorphism

section GeneralSignatureSimplification

/-- Section 3.5 general `Π`-signature simplification (`main.tex:695`) for arbitrary well-formed
`φ` (no `isoDepth = 0` restriction):
`Π_{x:s} S_{y:u} Φ[x, y]` and `S_{f : s → u} (∀ x:s. Φ[x, f(x)])` are both well-formed sets with
identical denotations. -/
theorem eval_sig_simplify_pi_of_wf {Γ : Ctx} {s u φ : Expr}
    (hs : HasType.{u} Γ s .setType) (hu : HasType.{u} Γ u .setType)
    (hφ : HasType.{u} (.decl (shift 1 0 u) :: .decl s :: Γ) φ .boolType)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    eval ρ (.pi s (.sub (shift 1 0 u) φ)) =
      eval ρ (.sub (arrowE s u) (.forallE (shift 1 0 s)
        (psubst (fun | 0 => .app (.var 1) (.var 0) | 1 => .var 0 | k + 2 => .var (k + 2)) φ))) := by
  have hctx1 := wfCtx_cons_decl (Or.inl hs)
  have hu1 : HasType.{u} (.decl s :: Γ) (shift 1 0 u) .setType := by
    simpa using hasType_weaken_decl hctx1 hu
  have harr : HasType.{u} Γ (arrowE s u) .setType := hasType_pi hs hu1
  have hctxF := wfCtx_cons_decl (Or.inl harr)
  have hsF : HasType.{u} (.decl (arrowE s u) :: Γ) (shift 1 0 s) .setType := by
    simpa using hasType_weaken_decl hctxF hs
  let Δ : Ctx := [.decl (shift 1 0 s), .decl (arrowE s u)]
  have hctxΔ : WfCtx.{u} (Δ ++ Γ) := wfCtx_cons_decl (Or.inl hsF)
  have hv0 : HasType.{u} (Δ ++ Γ) (.var 0) (shift 2 0 s) := by
    simpa [Δ, shift_add_zero] using hasType_var_zero (Or.inl hsF)
  have hv1 : HasType.{u} (Δ ++ Γ) (.var 1) (.pi (shift 2 0 s) (shift 2 1 (shift 1 0 u))) := by
    have h := hasType_var_of_lookupVar hctxΔ (i := 1) (σ := shift 1 0 (shift 1 0 (arrowE s u)))
      (by simp [Δ])
    have heq : shift 1 0 (shift 1 0 (arrowE s u)) =
        .pi (shift 2 0 s) (shift 2 1 (shift 1 0 u)) := by
      rw [shift_add_zero]; rfl
    rwa [heq] at h
  have hs2 : HasType.{u} (Δ ++ Γ) (shift 2 0 s) .setType := by
    simpa [Δ, shift_add_zero] using hasType_weaken_decl hctxΔ hsF
  have hu3 : HasType.{u} (.decl (shift 2 0 s) :: Δ ++ Γ) (shift 2 1 (shift 1 0 u)) .setType := by
    have h := hasType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl s]) hctxΔ hu1
    simpa [Δ] using h
  have happ : HasType.{u} (Δ ++ Γ) (.app (.var 1) (.var 0)) (shift 2 0 u) := by
    have h := hasType_app hs2 hu3 hv1 hv0
    have heq : subst0 (.var 0) (shift 2 1 (shift 1 0 u)) = shift 2 0 u := by
      rw [subst0_shift_at_one, psubst1_shift_one]
    rwa [heq] at h
  obtain ⟨S, hS⟩ := (bttMem_semSett _).mp (by simpa [eval_setType] using hs.2.2.2 ρ hρ)
  obtain ⟨U, hU⟩ := (bttMem_semSett _).mp (by simpa [eval_setType] using hu.2.2.2 ρ hρ)
  have hS' : eval ρ s = .elem (valSet S) := by
    cases he : eval ρ s with
    | elem v => simp only [evalElem_eq_toElem, he, SemVal.toElem_elem] at hS; rw [hS]
    | cls _ =>
      simp only [evalElem_eq_toElem, he, SemVal.toElem_cls] at hS
      exact False.elim ((valSet_ne_empty S).symm hS)
  have hU' : eval ρ u = .elem (valSet U) := by
    cases he : eval ρ u with
    | elem v => simp only [evalElem_eq_toElem, he, SemVal.toElem_elem] at hU; rw [hU]
    | cls _ =>
      simp only [evalElem_eq_toElem, he, SemVal.toElem_cls] at hU
      exact False.elim ((valSet_ne_empty U).symm hU)
  simp only [eval_pi, eval_sub, eval_shift_one, evalElem_eq_toElem, hS', hU', semSub_valSet,
    SemVal.toElem_elem, unSetVal_valSet]
  congr 2
  rw [semPiSet_sep]
  ext f
  simp only [ZFSet.mem_sep, eval_forallE, eval_shift_one, hS', bttMem_valSet, SemVal.elem.injEq,
    valProp_eq_true]
  refine and_congr_right fun hf ↦ forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  have hsatΔ : Sat (Δ ++ Γ) (Env.cons x (Env.cons f ρ)) := by
    refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, ?_⟩, ?_⟩
    · simp only [eval_pi, eval_shift_one, evalElem_eq_toElem, hS', hU', SemVal.toElem_elem,
      unSetVal_valSet, bttMem_valSet]
      exact hf
    · simp only [eval_shift_one, hS', bttMem_valSet]; exact hx
  have hev := eval_psubst2_of_wf (Δ := Δ) (d := 2) rfl hctxΔ (Or.inl hs) (Or.inl hu1)
    hv0 (by simpa [psubst1_shift_one] using happ) hφ.2.1 hsatΔ
  rw [hev]
  have henv : Env.cons (evalElem (Env.cons x (Env.cons f ρ)) (.app (.var 1) (.var 0)))
      (Env.cons (evalElem (Env.cons x (Env.cons f ρ)) (.var 0))
        (fun j ↦ Env.cons x (Env.cons f ρ) (2 + j))) =
      Env.cons (appVal f x) (Env.cons x ρ) := by
    funext k; match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp [Env.cons_succ, Nat.add_comm]
  rw [henv]

/-- Typing of the simplified `Π`-comprehension RHS (`main.tex:695`). -/
theorem hasType_sig_simplify_pi {Γ : Ctx} {s u φ : Expr}
    (hs : HasType.{u} Γ s .setType) (hu : HasType.{u} Γ u .setType)
    (hφ : HasType.{u} (.decl (shift 1 0 u) :: .decl s :: Γ) φ .boolType) :
    HasType.{u} Γ (.pi s (.sub (shift 1 0 u) φ)) .setType ∧
    HasType.{u} Γ (.sub (arrowE s u) (.forallE (shift 1 0 s)
      (psubst (fun | 0 => .app (.var 1) (.var 0) | 1 => .var 0 | k + 2 => .var (k + 2)) φ)))
      .setType := by
  have hctx1 := wfCtx_cons_decl (Or.inl hs)
  have hu1 : HasType.{u} (.decl s :: Γ) (shift 1 0 u) .setType := by
    simpa using hasType_weaken_decl hctx1 hu
  have harr : HasType.{u} Γ (arrowE s u) .setType := hasType_pi hs hu1
  have hctxF := wfCtx_cons_decl (Or.inl harr)
  have hsF : HasType.{u} (.decl (arrowE s u) :: Γ) (shift 1 0 s) .setType := by
    simpa using hasType_weaken_decl hctxF hs
  let Δ : Ctx := [.decl (shift 1 0 s), .decl (arrowE s u)]
  have hctxΔ : WfCtx.{u} (Δ ++ Γ) := wfCtx_cons_decl (Or.inl hsF)
  have hv0 : HasType.{u} (Δ ++ Γ) (.var 0) (shift 2 0 s) := by
    simpa [Δ, shift_add_zero] using hasType_var_zero (Or.inl hsF)
  have hv1 : HasType.{u} (Δ ++ Γ) (.var 1) (.pi (shift 2 0 s) (shift 2 1 (shift 1 0 u))) := by
    have h := hasType_var_of_lookupVar hctxΔ (i := 1) (σ := shift 1 0 (shift 1 0 (arrowE s u)))
      (by simp [Δ])
    have heq : shift 1 0 (shift 1 0 (arrowE s u)) =
        .pi (shift 2 0 s) (shift 2 1 (shift 1 0 u)) := by
      rw [shift_add_zero]; rfl
    rwa [heq] at h
  have hs2 : HasType.{u} (Δ ++ Γ) (shift 2 0 s) .setType := by
    simpa [Δ, shift_add_zero] using hasType_weaken_decl hctxΔ hsF
  have hu3 : HasType.{u} (.decl (shift 2 0 s) :: Δ ++ Γ) (shift 2 1 (shift 1 0 u)) .setType := by
    have h := hasType_weaken_mid_append (Δ₀ := Δ) (Δ := [.decl s]) hctxΔ hu1
    simpa [Δ] using h
  have happ : HasType.{u} (Δ ++ Γ) (.app (.var 1) (.var 0)) (shift 2 0 u) := by
    have h := hasType_app hs2 hu3 hv1 hv0
    have heq : subst0 (.var 0) (shift 2 1 (shift 1 0 u)) = shift 2 0 u := by
      rw [subst0_shift_at_one, psubst1_shift_one]
    rwa [heq] at h
  have hφ' : HasType.{u} (Δ ++ Γ)
      (psubst (fun | 0 => .app (.var 1) (.var 0) | 1 => .var 0 | k + 2 => .var (k + 2)) φ)
      .boolType := by
    simpa using
      hasType_psubst2 (Δ := Δ) (d := 2) rfl hctxΔ (Or.inl hs) (Or.inl hu1)
        hv0 (by simpa [psubst1_shift_one] using happ) hφ
  exact ⟨hasType_pi hs (hasType_sub_set_uncond hu1 hφ),
    hasType_sub_set_uncond harr (hasType_forallE (Or.inl hsF) hφ')⟩

end GeneralSignatureSimplification

end

end Papers.arxiv_2104_08958
