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

public import Papers.arxiv_2105_07531.FirstOrderLanguage

/-!
# Constructor & Syntactic API for $\mathcal{L}_=^{\mathcal{R}}$ (§3.1, `arXiv:2105.07531`)

This module provides constructor equation lemmas and syntactic characterization lemmas for
`IndTerm`, `RingTerm`, and `Formula` from `FirstOrderLanguage.lean`, enabling downstream modules to
simplify and rewrite locally nameless syntax without unfolding imported definitions directly.

All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.IndTerm.openInd_fvar`,
  `Papers.arxiv_2105_07531.RingTerm.openInd_bigSum`,
  `Papers.arxiv_2105_07531.Formula.openInd_forallInd`: constructor equations for locally nameless
  operations on terms and formulas.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. `IndTerm` Syntactic Characterizations and Constructor Equations -/

namespace IndTerm

/-- Syntactic representation of `IndTerm.const` as a `0`-ary `app`. -/
theorem const_eq_app (n : ℕ) : const n = .app 0 (fun _ ↦ n) Fin.elim0 := rfl

/-- Syntactic representation of `IndTerm.zero` as `const 0`. -/
theorem zero_eq_const : zero = const 0 := rfl

/-- Syntactic representation of `IndTerm.one` as `const 1`. -/
theorem one_eq_const : one = const 1 := rfl

/-- Syntactic representation of `IndTerm.binApp` as a binary `app`. -/
theorem binApp_eq_app (op : ℕ → ℕ → ℕ) (s₁ s₂ : IndTerm) :
    binApp op s₁ s₂ = .app 2 (fun v ↦ op (v 0) (v 1)) (fun j ↦ if j.val = 0 then s₁ else s₂) :=
  rfl

/-- Syntactic representation of `IndTerm.add` via `binApp`. -/
theorem add_eq_binApp (s₁ s₂ : IndTerm) : add s₁ s₂ = binApp (· + ·) s₁ s₂ := rfl

/-- Syntactic representation of `IndTerm.mul` via `binApp`. -/
theorem mul_eq_binApp (s₁ s₂ : IndTerm) : mul s₁ s₂ = binApp (· * ·) s₁ s₂ := rfl

/-- Syntactic representation of `IndTerm.succ` as `add s one`. -/
theorem succ_eq_add_one (s : IndTerm) : succ s = add s one := rfl

/-- Syntactic representation of `IndTerm.ltChar` via `binApp`. -/
theorem ltChar_eq_binApp (s₁ s₂ : IndTerm) :
    ltChar s₁ s₂ = binApp (fun a b ↦ if a < b then 1 else 0) s₁ s₂ := rfl

/-- Single-variable index substitution `substInd` expressed via `psubst`. -/
theorem substInd_eq_psubst (s : IndTerm) (i : ℕ) (u : IndTerm) :
    s.substInd i u = s.psubst (Function.update IndTerm.fvar i u) := rfl

/-- `IsLCAt` on a free index variable `.fvar`. -/
theorem isLCAt_fvar (di i : ℕ) : (fvar i).IsLCAt di = True := rfl

/-- `IsLCAt` on a bound index variable `.bvar`. -/
theorem isLCAt_bvar (di k : ℕ) : (bvar k).IsLCAt di = (k < di) := rfl

/-- `IsLCAt` on an index function application `.app`. -/
theorem isLCAt_app (di a : ℕ) (f : (Fin a → ℕ) → ℕ) (args : Fin a → IndTerm) :
    (app a f args).IsLCAt di = (∀ j, (args j).IsLCAt di) := rfl

/-- Constructor equation for `IndTerm.openInd` on `.fvar`. -/
theorem openInd_fvar (i k : ℕ) (u : IndTerm) : (fvar i).openInd k u = fvar i := rfl

/-- Constructor equation for `IndTerm.openInd` on `.bvar`. -/
theorem openInd_bvar (j k : ℕ) (u : IndTerm) :
    (bvar j).openInd k u = if j = k then u else bvar j := rfl

/-- Constructor equation for `IndTerm.openInd` on `.app`. -/
theorem openInd_app (a : ℕ) (f : (Fin a → ℕ) → ℕ) (args : Fin a → IndTerm)
    (k : ℕ) (u : IndTerm) :
    (app a f args).openInd k u = app a f fun j ↦ (args j).openInd k u := rfl

/-- Constructor equation for `IndTerm.closeInd` on `.fvar`. -/
theorem closeInd_fvar (k i j : ℕ) :
    (fvar j).closeInd k i = if j = i then bvar k else fvar j := rfl

/-- Constructor equation for `IndTerm.closeInd` on `.bvar`. -/
theorem closeInd_bvar (k i j : ℕ) : (bvar j).closeInd k i = bvar j := rfl

/-- Constructor equation for `IndTerm.closeInd` on `.app`. -/
theorem closeInd_app (k i a : ℕ) (f : (Fin a → ℕ) → ℕ) (args : Fin a → IndTerm) :
    (app a f args).closeInd k i = app a f fun j ↦ (args j).closeInd k i := rfl

/-- Constructor equation for `IndTerm.psubst` on `.fvar`. -/
theorem psubst_fvar (σ_i : ℕ → IndTerm) (i : ℕ) : (fvar i).psubst σ_i = σ_i i := rfl

/-- Constructor equation for `IndTerm.psubst` on `.bvar`. -/
theorem psubst_bvar (σ_i : ℕ → IndTerm) (k : ℕ) : (bvar k).psubst σ_i = bvar k := rfl

/-- Constructor equation for `IndTerm.psubst` on `.app`. -/
theorem psubst_app (σ_i : ℕ → IndTerm) (a : ℕ) (f : (Fin a → ℕ) → ℕ)
    (args : Fin a → IndTerm) :
    (app a f args).psubst σ_i = app a f fun j ↦ (args j).psubst σ_i := rfl

/-- Constructor equation for `IndTerm.freeIndVars` on `.fvar`. -/
theorem freeIndVars_fvar (j : ℕ) : (fvar j).freeIndVars = {j} := rfl

/-- Constructor equation for `IndTerm.freeIndVars` on `.bvar`. -/
theorem freeIndVars_bvar (k : ℕ) : (bvar k).freeIndVars = ∅ := rfl

/-- Constructor equation for `IndTerm.freeIndVars` on `.app`. -/
theorem freeIndVars_app (a : ℕ) (f : (Fin a → ℕ) → ℕ) (args : Fin a → IndTerm) :
    (app a f args).freeIndVars = Finset.univ.biUnion fun j ↦ (args j).freeIndVars := rfl

end IndTerm

/-! ### 2. `RingTerm` Syntactic Characterizations and Constructor Equations -/

namespace RingTerm

section
variable {R : Type*}

/-- Syntactic representation of `RingTerm.const` as a `0`-ary `app`. -/
theorem const_eq_app (r : R) : const r = .app 0 (fun _ ↦ r) Fin.elim0 := rfl

/-- Syntactic representation of `RingTerm.zero` as `const 0`. -/
theorem zero_eq_const [Zero R] : zero R = const 0 := rfl

/-- Syntactic representation of `RingTerm.one` as `const 1`. -/
theorem one_eq_const [One R] : one R = const 1 := rfl

/-- Syntactic representation of `RingTerm.sub` as `t₁ + (-t₂)`. -/
theorem sub_eq_add_neg (t₁ t₂ : RingTerm R) : t₁.sub t₂ = .add t₁ (.neg t₂) := rfl

/-- Syntactic representation of `RingTerm.sq` as `t * t`. -/
theorem sq_eq_mul_self (t : RingTerm R) : t.sq = .mul t t := rfl

/-- Single-variable index substitution `RingTerm.substInd` expressed via `psubst`. -/
theorem substInd_eq_psubst (t : RingTerm R) (i : ℕ) (u : IndTerm) :
    t.substInd i u = t.psubst (Function.update IndTerm.fvar i u) RingTerm.fvar := rfl

/-- Single-variable ring substitution `RingTerm.substRing` expressed via `psubst`. -/
theorem substRing_eq_psubst (t : RingTerm R) (y : ℕ) (r : RingTerm R) :
    t.substRing y r = t.psubst IndTerm.fvar (Function.update RingTerm.fvar y r) := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.fvar`. -/
theorem isLCAt_fvar (y : ℕ) (di dr : ℕ) : (fvar y : RingTerm R).IsLCAt di dr = True := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.bvar`. -/
theorem isLCAt_bvar (k : ℕ) (di dr : ℕ) : (bvar k : RingTerm R).IsLCAt di dr = (k < dr) := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.oracle`. -/
theorem isLCAt_oracle (s : IndTerm) (di dr : ℕ) :
    (oracle s : RingTerm R).IsLCAt di dr = s.IsLCAt di := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.app`. -/
theorem isLCAt_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) (di dr : ℕ) :
    (app a f args).IsLCAt di dr = (∀ j, (args j).IsLCAt di) := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.add`. -/
theorem isLCAt_add (t₁ t₂ : RingTerm R) (di dr : ℕ) :
    (add t₁ t₂).IsLCAt di dr = (t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr) := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.neg`. -/
theorem isLCAt_neg (t : RingTerm R) (di dr : ℕ) : (neg t).IsLCAt di dr = t.IsLCAt di dr := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.mul`. -/
theorem isLCAt_mul (t₁ t₂ : RingTerm R) (di dr : ℕ) :
    (mul t₁ t₂).IsLCAt di dr = (t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr) := rfl

/-- Constructor equation for `RingTerm.isLCAt` on `.bigSum`. -/
theorem isLCAt_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) (di dr : ℕ) :
    (bigSum v bd body).IsLCAt di dr = (bd.IsLCAt di ∧ body.IsLCAt (di + 1) dr) := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.fvar`. -/
theorem mulDeg_fvar (y : ℕ) : (fvar y : RingTerm R).mulDeg = 0 := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.bvar`. -/
theorem mulDeg_bvar (k : ℕ) : (bvar k : RingTerm R).mulDeg = 0 := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.oracle`. -/
theorem mulDeg_oracle (s : IndTerm) : (oracle s : RingTerm R).mulDeg = 1 := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.app`. -/
theorem mulDeg_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) :
    (app a f args).mulDeg = 0 := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.add`. -/
theorem mulDeg_add (t₁ t₂ : RingTerm R) : (add t₁ t₂).mulDeg = max t₁.mulDeg t₂.mulDeg := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.neg`. -/
theorem mulDeg_neg (t : RingTerm R) : (neg t).mulDeg = t.mulDeg := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.mul`. -/
theorem mulDeg_mul (t₁ t₂ : RingTerm R) : (mul t₁ t₂).mulDeg = t₁.mulDeg + t₂.mulDeg := rfl

/-- Constructor equation for `RingTerm.mulDeg` on `.bigSum`. -/
theorem mulDeg_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    (bigSum v bd body).mulDeg = body.mulDeg := rfl

/-- Constructor equation for `RingTerm.openInd` on `.fvar`. -/
theorem openInd_fvar (y : ℕ) (k : ℕ) (u : IndTerm) :
    (fvar y : RingTerm R).openInd k u = fvar y := rfl

/-- Constructor equation for `RingTerm.openInd` on `.bvar`. -/
theorem openInd_bvar (j : ℕ) (k : ℕ) (u : IndTerm) :
    (bvar j : RingTerm R).openInd k u = bvar j := rfl

/-- Constructor equation for `RingTerm.openInd` on `.oracle`. -/
theorem openInd_oracle (s : IndTerm) (k : ℕ) (u : IndTerm) :
    (oracle s : RingTerm R).openInd k u = oracle (s.openInd k u) := rfl

/-- Constructor equation for `RingTerm.openInd` on `.app`. -/
theorem openInd_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) (k : ℕ) (u : IndTerm) :
    (app a f args).openInd k u = app a f fun j ↦ (args j).openInd k u := rfl

/-- Constructor equation for `RingTerm.openInd` on `.add`. -/
theorem openInd_add (t₁ t₂ : RingTerm R) (k : ℕ) (u : IndTerm) :
    (add t₁ t₂).openInd k u = add (t₁.openInd k u) (t₂.openInd k u) := rfl

/-- Constructor equation for `RingTerm.openInd` on `.neg`. -/
theorem openInd_neg (t : RingTerm R) (k : ℕ) (u : IndTerm) :
    (neg t).openInd k u = neg (t.openInd k u) := rfl

/-- Constructor equation for `RingTerm.openInd` on `.mul`. -/
theorem openInd_mul (t₁ t₂ : RingTerm R) (k : ℕ) (u : IndTerm) :
    (mul t₁ t₂).openInd k u = mul (t₁.openInd k u) (t₂.openInd k u) := rfl

/-- Constructor equation for `RingTerm.openInd` on `.bigSum`. -/
theorem openInd_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) (k : ℕ) (u : IndTerm) :
    (bigSum v bd body).openInd k u = bigSum v (bd.openInd k u) (body.openInd (k + 1) u) := rfl

/-- Constructor equation for `RingTerm.openRing` on `.fvar`. -/
theorem openRing_fvar (y : ℕ) (k : ℕ) (r : RingTerm R) :
    (fvar y : RingTerm R).openRing k r = fvar y := rfl

/-- Constructor equation for `RingTerm.openRing` on `.bvar`. -/
theorem openRing_bvar (j : ℕ) (k : ℕ) (r : RingTerm R) :
    (bvar j : RingTerm R).openRing k r = if j = k then r else bvar j := rfl

/-- Constructor equation for `RingTerm.openRing` on `.oracle`. -/
theorem openRing_oracle (s : IndTerm) (k : ℕ) (r : RingTerm R) :
    (oracle s : RingTerm R).openRing k r = oracle s := rfl

/-- Constructor equation for `RingTerm.openRing` on `.app`. -/
theorem openRing_app
    (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) (k : ℕ) (r : RingTerm R) :
    (app a f args).openRing k r = app a f args := rfl

/-- Constructor equation for `RingTerm.openRing` on `.add`. -/
theorem openRing_add (t₁ t₂ : RingTerm R) (k : ℕ) (r : RingTerm R) :
    (add t₁ t₂).openRing k r = add (t₁.openRing k r) (t₂.openRing k r) := rfl

/-- Constructor equation for `RingTerm.openRing` on `.neg`. -/
theorem openRing_neg (t : RingTerm R) (k : ℕ) (r : RingTerm R) :
    (neg t).openRing k r = neg (t.openRing k r) := rfl

/-- Constructor equation for `RingTerm.openRing` on `.mul`. -/
theorem openRing_mul (t₁ t₂ : RingTerm R) (k : ℕ) (r : RingTerm R) :
    (mul t₁ t₂).openRing k r = mul (t₁.openRing k r) (t₂.openRing k r) := rfl

/-- Constructor equation for `RingTerm.openRing` on `.bigSum`. -/
theorem openRing_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) (k : ℕ) (r : RingTerm R) :
    (bigSum v bd body).openRing k r = bigSum v bd (body.openRing k r) := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.fvar`. -/
theorem closeInd_fvar (y : ℕ) (k i : ℕ) : (fvar y : RingTerm R).closeInd k i = fvar y := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.bvar`. -/
theorem closeInd_bvar (j : ℕ) (k i : ℕ) : (bvar j : RingTerm R).closeInd k i = bvar j := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.oracle`. -/
theorem closeInd_oracle (s : IndTerm) (k i : ℕ) :
    (oracle s : RingTerm R).closeInd k i = oracle (s.closeInd k i) := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.app`. -/
theorem closeInd_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) (k i : ℕ) :
    (app a f args).closeInd k i = app a f fun j ↦ (args j).closeInd k i := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.add`. -/
theorem closeInd_add (t₁ t₂ : RingTerm R) (k i : ℕ) :
    (add t₁ t₂).closeInd k i = add (t₁.closeInd k i) (t₂.closeInd k i) := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.neg`. -/
theorem closeInd_neg (t : RingTerm R) (k i : ℕ) : (neg t).closeInd k i = neg (t.closeInd k i) := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.mul`. -/
theorem closeInd_mul (t₁ t₂ : RingTerm R) (k i : ℕ) :
    (mul t₁ t₂).closeInd k i = mul (t₁.closeInd k i) (t₂.closeInd k i) := rfl

/-- Constructor equation for `RingTerm.closeInd` on `.bigSum`. -/
theorem closeInd_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) (k i : ℕ) :
    (bigSum v bd body).closeInd k i = bigSum v (bd.closeInd k i) (body.closeInd (k + 1) i) := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.fvar`. -/
theorem closeRing_fvar (z : ℕ) (k y : ℕ) :
    (fvar z : RingTerm R).closeRing k y = if z = y then bvar k else fvar z := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.bvar`. -/
theorem closeRing_bvar (j : ℕ) (k y : ℕ) : (bvar j : RingTerm R).closeRing k y = bvar j := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.oracle`. -/
theorem closeRing_oracle (s : IndTerm) (k y : ℕ) :
    (oracle s : RingTerm R).closeRing k y = oracle s := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.app`. -/
theorem closeRing_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) (k y : ℕ) :
    (app a f args).closeRing k y = app a f args := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.add`. -/
theorem closeRing_add (t₁ t₂ : RingTerm R) (k y : ℕ) :
    (add t₁ t₂).closeRing k y = add (t₁.closeRing k y) (t₂.closeRing k y) := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.neg`. -/
theorem closeRing_neg (t : RingTerm R) (k y : ℕ) :
    (neg t).closeRing k y = neg (t.closeRing k y) := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.mul`. -/
theorem closeRing_mul (t₁ t₂ : RingTerm R) (k y : ℕ) :
    (mul t₁ t₂).closeRing k y = mul (t₁.closeRing k y) (t₂.closeRing k y) := rfl

/-- Constructor equation for `RingTerm.closeRing` on `.bigSum`. -/
theorem closeRing_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) (k y : ℕ) :
    (bigSum v bd body).closeRing k y = bigSum v bd (body.closeRing k y) := rfl

/-- Constructor equation for `RingTerm.psubst` on `.fvar`. -/
theorem psubst_fvar (y : ℕ) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (fvar y : RingTerm R).psubst σ_i σ_r = σ_r y := rfl

/-- Constructor equation for `RingTerm.psubst` on `.bvar`. -/
theorem psubst_bvar (k : ℕ) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (bvar k : RingTerm R).psubst σ_i σ_r = bvar k := rfl

/-- Constructor equation for `RingTerm.psubst` on `.oracle`. -/
theorem psubst_oracle (s : IndTerm) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (oracle s : RingTerm R).psubst σ_i σ_r = oracle (s.psubst σ_i) := rfl

/-- Constructor equation for `RingTerm.psubst` on `.app`. -/
theorem psubst_app
    (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) (σ_i : ℕ → IndTerm) (σ_r : ℕ →
      RingTerm R) :
    (app a f args).psubst σ_i σ_r = app a f fun j ↦ (args j).psubst σ_i := rfl

/-- Constructor equation for `RingTerm.psubst` on `.add`. -/
theorem psubst_add (t₁ t₂ : RingTerm R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (add t₁ t₂).psubst σ_i σ_r = add (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r) := rfl

/-- Constructor equation for `RingTerm.psubst` on `.neg`. -/
theorem psubst_neg (t : RingTerm R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (neg t).psubst σ_i σ_r = neg (t.psubst σ_i σ_r) := rfl

/-- Constructor equation for `RingTerm.psubst` on `.mul`. -/
theorem psubst_mul (t₁ t₂ : RingTerm R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (mul t₁ t₂).psubst σ_i σ_r = mul (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r) := rfl

/-- Constructor equation for `RingTerm.psubst` on `.bigSum`. -/
theorem psubst_bigSum
    (v : ℕ) (bd : IndTerm) (body : RingTerm R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (bigSum v bd body).psubst σ_i σ_r = bigSum v (bd.psubst σ_i) (body.psubst σ_i σ_r) := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.fvar`. -/
theorem freeIndVars_fvar (y : ℕ) : (fvar y : RingTerm R).freeIndVars = ∅ := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.bvar`. -/
theorem freeIndVars_bvar (k : ℕ) : (bvar k : RingTerm R).freeIndVars = ∅ := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.oracle`. -/
theorem freeIndVars_oracle (s : IndTerm) :
    (oracle s : RingTerm R).freeIndVars = s.freeIndVars := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.app`. -/
theorem freeIndVars_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) :
    (app a f args).freeIndVars = Finset.univ.biUnion fun j ↦ (args j).freeIndVars := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.add`. -/
theorem freeIndVars_add (t₁ t₂ : RingTerm R) :
    (add t₁ t₂).freeIndVars = t₁.freeIndVars ∪ t₂.freeIndVars := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.neg`. -/
theorem freeIndVars_neg (t : RingTerm R) : (neg t).freeIndVars = t.freeIndVars := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.mul`. -/
theorem freeIndVars_mul (t₁ t₂ : RingTerm R) :
    (mul t₁ t₂).freeIndVars = t₁.freeIndVars ∪ t₂.freeIndVars := rfl

/-- Constructor equation for `RingTerm.freeIndVars` on `.bigSum`. -/
theorem freeIndVars_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    (bigSum v bd body).freeIndVars = bd.freeIndVars ∪ body.freeIndVars := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.fvar`. -/
theorem freeRingVars_fvar (y : ℕ) : (fvar y : RingTerm R).freeRingVars = {y} := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.bvar`. -/
theorem freeRingVars_bvar (k : ℕ) : (bvar k : RingTerm R).freeRingVars = ∅ := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.oracle`. -/
theorem freeRingVars_oracle (s : IndTerm) : (oracle s : RingTerm R).freeRingVars = ∅ := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.app`. -/
theorem freeRingVars_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) :
    (app a f args).freeRingVars = ∅ := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.add`. -/
theorem freeRingVars_add (t₁ t₂ : RingTerm R) :
    (add t₁ t₂).freeRingVars = t₁.freeRingVars ∪ t₂.freeRingVars := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.neg`. -/
theorem freeRingVars_neg (t : RingTerm R) : (neg t).freeRingVars = t.freeRingVars := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.mul`. -/
theorem freeRingVars_mul (t₁ t₂ : RingTerm R) :
    (mul t₁ t₂).freeRingVars = t₁.freeRingVars ∪ t₂.freeRingVars := rfl

/-- Constructor equation for `RingTerm.freeRingVars` on `.bigSum`. -/
theorem freeRingVars_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    (bigSum v bd body).freeRingVars = body.freeRingVars := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.fvar`. -/
theorem isPureIndex_fvar (y : ℕ) : (fvar y : RingTerm R).isPureIndex = false := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.bvar`. -/
theorem isPureIndex_bvar (k : ℕ) : (bvar k : RingTerm R).isPureIndex = false := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.oracle`. -/
theorem isPureIndex_oracle (s : IndTerm) : (oracle s : RingTerm R).isPureIndex = false := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.app`. -/
theorem isPureIndex_app (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) :
    (app a f args).isPureIndex = true := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.add`. -/
theorem isPureIndex_add (t₁ t₂ : RingTerm R) :
    (add t₁ t₂).isPureIndex = (t₁.isPureIndex && t₂.isPureIndex) := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.neg`. -/
theorem isPureIndex_neg (t : RingTerm R) : (neg t).isPureIndex = t.isPureIndex := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.mul`. -/
theorem isPureIndex_mul (t₁ t₂ : RingTerm R) :
    (mul t₁ t₂).isPureIndex = (t₁.isPureIndex && t₂.isPureIndex) := rfl

/-- Constructor equation for `RingTerm.isPureIndex` on `.bigSum`. -/
theorem isPureIndex_bigSum (v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    (bigSum v bd body).isPureIndex = body.isPureIndex := rfl

end
end RingTerm

/-! ### 3. `Formula` Syntactic Characterizations and Constructor Equations -/

namespace Formula

section
variable {R : Type*}

/-- Syntactic representation of `Formula.imp` as `(¬φ) ∨ ψ`. -/
theorem imp_eq_not_or (φ ψ : Formula R) : φ.imp ψ = φ.not.or ψ := rfl

/-- Syntactic representation of `Formula.iff` as `(φ ⊃ ψ) ∧ (ψ ⊃ φ)`. -/
theorem iff_eq_and_imp (φ ψ : Formula R) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Syntactic representation of `Formula.ltInd` via `IndTerm.ltChar`. -/
theorem ltInd_eq_eqInd (s₁ s₂ : IndTerm) : (ltInd s₁ s₂ : Formula R) =
    .eqInd (.ltChar s₁ s₂) .one :=
  rfl

/-- Syntactic representation of `Formula.verum` as `0 =_ind 0`. -/
theorem verum_eq_eqInd : verum R = .eqInd .zero .zero := rfl

/-- Syntactic representation of `Formula.falsum` as `¬verum`. -/
theorem falsum_eq_not_verum : falsum R = (verum R).not := rfl

/-- Syntactic representation of `Formula.mkForallInd` via `closeInd`. -/
theorem mkForallInd_eq_forallInd (i : ℕ) (φ : Formula R) :
    mkForallInd i φ = .forallInd i (φ.closeInd 0 i) := rfl

/-- Syntactic representation of `Formula.mkExistsInd` via `closeInd`. -/
theorem mkExistsInd_eq_existsInd (i : ℕ) (φ : Formula R) :
    mkExistsInd i φ = .existsInd i (φ.closeInd 0 i) := rfl

/-- Syntactic representation of `Formula.mkForallRing` via `closeRing`. -/
theorem mkForallRing_eq_forallRing (y : ℕ) (φ : Formula R) :
    mkForallRing y φ = .forallRing y (φ.closeRing 0 y) := rfl

/-- Syntactic representation of `Formula.mkExistsRing` via `closeRing`. -/
theorem mkExistsRing_eq_existsRing (y : ℕ) (φ : Formula R) :
    mkExistsRing y φ = .existsRing y (φ.closeRing 0 y) := rfl

/-- Single-variable index substitution `Formula.substInd` expressed via `psubst`. -/
theorem substInd_eq_psubst (φ : Formula R) (i : ℕ) (u : IndTerm) :
    φ.substInd i u = φ.psubst (Function.update IndTerm.fvar i u) RingTerm.fvar := rfl

/-- Single-variable ring substitution `Formula.substRing` expressed via `psubst`. -/
theorem substRing_eq_psubst (φ : Formula R) (y : ℕ) (r : RingTerm R) :
    φ.substRing y r = φ.psubst IndTerm.fvar (Function.update RingTerm.fvar y r) := rfl

/-- Constructor equation for `Formula.isLCAt` on `.eqInd`. -/
theorem isLCAt_eqInd (s₁ s₂ : IndTerm) (di dr : ℕ) :
    (eqInd s₁ s₂ : Formula R).IsLCAt di dr = (s₁.IsLCAt di ∧ s₂.IsLCAt di) := rfl

/-- Constructor equation for `Formula.isLCAt` on `.eqRing`. -/
theorem isLCAt_eqRing (t₁ t₂ : RingTerm R) (di dr : ℕ) :
    (eqRing t₁ t₂).IsLCAt di dr = (t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr) := rfl

/-- Constructor equation for `Formula.isLCAt` on `.not`. -/
theorem isLCAt_not (φ : Formula R) (di dr : ℕ) :
    (Formula.not φ).IsLCAt di dr = φ.IsLCAt di dr := rfl

/-- Constructor equation for `Formula.isLCAt` on `.or`. -/
theorem isLCAt_or (φ ψ : Formula R) (di dr : ℕ) :
    (Formula.or φ ψ).IsLCAt di dr = (φ.IsLCAt di dr ∧ ψ.IsLCAt di dr) := rfl

/-- Constructor equation for `Formula.isLCAt` on `.and`. -/
theorem isLCAt_and (φ ψ : Formula R) (di dr : ℕ) :
    (Formula.and φ ψ).IsLCAt di dr = (φ.IsLCAt di dr ∧ ψ.IsLCAt di dr) := rfl

/-- Constructor equation for `Formula.isLCAt` on `.forallInd`. -/
theorem isLCAt_forallInd (v : ℕ) (b : Formula R) (di dr : ℕ) :
    (forallInd v b).IsLCAt di dr = b.IsLCAt (di + 1) dr := rfl

/-- Constructor equation for `Formula.isLCAt` on `.existsInd`. -/
theorem isLCAt_existsInd (v : ℕ) (b : Formula R) (di dr : ℕ) :
    (existsInd v b).IsLCAt di dr = b.IsLCAt (di + 1) dr := rfl

/-- Constructor equation for `Formula.isLCAt` on `.forallRing`. -/
theorem isLCAt_forallRing (y : ℕ) (b : Formula R) (di dr : ℕ) :
    (forallRing y b).IsLCAt di dr = b.IsLCAt di (dr + 1) := rfl

/-- Constructor equation for `Formula.isLCAt` on `.existsRing`. -/
theorem isLCAt_existsRing (y : ℕ) (b : Formula R) (di dr : ℕ) :
    (existsRing y b).IsLCAt di dr = b.IsLCAt di (dr + 1) := rfl

/-- Constructor equation for `Formula.eqDeg` on `.eqInd`. -/
theorem eqDeg_eqInd (s₁ s₂ : IndTerm) : (eqInd s₁ s₂ : Formula R).eqDeg = 0 := rfl

/-- Constructor equation for `Formula.eqDeg` on `.eqRing`. -/
theorem eqDeg_eqRing (t₁ t₂ : RingTerm R) : (eqRing t₁ t₂).eqDeg = max t₁.mulDeg t₂.mulDeg := rfl

/-- Constructor equation for `Formula.eqDeg` on `.not`. -/
theorem eqDeg_not (φ : Formula R) : (Formula.not φ).eqDeg = 0 := rfl

/-- Constructor equation for `Formula.eqDeg` on `.or`. -/
theorem eqDeg_or (φ ψ : Formula R) : (Formula.or φ ψ).eqDeg = φ.eqDeg + ψ.eqDeg := rfl

/-- Constructor equation for `Formula.eqDeg` on `.and`. -/
theorem eqDeg_and (φ ψ : Formula R) : (Formula.and φ ψ).eqDeg = max φ.eqDeg ψ.eqDeg := rfl

/-- Constructor equation for `Formula.eqDeg` on `.forallInd`. -/
theorem eqDeg_forallInd (v : ℕ) (b : Formula R) : (forallInd v b).eqDeg = b.eqDeg := rfl

/-- Constructor equation for `Formula.eqDeg` on `.existsInd`. -/
theorem eqDeg_existsInd (v : ℕ) (b : Formula R) : (existsInd v b).eqDeg = 0 := rfl

/-- Constructor equation for `Formula.eqDeg` on `.forallRing`. -/
theorem eqDeg_forallRing (y : ℕ) (b : Formula R) : (forallRing y b).eqDeg = b.eqDeg := rfl

/-- Constructor equation for `Formula.eqDeg` on `.existsRing`. -/
theorem eqDeg_existsRing (y : ℕ) (b : Formula R) : (existsRing y b).eqDeg = 0 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.eqInd`. -/
theorem logicalSize_eqInd (s₁ s₂ : IndTerm) : (eqInd s₁ s₂ : Formula R).logicalSize = 0 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.eqRing`. -/
theorem logicalSize_eqRing (t₁ t₂ : RingTerm R) : (eqRing t₁ t₂).logicalSize = 0 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.not`. -/
theorem logicalSize_not (φ : Formula R) : (Formula.not φ).logicalSize = φ.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.or`. -/
theorem logicalSize_or (φ ψ : Formula R) :
    (Formula.or φ ψ).logicalSize = max φ.logicalSize ψ.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.and`. -/
theorem logicalSize_and (φ ψ : Formula R) :
    (Formula.and φ ψ).logicalSize = max φ.logicalSize ψ.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.forallInd`. -/
theorem logicalSize_forallInd (v : ℕ) (b : Formula R) :
    (forallInd v b).logicalSize = b.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.existsInd`. -/
theorem logicalSize_existsInd (v : ℕ) (b : Formula R) :
    (existsInd v b).logicalSize = b.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.forallRing`. -/
theorem logicalSize_forallRing (y : ℕ) (b : Formula R) :
    (forallRing y b).logicalSize = b.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.logicalSize` on `.existsRing`. -/
theorem logicalSize_existsRing (y : ℕ) (b : Formula R) :
    (existsRing y b).logicalSize = b.logicalSize + 1 := rfl

/-- Constructor equation for `Formula.openInd` on `.eqInd`. -/
theorem openInd_eqInd (s₁ s₂ : IndTerm) (k : ℕ) (u : IndTerm) :
    (eqInd s₁ s₂ : Formula R).openInd k u = eqInd (s₁.openInd k u) (s₂.openInd k u) := rfl

/-- Constructor equation for `Formula.openInd` on `.eqRing`. -/
theorem openInd_eqRing (t₁ t₂ : RingTerm R) (k : ℕ) (u : IndTerm) :
    (eqRing t₁ t₂).openInd k u = eqRing (t₁.openInd k u) (t₂.openInd k u) := rfl

/-- Constructor equation for `Formula.openInd` on `.not`. -/
theorem openInd_not (φ : Formula R) (k : ℕ) (u : IndTerm) :
    (Formula.not φ).openInd k u = Formula.not (φ.openInd k u) := rfl

/-- Constructor equation for `Formula.openInd` on `.or`. -/
theorem openInd_or (φ ψ : Formula R) (k : ℕ) (u : IndTerm) :
    (Formula.or φ ψ).openInd k u = Formula.or (φ.openInd k u) (ψ.openInd k u) := rfl

/-- Constructor equation for `Formula.openInd` on `.and`. -/
theorem openInd_and (φ ψ : Formula R) (k : ℕ) (u : IndTerm) :
    (Formula.and φ ψ).openInd k u = Formula.and (φ.openInd k u) (ψ.openInd k u) := rfl

/-- Constructor equation for `Formula.openInd` on `.forallInd`. -/
theorem openInd_forallInd (v : ℕ) (b : Formula R) (k : ℕ) (u : IndTerm) :
    (forallInd v b).openInd k u = forallInd v (b.openInd (k + 1) u) := rfl

/-- Constructor equation for `Formula.openInd` on `.existsInd`. -/
theorem openInd_existsInd (v : ℕ) (b : Formula R) (k : ℕ) (u : IndTerm) :
    (existsInd v b).openInd k u = existsInd v (b.openInd (k + 1) u) := rfl

/-- Constructor equation for `Formula.openInd` on `.forallRing`. -/
theorem openInd_forallRing (y : ℕ) (b : Formula R) (k : ℕ) (u : IndTerm) :
    (forallRing y b).openInd k u = forallRing y (b.openInd k u) := rfl

/-- Constructor equation for `Formula.openInd` on `.existsRing`. -/
theorem openInd_existsRing (y : ℕ) (b : Formula R) (k : ℕ) (u : IndTerm) :
    (existsRing y b).openInd k u = existsRing y (b.openInd k u) := rfl

/-- Constructor equation for `Formula.openRing` on `.eqInd`. -/
theorem openRing_eqInd (s₁ s₂ : IndTerm) (k : ℕ) (r : RingTerm R) :
    (eqInd s₁ s₂ : Formula R).openRing k r = eqInd s₁ s₂ := rfl

/-- Constructor equation for `Formula.openRing` on `.eqRing`. -/
theorem openRing_eqRing (t₁ t₂ : RingTerm R) (k : ℕ) (r : RingTerm R) :
    (eqRing t₁ t₂).openRing k r = eqRing (t₁.openRing k r) (t₂.openRing k r) := rfl

/-- Constructor equation for `Formula.openRing` on `.not`. -/
theorem openRing_not (φ : Formula R) (k : ℕ) (r : RingTerm R) :
    (Formula.not φ).openRing k r = Formula.not (φ.openRing k r) := rfl

/-- Constructor equation for `Formula.openRing` on `.or`. -/
theorem openRing_or (φ ψ : Formula R) (k : ℕ) (r : RingTerm R) :
    (Formula.or φ ψ).openRing k r = Formula.or (φ.openRing k r) (ψ.openRing k r) := rfl

/-- Constructor equation for `Formula.openRing` on `.and`. -/
theorem openRing_and (φ ψ : Formula R) (k : ℕ) (r : RingTerm R) :
    (Formula.and φ ψ).openRing k r = Formula.and (φ.openRing k r) (ψ.openRing k r) := rfl

/-- Constructor equation for `Formula.openRing` on `.forallInd`. -/
theorem openRing_forallInd (v : ℕ) (b : Formula R) (k : ℕ) (r : RingTerm R) :
    (forallInd v b).openRing k r = forallInd v (b.openRing k r) := rfl

/-- Constructor equation for `Formula.openRing` on `.existsInd`. -/
theorem openRing_existsInd (v : ℕ) (b : Formula R) (k : ℕ) (r : RingTerm R) :
    (existsInd v b).openRing k r = existsInd v (b.openRing k r) := rfl

/-- Constructor equation for `Formula.openRing` on `.forallRing`. -/
theorem openRing_forallRing (y : ℕ) (b : Formula R) (k : ℕ) (r : RingTerm R) :
    (forallRing y b).openRing k r = forallRing y (b.openRing (k + 1) r) := rfl

/-- Constructor equation for `Formula.openRing` on `.existsRing`. -/
theorem openRing_existsRing (y : ℕ) (b : Formula R) (k : ℕ) (r : RingTerm R) :
    (existsRing y b).openRing k r = existsRing y (b.openRing (k + 1) r) := rfl

/-- Constructor equation for `Formula.closeInd` on `.eqInd`. -/
theorem closeInd_eqInd (s₁ s₂ : IndTerm) (k i : ℕ) :
    (eqInd s₁ s₂ : Formula R).closeInd k i = eqInd (s₁.closeInd k i) (s₂.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.eqRing`. -/
theorem closeInd_eqRing (t₁ t₂ : RingTerm R) (k i : ℕ) :
    (eqRing t₁ t₂).closeInd k i = eqRing (t₁.closeInd k i) (t₂.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.not`. -/
theorem closeInd_not (φ : Formula R) (k i : ℕ) :
    (Formula.not φ).closeInd k i = Formula.not (φ.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.or`. -/
theorem closeInd_or (φ ψ : Formula R) (k i : ℕ) :
    (Formula.or φ ψ).closeInd k i = Formula.or (φ.closeInd k i) (ψ.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.and`. -/
theorem closeInd_and (φ ψ : Formula R) (k i : ℕ) :
    (Formula.and φ ψ).closeInd k i = Formula.and (φ.closeInd k i) (ψ.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.forallInd`. -/
theorem closeInd_forallInd (v : ℕ) (b : Formula R) (k i : ℕ) :
    (forallInd v b).closeInd k i = forallInd v (b.closeInd (k + 1) i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.existsInd`. -/
theorem closeInd_existsInd (v : ℕ) (b : Formula R) (k i : ℕ) :
    (existsInd v b).closeInd k i = existsInd v (b.closeInd (k + 1) i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.forallRing`. -/
theorem closeInd_forallRing (y : ℕ) (b : Formula R) (k i : ℕ) :
    (forallRing y b).closeInd k i = forallRing y (b.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeInd` on `.existsRing`. -/
theorem closeInd_existsRing (y : ℕ) (b : Formula R) (k i : ℕ) :
    (existsRing y b).closeInd k i = existsRing y (b.closeInd k i) := rfl

/-- Constructor equation for `Formula.closeRing` on `.eqInd`. -/
theorem closeRing_eqInd (s₁ s₂ : IndTerm) (k y : ℕ) :
    (eqInd s₁ s₂ : Formula R).closeRing k y = eqInd s₁ s₂ := rfl

/-- Constructor equation for `Formula.closeRing` on `.eqRing`. -/
theorem closeRing_eqRing (t₁ t₂ : RingTerm R) (k y : ℕ) :
    (eqRing t₁ t₂).closeRing k y = eqRing (t₁.closeRing k y) (t₂.closeRing k y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.not`. -/
theorem closeRing_not (φ : Formula R) (k y : ℕ) :
    (Formula.not φ).closeRing k y = Formula.not (φ.closeRing k y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.or`. -/
theorem closeRing_or (φ ψ : Formula R) (k y : ℕ) :
    (Formula.or φ ψ).closeRing k y = Formula.or (φ.closeRing k y) (ψ.closeRing k y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.and`. -/
theorem closeRing_and (φ ψ : Formula R) (k y : ℕ) :
    (Formula.and φ ψ).closeRing k y = Formula.and (φ.closeRing k y) (ψ.closeRing k y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.forallInd`. -/
theorem closeRing_forallInd (v : ℕ) (b : Formula R) (k y : ℕ) :
    (forallInd v b).closeRing k y = forallInd v (b.closeRing k y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.existsInd`. -/
theorem closeRing_existsInd (v : ℕ) (b : Formula R) (k y : ℕ) :
    (existsInd v b).closeRing k y = existsInd v (b.closeRing k y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.forallRing`. -/
theorem closeRing_forallRing (z : ℕ) (b : Formula R) (k y : ℕ) :
    (forallRing z b).closeRing k y = forallRing z (b.closeRing (k + 1) y) := rfl

/-- Constructor equation for `Formula.closeRing` on `.existsRing`. -/
theorem closeRing_existsRing (z : ℕ) (b : Formula R) (k y : ℕ) :
    (existsRing z b).closeRing k y = existsRing z (b.closeRing (k + 1) y) := rfl

/-- Constructor equation for `Formula.psubst` on `.eqInd`. -/
theorem psubst_eqInd (s₁ s₂ : IndTerm) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (eqInd s₁ s₂ : Formula R).psubst σ_i σ_r = eqInd (s₁.psubst σ_i) (s₂.psubst σ_i) := rfl

/-- Constructor equation for `Formula.psubst` on `.eqRing`. -/
theorem psubst_eqRing (t₁ t₂ : RingTerm R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (eqRing t₁ t₂).psubst σ_i σ_r = eqRing (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.not`. -/
theorem psubst_not (φ : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (Formula.not φ).psubst σ_i σ_r = Formula.not (φ.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.or`. -/
theorem psubst_or (φ ψ : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (Formula.or φ ψ).psubst σ_i σ_r = Formula.or (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.and`. -/
theorem psubst_and (φ ψ : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (Formula.and φ ψ).psubst σ_i σ_r = Formula.and (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.forallInd`. -/
theorem psubst_forallInd (v : ℕ) (b : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (forallInd v b).psubst σ_i σ_r = forallInd v (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.existsInd`. -/
theorem psubst_existsInd (v : ℕ) (b : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (existsInd v b).psubst σ_i σ_r = existsInd v (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.forallRing`. -/
theorem psubst_forallRing (y : ℕ) (b : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (forallRing y b).psubst σ_i σ_r = forallRing y (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.psubst` on `.existsRing`. -/
theorem psubst_existsRing (y : ℕ) (b : Formula R) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) :
    (existsRing y b).psubst σ_i σ_r = existsRing y (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.eqInd`. -/
theorem freeIndVars_eqInd (s₁ s₂ : IndTerm) :
    (eqInd s₁ s₂ : Formula R).freeIndVars = s₁.freeIndVars ∪ s₂.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.eqRing`. -/
theorem freeIndVars_eqRing (t₁ t₂ : RingTerm R) :
    (eqRing t₁ t₂).freeIndVars = t₁.freeIndVars ∪ t₂.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.not`. -/
theorem freeIndVars_not (φ : Formula R) : (Formula.not φ).freeIndVars = φ.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.or`. -/
theorem freeIndVars_or (φ ψ : Formula R) :
    (Formula.or φ ψ).freeIndVars = φ.freeIndVars ∪ ψ.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.and`. -/
theorem freeIndVars_and (φ ψ : Formula R) :
    (Formula.and φ ψ).freeIndVars = φ.freeIndVars ∪ ψ.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.forallInd`. -/
theorem freeIndVars_forallInd (v : ℕ) (b : Formula R) :
    (forallInd v b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.existsInd`. -/
theorem freeIndVars_existsInd (v : ℕ) (b : Formula R) :
    (existsInd v b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.forallRing`. -/
theorem freeIndVars_forallRing (y : ℕ) (b : Formula R) :
    (forallRing y b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `Formula.freeIndVars` on `.existsRing`. -/
theorem freeIndVars_existsRing (y : ℕ) (b : Formula R) :
    (existsRing y b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.eqInd`. -/
theorem freeRingVars_eqInd (s₁ s₂ : IndTerm) : (eqInd s₁ s₂ : Formula R).freeRingVars = ∅ := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.eqRing`. -/
theorem freeRingVars_eqRing (t₁ t₂ : RingTerm R) :
    (eqRing t₁ t₂).freeRingVars = t₁.freeRingVars ∪ t₂.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.not`. -/
theorem freeRingVars_not (φ : Formula R) : (Formula.not φ).freeRingVars = φ.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.or`. -/
theorem freeRingVars_or (φ ψ : Formula R) :
    (Formula.or φ ψ).freeRingVars = φ.freeRingVars ∪ ψ.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.and`. -/
theorem freeRingVars_and (φ ψ : Formula R) :
    (Formula.and φ ψ).freeRingVars = φ.freeRingVars ∪ ψ.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.forallInd`. -/
theorem freeRingVars_forallInd (v : ℕ) (b : Formula R) :
    (forallInd v b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.existsInd`. -/
theorem freeRingVars_existsInd (v : ℕ) (b : Formula R) :
    (existsInd v b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.forallRing`. -/
theorem freeRingVars_forallRing (y : ℕ) (b : Formula R) :
    (forallRing y b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `Formula.freeRingVars` on `.existsRing`. -/
theorem freeRingVars_existsRing (y : ℕ) (b : Formula R) :
    (existsRing y b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.eqInd`. -/
theorem isPureIndex_eqInd (s₁ s₂ : IndTerm) : (eqInd s₁ s₂ : Formula R).isPureIndex = true := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.eqRing`. -/
theorem isPureIndex_eqRing (t₁ t₂ : RingTerm R) :
    (eqRing t₁ t₂).isPureIndex = (t₁.isPureIndex && t₂.isPureIndex) := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.not`. -/
theorem isPureIndex_not (φ : Formula R) : (Formula.not φ).isPureIndex = φ.isPureIndex := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.or`. -/
theorem isPureIndex_or (φ ψ : Formula R) :
    (Formula.or φ ψ).isPureIndex = (φ.isPureIndex && ψ.isPureIndex) := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.and`. -/
theorem isPureIndex_and (φ ψ : Formula R) :
    (Formula.and φ ψ).isPureIndex = (φ.isPureIndex && ψ.isPureIndex) := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.forallInd`. -/
theorem isPureIndex_forallInd (v : ℕ) (b : Formula R) :
    (forallInd v b).isPureIndex = b.isPureIndex := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.existsInd`. -/
theorem isPureIndex_existsInd (v : ℕ) (b : Formula R) :
    (existsInd v b).isPureIndex = b.isPureIndex := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.forallRing`. -/
theorem isPureIndex_forallRing (y : ℕ) (b : Formula R) : (forallRing y b).isPureIndex = false := rfl

/-- Constructor equation for `Formula.isPureIndex` on `.existsRing`. -/
theorem isPureIndex_existsRing (y : ℕ) (b : Formula R) : (existsRing y b).isPureIndex = false := rfl

end
end Formula

end Papers.arxiv_2105_07531
