module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09340.Defs
public import PaperLib.LinearAlgebra.Eigenspace.Transport
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Dynamics of the Moduli Maps $F_{k,m}$

This module formalizes Section 3 of Van Tu Le, *Fixed points of Koch's maps*
(`arXiv:2110.09340v1`), under standard Lean axioms:

1. **Holomorphic conjugacy between $G_{k,m}$ and $F_{k,m}$** (Section 3.1, Lemma 3.1):
   when $k = 0$, $i_{0,m} \circ F_{0,m} \circ i_{0,m}^{-1} = G_{0,m}$ directly; when $k \ge 1$,
   the linear isomorphism $\tau \colon \mathbb{C}^{k+m-1} \xrightarrow{\sim} \mathbb{C}^{k+m-1}$
   satisfies $\widetilde{F}_{k,m} \circ \tau = \tau \circ G_{k,m}$. Hence
   `kochConjEquiv = i_{k,m}^{-1} \circ \tau` holomorphically conjugates $G_{k,m}$ to $F_{k,m}$ for
   all $(k, m) \in \mathbb{N} \times \mathbb{N}^*$, preserving fixed points, periodic orbits,
   critical sets, post-critical sets, and orbit/fixed-point derivative eigenvalues.
2. **Comparison of $F_{k,m}$ via the partial order $\preceq$** (Section 3.2, Definition 3.2 and
   Proposition 3.3): motivating non-agreement example on
   $\mathcal{M}_{2,1} \cap \mathcal{M}_{3,1}$, partial order `KochPairLE` / strict order
   `KochPairLT` on $\mathbb{N} \times \mathbb{N}^*$, equivalence
   $(k', m') \preceq (k, m) \iff \mathcal{M}_{k',m'} \subseteq \mathcal{M}_{k,m}$, and
   restriction compatibility $F_{k,m}|_{\mathcal{M}_{k',m'}} = F_{k',m'}$.
3. **Critical and post-critical sets of $F_{k,m}$** (Section 3.3, Lemma 3.4, Definition 3.5, and
   Proposition 3.6): Fréchet derivative formula for $F_{k,m}$, characterization of $C(F_{k,m})$,
   and equality $PC(F_{k,m}) = \Delta_{k,m}$.
-/

public section

namespace Papers.arxiv_2110_09340

open Set Function
open scoped ContDiff

/-! ### Section 3.1: Holomorphic conjugacy of $F_{k,m}$ and $G_{k,m}$ -/

section Conjugacy

private lemma tupleAtZero_add {N : ℕ} (x y : Fin N → ℂ) (idx : ℕ) :
    tupleAtZero (x + y) idx = tupleAtZero x idx + tupleAtZero y idx := by
  simp only [tupleAtZero_def]; split_ifs <;> simp

private lemma tupleAtZero_smul {N : ℕ} (c : ℂ) (x : Fin N → ℂ) (idx : ℕ) :
    tupleAtZero (c • x) idx = c * tupleAtZero x idx := by
  simp only [tupleAtZero_def]; split_ifs <;> simp

private lemma kochShiftTerm_add (β : ℂ) (k : ℕ) (m : ℕ+)
    (x y : Fin (k + (m : ℕ) - 1) → ℂ) :
    kochShiftTerm β k m (x + y) = kochShiftTerm β k m x + kochShiftTerm β k m y := by
  simp only [kochShiftTerm_def, tupleAtZero_add]
  split_ifs <;> ring

private lemma kochShiftTerm_smul (β : ℂ) (k : ℕ) (m : ℕ+) (c : ℂ)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) :
    kochShiftTerm β k m (c • x) = c * kochShiftTerm β k m x := by
  simp only [kochShiftTerm_def, tupleAtZero_smul]
  split_ifs <;> ring

/-- Coordinate linear automorphism conjugating $G_{k,m}$ to
$i_{k,m} \circ F_{k,m} \circ i_{k,m}^{-1}$: the identity when $k = 0$, and
$x \mapsto (x_{r} + \tau_1(x))_{0 \le r < k+m-1}$ when $k \ge 1$. -/
noncomputable def tauEquiv (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    (Fin (k + (m : ℕ) - 1) → ℂ) ≃ₗ[ℂ] (Fin (k + (m : ℕ) - 1) → ℂ) where
  toFun x r :=
    if k = 0 then x r else tupleAtZero x r.1 + kochShiftTerm β k m x
  map_add' x y := by
    ext r; simp only [Pi.add_apply, tupleAtZero_add, kochShiftTerm_add]
    split_ifs <;> ring
  map_smul' c x := by
    ext r; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, tupleAtZero_smul,
      kochShiftTerm_smul]
    split_ifs <;> ring
  invFun y j :=
    if k = 0 then y j
    else if hj : j.1 + 1 < k + (m : ℕ) - 1 then
      y ⟨j.1 + 1, hj⟩ - y ⟨0, Nat.zero_lt_of_lt j.2⟩
    else
      β⁻¹ * tupleAtZero y k - y ⟨0, Nat.zero_lt_of_lt j.2⟩
  left_inv x := by
    ext j
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      split_ifs with hj
      · simp
      · have hj_eq : j.1 + 1 = k + (m : ℕ) - 1 := by have := j.2; omega
        have hk_le : k ≤ k + (m : ℕ) - 1 := by have := m.pos; omega
        have hyk : tupleAtZero (fun r : Fin (k + (m : ℕ) - 1) ↦
              tupleAtZero x r.1 + kochShiftTerm β k m x) k =
            tupleAtZero x (k - 1) + kochShiftTerm β k m x := by
          rw [tupleAtZero_of_bounds _ (by omega) hk_le]
        have hxlast : tupleAtZero x (k + (m : ℕ) - 1) = x j := by
          rw [tupleAtZero_of_bounds x (by have := j.2; omega) le_rfl]
          congr 1; ext; change k + (m : ℕ) - 1 - 1 = j.1; omega
        rw [hyk, tupleAtZero_zero, zero_add, kochShiftTerm_of_ne_zero β hk, hxlast]
        have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
        field_simp
        ring
  right_inv y := by
    ext r
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hNpos : 0 < k + (m : ℕ) - 1 := Nat.zero_lt_of_lt r.2
      let x : Fin (k + (m : ℕ) - 1) → ℂ := fun j ↦
        if hj : j.1 + 1 < k + (m : ℕ) - 1 then y ⟨j.1 + 1, hj⟩ - y ⟨0, hNpos⟩
        else β⁻¹ * tupleAtZero y k - y ⟨0, hNpos⟩
      change tupleAtZero x r.1 + kochShiftTerm β k m x = y r
      have hx_last : tupleAtZero x (k + (m : ℕ) - 1) =
          β⁻¹ * tupleAtZero y k - y ⟨0, hNpos⟩ := by
        rw [tupleAtZero_of_bounds x (by omega) le_rfl]
        have hnot : ¬ (k + (m : ℕ) - 1 - 1 + 1 < k + (m : ℕ) - 1) := by omega
        simp [x, hnot]
      have hx_km1 : tupleAtZero x (k - 1) = tupleAtZero y k - y ⟨0, hNpos⟩ := by
        by_cases hk1 : k = 1
        · subst hk1
          rw [show (1 - 1 : ℕ) = 0 from rfl, tupleAtZero_zero,
            tupleAtZero_of_bounds y le_rfl (by omega), sub_self]
        · have hlt : k - 1 - 1 + 1 < k + (m : ℕ) - 1 := by have := m.pos; omega
          rw [tupleAtZero_of_bounds x (by omega) (by have := m.pos; omega)]
          simp only [x, hlt, ↓reduceDIte]
          rw [tupleAtZero_of_bounds y (by omega) (by have := m.pos; omega)]
          congr 2; ext; change k - 1 - 1 + 1 = k - 1; omega
      have hshift : kochShiftTerm β k m x = y ⟨0, hNpos⟩ := by
        rw [kochShiftTerm_of_ne_zero β hk, hx_last, hx_km1]
        have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
        field_simp
        ring
      rw [hshift]
      by_cases hr0 : r.1 = 0
      · rw [hr0, tupleAtZero_zero, zero_add]
        exact congrArg y (Fin.ext hr0.symm)
      · have hlt : r.1 - 1 + 1 < k + (m : ℕ) - 1 := by have := r.2; omega
        rw [tupleAtZero_of_bounds x (by omega) (by have := r.2; omega)]
        simp only [x, hlt, ↓reduceDIte]
        have hfin : (⟨r.1 - 1 + 1, hlt⟩ : Fin (k + (m : ℕ) - 1)) = r :=
          Fin.ext (show r.1 - 1 + 1 = r.1 by omega)
        rw [hfin, sub_add_cancel]

lemma tauEquiv_apply (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) (r : Fin (k + (m : ℕ) - 1)) :
    tauEquiv β hβ0 hβ1 k m x r =
      if k = 0 then x r else tupleAtZero x r.1 + kochShiftTerm β k m x := by rfl

/-- Continuous linear conjugacy $\Phi_{k,m} = i_{k,m}^{-1} \circ \tau \colon
\mathbb{C}^{k+m-1} \simeq_L \mathcal{M}_{k,m}$ intertwining $G_{k,m}$ with $F_{k,m}$. -/
noncomputable def kochConjEquiv (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    (Fin (k + (m : ℕ) - 1) → ℂ) ≃L[ℂ] ↥(moduliSubspace β k m) :=
  (tauEquiv β hβ0 hβ1 k m).toContinuousLinearEquiv.trans (moduliCoordCLE β hβ0 k m).symm

lemma kochConjEquiv_def (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    kochConjEquiv β hβ0 hβ1 k m =
      (tauEquiv β hβ0 hβ1 k m).toContinuousLinearEquiv.trans
        (moduliCoordCLE β hβ0 k m).symm := by rfl

@[simp] lemma moduliCoordCLE_kochConjEquiv (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (x : Fin (k + (m : ℕ) - 1) → ℂ) :
    moduliCoordCLE β hβ0 k m (kochConjEquiv β hβ0 hβ1 k m x) =
      tauEquiv β hβ0 hβ1 k m x := by
  simp [kochConjEquiv_def]

theorem contDiff_kochConjEquiv (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    ContDiff ℂ ⊤ (kochConjEquiv β hβ0 hβ1 k m) :=
  (kochConjEquiv β hβ0 hβ1 k m).contDiff

theorem contDiff_kochConjEquiv_symm (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    ContDiff ℂ ⊤ (kochConjEquiv β hβ0 hβ1 k m).symm :=
  (kochConjEquiv β hβ0 hβ1 k m).symm.contDiff

theorem differentiable_kochConjEquiv (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    Differentiable ℂ (kochConjEquiv β hβ0 hβ1 k m) :=
  (kochConjEquiv β hβ0 hβ1 k m).differentiable

theorem differentiable_kochConjEquiv_symm (β : ℂ) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    Differentiable ℂ (kochConjEquiv β hβ0 hβ1 k m).symm :=
  (kochConjEquiv β hβ0 hβ1 k m).symm.differentiable

private lemma tupleAtZero_pow {N : ℕ} {d : ℕ} (hd : 1 ≤ d) (y : Fin N → ℂ) (idx : ℕ) :
    tupleAtZero (fun r ↦ y r ^ d) idx = tupleAtZero y idx ^ d := by
  simp only [tupleAtZero_def]
  split_ifs
  · rfl
  · exact (zero_pow (by omega : d ≠ 0)).symm

/-- Holomorphic conjugacy $\Phi_{k,m} \circ G_{k,m} = F_{k,m} \circ \Phi_{k,m}$ for all
$(k, m) \in \mathbb{N} \times \mathbb{N}^*$. -/
theorem semiconj_kochConjEquiv (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) :
    Function.Semiconj (kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m)
      (kochMapG d β k m) (moduliMap d β hd hβd hβ1 k m) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let e := moduliCoordCLE β hβ0 k m
  let τ := tauEquiv β hβ0 hβ1 k m
  intro x
  apply e.injective
  rw [moduliCoordCLE_kochConjEquiv]
  ext r
  let Y := kochConjEquiv β hβ0 hβ1 k m x
  have hY : moduliCoordEquiv β hβ0 k m Y = τ x := by
    ext j
    simpa [Y] using congrFun (moduliCoordCLE_kochConjEquiv β hβ0 hβ1 k m x) j
  have hcoord : ∀ {idx : ℕ}, idx ≤ k + (m : ℕ) - 1 →
      seqAtZero (Y : ℕ+ → ℂ) idx = tupleAtZero (τ x) idx := fun {idx} hidx ↦ by
    rw [← tupleAtZero_moduliCoordEquiv β hβ0 k m Y hidx, hY]
  change τ (kochMapG d β k m x) r = e (moduliMap d β hd hβd hβ1 k m Y) r
  rw [moduliCoordCLE_apply, coe_moduliMap_apply,
    kochSeqMap_apply_eq_add_one (by omega : 1 ≤ d) β k m Y ⟨r.1 + 1, Nat.succ_pos r.1⟩,
    kochSeqMap_apply_one (by omega : 1 ≤ d)]
  change τ (kochMapG d β k m x) r = seqAtZero (Y : ℕ+ → ℂ) r.1 ^ d + _
  rw [hcoord (by have := r.2; omega)]
  by_cases hk : k = 0
  · subst hk
    dsimp only [τ]
    rw [hcoord (by omega)]
    simp only [tauEquiv_apply, ↓reduceIte, kochMapG_apply_eq_tupleAtZero (by omega : 1 ≤ d)]
    have hτ_id : tauEquiv β hβ0 hβ1 0 m x = x := by ext j; simp [tauEquiv_apply]
    rw [hτ_id]
    ring
  · dsimp only [τ]
    simp only [hk, ↓reduceIte, tauEquiv_apply]
    have hpowG : kochMapG d β k m x = fun j ↦ τ x j ^ d := by
      ext j
      rw [kochMapG_apply_eq_tupleAtZero (by omega : 1 ≤ d),
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      simp [τ, tauEquiv_apply, hk]
    rw [hpowG, tupleAtZero_pow (by omega : 1 ≤ d), kochShiftTerm_of_ne_zero β hk,
      tupleAtZero_pow (by omega : 1 ≤ d), tupleAtZero_pow (by omega : 1 ≤ d),
      hcoord le_rfl, hcoord (by have := m.pos; omega)]

/-- Holomorphic conjugacy between $G_{k,m}$ and $F_{k,m}$ (Lemma 3.1; holds for all
$(k, m) \in \mathbb{N} \times \mathbb{N}^*$, in particular when $k + m - 1 \ge 2$). -/
theorem exists_holomorphicConj_kochMapG_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    ∃ Φ : (Fin (k + (m : ℕ) - 1) → ℂ) ≃L[ℂ] ↥(moduliSubspace β k m),
      ContDiff ℂ ⊤ Φ ∧ ContDiff ℂ ⊤ Φ.symm ∧
        Function.Semiconj Φ (kochMapG d β k m) (moduliMap d β hd hβd hβ1 k m) :=
  let hβ0 := rootOfUnity_ne_zero (by omega) hβd
  ⟨kochConjEquiv β hβ0 hβ1 k m, contDiff_kochConjEquiv β hβ0 hβ1 k m,
    contDiff_kochConjEquiv_symm β hβ0 hβ1 k m, semiconj_kochConjEquiv d β hd hβd hβ1 k m⟩

private lemma differentiable_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → E} (hf : Differentiable ℂ f) (p : ℕ) : Differentiable ℂ (f^[p]) := by
  induction p with
  | zero => exact differentiable_id
  | succ p ih =>
    have heq : f^[p + 1] = f ∘ f^[p] := funext fun x ↦ iterate_succ_apply' f p x
    rw [heq]
    exact hf.comp ih

private lemma fderiv_conj_of_semiconj {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Φ : E₁ ≃L[ℂ] E₂) {g : E₁ → E₁} {f : E₂ → E₂} (hsemi : Function.Semiconj Φ g f)
    {x : E₁} (hg : DifferentiableAt ℂ g x) (hf : DifferentiableAt ℂ f (Φ x)) :
    (fderiv ℂ f (Φ x)).comp (Φ : E₁ →L[ℂ] E₂) =
      (Φ : E₁ →L[ℂ] E₂).comp (fderiv ℂ g x) := by
  have h1 : HasFDerivAt (f ∘ Φ) ((fderiv ℂ f (Φ x)).comp (Φ : E₁ →L[ℂ] E₂)) x :=
    hf.hasFDerivAt.comp x Φ.hasFDerivAt
  have h2 : HasFDerivAt (Φ ∘ g) ((Φ : E₁ →L[ℂ] E₂).comp (fderiv ℂ g x)) x :=
    Φ.hasFDerivAt.comp x hg.hasFDerivAt
  have heq : f ∘ Φ = Φ ∘ g := funext fun y ↦ (hsemi y).symm
  exact h1.unique (heq ▸ h2)

private lemma fderiv_toLinearMap_eq_conj {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Φ : E₁ ≃L[ℂ] E₂) {g : E₁ → E₁} {f : E₂ → E₂} (hsemi : Function.Semiconj Φ g f)
    {x : E₁} (hg : DifferentiableAt ℂ g x) (hf : DifferentiableAt ℂ f (Φ x)) :
    (fderiv ℂ f (Φ x)).toLinearMap =
      Φ.toLinearEquiv.conj ((fderiv ℂ g x).toLinearMap) := by
  have hcomp := fderiv_conj_of_semiconj Φ hsemi hg hf
  ext w
  have hw := congrArg (fun L : E₁ →L[ℂ] E₂ ↦ L (Φ.symm w)) hcomp
  simpa [LinearEquiv.conj_apply] using hw

@[simp] theorem isFixedPt_moduliMap_kochConjEquiv_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (x : Fin (k + (m : ℕ) - 1) → ℂ) :
    IsFixedPt (moduliMap d β hd hβd hβ1 k m)
        (kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m x) ↔
      IsFixedPt (kochMapG d β k m) x := by
  let Φ := kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m
  rw [IsFixedPt, IsFixedPt, ← semiconj_kochConjEquiv d β hd hβd hβ1 k m x]
  exact Φ.injective.eq_iff

@[simp] theorem isPeriodicPt_moduliMap_kochConjEquiv_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (n : ℕ)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) :
    IsPeriodicPt (moduliMap d β hd hβd hβ1 k m) n
        (kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m x) ↔
      IsPeriodicPt (kochMapG d β k m) n x := by
  let Φ := kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt,
    ← (semiconj_kochConjEquiv d β hd hβd hβ1 k m).iterate_right n x]
  exact Φ.injective.eq_iff

theorem image_kochConjEquiv_criticalSet (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m ''
        criticalSet (kochMapG d β k m) =
      criticalSet (moduliMap d β hd hβd hβ1 k m) := by
  let Φ := kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m
  change Φ '' criticalSet (kochMapG d β k m) = criticalSet (moduliMap d β hd hβd hβ1 k m)
  ext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  simp only [Set.mem_image, Φ.injective.eq_iff, exists_eq_right, mem_criticalSet_iff]
  have hcomp := fderiv_conj_of_semiconj Φ (semiconj_kochConjEquiv d β hd hβd hβ1 k m)
    (differentiable_kochMapG d β k m x) (differentiable_moduliMap d β hd hβd hβ1 k m (Φ x))
  have hbij : Function.Bijective (fderiv ℂ (kochMapG d β k m) x) ↔
      Function.Bijective (fderiv ℂ (moduliMap d β hd hβd hβ1 k m) (Φ x)) := by
    rw [← Φ.bijective.of_comp_iff' (fderiv ℂ (kochMapG d β k m) x),
      ← Φ.bijective.of_comp_iff (fderiv ℂ (moduliMap d β hd hβd hβ1 k m) (Φ x))]
    exact iff_of_eq (congrArg Function.Bijective
      (funext fun v ↦ (congrArg (fun L : _ →L[ℂ] _ ↦ L v) hcomp).symm))
  exact not_congr hbij

theorem image_kochConjEquiv_postCriticalSet (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m ''
        postCriticalSet (kochMapG d β k m) =
      postCriticalSet (moduliMap d β hd hβd hβ1 k m) := by
  let Φ := kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m
  have hsemi := semiconj_kochConjEquiv d β hd hβd hβ1 k m
  change Φ '' postCriticalSet (kochMapG d β k m) = postCriticalSet (moduliMap d β hd hβd hβ1 k m)
  ext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  simp only [Set.mem_image, Φ.injective.eq_iff, exists_eq_right, mem_postCriticalSet_iff]
  constructor
  · rintro ⟨j, hj, z, hz, hzx⟩
    refine ⟨j, hj, Φ z, ?_, ?_⟩
    · rw [← image_kochConjEquiv_criticalSet d β hd hβd hβ1 k m]
      exact ⟨z, hz, rfl⟩
    · rw [← hsemi.iterate_right j z, hzx]
  · rintro ⟨j, hj, w, hw, hwj⟩
    rw [← image_kochConjEquiv_criticalSet d β hd hβd hβ1 k m] at hw
    rcases hw with ⟨z, hz, hzw⟩
    refine ⟨j, hj, z, hz, Φ.injective ?_⟩
    rw [hsemi.iterate_right j z, hzw, hwj]

theorem hasOrbitEigenvalue_moduliMap_kochConjEquiv_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (p : ℕ)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) (μ : ℂ) :
    HasOrbitEigenvalue (moduliMap d β hd hβd hβ1 k m) p
        (kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m x) μ ↔
      HasOrbitEigenvalue (kochMapG d β k m) p x μ := by
  let Φ := kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m
  have hsemi := (semiconj_kochConjEquiv d β hd hβd hβ1 k m).iterate_right p
  have hg : DifferentiableAt ℂ ((kochMapG d β k m)^[p]) x :=
    differentiable_iterate (differentiable_kochMapG d β k m) p x
  have hf : DifferentiableAt ℂ ((moduliMap d β hd hβd hβ1 k m)^[p]) (Φ x) :=
    differentiable_iterate (differentiable_moduliMap d β hd hβd hβ1 k m) p (Φ x)
  rw [hasOrbitEigenvalue_iff, hasOrbitEigenvalue_iff,
    isPeriodicPt_moduliMap_kochConjEquiv_iff,
    fderiv_toLinearMap_eq_conj Φ hsemi hg hf, Module.End.hasEigenvalue_conj_iff]

theorem hasFixedPtEigenvalue_moduliMap_kochConjEquiv_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) (μ : ℂ) :
    HasFixedPtEigenvalue (moduliMap d β hd hβd hβ1 k m)
        (kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m x) μ ↔
      HasFixedPtEigenvalue (kochMapG d β k m) x μ := by
  rw [← hasOrbitEigenvalue_one_iff, ← hasOrbitEigenvalue_one_iff,
    hasOrbitEigenvalue_moduliMap_kochConjEquiv_iff]

end Conjugacy

/-! ### Section 3.2: Motivating example and partial order $\preceq$ -/

section PartialOrder

/-- Motivating sequence $\mathbf{x} = (2, 0, 0, \dots)$ in
$\mathcal{M}_{2,1} \cap \mathcal{M}_{3,1}$ showing that $F_{2,1}$ and $F_{3,1}$ need not agree on
$\mathcal{M}_{2,1} \cap \mathcal{M}_{3,1}$. -/
def kochDisagreementSeq : ℕ+ → ℂ := fun i ↦ if (i : ℕ) = 1 then 2 else 0

theorem kochDisagreementSeq_mem_inter :
    kochDisagreementSeq ∈ moduliSubspace (-1) 2 1 ∧
      kochDisagreementSeq ∈ moduliSubspace (-1) 3 1 := by
  constructor <;>
  · rw [mem_moduliSubspace_iff, mem_preperSubspace_iff, mem_hyperSubspace_iff]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp [kochDisagreementSeq, PNat.add_coe, show (i : ℕ) ≠ 1 by omega]
    · simp [kochDisagreementSeq, seqAtZero_def]

theorem powerShift_kochDisagreementSeq :
    powerShift 2 kochDisagreementSeq =
      fun i : ℕ+ ↦ if (i : ℕ) = 2 then (4 : ℂ) else 0 := by
  ext i
  by_cases hi1 : (i : ℕ) = 1
  · rw [show i = 1 from Subtype.ext hi1]; simp [powerShift_apply_one]
  · have hi2 : 2 ≤ (i : ℕ) := by have := i.pos; omega
    rw [powerShift_apply_of_two_le 2 kochDisagreementSeq hi2]
    by_cases h2 : (i : ℕ) = 2
    · rw [h2]; simp [kochDisagreementSeq, seqAtZero_def]; norm_num
    · simp [h2, kochDisagreementSeq, seqAtZero_def, show (i : ℕ) - 1 ≠ 1 by omega]

theorem kochSeqMap_two_one_kochDisagreementSeq :
    kochSeqMap 2 (-1) 2 1 kochDisagreementSeq =
      fun i : ℕ+ ↦ if (i : ℕ) = 2 then (2 : ℂ) else -2 := by
  have h1 : kochSeqMap 2 (-1) 2 1 kochDisagreementSeq 1 = -2 := by
    rw [kochSeqMap_apply_one (by omega : 1 ≤ 2)]
    simp [kochDisagreementSeq, seqAtZero_def]; norm_num
  ext i
  rw [kochSeqMap_apply_eq_add_one (by omega : 1 ≤ 2), h1]
  by_cases h2 : (i : ℕ) = 2
  · rw [h2]; simp [kochDisagreementSeq, seqAtZero_def]; norm_num
  · by_cases hi1 : (i : ℕ) = 1
    · simp [hi1]
    · simp [h2, kochDisagreementSeq, seqAtZero_def, show (i : ℕ) - 1 ≠ 1 by omega]

theorem kochSeqMap_three_one_kochDisagreementSeq :
    kochSeqMap 2 (-1) 3 1 kochDisagreementSeq =
      fun i : ℕ+ ↦ if (i : ℕ) = 2 then (4 : ℂ) else 0 := by
  have h1 : kochSeqMap 2 (-1) 3 1 kochDisagreementSeq 1 = 0 := by
    rw [kochSeqMap_apply_one (by omega : 1 ≤ 2)]
    simp [kochDisagreementSeq, seqAtZero_def]
  ext i
  rw [kochSeqMap_apply_eq_add_one (by omega : 1 ≤ 2), h1, add_zero]
  by_cases h2 : (i : ℕ) = 2
  · rw [h2]; simp [kochDisagreementSeq, seqAtZero_def]; norm_num
  · by_cases hi1 : (i : ℕ) = 1
    · simp [hi1]
    · simp [h2, kochDisagreementSeq, seqAtZero_def, show (i : ℕ) - 1 ≠ 1 by omega]

theorem kochSeqMap_two_one_ne_three_one_on_inter :
    kochSeqMap 2 (-1) 2 1 kochDisagreementSeq ≠
      kochSeqMap 2 (-1) 3 1 kochDisagreementSeq := by
  intro h
  have h1 := congrFun h 1
  rw [kochSeqMap_two_one_kochDisagreementSeq, kochSeqMap_three_one_kochDisagreementSeq] at h1
  norm_num at h1

/-- Partial order $(k', m') \preceq (k, m)$ on $\mathbb{N} \times \mathbb{N}^*$: $m' \mid m$ and
either $k' = k$ or ($k' = 0$ and $m' \mid k$). -/
def KochPairLE (p q : ℕ × ℕ+) : Prop :=
  (p.2 : ℕ) ∣ (q.2 : ℕ) ∧ (p.1 = q.1 ∨ (p.1 = 0 ∧ (p.2 : ℕ) ∣ q.1))

lemma kochPairLE_def (p q : ℕ × ℕ+) :
    KochPairLE p q =
      ((p.2 : ℕ) ∣ (q.2 : ℕ) ∧ (p.1 = q.1 ∨ (p.1 = 0 ∧ (p.2 : ℕ) ∣ q.1))) := by rfl

@[simp] lemma kochPairLE_iff {p q : ℕ × ℕ+} :
    KochPairLE p q ↔
      (p.2 : ℕ) ∣ (q.2 : ℕ) ∧ (p.1 = q.1 ∨ (p.1 = 0 ∧ (p.2 : ℕ) ∣ q.1)) := by rfl

/-- Strict partial order $(k', m') \prec (k, m)$ on $\mathbb{N} \times \mathbb{N}^*$. -/
def KochPairLT (p q : ℕ × ℕ+) : Prop :=
  KochPairLE p q ∧ p ≠ q

lemma kochPairLT_def (p q : ℕ × ℕ+) :
    KochPairLT p q = (KochPairLE p q ∧ p ≠ q) := by rfl

@[simp] lemma kochPairLT_iff {p q : ℕ × ℕ+} :
    KochPairLT p q ↔ KochPairLE p q ∧ p ≠ q := by rfl

theorem KochPairLE.refl (p : ℕ × ℕ+) : KochPairLE p p :=
  ⟨dvd_rfl, Or.inl rfl⟩

theorem KochPairLE.trans {p q r : ℕ × ℕ+} (hpq : KochPairLE p q) (hqr : KochPairLE q r) :
    KochPairLE p r := by
  refine ⟨dvd_trans hpq.1 hqr.1, ?_⟩
  rcases hpq.2 with h1 | ⟨hp0, hpd⟩ <;> rcases hqr.2 with h2 | ⟨hq0, hqd⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inr ⟨h1.trans hq0, dvd_trans hpq.1 hqd⟩
  · exact Or.inr ⟨hp0, h2 ▸ hpd⟩
  · exact Or.inr ⟨hp0, dvd_trans hpq.1 hqd⟩

theorem KochPairLE.antisymm {p q : ℕ × ℕ+} (hpq : KochPairLE p q) (hqp : KochPairLE q p) :
    p = q := by
  ext
  · rcases hpq.2 with h | ⟨hp0, _⟩
    · exact h
    · rcases hqp.2 with h | ⟨hq0, _⟩
      · exact h.symm
      · exact hp0.trans hq0.symm
  · exact Subtype.ext (Nat.dvd_antisymm hpq.1 hqp.1)

lemma KochPairLE.fst_le {p q : ℕ × ℕ+} (h : KochPairLE p q) : p.1 ≤ q.1 := by
  rcases h.2 with h1 | ⟨hp0, _⟩ <;> omega

lemma KochPairLE.snd_le {p q : ℕ × ℕ+} (h : KochPairLE p q) : (p.2 : ℕ) ≤ (q.2 : ℕ) :=
  Nat.le_of_dvd q.2.pos h.1

private lemma seqAtZero_mul_eq_zero_of_moduliSubspace_zero {β : ℂ} (hβ0 : β ≠ 0) {m' : ℕ+}
    {x : ℕ+ → ℂ} (hx : x ∈ moduliSubspace β 0 m') (q : ℕ) :
    seqAtZero x (q * (m' : ℕ)) = 0 := by
  rcases mem_moduliSubspace_iff.mp hx with ⟨hxP, hxH⟩
  rw [mem_hyperSubspace_iff] at hxH
  simp only [zero_add, seqAtZero_zero, sub_zero, mul_eq_zero] at hxH
  have hxm : seqAtZero x (m' : ℕ) = 0 := hxH.resolve_left hβ0
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hqeq : q * (m' : ℕ) = (m' : ℕ) + (q - 1) * (m' : ℕ) := by
      rcases Nat.exists_eq_succ_of_ne_zero hq with ⟨n, rfl⟩
      simp [Nat.succ_mul]; ring
    rw [hqeq, seqAtZero_add_mul_of_mem_preperSubspace hxP (by have := m'.pos; omega), hxm]

/-- Subspace inclusion characterization of the partial order:
$(k', m') \preceq (k, m) \iff \mathcal{M}_{k',m'} \le \mathcal{M}_{k,m}$. -/
theorem kochPairLE_iff_moduliSubspace_le {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k' : ℕ) (m' : ℕ+) (k : ℕ) (m : ℕ+) :
    KochPairLE (k', m') (k, m) ↔ moduliSubspace β k' m' ≤ moduliSubspace β k m := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  constructor
  · intro hle x hx
    rw [kochPairLE_iff] at hle; dsimp only at hle
    rcases hle with ⟨⟨t, ht⟩, hk_cases⟩
    rcases mem_moduliSubspace_iff.mp hx with ⟨hxP, hxH⟩
    have hkk' : k' ≤ k := by rcases hk_cases with rfl | ⟨rfl, _⟩ <;> omega
    have ht_comm : (m : ℕ) = t * (m' : ℕ) := by rw [ht, mul_comm]
    refine mem_moduliSubspace_iff.mpr ⟨mem_preperSubspace_iff.mpr fun i hi ↦ ?_, ?_⟩
    · have h1 := seqAtZero_add_mul_of_mem_preperSubspace hxP
        (n := (i : ℕ)) (by omega) t
      rw [← ht_comm, ← PNat.add_coe, seqAtZero_pnat, seqAtZero_pnat] at h1
      exact h1
    · rw [mem_hyperSubspace_iff] at hxH ⊢
      rcases hk_cases with rfl | ⟨rfl, qk, hqk⟩
      · have htpos : 1 ≤ t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at ht
          exact Nat.ne_of_gt m.pos ht
        have heq : k' + (m : ℕ) = (k' + (m' : ℕ)) + (t - 1) * (m' : ℕ) := by
          rw [ht_comm]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
          simp; ring
        rw [heq, seqAtZero_add_mul_of_mem_preperSubspace hxP (by have := m'.pos; omega)]
        exact hxH
      · have h1 : seqAtZero x k = 0 := by
          rw [hqk, mul_comm]
          exact seqAtZero_mul_eq_zero_of_moduliSubspace_zero hβ0 hx qk
        have h2 : seqAtZero x (k + (m : ℕ)) = 0 := by
          have hsum : k + (m : ℕ) = (qk + t) * (m' : ℕ) := by
            rw [hqk, ht]; ring
          rw [hsum]
          exact seqAtZero_mul_eq_zero_of_moduliSubspace_zero hβ0 hx (qk + t)
        simp [h1, h2]
  · intro hle
    by_cases hk' : k' = 0
    · subst hk'
      let x : ℕ+ → ℂ := fun i ↦ if (m' : ℕ) ∣ (i : ℕ) then 0 else 1
      have hx_mem : x ∈ moduliSubspace β 0 m' := by
        rw [mem_moduliSubspace_iff, mem_preperSubspace_iff, mem_hyperSubspace_iff]
        refine ⟨fun i _ ↦ ?_, ?_⟩
        · simp [x, PNat.add_coe, Nat.dvd_add_self_right]
        · simp [x, seqAtZero_pnat]
      have hx_km := mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp (hle hx_mem)).2
      have hseq : ∀ n : ℕ, seqAtZero x n = if (m' : ℕ) ∣ n then 0 else 1 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [seqAtZero_of_pos x (Nat.pos_of_ne_zero hn)]
          rfl
      rw [hseq, hseq] at hx_km
      have hdvd_km : (m' : ℕ) ∣ k + (m : ℕ) := by
        by_contra hnd
        simp only [hnd, ↓reduceIte, mul_one, sub_eq_zero] at hx_km
        split_ifs at hx_km
        · exact hβ0 hx_km
        · exact hβ1 hx_km
      have hdvd_k : (m' : ℕ) ∣ k := by
        by_contra hnd
        simp [hdvd_km, hnd] at hx_km
      exact ⟨(Nat.dvd_add_right hdvd_k).mp hdvd_km, Or.inr ⟨rfl, hdvd_k⟩⟩
    · have hnormβ : ‖β‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg β) (by omega : d ≠ 0)).mp
          (by rw [← norm_pow, hβd, norm_one])
      let x : ℕ+ → ℂ := fun i ↦
        if (i : ℕ) = k' then β
        else if k' < (i : ℕ) ∧ (m' : ℕ) ∣ ((i : ℕ) - k') then 1 else 2
      have hx_mem : x ∈ moduliSubspace β k' m' := by
        rw [mem_moduliSubspace_iff, mem_preperSubspace_iff, mem_hyperSubspace_iff]
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have hne1 : (i : ℕ) + (m' : ℕ) ≠ k' := by have := m'.pos; omega
          have hne2 : (i : ℕ) ≠ k' := by omega
          have hlt1 : k' < (i : ℕ) + (m' : ℕ) := by have := m'.pos; omega
          have hlt2 : k' < (i : ℕ) := by omega
          have hsub : (i : ℕ) + (m' : ℕ) - k' = ((i : ℕ) - k') + (m' : ℕ) := by omega
          simp [x, PNat.add_coe, hne1, hne2, hlt1, hlt2, hsub, Nat.dvd_add_self_right]
        · have hk'pos : 0 < k' := Nat.pos_of_ne_zero hk'
          have hkm'pos : 0 < k' + (m' : ℕ) := by have := m'.pos; omega
          rw [seqAtZero_of_pos x hkm'pos, seqAtZero_of_pos x hk'pos]
          have hlt : k' < k' + (m' : ℕ) := by have := m'.pos; omega
          have hsub : k' + (m' : ℕ) - k' = (m' : ℕ) := by omega
          simp [x, hlt, hsub]
      have hx_km := sub_eq_zero.mp
        (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp (hle hx_mem)).2)
      have hnorm_eq : ‖seqAtZero x (k + (m : ℕ))‖ = ‖seqAtZero x k‖ := by
        have := congrArg norm hx_km
        simpa [norm_mul, hnormβ] using this
      have hkm_pos : 0 < k + (m : ℕ) := Nat.add_pos_right _ m.pos
      have hnorm_ge : 1 ≤ ‖seqAtZero x (k + (m : ℕ))‖ := by
        rw [seqAtZero_of_pos x hkm_pos]
        dsimp only [x]
        split_ifs
        · rw [hnormβ]
        · simp
        · norm_num
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        have hn0 : ‖seqAtZero x (k + (m : ℕ))‖ = 0 := by
          rw [hnorm_eq, hk_z, seqAtZero_zero, norm_zero]
        linarith
      let ik : ℕ+ := ⟨k, hk_pos⟩
      let ikm : ℕ+ := ⟨k + (m : ℕ), hkm_pos⟩
      have hik_val : (ik : ℕ) = k := rfl
      have hikm_val : (ikm : ℕ) = k + (m : ℕ) := rfl
      have hxk_ne2 : x ik ≠ 2 := by
        intro h2
        have hn2 : ‖seqAtZero x (k + (m : ℕ))‖ = 2 := by
          rw [hnorm_eq, seqAtZero_of_pos x hk_pos]; change ‖x ik‖ = 2; rw [h2]; norm_num
        have hxkm2 : x ikm = 2 := by
          rw [seqAtZero_of_pos x hkm_pos] at hn2
          change ‖x ikm‖ = 2 at hn2
          dsimp only [x] at hn2 ⊢
          split_ifs at hn2 ⊢
          · rw [hnormβ] at hn2; norm_num at hn2
          · norm_num at hn2
          · rfl
        rw [seqAtZero_of_pos x hkm_pos, seqAtZero_of_pos x hk_pos] at hx_km
        change β * x ikm = x ik at hx_km
        rw [hxkm2, h2] at hx_km
        exact hβ1 (mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using hx_km))
      have hk'_le_k : k' ≤ k := by
        by_contra hlt
        apply hxk_ne2
        dsimp only [x]
        rw [ hik_val, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ by omega]
      have hk'_lt_km : k' < k + (m : ℕ) := by have := m.pos; omega
      have hxkm_ne2 : x ikm ≠ 2 := by
        intro h2
        have hn2 : ‖seqAtZero x k‖ = 2 := by
          rw [← hnorm_eq, seqAtZero_of_pos x hkm_pos]; change ‖x ikm‖ = 2; rw [h2]; norm_num
        apply hxk_ne2
        rw [seqAtZero_of_pos x hk_pos] at hn2
        change ‖x ik‖ = 2 at hn2
        dsimp only [x] at hn2 ⊢
        split_ifs at hn2 ⊢
        · rw [hnormβ] at hn2; norm_num at hn2
        · norm_num at hn2
        · rfl
      have hdvd_sub : (m' : ℕ) ∣ (k + (m : ℕ) - k') := by
        by_contra hnd
        apply hxkm_ne2
        dsimp only [x]
        rw [hikm_val, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h : k' < k + (m : ℕ) ∧ (m' : ℕ) ∣ k + (m : ℕ) - k' ↦
            absurd h.2 hnd]
      have hxkm_one : x ikm = 1 := by
        dsimp only [x]
        rw [hikm_val, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk'_lt_km, hdvd_sub⟩ h]
      rw [seqAtZero_of_pos x hkm_pos, seqAtZero_of_pos x hk_pos] at hx_km
      change β * x ikm = x ik at hx_km
      rw [hxkm_one, mul_one] at hx_km
      have hk_eq : k' = k := by
        by_contra hne
        have hxk_not : x ik = 1 ∨ x ik = 2 := by
          dsimp only [x]
          rw [hik_val, ite_eq_right_iff.mpr fun h : k = k' ↦ absurd h.symm hne]
          split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hxk_not with h1 | h2
        · exact hβ1 (hx_km.trans h1)
        · exact hxk_ne2 h2
      subst hk_eq
      rw [Nat.add_sub_cancel_left] at hdvd_sub
      exact ⟨hdvd_sub, Or.inl rfl⟩

/-- Restriction compatibility: if $(k', m') \preceq (k, m)$, then $F_{k,m}$ agrees with
$F_{k',m'}$ on $\mathcal{M}_{k',m'}$. -/
theorem kochSeqMap_eq_of_kochPairLE {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' : ℕ} {m' : ℕ+} {k : ℕ} {m : ℕ+}
    (hle : KochPairLE (k', m') (k, m)) {x : ℕ+ → ℂ} (hx : x ∈ moduliSubspace β k' m') :
    kochSeqMap d β k m x = kochSeqMap d β k' m' x := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  rcases mem_moduliSubspace_iff.mp hx with ⟨hxP, hxH⟩
  rw [kochPairLE_iff] at hle; dsimp only at hle
  rcases hle with ⟨⟨qm, hqm⟩, hk_cases⟩
  have hqm_pos : 1 ≤ qm := by
    by_contra h0
    have hq0 : qm = 0 := by omega
    rw [hq0, mul_zero] at hqm
    exact Nat.ne_of_gt m.pos hqm
  have hqm_comm : (m : ℕ) = qm * (m' : ℕ) := by rw [hqm, mul_comm]
  ext i
  rw [kochSeqMap_apply_eq_add_one (by omega) β k m x i,
    kochSeqMap_apply_eq_add_one (by omega) β k' m' x i]
  congr 1
  rw [kochSeqMap_apply_one (by omega), kochSeqMap_apply_one (by omega)]
  rcases hk_cases with rfl | ⟨rfl, qk, hqk⟩
  · by_cases hk0 : k' = 0
    · subst hk0
      simp only [↓reduceIte]
      by_cases hm'1 : (m' : ℕ) = 1
      · have hall0 : ∀ n : ℕ, seqAtZero x n = 0 := fun n ↦ by
          simpa [hm'1] using seqAtZero_mul_eq_zero_of_moduliSubspace_zero hβ0 hx n
        simp [hall0]
      · have hdecomp : (m : ℕ) - 1 = ((m' : ℕ) - 1) + (qm - 1) * (m' : ℕ) := by
          rw [hqm_comm]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : qm ≠ 0) with ⟨s, rfl⟩
          have := m'.pos; simp [Nat.succ_mul]; omega
        rw [hdecomp, seqAtZero_add_mul_of_mem_preperSubspace hxP (by have := m'.pos; omega)]
    · simp only [hk0, ↓reduceIte]
      by_cases hm'1 : (m' : ℕ) = 1
      · by_cases hm1 : (m : ℕ) = 1
        · rw [hm1, hm'1]
        · have hm_ge2 : 2 ≤ (m : ℕ) := by have := m.pos; omega
          have hx_per : seqAtZero x (k' + (m : ℕ) - 1) = seqAtZero x (k' + 1) := by
            have hdecomp : k' + (m : ℕ) - 1 = (k' + 1) + ((m : ℕ) - 2) * (m' : ℕ) := by
              rw [hm'1, mul_one]; omega
            rw [hdecomp, seqAtZero_add_mul_of_mem_preperSubspace hxP le_rfl]
          have hx_rel : seqAtZero x k' ^ d = seqAtZero x (k' + 1) ^ d := by
            have h := sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH)
            rw [hm'1] at h
            rw [← h, mul_pow, hβd, one_mul]
          rw [hx_per, hm'1, show k' + 1 - 1 = k' by omega, hx_rel]
      · have hm'_ge2 : 2 ≤ (m' : ℕ) := by have := m'.pos; omega
        have hdecomp : k' + (m : ℕ) - 1 = (k' + (m' : ℕ) - 1) + (qm - 1) * (m' : ℕ) := by
          rw [hqm_comm]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : qm ≠ 0) with ⟨s, rfl⟩
          simp [Nat.succ_mul]; omega
        rw [hdecomp, seqAtZero_add_mul_of_mem_preperSubspace hxP (by omega)]
  · simp only [↓reduceIte]
    by_cases hm'1 : (m' : ℕ) = 1
    · have hall0 : ∀ n : ℕ, seqAtZero x n = 0 := fun n ↦ by
        simpa [hm'1] using seqAtZero_mul_eq_zero_of_moduliSubspace_zero hβ0 hx n
      simp [hall0, zero_pow (by omega : d ≠ 0)]
    · have hm'_ge2 : 2 ≤ (m' : ℕ) := by have := m'.pos; omega
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        have hdecomp : (m : ℕ) - 1 = ((m' : ℕ) - 1) + (qm - 1) * (m' : ℕ) := by
          rw [hqm_comm]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : qm ≠ 0) with ⟨s, rfl⟩
          simp [Nat.succ_mul]; omega
        rw [hdecomp, seqAtZero_add_mul_of_mem_preperSubspace hxP (by omega)]
      · simp only [hk0, ↓reduceIte]
        have hqk_pos : 1 ≤ qk := by
          by_contra h0; have hq0 : qk = 0 := by omega
          rw [hq0, mul_zero] at hqk; exact hk0 hqk
        have h1 : seqAtZero x (k - 1) = seqAtZero x ((m' : ℕ) - 1) := by
          have hdecomp : k - 1 = ((m' : ℕ) - 1) + (qk - 1) * (m' : ℕ) := by
            rw [hqk, mul_comm]
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : qk ≠ 0) with ⟨s, rfl⟩
            simp [Nat.succ_mul]; omega
          rw [hdecomp, seqAtZero_add_mul_of_mem_preperSubspace hxP (by omega)]
        have h2 : seqAtZero x (k + (m : ℕ) - 1) = seqAtZero x ((m' : ℕ) - 1) := by
          have hdecomp : k + (m : ℕ) - 1 = ((m' : ℕ) - 1) + (qk + qm - 1) * (m' : ℕ) := by
            rw [hqk, hqm]
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : qk + qm ≠ 0) with ⟨s, hs⟩
            have hsum : (m' : ℕ) * qk + (m' : ℕ) * qm = (s + 1) * (m' : ℕ) := by
              calc (m' : ℕ) * qk + (m' : ℕ) * qm = (qk + qm) * (m' : ℕ) := by ring
                _ = (s + 1) * (m' : ℕ) := by rw [hs]
            rw [hsum, show qk + qm - 1 = s by omega]
            simp [Nat.succ_mul]; omega
          rw [hdecomp, seqAtZero_add_mul_of_mem_preperSubspace hxP (by omega)]
        rw [h1, h2]
        have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
        field_simp

theorem kochSeqMap_eq_of_moduliSubspace_le {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' : ℕ} {m' : ℕ+} {k : ℕ} {m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    {x : ℕ+ → ℂ} (hx : x ∈ moduliSubspace β k' m') :
    kochSeqMap d β k m x = kochSeqMap d β k' m' x :=
  kochSeqMap_eq_of_kochPairLE hd hβd hβ1
    ((kochPairLE_iff_moduliSubspace_le hd hβd hβ1 k' m' k m).mpr hle) hx

theorem moduliMap_inclusion_eq (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    {k' : ℕ} {m' : ℕ+} {k : ℕ} {m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (x : ↥(moduliSubspace β k' m')) :
    moduliMap d β hd hβd hβ1 k m (Submodule.inclusion hle x) =
      Submodule.inclusion hle (moduliMap d β hd hβd hβ1 k' m' x) := by
  ext i
  rw [coe_moduliMap_apply, Submodule.coe_inclusion, Submodule.coe_inclusion, coe_moduliMap_apply]
  exact congrFun (kochSeqMap_eq_of_moduliSubspace_le hd hβd hβ1 hle x.2) i

end PartialOrder

/-! ### Section 3.3: Critical and post-critical sets of $F_{k,m}$ -/

section PostCriticalSet

/-- Formal derivative of the shifted power map $\mathcal{Q}$ at $x$ in direction $v$. -/
def powerShiftDeriv (d : ℕ) (x v : ℕ+ → ℂ) : ℕ+ → ℂ :=
  fun i ↦
    if (i : ℕ) = 1 then 0
    else (d : ℂ) * seqAtZero x ((i : ℕ) - 1) ^ (d - 1) * seqAtZero v ((i : ℕ) - 1)

@[simp] lemma powerShiftDeriv_apply_one (d : ℕ) (x v : ℕ+ → ℂ) :
    powerShiftDeriv d x v 1 = 0 := by rfl

lemma powerShiftDeriv_apply_of_two_le (d : ℕ) (x v : ℕ+ → ℂ) {i : ℕ+} (hi : 2 ≤ (i : ℕ)) :
    powerShiftDeriv d x v i =
      (d : ℂ) * seqAtZero x ((i : ℕ) - 1) ^ (d - 1) * seqAtZero v ((i : ℕ) - 1) := by
  simp [powerShiftDeriv, show (i : ℕ) ≠ 1 by omega]

lemma powerShiftDeriv_apply_eq (d : ℕ) (x v : ℕ+ → ℂ) (i : ℕ+) :
    powerShiftDeriv d x v i =
      (d : ℂ) * seqAtZero x ((i : ℕ) - 1) ^ (d - 1) * seqAtZero v ((i : ℕ) - 1) := by
  by_cases hi1 : (i : ℕ) = 1
  · rw [show i = 1 from Subtype.ext hi1]; simp
  · exact powerShiftDeriv_apply_of_two_le d x v (by have := i.pos; omega)

private lemma projHyper_powerShiftDeriv_mem_moduliSubspace {d : ℕ} (hd : 2 ≤ d) {β : ℂ}
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+)
    {x v : ℕ+ → ℂ} (hx : x ∈ moduliSubspace β k m) (hv : v ∈ moduliSubspace β k m) :
    projHyper β k m (powerShiftDeriv d x v) ∈ moduliSubspace β k m := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  rcases mem_moduliSubspace_iff.mp hx with ⟨hxP, hxH⟩
  rcases mem_moduliSubspace_iff.mp hv with ⟨hvP, hvH⟩
  refine mem_moduliSubspace_iff.mpr
    ⟨mem_preperSubspace_iff.mpr fun i hi ↦ ?_,
      projHyper_mem_hyperSubspace hβ1 k m (powerShiftDeriv d x v)⟩
  rw [projHyper_apply, projHyper_apply]
  congr 1
  rw [powerShiftDeriv_apply_eq, powerShiftDeriv_apply_eq, PNat.add_coe]
  by_cases hik : (i : ℕ) = k + 1
  · rw [show (i : ℕ) + (m : ℕ) - 1 = k + (m : ℕ) by omega, show (i : ℕ) - 1 = k by omega]
    have hx_rel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH)
    have hv_rel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp hvH)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, seqAtZero_zero, mul_eq_zero] at hv_rel
      simp [hv_rel.resolve_left hβ0]
    · rw [← hx_rel, ← hv_rel]
      calc (d : ℂ) * seqAtZero x (k + (m : ℕ)) ^ (d - 1) * seqAtZero v (k + (m : ℕ))
          = (d : ℂ) * (β ^ d * seqAtZero x (k + (m : ℕ)) ^ (d - 1) *
              seqAtZero v (k + (m : ℕ))) := by rw [hβd]; ring
        _ = (d : ℂ) * (β * seqAtZero x (k + (m : ℕ))) ^ (d - 1) *
              (β * seqAtZero v (k + (m : ℕ))) := by
            rw [mul_pow, show β ^ d = β ^ (d - 1) * β by
              rw [← pow_succ, show d - 1 + 1 = d by omega]]
            ring
  · let j : ℕ+ := ⟨(i : ℕ) - 1, by omega⟩
    have hj1 : (i : ℕ) + (m : ℕ) - 1 = ((j + m : ℕ+) : ℕ) := by
      rw [PNat.add_coe]; change (i : ℕ) + (m : ℕ) - 1 = (i : ℕ) - 1 + (m : ℕ); omega
    have hj2 : (i : ℕ) - 1 = (j : ℕ) := rfl
    rw [hj1, hj2, seqAtZero_pnat, seqAtZero_pnat, seqAtZero_pnat, seqAtZero_pnat,
      (mem_preperSubspace_iff.mp hxP) j (by change k + 1 ≤ (i : ℕ) - 1; omega),
      (mem_preperSubspace_iff.mp hvP) j (by change k + 1 ≤ (i : ℕ) - 1; omega)]

/-- Explicit Fréchet derivative formula for
$F_{k,m} \colon \mathcal{M}_{k,m} \to \mathcal{M}_{k,m}$:
$D_x F_{k,m}(v) = \pi_{k,m}(0, d x_1^{d-1} v_1, d x_2^{d-1} v_2, \dots)$. -/
theorem coe_fderiv_moduliMap_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (x v : ↥(moduliSubspace β k m)) :
    ((fderiv ℂ (moduliMap d β hd hβd hβ1 k m) x v : ↥(moduliSubspace β k m)) : ℕ+ → ℂ) =
      projHyper β k m (powerShiftDeriv d x v) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let M := ↥(moduliSubspace β k m)
  let Llin : M →ₗ[ℂ] M :=
    { toFun := fun w ↦ ⟨projHyper β k m (powerShiftDeriv d x w),
        projHyper_powerShiftDeriv_mem_moduliSubspace hd hβd hβ1 k m x.2 w.2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext <| by
        have hsum : powerShiftDeriv d x (↑(w₁ + w₂)) =
            powerShiftDeriv d x w₁ + powerShiftDeriv d x w₂ := by
          ext i
          simp only [Pi.add_apply, powerShiftDeriv_apply_eq]
          have hlin := map_add (seqAtZeroLinear ((i : ℕ) - 1)) (w₁ : ℕ+ → ℂ) (w₂ : ℕ+ → ℂ)
          rw [seqAtZeroLinear_apply, seqAtZeroLinear_apply, seqAtZeroLinear_apply] at hlin
          have hcoe : seqAtZero (↑(w₁ + w₂)) ((i : ℕ) - 1) =
              seqAtZero ((w₁ : ℕ+ → ℂ) + (w₂ : ℕ+ → ℂ)) ((i : ℕ) - 1) := rfl
          rw [hcoe, hlin]; ring
        change projHyper β k m (powerShiftDeriv d x (↑(w₁ + w₂))) =
          projHyper β k m (powerShiftDeriv d x w₁) + projHyper β k m (powerShiftDeriv d x w₂)
        rw [hsum, map_add]
      map_smul' := fun c w ↦ Subtype.ext <| by
        have hsmul : powerShiftDeriv d x (↑(c • w)) = c • powerShiftDeriv d x w := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, powerShiftDeriv_apply_eq]
          have hlin := map_smul (seqAtZeroLinear ((i : ℕ) - 1)) c (w : ℕ+ → ℂ)
          rw [seqAtZeroLinear_apply, seqAtZeroLinear_apply, smul_eq_mul] at hlin
          have hcoe : seqAtZero (↑(c • w)) ((i : ℕ) - 1) =
              seqAtZero (c • (w : ℕ+ → ℂ)) ((i : ℕ) - 1) := rfl
          rw [hcoe, hlin]; ring
        change projHyper β k m (powerShiftDeriv d x (↑(c • w))) =
          c • projHyper β k m (powerShiftDeriv d x w)
        rw [hsmul, map_smul] }
  let L : M →L[ℂ] M := Llin.toContinuousLinearMap
  suffices hfd : HasFDerivAt (moduliMap d β hd hβd hβ1 k m) L x by
    rw [hfd.fderiv]; rfl
  let e := moduliCoordCLE β hβ0 k m
  let evalLin : ℕ → (M →ₗ[ℂ] ℂ) := fun idx ↦
    (seqAtZeroLinear idx).comp (moduliSubspace β k m).subtype
  let evalCLM : ℕ → (M →L[ℂ] ℂ) := fun idx ↦ (evalLin idx).toContinuousLinearMap
  have heval_apply : ∀ (idx : ℕ) (y : M), evalCLM idx y = seqAtZero (y : ℕ+ → ℂ) idx :=
    fun idx y ↦ by simp [evalCLM, evalLin]; rfl
  have hpow : ∀ idx : ℕ, HasFDerivAt (fun y : M ↦ seqAtZero (y : ℕ+ → ℂ) idx ^ d)
      (((d : ℂ) * seqAtZero (x : ℕ+ → ℂ) idx ^ (d - 1)) • evalCLM idx) x := fun idx ↦ by
    have hfun : (fun y : M ↦ seqAtZero (y : ℕ+ → ℂ) idx ^ d) = fun y ↦ evalCLM idx y ^ d := by
      ext y; rw [heval_apply]
    rw [hfun]
    simpa [smul_smul, mul_comm, heval_apply] using ((evalCLM idx).hasFDerivAt (x := x)).pow d
  have hy1 : HasFDerivAt (fun y : M ↦ kochSeqMap d β k m y 1)
      (if k = 0 then -(((d : ℂ) * seqAtZero (x : ℕ+ → ℂ) ((m : ℕ) - 1) ^ (d - 1)) •
          evalCLM ((m : ℕ) - 1))
        else -((β - 1)⁻¹ • (β • (((d : ℂ) *
          seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ) - 1) ^ (d - 1)) •
            evalCLM (k + (m : ℕ) - 1)) -
          (((d : ℂ) * seqAtZero (x : ℕ+ → ℂ) (k - 1) ^ (d - 1)) • evalCLM (k - 1))))) x := by
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte]
      have hfun : (fun y : M ↦ kochSeqMap d β 0 m y 1) =
          fun y : M ↦ -(seqAtZero (y : ℕ+ → ℂ) ((m : ℕ) - 1) ^ d) := by
        ext y; simp [kochSeqMap_apply_one (by omega : 1 ≤ d)]
      rw [hfun]
      exact (hpow ((m : ℕ) - 1)).neg
    · simp only [hk, ↓reduceIte]
      have hfun : (fun y : M ↦ kochSeqMap d β k m y 1) =
          fun y : M ↦ -((β - 1)⁻¹ * (β * seqAtZero (y : ℕ+ → ℂ) (k + (m : ℕ) - 1) ^ d -
            seqAtZero (y : ℕ+ → ℂ) (k - 1) ^ d)) := by
        ext y
        rw [kochSeqMap_apply_one (by omega : 1 ≤ d),
          ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        ring
      rw [hfun]
      exact ((((hpow (k + (m : ℕ) - 1)).const_mul β).sub (hpow (k - 1))).const_mul
        (β - 1)⁻¹).neg
  have hcomp_e : HasFDerivAt (e ∘ moduliMap d β hd hβd hβ1 k m)
      (e.toContinuousLinearMap.comp L) x := by
    have hpi_eq : e.toContinuousLinearMap.comp L =
        ContinuousLinearMap.pi fun r ↦
          (ContinuousLinearMap.proj (R := ℂ) r).comp (e.toContinuousLinearMap.comp L) := by
      ext w r; rfl
    rw [hpi_eq]
    refine hasFDerivAt_pi.mpr fun r ↦ ?_
    have hfun : (fun y : M ↦ (e ∘ moduliMap d β hd hβd hβ1 k m) y r) =
        fun y : M ↦ seqAtZero (y : ℕ+ → ℂ) r.1 ^ d + kochSeqMap d β k m y 1 := by
      ext y
      change e (moduliMap d β hd hβd hβ1 k m y) r = _
      rw [moduliCoordCLE_apply, coe_moduliMap_apply,
        kochSeqMap_apply_eq_add_one (by omega : 1 ≤ d) β k m y ⟨r.1 + 1, Nat.succ_pos r.1⟩]
      rfl
    rw [hfun]
    refine ((hpow r.1).add hy1).congr_fderiv ?_
    ext w
    let ir : ℕ+ := ⟨r.1 + 1, Nat.succ_pos r.1⟩
    have hrhs : ((ContinuousLinearMap.proj (R := ℂ) r).comp
        (e.toContinuousLinearMap.comp L)) w =
        projHyper β k m (powerShiftDeriv d x w) ir := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, moduliCoordCLE_apply]
      rfl
    rw [hrhs, projHyper_apply, powerShiftDeriv_apply_eq, show (ir : ℕ) - 1 = r.1 from rfl,
      projHyperShift_def]
    split_ifs with hk
    · subst hk
      simp [heval_apply, powerShiftDeriv_apply_eq, sub_eq_add_neg]
    · let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
      have h1 : seqAtZero (powerShiftDeriv d x w) (k + (m : ℕ)) =
          powerShiftDeriv d x w (ik + m) := seqAtZero_pnat _ (ik + m)
      have h2 : seqAtZero (powerShiftDeriv d x w) k =
          powerShiftDeriv d x w ik := seqAtZero_pnat _ ik
      rw [h1, h2, powerShiftDeriv_apply_eq, powerShiftDeriv_apply_eq]
      simp only [add_apply, neg_apply, smul_apply, sub_apply, heval_apply,
        smul_eq_mul, ik, div_eq_mul_inv]
      change (d : ℂ) * seqAtZero (x : ℕ+ → ℂ) r.1 ^ (d - 1) * seqAtZero (w : ℕ+ → ℂ) r.1 + _ =
        (d : ℂ) * seqAtZero (x : ℕ+ → ℂ) r.1 ^ (d - 1) * seqAtZero (w : ℕ+ → ℂ) r.1 -
          (β * ((d : ℂ) * seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ) - 1) ^ (d - 1) *
            seqAtZero (w : ℕ+ → ℂ) (k + (m : ℕ) - 1)) -
            (d : ℂ) * seqAtZero (x : ℕ+ → ℂ) (k - 1) ^ (d - 1) *
            seqAtZero (w : ℕ+ → ℂ) (k - 1)) * (β - 1)⁻¹
      ring
  have hinv := e.symm.hasFDerivAt.comp x hcomp_e
  have hfun_id : (⇑e.symm ∘ ⇑e ∘ moduliMap d β hd hβd hβ1 k m) =
      moduliMap d β hd hβd hβ1 k m := by ext y i; simp
  have hlin_id : e.symm.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp L) = L := by
    ext w i; simp
  rwa [hfun_id, hlin_id] at hinv

private lemma fderiv_moduliMap_eq_zero_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (x v : ↥(moduliSubspace β k m)) :
    fderiv ℂ (moduliMap d β hd hβd hβ1 k m) x v = 0 ↔
      ∀ i : ℕ+, (x : ℕ+ → ℂ) i = 0 ∨ (v : ℕ+ → ℂ) i = 0 := by
  have hker : fderiv ℂ (moduliMap d β hd hβd hβ1 k m) x v = 0 ↔
      powerShiftDeriv d x v ∈ constSubspace := by
    rw [Subtype.ext_iff, coe_fderiv_moduliMap_apply, Submodule.coe_zero,
      ← LinearMap.mem_ker, ker_projHyper hβ1]
  rw [hker, mem_constSubspace_iff_forall_eq_one, powerShiftDeriv_apply_one]
  constructor
  · intro h i
    let j : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos _⟩
    have hj := h j
    rw [powerShiftDeriv_apply_eq, show (j : ℕ) - 1 = (i : ℕ) from rfl,
      seqAtZero_pnat, seqAtZero_pnat, mul_assoc, mul_eq_zero] at hj
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := hj.resolve_left hd0
    rcases mul_eq_zero.mp hmul with hpow | hv0
    · exact Or.inl ((pow_eq_zero_iff (by omega : d - 1 ≠ 0)).mp hpow)
    · exact Or.inr hv0
  · intro h j
    rw [powerShiftDeriv_apply_eq]
    by_cases hj1 : (j : ℕ) = 1
    · rw [hj1]; simp
    · let i : ℕ+ := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
      have hi : (j : ℕ) - 1 = (i : ℕ) := rfl
      rw [hi, seqAtZero_pnat, seqAtZero_pnat]
      rcases h i with hx0 | hv0
      · rw [hx0, zero_pow (by omega : d - 1 ≠ 0), mul_zero, zero_mul]
      · rw [hv0, mul_zero]

/-- Critical set characterization:
$C(F_{k,m}) = \{x \in \mathcal{M}_{k,m} \mid \exists i \in \{1, \dots, k+m-1\}, x_i = 0\}$. -/
theorem criticalSet_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) :
    criticalSet (moduliMap d β hd hβd hβ1 k m) =
      {x : ↥(moduliSubspace β k m) |
        ∃ i : ℕ+, (i : ℕ) ≤ k + (m : ℕ) - 1 ∧ (x : ℕ+ → ℂ) i = 0} := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  ext x
  rw [mem_criticalSet_iff, Set.mem_ofPred_eq]
  let L := (fderiv ℂ (moduliMap d β hd hβd hβ1 k m) x).toLinearMap
  have hbij : Function.Bijective (fderiv ℂ (moduliMap d β hd hβd hβ1 k m) x) ↔
      Function.Injective L := by
    change Function.Bijective L ↔ Function.Injective L
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  rw [hbij, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  push Not
  constructor
  · rintro ⟨v, hv0, hv_ne⟩
    rw [LinearMap.mem_ker] at hv0
    have hv_orth := (fderiv_moduliMap_eq_zero_iff d β hd hβd hβ1 k m x v).mp hv0
    have hcoord_ne : moduliCoordEquiv β hβ0 k m v ≠ 0 :=
      fun h ↦ hv_ne ((moduliCoordEquiv β hβ0 k m).map_eq_zero_iff.mp h)
    have hex : ∃ r : Fin (k + (m : ℕ) - 1), moduliCoordEquiv β hβ0 k m v r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcoord_ne (funext hall)
    rcases hex with ⟨r, hr⟩
    rw [moduliCoordEquiv_apply] at hr
    refine ⟨⟨r.1 + 1, Nat.succ_pos r.1⟩, by change r.1 + 1 ≤ _; have := r.2; omega, ?_⟩
    exact (hv_orth ⟨r.1 + 1, Nat.succ_pos r.1⟩).resolve_right hr
  · rintro ⟨i₀, hi₀_le, hxi₀⟩
    let r₀ : Fin (k + (m : ℕ) - 1) := ⟨(i₀ : ℕ) - 1, by have := i₀.pos; omega⟩
    let v := (moduliCoordEquiv β hβ0 k m).symm (Pi.single r₀ 1)
    have hv_coord : moduliCoordEquiv β hβ0 k m v = Pi.single r₀ 1 :=
      (moduliCoordEquiv β hβ0 k m).apply_symm_apply _
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 := congrFun hv_coord r₀
      rw [hv0, map_zero] at h1
      simp at h1
    refine ⟨v, LinearMap.mem_ker.mpr
      ((fderiv_moduliMap_eq_zero_iff d β hd hβd hβ1 k m x v).mpr ?_), hv_ne⟩
    have hbase : ∀ (n : ℕ) (hn1 : 1 ≤ n) (_ : n ≤ k + (m : ℕ)),
        (x : ℕ+ → ℂ) ⟨n, by omega⟩ = 0 ∨ (v : ℕ+ → ℂ) ⟨n, by omega⟩ = 0 := by
      intro n hn1 hnk
      by_cases hlt : n ≤ k + (m : ℕ) - 1
      · by_cases heq : n = (i₀ : ℕ)
        · left
          simpa [Subtype.ext_iff] using
            (congrArg (x : ℕ+ → ℂ) (Subtype.ext heq : (⟨n, by omega⟩ : ℕ+) = i₀)).trans hxi₀
        · right
          let r : Fin (k + (m : ℕ) - 1) := ⟨n - 1, by omega⟩
          have hr_ne : r ≠ r₀ := fun h ↦ heq (by
            have := congrArg Fin.val h; dsimp [r, r₀] at this
            have := i₀.pos; omega)
          have hvr := congrFun hv_coord r
          rw [moduliCoordEquiv_apply] at hvr
          have hp : (⟨r.1 + 1, Nat.succ_pos r.1⟩ : ℕ+) = ⟨n, by omega⟩ :=
            Subtype.ext (show n - 1 + 1 = n by omega)
          rw [← hp, hvr, Pi.single_eq_of_ne hr_ne]
      · have hn_eq : n = k + (m : ℕ) := by omega
        subst hn_eq
        rcases mem_moduliSubspace_iff.mp v.2 with ⟨_, hvH⟩
        have hv_rel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp hvH)
        by_cases hk0 : k = 0
        · right
          subst hk0
          simp only [zero_add, seqAtZero_zero, mul_eq_zero] at hv_rel
          simpa [seqAtZero_of_pos _ m.pos] using hv_rel.resolve_left hβ0
        · by_cases hki : k = (i₀ : ℕ)
          · left
            rcases mem_moduliSubspace_iff.mp x.2 with ⟨_, hxH⟩
            have hx_rel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH)
            have hxk0 : seqAtZero (x : ℕ+ → ℂ) k = 0 := by
              rw [seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk0)]
              exact (congrArg (x : ℕ+ → ℂ) (Subtype.ext hki)).trans hxi₀
            rw [hxk0, mul_eq_zero] at hx_rel
            simpa [seqAtZero_of_pos _ (Nat.add_pos_right _ m.pos)] using
              hx_rel.resolve_left hβ0
          · right
            have hvk0 : seqAtZero (v : ℕ+ → ℂ) k = 0 := by
              let rk : Fin (k + (m : ℕ) - 1) := ⟨k - 1, by have := m.pos; omega⟩
              have hr_ne : rk ≠ r₀ := fun h ↦ hki (by
                have := congrArg Fin.val h; dsimp [rk, r₀] at this
                have := i₀.pos; omega)
              have hvr := congrFun hv_coord rk
              rw [moduliCoordEquiv_apply] at hvr
              rw [seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk0)]
              have hp : (⟨rk.1 + 1, Nat.succ_pos rk.1⟩ : ℕ+) =
                  ⟨k, Nat.pos_of_ne_zero hk0⟩ := Subtype.ext (show k - 1 + 1 = k by omega)
              rw [← hp, hvr, Pi.single_eq_of_ne hr_ne]
            rw [hvk0, mul_eq_zero] at hv_rel
            simpa [seqAtZero_of_pos _ (Nat.add_pos_right _ m.pos)] using
              hv_rel.resolve_left hβ0
    intro j
    by_cases hjle : (j : ℕ) ≤ k + (m : ℕ)
    · exact hbase (j : ℕ) j.pos hjle
    · let n := k + 1 + ((j : ℕ) - (k + 1)) % (m : ℕ)
      let t := ((j : ℕ) - (k + 1)) / (m : ℕ)
      have hj_decomp : (j : ℕ) = n + t * (m : ℕ) := by
        have hdiv := Nat.div_add_mod ((j : ℕ) - (k + 1)) (m : ℕ)
        have hcomm := Nat.mul_comm (m : ℕ) t
        dsimp only [n, t] at hcomm ⊢
        omega
      have hn_le : n ≤ k + (m : ℕ) := by
        have := Nat.mod_lt ((j : ℕ) - (k + 1)) m.pos; omega
      have hxj : (x : ℕ+ → ℂ) j = (x : ℕ+ → ℂ) ⟨n, by omega⟩ := by
        have h := seqAtZero_add_mul_of_mem_preperSubspace
          (mem_moduliSubspace_iff.mp x.2).1 (n := n) (by omega) t
        rwa [← hj_decomp, seqAtZero_pnat, seqAtZero_of_pos _ (by omega)] at h
      have hvj : (v : ℕ+ → ℂ) j = (v : ℕ+ → ℂ) ⟨n, by omega⟩ := by
        have h := seqAtZero_add_mul_of_mem_preperSubspace
          (mem_moduliSubspace_iff.mp v.2).1 (n := n) (by omega) t
        rwa [← hj_decomp, seqAtZero_pnat, seqAtZero_of_pos _ (by omega)] at h
      rw [hxj, hvj]
      exact hbase n (by omega) hn_le

/-- Hyperplane union $\Delta_{k,m} = \{x \in \mathcal{M}_{k,m} \mid \exists 1 \le i < j \le k + m,
x_i = x_j\}$. -/
def deltaSet (β : ℂ) (k : ℕ) (m : ℕ+) : Set ↥(moduliSubspace β k m) :=
  {x | ∃ i j : ℕ+, (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ k + (m : ℕ) ∧ (x : ℕ+ → ℂ) i = (x : ℕ+ → ℂ) j}

lemma deltaSet_def (β : ℂ) (k : ℕ) (m : ℕ+) :
    deltaSet β k m =
      {x : ↥(moduliSubspace β k m) |
        ∃ i j : ℕ+, (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ k + (m : ℕ) ∧
          (x : ℕ+ → ℂ) i = (x : ℕ+ → ℂ) j} := by rfl

@[simp] lemma mem_deltaSet_iff {β : ℂ} {k : ℕ} {m : ℕ+} {x : ↥(moduliSubspace β k m)} :
    x ∈ deltaSet β k m ↔
      ∃ i j : ℕ+, (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ k + (m : ℕ) ∧
        (x : ℕ+ → ℂ) i = (x : ℕ+ → ℂ) j := by rfl

theorem criticalValueSet_moduliMap_subset_deltaSet (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    criticalValueSet (moduliMap d β hd hβd hβ1 k m) ⊆ deltaSet β k m := by
  intro y hy
  rcases mem_criticalValueSet_iff.mp hy with ⟨x, hx, rfl⟩
  rw [criticalSet_moduliMap] at hx
  rcases hx with ⟨i, hi_le, hxi⟩
  let i1 : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos _⟩
  refine ⟨1, i1, by change 1 < (i : ℕ) + 1; have := i.pos; omega,
    by change (i : ℕ) + 1 ≤ _; have := m.pos; omega, ?_⟩
  rw [coe_moduliMap_apply,
    kochSeqMap_apply_of_two_le d β k m x (i := i1)
      (by change 2 ≤ (i : ℕ) + 1; have := i.pos; omega),
    show (i1 : ℕ) - 1 = (i : ℕ) from rfl,
    seqAtZero_pnat, hxi, zero_pow (by omega : d ≠ 0), zero_add]

theorem mapsTo_moduliMap_deltaSet (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    MapsTo (moduliMap d β hd hβd hβ1 k m) (deltaSet β k m) (deltaSet β k m) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  intro x hx
  rcases hx with ⟨i, j, hij, hj_le, hxij⟩
  let y := moduliMap d β hd hβd hβ1 k m x
  by_cases hj_lt : (j : ℕ) ≤ k + (m : ℕ) - 1
  · let i1 : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos _⟩
    let j1 : ℕ+ := ⟨(j : ℕ) + 1, Nat.succ_pos _⟩
    refine ⟨i1, j1, by change (i : ℕ) + 1 < (j : ℕ) + 1; omega,
      by change (j : ℕ) + 1 ≤ _; omega, ?_⟩
    rw [coe_moduliMap_apply,
      kochSeqMap_apply_of_two_le d β k m x (i := i1)
        (by change 2 ≤ (i : ℕ) + 1; have := i.pos; omega),
      kochSeqMap_apply_of_two_le d β k m x (i := j1)
        (by change 2 ≤ (j : ℕ) + 1; have := j.pos; omega)]
    change seqAtZero (x : ℕ+ → ℂ) (i : ℕ) ^ d + _ = seqAtZero (x : ℕ+ → ℂ) (j : ℕ) ^ d + _
    rw [seqAtZero_pnat, seqAtZero_pnat, hxij]
  · have hj_eq : (j : ℕ) = k + (m : ℕ) := by omega
    rcases mem_moduliSubspace_iff.mp x.2 with ⟨_, hxH⟩
    have hx_rel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add] at hj_eq
      simp only [zero_add, seqAtZero_zero, mul_eq_zero] at hx_rel
      have hxj0 : (x : ℕ+ → ℂ) j = 0 := by
        have := hx_rel.resolve_left hβ0
        rwa [← hj_eq, seqAtZero_pnat] at this
      have hcrit : x ∈ criticalSet (moduliMap d β hd hβd hβ1 0 m) := by
        rw [criticalSet_moduliMap]
        exact ⟨i, by omega, hxij.trans hxj0⟩
      exact criticalValueSet_moduliMap_subset_deltaSet d β hd hβd hβ1 0 m
        (mem_criticalValueSet_iff.mpr ⟨x, hcrit, rfl⟩)
    · by_cases hik : (i : ℕ) = k
      · have hxk_eq : seqAtZero (x : ℕ+ → ℂ) k = seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) := by
          have h1 : seqAtZero (x : ℕ+ → ℂ) k = (x : ℕ+ → ℂ) i := by
            rw [seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk0)]
            exact congrArg (x : ℕ+ → ℂ) (Subtype.ext hik.symm)
          have h2 : seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) = (x : ℕ+ → ℂ) j := by
            rw [seqAtZero_of_pos _ (Nat.add_pos_right _ m.pos)]
            exact congrArg (x : ℕ+ → ℂ) (Subtype.ext hj_eq.symm)
          rw [h1, h2, hxij]
        rw [hxk_eq] at hx_rel
        have hxj0 : (x : ℕ+ → ℂ) j = 0 := by
          have hsub : (β - 1) * seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) = 0 := by
            linear_combination hx_rel
          have := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hβ1)
          rwa [← hj_eq, seqAtZero_pnat] at this
        have hcrit : x ∈ criticalSet (moduliMap d β hd hβd hβ1 k m) := by
          rw [criticalSet_moduliMap]
          exact ⟨i, by omega, hxij.trans hxj0⟩
        exact criticalValueSet_moduliMap_subset_deltaSet d β hd hβd hβ1 k m
          (mem_criticalValueSet_iff.mpr ⟨x, hcrit, rfl⟩)
      · have hpow_eq : (x : ℕ+ → ℂ) i ^ d =
            (x : ℕ+ → ℂ) ⟨k, Nat.pos_of_ne_zero hk0⟩ ^ d := by
          have h1 : seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) = (x : ℕ+ → ℂ) i := by
            rw [← hj_eq, seqAtZero_pnat, hxij]
          rw [h1] at hx_rel
          have h2 : (x : ℕ+ → ℂ) ⟨k, Nat.pos_of_ne_zero hk0⟩ = β * (x : ℕ+ → ℂ) i := by
            simpa [seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk0)] using hx_rel.symm
          rw [h2, mul_pow, hβd, one_mul]
        let i1 : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos _⟩
        let k1 : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
        have hy_eq : (y : ℕ+ → ℂ) i1 = (y : ℕ+ → ℂ) k1 := by
          rw [coe_moduliMap_apply,
            kochSeqMap_apply_of_two_le d β k m x (i := i1)
              (by change 2 ≤ (i : ℕ) + 1; have := i.pos; omega),
            kochSeqMap_apply_of_two_le d β k m x (i := k1)
              (by change 2 ≤ k + 1; omega)]
          change seqAtZero (x : ℕ+ → ℂ) (i : ℕ) ^ d + _ = seqAtZero (x : ℕ+ → ℂ) k ^ d + _
          rw [seqAtZero_pnat, seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk0), hpow_eq]
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · exact ⟨i1, k1, by change (i : ℕ) + 1 < k + 1; omega,
            by change k + 1 ≤ _; have := m.pos; omega, hy_eq⟩
        · exact ⟨k1, i1, by change k + 1 < (i : ℕ) + 1; omega,
            by change (i : ℕ) + 1 ≤ _; omega, hy_eq.symm⟩

theorem image_moduliMap_deltaSet_subset (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    moduliMap d β hd hβd hβ1 k m '' deltaSet β k m ⊆ deltaSet β k m :=
  (mapsTo_moduliMap_deltaSet d β hd hβd hβ1 k m).image_subset

theorem postCriticalSet_moduliMap_subset_deltaSet (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    postCriticalSet (moduliMap d β hd hβd hβ1 k m) ⊆ deltaSet β k m := by
  intro y hy
  rcases mem_postCriticalSet_iff.mp hy with ⟨n, hn, z, hz, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨s, rfl⟩
  clear hy hn
  induction s with
  | zero =>
    exact criticalValueSet_moduliMap_subset_deltaSet d β hd hβd hβ1 k m
      (mem_criticalValueSet_iff.mpr ⟨z, hz, rfl⟩)
  | succ s ih =>
    rw [iterate_succ_apply']
    exact mapsTo_moduliMap_deltaSet d β hd hβd hβ1 k m ih

private lemma moduliMap_symm_eq_of_pow_eq {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (y : ↥(moduliSubspace β k m))
    (c : Fin (k + (m : ℕ) - 1) → ℂ)
    (hc : ∀ r : Fin (k + (m : ℕ) - 1),
      c r ^ d = (y : ℕ+ → ℂ) ⟨r.1 + 2, by omega⟩ - (y : ℕ+ → ℂ) 1) :
    moduliMap d β hd hβd hβ1 k m
      ((moduliCoordEquiv β (rootOfUnity_ne_zero (by omega) hβd) k m).symm c) = y := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  rcases mem_moduliSubspace_iff.mp y.2 with ⟨hyP, hyH⟩
  let x := (moduliCoordEquiv β hβ0 k m).symm c
  rcases mem_moduliSubspace_iff.mp x.2 with ⟨hxP, hxH⟩
  apply Subtype.ext
  rw [coe_moduliMap_apply, kochSeqMap_eq_iff hβ0 hβ1]
  refine ⟨mem_hyperSubspace_iff.mp hyH, ?_⟩
  have hbase : ∀ (n : ℕ) (hn2 : 2 ≤ n) (_ : n ≤ k + (m : ℕ)),
      (y : ℕ+ → ℂ) ⟨n, by omega⟩ = seqAtZero (x : ℕ+ → ℂ) (n - 1) ^ d + (y : ℕ+ → ℂ) 1 := by
    intro n hn2 hnk
    let r : Fin (k + (m : ℕ) - 1) := ⟨n - 2, by have := m.pos; omega⟩
    have hxr : seqAtZero (x : ℕ+ → ℂ) (n - 1) = c r := by
      have h1 := congrFun ((moduliCoordEquiv β hβ0 k m).apply_symm_apply c) r
      rw [moduliCoordEquiv_apply] at h1
      rw [seqAtZero_of_pos _ (by omega), ← h1]
      exact congrArg (x : ℕ+ → ℂ) (Subtype.ext (show n - 1 = n - 2 + 1 by omega))
    have hyr : (y : ℕ+ → ℂ) ⟨r.1 + 2, by omega⟩ = (y : ℕ+ → ℂ) ⟨n, by omega⟩ :=
      congrArg (y : ℕ+ → ℂ) (Subtype.ext (show n - 2 + 2 = n by omega))
    rw [hxr, hc r, hyr, sub_add_cancel]
  suffices hall : ∀ (n : ℕ) (hn : 2 ≤ n),
      (y : ℕ+ → ℂ) ⟨n, by omega⟩ = seqAtZero (x : ℕ+ → ℂ) (n - 1) ^ d + (y : ℕ+ → ℂ) 1 from
    fun ⟨n, hn⟩ hi ↦ hall n hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hi
    by_cases hle : n ≤ k + (m : ℕ)
    · exact hbase n hi hle
    · by_cases heq1 : n = k + (m : ℕ) + 1
      · subst heq1
        let ik1 : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
        have hy_per : (y : ℕ+ → ℂ) ⟨k + (m : ℕ) + 1, by omega⟩ = (y : ℕ+ → ℂ) ik1 := by
          rw [← (mem_preperSubspace_iff.mp hyP) ik1 le_rfl]
          exact congrArg (y : ℕ+ → ℂ)
            (Subtype.ext (show k + (m : ℕ) + 1 = k + 1 + (m : ℕ) by omega))
        have hx_pow : seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ) + 1 - 1) ^ d =
            seqAtZero (x : ℕ+ → ℂ) k ^ d := by
          rw [show k + (m : ℕ) + 1 - 1 = k + (m : ℕ) by omega,
            ← sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH), mul_pow, hβd, one_mul]
        rw [hy_per, hx_pow]
        by_cases hk : k = 0
        · subst hk; simp [ik1, zero_pow (by omega : d ≠ 0)]
        · exact hbase (k + 1) (by omega) (by have := m.pos; omega)
      · let j1 : ℕ+ := ⟨n - (m : ℕ), by omega⟩
        have hy_per : (y : ℕ+ → ℂ) ⟨n, by omega⟩ = (y : ℕ+ → ℂ) j1 := by
          rw [← (mem_preperSubspace_iff.mp hyP) j1 (by change k + 1 ≤ n - (m : ℕ); omega)]
          exact congrArg (y : ℕ+ → ℂ)
            (Subtype.ext (show n = n - (m : ℕ) + (m : ℕ) by omega))
        let j2 : ℕ+ := ⟨n - (m : ℕ) - 1, by omega⟩
        have hx_per : seqAtZero (x : ℕ+ → ℂ) (n - 1) =
            seqAtZero (x : ℕ+ → ℂ) (n - (m : ℕ) - 1) := by
          rw [seqAtZero_of_pos _ (by omega), seqAtZero_of_pos _ (by omega),
            ← (mem_preperSubspace_iff.mp hxP) j2 (by change k + 1 ≤ n - (m : ℕ) - 1; omega)]
          exact congrArg (x : ℕ+ → ℂ)
            (Subtype.ext (show n - 1 = n - (m : ℕ) - 1 + (m : ℕ) by omega))
        rw [hy_per, hx_per]
        exact ih (n - (m : ℕ)) (Nat.sub_lt (by omega) m.pos) (by omega)

theorem deltaSet_subset_postCriticalSet_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    deltaSet β k m ⊆ postCriticalSet (moduliMap d β hd hβd hβ1 k m) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  choose rootFn hrootFn using fun a : ℂ ↦ IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < d)
  suffices hstep : ∀ (n : ℕ) (y : ↥(moduliSubspace β k m)) (j : ℕ+),
      n + 1 < (j : ℕ) → (j : ℕ) ≤ k + (m : ℕ) →
      (y : ℕ+ → ℂ) ⟨n + 1, Nat.succ_pos n⟩ = (y : ℕ+ → ℂ) j →
      y ∈ postCriticalSet (moduliMap d β hd hβd hβ1 k m) by
    rintro y ⟨i, j, hij, hj_le, hyij⟩
    have hi_eq : (⟨(i : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = i :=
      Subtype.ext (show (i : ℕ) - 1 + 1 = (i : ℕ) by have := i.pos; omega)
    exact hstep ((i : ℕ) - 1) y j (by have := i.pos; omega) hj_le
      ((congrArg (y : ℕ+ → ℂ) hi_eq).trans hyij)
  intro n
  induction n with
  | zero =>
    intro y j hj1 hj_le hy1j
    obtain ⟨x, rfl⟩ := surjective_moduliMap d β hd hβd hβ1 k m y
    apply criticalValueSet_subset_postCriticalSet
    rw [mem_criticalValueSet_iff]
    refine ⟨x, ?_, rfl⟩
    rw [criticalSet_moduliMap]
    let i' : ℕ+ := ⟨(j : ℕ) - 1, by omega⟩
    refine ⟨i', by change (j : ℕ) - 1 ≤ _; omega, ?_⟩
    have hyj := kochSeqMap_apply_of_two_le d β k m x (i := j) (by omega)
    have hp1 : (⟨0 + 1, Nat.succ_pos 0⟩ : ℕ+) = 1 := rfl
    rw [hp1, coe_moduliMap_apply] at hy1j
    have hpow0 : (x : ℕ+ → ℂ) i' ^ d = 0 := by
      have hi'_eq : seqAtZero (x : ℕ+ → ℂ) ((j : ℕ) - 1) = (x : ℕ+ → ℂ) i' :=
        seqAtZero_pnat (x : ℕ+ → ℂ) i'
      rw [← hi'_eq]
      linear_combination hyj.symm - hy1j
    exact (pow_eq_zero_iff (by omega : d ≠ 0)).mp hpow0
  | succ n ih =>
    intro y j hj_gt hj_le hyij
    let c : Fin (k + (m : ℕ) - 1) → ℂ :=
      fun r ↦ rootFn ((y : ℕ+ → ℂ) ⟨r.1 + 2, by omega⟩ - (y : ℕ+ → ℂ) 1)
    let x := (moduliCoordEquiv β hβ0 k m).symm c
    have hx_map : moduliMap d β hd hβd hβ1 k m x = y :=
      moduliMap_symm_eq_of_pow_eq hd hβd hβ1 k m y c fun r ↦ hrootFn _
    let r₁ : Fin (k + (m : ℕ) - 1) := ⟨n, by omega⟩
    let r₂ : Fin (k + (m : ℕ) - 1) := ⟨(j : ℕ) - 2, by omega⟩
    have hc_eq : c r₁ = c r₂ := by
      dsimp only [c, r₁, r₂]
      congr 1
      have hp : (⟨(j : ℕ) - 2 + 2, by omega⟩ : ℕ+) = j :=
        Subtype.ext (show (j : ℕ) - 2 + 2 = (j : ℕ) by omega)
      rw [hp, ← hyij]
    have hx_coord := (moduliCoordEquiv β hβ0 k m).apply_symm_apply c
    have hx1 : (x : ℕ+ → ℂ) ⟨n + 1, Nat.succ_pos n⟩ = c r₁ := by
      simpa [moduliCoordEquiv_apply, r₁] using congrFun hx_coord r₁
    let j' : ℕ+ := ⟨(j : ℕ) - 1, by omega⟩
    have hx2 : (x : ℕ+ → ℂ) j' = c r₂ := by
      have h := congrFun hx_coord r₂
      rw [moduliCoordEquiv_apply] at h
      have hp : (⟨r₂.1 + 1, Nat.succ_pos r₂.1⟩ : ℕ+) = j' :=
        Subtype.ext (show (j : ℕ) - 2 + 1 = (j : ℕ) - 1 by omega)
      rwa [hp] at h
    have hx_pc : x ∈ postCriticalSet (moduliMap d β hd hβd hβ1 k m) :=
      ih x j' (by change n + 1 < (j : ℕ) - 1; omega) (by change (j : ℕ) - 1 ≤ _; omega)
        (hx1.trans (hc_eq.trans hx2.symm))
    rw [← hx_map]
    exact mapsTo_postCriticalSet (moduliMap d β hd hβd hβ1 k m) hx_pc

/-- Exact identification of the post-critical set: $PC(F_{k,m}) = \Delta_{k,m}$. -/
theorem postCriticalSet_moduliMap_eq_deltaSet (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    postCriticalSet (moduliMap d β hd hβd hβ1 k m) = deltaSet β k m :=
  Set.Subset.antisymm (postCriticalSet_moduliMap_subset_deltaSet d β hd hβd hβ1 k m)
    (deltaSet_subset_postCriticalSet_moduliMap d β hd hβd hβ1 k m)

end PostCriticalSet

end Papers.arxiv_2110_09340

end
