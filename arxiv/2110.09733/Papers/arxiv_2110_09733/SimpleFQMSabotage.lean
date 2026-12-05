module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2110_09733.SimpleFQMHybrid
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sabotage Security of the Simple FQM Construction (`thm:simple_security_sabotage`)

Formalizes the sabotage security proof of the Simple FQM construction (`main.tex:491-504`):

* Coherent 4-query two-verifier sabotage circuit `verSabCircuit`.
* `lemma_hybrid_indist_sabotage`: reduces sabotage in `h0` (franchised verifiers) to `h1`
  (full verifiers, where `simpleSabH1WinProb = 0` by `ac12_lemma21_no_sabotage`) via a
  `T(λ) + 4`-query distinguishing-game adversary (`thm_dist_adv`).
* **Theorem `thm:simple_security_sabotage`** (`thm_simple_security_sabotage`, `main.tex:491-504`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto
open scoped BigOperators NNReal ENNReal

/-! ### Sequential two-verifier coherent sabotage circuit -/

private abbrev SabVerW (N C m : ℕ) (W₀ : Type*) :=
  Vec (2 * m) × W₀ × Fin (N - C) × Bool × (Bool × Bool) × (Bool × Bool)

private def focusSab1Equiv {N C m : ℕ} {W₀ : Type*} :
    (DistQuery N C (2 * m) × Bool × SabVerW N C m W₀) ≃
    (DistQuery N C (2 * m) × Bool × Vec (2 * m) × Fin (N - C) × Bool × (Bool × Bool) ×
      ((Bool × Bool) × W₀)) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    (p.2.2.2.2.2.2.2, p.2.2.2.1))
  invFun q := (q.1, q.2.1, q.2.2.1, q.2.2.2.2.2.2.2, q.2.2.2.1, q.2.2.2.2.1,
    q.2.2.2.2.2.1, q.2.2.2.2.2.2.1)
  left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl

private def focusSab2Equiv {N C m : ℕ} {W₀ : Type*} :
    (DistQuery N C (2 * m) × Bool × SabVerW N C m W₀) ≃
    (DistQuery N C (2 * m) × Bool × Vec (2 * m) × Fin (N - C) × Bool × (Bool × Bool) ×
      ((Bool × Bool) × W₀)) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2,
    (p.2.2.2.2.2.2.1, p.2.2.2.1))
  invFun q := (q.1, q.2.1, q.2.2.1, q.2.2.2.2.2.2.2, q.2.2.2.1, q.2.2.2.2.1,
    q.2.2.2.2.2.2.1, q.2.2.2.2.2.1)
  left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl

private def swapSabIdEquiv {N C m : ℕ} {W₀ : Type*} (id₀ id : Fin (N - C)) :
    (DistQuery N C (2 * m) × Bool × SabVerW N C m W₀) ≃
    (DistQuery N C (2 * m) × Bool × SabVerW N C m W₀) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, Equiv.swap id₀ id p.2.2.2.2.1, p.2.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1, Equiv.swap id₀ id p.2.2.2.2.1, p.2.2.2.2.2)
  left_inv p := by simp
  right_inv p := by simp

private noncomputable def verSab1 {N C m : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id₁ : Fin (N - C)) (O : DistQuery N C (2 * m) → Bool) :
    ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) ≃ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) :=
  ((permUnitary (swapSabIdEquiv id₀ id₁)).trans
    (((equivUnitary focusSab1Equiv).trans (verDistCore O)).trans
      (equivUnitary focusSab1Equiv).symm)).trans
    (permUnitary (swapSabIdEquiv id₀ id₁))

private noncomputable def verSab2 {N C m : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id₂ : Fin (N - C)) (O : DistQuery N C (2 * m) → Bool) :
    ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) ≃ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) :=
  ((permUnitary (swapSabIdEquiv id₀ id₂)).trans
    (((equivUnitary focusSab2Equiv).trans (verDistCore O)).trans
      (equivUnitary focusSab2Equiv).symm)).trans
    (permUnitary (swapSabIdEquiv id₀ id₂))

private noncomputable def verSabCircuit {N C m : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id₁ id₂ : Fin (N - C)) (O : DistQuery N C (2 * m) → Bool) :
    ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) ≃ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) :=
  (verSab1 id₀ id₁ O).trans (verSab2 id₀ id₂ O)

private theorem isPhaseCircuit_verSabCircuit {N C m : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id₁ id₂ : Fin (N - C)) :
    IsPhaseCircuit 4 (verSabCircuit (N := N) (C := C) (m := m) (W₀ := W₀) id₀ id₁ id₂) := by
  let eW1 : SabVerW N C m W₀ ≃
      (Vec (2 * m) × Fin (N - C) × Bool × (Bool × Bool) × ((Bool × Bool) × W₀)) :=
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, (p.2.2.2.2.2, p.2.1))
      invFun := fun q => (q.1, q.2.2.2.2.2, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  let eW2 : SabVerW N C m W₀ ≃
      (Vec (2 * m) × Fin (N - C) × Bool × (Bool × Bool) × ((Bool × Bool) × W₀)) :=
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2, (p.2.2.2.2.1, p.2.1))
      invFun := fun q => (q.1, q.2.2.2.2.2, q.2.1, q.2.2.1, q.2.2.2.2.1, q.2.2.2.1)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  have h1 := isPhaseCircuit_equivConj eW1 isPhaseCircuit_verDistCore
  have h2 := isPhaseCircuit_equivConj eW2 isPhaseCircuit_verDistCore
  have heq1 : (fun O =>
      ((equivUnitary (Equiv.prodCongr (Equiv.refl (DistQuery N C (2 * m)))
        (Equiv.prodCongr (Equiv.refl Bool) eW1))).trans (verDistCore O)).trans
        (equivUnitary (Equiv.prodCongr (Equiv.refl (DistQuery N C (2 * m)))
          (Equiv.prodCongr (Equiv.refl Bool) eW1))).symm) =
      (fun O =>
        ((equivUnitary (focusSab1Equiv (N := N) (C := C) (m := m) (W₀ := W₀))).trans
          (verDistCore O)).trans (equivUnitary focusSab1Equiv).symm) := by
    funext O; apply LinearIsometryEquiv.ext; intro ψ; ext ⟨q, v, x, w, idt, c, ω₁, ω₂⟩
    simp only [LinearIsometryEquiv.trans_apply, equivUnitary_symm_apply]
    apply congrArg (fun φ => (verDistCore O φ).ofLp _)
    ext ⟨_, _, _, _, _, _, _, _⟩
    simp [equivUnitary_apply, focusSab1Equiv, eW1]
  have heq2 : (fun O =>
      ((equivUnitary (Equiv.prodCongr (Equiv.refl (DistQuery N C (2 * m)))
        (Equiv.prodCongr (Equiv.refl Bool) eW2))).trans (verDistCore O)).trans
        (equivUnitary (Equiv.prodCongr (Equiv.refl (DistQuery N C (2 * m)))
          (Equiv.prodCongr (Equiv.refl Bool) eW2))).symm) =
      (fun O =>
        ((equivUnitary (focusSab2Equiv (N := N) (C := C) (m := m) (W₀ := W₀))).trans
          (verDistCore O)).trans (equivUnitary focusSab2Equiv).symm) := by
    funext O; apply LinearIsometryEquiv.ext; intro ψ; ext ⟨q, v, x, w, idt, c, ω₁, ω₂⟩
    simp only [LinearIsometryEquiv.trans_apply, equivUnitary_symm_apply]
    apply congrArg (fun φ => (verDistCore O φ).ofLp _)
    ext ⟨_, _, _, _, _, _, _, _⟩
    simp [equivUnitary_apply, focusSab2Equiv, eW2]
  rw [heq1] at h1
  rw [heq2] at h2
  exact isPhaseCircuit_trans
    (isPhaseCircuit_trans (isPhaseCircuit_trans (isPhaseCircuit_const _) h1)
      (isPhaseCircuit_const _))
    (isPhaseCircuit_trans (isPhaseCircuit_trans (isPhaseCircuit_const _) h2)
      (isPhaseCircuit_const _))

private theorem verSabCircuit_apply {N C m : ℕ} {W₀ : Type*} [Fintype W₀]
    (id₀ id₁ id₂ : Fin (N - C)) (O : DistQuery N C (2 * m) → Bool)
    (V W : Fin (N - C) → SubspaceZ2 (2 * m))
    (hO0 : ∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W id))
    (hO1 : ∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V id))
    (Φ : ValueState (DistQuery N C (2 * m)) Bool (Vec (2 * m) × W₀)) :
    let init : ValueState (DistQuery N C (2 * m)) Bool (SabVerW N C m W₀) :=
      WithLp.toLp 2 fun p =>
        if p.2.2.2.2.1 = id₀ ∧ p.2.2.2.2.2.1 = false ∧
            p.2.2.2.2.2.2 = ((false, false), (false, false)) then
          Φ.ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
        else 0
    ∀ q v x w idt c ω₁ ω₂,
      (verSabCircuit id₀ id₁ id₂ O init).ofLp (q, v, x, w, idt, c, ω₁, ω₂) =
        if idt = id₀ ∧ c = false then
          (FQMScheme.liftLeftLin (verBranch (V id₂) (W id₂) ω₂.1 ω₂.2)
            (FQMScheme.liftLeftLin (verBranch (V id₁) (W id₁) ω₁.1 ω₁.2)
              (reassocSingleState Φ))).ofLp (x, q, v, w)
        else 0 := by
  intro init
  have hstep1 : ∀ q v x w idt c ω₁ ω₂,
      (verSab1 id₀ id₁ O init).ofLp (q, v, x, w, idt, c, ω₁, ω₂) =
        if idt = id₀ ∧ c = false ∧ ω₂ = (false, false) then
          (FQMScheme.liftLeftLin (verBranch (V id₁) (W id₁) ω₁.1 ω₁.2)
            (reassocSingleState Φ)).ofLp (x, q, v, w)
        else 0 := by
    intro q v x w idt c ω₁ ω₂
    simp only [verSab1, LinearIsometryEquiv.trans_apply, permUnitary_apply,
      equivUnitary_symm_apply]
    change (verDistCore O (equivUnitary focusSab1Equiv
      (permUnitary (swapSabIdEquiv id₀ id₁) init))).ofLp
        (q, v, x, Equiv.swap id₀ id₁ idt, c, ω₁, ω₂, w) = _
    by_cases hbase : idt = id₀ ∧ c = false
    · rcases hbase with ⟨hidt, hc⟩
      subst idt; subst c
      simp only [Equiv.swap_apply_left]
      have hvan : ∀ q' v' x' c' a₁₂' r', ¬ (c' = false ∧ a₁₂' = (false, false)) →
          (equivUnitary focusSab1Equiv
            (permUnitary (swapSabIdEquiv id₀ id₁) init)).ofLp (q', v', x', id₁, c', a₁₂', r') =
            0 := by
        intro q' v' x' c' a₁₂' r' hnot
        rw [equivUnitary_apply]
        change (permUnitary (swapSabIdEquiv id₀ id₁) init).ofLp
          (q', v', x', r'.2, id₁, c', a₁₂', r'.1) = 0
        rw [permUnitary_apply]
        change init.ofLp (q', v', x', r'.2, Equiv.swap id₀ id₁ id₁, c', a₁₂', r'.1) = 0
        rw [Equiv.swap_apply_right]
        dsimp only [init]
        split_ifs with hcond
        · exfalso; exact hnot ⟨hcond.2.1, (Prod.mk.inj hcond.2.2).1⟩
        · rfl
      rw [verDistCore_apply_of_subspace O id₁ (V id₁) (W id₁) (hO0 id₁) (hO1 id₁) _ hvan]
      by_cases hω₂ : ω₂ = (false, false)
      · subst ω₂
        simp only [and_self, ↓reduceIte, FQMScheme.liftLeftLin_apply]
        apply congrArg (fun φ => (verBranch (V id₁) (W id₁) ω₁.1 ω₁.2 φ).ofLp x)
        ext y
        rw [equivUnitary_apply]
        change (permUnitary (swapSabIdEquiv id₀ id₁) init).ofLp
          (q, v, y, w, id₁, false, (false, false), (false, false)) = _
        rw [permUnitary_apply]
        change init.ofLp (q, v, y, w, Equiv.swap id₀ id₁ id₁, false, (false, false),
          (false, false)) = _
        rw [Equiv.swap_apply_right]
        simp [init, reassocSingleState_apply]
      · simp only [true_and, hω₂, ↓reduceIte]
        have hz : (WithLp.toLp 2 fun y : Vec (2 * m) =>
            (equivUnitary focusSab1Equiv (permUnitary (swapSabIdEquiv id₀ id₁) init)).ofLp
              (q, v, y, id₁, false, (false, false), ω₂, w)) = 0 := by
          ext y
          rw [equivUnitary_apply]
          change (permUnitary (swapSabIdEquiv id₀ id₁) init).ofLp
            (q, v, y, w, id₁, false, (false, false), ω₂) = 0
          rw [permUnitary_apply]
          change init.ofLp (q, v, y, w, Equiv.swap id₀ id₁ id₁, false, (false, false), ω₂) = 0
          rw [Equiv.swap_apply_right]
          dsimp only [init]
          split_ifs with hc
          · exact absurd (Prod.mk.inj hc.2.2).2 hω₂
          · rfl
        rw [hz, map_zero]; rfl
    · have hnot : ¬ (idt = id₀ ∧ c = false ∧ ω₂ = (false, false)) := fun h => hbase ⟨h.1, h.2.1⟩
      simp only [hnot, ↓reduceIte]
      refine verDistCore_eq_zero_of_idt_ne O _ (Equiv.swap id₀ id₁ idt) c
        (fun q' v' x' a₁₂' r' => ?_) q v x ω₁ (ω₂, w)
      rw [equivUnitary_apply]
      change (permUnitary (swapSabIdEquiv id₀ id₁) init).ofLp
        (q', v', x', r'.2, Equiv.swap id₀ id₁ idt, c, a₁₂', r'.1) = 0
      rw [permUnitary_apply]
      change init.ofLp
        (q', v', x', r'.2, Equiv.swap id₀ id₁ (Equiv.swap id₀ id₁ idt), c, a₁₂', r'.1) = 0
      rw [Equiv.swap_apply_self]
      dsimp only [init]
      split_ifs with hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hbase
      · rfl
  intro q v x w idt c ω₁ ω₂
  simp only [verSabCircuit, verSab2, LinearIsometryEquiv.trans_apply, permUnitary_apply,
    equivUnitary_symm_apply]
  change (verDistCore O (equivUnitary focusSab2Equiv
    (permUnitary (swapSabIdEquiv id₀ id₂) (verSab1 id₀ id₁ O init)))).ofLp
      (q, v, x, Equiv.swap id₀ id₂ idt, c, ω₂, ω₁, w) = _
  by_cases hbase : idt = id₀ ∧ c = false
  · rcases hbase with ⟨hidt, hc⟩
    subst idt; subst c
    simp only [and_self, ↓reduceIte, Equiv.swap_apply_left]
    have hvan : ∀ q' v' x' c' a₁₂' r', ¬ (c' = false ∧ a₁₂' = (false, false)) →
        (equivUnitary focusSab2Equiv
          (permUnitary (swapSabIdEquiv id₀ id₂) (verSab1 id₀ id₁ O init))).ofLp
          (q', v', x', id₂, c', a₁₂', r') = 0 := by
      intro q' v' x' c' a₁₂' r' hnot
      rw [equivUnitary_apply]
      change (permUnitary (swapSabIdEquiv id₀ id₂) (verSab1 id₀ id₁ O init)).ofLp
        (q', v', x', r'.2, id₂, c', r'.1, a₁₂') = 0
      rw [permUnitary_apply]
      change (verSab1 id₀ id₁ O init).ofLp
        (q', v', x', r'.2, Equiv.swap id₀ id₂ id₂, c', r'.1, a₁₂') = 0
      rw [Equiv.swap_apply_right, hstep1]
      split_ifs with hc
      · exact absurd ⟨hc.2.1, hc.2.2⟩ hnot
      · rfl
    rw [verDistCore_apply_of_subspace O id₂ (V id₂) (W id₂) (hO0 id₂) (hO1 id₂) _ hvan,
      FQMScheme.liftLeftLin_apply]
    apply congrArg (fun φ => (verBranch (V id₂) (W id₂) ω₂.1 ω₂.2 φ).ofLp x)
    ext y
    rw [equivUnitary_apply]
    change (permUnitary (swapSabIdEquiv id₀ id₂) (verSab1 id₀ id₁ O init)).ofLp
      (q, v, y, w, id₂, false, ω₁, (false, false)) = _
    rw [permUnitary_apply]
    change (verSab1 id₀ id₁ O init).ofLp
      (q, v, y, w, Equiv.swap id₀ id₂ id₂, false, ω₁, (false, false)) = _
    rw [Equiv.swap_apply_right, hstep1]
    simp
  · simp only [hbase, ↓reduceIte]
    refine verDistCore_eq_zero_of_idt_ne O _ (Equiv.swap id₀ id₂ idt) c
      (fun q' v' x' a₁₂' r' => ?_) q v x ω₂ (ω₁, w)
    rw [equivUnitary_apply]
    change (permUnitary (swapSabIdEquiv id₀ id₂) (verSab1 id₀ id₁ O init)).ofLp
      (q', v', x', r'.2, Equiv.swap id₀ id₂ idt, c, r'.1, a₁₂') = 0
    rw [permUnitary_apply]
    change (verSab1 id₀ id₁ O init).ofLp
      (q', v', x', r'.2, Equiv.swap id₀ id₂ (Equiv.swap id₀ id₂ idt), c, r'.1, a₁₂') = 0
    rw [Equiv.swap_apply_self, hstep1]
    split_ifs with hc
    · exact absurd ⟨hc.1, hc.2.1⟩ hbase
    · rfl

/-! ### Sabotage hybrid indistinguishability & Theorem `thm:simple_security_sabotage` -/

/-- **Lemma `thm:hybrid_indist` (Sabotage, `main.tex:491-504`)**:
for any polynomial-query sabotage adversary `A` against `simpleFQM P`, the expected sabotage win
probability in `h0` is negligible in `λ`. -/
theorem lemma_hybrid_indist_sabotage {P : SimpleParams} (A : SimpleSabotageAdv P) :
    Negligible (fun lam => Real.toNNReal (simpleSabH0ExpectedWin A lam)) := by
  classical
  let id₀ : ∀ lam, Fin (P.N lam - P.C lam) := fun lam =>
    ⟨0, Nat.sub_pos_of_lt (P.C_lt_N lam)⟩
  let Wsim : ℕ → Type := fun lam => SabVerW (P.N lam) (P.C lam) (P.m lam) (A.W₀ lam)
  let eSW : ∀ lam, SabVerW (P.N lam) (P.C lam) (P.m lam) (A.W₀ lam) ≃
      ((Vec (2 * P.m lam) × A.W₀ lam) ×
        (Fin (P.N lam - P.C lam) × Bool × (Bool × Bool) × (Bool × Bool))) := fun lam =>
    { toFun := fun p => ((p.1, p.2.1), (p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  have hcirc : ∀ lam (keys : Fin (P.C lam) → SimpleSVK (2 * P.m lam)),
      ∃ U : ℕ → ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) →ₗᵢ[ℂ]
          ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam),
        ∀ (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
          (ψA : EuclideanSpace ℂ (Vec (2 * P.m lam))),
          let ψ₀ : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) :=
            WithLp.toLp 2 fun p =>
              if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
                  p.2.2.2.2.2.2 = ((false, false), (false, false)) then
                (A.E lam keys ψA).ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
              else 0
          runValue phaseStep U ψ₀ O (A.T lam + 4) =
            verSabCircuit (id₀ lam) (A.id₁ lam keys) (A.id₂ lam keys) O
              (WithLp.toLp 2 fun p =>
                if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
                    p.2.2.2.2.2.2 = ((false, false), (false, false)) then
                  (runValue phaseStep (A.U lam keys) (A.E lam keys ψA) O (A.T lam)).ofLp
                    (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
                else 0) := by
    intro lam keys
    obtain ⟨F1, hF1_circ, hF1_apply⟩ := isPhaseCircuit_liftRight_runValue
      (Aux := Fin (P.N lam - P.C lam) × Bool × (Bool × Bool) × (Bool × Bool))
      (A.U lam keys) (A.T lam)
    have hF1_conj := isPhaseCircuit_equivConj (eSW lam) hF1_circ
    have hF2 := isPhaseCircuit_verSabCircuit (m := P.m lam) (W₀ := A.W₀ lam)
      (id₀ lam) (A.id₁ lam keys) (A.id₂ lam keys)
    obtain ⟨U, hU⟩ := isPhaseCircuit_exists_runValue (isPhaseCircuit_trans hF1_conj hF2)
    refine ⟨U, fun O ψA => ?_⟩
    dsimp only
    rw [← hU]
    simp only [LinearIsometryEquiv.trans_apply]
    congr 1
    ext ⟨q, v, x, w, idt, c, ω₁, ω₂⟩
    rw [equivUnitary_symm_apply]
    have harg : equivUnitary (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl Bool) (eSW lam)))
        (WithLp.toLp 2 fun p =>
          if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
              p.2.2.2.2.2.2 = ((false, false), (false, false)) then
            (A.E lam keys ψA).ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
          else 0) =
        WithLp.toLp 2 fun p =>
          if p.2.2.2 = (id₀ lam, false, (false, false), (false, false)) then
            (A.E lam keys ψA).ofLp (p.1, p.2.1, p.2.2.1)
          else 0 := by
      ext ⟨q', v', ⟨x', w'⟩, ⟨idt', c', ω₁', ω₂'⟩⟩
      rw [equivUnitary_apply]
      dsimp only [eSW, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Prod.map_apply]
      simp [Prod.mk.injEq]
    rw [harg]
    dsimp only [eSW, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
    rw [hF1_apply O (A.E lam keys ψA) (id₀ lam, false, (false, false), (false, false))]
    simp [Prod.mk.injEq]
  let Ukey := fun lam keys => (hcirc lam keys).choose
  let hUkey := fun lam keys => (hcirc lam keys).choose_spec
  let Usim : ∀ lam, SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam) → ℕ →
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) →ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) :=
    fun lam msk => Ukey lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk)
  let ψsim : ∀ lam, SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam) →
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool (Wsim lam) :=
    fun lam msk =>
      let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
      WithLp.toLp 2 fun p =>
        if p.2.2.2.2.1 = id₀ lam ∧ p.2.2.2.2.2.1 = false ∧
            p.2.2.2.2.2.2 = ((false, false), (false, false)) then
          (A.E lam keys (subspaceState msk.A)).ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
        else 0
  let outSim : ∀ lam, SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam) →
      DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam → Bool :=
    fun _ _ p =>
      (p.2.2.2.2.2.2.1.1 && p.2.2.2.2.2.2.1.2) && !(p.2.2.2.2.2.2.2.1 && p.2.2.2.2.2.2.2.2)
  have hψ_norm : ∀ lam msk, ‖ψsim lam msk‖ = 1 := by
    intro lam msk
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    have heq : ∑ p : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam,
        ‖(ψsim lam msk).ofLp p‖ ^ 2 =
        ‖A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let eP : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam) ≃
          ((DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Vec (2 * P.m lam) × A.W₀ lam) ×
            (Fin (P.N lam - P.C lam) × Bool × (Bool × Bool) × (Bool × Bool))) :=
        { toFun := fun p => ((p.1, p.2.1, p.2.2.1, p.2.2.2.1), (p.2.2.2.2.1, p.2.2.2.2.2))
          invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2.1, q.2.2)
          left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
      rw [← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [sum_eq_single (id₀ lam, false, (false, false), (false, false))
        (fun a _ hne => by
          have hnot : ¬ (a.1 = id₀ lam ∧ a.2.1 = false ∧
              a.2.2 = ((false, false), (false, false))) := by
            rintro ⟨h1, h2, h3⟩; exact hne (Prod.ext h1 (Prod.ext h2 h3))
          change ‖if a.1 = id₀ lam ∧ a.2.1 = false ∧
              a.2.2 = ((false, false), (false, false)) then _ else 0‖ ^ 2 = 0
          simp [hnot])
        (fun h => absurd (mem_univ _) h)]
      change ‖if id₀ lam = id₀ lam ∧ false = false ∧
          ((false, false), (false, false)) = ((false, false), (false, false)) then
            (A.E lam _ (subspaceState msk.A)).ofLp p₁ else 0‖ ^ 2 = _
      simp
    rw [heq, (A.E lam _).norm_map, norm_subspaceState, one_pow]
  have hprob_eq : ∀ lam msk (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
      (V W : Fin (P.N lam - P.C lam) → SubspaceZ2 (2 * P.m lam)),
      (∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W id)) →
      (∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V id)) →
      algAcceptProb phaseStep (Usim lam msk) (ψsim lam msk) (outSim lam msk) O (A.T lam + 4) =
        ∑ ω₁ : Bool × Bool with (ω₁.1 && ω₁.2) = true,
          ∑ ω₂ : Bool × Bool with (ω₂.1 && ω₂.2) = false,
            let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
            let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
              O (A.T lam)
            ‖FQMScheme.liftLeftLin (verBranch (V (A.id₂ lam keys)) (W (A.id₂ lam keys)) ω₂.1 ω₂.2)
              (FQMScheme.liftLeftLin
                (verBranch (V (A.id₁ lam keys)) (W (A.id₁ lam keys)) ω₁.1 ω₁.2)
                (reassocSingleState Φ))‖ ^ 2 := by
    intro lam msk O V W hO0 hO1
    set keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
    set Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A)) O (A.T lam)
    rw [algAcceptProb_eq, hUkey lam keys O (subspaceState msk.A)]
    let eOut : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Wsim lam) ≃
        ((Bool × Bool) × (Bool × Bool) ×
          (Vec (2 * P.m lam) × (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × A.W₀ lam)) ×
          (Fin (P.N lam - P.C lam) × Bool)) :=
      { toFun := fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2,
          (p.2.2.1, p.1, p.2.1, p.2.2.2.1), (p.2.2.2.2.1, p.2.2.2.2.2.1))
        invFun := fun q => (q.2.2.1.2.1, q.2.2.1.2.2.1, q.2.2.1.1, q.2.2.1.2.2.2,
          q.2.2.2.1, q.2.2.2.2, q.1, q.2.1)
        left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [sum_filter, ← Fintype.sum_equiv eOut.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      sum_filter]
    refine sum_congr rfl fun ω₁ _ => ?_
    rw [Fintype.sum_prod_type, sum_filter]
    by_cases h1 : (ω₁.1 && ω₁.2) = true
    · simp only [h1, ↓reduceIte]
      refine sum_congr rfl fun ω₂ _ => ?_
      by_cases h2 : (ω₂.1 && ω₂.2) = false
      · simp only [h2, ↓reduceIte]
        rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun ⟨x, q, v, w⟩ _ => ?_
        rw [sum_eq_single (id₀ lam, false)
          (fun a _ hne => by
            have hout : outSim lam msk (eOut.symm (ω₁, ω₂, (x, q, v, w), a)) = true := by
              dsimp only [outSim, eOut]; simp [h1, h2]
            split_ifs
            change ‖(verSabCircuit (id₀ lam) (A.id₁ lam keys) (A.id₂ lam keys) O _).ofLp
              (q, v, x, w, a.1, a.2, ω₁, ω₂)‖ ^ 2 = 0
            rw [verSabCircuit_apply (id₀ lam) (A.id₁ lam keys) (A.id₂ lam keys) O V W hO0 hO1 Φ]
            split_ifs with hc
            · exact absurd (Prod.ext hc.1 hc.2) hne
            · simp)
          (fun h => absurd (mem_univ _) h)]
        have hout : outSim lam msk (eOut.symm (ω₁, ω₂, (x, q, v, w), id₀ lam, false)) = true := by
          dsimp only [outSim, eOut]; simp [h1, h2]
        split_ifs
        change ‖(verSabCircuit (id₀ lam) (A.id₁ lam keys) (A.id₂ lam keys) O _).ofLp
          (q, v, x, w, id₀ lam, false, ω₁, ω₂)‖ ^ 2 = _
        rw [verSabCircuit_apply (id₀ lam) (A.id₁ lam keys) (A.id₂ lam keys) O V W hO0 hO1 Φ]
        simp only [and_self, ↓reduceIte]
        rfl
      · have h2t : (ω₂.1 && ω₂.2) = true := by
          cases hb : (ω₂.1 && ω₂.2) <;> simp_all
        simp only [h2]
        refine sum_eq_zero fun x _ => ?_
        have hout : outSim lam msk (eOut.symm (ω₁, ω₂, x)) ≠ true := by
          dsimp only [outSim, eOut]; simp [h1, h2t]
        split_ifs with ho
        · exact absurd ho hout
        · rfl
    · have h1f : (ω₁.1 && ω₁.2) = false := by
        cases hb : (ω₁.1 && ω₁.2) <;> simp_all
      simp only [h1]
      refine sum_eq_zero fun ω₂ _ => sum_eq_zero fun x _ => ?_
      have hout : outSim lam msk (eOut.symm (ω₁, ω₂, x)) ≠ true := by
        dsimp only [outSim, eOut]; simp [h1f]
      split_ifs with ho
      · exact absurd ho hout
      · rfl
  have hfull_zero : ∀ lam msk,
      distProbFull phaseStep (Usim lam msk) (ψsim lam msk) (outSim lam msk) msk.A
        (A.T lam + 4) = 0 := by
    intro lam msk
    rw [distProbFull_eq, hprob_eq lam msk (oFull msk.A) (fun _ => msk.A)
      (fun _ => orthComplement msk.A)
      (fun id x => by rw [oFull_false_eq_true_iff, orthComplement_orthComplement])
      (fun id x => oFull_true_eq_true_iff msk.A id x)]
    have hfilt : (Finset.univ.filter fun ω₁ : Bool × Bool => (ω₁.1 && ω₁.2) = true) =
        {(true, true)} := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    rw [hfilt, sum_singleton]
    have heq : (∑ ω₂ : Bool × Bool with (ω₂.1 && ω₂.2) = false,
        ‖FQMScheme.liftLeftLin (verBranch msk.A (orthComplement msk.A) ω₂.1 ω₂.2)
          (FQMScheme.liftLeftLin (verBranch msk.A (orthComplement msk.A) true true)
            (reassocSingleState (runValue phaseStep
              (A.U lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
              (A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A))
              (oFull msk.A) (A.T lam))))‖ ^ 2) = simpleSabH1WinProb A lam msk := by
      rw [simpleSabH1WinProb_eq]
      refine sum_congr rfl fun ω₂ _ => ?_
      rw [verAcceptOp_eq_verBranch]
    rw [heq, simpleSabH1WinProb_eq_zero]
  have hfran_eq : ∀ lam msk (M : stabilizerGroup msk.A),
      algAcceptProb phaseStep (Usim lam msk) (ψsim lam msk) (outSim lam msk)
        (oFran (P.C lam) (applyMatrix (P.C lam) msk M)) (A.T lam + 4) =
        simpleSabH0WinProb A lam (applyMatrix (P.C lam) msk M) := by
    intro lam msk M
    set msk' := applyMatrix (P.C lam) msk M
    have hkeys : advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk' =
        advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk :=
      advKeys_applyMatrix (le_of_lt (P.C_lt_N lam)) msk M
    have hA : msk'.A = msk.A := applyMatrix_A (P.C lam) msk M
    have hUeq : Usim lam msk = Usim lam msk' := by simp [Usim, hkeys]
    have hψeq : ψsim lam msk = ψsim lam msk' := by simp [ψsim, hkeys, hA]
    have houtEq : outSim lam msk = outSim lam msk' := rfl
    rw [hUeq, hψeq, houtEq, simpleSabH0WinProb_eq]
    exact hprob_eq lam msk' (oFran (P.C lam) msk')
      (fun id => userSubspaceV msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id => userSubspaceW msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id x => oFran_false_eq_true_iff (C := P.C lam) msk' id x)
      (fun id x => oFran_true_eq_true_iff (C := P.C lam) msk' id x)
  have hT_poly : Cslib.PolynomiallyBounded (fun lam => A.T lam + 4) :=
    Cslib.PolynomiallyBounded.add A.T_poly (Cslib.PolynomiallyBounded.const 4)
  have hdist := thm_dist_adv P (fun _ => Bool) Wsim (fun _ => phaseStep) Usim ψsim hψ_norm outSim
    (fun lam => A.T lam + 4) hT_poly
  refine negligible_of_le hdist fun lam => ?_
  rw [Real.toNNReal_le_iff_le_coe]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  have : Finite (SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :=
    finite_simpleMSK (P.N lam) (2 * P.m lam) (P.t lam)
  let : Fintype (SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) := Fintype.ofFinite _
  set p := simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam) (by have := P.m_pos lam; omega)
  have h0_eq : simpleSabH0ExpectedWin A lam =
      ∑ msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
        (p msk).toReal * distProbFran (P.C lam) phaseStep (Usim lam msk) (ψsim lam msk)
          (outSim lam msk) msk (A.T lam + 4) := by
    rw [simpleSabH0ExpectedWin_eq, expected_simpleSetupPMF_eq_avg_applyMatrix (C := P.C lam),
      tsum_fintype]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    rw [distProbFran_eq]
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    refine sum_congr rfl fun M _ => ?_
    rw [hfran_eq lam msk M]
  rw [h0_eq, tsum_fintype]
  refine sum_le_sum fun msk _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [distAdv_eq, hfull_zero lam msk, zero_sub, abs_neg]
  exact le_abs_self _

/-- **Theorem `thm:simple_security_sabotage`** (`main.tex:491-504`):
the simple construction of franchised quantum money is secure against sabotage by any
polynomial-query quantum adversary receiving `C(λ)` corrupted verification keys and `1` valid
banknote. -/
theorem thm_simple_security_sabotage {P : SimpleParams} (A : SimpleSabotageAdv P) :
    Negligible (fun lam => Real.toNNReal (simpleSabH0ExpectedWin A lam)) :=
  lemma_hybrid_indist_sabotage A

end Papers.arxiv_2110_09733
