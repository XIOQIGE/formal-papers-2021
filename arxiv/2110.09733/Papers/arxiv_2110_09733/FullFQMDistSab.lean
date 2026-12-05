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

public import Papers.arxiv_2110_09733.FullFQMDistBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full FQM Hybrid `h2 → h3_full` (Sabotage, `main.tex:647-656`)

Constructs the coherent 4-query two-verifier sabotage circuit `verFullSabCircuit` on `DistQuery`
and proves the per-banknote distinguishing-game step bound `fullH2StepSabWin_step_diff_le` and
telescoping bound `fullFQM_h2_h3full_sabotage` (yielding `fullH2SabWin` bounded directly via
`fullH3FullSabWin_eq_zero`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Coherent 4-query two-verifier sabotage circuit on `DistQuery` -/

/-- Workspace for Full FQM two-verifier sabotage circuit on `DistQuery`. -/
abbrev FullSabSimW (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) (W₀ : Type*) :=
  FullVerQuery P Enc Sig lam × Bool × (FullNoteBasis P Enc Sig lam × W₀) ×
    ((Bool × Bool × Bool) × (Bool × Bool × Bool))

private def focusFullSab1WEquiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type*} :
    FullSabSimW P Enc Sig lam W₀ ≃
      (FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) ×
        (FullVerQuery P Enc Sig lam × Bool × W₀ × (Bool × Bool × Bool))) where
  toFun p := (p.2.2.1.1, p.2.2.2.1, (p.1, p.2.1, p.2.2.1.2, p.2.2.2.2))
  invFun q := (q.2.2.1, q.2.2.2.1, (q.1, q.2.2.2.2.1), (q.2.1, q.2.2.2.2.2))
  left_inv := fun ⟨_, _, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, _, ⟨_, _, _, _⟩⟩ => rfl

private def focusFullSab2WEquiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type*} :
    FullSabSimW P Enc Sig lam W₀ ≃
      (FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) ×
        (FullVerQuery P Enc Sig lam × Bool × W₀ × (Bool × Bool × Bool))) where
  toFun p := (p.2.2.1.1, p.2.2.2.2, (p.1, p.2.1, p.2.2.1.2, p.2.2.2.1))
  invFun q := (q.2.2.1, q.2.2.2.1, (q.1, q.2.2.2.2.1), (q.2.2.2.2.2, q.2.1))
  left_inv := fun ⟨_, _, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, _, ⟨_, _, _, _⟩⟩ => rfl

/-- Coherent 4-query two-verifier Full FQM sabotage circuit (`id₁` then `id₂`). -/
noncomputable def verFullSabCircuit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type*} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id₁ id₂ : Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) :
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (FullSabSimW P Enc Sig lam W₀) ≃ₗᵢ[ℂ]
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (FullSabSimW P Enc Sig lam W₀) :=
  let E₁ := equivUnitary (Equiv.prodCongr
    (Equiv.refl (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)))
    (Equiv.prodCongr (Equiv.refl Bool)
      (focusFullSab1WEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (W₀ := W₀))))
  let E₂ := equivUnitary (Equiv.prodCongr
    (Equiv.refl (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)))
    (Equiv.prodCongr (Equiv.refl Bool)
      (focusFullSab2WEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (W₀ := W₀))))
  let step₁ := (E₁.trans (ctrlFullVerCore q₀ id₁ vp useO (V_other id₁) (W_other id₁) O)).trans
    E₁.symm
  let step₂ := (E₂.trans (ctrlFullVerCore q₀ id₂ vp useO (V_other id₂) (W_other id₂) O)).trans
    E₂.symm
  step₁.trans step₂

theorem isPhaseCircuit_verFullSabCircuit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type*} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id₁ id₂ : Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    IsPhaseCircuit 4
      (verFullSabCircuit (W₀ := W₀) q₀ id₁ id₂ vp useO V_other W_other) := by
  have h1 := isPhaseCircuit_equivConj
    (focusFullSab1WEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (W₀ := W₀))
    (isPhaseCircuit_ctrlFullVerCore
      (R := FullVerQuery P Enc Sig lam × Bool × W₀ × (Bool × Bool × Bool))
      q₀ id₁ vp useO (V_other id₁) (W_other id₁))
  have h2 := isPhaseCircuit_equivConj
    (focusFullSab2WEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (W₀ := W₀))
    (isPhaseCircuit_ctrlFullVerCore
      (R := FullVerQuery P Enc Sig lam × Bool × W₀ × (Bool × Bool × Bool))
      q₀ id₂ vp useO (V_other id₂) (W_other id₂))
  exact isPhaseCircuit_trans h1 h2

theorem verFullSabCircuit_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W₀ : Type} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id₁ id₂ : Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (V_O W_O : Fin (P.N lam - P.C lam) → SubspaceZ2 (2 * P.m lam))
    (hO0 : ∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W_O id))
    (hO1 : ∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V_O id))
    (Φ : FullSabotageState P Enc Sig W₀ lam) :
    let init : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullSabSimW P Enc Sig lam W₀) :=
      WithLp.toLp 2 fun p =>
        if p.1 = q₀ ∧ p.2.1 = false ∧
            p.2.2.2.2.2 = ((false, false, false), (false, false, false)) then
          Φ.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
        else 0
    let V_comb : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
        SubspaceZ2 (2 * P.m lam) := fun id c' =>
      if useO c' = true then V_O id else V_other id c'
    let W_comb : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
        SubspaceZ2 (2 * P.m lam) := fun id c' =>
      if useO c' = true then W_O id else W_other id c'
    ∀ (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
      (q_f : FullVerQuery P Enc Sig lam) (v_f : Bool)
      (nb : FullNoteBasis P Enc Sig lam) (w : W₀) (ω₁ ω₂ : Bool × Bool × Bool),
      (verFullSabCircuit q₀ id₁ id₂ vp useO V_other W_other O init).ofLp
          (q_d, v_d, q_f, v_f, (nb, w), (ω₁, ω₂)) =
        if q_d = q₀ ∧ v_d = false then
          (FQMScheme.liftLeftLin (genFullVerOp vp (V_comb id₂) (W_comb id₂) ω₂)
            (FQMScheme.liftLeftLin (genFullVerOp vp (V_comb id₁) (W_comb id₁) ω₁)
              (reassocFullSab Φ))).ofLp (nb, q_f, v_f, w)
        else 0 := by
  intro init V_comb W_comb
  set E₁ := equivUnitary (Equiv.prodCongr
    (Equiv.refl (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)))
    (Equiv.prodCongr (Equiv.refl Bool)
      (focusFullSab1WEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (W₀ := W₀))))
  set E₂ := equivUnitary (Equiv.prodCongr
    (Equiv.refl (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)))
    (Equiv.prodCongr (Equiv.refl Bool)
      (focusFullSab2WEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (W₀ := W₀))))
  set ψ₁ := (E₁.trans (ctrlFullVerCore q₀ id₁ vp useO (V_other id₁) (W_other id₁) O)).trans
    E₁.symm init
  have hψ₁ : ∀ q_d v_d q_f v_f (nb : FullNoteBasis P Enc Sig lam) w ω₁ ω₂,
      ψ₁.ofLp (q_d, v_d, q_f, v_f, (nb, w), (ω₁, ω₂)) =
        if q_d = q₀ ∧ v_d = false ∧ ω₂ = (false, false, false) then
          (FQMScheme.liftLeftLin (genFullVerOp vp (V_comb id₁) (W_comb id₁) ω₁)
            (reassocFullSab Φ)).ofLp (nb, q_f, v_f, w)
        else 0 := by
    intro q_d v_d q_f v_f nb w ω₁ ω₂
    dsimp only [ψ₁]
    simp only [LinearIsometryEquiv.trans_apply]
    dsimp only [E₁]; rw [equivUnitary_symm_apply]
    change (ctrlFullVerCore q₀ id₁ vp useO (V_other id₁) (W_other id₁) O (E₁ init)).ofLp
      (q_d, v_d, nb, ω₁, (q_f, v_f, w, ω₂)) = _
    have hinit_qv : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (E₁ init).ofLp (q', v', nb', a', r') = 0 := by
      intro q' v' nb' a' r' hn
      dsimp only [E₁]; rw [equivUnitary_apply]
      change init.ofLp (q', v', r'.1, r'.2.1, (nb', r'.2.2.1), (a', r'.2.2.2)) = 0
      dsimp only [init]; split_ifs with hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hn
      · rfl
    have hinit_a : ∀ nb' a' r', a' ≠ (false, false, false) →
        (E₁ init).ofLp (q₀, false, nb', a', r') = 0 := by
      intro nb' a' r' ha
      dsimp only [E₁]; rw [equivUnitary_apply]
      change init.ofLp (q₀, false, r'.1, r'.2.1, (nb', r'.2.2.1), (a', r'.2.2.2)) = 0
      dsimp only [init]; split_ifs with hc
      · exact absurd (congrArg Prod.fst hc.2.2) ha
      · rfl
    rw [ctrlFullVerCore_apply q₀ id₁ vp useO (V_other id₁) (W_other id₁) O
      (V_O id₁) (W_O id₁) (hO0 id₁) (hO1 id₁) (E₁ init) hinit_qv hinit_a]
    by_cases hqv : q_d = q₀ ∧ v_d = false
    · rcases hqv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, true_and]
      by_cases h2 : ω₂ = (false, false, false)
      · subst h2
        simp only [↓reduceIte, FQMScheme.liftLeftLin_apply]
        rcases nb with ⟨x, c, σ⟩
        rw [genFullVerOp_apply]
        have hslice : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
            (E₁ init).ofLp (q_d, false, (y, c, σ), (false, false, false),
              (q_f, v_f, w, (false, false, false)))) =
            (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
              (reassocFullSab Φ).ofLp ((y, c, σ), q_f, v_f, w)) := by
          ext y
          dsimp only [E₁]; rw [equivUnitary_apply]
          change init.ofLp (q_d, false, q_f, v_f, ((y, c, σ), w),
            ((false, false, false), (false, false, false))) = _
          simp only [init, and_self, ↓reduceIte, reassocFullSab_apply]
        rw [hslice, blockVerOp_eq]
        dsimp only [V_comb, W_comb]
        split_ifs <;> rfl
      · simp only [h2, ↓reduceIte]
        have hz : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
            (E₁ init).ofLp (q_d, false, (y, nb.2.1, nb.2.2), (false, false, false),
              (q_f, v_f, w, ω₂))) = 0 := by
          ext y
          dsimp only [E₁]; rw [equivUnitary_apply]
          change init.ofLp (q_d, false, q_f, v_f, ((y, nb.2.1, nb.2.2), w),
            ((false, false, false), ω₂)) = 0
          dsimp only [init]; split_ifs with hc
          · exact absurd (congrArg Prod.snd hc.2.2) h2
          · rfl
        rw [hz, map_zero]; rfl
    · split_ifs with h1
      · exact absurd ⟨h1.1, h1.2.1⟩ hqv
      · rfl
  intro q_d v_d q_f v_f nb w ω₁ ω₂
  change (E₂.trans (ctrlFullVerCore q₀ id₂ vp useO (V_other id₂) (W_other id₂) O) |>.trans
    E₂.symm ψ₁).ofLp (q_d, v_d, q_f, v_f, (nb, w), (ω₁, ω₂)) = _
  simp only [LinearIsometryEquiv.trans_apply]
  dsimp only [E₂]; rw [equivUnitary_symm_apply]
  change (ctrlFullVerCore q₀ id₂ vp useO (V_other id₂) (W_other id₂) O (E₂ ψ₁)).ofLp
    (q_d, v_d, nb, ω₂, (q_f, v_f, w, ω₁)) = _
  have hψ₁_qv : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
      (E₂ ψ₁).ofLp (q', v', nb', a', r') = 0 := by
    intro q' v' nb' a' r' hn
    dsimp only [E₂]; rw [equivUnitary_apply]
    change ψ₁.ofLp (q', v', r'.1, r'.2.1, (nb', r'.2.2.1), (r'.2.2.2, a')) = 0
    rw [hψ₁]; split_ifs with hc
    · exact absurd ⟨hc.1, hc.2.1⟩ hn
    · rfl
  have hψ₁_a : ∀ nb' a' r', a' ≠ (false, false, false) →
      (E₂ ψ₁).ofLp (q₀, false, nb', a', r') = 0 := by
    intro nb' a' r' ha
    dsimp only [E₂]; rw [equivUnitary_apply]
    change ψ₁.ofLp (q₀, false, r'.1, r'.2.1, (nb', r'.2.2.1), (r'.2.2.2, a')) = 0
    rw [hψ₁]; split_ifs with hc
    · exact absurd hc.2.2 ha
    · rfl
  rw [ctrlFullVerCore_apply q₀ id₂ vp useO (V_other id₂) (W_other id₂) O
    (V_O id₂) (W_O id₂) (hO0 id₂) (hO1 id₂) (E₂ ψ₁) hψ₁_qv hψ₁_a]
  by_cases hqv : q_d = q₀ ∧ v_d = false
  · rcases hqv with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, FQMScheme.liftLeftLin_apply]
    rcases nb with ⟨x, c, σ⟩
    rw [genFullVerOp_apply]
    have hslice : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
        (E₂ ψ₁).ofLp (q_d, false, (y, c, σ), (false, false, false), (q_f, v_f, w, ω₁))) =
        (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
          (genFullVerOp vp (V_comb id₁) (W_comb id₁) ω₁
            (WithLp.toLp 2 fun a' => (reassocFullSab Φ).ofLp (a', q_f, v_f, w))).ofLp
            (y, c, σ)) := by
      ext y
      dsimp only [E₂]; rw [equivUnitary_apply]
      change ψ₁.ofLp (q_d, false, q_f, v_f, ((y, c, σ), w), (ω₁, (false, false, false))) = _
      rw [hψ₁]; simp only [and_self, ↓reduceIte, FQMScheme.liftLeftLin_apply]
    rw [hslice, blockVerOp_eq]
    dsimp only [V_comb, W_comb]
    split_ifs <;> rfl
  · simp [hqv]

/-! ### Single-step and telescoping `h2 → h3_full` sabotage bound -/

/-- Single-banknote step bound `|h2StepSab(step) - h2StepSab(step + 1)|` for sabotage. -/
theorem fullH2StepSabWin_step_diff_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam step : ℕ) (hstep : step < A.m_notes lam) :
    |fullH2StepSabWin A lam step - fullH2StepSabWin A lam (step + 1)| ≤
      2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
        ((125 / 144 : ℝ) ^ (P.t lam / 4) +
          (((P.t lam + 3) / 4 : ℕ) : ℝ) *
            (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
      64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
      2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8))) := by
  set r₀ : Fin (A.m_notes lam) := ⟨step, hstep⟩
  set N := P.N lam
  set C := P.C lam
  set m := P.m lam
  set t := P.t lam
  set T_tot : ℕ := A.T lam + 4
  have hNC : 0 < N - C := by have := P.C_lt_N lam; omega
  set q₀ : DistQuery N C (2 * m) := (⟨0, hNC⟩, false, 0)
  have : Finite (SimpleMSK N (2 * m) t) := finite_simpleMSK N (2 * m) t
  let : Fintype (SimpleMSK N (2 * m) t) := Fintype.ofFinite _
  let : Fintype (FullDistAux P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set p := simpleSetupPMF N (2 * m) t (by have := P.m_pos lam; omega)
  let Wsim := FullSabSimW P Enc Sig lam (A.W₀ lam)
  let viewOf : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      FullAdvView P Enc Sig A.m_notes lam := fun msk aux =>
    (mkCorruptedSVKs aux.pk aux.sk aux.encKeys msk.toIAll msk.toJAll, fun r => (aux.c r, aux.σ r))
  let vpOf : FullDistAux P Enc Sig A.m_notes lam →
      (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool := fun aux c' σ' =>
    Sig.verify lam aux.pk c' σ' && (findNoteIdx aux.c c').isSome
  let useOOf : FullDistAux P Enc Sig A.m_notes lam →
      (Fin (2 * P.m lam) → Enc.CT lam) → Bool := fun aux c' =>
    decide (findNoteIdx aux.c c' = some r₀)
  let routeOf : FullDistAux P Enc Sig A.m_notes lam →
      (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool := fun aux c' σ' =>
    vpOf aux c' σ' && useOOf aux c'
  let Vother : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      Fin (N - C) → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun msk aux id c' =>
    match findNoteIdx aux.c c' with
    | some r =>
      if r = r₀ then ⊥
      else if r.1 < step then (aux.bvOther r).A
      else userSubspaceV ((aux.bvOther r).toSimpleMSK msk.toIAll msk.toJAll) ⟨id.1, by omega⟩
    | none => ⊥
  let Wother : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      Fin (N - C) → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun msk aux id c' =>
    match findNoteIdx aux.c c' with
    | some r =>
      if r = r₀ then ⊥
      else if r.1 < step then orthComplement (aux.bvOther r).A
      else userSubspaceW ((aux.bvOther r).toSimpleMSK msk.toIAll msk.toJAll) ⟨id.1, by omega⟩
    | none => ⊥
  let Ofixed : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      FullVerQuery P Enc Sig lam → Bool := fun msk aux =>
    genFullVerOracle (vpOf aux) (Vother msk aux) (Wother msk aux)
  let circ : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      (DistQuery N C (2 * m) → Bool) →
      ValueState (DistQuery N C (2 * m)) Bool Wsim ≃ₗᵢ[ℂ]
        ValueState (DistQuery N C (2 * m)) Bool Wsim := fun msk aux O =>
    (simFullRun (Aux := (Bool × Bool × Bool) × (Bool × Bool × Bool))
      (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) (A.T lam) O).trans
      (verFullSabCircuit q₀ (A.id₁ lam (viewOf msk aux)) (A.id₂ lam (viewOf msk aux))
        (vpOf aux) (useOOf aux) (Vother msk aux) (Wother msk aux) O)
  have hcirc : ∀ msk aux, ∃ U : ℕ →
      ValueState (DistQuery N C (2 * m)) Bool Wsim →ₗᵢ[ℂ]
        ValueState (DistQuery N C (2 * m)) Bool Wsim,
      ∀ O ψ, circ msk aux O ψ = runValue phaseStep U ψ O T_tot := fun msk aux =>
    isPhaseCircuit_exists_runValue (isPhaseCircuit_trans
      (isPhaseCircuit_simFullRun (Aux := (Bool × Bool × Bool) × (Bool × Bool × Bool))
        (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) (A.T lam))
      (isPhaseCircuit_verFullSabCircuit q₀ (A.id₁ lam (viewOf msk aux))
        (A.id₂ lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
        (Vother msk aux) (Wother msk aux)))
  let Usim := fun msk aux => (hcirc msk aux).choose
  let hUsim := fun msk aux => (hcirc msk aux).choose_spec
  let ψsim : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      ValueState (DistQuery N C (2 * m)) Bool Wsim := fun msk aux =>
    let A_fn : Fin (A.m_notes lam) → SubspaceZ2 (2 * m) := fun r =>
      (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A
    let ψ₀ := A.E lam (viewOf msk aux) (multiSubspaceState A_fn)
    WithLp.toLp 2 fun p =>
      if p.1 = q₀ ∧ p.2.1 = false ∧
          p.2.2.2.2.2 = ((false, false, false), (false, false, false)) then
        ψ₀.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      else 0
  let outSim : DistQuery N C (2 * m) × Bool × Wsim → Bool := fun p =>
    let ω₁ := p.2.2.2.2.2.1
    let ω₂ := p.2.2.2.2.2.2
    (ω₁.1 && ω₁.2.1 && ω₁.2.2) && !(ω₂.1 && ω₂.2.1 && ω₂.2.2)
  have hψ_norm : ∀ msk aux, ‖ψsim msk aux‖ = 1 := by
    intro msk aux
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    let eP : (DistQuery N C (2 * m) × Bool × Wsim) ≃
        ((FullVerQuery P Enc Sig lam × Bool × (FullNoteBasis P Enc Sig lam × A.W₀ lam)) ×
          (DistQuery N C (2 * m) × Bool × ((Bool × Bool × Bool) × (Bool × Bool × Bool)))) :=
      { toFun := fun p => ((p.2.2.1, p.2.2.2.1, p.2.2.2.2.1), (p.1, p.2.1, p.2.2.2.2.2))
        invFun := fun q => (q.2.1, q.2.2.1, q.1.1, q.1.2.1, q.1.2.2, q.2.2.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
    rw [← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsum : ∑ p₁, ∑ a, ‖(ψsim msk aux).ofLp (eP.symm (p₁, a))‖ ^ 2 =
        ‖A.E lam (viewOf msk aux) (multiSubspaceState (fun r =>
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [sum_eq_single (q₀, false, ((false, false, false), (false, false, false)))
        (fun a _ hne => by
          have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧
              a.2.2 = ((false, false, false), (false, false, false))) := by
            rintro ⟨h1, h2, h3⟩; exact hne (Prod.ext h1 (Prod.ext h2 h3))
          change ‖if a.1 = q₀ ∧ a.2.1 = false ∧
              a.2.2 = ((false, false, false), (false, false, false)) then _ else 0‖ ^ 2 = 0
          simp [hnot])
        (fun h => absurd (mem_univ _) h)]
      change ‖if q₀ = q₀ ∧ false = false ∧
          ((false, false, false), (false, false, false)) =
            ((false, false, false), (false, false, false)) then
            (A.E lam (viewOf msk aux) _).ofLp p₁ else 0‖ ^ 2 = _
      simp
    rw [hsum, (A.E lam _).norm_map, norm_multiSubspaceState, one_pow]
  have hprob_eq : ∀ msk aux (O : DistQuery N C (2 * m) → Bool)
      (V_O W_O : Fin (N - C) → SubspaceZ2 (2 * m)),
      (∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W_O id)) →
      (∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V_O id)) →
      algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim O T_tot =
        fullSabInstWin A lam (viewOf msk aux)
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
          (fun id c' => if useOOf aux c' = true then V_O id else Vother msk aux id c')
          (fun id c' => if useOOf aux c' = true then W_O id else Wother msk aux id c') := by
    intro msk aux O V_O W_O hO0 hO1
    set Vc : Fin (N - C) → (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) :=
      fun id c' => if useOOf aux c' = true then V_O id else Vother msk aux id c'
    set Wc : Fin (N - C) → (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) :=
      fun id c' => if useOOf aux c' = true then W_O id else Wother msk aux id c'
    set O_comb : FullVerQuery P Enc Sig lam → Bool := fun q_f =>
      if routeOf aux q_f.2.2.2.1 q_f.2.2.2.2 = true then O (q_f.1, q_f.2.1, q_f.2.2.1)
      else Ofixed msk aux q_f
    have hO_eq : O_comb = genFullVerOracle (vpOf aux) Vc Wc := by
      funext ⟨id, isV, x, c', σ'⟩
      dsimp only [O_comb, Ofixed, routeOf, Vc, Wc]
      rw [genFullVerOracle_apply, genFullVerOracle_apply]
      by_cases hvp : vpOf aux c' σ' = true
      · simp only [hvp, Bool.true_and, ↓reduceIte]
        by_cases hu : useOOf aux c' = true
        · simp only [hu, ↓reduceIte]
          cases isV
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Bool.eq_iff_iff.mpr (by rw [hO0, subspaceOracle_eq_true])
          · simp only [↓reduceIte]
            exact Bool.eq_iff_iff.mpr (by rw [hO1, subspaceOracle_eq_true])
        · simp [hu]
      · simp [hvp]
    set ψ₀ := A.E lam (viewOf msk aux) (multiSubspaceState (fun r =>
      (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A))
    set Φ := runValue phaseStep (A.U lam (viewOf msk aux)) ψ₀ O_comb (A.T lam)
    have hsim : simFullRun (Aux := (Bool × Bool × Bool) × (Bool × Bool × Bool))
        (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) (A.T lam) O (ψsim msk aux) =
        WithLp.toLp 2 fun p =>
          if p.1 = q₀ ∧ p.2.1 = false ∧
              p.2.2.2.2.2 = ((false, false, false), (false, false, false)) then
            Φ.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
          else 0 := by
      ext ⟨q_d, v_d, q_f, v_f, w, ω⟩
      exact simFullRun_apply (Aux := (Bool × Bool × Bool) × (Bool × Bool × Bool))
        (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) O ψ₀ q₀
        ((false, false, false), (false, false, false)) (A.T lam) q_d v_d q_f v_f w ω
    rw [algAcceptProb_eq, ← hUsim msk aux O (ψsim msk aux), fullSabInstWin_eq,
      genFullSabProb_eq, ← hO_eq]
    dsimp only [circ]
    rw [LinearIsometryEquiv.trans_apply, hsim]
    let eOut : (DistQuery N C (2 * m) × Bool × Wsim) ≃
        ((Bool × Bool × Bool) × (Bool × Bool × Bool) ×
          (FullNoteBasis P Enc Sig lam × (FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)) ×
          (DistQuery N C (2 * m) × Bool)) :=
      { toFun := fun p =>
          (p.2.2.2.2.2.1, p.2.2.2.2.2.2,
            ((p.2.2.2.2.1.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1.2), (p.1, p.2.1)))
        invFun := fun q =>
          (q.2.2.2.1, q.2.2.2.2, q.2.2.1.2.1, q.2.2.1.2.2.1,
            (q.2.2.1.1, q.2.2.1.2.2.2), (q.1, q.2.1))
        left_inv := fun ⟨_, _, _, _, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [sum_filter, ← Fintype.sum_equiv eOut.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      sum_filter]
    refine sum_congr rfl fun ω₁ _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases h1 : (ω₁.1 && ω₁.2.1 && ω₁.2.2) = true
    · simp only [h1, ↓reduceIte, sum_filter]
      refine sum_congr rfl fun ω₂ _ => ?_
      by_cases h2 : (ω₂.1 && ω₂.2.1 && ω₂.2.2) = false
      · simp only [h2, ↓reduceIte]
        rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun ⟨nb, q_f, v_f, w⟩ _ => ?_
        rw [sum_eq_single (q₀, false)
          (fun a _ hne => by
            have hout : outSim (eOut.symm (ω₁, ω₂, (nb, q_f, v_f, w), a)) = true := by
              dsimp only [outSim, eOut]; simp [h1, h2]
            simp only [hout, ↓reduceIte]
            change ‖(verFullSabCircuit q₀ (A.id₁ lam (viewOf msk aux))
              (A.id₂ lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
              (Vother msk aux) (Wother msk aux) O _).ofLp
              (a.1, a.2, q_f, v_f, (nb, w), (ω₁, ω₂))‖ ^ 2 = 0
            rw [verFullSabCircuit_apply q₀ (A.id₁ lam (viewOf msk aux))
              (A.id₂ lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
              (Vother msk aux) (Wother msk aux) O V_O W_O hO0 hO1 Φ]
            split_ifs with hc
            · exact absurd (Prod.ext hc.1 hc.2) hne
            · simp)
          (fun h => absurd (mem_univ _) h)]
        have hout : outSim (eOut.symm (ω₁, ω₂, (nb, q_f, v_f, w), q₀, false)) = true := by
          dsimp only [outSim, eOut]; simp [h1, h2]
        simp only [hout, ↓reduceIte]
        change ‖(verFullSabCircuit q₀ (A.id₁ lam (viewOf msk aux))
          (A.id₂ lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
          (Vother msk aux) (Wother msk aux) O _).ofLp
          (q₀, false, q_f, v_f, (nb, w), (ω₁, ω₂))‖ ^ 2 = _
        rw [verFullSabCircuit_apply q₀ (A.id₁ lam (viewOf msk aux))
          (A.id₂ lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
          (Vother msk aux) (Wother msk aux) O V_O W_O hO0 hO1 Φ]
        simp only [and_self, ↓reduceIte]
        rfl
      · have h2t : (ω₂.1 && ω₂.2.1 && ω₂.2.2) = true := by
          cases hb : (ω₂.1 && ω₂.2.1 && ω₂.2.2)
          · exact absurd hb h2
          · rfl
        simp only [h2]
        refine sum_eq_zero fun x _ => ?_
        have hout : outSim (eOut.symm (ω₁, ω₂, x)) ≠ true := by
          dsimp only [outSim, eOut]; simp [h1, h2t]
        split_ifs with ho
        · exact absurd ho hout
        · rfl
    · have h1f : (ω₁.1 && ω₁.2.1 && ω₁.2.2) = false := by
        cases hb : (ω₁.1 && ω₁.2.1 && ω₁.2.2)
        · rfl
        · exact absurd hb h1
      simp only [h1]
      refine sum_eq_zero fun ω₂ _ => sum_eq_zero fun x _ => ?_
      have hout : outSim (eOut.symm (ω₁, ω₂, x)) ≠ true := by
        dsimp only [outSim, eOut]; simp [h1f]
      split_ifs with ho
      · exact absurd ho hout
      · rfl
  have hfull_eq : ∀ msk aux,
      algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim (oFull msk.A) T_tot =
        fullSabInstWin A lam (viewOf msk aux)
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
          (stepSubspaceV (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
            (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
          (stepSubspaceW (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
            (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c) := by
    intro msk aux
    rw [hprob_eq msk aux (oFull msk.A) (fun _ => msk.A) (fun _ => orthComplement msk.A)
      (fun id x => by rw [oFull_false_eq_true_iff, orthComplement_orthComplement])
      (fun id x => oFull_true_eq_true_iff msk.A id x)]
    have hV : (fun id c' => if useOOf aux c' = true then msk.A else Vother msk aux id c') =
        stepSubspaceV (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c := by
      funext id c'
      rw [stepSubspaceV_eq]
      dsimp only [useOOf, Vother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          have hlt : r₀.1 < step + 1 := Nat.lt_succ_self step
          simp [hlt, SimpleMSK.toBanknoteVectors_A]
        · have hne : r.1 ≠ step := fun h => hr (Fin.ext h)
          have hiff : r.1 < step + 1 ↔ r.1 < step := by omega
          simp [hr, hiff]
    have hW : (fun id c' => if useOOf aux c' = true then orthComplement msk.A
          else Wother msk aux id c') =
        stepSubspaceW (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c := by
      funext id c'
      rw [stepSubspaceW_eq]
      dsimp only [useOOf, Wother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          have hlt : r₀.1 < step + 1 := Nat.lt_succ_self step
          simp [hlt, SimpleMSK.toBanknoteVectors_A]
        · have hne : r.1 ≠ step := fun h => hr (Fin.ext h)
          have hiff : r.1 < step + 1 ↔ r.1 < step := by omega
          simp [hr, hiff]
    rw [hV, hW]
  have hfran_eq : ∀ msk aux (M : stabilizerGroup msk.A),
      algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
        (oFran C (applyMatrix C msk M)) T_tot =
        fullSabInstWin A lam (viewOf (applyMatrix C msk M) aux)
          (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) (vpOf aux)
          (stepSubspaceV (P := P) (Enc := Enc) step
            (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll
            (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c)
          (stepSubspaceW (P := P) (Enc := Enc) step
            (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll
            (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c) := by
    intro msk aux M
    set msk' := applyMatrix C msk M
    have hview : viewOf msk' aux = viewOf msk aux := by
      dsimp only [viewOf]; congr 1
      exact mkCorruptedSVKs_applyMatrix aux.pk aux.sk aux.encKeys msk M
    have hVoth : Vother msk' aux = Vother msk aux := by
      funext id c'; dsimp only [Vother]
      cases findNoteIdx aux.c c' with
      | none => rfl
      | some r =>
        by_cases hr : r = r₀
        · simp [hr]
        · by_cases hlt : r.1 < step
          · simp [hr, hlt]
          · simp only [hr, hlt, ↓reduceIte]
            exact userSubspaceV_toSimpleMSK_applyMatrix (aux.bvOther r) msk M _
    have hWoth : Wother msk' aux = Wother msk aux := by
      funext id c'; dsimp only [Wother]
      cases findNoteIdx aux.c c' with
      | none => rfl
      | some r =>
        by_cases hr : r = r₀
        · simp [hr]
        · by_cases hlt : r.1 < step
          · simp [hr, hlt]
          · simp only [hr, hlt, ↓reduceIte]
            exact userSubspaceW_toSimpleMSK_applyMatrix (aux.bvOther r) msk M _
    have hAfn : (fun r => (Function.update aux.bvOther r₀ msk'.toBanknoteVectors r).A) =
        (fun r => (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A) := by
      funext r; by_cases hr : r = r₀
      · subst hr; simp [SimpleMSK.toBanknoteVectors_A, msk', applyMatrix_A]
      · simp [hr]
    rw [hprob_eq msk aux (oFran C msk')
      (fun id => userSubspaceV msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id => userSubspaceW msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id x => oFran_false_eq_true_iff (C := C) msk' id x)
      (fun id x => oFran_true_eq_true_iff (C := C) msk' id x)]
    have hV : (fun id c' => if useOOf aux c' = true then
          userSubspaceV msk' ⟨id.1, by have := id.isLt; omega⟩ else Vother msk aux id c') =
        stepSubspaceV (P := P) (Enc := Enc) step msk'.toIAll msk'.toJAll
          (Function.update aux.bvOther r₀ msk'.toBanknoteVectors) aux.c := by
      funext id c'
      rw [← hVoth, stepSubspaceV_eq]
      dsimp only [useOOf, Vother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          simp [r₀, SimpleMSK.toBanknoteVectors_toSimpleMSK]
        · simp [hr]
    have hW : (fun id c' => if useOOf aux c' = true then
          userSubspaceW msk' ⟨id.1, by have := id.isLt; omega⟩ else Wother msk aux id c') =
        stepSubspaceW (P := P) (Enc := Enc) step msk'.toIAll msk'.toJAll
          (Function.update aux.bvOther r₀ msk'.toBanknoteVectors) aux.c := by
      funext id c'
      rw [← hWoth, stepSubspaceW_eq]
      dsimp only [useOOf, Wother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          simp [r₀, SimpleMSK.toBanknoteVectors_toSimpleMSK]
        · simp [hr]
    rw [hV, hW, fullSabInstWin_eq, fullSabInstWin_eq, hview, hAfn]
  have hexpand : ∀ k : ℕ, fullH2StepSabWin A lam k =
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            fullSabInstWin A lam (viewOf msk aux)
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
              (stepSubspaceV (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
              (stepSubspaceW (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c) := by
    intro k
    rw [fullH2StepSabWin_eq, fullExpGame_eq_bind_sample,
      fullExpSamplePMF_eq_bind_msk_aux P Enc Sig A.m_notes lam r₀, PMF.bind_bind]
    have hbind : ((p.bind fun msk =>
        (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk).bind fun aux =>
          bernoulliOfReal
            (fullSabInstWin A lam (viewOf msk aux)
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
              (stepSubspaceV (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
              (stepSubspaceW (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c))
            (fullSabInstWin_nonneg A lam _ _ _ _ _)
            (fullSabInstWin_le_one A lam _ _ _ _ _)) : Game) =
        p.bind fun msk =>
          ((fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk).map
            (FullDistAux.toSample r₀ msk)).bind fun x =>
            bernoulliOfReal
              (fullSabInstWin A lam
                (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
                x.bv (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
                (stepSubspaceV (P := P) (Enc := Enc) k x.I_all x.J_all x.bv x.c)
                (stepSubspaceW (P := P) (Enc := Enc) k x.I_all x.J_all x.bv x.c))
              (fullSabInstWin_nonneg A lam _ _ _ _ _)
              (fullSabInstWin_le_one A lam _ _ _ _ _) := by
      congr 1; funext msk; rw [PMF.bind_map]
      congr 1; funext aux
      simp only [Function.comp_def, FullDistAux.toSample_pk, FullDistAux.toSample_sk,
        FullDistAux.toSample_encKeys, FullDistAux.toSample_I_all, FullDistAux.toSample_J_all,
        FullDistAux.toSample_bv, FullDistAux.toSample_c, FullDistAux.toSample_σ]
      rfl
    rw [← hbind, succProb_bind_game]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    exact succProb_bind_bernoulli _ _ _ _
  have hstep_eq : fullH2StepSabWin A lam step =
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot := by
    let gStep : SimpleMSK N (2 * m) t → ℝ := fun msk =>
      ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
        (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
          fullSabInstWin A lam (viewOf msk aux)
            (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
            (stepSubspaceV (P := P) (Enc := Enc) step msk.toIAll msk.toJAll
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
            (stepSubspaceW (P := P) (Enc := Enc) step msk.toIAll msk.toJAll
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
    have hts : fullH2StepSabWin A lam step =
        ∑' msk : SimpleMSK N (2 * m) t, (p msk).toReal * gStep msk := by
      rw [tsum_fintype]; exact hexpand step
    rw [hts, expected_simpleSetupPMF_eq_avg_applyMatrix (C := C) _ gStep, tsum_fintype]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    have hswap : (∑ M : stabilizerGroup msk.A,
          (uniformStabilizerPMF msk.A M).toReal * gStep (applyMatrix C msk M)) =
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            ∑ M : stabilizerGroup msk.A,
              (uniformStabilizerPMF msk.A M).toReal *
                algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
                  (oFran C (applyMatrix C msk M)) T_tot := by
      dsimp only [gStep]
      have hrew : ∀ (M : stabilizerGroup msk.A) (aux : FullDistAux P Enc Sig A.m_notes lam),
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ (applyMatrix C msk M) aux).toReal *
            fullSabInstWin A lam (viewOf (applyMatrix C msk M) aux)
              (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) (vpOf aux)
              (stepSubspaceV (P := P) (Enc := Enc) step (applyMatrix C msk M).toIAll
                (applyMatrix C msk M).toJAll
                (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c)
              (stepSubspaceW (P := P) (Enc := Enc) step (applyMatrix C msk M).toIAll
                (applyMatrix C msk M).toJAll
                (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c) =
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
              (oFran C (applyMatrix C msk M)) T_tot := fun M aux => by
        rw [fullDistAuxPMF_applyMatrix, ← hfran_eq msk aux M]
      simp_rw [hrew, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun aux _ => ?_
      refine sum_congr rfl fun M _ => by ring
    rw [hswap]
    refine sum_congr rfl fun aux _ => ?_
    rw [distProbFran_eq]
  have hsucc_eq : fullH2StepSabWin A lam (step + 1) =
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot := by
    rw [hexpand (step + 1)]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    refine sum_congr rfl fun aux _ => ?_
    rw [distProbFull_eq, hfull_eq msk aux]
  set B : ℝ := 2 * √((T_tot : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8)))
  have hB : 0 ≤ B := by positivity
  have hadv_le_one : ∀ msk aux,
      distAdv C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot ≤ 1 := by
    intro msk aux
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    have h0 : 0 ≤ distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot := by
      rw [distProbFull_eq]; exact algAcceptProb_nonneg _ _ _ _ _ _
    have h1 : distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot ≤ 1 := by
      rw [distProbFull_eq]; exact algAcceptProb_le_one _ _ (hψ_norm msk aux) _ _ _
    have hcard_pos : (0 : ℝ) < (Fintype.card (stabilizerGroup msk.A) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    have hw_sum : ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal = 1 := by
      have hpt : ∀ M : stabilizerGroup msk.A,
          (uniformStabilizerPMF msk.A M).toReal =
            (Fintype.card (stabilizerGroup msk.A) : ℝ)⁻¹ := fun M => by
        rw [uniformStabilizerPMF_apply_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hpt]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hf0 : 0 ≤ distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot := by
      rw [distProbFran_eq]
      exact sum_nonneg fun M _ =>
        mul_nonneg ENNReal.toReal_nonneg (algAcceptProb_nonneg _ _ _ _ _ _)
    have hf1 : distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot ≤ 1 := by
      rw [distProbFran_eq]
      calc ∑ M : stabilizerGroup msk.A,
            (uniformStabilizerPMF msk.A M).toReal *
              algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
                (oFran C (applyMatrix C msk M)) T_tot
          ≤ ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal * 1 :=
            sum_le_sum fun M _ => mul_le_mul_of_nonneg_left
              (algAcceptProb_le_one _ _ (hψ_norm msk aux) _ _ _) ENNReal.toReal_nonneg
        _ = 1 := by simp [hw_sum]
    rw [distAdv_eq, abs_le]
    constructor <;> linarith
  have hq_sum : ∀ msk, ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
      (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal = 1 := by
    intro msk
    have h1 : ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
        fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk)
    rw [← ENNReal.toReal_sum (fun aux _ => PMF.apply_ne_top _ aux), h1, ENNReal.toReal_one]
  have hp_sum : ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal = 1 := by
    have h1 : ∑ msk : SimpleMSK N (2 * m) t, p msk = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe p
    rw [← ENNReal.toReal_sum (fun msk _ => PMF.apply_ne_top p msk), h1, ENNReal.toReal_one]
  classical
  have hbad_eq : ∑ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal * (if IsGood C msk then (0 : ℝ) else 1) =
      (p.toOuterMeasure {msk | ¬ IsGood C msk}).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine sum_congr rfl fun msk _ => ?_
      by_cases hg : IsGood C msk <;> simp [Set.indicator, hg]
    · intro msk _
      by_cases hg : IsGood C msk <;> simp [Set.indicator, hg, PMF.apply_ne_top]
  rw [hstep_eq, hsucc_eq, ← sum_sub_distrib]
  have htri : |∑ msk : SimpleMSK N (2 * m) t,
        ((p msk).toReal * ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
            (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
              distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot -
         (p msk).toReal * ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
            (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
              distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot)| ≤
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ((if IsGood C msk then (0 : ℝ) else 1) + B) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun msk _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
        |(fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot -
         (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot| ≤
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            ((if IsGood C msk then (0 : ℝ) else 1) + B) := by
      refine sum_le_sum fun aux _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm, ← distAdv_eq]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hg : IsGood C msk
      · simp only [hg, ↓reduceIte, zero_add]
        exact lemma_avg_case_adv hg phaseStep (Usim msk aux) (hψ_norm msk aux) outSim T_tot
      · simp only [hg, ↓reduceIte]
        linarith [hadv_le_one msk aux]
    exact hinner.trans (by rw [← sum_mul, hq_sum msk, one_mul])
  refine htri.trans ?_
  have hexp : ∑ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal * ((if IsGood C msk then (0 : ℝ) else 1) + B) =
      (p.toOuterMeasure {msk | ¬ IsGood C msk}).toReal + B := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hp_sum, one_mul, hbad_eq]
  rw [hexp]
  have hgood := lemma_good_prob_bound (N := N) (m := m) (t := t) (C := C)
    (P.m_pos lam) (P.hCt lam) (P.ht lam)
  linarith

/-- **Full FQM Hybrid `h2 → h3_full` (sabotage, `main.tex:647-656`)**: since
`fullH3FullSabWin A lam = 0`, telescoping across all `m_notes(λ)` banknotes directly bounds
`fullH2SabWin A lam`. -/
theorem fullFQM_h2_h3full_sabotage {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH2SabWin A lam ≤
      (A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))) := by
  set D : ℝ :=
    2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
      ((125 / 144 : ℝ) ^ (P.t lam / 4) +
        (((P.t lam + 3) / 4 : ℕ) : ℝ) *
          (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
    64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
    2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))
  have htele : ∀ k : ℕ, k ≤ A.m_notes lam →
      |fullH2StepSabWin A lam 0 - fullH2StepSabWin A lam k| ≤ (k : ℝ) * D := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 : |fullH2StepSabWin A lam k - fullH2StepSabWin A lam (k + 1)| ≤ D :=
        fullH2StepSabWin_step_diff_le A lam k hk
      have htri : |fullH2StepSabWin A lam 0 - fullH2StepSabWin A lam (k + 1)| ≤
          |fullH2StepSabWin A lam 0 - fullH2StepSabWin A lam k| +
          |fullH2StepSabWin A lam k - fullH2StepSabWin A lam (k + 1)| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (fullH2StepSabWin A lam 0 - fullH2StepSabWin A lam k)
            (fullH2StepSabWin A lam k - fullH2StepSabWin A lam (k + 1))
      push_cast
      linarith
  have hfull := htele (A.m_notes lam) le_rfl
  rw [fullH2StepSabWin_zero, ← fullH3FullSabWin_eq, fullH3FullSabWin_eq_zero, sub_zero] at hfull
  exact (le_abs_self _).trans hfull

end Papers.arxiv_2110_09733
